import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SlicedAction
import Canon.Lemmas.Links2.Proofs.HigherBordism.Framed

/-!
# The orthogonal group on slices

The proofs consider `n`-dimensional bordisms with sliced values: each point carries `n + 1` vectors
of the tangent space and `n + 1` numbers, which together are a frame of the product of the bordism
with the interval. The orthogonal group of size `n + 1` acts on the sliced values
(`FusionFieldTheory.Extension.slicedModObj`). Officially it rotates the framings of bordisms of
dimension `n + 1` (`HigherBord.PBordFrGamma.mod`). The product with the interval embeds the sliced
bordisms in the framed ones, and the action on the former is the restriction of the official one.

## Main results

* `Published2.Links.HigherBordism.exists_modHom_suspension`: products with the interval are an
  equivariant embedding in the continuous families of framed bordisms.
* `Published2.Links.HigherBordism.exists_equivariant_product`: without parameters they are official
  framed bordisms, and the actions correspond.
-/

open CategoryTheory HigherCat HigherBord Canon.Bordism Opposite Simplicial
open CobordismGeneral.Slices
open CobordismLow (Opens.fieldBord continuousBord toContinuousBord framedBordModObj)
open FusionFieldTheory.Extension (slicedModObj suspFrame_slicedSMul)
open FusionFieldTheory.Rotation (continuousModObj isModHom_toContinuousBord_app)

namespace Published2.Links.HigherBordism

variable {n m l : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- A sliced value is determined by the frame of the product. -/
theorem suspFrame_injective : Function.Injective (suspFrame (n := n)) := fun x y h =>
  Prod.ext (funext fun i => by rw [← dropVec_suspFrame, h, dropVec_suspFrame])
    (Subtype.ext (funext fun i => by rw [← suspFrame_last, h, suspFrame_last]))

/-- The points in the middle of the product of a family with the open unit interval. -/
theorem mem_suspPart (M : Set (Point n l)) (p : Point n l) :
    (upVec p.1 (1 / 2), p.2) ∈ suspPart M ↔ p ∈ M := by
  simp only [suspPart, Set.mem_ofPred_eq, upVec_last, dropPoint, dropVec_upVec]
  norm_num

/-- A family is determined by its product with the open unit interval. -/
theorem suspPart_injective : Function.Injective (suspPart (n := n) (l := l)) :=
  fun M N e => Set.ext fun p => by rw [← mem_suspPart M, e, mem_suspPart N]

/-- A family of sliced bordisms is determined by its framed product with the interval. -/
theorem suspFamily_injective :
    Function.Injective (suspFamily (n := n) (m := m) (k := k) (a := a)) := by
  rintro ⟨σ, φ⟩ ⟨τ, ψ⟩ h
  obtain rfl : σ = τ := by
    have hf : suspBordism (k := k) σ = suspBordism τ := congrArg (fun x => x.family) h
    refine BordismFamily.ext (funext fun j => ?_) (funext fun β => suspPart_injective ?_)
    · have := congrFun (congrArg BordismFamily.intervals hf) j.castSucc
      change suspGrid σ.intervals j.castSucc = suspGrid τ.intervals j.castSucc at this
      rwa [suspGrid_castSucc, suspGrid_castSucc] at this
    · exact congrFun (congrArg BordismFamily.part hf) β
  have hv := congrArg Framing.vec (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  refine StructuredFamily.eq_of_value_eq rfl fun p hp _ => suspFrame_injective ?_
  have hq : (upVec p.1 (1 / 2), p.2) ∈ (suspBordism (k := k) σ).total := by
    rw [total_suspBordism, mem_suspPart]
    exact hp
  have hb : suspBase σ ⟨_, hq⟩ = ⟨p, hp⟩ := Subtype.ext (Prod.ext (dropVec_upVec _ _) rfl)
  rw [← hb]
  exact congrFun hv ⟨_, hq⟩

/-- **Families of sliced bordisms.** At every index the product with the interval embeds the sliced
bordisms in the framed bordisms of the next dimension, and carries the action of the orthogonal
group on the former to the rotation of the framings. -/
theorem exists_modHom_suspension (d : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    ∃ f : ({ X := (Opens.fieldBord (slicedType n)).obj ((forgetLast n).obj d)
             mod := slicedModObj _ } : Mod _ _) ⟶
        { X := (Functor.uncurry.obj (continuousBord (n + 1))).obj d
          mod := continuousModObj d },
      f.hom = suspension.app d ∧ ∀ L, Function.Injective (f.hom.app L) :=
  let _ := slicedModObj ((forgetLast n).obj d)
  let _ := continuousModObj d
  have h : IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n + 1)) ℝ))
      (M := (Opens.fieldBord (slicedType n)).obj ((forgetLast n).obj d)) (suspension.app d) :=
    (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ =>
      StructuredFamily.eq_of_vec_eq rfl fun _ _ _ => suspFrame_slicedSMul _ _
  ⟨{ hom := suspension.app d, isModHom := h }, rfl, fun L _ _ =>
    @suspFamily_injective n _ (fun i => (d.2.unop i).len) L.unop _ _⟩

/-- **Sliced bordisms without parameters.** The product of a sliced bordism with the interval is an
official framed bordism. This embeds the sliced bordisms in the official framed bordisms of the next
dimension, and the official rotation of the framings restricts to the action on sliced values. -/
theorem exists_equivariant_product (d : SegalGamma × (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    ∃ P : ((Opens.fieldBord (slicedType n)).obj ((forgetLast n).obj d)) _⦋0⦌ →
        (((PBordFrGamma (n + 1) (n + 1)).obj d.1).obj d.2) _⦋0⦌,
      Function.Injective P ∧
      (∀ σ, ((toContinuousBord (n + 1)).app d).app (op ⦋0⦌) (P σ) =
        (suspension.app d).app (op ⦋0⦌) σ) ∧
      ∀ g σ, P ((slicedModObj ((forgetLast n).obj d)).smul.app (op ⦋0⦌) (g, σ)) =
        (PBordFrGamma.modObj (n + 1) (n + 1) d.1 d.2).smul.app (op ⦋0⦌) (g, P σ) := by
  let _ := slicedModObj ((forgetLast n).obj d)
  let _ := continuousModObj d
  let _ := framedBordModObj d
  have hB : Function.Bijective (((toContinuousBord (n + 1)).app d).app (op ⦋0⦌)) :=
    toOfDim_bijective (n + 1) _ _
  obtain ⟨f, hf, hi⟩ := exists_modHom_suspension d
  choose P hP using fun σ => hB.2 ((suspension.app d).app (op ⦋0⦌) σ)
  refine ⟨P, fun σ τ h => hi (op ⦋0⦌) ?_, hP, fun g σ => hB.1 ?_⟩
  · rw [hf, ← hP, ← hP, h]
  · refine (hP _).trans (Eq.trans ?_ ((isModHom_iff_smulApp _ _ _ _).1
      (isModHom_toContinuousBord_app d) (op ⦋0⦌) g (P σ)).symm)
    rw [hP, ← hf]
    exact (isModHom_iff_smulApp _ _ _ _).1 f.isModHom (op ⦋0⦌) g σ

end Published2.Links.HigherBordism
