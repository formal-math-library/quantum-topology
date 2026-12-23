import Canon.AlgebraicTopology.Quasicategory.Ambidexterity.BeckChevalley
import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Cartesian edges as opposites of coCartesian edges

An edge whose opposite is coCartesian for the opposite map is Cartesian: the opposite of a horn
of first index is the horn of last index.  Transport along a homotopy in a Cartesian fibration
gives its components in the first form, the lifting of families of arrows uses the second.

## Main results

* `InfinityCat.isCartesianEdge_of_isCoCartesianEdge_op`: the conversion.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {q : X ⟶ S}

/-- An edge with coCartesian opposite is Cartesian. -/
theorem isCartesianEdge_of_isCoCartesianEdge_op {e : X _⦋1⦌}
    (he : IsCoCartesianEdge (opFunctor.map q) (opObjEquiv.symm e)) :
    SSet.IsCartesianEdge q e := by
  intro n
  have h : (0 : Fin (n + 3)).rev = Fin.last (n + 2) := Fin.rev_zero _
  intro σ v hσe sq₀
  suffices H : ∀ (i : Fin (n + 3)) (_ : i = Fin.last (n + 2)) (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ X)
      (z : (Λ[n + 2, i] : SSet.{u}) _⦋1⦌), (z.1 0).val = n + 1 → (z.1 1).val = n + 2 →
      σ.app _ z = e → σ ≫ q = Λ[n + 2, i].ι ≫ v →
        ∃ τ : Δ[n + 2] ⟶ X, Λ[n + 2, i].ι ≫ τ = σ ∧ τ ≫ q = v by
    obtain ⟨τ, hτ, hτq⟩ := H _ rfl σ _ rfl rfl hσe sq₀.w
    exact CommSq.HasLift.mk' ⟨τ, hτ, hτq⟩
  intro i hi
  obtain rfl : i = (0 : Fin (n + 3)).rev := hi.trans h.symm
  intro σ z hz₀ hz₁ hz w
  let φ := SSet.JoyalHorn.opHornArrowIso.{u} (0 : Fin (n + 3))
  have sq : CommSq (φ.hom.left ≫ σ)
      (opFunctor.map (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι) q (φ.hom.right ≫ v) :=
    ⟨by
      rw [Category.assoc, w, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ v) φ.hom.w⟩
  let adj := opEquivalence.{u}.toAdjunction
  obtain ⟨τ, hτ₁, hτ₂⟩ := he n _ _ (sq.right_adjoint adj).w (by
    rw [← hz]
    refine congrArg (fun z ↦ opObjEquiv.symm (σ.app _ z)) (Subtype.ext ?_)
    refine SSet.stdSimplex.ext _ _ fun (i : Fin 2) => Fin.ext ?_
    fin_cases i
    · exact hz₀.symm
    · exact hz₁.symm)
  have : sq.HasLift := (sq.right_adjoint_hasLift_iff adj).1 (.mk' ⟨τ, hτ₁, hτ₂⟩)
  have h₁ : φ.hom.left ≫ (Λ[n + 2, (0 : Fin (n + 3)).rev] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι =
      opFunctor.map (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι ≫ φ.hom.right := φ.hom.w
  have h₂ : φ.hom.right ≫ φ.inv.right = 𝟙 _ := Arrow.hom_inv_id_right φ
  have h₃ : φ.inv.right ≫ φ.hom.right = 𝟙 _ := Arrow.inv_hom_id_right φ
  refine ⟨φ.inv.right ≫ sq.lift, (cancel_epi φ.hom.left).1 ((?_ : _ = _).trans sq.fac_left), ?_⟩
  · rw [reassoc_of% h₁, reassoc_of% h₂]
  · rw [Category.assoc, sq.fac_right, reassoc_of% h₃]

end InfinityCat
