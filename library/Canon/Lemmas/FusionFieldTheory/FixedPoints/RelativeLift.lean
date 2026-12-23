/-
Lifts relative to a map of Kan fibrations.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.VertexLift
import Canon.Lemmas.HigherCat.PathSpace

/-!
# Lifts relative to a map of fibrations

Let `P : E₂ ⟶ E₁` lie over `Q : B₂ ⟶ B₁`, where the projection of `E₁` is a Kan fibration which
lifts against the boundaries of dimension at least three. The map of homotopy fibres of `P` and
of `Q` at a point of `E₁` and at its image lifts against the boundaries of dimension at least two
with vertices at one point, once the projection of `E₂` lifts against those of dimension at least
three and fills the triangles whose images fill. So a map out of a simplicial set with one vertex
into the homotopy fibre of `Q` lifts to the homotopy fibre of `P` as soon as its edges lift to
loops.

## Main results

* `FusionFieldTheory.exists_filler_map_hoFibre`: fillers along the map of homotopy fibres.
* `FusionFieldTheory.liftsFrom_hoFibreMap_one`: lifts of both projections give lifts of that map.
* `FusionFieldTheory.exists_lift_map_hoFibre`: **the relative lift.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  MonoidalClosed HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

noncomputable section

namespace FusionFieldTheory

variable {K E₂ B₂ E₁ B₁ : SSet.{u}} {p₂ : E₂ ⟶ B₂} {p₁ : E₁ ⟶ B₁} {P : E₂ ⟶ E₁} {Q : B₂ ⟶ B₁}

/-- The map of the homotopy fibre of `P` at `v₁` to that of `Q` at its image. -/
abbrev hoFibreMap (hsq : P ≫ p₁ = p₂ ≫ Q) (v₁ : E₁ _⦋0⦌) :
    hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁) ⟶
      hoPullback Q (SSet.const (p₁.app (op ⦋0⦌) v₁) : Δ[0] ⟶ B₁) :=
  hoPullback.map p₂ (𝟙 _) p₁ hsq (by rw [Category.id_comp, SSet.const_comp])

variable [Fibration p₁] (hsq : P ≫ p₁ = p₂ ≫ Q) (v₁ : E₁ _⦋0⦌)

/-- A boundary in the homotopy fibre fills over a simplex of that below as soon as its point in
`E₂` does, when the projection of `E₁` fills the boundaries one dimension higher. -/
theorem exists_filler_map_hoFibre_of_lift {N : ℕ} (hp₁ : LiftsFrom p₁ N)
    {m : ℕ} (hm : N ≤ m + 1)
    (f : (∂Δ[m] : SSet.{u}) ⟶ hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁))
    (g : Δ[m] ⟶ hoPullback Q (SSet.const (p₁.app (op ⦋0⦌) v₁) : Δ[0] ⟶ B₁))
    (hfg : f ≫ hoFibreMap hsq v₁ = ∂Δ[m].ι ≫ g) (τ : Δ[m] ⟶ E₂)
    (hτ : ∂Δ[m].ι ≫ τ = f ≫ hoPullback.fst _ _) (hτp : τ ≫ p₂ = g ≫ hoPullback.fst _ _) :
    ∃ τ : Δ[m] ⟶ hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁),
      ∂Δ[m].ι ≫ τ = f ∧ τ ≫ hoFibreMap hsq v₁ = g := by
  let a := f ≫ hoPullback.fst _ _
  let b := g ≫ hoPullback.fst _ _
  let α := f ≫ hoPullback.path _ _
  let β := g ≫ hoPullback.path _ _
  have hαβ : α ≫ (ihom Δ[1]).map p₁ = ∂Δ[m].ι ≫ β := by
    simpa [α, β, hoFibreMap] using congrArg (· ≫ hoPullback.path _ _) hfg
  have hα₀ : pathSpace.incl _ 0 ≫ uncurry α = a ≫ P := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, Category.assoc]
  have hα₁ : pathSpace.incl _ 1 ≫ uncurry α = SSet.const v₁ := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc,
      SSet.comp_const]
  have hβ₀ : pathSpace.incl _ 0 ≫ uncurry β = b ≫ Q := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, Category.assoc]
  have hβ₁ : pathSpace.incl _ 1 ≫ uncurry β = SSet.const (p₁.app (op ⦋0⦌) v₁) := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc,
      SSet.comp_const]
  have hwhisk : uncurry α ≫ p₁ = (Δ[1] : SSet.{u}) ◁ ∂Δ[m].ι ≫ uncurry β := by
    rw [← uncurry_natural_right, hαβ, uncurry_natural_left]
  have hB : ∀ (n : ℕ) (x : (Δ[1] : SSet.{u}).nonDegenerate n),
      x.1 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _ → 1 ≤ n := by
    intro n x hx
    rcases n with _ | n
    · refine absurd ?_ hx
      rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]
      exact Set.mem_univ _
    · omega
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
  have : HasLiftingProperty sq₁₂.ι p₁ :=
    (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ (restrictSquare _ p₁)).2
      (hp₁.restrictFib _ 1 hB m (by omega))
  have w : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (∂Δ[m] : SSet.{u}) ≫ uncurry α =
      (∂Δ[1] : SSet.{u}) ◁ ∂Δ[m].ι ≫ boundaryOneTensorDesc (τ ≫ P) (SSet.const v₁) := by
    rw [boundary_ι_whiskerRight_comp, hα₀, hα₁, whiskerLeft_boundaryOneTensorDesc,
      ← Category.assoc, hτ, SSet.comp_const]
  have hd : CommSq (sq₁₂.isPushout.desc (uncurry α)
      (boundaryOneTensorDesc (τ ≫ P) (SSet.const v₁)) w) sq₁₂.ι p₁ (uncurry β) := by
    refine ⟨sq₁₂.isPushout.hom_ext ?_ ?_⟩
    · rw [sq₁₂.isPushout.inl_desc_assoc, Functor.PushoutObjObj.inl_ι_assoc]
      exact hwhisk
    · rw [sq₁₂.isPushout.inr_desc_assoc, Functor.PushoutObjObj.inr_ι_assoc]
      refine Eq.trans ?_ (boundary_ι_whiskerRight_comp (uncurry β)).symm
      rw [hβ₀, hβ₁, show b = τ ≫ p₂ from hτp.symm, Category.assoc, ← hsq, ← Category.assoc,
        ← SSet.const_comp]
      ext n s
      change p₁.app n (if _ then _ else _) = if _ then _ else _
      split_ifs <;> rfl
  obtain ⟨h₀, h₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq (L := hd.lift)
    (b₀ := τ ≫ P) (b₁ := SSet.const v₁) (by
      have h := congrArg (sq₁₂.inr ≫ ·) hd.fac_left
      simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
      exact h.trans (sq₁₂.isPushout.inr_desc _ _ _))
  have hleft : (Δ[1] : SSet.{u}) ◁ ∂Δ[m].ι ≫ hd.lift = uncurry α := by
    have h := congrArg (sq₁₂.inl ≫ ·) hd.fac_left
    simp only [Functor.PushoutObjObj.inl_ι_assoc] at h
    exact h.trans (sq₁₂.isPushout.inl_desc _ _ _)
  refine ⟨hoPullback.mk τ (SSet.stdSimplex.isTerminalObj₀.from _) (curry hd.lift)
    (by rw [pathSpace.comp_ev, uncurry_curry, h₀])
    (by rw [pathSpace.comp_ev, uncurry_curry, h₁, SSet.comp_const]), ?_, ?_⟩
  · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.mk_fst, hτ]
    · rw [Category.assoc, hoPullback.mk_path, ← curry_natural_left, hleft, curry_uncurry]
  · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, hτp]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, ← curry_natural_right,
        hd.fac_right, curry_uncurry]

/-- **Fillers along the map of homotopy fibres.** A boundary of dimension at least two fills over
a simplex of the homotopy fibre below when its point in `E₂` fills over that simplex, which for a
triangle is only asked when its image fills. -/
theorem exists_filler_map_hoFibre (hp₁ : LiftsFrom p₁ 3) (hp₂ : LiftsFrom p₂ 3)
    (v : (hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁)) _⦋0⦌)
    (htri : ∀ (f : (∂Δ[2] : SSet.{u}) ⟶ E₂) (g : Δ[2] ⟶ B₂), f ≫ p₂ = ∂Δ[2].ι ≫ g →
      (∀ x : (∂Δ[2] : SSet.{u}) _⦋0⦌, f.app (op ⦋0⦌) x =
        (hoPullback.fst P (SSet.const v₁ : Δ[0] ⟶ E₁)).app (op ⦋0⦌) v) →
      (∃ τ₁ : Δ[2] ⟶ E₁, ∂Δ[2].ι ≫ τ₁ = f ≫ P ∧ τ₁ ≫ p₁ = g ≫ Q) →
      ∃ τ : Δ[2] ⟶ E₂, ∂Δ[2].ι ≫ τ = f ∧ τ ≫ p₂ = g)
    {m : ℕ} (hm : 2 ≤ m)
    (f : (∂Δ[m] : SSet.{u}) ⟶ hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁))
    (g : Δ[m] ⟶ hoPullback Q (SSet.const (p₁.app (op ⦋0⦌) v₁) : Δ[0] ⟶ B₁))
    (hfg : f ≫ hoFibreMap hsq v₁ = ∂Δ[m].ι ≫ g)
    (hf : ∀ x : (∂Δ[m] : SSet.{u}) _⦋0⦌, f.app (op ⦋0⦌) x = v) :
    ∃ τ : Δ[m] ⟶ hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁),
      ∂Δ[m].ι ≫ τ = f ∧ τ ≫ hoFibreMap hsq v₁ = g := by
  let a := f ≫ hoPullback.fst _ _
  let b := g ≫ hoPullback.fst _ _
  let α := f ≫ hoPullback.path _ _
  let β := g ≫ hoPullback.path _ _
  have hab : a ≫ p₂ = ∂Δ[m].ι ≫ b := by
    simpa [a, b, hoFibreMap] using congrArg (· ≫ hoPullback.fst _ _) hfg
  have hαβ : α ≫ (ihom Δ[1]).map p₁ = ∂Δ[m].ι ≫ β := by
    simpa [α, β, hoFibreMap] using congrArg (· ≫ hoPullback.path _ _) hfg
  have hα₀ : pathSpace.incl _ 0 ≫ uncurry α = a ≫ P := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, Category.assoc]
  have hα₁ : pathSpace.incl _ 1 ≫ uncurry α = SSet.const v₁ := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc,
      SSet.comp_const]
  have hβ₀ : pathSpace.incl _ 0 ≫ uncurry β = b ≫ Q := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, Category.assoc]
  have hβ₁ : pathSpace.incl _ 1 ≫ uncurry β = SSet.const (p₁.app (op ⦋0⦌) v₁) := by
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, ← Category.assoc,
      SSet.comp_const]
  have hwhisk : uncurry α ≫ p₁ = (Δ[1] : SSet.{u}) ◁ ∂Δ[m].ι ≫ uncurry β := by
    rw [← uncurry_natural_right, hαβ, uncurry_natural_left]
  have hincl : ∀ (A : SSet.{u}) (i : Fin 2),
      lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        (β_ A (Δ[1] : SSet.{u})).hom = pathSpace.incl A i := fun A i => by
    ext n y <;> rfl
  -- the point of `E₂`
  obtain ⟨τ, hτ, hτp⟩ : ∃ τ : Δ[m] ⟶ E₂, ∂Δ[m].ι ≫ τ = a ∧ τ ≫ p₂ = b := by
    obtain rfl | hm' : m = 2 ∨ 3 ≤ m := by omega
    swap
    · have := hp₂ m hm'
      have sq : CommSq a ∂Δ[m].ι p₂ b := ⟨hab⟩
      exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
    -- the image fills: the paths move it to the constant boundary at the point
    obtain ⟨L, hL₁, hL₂, -⟩ := exists_lift_cylinder_of_mono ∂Δ[2].ι
      ((β_ _ _).hom ≫ uncurry β) ((β_ _ _).hom ≫ uncurry α) 1 (SSet.const v₁)
      (by rw [Category.assoc, hwhisk, BraidedCategory.braiding_naturality_left_assoc])
      (by rw [SSet.const_comp, ← Category.assoc, hincl, hβ₁])
      (by rw [SSet.comp_const, ← Category.assoc, hincl, hα₁])
    refine htri a b hab (fun x => congrArg (fun t => (hoPullback.fst _ _).app (op ⦋0⦌) t) (hf x))
      ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ L, ?_, ?_⟩
    · rw [← Category.assoc, lift_id_const_whiskerRight, Category.assoc, hL₂, ← Category.assoc,
        hincl, hα₀]
    · rw [Category.assoc, hL₁, ← Category.assoc, hincl, hβ₀]
  exact exists_filler_map_hoFibre_of_lift hsq v₁ hp₁ (by omega) f g hfg τ hτ hτp

/-- When both projections lift against the boundaries of positive dimension, so does the map of
homotopy fibres. -/
theorem liftsFrom_hoFibreMap_one (hp₁ : LiftsFrom p₁ 1) (hp₂ : LiftsFrom p₂ 1) :
    LiftsFrom (hoFibreMap hsq v₁) 1 := by
  intro m hm
  refine ⟨fun {f g} sq => ?_⟩
  have := hp₂ m hm
  have sq₂ : CommSq (f ≫ hoPullback.fst _ _) ∂Δ[m].ι p₂ (g ≫ hoPullback.fst _ _) :=
    ⟨by simpa [hoFibreMap] using congrArg (· ≫ hoPullback.fst _ _) sq.w⟩
  obtain ⟨τ, hτ, hτg⟩ := exists_filler_map_hoFibre_of_lift hsq v₁ hp₁ (by omega) f g sq.w
    sq₂.lift sq₂.fac_left sq₂.fac_right
  exact CommSq.HasLift.mk' { l := τ, fac_left := hτ, fac_right := hτg }

/-- **The relative lift.** A map out of a simplicial set with one vertex into the homotopy fibre
below lifts to the one above with value `v` at the vertex as soon as its edges lift to loops at
`v` and the triangles at `v` whose images fill are filled. -/
theorem exists_lift_map_hoFibre (hp₁ : LiftsFrom p₁ 3) (hp₂ : LiftsFrom p₂ 3)
    (φ : K ⟶ hoPullback Q (SSet.const (p₁.app (op ⦋0⦌) v₁) : Δ[0] ⟶ B₁)) {s : K _⦋0⦌}
    (hK : ∀ x : K _⦋0⦌, x = s) (v : (hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁)) _⦋0⦌)
    (hv : (hoFibreMap hsq v₁).app (op ⦋0⦌) v = φ.app (op ⦋0⦌) s)
    (hedge : ∀ e : K _⦋1⦌, ∃ a : (hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁)) _⦋1⦌,
      (∀ i, (hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁)).δ i a = v) ∧
        (hoFibreMap hsq v₁).app (op ⦋1⦌) a = φ.app (op ⦋1⦌) e)
    (htri : ∀ (f : (∂Δ[2] : SSet.{u}) ⟶ E₂) (g : Δ[2] ⟶ B₂), f ≫ p₂ = ∂Δ[2].ι ≫ g →
      (∀ x : (∂Δ[2] : SSet.{u}) _⦋0⦌, f.app (op ⦋0⦌) x =
        (hoPullback.fst P (SSet.const v₁ : Δ[0] ⟶ E₁)).app (op ⦋0⦌) v) →
      (∃ τ₁ : Δ[2] ⟶ E₁, ∂Δ[2].ι ≫ τ₁ = f ≫ P ∧ τ₁ ≫ p₁ = g ≫ Q) →
      ∃ τ : Δ[2] ⟶ E₂, ∂Δ[2].ι ≫ τ = f ∧ τ ≫ p₂ = g) :
    ∃ w : K ⟶ hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁),
      w ≫ hoFibreMap hsq v₁ = φ ∧ w.app (op ⦋0⦌) s = v :=
  exists_lift_of_edges _ φ hK v hv hedge fun _ hm f g hfg hf =>
    exists_filler_map_hoFibre hsq v₁ hp₁ hp₂ v htri hm f g hfg hf

end FusionFieldTheory
