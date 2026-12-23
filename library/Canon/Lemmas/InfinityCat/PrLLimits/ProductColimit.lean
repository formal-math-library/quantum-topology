import Canon.Lemmas.InfinityCat.PrLLimits.PullbackColimit
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Colimits in products

Colimit cocones in a product of quasicategories are exactly the cocones whose components are
colimit cocones, as soon as the factors have colimits of the shape (Lurie, *Higher topos theory*,
Proposition 5.5.3.5).

## Main results

* `InfinityCat.IsColimitCocone.of_isLimit_fan`
* `InfinityCat.exists_isColimitCocone_fan`
* `InfinityCat.preservesColimitsOfShape_fan_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K : SSet.{u}} {ι : Type*} {Z : ι → SSet.{u}} [∀ i, Quasicategory (Z i)]
  {c : Fan Z}

/-- A cocone in a product whose components are colimit cocones is a colimit cocone. -/
theorem IsColimitCocone.of_isLimit_fan (hc : IsLimit c) {h : K ⊗ Δ[1] ⟶ c.pt} {x : c.pt _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hi : ∀ i, IsColimitCocone (h ≫ c.proj i) ((c.proj i).app _ x)) : IsColimitCocone h x := by
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x rfl hx).2 fun n σ hσ ↦ ?_
  let pr := fun i => altSlice.postcomp (p := ι₀ ≫ h) (c.proj i) rfl
  have hv : ∀ i, IsStronglyInitial ((pr i).app _ (altSlice.coconeVertexOf h x rfl hx)) := fun i => by
    rw [altSlice.postcomp_app_coconeVertexOf (c.proj i) h x rfl hx]
    exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (h ≫ c.proj i) _
      (Category.assoc _ _ _).symm (ι₁_comp_comp_eq_const _ hx)).1 (hi i)
  have hext : ∀ i, ∃ (T : ((K ⊗ Δ[n + 1]) ⊗ Δ[1] : SSet.{u}) ⟶ Z i) (t : Δ[n + 1] ⟶ Z i)
      (hT₀ : ι₀ ≫ T = fst _ _ ≫ (ι₀ ≫ h) ≫ c.proj i) (hT₁ : ι₁ ≫ T = snd _ _ ≫ t),
      ∂Δ[n + 1].ι ≫ altSlice.lift T t hT₀ hT₁ = σ ≫ pr i := fun i => by
    obtain ⟨l, hl⟩ := hv i n (σ ≫ pr i) (congrArg ((pr i).app _) hσ)
    obtain ⟨T, t, hT₀, hT₁, rfl⟩ := altSlice.exists_lift_eq l
    exact ⟨T, t, hT₀, hT₁, hl⟩
  choose T t hT₀ hT₁ hl using hext
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  simp only [pr, altSlice.comp_lift, altSlice.lift_postcomp] at hl
  refine ⟨altSlice.lift (Fan.IsLimit.lift hc T) (Fan.IsLimit.lift hc t) ?_ ?_, ?_⟩
  · refine Fan.IsLimit.hom_ext hc _ _ fun i => ?_
    rw [Category.assoc, Fan.IsLimit.fac, hT₀]
    simp only [Category.assoc]
  · refine Fan.IsLimit.hom_ext hc _ _ fun i => ?_
    rw [Category.assoc, Category.assoc, Fan.IsLimit.fac, Fan.IsLimit.fac, hT₁]
  · rw [altSlice.comp_lift]
    congr 1
    · refine Fan.IsLimit.hom_ext hc _ _ fun i => ?_
      rw [Category.assoc, Fan.IsLimit.fac, (altSlice.eq_of_lift_eq (hl i)).1]
    · refine Fan.IsLimit.hom_ext hc _ _ fun i => ?_
      rw [Category.assoc, Fan.IsLimit.fac, (altSlice.eq_of_lift_eq (hl i)).2]

/-- A diagram in a product has a colimit when its components have, and it is computed
componentwise. -/
theorem exists_isColimitCocone_fan (hc : IsLimit c) (hK : ∀ i, HasColimitsOfShape K (Z i))
    (p : K ⟶ c.pt) :
    ∃ (h : K ⊗ Δ[1] ⟶ c.pt) (x : c.pt _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧
      ∀ i, IsColimitCocone (h ≫ c.proj i) ((c.proj i).app _ x) := by
  choose h x hp hh using fun i => hK i (p ≫ c.proj i)
  let X : Δ[0] ⟶ c.pt := Fan.IsLimit.lift hc fun i => SSet.yonedaEquiv.symm (x i)
  have hX : ∀ i, (c.proj i).app _ (SSet.yonedaEquiv X) = x i := fun i => by
    rw [← SSet.yonedaEquiv_comp, Fan.IsLimit.fac, Equiv.apply_symm_apply]
  have hi : ∀ i, IsColimitCocone (Fan.IsLimit.lift hc h ≫ c.proj i)
      ((c.proj i).app _ (SSet.yonedaEquiv X)) := fun i => by
    rw [Fan.IsLimit.fac, hX]
    exact hh i
  refine ⟨Fan.IsLimit.lift hc h, SSet.yonedaEquiv X, Fan.IsLimit.hom_ext hc _ _ fun i => ?_,
    IsColimitCocone.of_isLimit_fan hc (Fan.IsLimit.hom_ext hc _ _ fun i => ?_) hi, hi⟩
  · rw [Category.assoc, Fan.IsLimit.fac, hp]
  · rw [Category.assoc, Fan.IsLimit.fac, (hh i).1, const_comp, hX]

/-- The projections of a product with colimits of a shape in each factor preserve them. -/
theorem preservesColimitsOfShape_fan_proj (hc : IsLimit c) (hK : ∀ i, HasColimitsOfShape K (Z i))
    (i : ι) : PreservesColimitsOfShape K (c.proj i) :=
  preservesColimitsOfShape_of_exists (c.proj i) fun p =>
    let ⟨h, x, hp, hh, hi⟩ := exists_isColimitCocone_fan hc hK p
    ⟨h, x, hp, hh, hi i⟩

end InfinityCat
