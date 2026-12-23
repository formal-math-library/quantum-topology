/-
The higher direct images from the nested Hilbert schemes of the plane are quasi-coherent.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartIntersections
import Canon.Lemmas.FurtherNotions.HilbertAction.QuasiCoherent
import Canon.FurtherNotions.HilbertAction.Correspondence

/-!
# Direct images are quasi-coherent

The sections over the inverse image of a smaller chart are fractions with denominators from the
base.

## Main results

* `Supplements.HilbertKTheory.IsQuasiCoherent.directImage`: the higher direct images of a
  quasi-coherent sheaf are quasi-coherent.
-/

noncomputable section

open CategoryTheory Limits

namespace Supplements.HilbertKTheory

open Functions Site

attribute [local instance] frameOrder

variable {n : ℕ} {F : Site {n, n + 1} ⥤ ModuleCat.{0} ℂ} {S : Finset (Frame n)}

/-- An invertible function on the inverse image of a smaller chart divides one from the base. -/
theorem exists_fibre_denominator (hS : S.Nonempty) {A B : Site {n + 1}} (hAB : A.chart ⊆ B.chart)
    {A₁ : Site {n, n + 1}} {k₁ : fibreSite S hS A ⟶ A₁}
    (hk₁ : InvertibleOn k₁ (fibreSite S hS B)) :
    ∃ (A' : Site {n + 1}) (k : A ⟶ A') (l : A₁ ⟶ fibreSite S hS A'), InvertibleOn k B ∧
      k₁ ≫ l = fibreHom hS hS (subset_refl S) k := by
  obtain ⟨v, u, hu, j, hj, hunit⟩ :=
    hk₁.exists_mulHom (Finset.union_subset_union_right hAB)
  obtain ⟨v', Δ, z, hΔ, hΔ', hz, h⟩ := exists_mul_eq hAB (B.image_card.trans A.image_card.symm)
    Finset.subset_union_right (Finset.union_subset_union_right hAB) Finset.subset_union_right
    (Finset.union_subset_union_left Finset.subset_union_left) hu hunit
  refine ⟨A.up v', mulHom A hΔ, j ≫ homOf (A := (fibreSite S hS A).up v)
    (B := fibreSite S hS (A.up v')) (subset_refl _) hz ?_, ⟨subset_refl _, hAB, hΔ'⟩, ?_⟩
  · show A.weight + v' - (A.weight + v) = v' - v
    abel
  · rw [← Category.assoc, hj]
    refine hom_ext ?_
    rw [comp_fn, homOf_fn]
    exact (congrArg (· * z) (res_self _ u)).trans h.symm

/-- A section over an inverse image. -/
def cechSection (hS : S.Nonempty) {A : Site {n + 1}} (x : F.obj (fibreSite S hS A)) :
    ((cechSystem F).obj S).obj A := fun _ => x

theorem cechSection_apply (hS : S.Nonempty) {A : Site {n + 1}} (x : F.obj (fibreSite S hS A))
    (hS' : PLift S.Nonempty) : cechSection hS x hS' = x := rfl

/-- The maps of the sections over an inverse image. -/
theorem cechSystem_map_apply {A B : Site {n + 1}} (f : A ⟶ B) (x : ((cechSystem F).obj S).obj A)
    (hS : PLift S.Nonempty) : ((cechSystem F).obj S).map f x hS =
      F.map (fibreHom hS.down hS.down (subset_refl S) f) (x hS) := by
  show (if hT : S.Nonempty then (F.map (fibreHom hT hS.down _ f)).hom ∘ₗ LinearMap.proj ⟨hT⟩
    else 0) x = _
  rw [dif_pos hS.down]
  rfl

/-- The restriction to the intersection with further charts. -/
theorem cechSystem_trans_apply {T : Finset (Frame n)} (h : S ⊆ T) (hS : S.Nonempty)
    {A : Site {n + 1}} (x : ((cechSystem F).obj S).obj A) (hT : PLift T.Nonempty) :
    ((cechSystem F).map (homOfLE h)).app A x hT =
      F.map (fibreHom hS hT.down h (𝟙 A)) (x ⟨hS⟩) := by
  show (if hS : S.Nonempty then (F.map (fibreHom hS hT.down _ (𝟙 A))).hom ∘ₗ LinearMap.proj ⟨hS⟩
    else 0) x = _
  rw [dif_pos hS]
  rfl

/-- The sections over the inverse images are a quasi-coherent sheaf. -/
theorem IsQuasiCoherent.cechSystem (hF : IsQuasiCoherent F) (S : Finset (Frame n)) :
    IsQuasiCoherent ((cechSystem F).obj S) where
  linear {A B} c f g k hfg := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS => by
    show ((HilbertKTheory.cechSystem F).obj S).map k x hS =
      c • ((HilbertKTheory.cechSystem F).obj S).map f x hS +
        ((HilbertKTheory.cechSystem F).obj S).map g x hS
    rw [cechSystem_map_apply, cechSystem_map_apply, cechSystem_map_apply,
      hF.linear c (fibreHom hS.down hS.down (subset_refl S) f)
        (fibreHom hS.down hS.down (subset_refl S) g)]
    · rfl
    · show res _ (Hom.fn k) = c • res _ (Hom.fn f) + res _ (Hom.fn g)
      rw [hfg, map_add, map_smul]
  exists_eq {A B} ρ hρ y := by
    by_cases hS : S.Nonempty
    · obtain ⟨A₁, k₁, x, hk₁, hx⟩ := hF.exists_eq (ρ := fibreHom hS hS (subset_refl S) ρ)
        (by rw [← map_one (res _), ← hρ]; rfl) (y ⟨hS⟩)
      obtain ⟨A', k, l, hk, hl⟩ := exists_fibre_denominator hS (Hom.le ρ) hk₁
      refine ⟨A', k, cechSection hS (F.map l x), hk, fun f g h => funext fun hS => ?_⟩
      rw [cechSystem_map_apply, cechSystem_map_apply, cechSection_apply, map_map]
      refine hx _ _ ?_
      rw [← Category.assoc, hl, ← fibreHom_comp, ← fibreHom_comp, h]
    · exact ⟨A, 𝟙 A, fun hS' => (hS hS'.down).elim, ⟨subset_refl _, Hom.le ρ, by simp⟩,
        fun f g h => funext fun hS' => (hS hS'.down).elim⟩
  exists_map_eq_zero {A B} ρ hρ x hx := by
    by_cases hS : S.Nonempty
    · obtain ⟨A₁, k₁, hk₁, h0⟩ := hF.exists_map_eq_zero (ρ := fibreHom hS hS (subset_refl S) ρ)
        (by rw [← map_one (res _), ← hρ]; rfl) (x := x ⟨hS⟩) (by
          rw [← cechSystem_map_apply ρ x ⟨hS⟩, hx]
          rfl)
      obtain ⟨A', k, l, hk, hl⟩ := exists_fibre_denominator hS (Hom.le ρ) hk₁
      refine ⟨A', k, hk, funext fun hS => ?_⟩
      rw [cechSystem_map_apply, ← hl, ← map_map, h0, map_zero]
      rfl
    · exact ⟨A, 𝟙 A, ⟨subset_refl _, Hom.le ρ, by simp⟩, funext fun hS' => (hS hS'.down).elim⟩

/-- **The higher direct images of a quasi-coherent sheaf are quasi-coherent.** -/
theorem IsQuasiCoherent.directImage (hF : IsQuasiCoherent F) (i : ℕ) :
    IsQuasiCoherent (directImage i F) :=
  have h : ∀ j, IsQuasiCoherent (((FinsetComplex.complex (HilbertKTheory.cechSystem F)).X j)) :=
    fun _ => .pi fun _ => hF.cechSystem _
  .homology (h _) (h _) (h _)

end Supplements.HilbertKTheory

end
