/-
The half-space without its origin, cut along the unit hemisphere.
-/
import Canon.Lemmas.Links3.Manifold3.PuncturedHalfSpace
import Canon.Published3.Manifold.GluedIn

/-!
# Cutting the half-space along the unit hemisphere

## Main results

* `Published3.HalfSpace.isGluedIn_halves`: if the unit hemisphere is removed from the half-space
  without its origin, and two half-spaces are glued in on its two sides, the result consists of
  these.
-/

open Function Manifold Metric Set UniversalPairing
open scoped ContDiff

namespace Published3.HalfSpace

/-- The half-space without its origin is cut along the unit hemisphere into two half-spaces.  The
hemisphere may be parametrised in any way. -/
theorem isGluedIn_halves {dir : EuclideanHalfSpace 3 → Disc} {d : Disc × ℝ → punctured}
    (hdir : ∀ x, (dir x : ℂ) = ⟨x.1 1, x.1 2⟩ / (‖x.1‖ + x.1 0 : ℝ))
    (hd : ∀ q, q.2 ≠ 0 → d q = thickHemisphere q)
    (hd0 : range (fun z => d (z, 0)) = range fun z => thickHemisphere (z, 0)) :
    IsGluedIn (𝓡∂ 3) (𝓡∂ 3) (𝓡∂ 3) (range fun z => d (z, 0)) {.inl 0, .inr 0}
      (Sum.elim (fun x => d (dir x, ‖x.1‖)) fun x => d (dir x, -‖x.1‖)) halves id := by
  let Z : Set (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) := {.inl 0, .inr 0}
  have hl : ∀ x, Sum.inl x ∉ Z ↔ x ≠ 0 := by simp [Z]
  have hr : ∀ x, Sum.inr x ∉ Z ↔ x ≠ 0 := by simp [Z]
  have h0 : ∀ x : EuclideanHalfSpace 3, x ≠ 0 → ‖x.1‖ ≠ 0 := fun x hx h =>
    hx (Subtype.ext (norm_eq_zero.1 h))
  have he : ∀ x, dir x = (halfPolar true x).1 := fun x =>
    Subtype.ext ((hdir x).trans (coe_halfPolar_fst true x).symm)
  have hv : ∀ x : EuclideanHalfSpace 3, x ≠ 0 → ∀ t ≠ 0,
      (d (dir x, t)).1 = radial (fun _ => Real.exp t) x := fun x hx t ht => by
    rw [hd _ ht, he, thickHemisphere_halfPolar hx]
  have hn : ∀ x, ∀ t ≠ 0, ‖(d (dir x, t)).1.1‖ = Real.exp t := fun x t ht => by
    rw [hd _ ht, norm_thickHemisphere]
  have hmem : ∀ y : punctured, y ∈ range (fun z => d (z, 0)) ↔ ‖y.1.1‖ = 1 := fun y => by
    rw [hd0, mem_range_thickHemisphere_iff]
  have hK : ∀ y : punctured, y ∉ range (fun z => d (z, 0)) → ‖y.1.1‖ ≠ 1 :=
    fun y => mt (hmem y).2
  refine
    { isClosed := ?_
      isLocalDiffeomorphOn := fun y => isLocalDiffeomorphAt_halves (hK y.1 y.2)
      injOn := fun y hy y' hy' h => ?_
      isLocalDiffeomorph := (Diffeomorph.refl (𝓡∂ 3) _ ∞).isLocalDiffeomorph
      injective := injective_id
      union_eq_univ := by simp
      mapsTo := ?_
      apply_eq_iff := ?_ }
  · rw [show range (fun z => d (z, 0)) = {y | ‖y.1.1‖ = 1} from Set.ext hmem]
    exact isClosed_eq (continuous_subtype_val.comp continuous_subtype_val).norm continuous_const
  · rcases hx : halves y with x | x
    · rw [hx, eq_comm, halves_eq_inl_iff (hK _ hy')] at h
      exact Subtype.ext (((halves_eq_inl_iff (hK _ hy)).1 hx).2.symm.trans h.2)
    · rw [hx, eq_comm, halves_eq_inr_iff (hK _ hy')] at h
      exact Subtype.ext (((halves_eq_inr_iff (hK _ hy)).1 hx).2.symm.trans h.2)
  · rintro (x | x) hx h <;> have h1 := (hmem _).1 h
    · have hx := h0 x ((hl x).1 hx)
      exact hx ((Real.exp_eq_one_iff _).1 ((hn x _ hx).symm.trans h1))
    · have hx := neg_ne_zero.2 (h0 x ((hr x).1 hx))
      exact hx ((Real.exp_eq_one_iff _).1 ((hn x _ hx).symm.trans h1))
  · rintro y hy (x | x)
    · refine (halves_eq_inl_iff (hK y hy)).trans (Iff.trans ?_ (and_congr_left' (hl x).symm))
      exact and_congr_right fun hx => (hv x hx ‖x.1‖ (h0 x hx)).symm ▸ Subtype.coe_inj
    · refine (halves_eq_inr_iff (hK y hy)).trans (Iff.trans ?_ (and_congr_left' (hr x).symm))
      exact and_congr_right fun hx =>
        (hv x hx (-‖x.1‖) (neg_ne_zero.2 (h0 x hx))).symm ▸ Subtype.coe_inj

end Published3.HalfSpace
