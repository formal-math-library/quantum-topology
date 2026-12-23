import Canon.Lemmas.Coxeter.ArtinKPiOne.TitsInterior
import Mathlib.Analysis.Convex.Topology

/-!
# The Tits cone is convex

* `GarsideBaxter.convex_titsCone`: the Tits cone is convex.
* `GarsideBaxter.smul_mem_interior_titsCone`, `GarsideBaxter.add_mem_interior_titsCone`: its
  interior is a cone, closed under addition.
-/

open CoxeterMatrix Set

namespace GarsideBaxter

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- The segment from a non-negative form to a form of the Tits cone lies in the cone: past the
point where it leaves the chamber, the reflection in the wall crossed there shortens the element
that brings its end into the chamber. -/
theorem segment_subset_titsCone (w : M.Group) {x y : B → ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ M.dualTitsRepresentation w y) : segment ℝ x y ⊆ M.titsCone := by
  induction hn : M.toCoxeterSystem.length w using Nat.strong_induction_on generalizing w x y with
  | _ n ih =>
    have hpos : ∀ z : B → ℝ, 0 ≤ z → z ∈ M.titsCone :=
      fun z hz => M.mem_titsCone_iff.2 ⟨1, by simpa using hz⟩
    rcases eq_empty_or_nonempty {s | y s < 0} with hneg | hneg
    · have hy0 : 0 ≤ y := fun s => not_lt.1 fun hs => (hneg ▸ mem_ofPred.2 hs : s ∈ (∅ : Set B))
      exact fun z hz => hpos z ((convex_Ici (0 : B → ℝ)).segment_subset hx hy0 hz)
    obtain ⟨s, hs, hmin⟩ :=
      ({s | y s < 0} : Set B).exists_min_image (fun r => x r / (x r - y r)) (toFinite _) hneg
    have hs' : y s < 0 := hs
    set t := x s / (x s - y s) with ht
    have hd : 0 < x s - y s := sub_pos.2 (hs'.trans_le (hx s))
    have ht0 : 0 ≤ t := div_nonneg (hx s) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).2 (by linarith)
    set z := (1 - t) • x + t • y with hz
    have hz0 : z s = 0 := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]
      field_simp
      ring
    have hznn : 0 ≤ z := fun r => by
      have hxr : (0 : ℝ) ≤ x r := hx r
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rcases lt_or_ge (y r) 0 with hr | hr
      · have h := hmin r hr
        have hdr : 0 < x r - y r := sub_pos.2 (hr.trans_le hxr)
        rw [le_div_iff₀ hdr] at h
        nlinarith
      · exact add_nonneg (mul_nonneg (sub_nonneg.2 ht1) hxr) (mul_nonneg ht0 hr)
    set g := M.dualTitsRepresentation (M.simple s) with hg
    have hgz : g z = z := by
      funext r
      simp [hg, M.dualTitsRepresentation_simple_apply', hz0]
    have hsq : M.simple s * M.simple s = 1 := by
      rw [← M.toCoxeterSystem_simple, M.toCoxeterSystem.simple_mul_simple_self]
    have hgg : ∀ v, g (g v) = v := fun v => by
      simp [hg, ← Module.End.mul_apply, ← map_mul, hsq]
    have hdesc : M.toCoxeterSystem.IsRightDescent w s := by
      by_contra h
      have hroot := M.root_nonneg w⁻¹ s (mt M.toCoxeterSystem.isLeftDescent_inv_iff.1 h)
      have hy' : 0 ≤ M.dualTitsRepresentation w⁻¹ (M.dualTitsRepresentation w y) s := by
        rw [M.dualTitsRepresentation_apply]
        exact Finset.sum_nonneg fun r _ => mul_nonneg (hroot r) (hy r)
      simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply] at hy'
      exact absurd hs' (not_lt.2 hy')
    have hlt : M.toCoxeterSystem.length (w * M.simple s) < n := by
      have h := M.toCoxeterSystem.isRightDescent_iff.1 hdesc
      rw [M.toCoxeterSystem_simple] at h
      omega
    have hsub : segment ℝ z (g y) ⊆ M.titsCone :=
      ih _ hlt _ hznn (by
        simpa [hg, ← Module.End.mul_apply, ← map_mul, mul_assoc, hsq] using hy) rfl
    have hcross : segment ℝ z y ⊆ M.titsCone := fun v hv => by
      rw [← M.preimage_titsCone (M.simple s)]
      apply hsub
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
      exact ⟨a, b, ha, hb, hab, by simp [← hg, hgz]⟩
    intro v hv
    rw [segment_eq_image] at hv
    obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hv
    rcases le_total u t with hut | htu
    · refine hpos _ fun r => ?_
      have hzr : (0 : ℝ) ≤ (1 - t) * x r + t * y r := by simpa [hz] using hznn r
      have hxr : (0 : ℝ) ≤ x r := hx r
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rcases le_or_gt 0 (y r) with hr | hr
      · exact add_nonneg (mul_nonneg (by linarith) hxr) (mul_nonneg hu0 hr)
      · nlinarith [mul_nonneg (sub_nonneg.2 hut) (sub_nonneg.2 (hr.le.trans hxr))]
    · refine hcross ?_
      rcases ht1.eq_or_lt with h1 | h1
      · obtain rfl : u = 1 := le_antisymm hu1 (h1 ▸ htu)
        simpa using right_mem_segment ℝ z y
      rw [segment_eq_image]
      refine ⟨(u - t) / (1 - t), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      funext r
      have : 1 - t ≠ 0 := by linarith
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring

/-- The Tits cone is convex. -/
theorem convex_titsCone : Convex ℝ M.titsCone := by
  refine convex_iff_segment_subset.2 fun x hx y hy => ?_
  obtain ⟨v, hv⟩ := M.mem_titsCone_iff.1 hx
  obtain ⟨w, hw⟩ := M.mem_titsCone_iff.1 hy
  intro z hz
  rw [← M.preimage_titsCone v]
  refine segment_subset_titsCone M (w * v⁻¹) hv
    (y := M.dualTitsRepresentation v y)
    (by simpa [← Module.End.mul_apply, ← map_mul, mul_assoc] using hw) ?_
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  exact ⟨a, b, ha, hb, hab, by simp⟩

omit [Fintype B] [DecidableEq B] in
/-- The interior of the Tits cone is stable under positive multiples. -/
theorem smul_mem_interior_titsCone {x : B → ℝ} {a : ℝ} (ha : 0 < a)
    (hx : x ∈ interior M.titsCone) : a • x ∈ interior M.titsCone := by
  refine interior_maximal (t := (fun v => a⁻¹ • v) ⁻¹' interior M.titsCone) (fun v hv => ?_)
    (isOpen_interior.preimage (continuous_const_smul a⁻¹)) (by simpa [ha.ne'] using hx)
  obtain ⟨w, hw⟩ := M.mem_titsCone_iff.1 (interior_subset hv)
  refine M.mem_titsCone_iff.2 ⟨w, fun s => ?_⟩
  have h : 0 ≤ a⁻¹ * M.dualTitsRepresentation w v s := by simpa using hw s
  have h' := mul_nonneg ha.le h
  rwa [mul_inv_cancel_left₀ ha.ne'] at h'

/-- The interior of the Tits cone is closed under addition. -/
theorem add_mem_interior_titsCone {x y : B → ℝ} (hx : x ∈ interior M.titsCone)
    (hy : y ∈ interior M.titsCone) : x + y ∈ interior M.titsCone := by
  have h : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ interior M.titsCone :=
    (convex_titsCone M).interior hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 := smul_mem_interior_titsCone M (a := 2) (by norm_num) h
  simpa [smul_smul] using h2

end GarsideBaxter
