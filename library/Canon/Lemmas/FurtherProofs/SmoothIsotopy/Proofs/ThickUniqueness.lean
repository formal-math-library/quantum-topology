/-
Homeomorphisms supported in a thickened planar surface are isotopic to the identity there.
-/
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.ClosedPiece
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.PathClasses
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.ThickSurface

/-!
# Isotopies in a thickened planar domain

Every path between points of the edge of a thickened planar domain can be moved into the edge: the
domain is pushed across the plane onto the lower half of the edge, and the tracks across the domain
are moved in the plane to the rim.  So a homeomorphism supported in the thickened domain fixes the
path classes of the edge and is isotopic to the identity inside.

## Main results

* `FurtherProofs.SmoothIsotopy.IsPlanarDomain.isIsotopicToIdRel`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.SmoothIsotopy

open Canon Canon.Chartwise

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {e : E3} {π : E3 →L[ℝ] ℝ} {c κ δ : ℝ} {u : E3 → ℝ}

namespace IsPlanarDomain

/-- From every point over the domain a segment in the plane leads to the rim. -/
theorem exists_rim (hu : IsPlanarDomain e π c κ u) (he : π e = 1) (hκ : 0 ≤ κ) {w : E3}
    (hw : π w = 0) (hw0 : w ≠ 0) {p : E3} (hp : 0 ≤ u p) :
    ∃ T : ℝ, 0 ≤ T ∧ u (p + T • w) = 0 ∧ ∀ t ∈ Icc 0 T, 0 ≤ u (p + t • w) := by
  have hc : Continuous fun t : ℝ => u (p + t • w) := hu.contDiff.continuous.comp (by fun_prop)
  obtain ⟨t₁, ht₁, h₁⟩ : ∃ t₁ : ℝ, 0 ≤ t₁ ∧ u (p + t₁ • w) ≤ 0 := by
    by_contra! hall
    obtain ⟨R, hR⟩ := hu.isCompact.isBounded.exists_norm_le
    set q := p + (c - π p) • e
    have hq : ∀ t : ℝ, 0 ≤ t → ‖q + t • w‖ ≤ R := fun t ht => hR _ ⟨by
      rw [show q + t • w = p + t • w + (c - π p) • e by simp only [q]; abel, hu.apply_add_smul]
      linarith [hall t ht], by simp [q, he, hw]⟩
    have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h := hq ((R + ‖q‖ + 1) / ‖w‖) (by
      have := (norm_nonneg _).trans (hq 0 le_rfl)
      positivity)
    have h2 := norm_sub_norm_le (((R + ‖q‖ + 1) / ‖w‖) • w) (-q)
    rw [norm_smul, norm_neg, sub_neg_eq_add, add_comm _ q, norm_div, norm_norm,
      div_mul_cancel₀ _ hw'.ne', Real.norm_eq_abs] at h2
    linarith [le_abs_self (R + ‖q‖ + 1)]
  have hz : (Icc 0 t₁ ∩ {t | u (p + t • w) = 0}).Nonempty := by
    obtain ⟨t, ht, h0⟩ := intermediate_value_Icc' ht₁ hc.continuousOn
      (show (0 : ℝ) ∈ Icc (u (p + t₁ • w)) (u (p + (0 : ℝ) • w)) from ⟨h₁, by simpa using hp⟩)
    exact ⟨t, ht, h0⟩
  obtain ⟨T, hT, hmin⟩ :=
    (isCompact_Icc.inter_right (isClosed_eq hc continuous_const)).exists_isLeast hz
  refine ⟨T, hT.1.1, hT.2, fun t ht => not_lt.1 fun hneg => ?_⟩
  obtain ⟨s, hs, h0⟩ := intermediate_value_Icc' ht.1 hc.continuousOn
    (show (0 : ℝ) ∈ Icc (u (p + t • w)) (u (p + (0 : ℝ) • w)) from ⟨hneg.le, by simpa using hp⟩)
  have h1 := hmin ⟨⟨hs.1, hs.2.trans (ht.2.trans hT.1.2)⟩, h0⟩
  have h2 : t = T := le_antisymm ht.2 (h1.trans hs.2)
  exact hneg.ne (h2 ▸ hT.2)

/-- The height above a point of the domain. -/
theorem thick_add_smul (hu : IsPlanarDomain e π c κ u) (he : π e = 1) (p : E3) (s : ℝ) :
    thick π c δ u (p + s • e) = u p - ((π p - c + s) / δ) ^ 2 := by
  rw [thick, hu.apply_add_smul, map_add, map_smul, he, smul_eq_mul, mul_one, add_sub_right_comm]

/-- Every path between points of the edge of the thickened domain can be moved into the edge. -/
theorem runsIn_edge (hu : IsPlanarDomain e π c κ u) (he : π e = 1) (hκ : 0 ≤ κ) (hδ : 0 < δ)
    {w : E3} (hw : π w = 0) (hw0 : w ≠ 0) {x y : {p // 0 ≤ thick π c δ u p}}
    (hx : thick π c δ u x = 0) (hy : thick π c δ u y = 0) (p : Path x y) :
    RunsIn {x : {p // 0 ≤ thick π c δ u p} | thick π c δ u x = 0}
      (Path.Homotopic.Quotient.mk p) := by
  have huc := hu.contDiff.continuous
  have hsq : ∀ x : {p // 0 ≤ thick π c δ u p}, ((π x - c) / δ) ^ 2 ≤ u x := fun x =>
    sub_nonneg.1 x.2
  have hu0 : ∀ x : {p // 0 ≤ thick π c δ u p}, 0 ≤ u x := fun x => (sq_nonneg _).trans (hsq x)
  let k : I × {p // 0 ≤ thick π c δ u p} → E3 := fun q =>
    q.2 + (-(q.1 : ℝ) * (π q.2 - c + δ * √(u q.2))) • e
  have hk : Continuous k := by fun_prop
  have hkt : ∀ q, thick π c δ u (k q) =
      u q.2 - ((1 - q.1 : ℝ) * ((π q.2 - c) / δ) - q.1 * √(u q.2)) ^ 2 := fun q => by
    rw [hu.thick_add_smul he]
    congr 2
    field_simp
    ring
  have hk0 : ∀ q, 0 ≤ thick π c δ u (k q) := fun q => by
    rw [hkt, sub_nonneg]
    have h1 := abs_le.1 (Real.abs_le_sqrt (hsq q.2))
    have h2 := q.1.2.1
    have h3 : (0 : ℝ) ≤ 1 - q.1 := sub_nonneg.2 q.1.2.2
    have h4 := Real.sqrt_nonneg (u q.2)
    refine (sq_le_sq' ?_ ?_).trans_eq (Real.sq_sqrt (hu0 q.2))
    · nlinarith [mul_le_mul_of_nonneg_left h1.1 h3]
    · nlinarith [mul_le_mul_of_nonneg_left h1.2 h3, mul_nonneg h2 h4]
  let R : C({p // 0 ≤ thick π c δ u p}, {p // 0 ≤ thick π c δ u p}) :=
    ⟨fun x => ⟨k (1, x), hk0 _⟩, by fun_prop⟩
  let K : (ContinuousMap.id _).Homotopy R :=
    ⟨⟨fun q => ⟨k q, hk0 q⟩, by fun_prop⟩, fun x => Subtype.ext (by simp [k]), fun x => rfl⟩
  refine runsIn_of_homotopy K (fun x => ?_) (fun x hx => ?_) hx hy p
  · show thick π c δ u (k (1, x)) = 0
    rw [hkt]
    simp [Real.sq_sqrt (hu0 x)]
  have hx' : ((π x - c) / δ) ^ 2 = u x := (sub_eq_zero.1 hx).symm
  have hcases : π x - c = δ * √(u x) ∨ π x - c = -(δ * √(u x)) := by
    rw [← hx', Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hδ, mul_div_cancel₀ _ hδ.ne']
    exact (eq_or_eq_neg_of_abs_eq rfl)
  rcases hcases with htop | hbot
  · obtain ⟨T, hT, hT0, hTpos⟩ := hu.exists_rim he hκ hw hw0 (hu0 x)
    have hm : ∀ τ : I, 0 ≤ u (x + (τ * T) • w) := fun τ =>
      hTpos _ ⟨mul_nonneg τ.2.1 hT, mul_le_of_le_one_left hT τ.2.2⟩
    let f : I × I → E3 := fun q => x + (q.1 * T) • w +
      ((1 - 2 * (q.2 : ℝ)) * (δ * √(u (x + (q.1 * T) • w))) - (π x - c)) • e
    have hf : Continuous f := by fun_prop
    have hft : ∀ q, thick π c δ u (f q) =
        (1 - (1 - 2 * (q.2 : ℝ)) ^ 2) * u (x + (q.1 * T) • w) := fun q => by
      rw [hu.thick_add_smul he, map_add, map_smul, hw, smul_zero, add_zero,
        add_sub_cancel, ← mul_assoc, mul_comm _ δ, mul_assoc, mul_div_cancel_left₀ _ hδ.ne',
        mul_pow, Real.sq_sqrt (hm q.1)]
      ring
    let F : C(I × I, {p // 0 ≤ thick π c δ u p}) := ⟨fun q => ⟨f q, by
      rw [hft]
      refine mul_nonneg ?_ (hm q.1)
      nlinarith [q.2.2.1, q.2.2.2]⟩, by fun_prop⟩
    refine runsIn_of_square F (fun τ => ?_) (fun τ => ?_) (fun s => ?_) _ fun s => ?_
    · show thick π c δ u (f (τ, 0)) = 0
      simp [hft]
    · show thick π c δ u (f (τ, 1)) = 0
      rw [hft]
      norm_num
    · show thick π c δ u (f (1, s)) = 0
      simp [hft, hT0]
    · refine Subtype.ext ?_
      show k (s, x) = f (0, s)
      simp only [k, f, htop]
      simp only [Icc.coe_zero, zero_mul, zero_smul, add_zero]
      congr 2
      ring
  · refine ⟨_, fun s => ?_, rfl⟩
    show thick π c δ u (k (s, x)) = 0
    simpa [k, hbot] using hx

/-- **Uniqueness.** A homeomorphism of space supported in a thickened planar domain is isotopic to
the identity inside the domain. -/
theorem isIsotopicToIdRel (hu : IsPlanarDomain e π c κ u) (he : π e = 1) (hκ : 0 < κ) (hδ : 0 < δ)
    {w : E3} (hw : π w = 0) (hw0 : w ≠ 0) (g : E3 ≃ₜ E3)
    (hg : ∀ p, thick π c δ u p ≤ 0 → g p = p) :
    IsIsotopicToIdRel {p | thick π c δ u p ≤ 0} g := by
  have hc : Continuous (thick π c δ u) :=
    (hu.isCompactSide_thick he hκ.le hδ).contMDiff.continuous
  have hmem : ∀ p, 0 ≤ thick π c δ u p ↔ 0 ≤ thick π c δ u (g p) := fun p => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra hn
    · rw [g.injective (hg _ (not_le.1 hn).le)] at hn
      exact hn h
    · rw [hg p (not_le.1 hn).le] at h
      exact hn h
  let g' : {p // 0 ≤ thick π c δ u p} ≃ₜ {p // 0 ≤ thick π c δ u p} := g.subtype hmem
  have h := isIsotopicallyRigid (hu.isCompactSide_thick he hκ.le hδ) hκ (hu.isCompact_thick he hδ)
    (hu.spheresBoundBalls_thick he) g' (fixesPathClasses_of_runsIn
      (fun x hx y hy p => hu.runsIn_edge he hκ.le hδ hw hw0 hx hy p)
      fun x hx => Subtype.ext (hg x (le_of_eq hx)))
  exact isIsotopicToIdRel_of_isClosed (S := {p | 0 ≤ thick π c δ u p})
    (T := {p | thick π c δ u p ≤ 0}) (isClosed_le continuous_const hc)
    (isClosed_le hc continuous_const) (eq_univ_of_forall fun p => le_total 0 (thick π c δ u p))
    (fun x hx => le_antisymm hx x.2) h (fun _ => rfl) hg

end IsPlanarDomain

end FurtherProofs.SmoothIsotopy

end
