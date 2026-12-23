/-
Homeomorphisms of the four-ball that are linear on the cones in its two halves.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Ball.SplitCap
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Splitting.ConicalExtension

/-!
# Cones in the two halves of the ball

The equatorial disc cuts the four-ball into two halves.  A homeomorphism of the sphere which keeps
the equator extends radially to the disc, and from the boundary of each half linearly to the
segments from the middle of its half axis.

## Main definitions

* `FurtherProofs.HaydenSundberg.conePoint`: a point on the segment from the apex of a half.

## Main results

* `FurtherProofs.HaydenSundberg.exists_extension_of_equator`
-/

open Set Metric Filter Function Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The point at the time `t` on the way to the point `x` from the apex in its half of the ball. -/
def conePoint (x : E4) (t : ℝ) : E4 :=
  poleAxis (if x 3 < 0 then -1 / 2 else 1 / 2) +
    t • (x - poleAxis (if x 3 < 0 then -1 / 2 else 1 / 2))

/-- The lower half of the ball for `s = -1` and the upper one for `s = 1`. -/
private def halfBall (s : ℝ) : Set E4 := {x | ‖x‖ ≤ 1 ∧ 0 ≤ s * x 3}

private theorem continuous_three : Continuous fun x : E4 => x 3 := by fun_prop

/-- The norm of a point of the last axis. -/
theorem norm_poleAxis (a : ℝ) : ‖poleAxis a‖ = |a| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, sq_abs]
  simp [poleAxis]

/-- Homeomorphisms of the ball which keep a half of it extend linearly from the boundary of the half
to its cones. -/
private theorem exists_halfCone {s : ℝ} (hs : s = 1 ∨ s = -1) (P : E4 ≃ₜ E4)
    (hP : P '' halfBall s = halfBall s) :
    ∃ G : E4 ≃ₜ E4, G '' halfBall s = halfBall s ∧ ∀ x ∈ halfBall s, ‖x‖ = 1 ∨ x 3 = 0 →
      ∀ t ∈ Icc (0 : ℝ) 1, G (poleAxis (s / 2) + t • (x - poleAxis (s / 2))) =
        poleAxis (s / 2) + t • (P x - poleAxis (s / 2)) := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc : Continuous fun x : E4 => s * x 3 := continuous_const.mul continuous_three
  have heq : halfBall s = closedBall 0 1 ∩ {x | 0 ≤ s * x 3} := by
    ext x
    simp [halfBall]
  have hconv : Convex ℝ {x : E4 | 0 ≤ s * x 3} := by
    intro x hx y hy a b ha hb _
    show 0 ≤ s * (a • x + b • y) 3
    have h1 : 0 ≤ a * (s * x 3) := mul_nonneg ha hx
    have h2 : 0 ≤ b * (s * y 3) := mul_nonneg hb hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hint : interior (halfBall s) = ball 0 1 ∩ {x | 0 < s * x 3} := by
    rw [heq, interior_inter, interior_closedBall _ one_ne_zero]
    congr 1
    refine Subset.antisymm (fun x hx => ?_)
      (interior_maximal (fun x (hx : 0 < s * x 3) => hx.le) (isOpen_lt continuous_const hc))
    have hv : Tendsto (fun r : ℝ => x + r • poleAxis (-s)) (𝓝[>] 0) (𝓝 x) := by
      refine (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr0⟩ := ((hv.eventually_mem (mem_interior_iff_mem_nhds.1 hx)).and
      self_mem_nhdsWithin).exists
    have h3 : (x + r • poleAxis (-s)) 3 = x 3 - r * s := by simp [poleAxis, sub_eq_add_neg]
    have h4 : 0 ≤ s * (x 3 - r * s) := h3 ▸ hr
    show 0 < s * x 3
    nlinarith [show 0 < r from hr0]
  obtain ⟨G, hG, hGt⟩ := exists_conical (K := halfBall s) (a := poleAxis (s / 2))
    (heq ▸ (convex_closedBall _ _).inter hconv)
    (heq ▸ isClosed_closedBall.inter (isClosed_le continuous_const hc))
    (heq ▸ isBounded_closedBall.subset inter_subset_left) (by
      rw [hint]
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_poleAxis]
        rcases hs with rfl | rfl <;> norm_num
      · show 0 < s * (poleAxis (s / 2)) 3
        rw [show (poleAxis (s / 2)) 3 = s / 2 from rfl]
        linarith) P hP
  refine ⟨G, hG, fun x hx h => hGt x ⟨subset_closure hx, fun hi => ?_⟩⟩
  rw [hint] at hi
  rcases h with h | h
  · exact (mem_ball_zero_iff.1 hi.1).ne h
  · exact (show 0 < s * x 3 from hi.2).ne' (by rw [h, mul_zero])

/-- A homeomorphism of the sphere which keeps its two halves extends to the ball, linearly on the
cones in the two halves. -/
private theorem exists_extension_of_sign {g : S3 ≃ₜ S3}
    (hg : ∀ u : S3, ((g u : E4) 3 < 0 ↔ (u : E4) 3 < 0) ∧ (0 < (g u : E4) 3 ↔ 0 < (u : E4) 3)) :
    ∃ G : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1, ∀ (x : closedBall (0 : E4) 1) (u : S3),
      ∀ t ∈ Icc (0 : ℝ) 1, (x : E4) = conePoint u t → (G x : E4) = conePoint (g u) t := by
  classical
  set P := Homeomorph.radialExtension g
  have hPn : ∀ x, ‖P x‖ = ‖x‖ := Homeomorph.norm_radialExtension g
  have hPu : ∀ (u : S3) (r : ℝ), 0 ≤ r → P (r • (u : E4)) = r • (g u : E4) := fun u r hr =>
    cone_smul g u hr
  have hP3 : ∀ x, ((P x) 3 < 0 ↔ x 3 < 0) ∧ (0 < (P x) 3 ↔ 0 < x 3) := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [show P 0 = 0 from Homeomorph.radialFun_zero g]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have hn := norm_pos_iff.2 hx
      let u : S3 := Homeomorph.unitDir x hx
      have hu : ‖x‖ • (u : E4) = x := by
        show ‖x‖ • ‖x‖⁻¹ • x = x
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have h1 := hPu u ‖x‖ hn.le
      rw [hu] at h1
      have h2 : x 3 = ‖x‖ * (u : E4) 3 := congrArg (· 3) hu.symm
      have h3 : (P x) 3 = ‖x‖ * (g u : E4) 3 := congrArg (· 3) h1
      rw [h2, h3, mul_pos_iff_of_pos_left hn, mul_pos_iff_of_pos_left hn, ← neg_pos, ← neg_pos,
        ← mul_neg, ← mul_neg, mul_pos_iff_of_pos_left hn, mul_pos_iff_of_pos_left hn, neg_pos,
        neg_pos]
      exact hg u
  have hhalf : ∀ s : ℝ, s = 1 ∨ s = -1 → P '' halfBall s = halfBall s := fun s hs => by
    ext y
    rw [← P.apply_symm_apply y, P.injective.mem_set_image]
    obtain ⟨h1, h2⟩ := hP3 (P.symm y)
    refine and_congr (by rw [hPn]) ?_
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul, ← not_lt, ← not_lt, h1]
    · rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg, ← not_lt, ← not_lt, h2]
  obtain ⟨G, hG, hGt⟩ := exists_halfCone (.inl rfl) P (hhalf 1 (.inl rfl))
  obtain ⟨G', hG', hGt'⟩ := exists_halfCone (.inr rfl) P (hhalf (-1) (.inr rfl))
  have hup : ∀ x : E4, x ∈ halfBall 1 ↔ ‖x‖ ≤ 1 ∧ 0 ≤ x 3 := fun x => by simp [halfBall]
  have hlow : ∀ x : E4, x ∈ halfBall (-1) ↔ ‖x‖ ≤ 1 ∧ x 3 ≤ 0 := fun x => by simp [halfBall]
  have hGm : ∀ x, G x ∈ halfBall 1 ↔ x ∈ halfBall 1 := fun x => by
    conv_lhs => rw [← hG, G.injective.mem_set_image]
  have hGm' : ∀ x, G' x ∈ halfBall (-1) ↔ x ∈ halfBall (-1) := fun x => by
    conv_lhs => rw [← hG', G'.injective.mem_set_image]
  have hz : ∀ x : E4, ‖x‖ ≤ 1 → x 3 = 0 → G x = P x ∧ G' x = P x := fun x hx h => by
    have h1 := hGt x ((hup x).2 ⟨hx, h.ge⟩) (.inr h) 1 ⟨zero_le_one, le_rfl⟩
    have h2 := hGt' x ((hlow x).2 ⟨hx, h.le⟩) (.inr h) 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_smul, add_sub_cancel] at h1 h2
    exact ⟨h1, h2⟩
  let F : closedBall (0 : E4) 1 → E4 := fun x => if (x : E4) 3 ≤ 0 then G' x else G x
  have hn : ∀ x : closedBall (0 : E4) 1, ‖(x : E4)‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 x.2
  have hF : Continuous F := Continuous.if_le (by fun_prop) (by fun_prop)
    (continuous_three.comp continuous_subtype_val) continuous_const fun x hx => by
      rw [(hz x (hn x) hx).1, (hz x (hn x) hx).2]
  have hFl : ∀ x : closedBall (0 : E4) 1, (x : E4) 3 ≤ 0 → F x = G' x := fun x hx => if_pos hx
  have hFu : ∀ x : closedBall (0 : E4) 1, 0 ≤ (x : E4) 3 → F x = G x := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · rw [hFl x h.ge, (hz x (hn x) h.symm).1, (hz x (hn x) h.symm).2]
    · exact if_neg h.not_ge
  have hFn : ∀ x, F x ∈ closedBall (0 : E4) 1 := fun x => by
    rw [mem_closedBall_zero_iff]
    rcases le_total ((x : E4) 3) 0 with h | h
    · exact hFl x h ▸ ((hGm' x).2 ((hlow x).2 ⟨hn x, h⟩)).1
    · exact hFu x h ▸ ((hGm x).2 ((hup x).2 ⟨hn x, h⟩)).1
  have key : ∀ x y : closedBall (0 : E4) 1, (x : E4) 3 ≤ 0 → 0 ≤ (y : E4) 3 → F x = F y →
      x = y := fun x y hx hy hxy => by
    rw [hFl x hx, hFu y hy] at hxy
    have h1 := (hlow _).1 ((hGm' x).2 ((hlow x).2 ⟨hn x, hx⟩))
    have h2 := (hup _).1 ((hGm y).2 ((hup y).2 ⟨hn y, hy⟩))
    obtain ⟨w, hw⟩ := P.surjective (G y)
    have h3 := hP3 w
    rw [hw] at h3
    have hw3 : w 3 = 0 := le_antisymm
      (not_lt.1 (h3.2.not.1 (not_lt.2 (hxy ▸ h1.2)))) (not_lt.1 (h3.1.not.1 (not_lt.2 h2.2)))
    obtain ⟨h4, h5⟩ := hz w (hPn w ▸ hw ▸ h2.1) hw3
    exact Subtype.ext ((G'.injective (hxy.trans (hw.symm.trans h5.symm))).trans
      (G.injective (hw.symm.trans h4.symm)).symm)
  have hb : Bijective fun x => (⟨F x, hFn x⟩ : closedBall (0 : E4) 1) := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have hxy' : F x = F y := congrArg Subtype.val hxy
      rcases le_total ((x : E4) 3) 0 with h | h <;> rcases le_total ((y : E4) 3) 0 with h' | h'
      · exact Subtype.ext (G'.injective (by rw [← hFl x h, ← hFl y h', hxy']))
      · exact key x y h h' hxy'
      · exact (key y x h' h hxy'.symm).symm
      · exact Subtype.ext (G.injective (by rw [← hFu x h, ← hFu y h', hxy']))
    · rcases le_total ((y : E4) 3) 0 with h | h
      · obtain ⟨x, hx, hxy⟩ := hG'.superset ((hlow y).2 ⟨hn y, h⟩)
        rw [hlow] at hx
        exact ⟨⟨x, mem_closedBall_zero_iff.2 hx.1⟩, Subtype.ext ((hFl _ hx.2).trans hxy)⟩
      · obtain ⟨x, hx, hxy⟩ := hG.superset ((hup y).2 ⟨hn y, h⟩)
        rw [hup] at hx
        exact ⟨⟨x, mem_closedBall_zero_iff.2 hx.1⟩, Subtype.ext ((hFu _ hx.2).trans hxy)⟩
  have : CompactSpace (closedBall (0 : E4) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine ⟨(show Continuous (Equiv.ofBijective _ hb) from hF.subtype_mk hFn).homeoOfEquivCompactToT2,
    fun x u t ht hx => ?_⟩
  show F x = _
  have hu1 := mem_sphere_zero_iff_norm.1 u.2
  have hPu1 : P u = g u := by simpa using hPu u 1 zero_le_one
  rcases lt_or_ge ((u : E4) 3) 0 with h | h
  · rw [conePoint, if_pos h] at hx
    rw [conePoint, if_pos ((hg u).1.2 h), hFl x, hx, ← hPu1]
    · exact hGt' u ((hlow u).2 ⟨hu1.le, h.le⟩) (.inl hu1) t ht
    · have h3 : (x : E4) 3 = -1 / 2 + t * ((u : E4) 3 - -1 / 2) := congrArg (· 3) hx
      rw [h3]
      nlinarith [ht.1, ht.2]
  · rw [conePoint, if_neg h.not_gt] at hx
    rw [conePoint, if_neg fun h' => h.not_gt ((hg u).1.1 h'), hFu x, hx, ← hPu1]
    · exact hGt u ((hup u).2 ⟨hu1.le, h⟩) (.inl hu1) t ht
    · have h3 : (x : E4) 3 = 1 / 2 + t * ((u : E4) 3 - 1 / 2) := congrArg (· 3) hx
      rw [h3]
      nlinarith [ht.1, ht.2]

/-- At the end of the way is the point of the sphere. -/
theorem conePoint_one (x : E4) : conePoint x 1 = x := by simp [conePoint]

/-- A homeomorphism of the sphere which keeps its two halves, or exchanges them, extends to the
ball, linearly on the cones in the two halves. -/
theorem exists_extension_of_equator {g : S3 ≃ₜ S3}
    (hg : (∀ u : S3, ((g u : E4) 3 < 0 ↔ (u : E4) 3 < 0) ∧ (0 < (g u : E4) 3 ↔ 0 < (u : E4) 3)) ∨
      ∀ u : S3, ((g u : E4) 3 < 0 ↔ 0 < (u : E4) 3) ∧ (0 < (g u : E4) 3 ↔ (u : E4) 3 < 0)) :
    ∃ G : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1,
      (∀ (x : closedBall (0 : E4) 1) (u : S3), (x : E4) = u → (G x : E4) = g u) ∧
      ∀ (x : closedBall (0 : E4) 1) (u : S3), (u : E4) 3 ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
        (x : E4) = conePoint u t → (G x : E4) = conePoint (g u) t := by
  rcases hg with hg | hg
  · obtain ⟨G, hG⟩ := exists_extension_of_sign hg
    refine ⟨G, fun x u hx => ?_, fun x u _ t ht hx => hG x u t ht hx⟩
    rw [hG x u 1 ⟨zero_le_one, le_rfl⟩ (hx.trans (conePoint_one _).symm), conePoint_one]
  · let ρ : E4 ≃ₗᵢ[ℝ] E4 := LinearIsometryEquiv.piLpCongrRight 2 fun i =>
      if i = 3 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
    have hρ3 : ∀ x, (ρ x) 3 = -x 3 := fun x => by simp [ρ]
    have hρρ : ∀ x, ρ (ρ x) = x := fun x => by
      ext i
      by_cases hi : i = 3 <;> simp [ρ, hi]
    have hρa : ∀ a, ρ (poleAxis a) = poleAxis (-a) := fun a => by
      ext i
      fin_cases i <;> simp [ρ, poleAxis]
    have hρc : ∀ (y : E4) (t : ℝ), y 3 ≠ 0 → ρ (conePoint (ρ y) t) = conePoint y t := by
      intro y t hy
      have h1 : (-if (ρ y) 3 < 0 then -1 / 2 else 1 / 2 : ℝ) =
          if y 3 < 0 then -1 / 2 else 1 / 2 := by
        rw [hρ3]
        rcases hy.lt_or_gt with h | h
        · rw [if_neg (by linarith), if_pos h]
          norm_num
        · rw [if_pos (by linarith), if_neg h.not_gt]
          norm_num
      rw [conePoint, map_add, map_smul, map_sub, hρa, hρρ, h1, conePoint]
    let ρS : S3 ≃ₜ S3 := ρ.toHomeomorph.subtype fun x => by simp
    let ρB : closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1 :=
      ρ.toHomeomorph.subtype fun x => by simp
    have hρS : ∀ u, (ρS u : E4) = ρ u := fun _ => rfl
    have hρB : ∀ x, (ρB x : E4) = ρ x := fun _ => rfl
    obtain ⟨G, hG⟩ := exists_extension_of_sign (g := g.trans ρS) fun u => by
      show ((ρ (g u)) 3 < 0 ↔ _) ∧ (0 < (ρ (g u)) 3 ↔ _)
      rw [hρ3, neg_lt_zero, neg_pos]
      exact ⟨(hg u).2, (hg u).1⟩
    refine ⟨G.trans ρB, fun x u hx => ?_, fun x u hu t ht hx => ?_⟩
    · show ρ (G x) = _
      rw [hG x u 1 ⟨zero_le_one, le_rfl⟩ (hx.trans (conePoint_one _).symm), conePoint_one]
      exact hρρ _
    · show ρ (G x) = _
      rw [hG x u t ht hx]
      refine hρc _ _ fun h => ?_
      rcases hu.lt_or_gt with h' | h'
      · exact ((hg u).2.2 h').ne' h
      · exact ((hg u).1.2 h').ne h

end FurtherProofs.HaydenSundberg
