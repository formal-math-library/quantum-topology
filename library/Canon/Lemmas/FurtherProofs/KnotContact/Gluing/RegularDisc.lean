/-
The discs near a regular disc are given by finitely many numbers.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.InverseFamilies
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.PairDiscs

/-!
# Coordinates near a regular disc

The pairs of a small section along a framed disc and of a small motion are a family with as many
parameters as there are equations, and the parameters are the values of the equations.  Their curves
are the discs near the given one with the same ends.

## Main results

* `KnotContact.Gluing.MarkedDisc.hasCoordinates`: the coordinates.
-/

open Set Filter Topology UpperHalfPlane Metric
open scoped ContDiff

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsConfined IsCurve IsEndDisc cylinderMaps)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {ι : Type*} {R : ℝ} {V : Cylinders ι}

/-- **Coordinates near a regular disc.**  The discs near a framed disc with the same ends are given
by as many numbers as there are equations. -/
theorem MarkedDisc.hasCoordinates (h : IsSetting 𝒯 L R V) (hR : IsConfined 𝒯 L R V)
    (hN : IsRetraction L N) {δ δ₀ : ℝ} (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hV : HasRate 𝒯 L R V δ₀)
    {k n : ℕ} (D : MarkedDisc k n)
    (hT : D.target ∈ 𝒯) (hD : D.IsSpread) (hmono : StrictMono D.point) {c : ι} {e : Fin k → ι}
    (hdisc : IsEndDisc D.target L R V D.point c e D.map) {m : ℕ} {C M : ℝ}
    (hf : D.closedPiece.IsFramed 𝒯 L N m C M (endWeight D.marks δ δ)) {u : HalfMap}
    (hu : ∀ z : ℍ, u z = D.map z) : HasCoordinates (cylinderMaps D.target L R V c e) u n := by
  have hcurve : IsCurve D.target.acs L upperHalf {z | ∀ i, z ≠ D.point i} D.map :=
    hdisc.isBoundedCurve.toIsCurve
  have hX : upperHalf \ (D.marks : Set ℂ) ⊆ {z | ∀ i, z ≠ D.point i} := fun z hz i hi =>
    hz.2 (hi ▸ D.point_mem_marks i)
  have hdef := D.eLpNorm_defect hN hdisc δ δ
  obtain ⟨κ, hκ, hκw⟩ := exists_le_endWeight D.nonempty_marks hδ.le
  obtain ⟨ρ, hρ, s, hs, M', hfam⟩ := exists_family (Q := Fin n) (U := Fin k × Fin 2 ⊕ Unit)
    h.isFamily h.isLagrangianCone hN m hκ C M
  obtain ⟨v, q, hvq, hqs, hvs⟩ := hfam D.target hT D.marks (Finset.univ.image D.point)
    (endWeight D.marks δ δ) D.map D.closedPiece.motion D.form hf.isAdmissible hf.isInvertible
    hf.isBoundedMap hκw hD.isMotion (fun a ha => by
      obtain ⟨i, rfl⟩ := ofReal_mem_marks.1 ha
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)) hf.norm_part_le hf.eLpNorm_part_le
    (by simp [hdef])
  obtain ⟨ρ₁, hρ₁, hpair⟩ := exists_isEndDisc h hR hN hδ D hT hD hmono hdisc
  obtain ⟨p, z, hz, hform⟩ := hD.exists_points
  have h0 (ζ : ℂ) (hζ : 0 < ζ.im) : ζ ∈ upperHalf \ (D.marks : Set ℂ) :=
    ⟨hζ.le, fun hζD => (isMarking.2 ζ hζD).not_gt hζ⟩
  choose l hl r hr hlr using fun i => exists_inverse_nearby h.isFamily h.isLagrangianCone hN hT
    (hdisc.contDiffOn.2 (z i) (z i).im_pos)
  -- the sizes
  obtain ⟨r₀, hr₀, hr₀r⟩ : ∃ r₀ > 0, ∀ i, r₀ ≤ r i := by
    have h1 : ∀ᶠ r₀ : ℝ in 𝓝[>] 0, ∀ i, r₀ ≤ r i := eventually_all.2 fun i => by
      filter_upwards [Ioo_mem_nhdsGT (hr i)] with r₀ h using h.2.le
    obtain ⟨r₀, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r₀, h3, h2⟩
  obtain ⟨r₁, hr₁, _, _, hchart⟩ := hN.exists_chart h.isFamily h.isLagrangianCone C
  set B := min (min ρ₁ (1 / 8)) (min r₀ r₁)
  have hB : 0 < B := by positivity
  set s₁ := min (s / 2) (B / max M' 1)
  have hs₁0 : 0 < s₁ := by positivity
  have hs₁s : s₁ < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  have hnear (y : Fin n → ℝ) (hy : ‖y‖ ≤ s₁) : IsNearby N D.target.acs D.marks
      (endWeight D.marks δ δ) D.map D.closedPiece.motion B (v y) (q y) := by
    obtain ⟨h1, -, -, h2⟩ := hvq y (hy.trans hs₁s.le)
    have h3 : M' * ‖y‖ ≤ B := by
      calc M' * ‖y‖ ≤ max M' 1 * (B / max M' 1) := by
            gcongr
            · exact le_max_left _ _
            · exact hy.trans (min_le_right _ _)
        _ = B := mul_div_cancel₀ _ (by positivity)
    obtain ⟨h4, h5⟩ := h2 ‖y‖ le_rfl (by simp [hdef])
    exact { h1 with
      norm_le := fun ζ hζ => (h4 ζ hζ).trans h3
      norm_part_le := fun ζ => (h5 ζ).trans h3 }
  have hsmall (y : Fin n → ℝ) (hy : ‖y‖ ≤ s₁) : D.closedPiece.motion.IsSmall (q y) := fun ζ =>
    ((hnear y hy).norm_part_le ζ).trans (((min_le_left _ _).trans (min_le_right _ _)).trans
      (by norm_num))
  -- the maps
  have key (y : Fin n → ℝ) : ∃ g : HalfMap, ‖y‖ ≤ s₁ → g ∈ cylinderMaps D.target L R V c e ∧
      ∀ ζ : ℂ, 0 < ζ.im → g.toComplex (D.closedPiece.motion.map (q y) ζ) =
        nearby N D.target.acs (D.map ζ) (v y ζ) := by
    by_cases hy : ‖y‖ ≤ s₁
    · obtain ⟨a, w, ha, hw, -, hwv⟩ := hpair D.target hT (eqOn_refl _ _) (v y) (q y)
        ((hnear y hy).mono ((min_le_left _ _).trans (min_le_left _ _)))
      refine ⟨⟨fun ζ : ℍ => w ζ, hw.contDiffOn.1.continuousOn.comp_continuous continuous_coe
        fun ζ => ζ.im_pos⟩, fun _ => ⟨⟨a, w, ha, hw, fun _ => rfl⟩, fun ζ hζ => ?_⟩⟩
      have h1 := hD.isMotion.im_map_pos (hsmall y hy) hζ
      rw [← hwv ζ (h0 ζ hζ)]
      exact HalfMap.toComplex_coe _ ⟨_, h1⟩
    · exact ⟨u, fun h => absurd h hy⟩
  choose g hg using key
  have hgz (y : Fin n → ℝ) (hy : ‖y‖ ≤ s₁) (i : Fin p) :
      g y (z i) = nearby N D.target.acs (D.map (z i)) (v y (z i)) := by
    rw [← (hg y hy).2 (z i) (z i).im_pos, hz, HalfMap.toComplex_coe]
  set f : (Fin p → Phase) → Fin n → ℝ := fun P j => ∑ i, D.form j (z i) (l i (P i))
  have hfv {P : Fin p → Phase} {ξ : ℂ → Vec} (hP : ∀ i, ‖ξ (z i)‖ ≤ r₀ ∧
      P i = nearby N D.target.acs (D.map (z i)) (ξ (z i))) (j : Fin n) :
      f P j = (D.form j).sum fun z ℓ => ℓ (ξ z) := by
    rw [hform]
    exact Finset.sum_congr rfl fun i _ => by
      rw [(hP i).2, hlr i _ ((hP i).1.trans (hr₀r i))]
  obtain ⟨ψ, hψ⟩ := hD.isMotion.exists_inverse
  have hball : ∀ᶠ y : Fin n → ℝ in 𝓝 0, ‖y‖ ≤ s₁ := by
    filter_upwards [closedBall_mem_nhds (0 : Fin n → ℝ) hs₁0] with y hy
    exact mem_closedBall_zero_iff.1 hy
  refine ⟨g, p, z, f, ?_, hball.mono fun y hy => (hg y hy).1, ⟨ball 0 s₁, ball_mem_nhds 0 hs₁0, ?_⟩,
    ?_, hball.mono fun y hy => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := (hvq 0 (by simpa using hs.le)).2.2.1 0 0
      (isNearby_zero hD.isMotion hcurve hX hρ.le) (by simp)
    ext1 ζ
    have h3 := (hg 0 (by simpa using hs₁0.le)).2 ζ ζ.im_pos
    rwa [← h2, hD.isMotion.map_zero, ← h1 (h0 ζ ζ.im_pos), HalfMap.toComplex_coe, Pi.zero_apply,
      nearby_zero, ← hu] at h3
  · have hO (y : Fin n → ℝ) (hy : ‖y‖ ≤ s₁) :
        q y ∈ interior {p | D.closedPiece.motion.IsSmall p} :=
      mem_interior_isSmall hf.norm_part_le fun ζ =>
        ((hnear y hy).norm_part_le ζ).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hΨ := hD.isMotion.contDiffOn_inverse (contDiff_discMotion hD.radius_pos
      (inv_pos.2 hD.radius_pos)) isOpen_interior (fun p hp => interior_subset hp) (ψ := ψ)
      fun p hp => ⟨(hψ p (interior_subset hp)).2.1, (hψ p (interior_subset hp)).2.2.2.1⟩
    set S : Set ((Fin n → ℝ) × ℂ) := ball 0 s₁ ×ˢ {w | 0 < w.im}
    have hS (a : (Fin n → ℝ) × ℂ) (ha : a ∈ S) : ‖a.1‖ ≤ s₁ := (mem_ball_zero_iff.1 ha.1).le
    have hψS (a : (Fin n → ℝ) × ℂ) (ha : a ∈ S) : 0 < (ψ (q a.1) a.2).im ∧
        D.closedPiece.motion.map (q a.1) (ψ (q a.1) a.2) = a.2 := by
      have h1 := hsmall a.1 (hS a ha)
      obtain ⟨-, h2, -, h3, -⟩ := hψ _ h1
      have h5 : a.2 ∈ upperHalf := le_of_lt (show 0 < a.2.im from ha.2)
      exact ⟨hD.isMotion.im_pos h1 (h2 h5) (by rw [h3 _ h5]; exact ha.2), h3 _ h5⟩
    have hb : ContDiffOn ℝ 1 (fun a : (Fin n → ℝ) × ℂ => ψ (q a.1) a.2) S :=
      (hΨ.of_le (by simp)).comp (((hqs.mono (ball_subset_ball hs₁s.le)).comp contDiffOn_fst
        fun a ha => ha.1).prodMk contDiffOn_snd) fun a ha => ⟨hO _ (hS a ha), ha.2⟩
    have hvb : ContDiffOn ℝ 1 (fun a : (Fin n → ℝ) × ℂ => v a.1 (ψ (q a.1) a.2)) S :=
      hvs.comp (contDiffOn_fst.prodMk hb) fun a ha =>
        ⟨ball_subset_ball hs₁s.le ha.1, (hψS a ha).1⟩
    have hub : ContDiffOn ℝ 1 (fun a : (Fin n → ℝ) × ℂ => D.map (ψ (q a.1) a.2)) S :=
      (hdisc.contDiffOn.1.of_le (by simp)).comp hb fun a ha => (hψS a ha).1
    refine ContDiffOn.congr (f := fun a : (Fin n → ℝ) × ℂ =>
      nearby N D.target.acs (D.map (ψ (q a.1) a.2)) (v a.1 (ψ (q a.1) a.2))) (fun a ha => ?_)
      fun a ha => ?_
    · have h1 := h0 _ (hψS a ha).1
      exact ContDiffAt.comp_contDiffWithinAt
        (g := fun a : Phase × Vec => nearby N D.target.acs a.1 a.2)
        (f := fun a : (Fin n → ℝ) × ℂ => (D.map (ψ (q a.1) a.2), v a.1 (ψ (q a.1) a.2))) a
        ((contDiffAt_nearby hN.contDiffOn (h.isFamily.contDiffOn_acs _ hT)
          (hf.isBoundedMap.fibre_ne_zero _ h1) ((hchart _ hT _ (hf.isBoundedMap.fibre_ne_zero _ h1)
            (hf.isBoundedMap.norm_le _ h1)).1 _ (((hnear a.1 (hS a ha)).norm_le _ h1).trans
              ((min_le_right _ _).trans (min_le_right _ _)))).1).of_le (by simp))
        ((hub a ha).prodMk (hvb a ha))
    · rw [← (hg a.1 (hS a ha)).2 _ (hψS a ha).1, (hψS a ha).2]
  · refine contDiffAt_pi.2 fun j => ContDiffAt.sum fun i _ => ?_
    refine (D.form j (z i)).contDiff.contDiffAt.comp _ (ContDiffAt.comp _ ?_
      (contDiff_apply ℝ Phase i).contDiffAt)
    have h1 : ContDiffAt ℝ 1 (l i) (D.map (z i)) := (hl i).of_le (by simp)
    rwa [← hu] at h1
  · ext1 j
    rw [hfv (ξ := v y) fun i => ⟨?_, hgz y hy i⟩, (hvq y (hy.trans hs₁s.le)).2.1]
    exact ((hnear y hy).norm_le _ (h0 _ (z i).im_pos)).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  · obtain ⟨A, hA⟩ := Finite.exists_le fun j => ∑ i, ‖D.form j (z i)‖
    have hA0 : 0 ≤ max A 0 := le_max_right _ _
    filter_upwards [eventually_isNearby h hN hδ₀ hV hT hD hmono hdisc hu
      (ρ := min ρ (min r₀ (s₁ / (max A 0 + 1)))) (by positivity)] with w hw
    obtain ⟨v', q', hn, hw⟩ := hw
    have hn0 (i : Fin p) := hn.norm_le _ (h0 _ (z i).im_pos)
    set y := f fun i => w (z i)
    have hy (j : Fin n) : y j = (D.form j).sum fun z ℓ => ℓ (v' z) :=
      hfv (fun i => ⟨(hn0 i).trans ((min_le_right _ _).trans (min_le_left _ _)), by
        rw [hw _ (z i).im_pos, hz, HalfMap.toComplex_coe]⟩) j
    have hys : ‖y‖ ≤ s₁ := by
      refine (pi_norm_le_iff_of_nonneg hs₁0.le).2 fun j => ?_
      rw [hy, hform]
      calc ‖∑ i, D.form j (z i) (v' (z i))‖ ≤ ∑ i, ‖D.form j (z i)‖ * (s₁ / (max A 0 + 1)) :=
            norm_sum_le_of_le _ fun i _ => (D.form j (z i)).le_opNorm_of_le
              ((hn0 i).trans ((min_le_right _ _).trans (min_le_right _ _)))
        _ ≤ (max A 0 + 1) * (s₁ / (max A 0 + 1)) := by
            rw [← Finset.sum_mul]
            gcongr
            linarith [hA j, le_max_left A 0]
        _ = s₁ := by field_simp
    obtain ⟨h1, rfl⟩ := (hvq y (hys.trans hs₁s.le)).2.2.1 v' q'
      (hn.mono (min_le_left _ _)) fun j => (hy j).symm
    obtain ⟨-, h2, -, h3, -⟩ := hψ _ (hsmall y hys)
    ext1 ζ
    have h4 := h3 ζ ζ.im_pos.le
    have h5 := hD.isMotion.im_pos (hsmall y hys) (h2 ζ.im_pos.le) (by rw [h4]; exact ζ.im_pos)
    have h6 := hw _ h5
    rw [h1 (h0 _ h5), ← (hg y hys).2 _ h5, h4, HalfMap.toComplex_coe, HalfMap.toComplex_coe] at h6
    exact h6.symm

end KnotContact.Gluing
