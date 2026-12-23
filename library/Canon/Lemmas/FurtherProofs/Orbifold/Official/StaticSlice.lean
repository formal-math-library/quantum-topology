/-
Isomorphisms of bifold bundles which do not depend on the time near a slice.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationCompatible
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StaticIso

/-!
# Isomorphisms which are static near a slice

Let two bundles over a bifold of dimension four be pulled back from a slice on a product piece.  An
isomorphism of them which is near one that does not depend on the time differs from the latter by
rotations near one.  There is a unit quaternion with positive real part over each of these, so a
gauge transformation of determinant one carries the first isomorphism to the second.

## Main definition

* `FurtherProofs.Orbifold.Official.partialLift`: unit quaternions between one and the quaternion
  over a rotation near one.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.exists_nearTurn`: the gauge transformation.
* `FurtherProofs.Orbifold.Official.IsPiece.eventually_norm_sub_lt`: isomorphisms which are locally
  near each other.
* `FurtherProofs.Orbifold.Official.IsPiece.exists_static`: isomorphisms may be made static near a
  slice.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.FrameHolonomy (isRotation_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame
open GaugeAnalysis (contDiffAt_of_liftsRotation continuousAt_positiveLift isRotation_mul
  mem_unitary_of_isRotation positiveLift positiveLift_eq positiveLift_spec)
open GaugeAnalysis.BifoldConnection (contDiff_star)
open FurtherProofs.InstantonKnot.Official (imAction_apply liftsRotation_quaternionTurn
  quaternionTurn quaternionTurn_eq)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- A unit quaternion between one and the positive one over a rotation near one. -/
def partialLift (s : ℝ) (R : End3) : ℍ[ℝ] :=
  ‖(1 - s) • (1 : ℍ[ℝ]) + s • positiveLift R‖⁻¹ • ((1 - s) • (1 : ℍ[ℝ]) + s • positiveLift R)

@[simp]
theorem partialLift_zero (R : End3) : partialLift 0 R = 1 := by
  simp [partialLift]

section

variable {R : End3} (hR : IsRotation R) (hn : ‖R - 1‖ < 1)
include hR hn

theorem partialLift_one : partialLift 1 R = positiveLift R := by
  simp [partialLift, (positiveLift_spec hR hn).1.1]

private theorem partialLift_ne_zero {s : ℝ} (hs : s ∈ Icc 0 1) :
    (1 - s) • (1 : ℍ[ℝ]) + s • positiveLift R ≠ 0 := fun h => by
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := (positiveLift_spec hR hn).2
  have h3 : (1 - s) + s * (positiveLift R).re = 0 := by simpa using h1
  rcases hs.1.eq_or_lt with h4 | h4
  · simp [← h4] at h3
  · nlinarith [mul_pos h4 h2, hs.2]

/-- The quaternions between are unit quaternions. -/
theorem norm_partialLift {s : ℝ} (hs : s ∈ Icc 0 1) : ‖partialLift s R‖ = 1 := by
  rw [partialLift, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (partialLift_ne_zero hR hn hs))]

/-- Changes of frames carry the quaternions between to such. -/
theorem quaternionTurn_partialLift {h : End3} (hh : IsRotation h) (s : ℝ) :
    quaternionTurn h (partialLift s R) = partialLift s (h * R * star h) := by
  have h1 := positiveLift_spec hR hn
  have h2 : positiveLift (h * R * star h) = quaternionTurn h (positiveLift R) := by
    refine positiveLift_eq (liftsRotation_quaternionTurn hh h1.1) ?_
    rw [quaternionTurn_eq hh]
    simpa [imAction_apply, im_re] using h1.2
  have h3 : quaternionTurn h ((1 - s) • (1 : ℍ[ℝ]) + s • positiveLift R) =
      (1 - s) • (1 : ℍ[ℝ]) + s • quaternionTurn h (positiveLift R) := by
    rw [map_add, map_smul, map_smul, quaternionTurn_apply_one hh]
  rw [partialLift, partialLift, map_smul, h2, ← h3, LinearIsometryEquiv.norm_map]

end

/-- The quaternions between depend smoothly on the rotation. -/
theorem contDiffAt_partialLift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {s : X → ℝ} {R : X → End3} (hs : ContDiffAt ℝ ∞ s x) (hs' : s x ∈ Icc 0 1)
    (hR : ContDiffAt ℝ ∞ R x) (hR' : ∀ᶠ y in 𝓝 x, IsRotation (R y)) (hn : ‖R x - 1‖ < 1) :
    ContDiffAt ℝ ∞ (fun y => partialLift (s y) (R y)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun y => positiveLift (R y)) x := by
    refine contDiffAt_of_liftsRotation
      ((continuousAt_positiveLift hR'.self_of_nhds hn).comp hR.continuousAt) hR ?_
    filter_upwards [hR', (hR.continuousAt.sub continuousAt_const).norm.eventually_lt_const hn]
      with y h2 h3 using (positiveLift_spec h2 h3).1
  have h2 : ContDiffAt ℝ ∞ (fun y => (1 - s y) • (1 : ℍ[ℝ]) + s y • positiveLift (R y)) x :=
    ((contDiffAt_const.sub hs).smul contDiffAt_const).add (hs.smul h1)
  have h3 := partialLift_ne_zero hR'.self_of_nhds hn hs'
  exact ((h2.norm ℝ h3).inv (norm_ne_zero_iff.2 h3)).smul h2

section Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {K : Set W}
  {A : BifoldAtlas 4 I W K} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A}
  {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W} {k : A'.Index → A.Index}
  {P P' : BifoldBundle A} {Q Q' : BifoldBundle A'}

/-- **An isomorphism near a static one** becomes static after unit quaternions. -/
theorem IsPiece.exists_nearTurn (h : IsPiece g g' T c k) (hP : IsPullBack P Q T k)
    (hP' : IsPullBack P' Q' T k) {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ)
    {σ : FrameZeroForm A'} (hσ : Q.IsBundleIso Q' σ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ' : ∀ t, χ t ∈ Icc 0 1) (hn : ∀ i, ∀ t ∈ tsupport χ ∩ T, ∀ x ∈ A'.domain i,
      ‖τ (k i) (timeCons t x) - σ i x‖ < 1) :
    ∃ f : A'.Index → Coord 4 → ℍ[ℝ], (∀ i, ContDiffOn ℝ ∞ (f i) (A.domain (k i))) ∧
      (∀ i, ∀ z ∈ A.domain (k i), ‖f i z‖ = 1) ∧ (∀ i z, χ (z 0) = 0 → f i z = 1) ∧
      (∀ {i j y z}, A.IsRegularPoint (k i) y → A.IsRegularPoint (k j) z →
        A.chart (k i) y = A.chart (k j) z →
          quaternionTurn (P.transition (k i) (k j) y z) (f i y) = f j z) ∧
      ∀ i, ∀ t ∈ T, χ t = 1 → ∀ x ∈ A'.domain i,
        τ (k i) (timeCons t x) * conjTurn (f i (timeCons t x)) = σ i x := by
  let R (i : A'.Index) (z : Coord 4) : End3 := star (τ (k i) z) * σ i (spacePart z)
  have hz {i z} (hz : z ∈ A.domain (k i)) : z 0 ∈ T ∧ spacePart z ∈ A'.domain i ∧
      A.chart (k i) z = c (z 0, A'.chart i (spacePart z)) := by
    have h1 := h.domain_eq i ▸ hz
    exact ⟨h1.1, h1.2, (congrArg _ (timeEquiv.apply_symm_apply z).symm).trans
      (h.chart_timeCons i h1.1 h1.2)⟩
  have hR {i z} (h1 : z ∈ A.domain (k i)) : IsRotation (R i z) :=
    isRotation_mul (isRotation_star (hτ.2.1 _ _ h1)) (hσ.2.1 _ _ (hz h1).2.1)
  have hR' {i z} (h1 : z ∈ A.domain (k i)) (h2 : z 0 ∈ tsupport χ) : ‖R i z - 1‖ < 1 := by
    have h3 := hn i (z 0) ⟨h2, (hz h1).1⟩ _ (hz h1).2.1
    have h4 := hτ.2.1 _ _ h1
    rw [show timeCons (z 0) (spacePart z) = z from timeEquiv.apply_symm_apply z, norm_sub_rev,
      ← CStarRing.norm_mem_unitary_mul _ (mem_unitary_of_isRotation (isRotation_star h4)),
      mul_sub, h4.1] at h3
    exact h3
  have h0 : ContDiff ℝ ∞ fun z : Coord 4 => z 0 := contDiff_fst.comp timeEquiv.symm.contDiff
  have h1 : ContDiff ℝ ∞ spacePart := contDiff_snd.comp timeEquiv.symm.contDiff
  refine ⟨fun i z => partialLift (χ (z 0)) (R i z), fun i z hz' => ?_, fun i z hz' => ?_,
    fun i z hz' => ?_, fun {i j y z} hy hz' e => ?_, fun i t ht hχt x hx => ?_⟩
  · have h2 := (A.isOpen_domain (k i)).mem_nhds hz'
    by_cases h3 : z 0 ∈ tsupport χ
    · refine (contDiffAt_partialLift (hχ.comp h0).contDiffAt (hχ' _) ?_
        (eventually_of_mem h2 fun y hy => hR hy) (hR' hz' h3)).contDiffWithinAt
      exact (contDiff_star.contDiffAt.comp z ((hτ.1 (k i)).contDiffAt h2)).clm_comp
        (((hσ.1 i).contDiffAt ((A'.isOpen_domain i).mem_nhds (hz hz').2.1)).comp z h1.contDiffAt)
    · refine (contDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [h0.continuous.continuousAt.eventually_mem
        ((isClosed_tsupport χ).isOpen_compl.mem_nhds h3)] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, partialLift_zero]
  · by_cases h3 : z 0 ∈ tsupport χ
    · exact norm_partialLift (hR hz') (hR' hz' h3) (hχ' _)
    · beta_reduce
      rw [image_eq_zero_of_notMem_tsupport h3, partialLift_zero, norm_one]
  · beta_reduce
    rw [hz', partialLift_zero]
  · obtain ⟨h2, h3, h4⟩ := hz hy.1
    obtain ⟨h5, h6, h7⟩ := hz hz'.1
    have h8 := h.injOn ⟨h2, trivial⟩ ⟨h5, trivial⟩ (h4.symm.trans (e.trans h7))
    have h9 : y 0 = z 0 := congrArg Prod.fst h8
    have hy' : A'.IsRegularPoint i (spacePart y) := ⟨h3, h.isFree_iff.1 hy.2⟩
    have hz'' : A'.IsRegularPoint j (spacePart z) := ⟨h6, h.isFree_iff.1 hz'.2⟩
    have hy₀ : timeCons (y 0) (spacePart y) = y := timeEquiv.apply_symm_apply y
    have hz₀ : timeCons (y 0) (spacePart z) = z := h9 ▸ timeEquiv.apply_symm_apply z
    have e₁ := hP i j _ _ hy' hz'' (congrArg Prod.snd h8) _ h2
    have e₂ := hP' i j _ _ hy' hz'' (congrArg Prod.snd h8) _ h2
    rw [hy₀, hz₀] at e₁ e₂
    have hU := P.isRotation _ _ _ _ hy hz' e
    beta_reduce
    rw [← h9]
    by_cases h10 : y 0 ∈ tsupport χ
    · rw [quaternionTurn_partialLift (hR hy.1) (hR' hy.1 h10) hU]
      have e₃ := hτ.2.2 _ _ _ _ hy hz' e
      have e₄ := hσ.2.2 _ _ _ _ hy' hz'' (congrArg Prod.snd h8)
      rw [← e₁, ← e₂] at e₄
      have e₅ : P.transition (k i) (k j) y z * star (τ (k i) y) =
          star (τ (k j) z) * P'.transition (k i) (k j) y z := by
        rw [← mul_one (P'.transition _ _ _ _), ← mul_star_of_isRotation (hτ.2.1 _ _ hy.1),
          ← mul_assoc (P'.transition _ _ _ _), e₃, ← mul_assoc, ← mul_assoc, (hτ.2.1 _ _ hz'.1).1,
          one_mul]
      congr 1
      simp only [R]
      rw [← mul_assoc, e₅, mul_assoc (star (τ (k j) z)), e₄, mul_assoc, mul_assoc,
        mul_star_of_isRotation hU, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport h10, partialLift_zero, partialLift_zero,
        quaternionTurn_apply_one hU]
  · have h2 := h.timeCons_mem (i := i) ht hx
    have h3 : t ∈ tsupport χ := subset_tsupport χ (by simp [hχt])
    have h4 : partialLift (χ t) (R i (timeCons t x)) = positiveLift (R i (timeCons t x)) := by
      rw [hχt, partialLift_one (hR h2) (hR' h2 h3)]
    have h5 := (positiveLift_spec (hR h2) (hR' h2 h3)).1
    refine (congrArg (fun q => τ (k i) (timeCons t x) * conjTurn q) h4).trans ?_
    rw [eq_of_lifts (liftsRotation_conjTurn h5.1) h5, ← mul_assoc,
      mul_star_of_isRotation (hτ.2.1 _ _ h2), one_mul]
    rfl

/-- **Isomorphisms which are near static ones locally** are near them everywhere, on a closed
slice. -/
theorem IsPiece.eventually_norm_sub_lt [CompactSpace M] (h : IsPiece g g' T c k)
    (hP : IsPullBack P Q T k) (hP' : IsPullBack P' Q' T k) {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso P' τ) {σ : FrameZeroForm A'} (hσ : Q.IsBundleIso Q' σ) {l : Filter ℝ}
    (hl : T ∈ l) (hn : ∀ i, ∀ x ∈ A'.domain i,
      ∀ᶠ p in l ×ˢ 𝓝 x, ‖τ (k i) (timeCons p.1 p.2) - σ i p.2‖ < 1 / 2) :
    ∀ᶠ t in l, ∀ i, ∀ x ∈ A'.domain i, ‖τ (k i) (timeCons t x) - σ i x‖ < 1 := by
  have h1 : ∀ᶠ p in l ×ˢ 𝓝ˢ (univ : Set M), ∃ i, ∃ x ∈ A'.domain i, A'.chart i x = p.2 ∧
      ‖τ (k i) (timeCons p.1 x) - σ i x‖ < 1 / 2 := by
    rw [isCompact_univ.prod_nhdsSet_eq_biSup]
    refine eventually_iSup.2 fun m => eventually_iSup.2 fun _ => ?_
    obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart m
    rw [nhds_chart A' i hx, Filter.prod_map_right]
    refine eventually_map.2 ?_
    filter_upwards [hn i x hx, tendsto_snd.eventually ((A'.isOpen_domain i).mem_nhds hx)]
      with p h1 h2 using ⟨i, p.2, h2, rfl, h1⟩
  rw [nhdsSet_univ, ← principal_univ, eventually_prod_principal_iff] at h1
  filter_upwards [h1, hl] with t h2 ht j y hy
  have h3 : EqOn (fun y => ‖τ (k j) (timeCons t y) - σ j y‖ ⊔ 1 / 2) (fun _ => 1 / 2)
      (A'.domain j) := by
    have h4 := h.isBundleIso_slice hP hP' hτ ht
    refine eqOn_of_isFree (T := A'.axes j) (A'.isOpen_domain j)
      (((h4.1 j).continuousOn.sub (hσ.1 j).continuousOn).norm.sup continuousOn_const)
      continuousOn_const fun r hr hfree => sup_eq_right.2 ?_
    obtain ⟨i, x, hx, e, h5⟩ := h2 (A'.chart j r) trivial
    have hx' : A'.IsRegularPoint i x := ⟨hx, not_not.1 fun h6 =>
      (A'.chart_mem_iff j r hr).1 (e ▸ (A'.chart_mem_iff i x hx).2 h6) hfree⟩
    have h6 := h4.2.2 i j x r hx' ⟨hr, hfree⟩ e
    have h7 := hσ.2.2 i j x r hx' ⟨hr, hfree⟩ e
    rw [← CStarRing.norm_mul_mem_unitary _ (mem_unitary_of_isRotation
      (Q.isRotation i j x r hx' ⟨hr, hfree⟩ e)), sub_mul, ← h6, ← h7, ← mul_sub,
      CStarRing.norm_mem_unitary_mul _ (mem_unitary_of_isRotation
        (Q'.isRotation i j x r hx' ⟨hr, hfree⟩ e))]
    exact h5.le
  have h4 : ‖τ (k j) (timeCons t y) - σ j y‖ ≤ 1 / 2 := le_sup_left.trans (h3 hy).le
  linarith

/-- **Isomorphisms may be made static near a slice**, by an automorphism of determinant one. -/
theorem IsPiece.exists_static [T2Space W] [CompactSpace M] (h : IsPiece g g' T c k)
    (hP : IsPullBack P Q T k) (hP' : IsPullBack P' Q' T k) {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso P' τ) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ∃ (q : A.Index → Coord 4 → ℍ[ℝ]) (σ : FrameZeroForm A'), IsUnitSection P q ∧
      Q.IsBundleIso Q' σ ∧ ∀ᶠ t in 𝓝 t₀, ∀ i, ∀ x ∈ A'.domain i,
        τ (k i) (timeCons t x) * conjTurn (q (k i) (timeCons t x)) = σ i x := by
  have hσ := h.isBundleIso_slice hP hP' hτ ht₀
  have h1 := h.eventually_norm_sub_lt hP hP' hτ hσ (h.isOpen.mem_nhds ht₀) fun i x hx => by
    rw [← nhds_prod_eq]
    have h1 (p : ℝ × Coord 3) : ContinuousAt (fun p : ℝ × Coord 3 => timeCons p.1 p.2) p :=
      timeEquiv.continuous.continuousAt
    have h2 := (hτ.1 (k i)).continuousOn.continuousAt
      ((A.isOpen_domain (k i)).mem_nhds (h.timeCons_mem ht₀ hx))
    have h3 : ContinuousAt (fun p : ℝ × Coord 3 =>
        ‖τ (k i) (timeCons p.1 p.2) - τ (k i) (timeCons t₀ p.2)‖) (t₀, x) :=
      ((ContinuousAt.comp (f := fun p : ℝ × Coord 3 => timeCons p.1 p.2) h2 (h1 _)).sub
        (ContinuousAt.comp (f := fun p : ℝ × Coord 3 => timeCons t₀ p.2) h2
          ((h1 _).comp (continuousAt_const.prodMk continuousAt_snd)))).norm
    exact h3.eventually_lt_const (by simp)
  obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h.isOpen.mem_nhds ht₀))
  let χ : ContDiffBump t₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hχ : tsupport χ ⊆ Metric.ball t₀ r := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (by simp only [χ]; linarith)
  obtain ⟨f, hf, hf₁, hf₂, hf₃, hf₄⟩ := h.exists_nearTurn hP hP' hτ hσ χ.contDiff
    (fun t => ⟨χ.nonneg, χ.le_one⟩) fun i t ht x hx => (h2 t (hχ ht.1)).1 i x hx
  have h3 : IsCompact (c '' (tsupport χ ×ˢ univ)) :=
    (χ.hasCompactSupport.isCompact.prod isCompact_univ).image_of_continuousOn fun p hp =>
      (show Tendsto c (𝓝 p) (𝓝 (c p)) from (h.nhds_eq (h2 _ (hχ hp.1)).2 p.2).ge).mono_left
        nhdsWithin_le_nhds
  have h4 (i) {z} (hz : z ∈ A.domain (k i)) : z 0 ∈ T ∧
      A.chart (k i) z = c (z 0, A'.chart i (spacePart z)) := by
    have h1 := h.domain_eq i ▸ hz
    exact ⟨h1.1, (congrArg _ (timeEquiv.apply_symm_apply z).symm).trans
      (h.chart_timeCons i h1.1 h1.2)⟩
  obtain ⟨q, hq, hq'⟩ := exists_isUnitSection_eq hf hf₃ hf₁ h3.isClosed (fun i z hz hz' =>
      hf₂ i z (by_contra fun h5 => hz' ⟨(z 0, A'.chart i (spacePart z)),
        ⟨subset_tsupport χ h5, trivial⟩, (h4 i hz).2.symm⟩)) <| by
    rintro _ ⟨⟨t, m⟩, ht, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart m
    have ht' := (h2 t (hχ ht.1)).2
    exact mem_iUnion.2 ⟨i, _, h.timeCons_mem ht' hx, h.chart_timeCons i ht' hx⟩
  refine ⟨q, _, hq, hσ, ?_⟩
  filter_upwards [χ.eventuallyEq_one, h.isOpen.mem_nhds ht₀] with t ht ht' i x hx
  rw [hq' i _ (h.timeCons_mem ht' hx)]
  exact hf₄ i t ht' ht x hx

end Piece

end FurtherProofs.Orbifold.Official
