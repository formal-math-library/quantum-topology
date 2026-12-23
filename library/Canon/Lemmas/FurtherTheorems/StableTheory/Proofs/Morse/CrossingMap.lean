/-
The map between the levels below and above a saddle.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.Crossing

/-!
# The map of levels at a saddle

The exchange of the radii at a saddle gives a map of the lower level to the upper one.  Off a sphere
it is an orientation-preserving local diffeomorphism.
-/

open Set Function Metric Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

/-- The points of bounded size form a compact set. -/
theorem isCompact_sizeSq_le {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
    (c : ℝ) : IsCompact {w : V × U | sizeSq w ≤ c} := by
  refine ((isCompact_closedBall (0 : V) (√c)).prod
    (isCompact_closedBall (0 : U) (√c))).of_isClosed_subset
    (isClosed_le ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)) continuous_const)
    fun w (hw : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 ≤ c) => ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w.2‖])
  · rw [mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖w.1‖])

/-- The segment from a point to the one with exchanged radii stays in the ball. -/
theorem sizeSq_segment_le {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {w : V × U} (h1 : w.1 ≠ 0) (h2 : w.2 ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : sizeSq ((1 - t) • w + t • swapRadii w) ≤ sizeSq w := by
  have h1' := norm_ne_zero_iff.2 h1
  have h2' := norm_ne_zero_iff.2 h2
  have ht' : 0 ≤ 1 - t := by linarith [ht.2]
  have h3 : ‖((1 - t) • w + t • swapRadii w).1‖ = (1 - t) * ‖w.1‖ + t * ‖w.2‖ := by
    show ‖(1 - t) • w.1 + t • (‖w.2‖ / ‖w.1‖) • w.1‖ = _
    rw [smul_smul, ← add_smul, norm_smul, Real.norm_of_nonneg (add_nonneg ht' (mul_nonneg ht.1
      (by positivity)))]
    field_simp
  have h4 : ‖((1 - t) • w + t • swapRadii w).2‖ = (1 - t) * ‖w.2‖ + t * ‖w.1‖ := by
    show ‖(1 - t) • w.2 + t • (‖w.1‖ / ‖w.2‖) • w.2‖ = _
    rw [smul_smul, ← add_smul, norm_smul, Real.norm_of_nonneg (add_nonneg ht' (mul_nonneg ht.1
      (by positivity)))]
    field_simp
  rw [sizeSq, h3, h4, sizeSq]
  nlinarith [mul_nonneg (mul_nonneg ht.1 ht') (sq_nonneg (‖w.1‖ - ‖w.2‖))]

variable {m p q : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  {f : X → ℝ} {φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))} {e R r : ℝ} {x : X}

namespace IsSaddle

/-- The part of the chart where the bump may not vanish is closed. -/
theorem isClosed_region [T2Space X] (h : IsSaddle m f φ R) :
    IsClosed {x | x ∈ φ.source ∧ 3 * sizeSq (φ x) ≤ 2 * R} := by
  have h1 : {x | x ∈ φ.source ∧ 3 * sizeSq (φ x) ≤ 2 * R} =
      φ.symm '' {w | sizeSq w ≤ 2 * R / 3} := by
    ext x
    refine ⟨fun hx => ⟨φ x, ?_, φ.left_inv hx.1⟩, ?_⟩
    · show sizeSq (φ x) ≤ _
      linarith [hx.2]
    · rintro ⟨w, hw, rfl⟩
      have hw' : sizeSq w ≤ 2 * R / 3 := hw
      have h2 := h.mem_target w (by linarith [h.pos])
      refine ⟨φ.map_target h2, ?_⟩
      rw [φ.right_inv h2]
      linarith
  rw [h1]
  refine ((isCompact_sizeSq_le _).image_of_continuousOn (φ.continuousOn_symm.mono fun w hw =>
    h.mem_target w ?_)).isClosed
  have hw' : sizeSq w ≤ 2 * R / 3 := hw
  linarith [h.pos]

/-- Away from the saddle the points of the level have components of the same norm. -/
theorem swapRadii_eq (h : IsSaddle m f φ R) (he : 0 < e) (hf : f x + dent φ e R x = 0)
    (hx : ¬ (x ∈ φ.source ∧ 3 * sizeSq (φ x) ≤ 2 * R)) (hs : x ∈ φ.source) :
    swapRadii (φ x) = φ x := by
  refine swapRadii_eq_self ?_ (h.fst_ne_zero he hs hf)
  rw [dent_eq_zero h.pos hx, h.apply_eq x hs] at hf
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- Away from the saddle the two levels agree. -/
theorem cross_eq_self (h : IsSaddle m f φ R) (he : 0 < e) (hf : f x + dent φ e R x = 0)
    (hx : ¬ (x ∈ φ.source ∧ 3 * sizeSq (φ x) ≤ 2 * R)) : cross φ R x = x := by
  by_cases hN : x ∈ φ.source ∧ sizeSq (φ x) < R
  · rw [show cross φ R x = φ.symm (swapRadii (φ x)) from if_pos hN, h.swapRadii_eq he hf hx hN.1,
      φ.left_inv hN.1]
  · exact if_neg hN

end IsSaddle

variable (φ R) in
/-- The ball in the chart is open. -/
theorem isOpen_chartBall : IsOpen {x | x ∈ φ.source ∧ sizeSq (φ x) < R} :=
  φ.isOpen_inter_preimage (s := {w | sizeSq w < R})
    (isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)) continuous_const)

variable {L L' : ClosedOrientedManifold m} {β : ℝ × L.carrier → X} {β' : ℝ × L'.carrier → X}
  {η η' : ℝ} {u : L.carrier → L'.carrier} {z : L.carrier}

/-- The points of the lower level on the first axis of the saddle. -/
def axisPoints (φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))) (R : ℝ)
    (β : ℝ × L.carrier → X) : Set L.carrier :=
  {z | β (0, z) ∈ φ.source ∧ sizeSq (φ (β (0, z))) < R ∧ (φ (β (0, z))).2 = 0}

namespace IsSaddle

variable [T2Space X] [IsManifold (𝓡∂ (m + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (m + 1)) X}

/-- Away from the saddle the map of levels is a local diffeomorphism and preserves orientation. -/
theorem preservesAt_of_notMem_region (h : IsSaddle m f φ R) (he : 0 < e)
    (hL : IsLevel o (fun x => f x + dent φ e R x) L β η)
    (hL' : IsLevel o (fun x => f x - dent φ e R x) L' β' η') (hC : IsClosed (axisPoints φ R β))
    (hu : ∀ z ∉ axisPoints φ R β, β' (0, u z) = cross φ R (β (0, z))) (hz : z ∉ axisPoints φ R β)
    (hzK : ¬ (β (0, z) ∈ φ.source ∧ 3 * sizeSq (φ (β (0, z))) ≤ 2 * R)) :
    IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ u z ∧ L.orientation.PreservesAt L'.orientation u z := by
  have hK := h.isClosed_region.isOpen_compl.mem_nhds hzK
  have h1 := hL.isLocalDiffeomorphAt_map hL' (Θ := id) (u := u) (z := z)
    ((Diffeomorph.refl (𝓡∂ (m + 1)) X ∞).isLocalDiffeomorph _) (by
      filter_upwards [hC.isOpen_compl.mem_nhds hz, hL.continuous_incl.continuousAt hK] with y hy hyK
      rw [hu y hy]
      exact h.cross_eq_self he (hL.range_incl.subset ⟨y, rfl⟩) hyK)
  refine ⟨h1.1, h1.2 (Manifold.Orientation.preservesAt_id o _) ?_⟩
  filter_upwards [hK] with y hy h2
  rw [dent_eq_zero h.pos hy] at h2
  show 0 ≤ f y - dent φ e R y
  rw [dent_eq_zero h.pos hy]
  linarith

/-- The map of levels is a local diffeomorphism off the axis. -/
theorem isLocalDiffeomorphAt_of_notMem_axisPoints (h : IsSaddle m f φ R) (he : 0 < e)
    (hL : IsLevel o (fun x => f x + dent φ e R x) L β η)
    (hL' : IsLevel o (fun x => f x - dent φ e R x) L' β' η') (hC : IsClosed (axisPoints φ R β))
    (hu : ∀ z ∉ axisPoints φ R β, β' (0, u z) = cross φ R (β (0, z))) (hz : z ∉ axisPoints φ R β) :
    IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ u z := by
  by_cases hN : β (0, z) ∈ φ.source ∧ sizeSq (φ (β (0, z))) < R
  · have h1 : (φ (β (0, z))).1 ≠ 0 :=
      h.fst_ne_zero he hN.1 (hL.range_incl.subset ⟨z, rfl⟩)
    have h2 : (φ (β (0, z))).2 ≠ 0 := fun h2 => hz ⟨hN.1, hN.2, h2⟩
    have h3 : sizeSq (swapRadii (φ (β (0, z)))) = sizeSq (φ (β (0, z))) := by
      rw [sizeSq, norm_swapRadii_fst h1, norm_swapRadii_snd h2, sizeSq, add_comm]
    refine (hL.isLocalDiffeomorphAt_map hL' (Θ := φ.symm ∘ swapRadii ∘ φ) ?_ ?_).1
    · exact IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (Manifold.isLocalDiffeomorphAt_of_contMDiffOn h.contMDiffOn h.contMDiffOn_symm hN.1)
        (isLocalDiffeomorphAt_swapRadii h1 h2)) (h.isLocalDiffeomorphAt_symm
          (h.mem_target _ (by rw [Function.comp_apply, h3]; exact hN.2)))
    · filter_upwards [hC.isOpen_compl.mem_nhds hz,
        hL.continuous_incl.continuousAt ((isOpen_chartBall φ R).mem_nhds hN)] with y hy hy'
      exact (hu y hy).trans (if_pos hy')
  · exact (h.preservesAt_of_notMem_region he hL hL' hC hu hz fun h' => hN ⟨h'.1, by
      linarith [h'.2, h.pos]⟩).1

/-- The map of levels preserves orientation off the axis. -/
theorem preservesAt_of_notMem_axisPoints (h : IsSaddle m f φ R) (he : 0 < e) (heR : 3 * e < R)
    (hL : IsLevel o (fun x => f x + dent φ e R x) L β η)
    (hL' : IsLevel o (fun x => f x - dent φ e R x) L' β' η') (hC : IsClosed (axisPoints φ R β))
    (hu : ∀ z ∉ axisPoints φ R β, β' (0, u z) = cross φ R (β (0, z))) (hz : z ∉ axisPoints φ R β) :
    L.orientation.PreservesAt L'.orientation u z := by
  by_cases hK : β (0, z) ∈ φ.source ∧ 3 * sizeSq (φ (β (0, z))) ≤ 2 * R
  swap
  · exact (h.preservesAt_of_notMem_region he hL hL' hC hu hz hK).2
  have hR := h.pos
  have hf : f (β (0, z)) + dent φ e R (β (0, z)) = 0 := hL.range_incl.subset ⟨z, rfl⟩
  have h1 : (φ (β (0, z))).1 ≠ 0 := h.fst_ne_zero he hK.1 hf
  have h2 : (φ (β (0, z))).2 ≠ 0 := fun h2 => hz ⟨hK.1, by linarith [hK.2], h2⟩
  rw [h.apply_eq _ hK.1, dent, indicator_of_mem hK.1] at hf
  set w := φ (β (0, z))
  -- a path in the level to the part where the levels agree
  set s₀ := sizeSq w
  have hs₀ : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = s₀ := rfl
  have h1' := norm_pos_iff.2 h1
  have h2' := norm_pos_iff.2 h2
  have hs₀e : e < s₀ := by
    by_contra hcon
    rw [profile_eq hR (by linarith)] at hf
    nlinarith [sq_pos_of_pos h2']
  let a : ℝ → ℝ := fun s => √((s + profile e R s) / 2)
  let b : ℝ → ℝ := fun s => √((s - profile e R s) / 2)
  let P : ℝ → EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)) := fun s =>
    ((a s / ‖w.1‖) • w.1, (b s / ‖w.2‖) • w.2)
  have hpc : Continuous (profile e R) := (contDiff_profile e R).continuous
  have hPc : Continuous P := by
    refine Continuous.prodMk
      (Continuous.smul (Continuous.div_const (Real.continuous_sqrt.comp ?_) _) continuous_const)
      (Continuous.smul (Continuous.div_const (Real.continuous_sqrt.comp ?_) _) continuous_const)
    · exact (continuous_id.add hpc).div_const 2
    · exact (continuous_id.sub hpc).div_const 2
  have hP : ∀ s ∈ Icc s₀ (5 * R / 6), P s ∈ φ.target ∧ sizeSq (P s) = s ∧ (P s).2 ≠ 0 ∧
      ‖(P s).2‖ ^ 2 - ‖(P s).1‖ ^ 2 + profile e R s = 0 := fun s hs => by
    have hs1 := hs.1
    have h3 : profile e R s < s := (profile_le he.le).trans_lt (hs₀e.trans_le hs.1)
    have h4 := profile_nonneg (R := R) (s := s) he.le
    have h5 : ‖(P s).1‖ ^ 2 = (s + profile e R s) / 2 := by
      show ‖(a s / ‖w.1‖) • w.1‖ ^ 2 = _
      rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h1'.ne', Real.norm_of_nonneg
        (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
    have h6 : ‖(P s).2‖ ^ 2 = (s - profile e R s) / 2 := by
      show ‖(b s / ‖w.2‖) • w.2‖ ^ 2 = _
      rw [norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h2'.ne', Real.norm_of_nonneg
        (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
    have h7 : sizeSq (P s) = s := by
      rw [sizeSq, h5, h6]
      ring
    refine ⟨h.mem_target _ (by linarith [hs.2]), h7, fun h8 => ?_, by rw [h5, h6]; ring⟩
    rw [h8, norm_zero] at h6
    linarith
  have hγ : ∀ s, ∃ y, s ∈ Icc s₀ (5 * R / 6) → β (0, y) = φ.symm (P s) := fun s => by
    by_cases hs : s ∈ Icc s₀ (5 * R / 6)
    · obtain ⟨h3, h4, -, h5⟩ := hP s hs
      have h6 : f (φ.symm (P s)) + dent φ e R (φ.symm (P s)) = 0 := by
        rw [h.apply_symm h3, dent_symm h3, h4, h5]
      obtain ⟨y, hy⟩ := hL.range_incl.superset h6
      exact ⟨y, fun _ => hy⟩
    · exact ⟨z, fun h3 => absurd h3 hs⟩
  choose γ hγ using hγ
  have hγc : ContinuousOn γ (Icc s₀ (5 * R / 6)) :=
    (hL.continuous_incl.isClosedEmbedding hL.injective_incl).isInducing.continuousOn_iff.2
      ((φ.continuousOn_symm.comp hPc.continuousOn fun s hs => (hP s hs).1).congr hγ)
  have hφγ : ∀ s ∈ Icc s₀ (5 * R / 6), φ (β (0, γ s)) = P s := fun s hs => by
    rw [hγ s hs, φ.right_inv (hP s hs).1]
  have hsub : ∀ s ∈ Icc s₀ (5 * R / 6), γ s ∉ axisPoints φ R β := fun s hs h3 =>
    (hP s hs).2.2.1 (hφγ s hs ▸ h3.2.2)
  have hle : s₀ ≤ 5 * R / 6 := by linarith [hK.2]
  have hz₀ : γ s₀ = z := hL.injective_incl (by
    show β (0, γ s₀) = β (0, z)
    have h3 : P s₀ = w := by
      have h4 : a s₀ = ‖w.1‖ := by
        rw [show a s₀ = √((s₀ + profile e R s₀) / 2) from rfl,
          show (s₀ + profile e R s₀) / 2 = ‖w.1‖ ^ 2 by linarith, Real.sqrt_sq h1'.le]
      have h5 : b s₀ = ‖w.2‖ := by
        rw [show b s₀ = √((s₀ - profile e R s₀) / 2) from rfl,
          show (s₀ - profile e R s₀) / 2 = ‖w.2‖ ^ 2 by linarith, Real.sqrt_sq h2'.le]
      show ((a s₀ / ‖w.1‖) • w.1, (b s₀ / ‖w.2‖) • w.2) = w
      rw [h4, h5, div_self h1'.ne', div_self h2'.ne', one_smul, one_smul]
    rw [hγ s₀ (left_mem_Icc.2 hle), h3, φ.left_inv hK.1])
  have hend := right_mem_Icc.2 hle
  rw [← hz₀]
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (isPreconnected_Icc.image γ hγc) ?_ (mem_image_of_mem γ hend)
    (h.preservesAt_of_notMem_region he hL hL' hC hu (hsub _ hend) fun h3 => ?_).2
    (mem_image_of_mem γ (left_mem_Icc.2 hle))
  · rintro _ ⟨s, hs, rfl⟩
    exact h.isLocalDiffeomorphAt_of_notMem_axisPoints he hL hL' hC hu (hsub s hs)
  · have h4 := h3.2
    rw [hφγ _ hend, (hP _ hend).2.1] at h4
    linarith

/-- Off the axis a map of the ambient manifold agrees on the two levels up to homotopy. -/
theorem exists_homotopy_of_notMem_axisPoints (h : IsSaddle m f φ R) (he : 0 < e)
    (hL : IsLevel o (fun x => f x + dent φ e R x) L β η)
    (hu : ∀ z ∉ axisPoints φ R β, β' (0, u z) = cross φ R (β (0, z))) {K : Type*}
    [TopologicalSpace K] (G : C(X, K)) :
    ∃ H : unitInterval × L.carrier → K, ContinuousOn H {p | p.2 ∉ axisPoints φ R β} ∧
      (∀ z ∉ axisPoints φ R β, H (0, z) = G (β (0, z))) ∧
        ∀ z ∉ axisPoints φ R β, H (1, z) = G (β' (0, u z)) := by
  classical
  let slide : unitInterval → X → X := fun t x => if x ∈ φ.source ∧ sizeSq (φ x) < R then
    φ.symm ((1 - (t : ℝ)) • φ x + (t : ℝ) • swapRadii (φ x)) else x
  refine ⟨fun p => G (slide p.1 (β (0, p.2))), fun p hp => (G.continuous.continuousAt.comp
    (f := fun p : unitInterval × L.carrier => slide p.1 (β (0, p.2))) ?_).continuousWithinAt,
      fun z hz => congrArg G ?_, fun z hz => congrArg G ?_⟩
  · obtain ⟨t, z⟩ := p
    have hi : ContinuousAt (fun p : unitInterval × L.carrier => β (0, p.2)) (t, z) :=
      (hL.continuous_incl.comp continuous_snd).continuousAt
    by_cases hN : β (0, z) ∈ φ.source ∧ sizeSq (φ (β (0, z))) < R
    · have h1 : (φ (β (0, z))).1 ≠ 0 := h.fst_ne_zero he hN.1 (hL.range_incl.subset ⟨z, rfl⟩)
      have h2 : (φ (β (0, z))).2 ≠ 0 := fun h2 => hp ⟨hN.1, hN.2, h2⟩
      have hφ : ContinuousAt (fun p : unitInterval × L.carrier => φ (β (0, p.2))) (t, z) :=
        ContinuousAt.comp (g := φ) (φ.continuousAt hN.1) hi
      have hs : ContinuousAt (fun p : unitInterval × L.carrier => swapRadii (φ (β (0, p.2))))
          (t, z) := ContinuousAt.comp (g := swapRadii)
        (isLocalDiffeomorphAt_swapRadii h1 h2).contMDiffAt.continuousAt hφ
      have ht : ContinuousAt (fun p : unitInterval × L.carrier => (p.1 : ℝ)) (t, z) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      have hc : ContinuousAt (fun p : unitInterval × L.carrier => (1 - (p.1 : ℝ)) • φ (β (0, p.2)) +
          (p.1 : ℝ) • swapRadii (φ (β (0, p.2)))) (t, z) :=
        ((continuousAt_const.sub ht).smul hφ).add (ht.smul hs)
      have hm : (1 - (t : ℝ)) • φ (β (0, z)) + (t : ℝ) • swapRadii (φ (β (0, z))) ∈ φ.target :=
        h.mem_target _ ((sizeSq_segment_le h1 h2 t.2).trans_lt hN.2)
      have hc' : ContinuousAt (fun p : unitInterval × L.carrier => φ.symm ((1 - (p.1 : ℝ)) •
          φ (β (0, p.2)) + (p.1 : ℝ) • swapRadii (φ (β (0, p.2))))) (t, z) :=
        (φ.symm.continuousAt hm).tendsto.comp hc
      refine hc'.congr ?_
      filter_upwards [hi ((isOpen_chartBall φ R).mem_nhds hN)] with y hy
      exact (if_pos hy).symm
    · have hK : ¬ (β (0, z) ∈ φ.source ∧ 3 * sizeSq (φ (β (0, z))) ≤ 2 * R) := fun h' =>
        hN ⟨h'.1, by linarith [h'.2, h.pos]⟩
      refine hi.congr ?_
      filter_upwards [hi (h.isClosed_region.isOpen_compl.mem_nhds hK)] with y hy
      by_cases hN' : β (0, y.2) ∈ φ.source ∧ sizeSq (φ (β (0, y.2))) < R
      · refine Eq.symm ((if_pos hN').trans ?_)
        rw [h.swapRadii_eq he (hL.range_incl.subset ⟨y.2, rfl⟩) hy hN'.1, ← add_smul,
          sub_add_cancel, one_smul, φ.left_inv hN'.1]
      · exact (if_neg hN').symm
  · by_cases hN : β (0, z) ∈ φ.source ∧ sizeSq (φ (β (0, z))) < R
    · refine (if_pos hN).trans ?_
      show φ.symm ((1 - (0 : ℝ)) • φ (β (0, z)) + (0 : ℝ) • swapRadii (φ (β (0, z)))) = _
      rw [sub_zero, one_smul, zero_smul, add_zero, φ.left_inv hN.1]
    · exact if_neg hN
  · rw [hu z hz]
    by_cases hN : β (0, z) ∈ φ.source ∧ sizeSq (φ (β (0, z))) < R
    · refine (if_pos hN).trans (Eq.trans ?_ (if_pos hN).symm)
      show φ.symm ((1 - (1 : ℝ)) • φ (β (0, z)) + (1 : ℝ) • swapRadii (φ (β (0, z)))) = _
      rw [sub_self, one_smul, zero_smul, zero_add]
    · exact (if_neg hN).trans (if_neg hN).symm

end IsSaddle

end FurtherTheorems.StableTheory
