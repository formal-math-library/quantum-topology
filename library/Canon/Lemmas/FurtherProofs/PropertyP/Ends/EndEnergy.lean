/-
The energy of a connection in small balls of the coordinates of a torus end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndPair
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Volume
import Mathlib.MeasureTheory.Function.Floor

/-!
# The energy on torus ends

The flat coordinates of a torus end preserve the volume where they are injective.  A unit ball is
covered by finitely many boxes where they are, so integrals over the unit balls of the coordinates
are bounded by integrals over the manifold, with one constant for the whole end.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.map_restrict_coord`: the coordinates preserve the volume.
* `FurtherProofs.PropertyP.TorusEnd.exists_lintegral_ball_le`: integrals over unit balls.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Metric Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP.TorusEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  (Φ : TorusEnd e G)

/-- Points with coordinates in one box of the lattice. -/
def box (n : Fin 3 → ℤ) : Set (Space 4) :=
  {y | ∀ i, ⌊(torusCoord Φ.length y).2 i⌋ = n i}

omit [IsManifold I ∞ M] in
/-- Boxes are measurable. -/
theorem measurableSet_box (n : Fin 3 → ℤ) : MeasurableSet (Φ.box n) := by
  have h : Φ.box n = ⋂ i, (fun y => ⌊(torusCoord Φ.length y).2 i⌋) ⁻¹' {n i} := by
    ext y
    simp [box]
  rw [h]
  refine MeasurableSet.iInter fun i => Int.measurable_floor.comp ?_ (measurableSet_singleton (n i))
  fun_prop

omit [IsManifold I ∞ M] in
/-- The coordinates are injective on the boxes. -/
theorem injOn_coord_box (n : Fin 3 → ℤ) : InjOn Φ.coord (slab (Ioi 0) ∩ Φ.box n) := by
  rintro y ⟨hy, hyn⟩ z ⟨hz, hzn⟩ h
  obtain ⟨h0, m, hm⟩ : y 0 = z 0 ∧ ∃ m : Fin 3 → ℤ, ∀ i,
      (torusCoord Φ.length y).2 i = (torusCoord Φ.length z).2 i + m i :=
    (Φ.toFun_eq_iff _ _ _ _ hy hz).1 h
  have h1 : ∀ i, m i = 0 := fun i => by
    have h2 := hyn i
    rw [hm i, Int.floor_add_intCast, hzn i] at h2
    omega
  ext i
  refine Fin.cases h0 (fun i => ?_) i
  have h2 : (Φ.length i)⁻¹ * y i.succ = (Φ.length i)⁻¹ * z i.succ := by
    have h3 := hm i
    rw [h1, Int.cast_zero, add_zero] at h3
    exact h3
  exact mul_left_cancel₀ (inv_ne_zero (Φ.length_pos i).ne') h2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [T2Space M]

/-- **The coordinates of an end preserve the volume** where they are injective. -/
theorem map_restrict_coord (he : IsLocalFrameOn I E ∞ e univ) {S : Set (Space 4)}
    (hS : MeasurableSet S) (hS0 : S ⊆ slab (Ioi 0)) (hinj : InjOn Φ.coord S) :
    AEMeasurable Φ.coord (volume.restrict S) ∧
      (volume.restrict S).map Φ.coord = (frameVolume e).restrict (Φ.coord '' S) := by
  obtain ⟨A, hA, hAt⟩ := Φ.exists_turn he
  have hm : AEMeasurable Φ.coord (volume.restrict S) :=
    (Φ.contMDiffOn_coord.continuousOn.mono hS0).aemeasurable hS
  have hp := PiLp.volume_preserving_toLp (Fin 4)
  have hO : IsOpen (WithLp.toLp 2 ⁻¹' slab (Ioi 0) : Set (Fin 4 → ℝ)) :=
    (isOpen_slab isOpen_Ioi).preimage (PiLp.continuous_toLp 2 _)
  have hd : ∀ y ∈ (WithLp.toLp 2 ⁻¹' slab (Ioi 0) : Set (Fin 4 → ℝ)),
      HasMFDerivAt 𝓘(ℝ, Fin 4 → ℝ) I (Φ.coord ∘ WithLp.toLp 2) y
        ((mfderiv 𝓘(ℝ, Space 4) I Φ.coord (WithLp.toLp 2 y)).comp
          (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.toContinuousLinearMap) :=
    fun y hy => HasMFDerivAt.comp y (Φ.mdifferentiableAt_coord hy).hasMFDerivAt
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.hasFDerivAt.hasMFDerivAt
  have h := (map_restrict_eq_frameVolume he hO (Φ := Φ.coord ∘ WithLp.toLp 2)
    (fun y hy => (hd y hy).mdifferentiableAt) (A := A)
    (fun x => by rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hA x)).2, abs_one])
    (fun y hy i => ?_) (hp.measurable hS) (preimage_mono hS0)
    fun y hy z hz hyz => WithLp.toLp_injective 2 (hinj hy hz hyz)).2
  · rw [image_comp, image_preimage_eq _ (WithLp.toLp_surjective 2)] at h
    refine ⟨hm, ?_⟩
    rw [← h, ← (hp.restrict_preimage hS).map_eq, AEMeasurable.map_map_of_aemeasurable _
      hp.measurable.aemeasurable]
    rwa [(hp.restrict_preimage hS).map_eq]
  · rw [(hd y hy).mfderiv]
    have h1 := Φ.mfderiv_coord (y := WithLp.toLp 2 y) hy i
    refine Eq.trans ?_ (h1.trans (Finset.sum_congr rfl fun j _ => ?_))
    · rfl
    · exact congrArg (fun B : Matrix (Fin 4) (Fin 4) ℝ => B i j • e j (Φ.coord (WithLp.toLp 2 y)))
        (hAt _ _ hy).symm

/-- **Integrals over the unit balls of the coordinates** are bounded by integrals over the
manifold. -/
theorem exists_lintegral_ball_le (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ N : ℝ≥0, ∀ F : M → ℝ≥0∞, Measurable F → ∀ x : Space 4, 1 ≤ x 0 →
      ∫⁻ y in ball x 1, F (Φ.coord y) ≤ N * ∫⁻ m, F m ∂frameVolume e := by
  obtain ⟨K, hK⟩ := exists_nat_ge (∑ i, (Φ.length i)⁻¹)
  refine ⟨(2 * K + 3) ^ 3, fun F hF x hx => ?_⟩
  set c : Fin 3 → ℝ := (torusCoord Φ.length x).2
  set S : Finset (Fin 3 → ℤ) := Fintype.piFinset fun i => Finset.Icc (⌊c i⌋ - (K + 1))
    (⌊c i⌋ + (K + 1))
  have hS : S.card = (2 * K + 3) ^ 3 := by
    rw [Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => ?_, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [Int.card_Icc]
    omega
  have hb : ball x 1 ⊆ slab (Ioi 0) := fun y hy => by
    have h1 := (PiLp.norm_apply_le (y - x) 0).trans_lt (by simpa [dist_eq_norm] using hy)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at h1
    show 0 < y 0
    linarith
  have hcov : ball x 1 = ⋃ n ∈ S, ball x 1 ∩ Φ.box n := by
    refine Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun _ _ => inter_subset_left)
    refine mem_iUnion₂.2 ⟨fun i => ⌊(torusCoord Φ.length y).2 i⌋, ?_, hy, fun i => rfl⟩
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h1 : |(torusCoord Φ.length y).2 i - c i| ≤ K := by
      have h2 := (PiLp.norm_apply_le (y - x) i.succ).trans_lt (by simpa [dist_eq_norm] using hy)
      have h3 : (torusCoord Φ.length y).2 i - c i = (Φ.length i)⁻¹ * (y - x) i.succ :=
        (mul_sub _ _ _).symm
      rw [h3, abs_mul, abs_inv, abs_of_pos (Φ.length_pos i)]
      refine le_trans ?_ hK
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => (Φ.length i)⁻¹)
        (fun j _ => (inv_pos.2 (Φ.length_pos j)).le) (Finset.mem_univ i))
      exact mul_le_of_le_one_right (inv_pos.2 (Φ.length_pos i)).le h2.le
    have h2 := Int.floor_le ((torusCoord Φ.length y).2 i)
    have h3 := Int.lt_floor_add_one ((torusCoord Φ.length y).2 i)
    have h4 := Int.floor_le (c i)
    have h5 := Int.lt_floor_add_one (c i)
    have h6 := abs_le.1 h1
    constructor
    · have h7 : ((⌊c i⌋ - (K + 1) : ℤ) : ℝ) < ⌊(torusCoord Φ.length y).2 i⌋ + 1 := by
        push_cast
        linarith [h6.1]
      have h8 : ⌊c i⌋ - (K + 1) < ⌊(torusCoord Φ.length y).2 i⌋ + 1 := by exact_mod_cast h7
      omega
    · have h7 : (⌊(torusCoord Φ.length y).2 i⌋ : ℝ) < ((⌊c i⌋ + (K + 1) : ℤ) : ℝ) + 1 := by
        push_cast
        linarith [h6.2]
      have h8 : ⌊(torusCoord Φ.length y).2 i⌋ < ⌊c i⌋ + (K + 1) + 1 := by exact_mod_cast h7
      omega
  have hpiece : ∀ n ∈ S, ∫⁻ y in ball x 1 ∩ Φ.box n, F (Φ.coord y) ≤
      ∫⁻ m, F m ∂frameVolume e := fun n _ => by
    obtain ⟨h1, h2⟩ := Φ.map_restrict_coord he (measurableSet_ball.inter (Φ.measurableSet_box n))
      (inter_subset_left.trans hb) ((Φ.injOn_coord_box n).mono (inter_subset_inter_left _ hb))
    rw [← lintegral_map' hF.aemeasurable h1, h2]
    exact setLIntegral_le_lintegral _ _
  rw [hcov, lintegral_biUnion_finset (fun n _ m _ hnm => ?_) fun n _ =>
    measurableSet_ball.inter (Φ.measurableSet_box n)]
  · refine (Finset.sum_le_sum hpiece).trans_eq ?_
    rw [Finset.sum_const, hS, nsmul_eq_mul]
    push_cast
    rfl
  · exact disjoint_left.2 fun y hy hy' => hnm (funext fun i => (hy.2 i).symm.trans (hy'.2 i))

end FurtherProofs.PropertyP.TorusEnd
