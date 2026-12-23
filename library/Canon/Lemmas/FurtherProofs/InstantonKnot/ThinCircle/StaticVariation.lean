/-
Variations of a static connection which cost no energy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.HorizontalTransform

/-!
# Variations of static connections

Let a connection on a sum along a circle be static on the side of the cylinder and flat between the
sides.  If the energy of these parts grows with the fourth power along a line of connections, then
the direction of the line is static as well.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.covExtDeriv_stretch`: covariant exterior
  derivatives in the frame of another metric.
* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.covExtDeriv_eq_zero`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The square of a sum bounds that of its first part. -/
private theorem sq_norm_smul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v w : V}
    {t R : ℝ} (hw : ‖w‖ ≤ R) :
    t ^ 2 * ‖v‖ ^ 2 ≤ 2 * ‖t • v + t ^ 2 • w‖ ^ 2 + 2 * R ^ 2 * t ^ 4 := by
  have h1 : |t| * ‖v‖ ≤ ‖t • v + t ^ 2 • w‖ + t ^ 2 * R := by
    have h2 := norm_sub_le (t • v + t ^ 2 • w) (t ^ 2 • w)
    rw [add_sub_cancel_right, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_of_nonneg (sq_nonneg t)] at h2
    exact h2.trans (by gcongr)
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, sq_abs] at h3
  nlinarith [sq_nonneg (‖t • v + t ^ 2 • w‖ - t ^ 2 * R)]

/-- Functions vanish if they are to first order the parts of functions whose squares have integrals
of fourth order. -/
private theorem eq_zero_of_setIntegral_le {X V ι : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts μ] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {S O P : Set X} (hO : IsOpen O) (hOS : O ⊆ S) (hS : MeasurableSet S) (hP : IsCompact P)
    (hSP : S ⊆ P) {φ ψ : ι → X → V} {g : ℝ → X → ℝ} (hφ : Continuous fun x => ∑ i, ‖φ i x‖ ^ 2)
    (hg : ∀ t, Continuous (g t))
    (hgS : ∀ t, ∀ x ∈ S, g t x = ∑ i, ‖t • φ i x + t ^ 2 • ψ i x‖ ^ 2) {R K : ℝ}
    (hR : ∀ x ∈ S, ∀ i, ‖ψ i x‖ ≤ R) (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∫ x in S, g t x ∂μ ≤ K * t ^ 4)
    {x : X} (hx : x ∈ O) (i : ι) : φ i x = 0 := by
  set f : X → ℝ := fun x => ∑ i, ‖φ i x‖ ^ 2
  have hf0 (x : X) : 0 ≤ f x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hi {f : X → ℝ} (hf : Continuous f) : IntegrableOn f S μ :=
    (hf.continuousOn.integrableOn_compact hP).mono_set hSP
  set C : ℝ := 2 * R ^ 2 * Fintype.card ι
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∫ x in S, f x ∂μ ≤ (2 * K + μ.real S * C) * t ^ 2 := by
    filter_upwards [h, self_mem_nhdsWithin] with t hK ht
    have ht : 0 < t := ht
    have h2 : IntegrableOn (fun x => 2 * g t x + C * t ^ 4) S μ :=
      hi (((hg t).const_mul 2).add continuous_const)
    have h3 (x) (hx : x ∈ S) : f x ≤ (t ^ 2)⁻¹ * (2 * g t x + C * t ^ 4) := by
      rw [le_inv_mul_iff₀ (by positivity), hgS t x hx, Finset.mul_sum, Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ => sq_norm_smul_le (hR x hx i)).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    refine (setIntegral_mono_on (hi hφ) (h2.const_mul _) hS h3).trans ?_
    rw [integral_const_mul, integral_add (hi ((hg t).const_mul 2)) (hi continuous_const),
      integral_const_mul, setIntegral_const, smul_eq_mul, inv_mul_le_iff₀ (by positivity)]
    linarith
  have h2 : Tendsto (fun t : ℝ => (2 * K + μ.real S * C) * t ^ 2) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (((continuous_pow 2).const_mul _).tendsto' 0 0 (by simp))
  have h3 : ∫ x in S, f x ∂μ = 0 := (ge_of_tendsto h2 h1).antisymm (integral_nonneg hf0)
  have h4 : f =ᵐ[μ.restrict O] 0 := ae_restrict_of_ae_restrict_of_subset hOS
    ((integral_eq_zero_iff_of_nonneg hf0 (hi hφ)).1 h3)
  have h5 : f x = 0 := Measure.eqOn_open_of_ae_eq h4 hO hφ.continuousOn continuousOn_const hx
  simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h5 i (Finset.mem_univ i)

/-- The norm of a commutator. -/
private theorem norm_lie_le (p q : ℍ[ℝ]) {R : ℝ} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    ‖⁅p, q⁆‖ ≤ 2 * R ^ 2 := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  nlinarith [mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp)]

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The curvature along a line of connections. -/
private theorem curvature_add_smul {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) (ha : F.IsConnection a)
    (t : ℝ) (i j : Fin n) (x : M) : F.curvature (A + t • a) i j x =
      F.curvature A i j x + (t • F.covExtDeriv A a i j x + t ^ 2 • ⁅a x i, a x j⁆) := by
  refine (QuaternionBundle.curvature_add (hA.1.isDiffAt x) ((ha.const_smul t).1.isDiffAt x)
    i j).trans ?_
  rw [add_assoc, QuaternionBundle.covExtDeriv_smul (ha.1.isDiffAt x), Pi.smul_apply,
    PiLp.smul_apply, PiLp.smul_apply, Ring.lie_def, Ring.lie_def, smul_mul_smul_comm,
    smul_mul_smul_comm, ← smul_sub, sq]

/-- **The covariant exterior derivative for another metric.** -/
theorem QuaternionBundle.covExtDeriv_stretch {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {A a : M → FormSpace} (G : T.Stretch) (hA : F.IsConnection A) (ha : F.IsConnection a)
    (i j : Fin 4) (x : M) :
    (F.stretch G).covExtDeriv (G.components A) (G.components a) i j x =
      PropertyP.rotated (G.toFun x) (fun k l => F.covExtDeriv A a k l x) i j := by
  have hA' := (F.isConnection_components G).2 hA
  have ha' := (F.isConnection_components G).2 ha
  have h1 : (F.stretch G).curvature (G.components (A + a)) i j x = _ :=
    (congrArg (fun B => (F.stretch G).curvature B i j x) (G.components_add A a)).trans
      (QuaternionBundle.curvature_add (hA'.1.isDiffAt x) (ha'.1.isDiffAt x) i j)
  have h2 (k l : Fin 4) : F.curvature (A + a) k l x = _ :=
    QuaternionBundle.curvature_add (hA.1.isDiffAt x) (ha.1.isDiffAt x) k l
  have h3 : ⁅G.components a x i, G.components a x j⁆ =
      PropertyP.rotated (G.toFun x) (fun k l => ⁅a x k, a x l⁆) i j := by
    simp only [G.components_apply, PropertyP.rotated, Ring.lie_def, Finset.sum_mul_sum,
      smul_mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    rw [sub_right_inj, Finset.sum_comm]
    simp only [mul_comm]
  rw [F.curvature_stretch G ((hA.add ha).1.isSmoothAt x), F.curvature_stretch G (hA.1.isSmoothAt x),
    h3] at h1
  simp only [h2, PropertyP.rotated, smul_add, Finset.sum_add_distrib, add_right_inj,
    add_left_inj] at h1
  exact h1.symm

/-- **A variation of a flat connection** is flat to first order if the energy is of fourth order. -/
private theorem covExtDeriv_eq_zero_of_setIntegral_le [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {A a : M → FormSpace} (hA : F.IsConnection A) (ha : F.IsConnection a) {S O P : Set M}
    (hO : IsOpen O) (hOS : O ⊆ S) (hS : MeasurableSet S) (hP : IsCompact P) (hSP : S ⊆ P)
    (h0 : ∀ x ∈ S, ∀ i j, F.curvature A i j x = 0) {K : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∫ x in S, F.energyDensity (A + t • a) x ∂T.volume ≤ K * t ^ 4)
    {x : M} (hx : x ∈ O) (i j : Fin 4) : F.covExtDeriv A a i j x = 0 := by
  obtain ⟨R, hR⟩ := hP.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
  refine eq_zero_of_setIntegral_le (μ := T.volume) (ι := Fin 4 × Fin 4) hO hOS hS hP hSP
    (φ := fun k x => F.covExtDeriv A a k.1 k.2 x) (ψ := fun k x => ⁅a x k.1, a x k.2⁆)
    (g := fun t x => 2 * F.energyDensity (A + t • a) x) (R := 2 * R ^ 2) (K := 2 * K) ?_
    (fun t => (QuaternionBundle.continuous_energyDensity (hA.add (ha.const_smul t))).const_mul 2)
    (fun t x hx => ?_) (fun x hx k => ?_) (h.mono fun t ht => ?_) hx (i, j)
  · refine ((QuaternionBundle.isSmooth_covExtDeriv hA.1 ha.1).continuous_norm.pow 2).congr
      fun x => ?_
    simp only [Pi.pow_apply, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  · simp only [F.two_mul_energyDensity, Fintype.sum_prod_type, curvature_add_smul hA ha t,
      h0 x hx, zero_add]
  · have h1 (i : Fin 4) : ‖a x i‖ ≤ R :=
      (PiLp.norm_apply_le _ i).trans ((Real.le_norm_self _).trans (hR x (hSP hx)))
    exact norm_lie_le _ _ (h1 _) (h1 _)
  · rw [integral_const_mul]
    linarith

/-- The square of the covariant exterior derivative in the direction of the time is continuous. -/
private theorem continuous_sum_sq_covExtDeriv {n : ℕ} {T : MetricFrame I M n}
    {F : QuaternionBundle T} {A a : ℝ × M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
    (hA : F.cylinder.IsConnection A) (ha : F.cylinder.IsConnection a) :
    Continuous fun p => ∑ i : Fin n, ‖F.cylinder.covExtDeriv A a 0 i.succ p‖ ^ 2 := by
  have h1 : F.cylinder.forms.IsSmooth fun p => WithLp.toLp 2 fun j => ⁅a p 0, a p j⁆ :=
    F.cylinder.isParallelPairing_lie.forms.isSmooth ha.isSmooth_apply_zero ha.1
  have h2 := ((hA.add ha).isSmooth_curvature_cylinder_zero.sub
    hA.isSmooth_curvature_cylinder_zero).sub (MetricBundle.isSmooth_forms_cylinder_iff.1 h1).2
  refine (h2.continuous_norm.pow 2).congr fun p => ?_
  rw [Pi.pow_apply, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h3 : F.cylinder.curvature (A + a) 0 i.succ p = _ :=
    QuaternionBundle.curvature_add (hA.1.isDiffAt p) (ha.1.isDiffAt p) 0 i.succ
  congr 2
  show F.cylinder.curvature (A + a) 0 i.succ p - F.cylinder.curvature A 0 i.succ p -
    ⁅a p 0, a p i.succ⁆ = _
  rw [h3, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_left]

/-- **A variation of a static connection** is static if its energy is of fourth order. -/
private theorem covExtDeriv_zero_eq_zero_of_setIntegral_le [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] {n : ℕ}
    {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A a : ℝ × M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hA : F.cylinder.IsConnection A)
    (ha : F.cylinder.IsConnection a) {S O P : Set (ℝ × M)} (hO : IsOpen O) (hOS : O ⊆ S)
    (hS : MeasurableSet S) (hP : IsCompact P) (hSP : S ⊆ P)
    (h0 : ∀ q ∈ S, ∀ i : Fin n, F.cylinder.curvature A 0 i.succ q = 0) {K : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∫ q in S,
      ∑ i : Fin n, ‖F.cylinder.curvature (A + t • a) 0 i.succ q‖ ^ 2 ∂T.cylinder.volume ≤ K * t ^ 4)
    {q : ℝ × M} (hq : q ∈ O) (i : Fin n) : F.cylinder.covExtDeriv A a 0 i.succ q = 0 := by
  obtain ⟨R, hR⟩ := hP.exists_bound_of_continuousOn ha.1.continuous_norm.continuousOn
  refine eq_zero_of_setIntegral_le (μ := T.cylinder.volume) (ι := Fin n) hO hOS hS hP hSP
    (φ := fun i q => F.cylinder.covExtDeriv A a 0 i.succ q) (ψ := fun i q => ⁅a q 0, a q i.succ⁆)
    (g := fun t q => ∑ i : Fin n, ‖F.cylinder.curvature (A + t • a) 0 i.succ q‖ ^ 2)
    (R := 2 * R ^ 2) (K := K) (continuous_sum_sq_covExtDeriv hA ha)
    (fun t => (hA.add (ha.const_smul t)).continuous_sum_sq_curvature_zero)
    (fun t q hq => ?_) (fun q hq k => ?_) h hq i
  · simp only [curvature_add_smul hA ha t, h0 q hq, zero_add]
  · have h1 (i : Fin (n + 1)) : ‖a q i‖ ≤ R :=
      (PiLp.norm_apply_le _ i).trans ((Real.le_norm_self _).trans (hR q (hSP hq)))
    exact norm_lie_le _ _ (h1 _) (h1 _)

end Bundle

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [T2Space L] {T' : MetricFrame I' L 4} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L}
  {ℓ c ρ r₀ : ℝ} {S : CircleSum N.Slice L M u ℓ} {U : FlatTube T' ℓ c (-1) ρ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A a : M → FormSpace}

/-- **Variations which cost no energy** are static on the side of the cylinder. -/
theorem CircleSum.IsSplit.covExtDeriv_eq_zero (h : S.IsSplit W G Q F' Q') (hu : U.map = u)
    (hℓ : 0 < ℓ) (hr₀ : S.radius 2 ≤ r₀) (hρ : r₀ < ρ) (hA : F.IsConnection A)
    (ha : F.IsConnection a)
    (h0 : ∀ q ∈ S.outer.source, ∀ i : Fin 3, F.curvature A 0 i.succ (S.outer q) = 0)
    (h1 : ∀ x ∉ S.cylinderPart ∪ S.inner '' (U.core r₀)ᶜ, ∀ i j, F.curvature A i j x = 0) {K : ℝ}
    (hK : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ R > 0,
      ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart,
          ∑ i : Fin 3, ‖F.curvature (A + t • a) 0 i.succ x‖ ^ 2 ∂T.volume ≤ K * t ^ 4 ∧
        ∫ x in (S.cylinderPart ∪ S.inner '' (U.core r₀)ᶜ)ᶜ,
          (F.stretch G).energyDensity (G.components (A + t • a)) x ∂(T.stretch G).volume ≤
            K * t ^ 4) {q : ℝ × N.Slice} (hq : q ∈ S.outer.source) (i : Fin 3) :
    F.covExtDeriv A a 0 i.succ (S.outer q) = 0 := by
  subst hu
  have hid := h.isIdentification_outer
  have h12 : S.size 1 < S.size 2 := S.strictMono_size (by decide)
  have hC := (S.isTube.isCompact_tubeBox (S.size 2)).isClosed
  obtain ⟨X, b, hX, hb, hXA, hint⟩ := h.exists_cylinder hA
  obtain ⟨x, -, hx, -, hxa, -⟩ := h.exists_cylinder ha
  have hsrc {q} (hq : q ∉ tubeBox S.tube (S.size 1)) : q ∈ S.outer.source := by
    rw [S.source_outer]
    exact fun h => hq (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le 1)) h)
  -- between the sides
  have hin : (U.core r₀)ᶜ ⊆ S.inner.source := by
    rw [S.source_inner, compl_subset_compl]
    exact image_mono fun v hv => le_trans hv ((S.strictMono_radius.monotone (Fin.zero_le 2)).trans
      hr₀)
  have hZc : IsClosed (S.cylinderPart ∪ S.inner '' (U.core r₀)ᶜ)ᶜ :=
    (S.isOpen_cylinderPart.union (S.inner.isOpen_image_of_subset_source
      (U.isCompact_core hℓ (by norm_num) hρ).isClosed.isOpen_compl hin)).isClosed_compl
  have hZ (q) (hq : q ∈ S.outer.source) (hq' : q ∈ interior (tubeBox S.tube (S.size 2)))
      (i j : Fin 4) : F.covExtDeriv A a i j (S.outer q) = 0 := by
    have h2 : S.outer '' (S.outer.source ∩ interior (tubeBox S.tube (S.size 2))) ⊆
        (S.cylinderPart ∪ S.inner '' (U.core r₀)ᶜ)ᶜ := by
      rintro _ ⟨q, hq, rfl⟩ (⟨q', hq', hqq'⟩ | ⟨p, hp, hpq⟩)
      · have h3 := S.outer.injOn (S.compl_tubeBox_subset hq') hq.1 hqq'
        exact hq' (interior_subset (h3 ▸ hq.2))
      · refine S.inner_notMem (fun h3 => hp ?_) (hpq ▸ S.outer.map_source hq.1)
        exact image_mono (fun v hv => le_trans hv hr₀) h3
    have h3 := covExtDeriv_eq_zero_of_setIntegral_le (F := F.stretch G)
      ((F.isConnection_components G).2 hA) ((F.isConnection_components G).2 ha)
      (S.outer.isOpen_image_of_subset_source (S.outer.open_source.inter isOpen_interior)
        inter_subset_left) h2 hZc.measurableSet (W.isEndSystem.isCompact_le 0)
      (fun x hx => not_lt.1 fun h' => hx (.inl (h.mem_cylinderPart h'))) (fun x hx i j => ?_)
      (K := K) (hK.mono fun t ht => ?_) (mem_image_of_mem _ ⟨hq, hq'⟩)
    · have h4 : PropertyP.rotated (G.toFun (S.outer q))
          (fun k l => F.covExtDeriv A a k l (S.outer q)) = 0 :=
        funext₂ fun k l => (QuaternionBundle.covExtDeriv_stretch G hA ha k l _).symm.trans (h3 k l)
      have h5 := congrArg (PropertyP.rotated (G.toFun (S.outer q))⁻¹) h4
      rw [PropertyP.rotated_rotated, Matrix.nonsing_inv_mul _ (G.det_pos _).ne'.isUnit,
        PropertyP.rotated_one] at h5
      exact (congrFun₂ h5 i j).trans (by simp [PropertyP.rotated])
    · rw [F.curvature_stretch G (hA.1.isSmoothAt _)]
      simp [PropertyP.rotated, h1 x hx]
    · rw [← G.components_smul, ← G.components_add]
      exact (ht 1 one_pos).2
  -- on the cylinder
  have hxX {q} (hq : q ∉ tubeBox S.tube (S.size 1)) (i : Fin 3) :
      N.bundle.cylinder.covExtDeriv X x 0 i.succ q = F.covExtDeriv A a 0 i.succ (S.outer q) := by
    have h2 := hid.extDeriv_comp (hsrc hq) (ha.1.isDiffAt _) 0 i.succ
    rw [MetricBundle.extDeriv, ← MetricBundle.deriv_congr_of_eventuallyEq (hxa q hq),
      ← MetricBundle.deriv_congr_of_eventuallyEq (hxa q hq)] at h2
    rw [QuaternionBundle.covExtDeriv, QuaternionBundle.covExtDeriv, (hXA q hq).eq_of_nhds,
      (hxa q hq).eq_of_nhds, ← h2]
    rfl
  have hcur {q} (hq : q ∉ tubeBox S.tube (S.size 1)) (t : ℝ) (i : Fin 3) :
      N.bundle.cylinder.curvature (X + t • x) 0 i.succ q =
        F.curvature (A + t • a) 0 i.succ (S.outer q) := by
    refine (QuaternionBundle.curvature_congr ?_ 0 i.succ).trans (QuaternionBundle.curvature_comp hid
      (hsrc hq) ((hA.add (ha.const_smul t)).1.isDiffAt _) 0 i.succ)
    filter_upwards [hXA q hq, hxa q hq] with q h1 h2
    simp [h1, h2]
  have hC1 {q} (hq : q ∉ tubeBox S.tube (S.size 2)) : q ∉ tubeBox S.tube (S.size 1) := fun h =>
    hq (tubeBox_mono h12.le h)
  have hcyl (q) (hq : q ∉ tubeBox S.tube (S.size 2)) (i : Fin 3) :
      N.bundle.cylinder.covExtDeriv X x 0 i.succ q = 0 := by
    set R := |q.1| + 1
    have hR : 0 < R := by positivity
    set P : Set (ℝ × N.Slice) := Icc (-(b + R)) (b + R) ×ˢ univ
    have hP : IsCompact P := isCompact_Icc.prod isCompact_univ
    refine covExtDeriv_zero_eq_zero_of_setIntegral_le hX hx
      (O := Ioo (-(b + R)) (b + R) ×ˢ univ \ tubeBox S.tube (S.size 2))
      (S := P \ tubeBox S.tube (S.size 2)) (K := K) ((isOpen_Ioo.prod isOpen_univ).sdiff hC)
      (sdiff_subset_sdiff_left (prod_mono_left Ioo_subset_Icc_self))
      (hP.isClosed.measurableSet.diff hC.measurableSet) hP sdiff_subset
      (fun q hq i => ?_) (hK.mono fun t ht => ?_) ⟨⟨?_, mem_univ _⟩, hq⟩ i
    · refine (QuaternionBundle.curvature_congr (hXA q (hC1 hq.2)) 0 i.succ).trans
        ((QuaternionBundle.curvature_comp hid (hsrc (hC1 hq.2)) (hA.1.isDiffAt _) 0 i.succ).trans
          (h0 q (hsrc (hC1 hq.2)) i))
    · refine le_trans (le_of_eq ?_) (ht R hR).1
      rw [(hint R hR).1]
      refine setIntegral_congr_fun (hP.isClosed.measurableSet.diff hC.measurableSet)
        fun q hq => ?_
      simp only [hcur (hC1 hq.2)]
    · exact abs_lt.1 (by linarith)
  by_cases hq1 : q ∈ tubeBox S.tube (S.size 1)
  · exact hZ q hq (S.isTube.tubeBox_subset_interior h12 hq1) _ _
  · have h2 := (interior_eq_empty_iff_dense_compl.1
      (interior_frontier hC)).open_subset_closure_inter
        (S.isTube.isCompact_tubeBox (S.size 1)).isClosed.isOpen_compl hq1
    have h3 : ∑ i : Fin 3, ‖N.bundle.cylinder.covExtDeriv X x 0 i.succ q‖ ^ 2 = 0 := by
      refine closure_minimal (fun p hp => Finset.sum_eq_zero fun i _ => ?_)
        (isClosed_eq (continuous_sum_sq_covExtDeriv hX hx) continuous_const) h2
      by_cases hpC : p ∈ tubeBox S.tube (S.size 2)
      · rw [hxX hp.1, hZ p (hsrc hp.1) (not_not.1 fun h => hp.2 (hC.frontier_eq ▸ ⟨hpC, h⟩)),
          norm_zero, zero_pow two_ne_zero]
      · rw [hcyl p hpC, norm_zero, zero_pow two_ne_zero]
    rw [← hxX hq1]
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h3 i (Finset.mem_univ i)

end FurtherProofs.InstantonKnot
