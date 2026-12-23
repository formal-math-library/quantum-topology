/-
Functions of pairs that are transverse to zero along trajectories.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.LimitPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.EquivariantDerivative

/-!
# Transverse functions of pairs

The derivative at time zero of a function of the pairs on a slice is taken on the decaying solutions
of the linearised flow equation.  If the function vanishes on a gauge orbit, it is a linear map on a
space of the dimension of the moduli space.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsTransverse f x y z`: the derivative is onto.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_linearMap_deriv`: the linear map.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsTransverse.finrank_le`,
  `FurtherProofs.MonopoleKnot.SliceDatum.IsTransverse.eq_orbitDirection`: dimensions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MonopoleFloer Filter Module
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Gauge

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu0 : ∀ x, u x ≠ 0)
  {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x y : MonopoleFloer.Field Y}
  {z h : ℝ → MonopoleFloer.Field Y}
include hn hg

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] in
/-- Gauge transforms of smooth paths of variations. -/
theorem isSmoothFamily_turnField (hh : IsSmoothFamily h) :
    IsSmoothFamily fun t => turnField he u g (h t) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => spinorSMul (direction he u y) (g y) 1 :=
    contMDiff_spinorSMul hn hg.1 contMDiff_const
  refine ⟨hh.1, (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hh.2
    (h1.comp contMDiff_snd)).congr fun p => ?_⟩
  simp [turnField, spinorSMul, mul_sub]

include hu0

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] in
/-- Gauge transforms of variations that decay. -/
theorem DecaysBetween.turnField (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hh : DecaysBetween he u x y h) : DecaysBetween he u (gaugeField he u g x)
      (gaugeField he u g y) fun t => turnField he u g (h t) := by
  have hs := isSmoothField_slice hh.1
  have key {l : Filter ℝ} {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
      (∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ TendsToField e l h (orbitDirection he u x f)) →
        ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
          TendsToField e l (fun t => MonopoleKnot.turnField he u g (h t))
            (orbitDirection he u (gaugeField he u g x) f) := by
    rintro ⟨f, hf, h1⟩
    refine ⟨f, hf, ?_⟩
    rw [orbitDirection_gaugeField hu0]
    exact ⟨h1.1, (h1.gaugeField hn hg hs (isSmoothField_orbitDirection hf hn hx)).2⟩
  exact ⟨isSmoothFamily_turnField hn hg hh.1, key hx hh.2.1, key hy hh.2.2⟩

/-- The linearised flow equation along a gauge transform. -/
theorem pairFlow_turnField (hq : IsTame he u q) (hz : IsSmoothFamily z) (hh : IsSmoothFamily h)
    (t : ℝ) : pairFlow he u q (fun t => gaugeField he u g (z t))
      (fun t => turnField he u g (h t)) t = turnField he u g (pairFlow he u q z h t) := by
  rw [pairFlow, fieldDerivative_gradient_gaugeField hu0 hn hq hg (isSmoothField_slice hz t)
    (isSmoothField_slice hh t), pairFlow, turnField_add, timeDeriv_one, timeDeriv_one]
  refine congrArg (· + _) (Prod.ext rfl (funext fun y => ?_))
  have h1 : HasDerivAt (fun s => spinorSMul (direction he u y) (g y) ((h s).2 y))
      (spinorSMul (direction he u y) (g y) (deriv (fun s => (h s).2 y) t)) t := by
    simp only [spinorSMul]
    exact ((contDiff_of_isSmoothFamily hh y).2.differentiable (by simp) t).hasDerivAt.mul_const _
  exact h1.deriv

end Gauge

section Families

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : MonopoleFloer.Field Y → V}
  (hf : ∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field Y}, IsSmoothFamily z →
    (∀ t, (z t).2 ≠ 0) → ContDiff ℝ ∞ fun t => f (z t))
  {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) (h0 : x.2 ≠ 0)
include hf hx h0

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A function which is smooth where the spinor does not vanish agrees near a pair with one which is
smooth everywhere. -/
theorem exists_contDiff_eventuallyEq : ∃ f' : MonopoleFloer.Field Y → V,
    (∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field Y}, IsSmoothFamily z →
      ContDiff ℝ ∞ fun t => f' (z t)) ∧ ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
        {z : P → MonopoleFloer.Field Y}, IsSmoothFamily z → z 0 = x →
          (fun t => f' (z t)) =ᶠ[𝓝 0] fun t => f (z t) := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have hy' : 0 < ‖x.2 y‖ := norm_pos_iff.2 hy
  let φ : ContDiffBump (x.2 y) := ⟨‖x.2 y‖ / 3, ‖x.2 y‖ / 2, by positivity, by linarith⟩
  let ρ (c : MonopoleFloer.Field Y) : MonopoleFloer.Field Y := x + φ (c.2 y) • (c - x)
  have h1 {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {z : P → MonopoleFloer.Field Y}
      (hz : IsSmoothFamily z) : ContDiff ℝ ∞ fun t => (z t).2 y :=
    contMDiff_iff_contDiff.1 (hz.2.comp (contMDiff_id.prodMk contMDiff_const))
  refine ⟨fun c => f (ρ c), fun {k z} hz => hf ⟨?_, ?_⟩ fun t ht => ?_, fun hz hz0 => ?_⟩
  · exact (hx.1.comp contMDiff_snd).add (((φ.contDiff.comp (h1 hz)).contMDiff.comp
      contMDiff_fst).smul (hz.1.sub (hx.1.comp contMDiff_snd)))
  · exact (hx.2.comp contMDiff_snd).add (((φ.contDiff.comp (h1 hz)).contMDiff.comp
      contMDiff_fst).smul (hz.2.sub (hx.2.comp contMDiff_snd)))
  · have h2 : x.2 y = -(φ ((z t).2 y) • ((z t).2 y - x.2 y)) :=
      eq_neg_of_add_eq_zero_left (congrFun ht y)
    have h3 : ‖φ ((z t).2 y) • ((z t).2 y - x.2 y)‖ ≤ ‖x.2 y‖ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg φ.nonneg]
      rcases le_total (‖x.2 y‖ / 2) ‖(z t).2 y - x.2 y‖ with h | h
      · rw [φ.zero_of_le_dist (by rwa [dist_eq_norm]), zero_mul]
        positivity
      · exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans h
    rw [← norm_neg, ← h2] at h3
    linarith
  · have h2 := (h1 hz).continuous.tendsto 0
    rw [hz0] at h2
    filter_upwards [h2.eventually φ.eventuallyEq_one] with t ht
    simp only [Pi.one_apply] at ht
    simp only [ρ, ht, one_smul, add_sub_cancel]

/-- **The chain rule** for functions which are smooth where the spinor does not vanish. -/
theorem fderiv_comp_of_ne_zero {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (hz0 : z 0 = x) :
    DifferentiableAt ℝ (fun t => f (z t)) 0 ∧ ∀ v, fderiv ℝ (fun t => f (z t)) 0 v =
      deriv (fun s : ℝ => f (x + s • timeDeriv 1 (fun s : ℝ => z (s • v)) 0)) 0 := by
  obtain ⟨f', hf', h1⟩ := exists_contDiff_eventuallyEq hf hx h0
  have h2 := h1 hz hz0
  have hd := (hf' hz).differentiable (by simp) 0
  refine ⟨hd.congr_of_eventuallyEq h2.symm, fun v => ?_⟩
  have hz' : IsSmoothFamily fun s : ℝ => z (s • v) :=
    isSmoothFamily_comp hz (contDiff_id.smul contDiff_const)
  have h3 := (hasDerivAt_comp_of_contDiff hf' hz').deriv
  have h4 := hd.lineDeriv_eq_fderiv (v := v)
  simp only [lineDeriv, zero_add, zero_smul, hz0] at h3 h4
  have h5 := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz' 1) 0
  rw [← h2.fderiv_eq, ← h4, h3]
  exact (h1 (isSmoothFamily_add_smul hx h5) (by simp)).deriv_eq

/-- The functions have derivatives along lines. -/
theorem differentiableAt_of_ne_zero {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) :
    DifferentiableAt ℝ (fun s : ℝ => f (x + s • v)) 0 := by
  obtain ⟨f', hf', h1⟩ := exists_contDiff_eventuallyEq hf hx h0
  have hz := isSmoothFamily_add_smul hx hv
  exact (hasDerivAt_comp_of_contDiff hf' hz).differentiableAt.congr_of_eventuallyEq
    (h1 hz (by simp)).symm

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative at a pair is additive. -/
theorem deriv_add_of_ne_zero {v w : MonopoleFloer.Field Y} (hv : IsSmoothField v)
    (hw : IsSmoothField w) : deriv (fun s : ℝ => f (x + s • (v + w))) 0 =
      deriv (fun s : ℝ => f (x + s • v)) 0 + deriv (fun s : ℝ => f (x + s • w)) 0 := by
  obtain ⟨f', hf', h1⟩ := exists_contDiff_eventuallyEq hf hx h0
  have h2 {v : MonopoleFloer.Field Y} (hv : IsSmoothField v) :=
    (h1 (isSmoothFamily_add_smul hx hv) (by simp)).deriv_eq
  rw [← h2 hv, ← h2 hw, ← h2 ⟨hv.1.add hw.1, hv.2.add hw.2⟩]
  exact deriv_add_of_contDiff hf' hx hv hw

end Families

namespace SliceDatum

/-- The function `f` of the pairs on the slice has a derivative at time zero that is onto on the
decaying solutions of the linearised flow equation along `z`. -/
def IsTransverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D : SliceDatum)
    (f : MonopoleFloer.Field D.Slice → E) (x y : MonopoleFloer.Field D.Slice)
    (z : ℝ → MonopoleFloer.Field D.Slice) : Prop :=
  ∀ c : E, ∃ h, DecaysBetween D.isLocalFrameOn D.field x y h ∧
    pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 ∧
      deriv (fun s : ℝ => f (z 0 + s • h 0)) 0 = c

variable {D : SliceDatum} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : MonopoleFloer.Field D.Slice → E}

/-- The derivative of a function which vanishes on a gauge orbit vanishes on gauge directions. -/
theorem deriv_orbitDirection_of_forall
    (hf : ∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
      (∀ t, (z t).2 ≠ 0) → ContDiff ℝ ∞ fun t => f (z t))
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (hs0 : x.2 ≠ 0)
    (h0 : ∀ g ∈ gaugeGroup D.Slice, f (gaugeField D.isLocalFrameOn D.field g x) = 0)
    {φ : D.Slice → ℝ} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ) :
    deriv (fun s : ℝ => f (x + s • orbitDirection D.isLocalFrameOn D.field x φ)) 0 = 0 := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have h1 := (fderiv_comp_of_ne_zero hf hx hs0 (z := fun b : Fin 1 → ℝ =>
    orbitPath D.isLocalFrameOn D.field x φ (b 0)) (isSmoothFamily_comp
      (isSmoothFamily_orbitPath hφ hn hx) (contDiff_apply ℝ ℝ 0)) (by simp [orbitPath])).2 1
  have h2 (s : ℝ) : f (orbitPath D.isLocalFrameOn D.field x φ s) = 0 := by
    rw [← gaugeField_exp hφ, h0 _ (exp_mem_gaugeGroup hφ _)]
  simp only [h2, fderiv_fun_const, Pi.zero_apply, zero_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one] at h1
  rw [timeDeriv_orbitPath] at h1
  exact h1.symm

variable (hD : D.IsRegular) {x y : MonopoleFloer.Field D.Slice}
  {z : ℝ → MonopoleFloer.Field D.Slice}
  (hx : D.IsGenerator x) (hy : D.IsGenerator y)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
  (hf : ∀ {k : ℕ} {z : (Fin k → ℝ) → MonopoleFloer.Field D.Slice}, IsSmoothFamily z →
    (∀ t, (z t).2 ≠ 0) → ContDiff ℝ ∞ fun t => f (z t))
  (h0 : ∀ g ∈ gaugeGroup D.Slice, f (gaugeField D.isLocalFrameOn D.field g (z 0)) = 0)
include hD hx hy hz hf h0

/-- **The derivative on decaying solutions** of a function which vanishes on the gauge orbit is a
linear map on a space of the dimension of the moduli space. -/
theorem IsRegular.exists_linearMap_deriv : ∃ n : ℕ, (n : ℤ) = D.flow x y ∧
    ∃ L : (Fin n → ℝ) →L[ℝ] E, ∀ h, DecaysBetween D.isLocalFrameOn D.field x y h →
      pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0 →
        ∃ a, deriv (fun s : ℝ => f (z 0 + s • h 0)) 0 = L a ∧ (a = 0 →
          ∃ φ : D.Slice → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧
            ∀ t, h t = orbitDirection D.isLocalFrameOn D.field (z t) φ) := by
  have hu0 := D.field_ne_zero
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field hu0
  have hx0 := isSmoothField_slice hz.smooth 0
  have hs0 := hz.spinor_ne_zero D.contMDiff_field hu0 D.isTame hx.spinor_ne_zero 0
  have hn' := Int.toNat_of_nonneg (hD.flow_nonneg hx hy hz)
  obtain ⟨v, hv, h1⟩ := (MonopoleKnot.hasDimension_iff D.contMDiff_field hu0 D.isTame hz
    hx.toIsMonopole hy.toIsMonopole _).1 ((hD.hasDimension_iff hx hy hz).2 hn')
  have hv0 (i) := isSmoothField_slice (hv i).1.1 0
  let F (b : Fin (D.flow x y).toNat → ℝ) : MonopoleFloer.Field D.Slice := z 0 + ∑ i, b i • v i 0
  have hF : IsSmoothFamily F := isSmoothFamily_add (isSmoothFamily_const hx0)
    (isSmoothFamily_sum _ fun i => isSmoothFamily_smul (isSmoothFamily_const (hv0 i))
      (contDiff_apply ℝ ℝ i))
  refine ⟨_, hn', fderiv ℝ (fun b => f (F b)) 0, fun h hh hh0 => ?_⟩
  obtain ⟨a, ⟨φ, hφ, hφt⟩, -⟩ := h1 h hh hh0
  refine ⟨a, ?_, fun ha => ⟨φ, hφ, fun t => by simpa [ha] using hφt t⟩⟩
  have h2 : IsSmoothField (∑ i, a i • v i 0) := isSmoothField_slice (P := ℝ) (isSmoothFamily_sum _
    fun i => isSmoothFamily_smul (isSmoothFamily_const (hv0 i)) (contDiff_const (c := a i))) 0
  have h3 : timeDeriv 1 (fun s : ℝ => F (s • a)) 0 = ∑ i, a i • v i 0 := by
    have h4 (s : ℝ) : F (s • a) = z 0 + s • ∑ i, a i • v i 0 := by
      simp [F, Finset.smul_sum, mul_smul]
    have h5 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (b c : V) :
        deriv (fun s : ℝ => b + s • c) 0 = c := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const c).const_add b).deriv
    simp only [h4, timeDeriv_one]
    exact Prod.ext (funext fun y => h5 _ _) (funext fun y => h5 _ _)
  rw [(fderiv_comp_of_ne_zero hf hx0 hs0 hF (by simp [F])).2, h3, hφt,
    deriv_add_of_ne_zero hf hx0 hs0 h2 (isSmoothField_orbitDirection hφ hn hx0),
    deriv_orbitDirection_of_forall hf hx0 hs0 h0 hφ, add_zero]

/-- Transverse functions have at most as many real values as the dimension of the moduli space. -/
theorem IsTransverse.finrank_le (ht : D.IsTransverse f x y z) : (finrank ℝ E : ℤ) ≤ D.flow x y := by
  obtain ⟨n, hn, L, hL⟩ := hD.exists_linearMap_deriv hx hy hz hf h0
  have h1 : LinearMap.range (L : (Fin n → ℝ) →ₗ[ℝ] E) = ⊤ := LinearMap.range_eq_top.2 fun c => by
    obtain ⟨h, hh, hh0, rfl⟩ := ht c
    obtain ⟨a, ha, -⟩ := hL h hh hh0
    exact ⟨a, ha.symm⟩
  have h2 := LinearMap.finrank_range_le (L : (Fin n → ℝ) →ₗ[ℝ] E)
  rw [h1, finrank_top, finrank_fin_fun] at h2
  omega

/-- If there are no more dimensions, only gauge directions are mapped to zero. -/
theorem IsTransverse.eq_orbitDirection [FiniteDimensional ℝ E] (ht : D.IsTransverse f x y z)
    (hm : D.flow x y ≤ finrank ℝ E) {h : ℝ → MonopoleFloer.Field D.Slice}
    (hh : DecaysBetween D.isLocalFrameOn D.field x y h)
    (hh0 : pairFlow D.isLocalFrameOn D.field D.perturbation z h = 0)
    (hd : deriv (fun s : ℝ => f (z 0 + s • h 0)) 0 = 0) : ∃ φ : D.Slice → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ ∧ ∀ t, h t = orbitDirection D.isLocalFrameOn D.field (z t) φ := by
  have hm' := ht.finrank_le hD hx hy hz hf h0
  obtain ⟨n, hn, L, hL⟩ := hD.exists_linearMap_deriv hx hy hz hf h0
  have h1 : Function.Surjective (L : (Fin n → ℝ) →ₗ[ℝ] E) := fun c => by
    obtain ⟨h, hh, hh0, rfl⟩ := ht c
    obtain ⟨a, ha, -⟩ := hL h hh hh0
    exact ⟨a, ha.symm⟩
  have h2 := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : (Fin n → ℝ) →ₗ[ℝ] E)) (by rw [finrank_fin_fun]; omega)).2 h1
  obtain ⟨a, ha, ha'⟩ := hL h hh hh0
  exact ha' (h2 (ha.symm.trans (hd.trans (map_zero L).symm)))

end SliceDatum

end FurtherProofs.MonopoleKnot
