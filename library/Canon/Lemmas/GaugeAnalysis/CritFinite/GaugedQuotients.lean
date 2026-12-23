/-
Automorphisms that make small differences of connections small with all derivatives.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.CriticalLimitChart
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeQuotient
import Canon.Lemmas.GaugeAnalysis.CritFinite.IntertwinerBounds
import Canon.Lemmas.GaugeAnalysis.CritFinite.IntertwinerForm
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationCompatible
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationNorm
import Canon.Lemmas.GaugeAnalysis.CritFinite.ScaledBounds
import Canon.Lemmas.GaugeAnalysis.Marking.Transport

/-!
# Differences of connections in axial gauges

Let connections of one marked bundle differ from a given one by `O(δ)` on the half cubes of patches
that cover, with `δ` tending to zero, and let the differences in axial gauges be `O(δ)` with all
derivatives.  Then the averaged intertwiners of these gauges are automorphisms `O(δ)` near one,
hence compatible with the marking, after which the differences are `O(δ)` with all derivatives.

## Main results

* `GaugeAnalysis.isBoundedFamily_change_quotient`: changes of gauge.
* `GaugeAnalysis.exists_quotient_bounded`: the automorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric InstantonWeb Gauge.RadialGauge

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)}

namespace Patch

variable (a b : Patch A)

/-- Pulled back components on the overlap of two patches are bounded to the order of those in
the second patch. -/
theorem isBoundedFamily_pullBack [T2Space M] [IsManifold I ∞ M] {ι : Type*} {k : ℕ}
    {c : ι → Fin 3 → Coord 3 → End3}
    (hc : ∀ ν, IsBoundedFamily k (fun t => c t ν) (cube 3 (7 / 8))) (μ : Fin 3) :
    IsBoundedFamily k (fun t => (a.overlap b (7 / 8) (by norm_num)).pullBack (c t) μ)
      (a.overlap b (7 / 8) (by norm_num)).set := by
  set l := a.overlap b (7 / 8) (by norm_num)
  obtain ⟨K, hK, hlK, hKd⟩ := a.exists_isCompact_overlap b (7 / 8) (by norm_num)
  have hd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (a.overlapMap b) y) (a.overlapDomain b) :=
    (a.contDiffOn_overlapMap b).fderiv_of_isOpen (a.isOpen_overlapDomain b) le_rfl
  refine IsBoundedFamily.sum Finset.univ l.isOpen_set fun ν _ => ?_
  refine IsBoundedFamily.bilinear (g := fun t y => c t ν (l.map y))
    (IsBoundedFamily.of_smooth (ψ := fun y => fderiv ℝ l.map y (EuclideanSpace.single μ 1) ν)
      l.isOpen_set (a.isOpen_overlapDomain b)
      ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
        (hd.clm_apply contDiffOn_const)) hK hlK hKd)
    ((hc ν).comp_right l.isOpen_set (a.isOpen_overlapDomain b) (a.contDiffOn_overlapMap b) hK hlK
      hKd fun y hy => b.pointInv_mem (by norm_num) hy.2)
    (ContinuousLinearMap.lsmul ℝ ℝ (E := End3))

end Patch

/-- The algebra of a difference after a change of gauge near one. -/
theorem quotient_algebra {R : Type*} [Ring R] [Module ℝ R] [SMulCommClass ℝ R R]
    [IsScalarTower ℝ R R] (c : ℝ) (v sv α α' D : R) :
    c • (v * α' * sv + v * D - α) =
      v * (c • (α' - α)) * sv + c • (v - 1) * α * sv + α * (c • (sv - 1)) + v * (c • D) := by
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
  congr 1
  noncomm_ring

variable {U w : Set M} {P : BifoldBundle A} {s : Finset (Patch A)}
  (hcov : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2))
  {B : FrameOneForm A} (hB : P.IsConnection B) {B' : ℕ → FrameOneForm A}
  (hB' : ∀ n, P.IsConnection (B' n)) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
  (hbd : ∀ n, IsPatchBound (s : Set (Patch A)) (B' n - B) (δ n))

include hcov hB hB' hδ hbd

/-- The quotients of the pulled back differences are bounded on smaller cubes. -/
theorem isBoundedFamily_pull_quotient (a : Patch A) (μ : Fin 3) {r : ℝ} (hr : r < 1) :
    IsBoundedFamily 0
      (fun t x => (δ t)⁻¹ • (a.pullForm (B' t) μ x - a.pullForm B μ x)) (cube 3 r) := by
  obtain ⟨K, -, hKb⟩ := exists_bound_pull (S := (∅ : Set M)) (fun p _ => hcov p) P a hr
  refine .of_norm_le (isOpen_cube r) (fun t => (((a.contDiffOn_pullForm (hB' t) μ).sub
    (a.contDiffOn_pullForm hB μ)).mono (a.cube_subset hr.le)).const_smul _) (C := K)
    fun t x hx => ?_
  rw [← a.pullForm_sub, norm_smul, norm_inv, Real.norm_of_nonneg (hδ t).le,
    inv_mul_le_iff₀ (hδ t), mul_comm]
  exact hKb _ _ (isOneForm_sub (hB' t) hB) (hδ t).le (hbd t) x hx μ

variable {u : Patch A → Coord 3 → End3} {u' : ℕ → Patch A → Coord 3 → End3}
  (hu : ∀ a : Patch A, a.IsGauge B (u a)) (hu' : ∀ n, ∀ a : Patch A, a.IsGauge (B' n) (u' n a))

include hu hu'

/-- The quotients of the axial gauges are bounded. -/
theorem isBoundedFamily_gauge_quotient (a : Patch A) {r : ℝ} (hr : r < 1) :
    IsBoundedFamily 0 (fun t x => (δ t)⁻¹ • (u' t a x - u a x)) (cube 3 r) :=
  a.isBoundedFamily_gauge_sub (B := fun _ => B) (B' := B') (u := fun _ => u a)
    (fun _ => hu a) (fun t => hu' t a) hr.le _
    fun μ => isBoundedFamily_pull_quotient hcov hB hB' hδ hbd a μ hr

variable (hcr' : ∀ k, ∀ a ∈ s, ∀ r < 1, ∀ μ,
    IsBoundedFamily k (fun n => a.gaugedForm (B' n) (u' n a) μ) (cube 3 r))
  (hq : ∀ k, ∀ a ∈ s, ∀ r < 1, ∀ μ, IsBoundedFamily k (fun t x =>
    (δ t)⁻¹ • (a.gaugedForm (B' t) (u' t a) μ x - a.gaugedForm B (u a) μ x)) (cube 3 r))

include hcr' hq

variable [T2Space M] [IsManifold I ∞ M]

/-- **Changes of gauge** differ by the scale with all derivatives, and are bounded. -/
theorem isBoundedFamily_change_quotient (k : ℕ) {a b : Patch A} (ha : a ∈ s) (hb : b ∈ s) :
    IsBoundedFamily k (fun t => a.frameChange b P (u' t))
        (a.overlap b (7 / 8) (by norm_num)).set ∧
      IsBoundedFamily k (fun (_ : ℕ) => a.frameChange b P u)
        (a.overlap b (7 / 8) (by norm_num)).set ∧
      IsBoundedFamily k (fun t x =>
        (δ t)⁻¹ • (a.frameChange b P (u' t) x - a.frameChange b P u x))
        (a.overlap b (7 / 8) (by norm_num)).set := by
  set l := a.overlap b (7 / 8) (by norm_num) with hl
  have h78 : (7 / 8 : ℝ) < 1 := by norm_num
  have hsub : l.set ⊆ cube 3 (7 / 8) := fun x hx => hx.1
  have hcr : ∀ k, ∀ a ∈ s, ∀ r < 1, ∀ μ,
      IsBoundedFamily k (fun _ : ℕ => a.gaugedForm B (u a) μ) (cube 3 r) := fun k a _ r hr μ =>
    .of_smooth (isOpen_cube _) (isOpen_cube 1) (a.contDiffOn_gaugedForm hB (hu a) μ)
      (Patch.isCompact_closure_cube _) subset_closure (closure_cube_subset hr)
  have hform : ∀ {v : ℕ → Patch A → Coord 3 → End3} {C : ℕ → FrameOneForm A},
      (∀ t, P.IsConnection (C t)) → (∀ t, ∀ c : Patch A, c.IsGauge (C t) (v t c)) →
      (∀ a ∈ s, ∀ r < 1, ∀ μ,
        IsBoundedFamily k (fun n => a.gaugedForm (C n) (v n a) μ) (cube 3 r)) → ∀ μ,
      IsBoundedFamily k (fun t => a.gaugedForm (C t) (v t a) μ) l.set ∧
        IsBoundedFamily k (fun t => l.pullBack (b.gaugedForm (C t) (v t b)) μ) l.set ∧
        IsBoundedFamily (k + 1) (fun t => a.frameChange b P (v t)) l.set := by
    intro v C hC hv hcr
    have h1 : ∀ μ, IsBoundedFamily k (fun t => a.gaugedForm (C t) (v t a) μ) l.set :=
      fun μ => (hcr a ha _ h78 μ).mono l.isOpen_set hsub
    have h2 : ∀ μ, IsBoundedFamily k (fun t => l.pullBack (b.gaugedForm (C t) (v t b)) μ) l.set :=
      fun μ => a.isBoundedFamily_pullBack b (fun ν => hcr b hb _ h78 ν) μ
    refine fun μ => ⟨h1 μ, h2 μ, IsBoundedFamily.of_gaugeChange
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (.of_norm_le l.isOpen_set
        (fun t => l.contDiffOn_change (P := P) (hv t a).1 (hv t b).1) (C := 1)
        fun t y hy => norm_le_one_of_isRotation
          (l.isRotation_change (hv t a).2.1 (hv t b).2.1 hy)) h2 h1 fun t e y hy => ?_⟩
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact l.fderiv_change (hC t) (hv t a) (hv t b) hy e
  have hB2 := hform (v := fun _ => u) (C := fun _ => B) (fun _ => hB) (fun _ => hu) (hcr k)
  have hB'2 := hform (v := u') (C := B') hB' hu' (hcr' k)
  refine ⟨(hB'2 0).2.2.of_le k.le_succ, (hB2 0).2.2.of_le k.le_succ, ?_⟩
  refine (IsBoundedFamily.of_gaugeChange_sub (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (hB2 0).2.2 (hB'2 0).2.2 (fun t => (δ t)⁻¹) (fun e => (hB2 e).2.1) (fun e => (hB'2 e).1)
    (a' := fun e (_ : ℕ) => a.gaugedForm B (u a) e)
    (a₁ := fun e t => l.pullBack (b.gaugedForm (B' t) (u' t b)) e)
    (fun e => ?_) (fun e => ?_) (fun t e y hy => ?_) (fun t e y hy => ?_) ?_).of_le k.le_succ
  · refine (a.isBoundedFamily_pullBack b (c := fun t ν x =>
      (δ t)⁻¹ • (b.gaugedForm (B' t) (u' t b) ν x - b.gaugedForm B (u b) ν x))
      (fun ν => hq k b hb _ h78 ν) e).congr fun t x _ => ?_
    simp only [PatchLink.pullBack, ← Finset.sum_sub_distrib, Finset.smul_sum, ← smul_sub]
    exact Finset.sum_congr rfl fun ν _ => smul_comm _ _ _
  · exact (hq k a ha _ h78 e).mono l.isOpen_set hsub
  · rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact l.fderiv_change hB (hu a) (hu b) hy e
  · rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact l.fderiv_change (hB' t) (hu' t a) (hu' t b) hy e
  · have hga := isBoundedFamily_gauge_quotient hcov hB hB' hδ hbd hu hu' a h78
    have hgb := isBoundedFamily_gauge_quotient hcov hB hB' hδ hbd hu hu' b h78
    obtain ⟨Ca, -, hCa⟩ := hga.exists_norm_le
    obtain ⟨Cb, -, hCb⟩ := hgb.exists_norm_le
    refine .of_norm_le l.isOpen_set (fun t => ((l.contDiffOn_change (P := P) (hu' t a).1
      (hu' t b).1).sub (l.contDiffOn_change (P := P) (hu a).1 (hu b).1)).const_smul _)
      (C := Cb + Ca) fun t x hx => ?_
    have hm : l.map x ∈ cube 3 (7 / 8) := b.pointInv_mem (by norm_num) hx.2
    have ha1 := l.subset_cube hx
    have hT : P.transition a.index b.index (a.toFun x) (b.toFun (l.map x)) ∈ unitary End3 :=
      mem_unitary_of_isRotation (P.isRotation _ _ _ _ (a.mapsTo (a.cube_subset le_rfl ha1))
        (b.mapsTo (b.cube_subset le_rfl (l.mapsTo hx))) (l.point_eq x hx).symm)
    show ‖(δ t)⁻¹ • (star (u' t b (l.map x)) * _ * u' t a x -
      star (u b (l.map x)) * _ * u a x)‖ ≤ _
    set T := P.transition a.index b.index (a.toFun x) (b.toFun (l.map x))
    have e : (δ t)⁻¹ • (star (u' t b (l.map x)) * T * u' t a x -
        star (u b (l.map x)) * T * u a x) =
        star ((δ t)⁻¹ • (u' t b (l.map x) - u b (l.map x))) * (T * u' t a x) +
          star (u b (l.map x)) * T * ((δ t)⁻¹ • (u' t a x - u a x)) := by
      simp only [star_smul, star_trivial, star_sub, mul_smul_comm, smul_mul_assoc, ← smul_add,
        mul_sub, sub_mul, mul_assoc]
      abel_nf
    refine le_of_eq_of_le (congrArg norm e) ?_
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [CStarRing.norm_mul_mem_unitary _ (mul_mem hT
        (mem_unitary_of_isRotation ((hu' t a).2.1 x ha1))), norm_star]
      exact hCb t _ hm
    · rw [CStarRing.norm_mem_unitary_mul _ (mul_mem (Unitary.star_mem
        (mem_unitary_of_isRotation ((hu b).2.1 _ (l.mapsTo hx)))) hT)]
      exact hCa t x hx.1

/-- **The automorphisms.**  After automorphisms compatible with the marking, the differences are
bounded by the scale with all derivatives. -/
theorem exists_quotient_bounded [FiniteDimensional ℝ E] [CompactSpace M]
    (L : SpinLift P (U \ (∅ ∪ w))) (hδ0 : Tendsto δ atTop (𝓝 0)) :
    ∃ N, ∃ τ : ℕ → FrameZeroForm A,
      (∀ n, P.IsBundleIso P (τ n) ∧ L.IsCompatible L (U \ (∅ ∪ w)) (τ n)) ∧
      ∀ a ∈ s, ∀ μ k, IsBoundedFamily k (fun n x => (δ (N + n))⁻¹ •
        (a.pullForm (Marking.carriedForm (τ n) (B' (N + n))) μ x - a.pullForm B μ x))
        (cube 3 (3 / 4)) := by
  obtain ⟨ρ, hρ⟩ := exists_patchPartition s hcov
  have h34 : (3 / 4 : ℝ) < 1 := by norm_num
  have hfu : IsFrameField s u := fun b _ => ⟨(hu b).1, (hu b).2.1⟩
  have hfu' : ∀ n, IsFrameField s (u' n) := fun n b _ => ⟨(hu' n b).1, (hu' n b).2.1⟩
  have hchg := fun k {a b : Patch A} (ha : a ∈ s) (hb : b ∈ s) =>
    isBoundedFamily_change_quotient hcov hB hB' hδ hbd hu hu' hcr' hq k ha hb
  have hsmall : ∀ C η : ℝ, 0 < η → ∀ᶠ n in atTop, δ n * C < η := fun C η hη => by
    have ht := hδ0.mul_const C
    rw [zero_mul] at ht
    exact ht.eventually (gt_mem_nhds hη)
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ n ≥ N₀, ∀ a ∈ s, ∀ b ∈ s,
      ∀ x ∈ (a.overlap b (7 / 8) (by norm_num)).set,
        ‖a.frameChange b P (u' n) x - a.frameChange b P u x‖ ≤ retractionRadius / 2 := by
    refine eventually_atTop.1 ((Finset.eventually_all s).2 fun a ha =>
      (Finset.eventually_all s).2 fun b hb => ?_)
    obtain ⟨C, -, hC⟩ := (hchg 0 ha hb).2.2.exists_norm_le
    filter_upwards [hsmall C _ (half_pos retractionRadius_pos)] with n hn x hx
    have h1 := hC n x hx
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hδ n).le, inv_mul_le_iff₀ (hδ n)] at h1
    exact h1.trans hn.le
  set σ : ℕ → ℕ := fun n => N₀ + n
  have hclose : ∀ n, ∀ a ∈ s, ∀ b ∈ s, ∀ x ∈ (a.overlap b (7 / 8) (by norm_num)).set,
      ‖a.frameChange b P (u' (σ n)) x - a.frameChange b P u x‖ ≤ retractionRadius / 2 :=
    fun n => hN₀ _ (Nat.le_add_right _ _)
  have hηr : retractionRadius / 2 < retractionRadius := half_lt_self retractionRadius_pos
  choose τ hτ hτv using fun n => exists_isBundleIso_intertwiner (P := P) (Q := P) hρ
    (hfu' (σ n)) hfu hηr (hclose n)
  set v : ℕ → Patch A → Coord 3 → End3 := fun n a => a.intertwiner ρ P P (u' (σ n)) u
  have hv : ∀ k, ∀ a ∈ s, IsBoundedFamily k (fun n => v n a) (cube 3 (3 / 4)) ∧
      IsBoundedFamily k (fun n x => (δ (σ n))⁻¹ • (v n a x - 1)) (cube 3 (3 / 4)) := fun k a ha =>
    ⟨a.isBoundedFamily_intertwiner (P := fun _ : ℕ => P) (Q := fun _ => P)
      (u := fun n => u' (σ n)) (w := fun _ => u) hρ ha (fun _ => hfu) hηr
      (fun n => hclose n a ha) (fun b hb => (hchg k ha hb).1.comp_index σ)
      (fun b hb => (hchg k ha hb).2.1),
    a.isBoundedFamily_intertwiner_sub (P := fun _ : ℕ => P) (Q := fun _ => P)
      (u := fun n => u' (σ n)) (w := fun _ => u) hρ ha (fun _ => hfu) hηr
      (fun n => hclose n a ha) (fun b hb => (hchg k ha hb).1.comp_index σ)
      (fun b hb => (hchg k ha hb).2.1) (fun b hb => (hchg k ha hb).2.2.comp_index σ)⟩
  have hcube : cube 3 (3 / 4) ⊆ cube 3 1 := cube_mono h34.le
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, ∀ n ≥ N₁, ∀ a ∈ s, ∀ x ∈ cube 3 (3 / 4),
      ‖τ n a.index (a.toFun x) - 1‖ < 1 := by
    refine eventually_atTop.1 ((Finset.eventually_all s).2 fun a ha => ?_)
    obtain ⟨Cv, -, hCv⟩ := (hv 0 a ha).2.exists_norm_le
    obtain ⟨Cu, -, hCu⟩ :=
      (isBoundedFamily_gauge_quotient hcov hB hB' hδ hbd hu hu' a h34).exists_norm_le
    filter_upwards [(tendsto_add_atTop_nat N₀).eventually (hsmall (Cv + Cu) 1 one_pos)]
      with n hn x hx
    rw [add_comm n N₀] at hn
    have hx1 := hcube hx
    have h1 := hCv n x hx
    have h2 := hCu (σ n) x hx
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hδ _).le, inv_mul_le_iff₀ (hδ _)] at h1 h2
    have hua := mem_unitary_of_isRotation ((hu a).2.1 x hx1)
    have hua' := mem_unitary_of_isRotation ((hu' (σ n) a).2.1 x hx1)
    have e : (τ n a.index (a.toFun x) - 1) * u' (σ n) a x =
        u a x * (v n a x - 1) - (u' (σ n) a x - u a x) := by
      rw [show v n a x = star (u a x) * τ n a.index (a.toFun x) * u' (σ n) a x from
        (hτv n a ha x hx).symm]
      simp only [mul_sub, ← mul_assoc, (Unitary.mem_iff.1 hua).2, one_mul, sub_mul, mul_one]
      abel
    rw [← CStarRing.norm_mul_mem_unitary (τ n a.index (a.toFun x) - 1) hua', e]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [CStarRing.norm_mem_unitary_mul _ hua]
    exact (add_le_add h1 h2).trans_lt (by rw [← mul_add]; exact hn)
  refine ⟨N₀ + N₁, fun n => τ (N₁ + n), fun n => ⟨hτ _,
    isCompatible_of_near_one (hτ _) (fun i x hx => ?_) L _⟩, fun a ha μ k => ?_⟩
  · obtain ⟨a, ha, z, hz, hzp⟩ := hcov (A.chart i x)
    have hz' : z ∈ cube 3 (3 / 4) := cube_mono (by norm_num) hz
    rw [norm_sub_one_eq (hτ _) hx (a.mapsTo (a.cube_subset le_rfl (hcube hz'))) hzp.symm]
    exact hN₁ _ (Nat.le_add_right _ _) a ha z hz'
  · have hfix : IsBoundedFamily k (fun (_ : ℕ) => u a) (cube 3 (3 / 4)) :=
      .of_smooth (isOpen_cube _) (isOpen_cube 1) (hu a).1 (Patch.isCompact_closure_cube _)
        subset_closure (closure_cube_subset h34)
    have hG : IsBoundedFamily k (fun n x => (δ (σ n))⁻¹ •
        (a.gaugedForm (Marking.carriedForm (τ n) (B' (σ n))) (u a) μ x - a.gaugedForm B (u a) μ x))
        (cube 3 (3 / 4)) := by
      have hvs : ∀ j, IsBoundedFamily j (fun n x => star (v n a x)) (cube 3 (3 / 4)) := fun j =>
        (hv j a ha).1.clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap
      have hqs : ∀ j, IsBoundedFamily j (fun n x => (δ (σ n))⁻¹ • (star (v n a x) - 1))
          (cube 3 (3 / 4)) := fun j =>
        ((hv j a ha).2.clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap).congr
          fun n x _ => show _ = star ((δ (σ n))⁻¹ • (v n a x - 1)) by
            simp [star_smul, star_sub]
      have hB0 : IsBoundedFamily k (fun (_ : ℕ) => a.gaugedForm B (u a) μ) (cube 3 (3 / 4)) :=
        .of_smooth (isOpen_cube _) (isOpen_cube 1) (a.contDiffOn_gaugedForm hB (hu a) μ)
          (Patch.isCompact_closure_cube _) subset_closure (closure_cube_subset h34)
      refine ((((((hv k a ha).1.mul ((hq k a ha _ h34 μ).comp_index σ)).mul (hvs k)).add
          (((hv k a ha).2.mul hB0).mul (hvs k))).add (hB0.mul (hqs k))).add ((hv k a ha).1.mul
            ((hqs (k + 1)).fderiv_apply (EuclideanSpace.single μ 1)))).congr fun n x hx => ?_
      have hd : DifferentiableAt ℝ (fun y => star (v n a y)) x :=
        ((hvs 0).contDiffAt n hx).differentiableAt (by simp)
      rw [a.gaugedForm_of_carries_of_eqOn (hτ n) (Marking.carries_carriedForm (hτ n))
        (hu' (σ n) a).1 (hu' (σ n) a).2.1 (hu a).1 (isOpen_cube _) hcube
        (fun y hy => hτv n a ha y hy) μ hx]
      simp only [transformed, star_star]
      rw [quotient_algebra, fderiv_fun_const_smul (hd.sub_const 1), fderiv_sub_const]
      rfl
    refine (((hfix.mul hG).mul (hfix.clm (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap)
      ).comp_index (N₁ + ·)).congr fun n x hx => ?_
    have hx1 := hcube hx
    rw [show N₀ + N₁ + n = σ (N₁ + n) from add_assoc _ _ _,
      a.pullForm_eq_gaugedForm _ ((hu a).2.1 x hx1) μ,
      a.pullForm_eq_gaugedForm B ((hu a).2.1 x hx1) μ]
    show _ = u a x * _ * star (u a x)
    rw [sub_sub_sub_cancel_right, ← sub_mul, ← mul_sub, mul_smul_comm, smul_mul_assoc]

end GaugeAnalysis

end
