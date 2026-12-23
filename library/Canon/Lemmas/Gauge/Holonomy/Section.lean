/-
Smooth sections of the `SU(2)`-bundle of a path transport on a manifold of dimension at most
three.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.SU2Rep.SU2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The bundle of an `SU(2)` path transport is trivial in dimension at most three

For a path transport with values in `SU(2)` on a compact manifold of dimension less than four
there is a function `g` to `SU(2)` which turns every potential `u` of a finite family into the
smooth function `u g`.  The flat bundle `ℂ²` of the transport has finitely many sections spanning
every fibre; by the dimension of the set of bad parameters some combination vanishes nowhere, and
a non-zero vector of `ℂ²` is the first column of exactly one element of `SU(2)` up to scale.

## Main definitions and results

* `Gauge.unitFrame w`: the element of `SU(2)` with first column a positive multiple of `w`.
* `Gauge.exists_smooth_potential_mul`: the function `g`.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set SU2Rep

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

/-- The matrix with first column `w` in the form of a quaternion. -/
def columnMatrix (w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![w 0, -starRingEnd ℂ (w 1); w 1, starRingEnd ℂ (w 0)]

/-- The squared length of a vector of `ℂ²`. -/
def columnNormSq (w : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (w 0) + Complex.normSq (w 1)

/-- The squared length of a vector that is not zero is positive. -/
theorem columnNormSq_pos {w : Fin 2 → ℂ} (hw : w ≠ 0) : 0 < columnNormSq w := by
  by_contra h
  have h0 := Complex.normSq_nonneg (w 0)
  have h1 := Complex.normSq_nonneg (w 1)
  simp only [columnNormSq, not_lt] at h
  exact hw (funext (Fin.forall_fin_two.2
    ⟨Complex.normSq_eq_zero.1 (by linarith), Complex.normSq_eq_zero.1 (by linarith)⟩))

/-- The normalised matrix of a vector that is not zero lies in `SU(2)`. -/
theorem inv_sqrt_smul_columnMatrix_mem {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    (Real.sqrt (columnNormSq w))⁻¹ • columnMatrix w ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h := columnNormSq_pos hw
  rw [mem_specialUnitaryGroup_fin_two_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [columnMatrix]
  · simp [columnMatrix]
  · set s := Real.sqrt (columnNormSq w)
    have hs : s * s = columnNormSq w := Real.mul_self_sqrt h.le
    simp only [Matrix.smul_apply, columnMatrix, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Complex.real_smul,
      map_mul, Complex.normSq_neg, Complex.normSq_conj, Complex.normSq_ofReal]
    rw [← Complex.ofReal_add, ← mul_add, ← mul_inv]
    change ((((s * s)⁻¹) * columnNormSq w : ℝ) : ℂ) = 1
    rw [hs, inv_mul_cancel₀ h.ne', Complex.ofReal_one]

open Classical in
/-- The element of `SU(2)` whose first column is the direction of `w`; it is `1` for `w = 0`. -/
def unitFrame (w : Fin 2 → ℂ) : specialUnitaryGroup (Fin 2) ℂ :=
  if hw : w = 0 then 1 else ⟨_, inv_sqrt_smul_columnMatrix_mem hw⟩

/-- The value of the frame of a vector that is not zero. -/
theorem coe_unitFrame {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    (unitFrame w : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.sqrt (columnNormSq w))⁻¹ • columnMatrix w := by
  rw [unitFrame, dif_neg hw]

/-- The frame is equivariant: the frame of `a w` is `a` times the frame of `w`. -/
theorem unitFrame_mulVec (a : specialUnitaryGroup (Fin 2) ℂ) {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    (a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w ≠ 0 ∧
      unitFrame ((a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) = a * unitFrame w := by
  obtain ⟨h1, h2, h3⟩ := (mem_specialUnitaryGroup_fin_two_iff a.1).1 a.2
  have hne : (a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w ≠ 0 := by
    intro h
    refine hw ?_
    have := congrArg (fun v => ((a⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v) h
    simpa only [Matrix.mulVec_mulVec, Matrix.mulVec_zero, ← Submonoid.coe_mul, inv_mul_cancel,
      Submonoid.coe_one, Matrix.one_mulVec] using this
  have hcol : columnMatrix ((a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) = a.1 * columnMatrix w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [columnMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h1, h2] <;>
      ring
  have hns : columnNormSq ((a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) = columnNormSq w := by
    have hd : ∀ v, (columnMatrix v).det = (columnNormSq v : ℂ) := fun v => by
      rw [Matrix.det_fin_two]
      simp [columnMatrix, columnNormSq, Complex.normSq_eq_conj_mul_self]
      ring
    have := hd ((a : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w)
    rw [hcol, Matrix.det_mul, hd, (Matrix.mem_specialUnitaryGroup_iff.1 a.2).2, one_mul] at this
    exact_mod_cast this.symm
  refine ⟨hne, Subtype.ext ?_⟩
  rw [Submonoid.coe_mul, coe_unitFrame hne, coe_unitFrame hw, hcol, hns, mul_smul_comm]

/-- The frame is smooth at the vectors that are not zero. -/
theorem contDiffAt_unitFrame {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun v => (unitFrame v : Matrix (Fin 2) (Fin 2) ℂ)) w := by
  let C : (Fin 2 → ℂ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := columnMatrix
      map_add' := fun v v' => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [columnMatrix] <;> ring
      map_smul' := fun r v => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [columnMatrix] }
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun v : Fin 2 → ℂ => Complex.normSq (v i) := fun i => by
    have h1 : ContDiff ℝ ∞ fun v : Fin 2 → ℂ => v i := contDiff_apply ℝ ℂ i
    have h2 := (Complex.reCLM.contDiff.comp h1).mul (Complex.reCLM.contDiff.comp h1)
    have h3 := (Complex.imCLM.contDiff.comp h1).mul (Complex.imCLM.contDiff.comp h1)
    exact h2.add h3
  refine ((((hc 0).add (hc 1)).contDiffAt.sqrt (columnNormSq_pos hw).ne').inv
    (Real.sqrt_pos.2 (columnNormSq_pos hw)).ne').smul
    (LinearMap.toContinuousLinearMap C).contDiff.contDiffAt |>.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
  exact coe_unitFrame hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- **A nowhere vanishing section.**  For a path transport with values in `SU(2)` on a compact
manifold of dimension less than four there are potentials `u` on the sets of a finite open cover
and a function `g` to `SU(2)` such that every product `u g` is smooth. -/
theorem exists_smooth_potential_mul (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ))
    (hE : Module.finrank ℝ E < 4) :
    ∃ (ι : Type u) (U : ι → Set M) (u : ι → M → specialUnitaryGroup (Fin 2) ℂ)
      (g : M → specialUnitaryGroup (Fin 2) ℂ), (∀ i, IsOpen (U i)) ∧ (∀ x, ∃ i, x ∈ U i) ∧
        (∀ i, τ.IsPotentialOn (U i) (u i)) ∧
        ∀ i, ∀ x ∈ U i, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
          (fun y => ((u i y * g y : specialUnitaryGroup (Fin 2) ℂ) :
            Matrix (Fin 2) (Fin 2) ℂ)) x := by
  classical
  have : LocallyPathConnectedSpace H := I.toHomeomorph.symm.isQuotientMap.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  choose P hPo hxP _ hPp hPs using fun x : M =>
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I M).exists_isOpen_isPathConnected
      (x := x) Filter.univ_mem
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₁⟩⟩
  · exact ⟨PEmpty, fun i => i.elim, fun i => i.elim, fun _ => 1, fun i => i.elim,
      fun x => isEmptyElim x, fun i => i.elim, fun i => i.elim⟩
  -- a potential on each of the sets
  let pot : M → M → specialUnitaryGroup (Fin 2) ℂ := fun c y =>
    if hy : y ∈ P c then τ.toFun ((hPp c).joinedIn c (hxP c) y hy).somePath else 1
  have hpot : ∀ c, τ.IsPotentialOn (P c) (pot c) := by
    intro c a b γ hγ
    have ha : a ∈ P c := by simpa using hγ 0
    have hb : b ∈ P c := by simpa using hγ 1
    simp only [pot, dif_pos ha, dif_pos hb]
    set pa := ((hPp c).joinedIn c (hxP c) a ha)
    set pb := ((hPp c).joinedIn c (hxP c) b hb)
    rw [eq_inv_mul_iff_mul_eq, ← τ.map_trans]
    exact τ.map_homotopic (hPs c _ _ (Path.trans_mem pa.somePath_mem hγ) pb.somePath_mem)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover P hPo fun x _ => mem_iUnion.2 ⟨x, hxP x⟩
  let U : s → Set M := fun k => P k
  let u : s → M → specialUnitaryGroup (Fin 2) ℂ := fun k => pot k
  have hcov : ∀ x, ∃ k : s, x ∈ U k := fun x => by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨⟨k, hk⟩, hxk⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I (M := M) isClosed_univ U
    (fun k => hPo k) fun x _ => mem_iUnion.2 (hcov x)
  -- the transition functions are locally constant where they matter
  have hloc : ∀ i k : s, ∀ x ∈ U i, ∃ C : specialUnitaryGroup (Fin 2) ℂ,
      ∀ᶠ y in 𝓝 x, ∀ t : Fin 2 → ℂ,
        ρ k y • (((u i y * (u k y)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) *ᵥ t) =
          ρ k y • ((C : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ t) := by
    intro i k x hx
    by_cases hk : x ∈ tsupport (ρ k)
    · have hW : IsOpen (U i ∩ U k) := (hPo i).inter (hPo k)
      have hxW : x ∈ U i ∩ U k := ⟨hx, hρ k hk⟩
      obtain ⟨C, hC⟩ := ((hpot k).mono
        (pathComponentIn_subset.trans inter_subset_right)).exists_const_mul
        ((hpot i).mono (pathComponentIn_subset.trans inter_subset_left))
        (isPathConnected_pathComponentIn hxW)
      refine ⟨C, ?_⟩
      filter_upwards [(hW.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hxW)] with y hy t
      rw [show u i y = C * u k y from hC y hy, mul_inv_cancel_right]
    · refine ⟨1, ?_⟩
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hk] with y hy t
      simp [hy]
  let w : s → M → (s → Fin 2 → ℂ) → Fin 2 → ℂ := fun i y t =>
    ∑ k, ρ k y • (((u i y * (u k y)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) *ᵥ t k)
  let v : M → (s → Fin 2 → ℂ) → Fin 2 → ℂ := fun y t =>
    ∑ k, ρ k y • ((((u k y)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) *ᵥ t k)
  have hwv : ∀ i y t, w i y t = (u i y : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v y t := by
    intro i y t
    simp only [w, v, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Submonoid.coe_mul]
  let mv : specialUnitaryGroup (Fin 2) ℂ → (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ := fun C =>
    LinearMap.toContinuousLinearMap ((Matrix.mulVecLin C.1).restrictScalars ℝ)
  -- the bad parameters
  have hball : ∀ x : M, ∃ (k : s) (r : ℝ), 0 < r ∧ Metric.ball (extChartAt I x x) r ⊆
      (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (U k ∩ {y | ρ k y ≠ 0}) := by
    intro x
    obtain ⟨k, hk⟩ := ρ.exists_pos_of_mem (mem_univ x)
    have hxk : x ∈ U k := hρ k (subset_tsupport _ hk.ne')
    have hOpen : IsOpen (U k ∩ {y | ρ k y ≠ 0}) :=
      (hPo k).inter (isOpen_ne_fun (ρ k).contMDiff.continuous continuous_const)
    have hn : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (U k ∩ {y | ρ k y ≠ 0}) ∈
        𝓝 (extChartAt I x x) := by
      refine Filter.inter_mem ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
        ((continuousAt_extChartAt_symm x).preimage_mem_nhds (hOpen.mem_nhds ?_))
      rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
      exact ⟨hxk, hk.ne'⟩
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hn
    exact ⟨k, r, hr, hsub⟩
  choose κ r hr hsub using hball
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) (r x))
    (fun x => (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball)
    fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x, Metric.mem_ball_self (hr x)⟩
  let ext : ∀ k : s, ({l : s // l ≠ k} → Fin 2 → ℂ) →L[ℝ] s → Fin 2 → ℂ := fun k =>
    ContinuousLinearMap.pi fun l =>
      if h : l = k then 0 else ContinuousLinearMap.proj (⟨l, h⟩ : {l : s // l ≠ k})
  let F : ∀ x : M, E × ({l : s // l ≠ κ x} → Fin 2 → ℂ) → s → Fin 2 → ℂ := fun x p =>
    ext (κ x) p.2 + ContinuousLinearMap.single ℝ (fun _ : s => Fin 2 → ℂ) (κ x)
      (-(ρ (κ x) ((extChartAt I x).symm p.1))⁻¹ •
        w (κ x) ((extChartAt I x).symm p.1) (ext (κ x) p.2))
  let D : ∀ x : M, Set (E × ({l : s // l ≠ κ x} → Fin 2 → ℂ)) := fun x =>
    Metric.ball (extChartAt I x x) (r x) ×ˢ univ
  have hρc : ∀ (k : s) {x₀ : M} {z : E}, z ∈ (extChartAt I x₀).target →
      ContDiffAt ℝ ∞ (fun z' => ρ k ((extChartAt I x₀).symm z')) z := by
    intro k x₀ z hz
    have h1 := ((ρ k).contMDiff.contMDiffAt).comp_contMDiffWithinAt z
      (contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hz)
    rw [I.range_eq_univ] at h1
    exact contMDiffAt_iff_contDiffAt.1 (contMDiffWithinAt_univ.1 h1)
  have hF : ∀ x, ContDiffOn ℝ 1 (F x) (D x) := by
    intro x p hp
    refine (ContDiffAt.of_le ?_ (by norm_cast : (1 : ℕ∞ω) ≤ ∞)).contDiffWithinAt
    set φ := extChartAt I x
    obtain ⟨hz, hk, hne⟩ := hsub x hp.1
    have hρ1 : ∀ k : s, ContDiffAt ℝ ∞
        (fun q : E × ({l : s // l ≠ κ x} → Fin 2 → ℂ) => ρ k (φ.symm q.1)) p := fun k =>
      (hρc k hz).comp p contDiffAt_fst
    have hext : ContDiff ℝ ∞
        (fun q : E × ({l : s // l ≠ κ x} → Fin 2 → ℂ) => ext (κ x) q.2) :=
      (ext (κ x)).contDiff.comp contDiff_snd
    have hw : ContDiffAt ℝ ∞ (fun q : E × ({l : s // l ≠ κ x} → Fin 2 → ℂ) =>
        w (κ x) (φ.symm q.1) (ext (κ x) q.2)) p := by
      refine ContDiffAt.sum fun k _ => ?_
      obtain ⟨C, hC⟩ := hloc (κ x) k _ hk
      have hCe := ((continuousAt_extChartAt_symm'' hz).comp
        continuous_fst.continuousAt).eventually hC
      refine ((hρ1 k).smul ((mv C).contDiff.contDiffAt.comp p
        ((contDiff_apply ℝ (Fin 2 → ℂ) k).contDiffAt.comp p hext.contDiffAt))).congr_of_eventuallyEq
        ?_
      filter_upwards [hCe] with q hq
      exact hq _
    exact hext.contDiffAt.add ((ContinuousLinearMap.single ℝ (fun _ : s => Fin 2 → ℂ)
      (κ x)).contDiff.contDiffAt.comp p ((((hρ1 (κ x)).inv hne).neg).smul hw))
  set bad : Set (s → Fin 2 → ℂ) := ⋃ x ∈ J, F x '' D x
  have hdim : dimH bad < (Module.finrank ℝ (s → Fin 2 → ℂ) : ENNReal) := by
    have hle : ∀ x ∈ J, dimH (F x '' D x) ≤
        ((Module.finrank ℝ E + 4 * (Fintype.card s - 1) : ℕ) : ENNReal) := fun x _ => by
      refine ((hF x).dimH_image_le ((convex_ball _ _).prod convex_univ) subset_rfl).trans ?_
      refine (dimH_mono (subset_univ _)).trans (le_of_eq ?_)
      rw [Real.dimH_univ_eq_finrank, Module.finrank_prod, Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex, Module.finrank_pi_fintype, Fintype.card_subtype_compl,
        mul_comm]
    have hJle : dimH bad ≤ ((Module.finrank ℝ E + 4 * (Fintype.card s - 1) : ℕ) : ENNReal) := by
      exact (dimH_bUnion (Finset.countable_toSet J) _).trans_le (iSup₂_le hle)
    refine hJle.trans_lt (Nat.cast_lt.2 ?_)
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have h0 : 0 < Fintype.card s := Fintype.card_pos_iff.2 ⟨(hcov x₁).choose⟩
    omega
  have hbadne : ∃ t : s → Fin 2 → ℂ, t ∉ bad := (dense_compl_of_dimH_lt_finrank hdim).nonempty
  obtain ⟨t, ht⟩ := hbadne
  have hv : ∀ y, v y t ≠ 0 := by
    intro y hy
    obtain ⟨x, hxJ, hyx⟩ := mem_iUnion₂.1 (hJ (mem_univ y))
    obtain ⟨-, hk, hne⟩ := hsub x hyx.2
    rw [(extChartAt I x).left_inv hyx.1] at hk hne
    refine ht (mem_iUnion₂.2 ⟨x, hxJ, ⟨(extChartAt I x y, fun l => t l.1),
      ⟨hyx.2, mem_univ _⟩, ?_⟩⟩)
    set k := κ x
    simp only [F, (extChartAt I x).left_inv hyx.1]
    have hdec : ext k (fun l => t l.1) =
        t - ContinuousLinearMap.single ℝ (fun _ : s => Fin 2 → ℂ) k (t k) := by
      funext l
      by_cases hl : l = k
      · subst hl
        simp [ext]
      · simp [ext, hl]
    have hw0 : w k y t = 0 := by rw [hwv, hy, Matrix.mulVec_zero]
    have hsplit : w k y (ext k fun l => t l.1) = -(ρ k y • t k) := by
      have hlin : w k y (ext k fun l => t l.1) = w k y t - w k y (Pi.single k (t k)) := by
        rw [hdec]
        simp only [w, Pi.sub_apply, Matrix.mulVec_sub, smul_sub, Finset.sum_sub_distrib]
        rfl
      rw [hlin, hw0, zero_sub]
      congr 1
      simp only [w]
      rw [Finset.sum_eq_single k (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp)]
      simp
    rw [hsplit, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hne, one_smul, hdec]
    exact sub_add_cancel _ _
  refine ⟨s, U, u, fun y => unitFrame (v y t), fun k => hPo k, hcov, fun k => hpot k,
    fun i x hx => ?_⟩
  have hwne : ∀ y, w i y t ≠ 0 := fun y => by rw [hwv]; exact (unitFrame_mulVec _ (hv y)).1
  have he : ∀ y, u i y * unitFrame (v y t) = unitFrame (w i y t) := fun y => by
    rw [hwv, (unitFrame_mulVec _ (hv y)).2]
  simp only [he]
  suffices hsm : ContMDiffAt I 𝓘(ℝ, Fin 2 → ℂ) ∞ (fun y => w i y t) x from
    (contDiffAt_unitFrame (hwne x)).comp_contMDiffAt (f := fun y => w i y t) hsm
  refine ContMDiffAt.sum fun k _ => ?_
  obtain ⟨C, hC⟩ := hloc i k x hx
  refine (((ρ k).contMDiff.contMDiffAt).smul
    (contMDiffAt_const (c := (C : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ t k))).congr_of_eventuallyEq ?_
  filter_upwards [hC] with y hy
  exact hy _

end

end Gauge
