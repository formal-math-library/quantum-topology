/-
Linear equations of first order on a manifold off a closed set of codimension two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected

/-!
# Equations of first order off a slight set

Solutions of a linear equation of first order off a slight set of a manifold extend near each point.
So sections of a bundle whose covariant derivatives extend do so themselves.

## Main results

* `FurtherProofs.Orbifold.IsSlight.exists_contMDiffAt`: solutions near a point.
* `FurtherProofs.Orbifold.IsSlight.exists_isSmoothAt`: sections.
-/

open Set Module Manifold Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {n : ℕ}
  {T : InstantonKnot.MetricFrame I M n}

/-- **Solutions of a linear equation of first order** off a slight set extend near each point. -/
theorem IsSlight.exists_contMDiffAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hS : IsSlight I S) {O : Set M} (hO : IsOpen O) {k : T.Index}
    (hk : O ⊆ T.source k) {L : Fin n → M → V →L[ℝ] V}
    (hL : ∀ i, ContMDiffOn I 𝓘(ℝ, V →L[ℝ] V) ∞ (L i) O) {b : Fin n → M → V}
    (hb : ∀ i, ContMDiffOn I 𝓘(ℝ, V) ∞ (b i) O) {f : M → V}
    (hf : ∀ y ∈ O \ S, MDifferentiableAt I 𝓘(ℝ, V) f y ∧
      ∀ i, frameDeriv (T.gauge k) i f y = L i y (f y) + b i y) {x : M} (hx : x ∈ O) :
    ∃ N, IsOpen N ∧ x ∈ N ∧ ∃ g, ContMDiffOn I 𝓘(ℝ, V) ∞ g N ∧ EqOn g f (N \ S) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set φ := extChartAt I x
  set D : Set E := φ.target ∩ φ.symm ⁻¹' O
  have hD : IsOpen D := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hO
  have hDS : D \ φ '' (φ.source ∩ S) = φ.target ∩ φ.symm ⁻¹' (O \ S) := by
    ext z
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, fun h => h3 ⟨_, ⟨φ.map_target h1, h⟩, φ.right_inv h1⟩⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rintro ⟨y, ⟨hy, hyS⟩, rfl⟩
      rw [φ.left_inv hy] at h3
      exact h3 hyS
  have hDS' : IsOpen (D \ φ '' (φ.source ∩ S)) := hDS ▸
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (hO.sdiff hS.isClosed)
  -- the frame in coordinates
  set P : E → (Fin n → ℝ) →L[ℝ] E := fun z => ∑ i, ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E
    (ContinuousLinearMap.proj i) (chartVectorField (T.gauge k i) x z)
  have hP (z : E) (a : Fin n → ℝ) : P z a = ∑ i, a i • chartVectorField (T.gauge k i) x z := by
    simp [P]
  have hPs : ContDiffOn ℝ ∞ P D := fun z hz => (ContDiffAt.sum fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E
      (ContinuousLinearMap.proj i)).contDiff.contDiffAt.comp z
        (T.contDiffAt_chartVectorField k i x hz.1 (hk hz.2))).contDiffWithinAt
  have hinv {z : E} (hz : z ∈ D) : ∃ Φ : (Fin n → ℝ) ≃L[ℝ] E, P z = Φ := by
    obtain ⟨B, hB⟩ := T.exists_basis_chartVectorField k x hz.1 (hk hz.2)
    refine ⟨B.equivFun.symm.toContinuousLinearEquiv, ContinuousLinearMap.ext fun a => ?_⟩
    refine (hP z a).trans (Eq.symm ((B.equivFun_symm_apply a).trans
      (Finset.sum_congr rfl fun i _ => ?_)))
    rw [hB]
  set Q : E → E →L[ℝ] (Fin n → ℝ) := fun z => (P z).inverse
  have hQs : ContDiffOn ℝ ∞ Q D := fun z hz => by
    obtain ⟨Φ, hΦ⟩ := hinv hz
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (P z) := hΦ ▸ contDiffAt_map_inverse Φ
    exact h1.comp_contDiffWithinAt z (hPs z hz)
  have hφ : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm D :=
    (contMDiffOn_extChartAt_symm x).mono inter_subset_left
  set R : Fin n → E → V →L[ℝ] E →L[ℝ] V := fun i z =>
    ContinuousLinearMap.smulRightL ℝ E V (ContinuousLinearMap.proj i ∘L Q z)
  have hR (i : Fin n) : ContDiffOn ℝ ∞ (R i) D :=
    contDiffOn_const.clm_apply (contDiffOn_const.clm_comp hQs)
  obtain ⟨g, hg, hgf⟩ := exists_contDiffOn_of_hasFDerivAt (f := f ∘ φ.symm)
    (L := fun z => ∑ i, R i z ∘L L i (φ.symm z)) (b := fun z => ∑ i, R i z (b i (φ.symm z)))
    (hS.dimH_add_two_le x) hD hDS'
    (ContDiffOn.sum fun i _ => (hR i).clm_comp ((hL i).comp hφ fun z hz => hz.2).contDiffOn)
    (ContDiffOn.sum fun i _ => (hR i).clm_apply ((hb i).comp hφ fun z hz => hz.2).contDiffOn)
    fun z hz => by
      rw [hDS] at hz
      obtain ⟨h1, h2⟩ := hf _ hz.2
      have h3 : MDifferentiableAt 𝓘(ℝ, E) I φ.symm z :=
        (hφ.contMDiffAt (hD.mem_nhds ⟨hz.1, hz.2.1⟩)).mdifferentiableAt (by simp)
      refine (h1.comp z h3).differentiableAt.hasFDerivAt.congr_fderiv ?_
      obtain ⟨Φ, hΦ⟩ := hinv ⟨hz.1, hz.2.1⟩
      refine ContinuousLinearMap.ext fun w => ?_
      obtain ⟨a, rfl⟩ := Φ.surjective w
      have h4 : Q z (Φ a) = a := by simp [Q, hΦ]
      have h5 (i : Fin n) : fderiv ℝ (f ∘ φ.symm) z (chartVectorField (T.gauge k i) x z) =
          L i (φ.symm z) (f (φ.symm z)) + b i (φ.symm z) :=
        (fderiv_comp_extChartAt_symm_chartVectorField (T.gauge k i) x hz.1 h1).trans (h2 i)
      have h6 : Φ a = ∑ i, a i • chartVectorField (T.gauge k i) x z := by
        rw [← hP, hΦ]
        rfl
      refine (congrArg (fderiv ℝ (f ∘ φ.symm) z) h6).trans ?_
      simp only [map_sum, map_smul, h5]
      simp [R, h4, Finset.sum_add_distrib]
  have hφD {y : M} (hy : y ∈ φ.source ∩ O) : φ y ∈ D :=
    ⟨φ.map_source hy.1, by rw [mem_preimage, φ.left_inv hy.1]; exact hy.2⟩
  refine ⟨φ.source ∩ O, (isOpen_extChartAt_source x).inter hO, ⟨mem_extChartAt_source x, hx⟩, g ∘ φ,
    fun y hy => ?_, fun y hy => ?_⟩
  · exact ((hg.contDiffAt (hD.mem_nhds (hφD hy))).comp_contMDiffAt (contMDiffAt_extChartAt'
      (by rw [← extChartAt_source I]; exact hy.1))).contMDiffWithinAt
  · refine (hgf ?_).trans (congrArg f (φ.left_inv hy.1.1))
    rw [hDS]
    exact ⟨φ.map_source hy.1.1, by rw [mem_preimage, φ.left_inv hy.1.1]; exact ⟨hy.1.2, hy.2⟩⟩

/-- **Sections whose covariant derivative extends** over a slight set extend. -/
theorem IsSlight.exists_isSmoothAt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : InstantonKnot.MetricBundle T V} (hS : IsSlight I S) {O : Set M}
    (hO : IsOpen O) {b : M → PiLp 2 fun _ : Fin n => V} (hb : ∀ y ∈ O, F.forms.IsSmoothAt b y)
    {f : M → V} (hf : ∀ y ∈ O \ S, F.IsDiffAt f y ∧ F.gradient f y = b y) :
    ∃ g, (∀ y ∈ O, F.IsSmoothAt g y ∧ F.gradient g y = b y) ∧ EqOn g f (O \ S) := by
  classical
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 (x : M) (hx : x ∈ O) : ∃ N, IsOpen N ∧ x ∈ N ∧ ∃ g : M → V,
      (∀ y ∈ N, F.IsSmoothAt g y) ∧ EqOn g f (N \ S) := by
    set k := T.index x
    have hk : O ∩ T.source k ⊆ T.source k := inter_subset_right
    obtain ⟨N, hN, hxN, g, hg, hgf⟩ := hS.exists_contMDiffAt (f := F.read k f)
      (hO.inter (T.isOpen_source k)) hk (L := fun i y => -F.gaugeForm k i y)
      (b := fun i y => F.forms.read k b y i)
      (fun i y hy => (F.contMDiffAt_gaugeForm (hk hy) i).neg.contMDiffWithinAt)
      (fun i y hy => by
        have h2 := (InstantonKnot.MetricBundle.isSmoothAt_iff (hk hy)).1 (hb y hy.1)
        exact ((PiLp.proj 2 (fun _ : Fin n => V) i : (PiLp 2 fun _ : Fin n => V) →L[ℝ] V
          ).contMDiff.contMDiffAt.comp y h2).contMDiffWithinAt)
      (fun y hy => by
        obtain ⟨h2, h3⟩ := hf y ⟨hy.1.1, hy.2⟩
        refine ⟨(InstantonKnot.MetricBundle.isDiffAt_iff (hk hy.1)).1 h2, fun i => ?_⟩
        have h4 := F.forms_read_gradient (hk hy.1) h2 i
        rw [InstantonKnot.MetricBundle.read, h3] at h4
        exact eq_neg_add_of_add_eq ((add_comm _ _).trans h4.symm))
      ⟨hx, T.mem_source_index x⟩
    refine ⟨N ∩ T.source k, hN.inter (T.isOpen_source k), ⟨hxN, T.mem_source_index x⟩,
      fun y => (F.turn k y).symm (g y), fun y hy => ?_, fun y hy => ?_⟩
    · refine (InstantonKnot.MetricBundle.isSmoothAt_iff hy.2).2
        ((hg.contMDiffAt (hN.mem_nhds hy.1)).congr_of_eventuallyEq (.of_forall fun z => ?_))
      exact (F.turn k z).apply_symm_apply (g z)
    · exact (congrArg (F.turn k y).symm (hgf ⟨hy.1.1, hy.2⟩)).trans
        ((F.turn k y).symm_apply_apply (f y))
  choose! N hN hxN g hg hgf using h1
  -- two of these sections agree where both are defined
  have h2 {x y : M} (hx : x ∈ O) (hy : y ∈ O) (hyx : y ∈ N x) : g y y = g x y := by
    set k := T.index y
    refine (F.turn k y).injective (tendsto_nhds_unique_of_frequently_eq
      (ContMDiffAt.continuousAt (hg y hy y (hxN y hy))).tendsto
      (ContMDiffAt.continuousAt (hg x hx y hyx)).tendsto
      (((mem_closure_iff_frequently.1 (hS.dense_compl y)).and_eventually
        (((hN x hx).inter (hN y hy)).mem_nhds ⟨hyx, hxN y hy⟩)).mono fun z hz => ?_))
    exact congrArg (F.turn k z) ((hgf y hy ⟨hz.2.2, hz.1⟩).trans (hgf x hx ⟨hz.2.1, hz.1⟩).symm)
  have h3 : EqOn (fun y => g y y) f (O \ S) := fun x hx => hgf x hx.1 ⟨hxN x hx.1, hx.2⟩
  have h4 (x : M) (hx : x ∈ O) : F.IsSmoothAt (fun y => g y y) x := by
    refine (hg x hx x (hxN x hx)).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hx, (hN x hx).mem_nhds (hxN x hx)] with y hy hyx using h2 hx hy hyx
  refine ⟨_, fun x hx => ⟨h4 x hx, ?_⟩, h3⟩
  refine (F.forms.turn (T.index x) x).injective (tendsto_nhds_unique_of_frequently_eq
    (ContMDiffAt.continuousAt (h4 x hx).gradient).tendsto
    (ContMDiffAt.continuousAt (hb x hx)).tendsto
    (((mem_closure_iff_frequently.1 (hS.dense_compl x)).and_eventually
      (hO.mem_nhds hx)).mono fun y hy => congrArg (F.forms.turn (T.index x) y) ?_))
  rw [← (hf y ⟨hy.2, hy.1⟩).2]
  exact PiLp.ext fun i => InstantonKnot.MetricBundle.deriv_congr_of_eventuallyEq
    (h3.eventuallyEq_of_mem ((hO.sdiff hS.isClosed).mem_nhds ⟨hy.2, hy.1⟩)) i

end FurtherProofs.Orbifold
