/-
Compatible almost complex structures, conjugated by the exponentials of fields of endomorphisms.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic
import Canon.Lemmas.FloerAnalysis.HS.CompositionLimit
import Canon.Lemmas.GaugeAnalysis.EmbeddedContact.CompatibleBaire

/-!
# Conjugated structures

Let the fields `B i` of endomorphisms of the tangent spaces of a contact manifold kill the Reeb
vectors and have values in the contact planes. A compatible structure, conjugated by the exponential
of `∑ i, x i • B i`, is compatible, and depends continuously on `x` and on the structure.

## Main definitions

* `FarFloer.Taubes.expConj N L`: the endomorphism `L`, conjugated by `exp N`.

## Main results

* `FarFloer.Taubes.isComplex_expConj`: conjugates of a complex structure of a plane in three-space.
* `FarFloer.Taubes.isCompatibleStructure_expConj`: conjugates of a compatible structure.
* `FarFloer.Taubes.exists_conjugated`: the map that sends `x` and a structure to the conjugate.
-/

open EmbeddedContact Filter GaugeAnalysis.CompatibleStructure HeegaardFloer Set
open FloerAnalysis
open FloerAnalysis.PathSpace (chartDomain coeffDeriv)
open HeegaardFloer.PathCoefficients (coefficients)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

/-! ### Endomorphisms -/

section Endomorphisms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The endomorphism `L`, conjugated by `exp N`. -/
def expConj (N L : E →L[ℝ] E) : E →L[ℝ] E :=
  (NormedSpace.exp N).comp (L.comp (NormedSpace.exp (-N)))

@[simp]
theorem expConj_zero (L : E →L[ℝ] E) : expConj 0 L = L := by
  rw [expConj, neg_zero, NormedSpace.exp_zero]
  rfl

theorem sum_smul_units_conj {q : ℕ} (u : (E →L[ℝ] E)ˣ) (x : Fin q → ℝ) (B : Fin q → E →L[ℝ] E) :
    u * (∑ i, x i • B i) * ↑u⁻¹ = ∑ i, x i • (u * B i * ↑u⁻¹) := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

variable [CompleteSpace E]

theorem contDiff_expConj : ContDiff ℝ ∞ fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => expConj p.1 p.2 := by
  have h : ContDiff ℝ ∞ (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
    AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic x
  exact (h.comp contDiff_fst).clm_comp (contDiff_snd.clm_comp (h.comp contDiff_fst.neg))

theorem expConj_units_conj (u : (E →L[ℝ] E)ˣ) (N L : E →L[ℝ] E) :
    expConj (E := E) (u * N * ↑u⁻¹) (u * L * ↑u⁻¹) = u * expConj N L * ↑u⁻¹ := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have h (N : E →L[ℝ] E) := NormedSpace.exp_units_conj u N
  simp only [expConj, ← ContinuousLinearMap.mul_def]
  rw [h, ← neg_mul, ← mul_neg, h]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- A linear form on endomorphisms that kills the powers of `N` has the same value at `exp N` as at
the identity. -/
theorem apply_exp_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : E →L[ℝ] E}
    (φ : (E →L[ℝ] E) →L[ℝ] F) (h : ∀ n, φ (N ^ (n + 1)) = 0) : φ (NormedSpace.exp N) = φ 1 := by
  have h1 := hasSum_single (f := fun n => φ (((n.factorial : ℝ)⁻¹) • N ^ n)) 0 fun n hn => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_smul, h, smul_zero]
  exact ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N).mapL φ).unique (by simpa using h1)

theorem exp_apply_eq {N : E →L[ℝ] E} {w : E} (h : N w = 0) : NormedSpace.exp N w = w :=
  apply_exp_eq (ContinuousLinearMap.apply ℝ E w) fun n => by simp [pow_succ, h]

theorem form_exp_apply_eq {l : E →L[ℝ] ℝ} {N : E →L[ℝ] E} (h : ∀ w, l (N w) = 0) (w : E) :
    l (NormedSpace.exp N w) = l w :=
  apply_exp_eq (l.comp (ContinuousLinearMap.apply ℝ E w)) fun n => by simp [pow_succ', h]

theorem exp_neg_apply_exp_apply (N : E →L[ℝ] E) (w : E) :
    NormedSpace.exp (-N) (NormedSpace.exp N w) = w := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have h := NormedSpace.exp_add_of_commute (Commute.refl N).neg_left
  rw [neg_add_cancel, NormedSpace.exp_zero] at h
  exact (DFunLike.congr_fun h w).symm

/-- The derivatives of conjugates converge when those of the endomorphisms do. -/
theorem tendsto_iteratedFDerivWithin_expConj {ι P : Type*} {l : Filter ι} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {s : Set P} (hs : UniqueDiffOn ℝ s) {q : ℕ} {x : ι → Fin q → ℝ}
    {x₀ : Fin q → ℝ} (hx : Tendsto x l (𝓝 x₀)) {b : Fin q → P → E →L[ℝ] E}
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) s) {f : ι → P → E →L[ℝ] E} {f₀ : P → E →L[ℝ] E}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) s) (hf₀ : ContDiffOn ℝ ∞ f₀ s) {y : P} (hy : y ∈ s)
    (hfl : ∀ j, Tendsto (fun p : ι × P => iteratedFDerivWithin ℝ j (f p.1) s p.2) (l ×ˢ 𝓝[s] y)
      (𝓝 (iteratedFDerivWithin ℝ j f₀ s y))) (k : ℕ) :
    Tendsto (fun p : ι × P =>
        iteratedFDerivWithin ℝ k (fun y => expConj (∑ i, x p.1 i • b i y) (f p.1 y)) s p.2)
      (l ×ˢ 𝓝[s] y)
      (𝓝 (iteratedFDerivWithin ℝ k (fun y => expConj (∑ i, x₀ i • b i y) (f₀ y)) s y)) := by
  have hb' (x : Fin q → ℝ) : ContDiffOn ℝ ∞ (fun y => ∑ i, x i • b i y) s :=
    ContDiffOn.sum fun i _ => (hb i).const_smul (x i)
  have h1 (j : ℕ) : Tendsto (fun p : ι × P =>
      iteratedFDerivWithin ℝ j (fun y => ∑ i, x p.1 i • b i y) s p.2) (l ×ˢ 𝓝[s] y)
      (𝓝 (iteratedFDerivWithin ℝ j (fun y => ∑ i, x₀ i • b i y) s y)) := by
    have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    refine tendsto_iteratedFDerivWithin_sum (f := fun i a y => x a i • b i y)
      (f₀ := fun i y => x₀ i • b i y) hs Finset.univ (fun i a => (hb i).const_smul (x a i))
      (fun i => (hb i).const_smul (x₀ i)) hy fun i _ => ?_
    have e (c : ℝ) {z : P} (hz : z ∈ s) : iteratedFDerivWithin ℝ j (fun y => c • b i y) s z =
        c • iteratedFDerivWithin ℝ j (b i) s z :=
      iteratedFDerivWithin_const_smul_apply (a := c) ((hb i z hz).of_le hj) hs hz
    rw [e _ hy]
    refine ((((continuous_apply i).tendsto _).comp hx).comp tendsto_fst |>.smul
      (tendsto_iteratedFDerivWithin_self hs (hb i) hy j)).congr' ?_
    filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp using (e _ hp).symm
  exact tendsto_iteratedFDerivWithin_comp (t := univ) hs uniqueDiffOn_univ
    (fun i => (hb' (x i)).prodMk (hf i)) ((hb' x₀).prodMk hf₀)
    (fun _ => contDiff_expConj.contDiffOn) contDiff_expConj.contDiffOn (fun _ => mapsTo_univ _ _)
    (mapsTo_univ _ _) hy (fun j => tendsto_iteratedFDerivWithin_prodMk hs (fun i => hb' (x i))
      (hb' x₀) hf hf₀ hy (h1 j) (hfl j)) (fun j => tendsto_iteratedFDerivWithin_self
        uniqueDiffOn_univ contDiff_expConj.contDiffOn (mem_univ _) j) k

end Endomorphisms

/-- A conjugate of a complex structure of a plane in three-space, by the exponential of an
endomorphism with values in the plane, is one, and induces the same orientation. -/
theorem isComplex_expConj {l : Space →L[ℝ] ℝ} {β : Space [⋀^Fin 2]→L[ℝ] ℝ} {L N : Space →L[ℝ] Space}
    (hN : ∀ w, l (N w) = 0) (hl : ∀ w, l (L w) = 0) (hL : ∀ v, l v = 0 → L (L v) = -v)
    (hpos : ∀ v, l v = 0 → v ≠ 0 → 0 < β ![v, L v]) :
    (∀ w, l (expConj N L w) = 0) ∧ ∀ v, l v = 0 →
      expConj N L (expConj N L v) = -v ∧ (v ≠ 0 → 0 < β ![v, expConj N L v]) := by
  have h1 (t : ℝ) (w : Space) : l (expConj (t • N) L w) = 0 :=
    (form_exp_apply_eq (fun w => by simp [hN]) _).trans (hl _)
  have h2 (t : ℝ) (v : Space) (hv : l v = 0) :
      expConj (t • N) L (expConj (t • N) L v) = -v := by
    have h3 := hL (NormedSpace.exp (-(t • N)) v)
      ((form_exp_apply_eq (fun w => by simp [hN]) _).trans hv)
    have h4 := exp_neg_apply_exp_apply (-(t • N)) v
    rw [neg_neg] at h4
    simp only [expConj, ContinuousLinearMap.comp_apply, exp_neg_apply_exp_apply, h3, map_neg, h4]
  have h3 (t : ℝ) (v : Space) (hv : l v = 0) (hv0 : v ≠ 0) : β ![v, expConj (t • N) L v] ≠ 0 :=
    apply_ne_zero_of_sq_eq_neg (l := l.toLinearMap) hl hL hpos (h1 t) (h2 t) hv hv0
  have h4 (v : Space) : Continuous fun t : ℝ => β ![v, expConj (t • N) L v] :=
    β.cont.comp (continuous_const.matrixVecCons
      (((contDiff_expConj.continuous.comp ((continuous_id.smul continuous_const).prodMk
        continuous_const)).clm_apply continuous_const).matrixVecCons continuous_const))
  have h5 : expConj ((0 : ℝ) • N) L = L := by rw [zero_smul ℝ N, expConj_zero]
  refine ⟨by simpa using h1 1, fun v hv => ⟨by simpa using h2 1 v hv, fun hv0 => ?_⟩⟩
  by_contra h
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' zero_le_one (h4 v).continuousOn
    (show (0 : ℝ) ∈ _ from ⟨by simpa using h, by simpa only [h5] using (hpos v hv hv0).le⟩)
  exact h3 t v hv hv0 ht

/-! ### Fields -/

/-- When paths converge, the derivatives of their coefficients converge at every point. -/
theorem tendsto_coeffDeriv {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [ChartedSpace E X] {l : Filter ι}
    {F : ι → EndomorphismPath 𝓘(ℝ, E) X} {J : EndomorphismPath 𝓘(ℝ, E) X} (h : Tendsto F l (𝓝 J))
    {x₀ : X} (hJ : ContDiffOn ℝ ∞ (coefficients J x₀) (chartDomain E x₀)) {y : ℝ × E}
    (hy : y ∈ chartDomain E x₀) (j : ℕ) :
    Tendsto (fun p : ι × (ℝ × E) => coeffDeriv (F p.1) x₀ j p.2) (l ×ˢ 𝓝[chartDomain E x₀] y)
      (𝓝 (coeffDeriv J x₀ j y)) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target x₀).mem_nhds hy.2)
  have hK : Icc (0 : ℝ) 1 ×ˢ Metric.closedBall y.2 r ∈ 𝓝[chartDomain E x₀] y := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr))]
      with p hp hp' using ⟨hp.1, hp'⟩
  exact tendsto_prod_nhdsWithin_of_tendstoUniformlyOn hK
    (hJ.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      ((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn) y hy)
    (PathSpace.tendsto_nhds_iff.1 h x₀ j _ (isCompact_Icc.prod (isCompact_closedBall _ _))
      (prod_mono Subset.rfl hrT))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- In a chart the coefficients at a point are conjugated by the derivative of the chart. -/
theorem exists_coefficients_eq (x₀ : M) {p : ℝ × Space} (hp : p.2 ∈ (extChartAt (𝓡 3) x₀).target) :
    ∃ u : (Space →L[ℝ] Space)ˣ, ∀ L : M → Space →L[ℝ] Space,
      coefficients (fun _ => L) x₀ p = u * L ((extChartAt (𝓡 3) x₀).symm p.2) * ↑u⁻¹ := by
  have : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by exact_mod_cast le_top)
  have h1 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 3) hp
  have h2 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 3) hp
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h1 h2
  exact ⟨⟨_, _, h2, h1⟩, fun J => rfl⟩

theorem contDiffOn_coefficients_iff (L : EndomorphismField (𝓡 3) M) (x₀ : M) :
    ContDiffOn ℝ ∞ (coefficients (fun _ => L) x₀) (chartDomain Space x₀) ↔
      ContDiffOn ℝ ∞ (fun z : Space =>
        let x := (extChartAt (𝓡 3) x₀).symm z
        (tangentCoordChange (𝓡 3) x x₀ x).comp
          ((show Space →L[ℝ] Space from L x).comp (tangentCoordChange (𝓡 3) x₀ x x)))
        (extChartAt (𝓡 3) x₀).target :=
  ⟨fun h => (h.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz =>
      ⟨left_mem_Icc.2 zero_le_one, hz⟩).congr fun z hz =>
        (coefficients_const L x₀ (p := ((0 : ℝ), z)) hz).symm,
    fun h => (h.comp contDiffOn_snd fun _ hp => hp.2).congr fun _ hp =>
      coefficients_const L x₀ hp.2⟩

variable {q : ℕ} {B : Fin q → M → Space →L[ℝ] Space}

theorem coefficients_expConj (x : Fin q → ℝ) (J : M → Space →L[ℝ] Space) (x₀ : M) {p : ℝ × Space}
    (hp : p.2 ∈ (extChartAt (𝓡 3) x₀).target) :
    coefficients (fun _ z => expConj (E := Space) (∑ i, x i • B i z) (J z)) x₀ p =
      expConj (∑ i, x i • coefficients (fun _ => B i) x₀ p) (coefficients (fun _ => J) x₀ p) := by
  obtain ⟨u, hu⟩ := exists_coefficients_eq x₀ hp
  refine (hu _).trans ((expConj_units_conj u _ _).symm.trans (congrArg₂ expConj ?_ (hu J).symm))
  exact (sum_smul_units_conj u x _).trans (Finset.sum_congr rfl fun i _ =>
    congrArg (x i • ·) (hu (B i)).symm)

theorem isCompatibleStructure_expConj (hB : ∀ i, IsStructureField α (B i)) (x : Fin q → ℝ)
    {J : M → Space →L[ℝ] Space} (hJ : IsCompatibleStructure α J) :
    IsCompatibleStructure α fun z => expConj (E := Space) (∑ i, x i • B i z) (J z) := by
  let l (z : M) : Space →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ Space ℝ (0 : Fin 1)).symm (α z)
  have h1 (z : M) := isComplex_expConj (l := l z) (β := Manifold.extDeriv (𝓡 3) α z) (L := J z)
    (N := ∑ i, x i • B i z) (fun w => by
      rw [sum_apply, map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [smul_apply, map_smul]
        exact (congrArg (x i • ·) ((hB i).contact_apply z w)).trans (smul_zero _))
    (hJ.2.2.1 z) (fun v hv => (hJ.2.2.2 z v hv).1) fun v hv => (hJ.2.2.2 z v hv).2
  have h2 (x₀ : M) : ContDiffOn ℝ ∞
      (coefficients (fun _ z => expConj (E := Space) (∑ i, x i • B i z) (J z)) x₀)
      (chartDomain Space x₀) :=
    (contDiff_expConj.comp_contDiffOn ((ContDiffOn.sum (s := Finset.univ) fun i _ =>
      ((contDiffOn_coefficients_iff (B i) x₀).2 ((hB i).contDiffOn x₀)).const_smul (x i)).prodMk
        ((contDiffOn_coefficients_iff J x₀).2 (hJ.1 x₀)))).congr
          fun p hp => coefficients_expConj x J x₀ hp.2
  have h3 (z : M) (v : Space) (hv : Manifold3.IsReebVector α z v) :
      expConj (∑ i, x i • B i z) (J z) v = 0 := by
    have h4 : (-∑ i, x i • B i z) v = 0 := by
      rw [neg_apply, sum_apply, neg_eq_zero]
      exact Finset.sum_eq_zero fun i _ => by
        have h : B i z v = 0 := (hB i).apply_reeb z v hv
        simp [h]
    have h5 : J z v = 0 := hJ.2.1 z v hv
    rw [expConj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, exp_apply_eq h4,
      h5, map_zero]
  exact ⟨fun x₀ => (contDiffOn_coefficients_iff (fun z => expConj (E := Space) (∑ i, x i • B i z)
    (J z)) x₀).1 (h2 x₀), h3, fun z => (h1 z).1, fun z => (h1 z).2⟩

/-- **Conjugated structures.** The compatible structures are moved by the exponentials of the
combinations of given fields, continuously. -/
theorem exists_conjugated {q : ℕ} {B : Fin q → EndomorphismField (𝓡 3) M}
    (hB : ∀ i, IsStructureField α (B i)) :
    ∃ Γ : EuclideanSpace ℝ (Fin q) × {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J} →
        {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}, Continuous Γ ∧
      ∀ x J z, (Γ (x, J)).1 z =
        (NormedSpace.exp (∑ i, x i • (show Space →L[ℝ] Space from B i z))).comp
          ((show Space →L[ℝ] Space from J.1 z).comp
            (NormedSpace.exp (-∑ i, x i • (show Space →L[ℝ] Space from B i z)))) := by
  refine ⟨fun p => ⟨_, isCompatibleStructure_expConj hB p.1 p.2.2⟩, ?_, fun x J z => rfl⟩
  refine isInducing_constPath.continuous_iff.2 (continuous_induced_rng.2
    (continuous_iff_continuousAt.2 fun p₀ => PathSpace.tendsto_nhds_iff.2 fun x₀ k K hK hKs => ?_))
  have hs : UniqueDiffOn ℝ (chartDomain Space x₀) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hc (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) :=
    (contDiffOn_coefficients_iff J.1 x₀).2 (J.2.1 x₀)
  refine tendstoUniformlyOn_of_tendsto_prod_nhdsWithin
    (Y := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × Space) (Space →L[ℝ] Space)) hK hKs
    ((hc ⟨_, isCompatibleStructure_expConj hB p₀.1 p₀.2.2⟩).continuousOn_iteratedFDerivWithin
      (by exact_mod_cast le_top) hs) fun y hy => ?_
  have hy := hKs hy
  have e (p : EuclideanSpace ℝ (Fin q) × {J // IsCompatibleStructure α J}) {y : ℝ × Space}
      (hy : y ∈ chartDomain Space x₀) :=
    iteratedFDerivWithin_congr (𝕜 := ℝ) (fun y hy => coefficients_expConj (B := B) p.1 p.2.1 x₀
      (And.right hy)) hy k
  have h1 := tendsto_iteratedFDerivWithin_expConj (l := 𝓝 p₀) hs (x := fun p => p.1) (x₀ := p₀.1)
    ((PiLp.continuous_ofLp 2 _).comp continuous_fst).continuousAt
    (fun i => (contDiffOn_coefficients_iff (B i) x₀).2 ((hB i).contDiffOn x₀)) (fun p => hc p.2)
    (hc p₀.2) hy (fun j => tendsto_coeffDeriv (continuous_subtype_val.comp
      (isInducing_constPath.continuous.comp continuous_snd)).continuousAt (hc p₀.2) hy j) k
  refine (congrArg (fun v => Tendsto _ _ (𝓝 v)) (e p₀ hy)).mpr (h1.congr' ?_)
  filter_upwards [tendsto_snd.eventually eventually_mem_nhdsWithin] with p hp using (e p.1 hp).symm

end FarFloer.Taubes
