/-
A gapped ground state in infinite volume inverts the derivation of the dynamics against a weight.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.States
import Canon.Lemmas.Analysis.UnitaryGroup.InvariantCore
import Canon.Lemmas.Analysis.UnitaryGroup.SpectralGap
import Canon.Lemmas.LatticeDynamics.LimitDynamics

/-!
# Gapped ground states and the inverse of the derivation

For a state that is a ground state with a gap on local elements, the limit dynamics preserves the
state, the local elements are a core of the generator in its representation, and so averaging the
evolution of `i [H, a]` against a weight with transform `-i / x` outside the gap gives back the
local element `a`, up to a scalar and to elements null in the state.

* `LatticeDynamics.apply_commutator_eq_zero`: the state annihilates commutators with the
  Hamiltonian.
* `LatticeDynamics.apply_limit_dynamics_eq`: it is invariant.
* `LatticeDynamics.apply_inverse_commutator_eq_zero`: the inversion.
-/

open MeasureTheory Filter Complex
open scoped Topology InnerProductSpace ComplexOrder

namespace LatticeDynamics

variable {V : Type*} [DecidableEq V] {G : SiteGeometry V} {κ : Type*} [DecidableEq κ]
  {E : VolumeSequence G κ} {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A}
  {h : κ → A} {ω : A →ₗ[ℂ] ℂ}

omit [DecidableEq V] [DecidableEq κ] in
/-- A ground state annihilates the commutators with the Hamiltonian. -/
theorem apply_commutator_eq_zero
    (hnn : ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
      0 ≤ ω (star x * (volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n)))
    {S : Finset V} {x : A} (hx : x ∈ P S) :
    ∀ᶠ n in atTop, ω (volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n) = 0 := by
  filter_upwards [hnn S x hx, hnn S (x + 1) (add_mem hx (one_mem _)),
    hnn S (x + I • 1) (add_mem hx (SMulMemClass.smul_mem _ (one_mem _)))] with n h0 h1 hI
  rw [mul_add, mul_one, add_mul, one_mul, add_sub_add_right_eq_sub, star_add, star_one, add_mul,
    one_mul, map_add, Complex.nonneg_iff] at h1
  rw [mul_add, mul_smul_comm, mul_one, add_mul, smul_mul_assoc, one_mul, add_sub_add_right_eq_sub,
    star_add, star_smul, star_one, add_mul, smul_mul_assoc, one_mul, map_add, map_smul,
    RCLike.star_def, conj_I, Complex.nonneg_iff] at hI
  have h1i := h1.2
  have hIi := hI.2
  simp only [add_im, smul_eq_mul, neg_mul, neg_im, I_mul_im] at h1i hIi
  rw [Complex.nonneg_iff] at h0
  apply Complex.ext <;> simp only [zero_re, zero_im] <;> linarith [h0.2]

section

variable (hP : IsLocalNet P) {M : ℝ} (hM : 0 ≤ M) (hmem : ∀ i, h i ∈ P (E.supp i))
  (hsa : ∀ i, IsSelfAdjoint (h i)) (hnorm : ∀ i, ‖h i‖ ≤ M) {τ : ℝ → A → A}
  (hτ : ∀ t a, Tendsto (fun n => heisenberg (volumeHamiltonian G E h n) t a) atTop (𝓝 (τ t a)))
  (hτc : ∀ a, Continuous fun t => τ t a)

omit [DecidableEq V] [DecidableEq κ] in
include hsa hτ hτc in
/-- The limit evolution of a local element is differentiable. -/
theorem hasDerivAt_limit_dynamics {a c : A}
    (hc : ∀ᶠ n in atTop, volumeHamiltonian G E h n * a - a * volumeHamiltonian G E h n = c)
    (t : ℝ) :
    HasDerivAt (fun s => τ s a) (I • τ t c) t := by
  have hint : ∀ t, τ t a - a = ∫ r in (0 : ℝ)..t, I • τ r c := fun t => by
    refine tendsto_nhds_unique ((hτ t a).sub_const a) ?_
    refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (F := fun n r => I • heisenberg (volumeHamiltonian G E h n) r c) (fun _ => ‖c‖)
      (.of_forall fun n => ((continuous_heisenberg continuous_const continuous_id
        continuous_const).const_smul I).aestronglyMeasurable) (.of_forall fun n =>
      .of_forall fun r _ => ?_) intervalIntegrable_const
      (.of_forall fun r _ => (hτ r c).const_smul I)).congr' (hc.mono fun n hn => ?_)
    · rw [norm_smul, norm_I, one_mul]
      exact norm_heisenberg_le (isSelfAdjoint_volumeHamiltonian E hsa n) r c
    · have hd : ∀ r ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s => heisenberg (volumeHamiltonian G E h n) s a)
            (I • heisenberg (volumeHamiltonian G E h n) r c) r := fun r _ => by
        refine (hasDerivAt_heisenberg (isSelfAdjoint_volumeHamiltonian E hsa n)
          (hasDerivAt_const r a)).congr_deriv ?_
        rw [add_zero, hn]
        simp [heisenberg]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_heisenberg continuous_const continuous_id
          continuous_const).const_smul I).intervalIntegrable _ _), heisenberg_zero_time]
  have h2 := (intervalIntegral.integral_hasDerivAt_right
    (((hτc c).const_smul I).intervalIntegrable 0 t)
    (((hτc c).const_smul I).stronglyMeasurableAtFilter _ _)
    ((hτc c).const_smul I).continuousAt).add_const a
  exact h2.congr_of_eventuallyEq (.of_forall fun s => (sub_eq_iff_eq_add.1 (hint s)))

include hP hM hmem hsa hnorm hτ in
/-- An evolved local element is a limit of local elements whose commutators with the Hamiltonian
tend to the evolved commutator. -/
theorem tendsto_commutator_heisenberg {X : Finset V} {a c : A} (ha : a ∈ P X)
    (hc : ∀ᶠ n in atTop, volumeHamiltonian G E h n * a - a * volumeHamiltonian G E h n = c)
    (t : ℝ) {n : ℕ → ℕ} (hn : ∀ m, m ≤ n m) :
    Tendsto (fun m => volumeHamiltonian G E h (n m) * heisenberg (volumeHamiltonian G E h m) t a -
      heisenberg (volumeHamiltonian G E h m) t a * volumeHamiltonian G E h (n m))
      atTop (𝓝 (τ t c)) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
  · have : IsEmpty κ := ⟨fun i => isEmptyElim (E.anchor i)⟩
    have hz : ∀ k, volumeHamiltonian G E h k = 0 := fun k =>
      Finset.sum_eq_zero fun i _ => isEmptyElim i.1
    have hc0 : c = 0 := by
      obtain ⟨k, hk⟩ := hc.exists
      simpa [hz] using hk.symm
    refine (hτ t c).congr fun m => ?_
    simp [hz, hc0, heisenberg]
  obtain ⟨K, r, hr, hK⟩ := exists_hasRapidApprox_heisenberg E hP hM hmem hsa hnorm x₀ ha |t|
  have h0 : Tendsto (fun m => (volumeHamiltonian G E h (n m) - volumeHamiltonian G E h m) *
      heisenberg (volumeHamiltonian G E h m) t a - heisenberg (volumeHamiltonian G E h m) t a *
      (volumeHamiltonian G E h (n m) - volumeHamiltonian G E h m)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_forall_norm_commutator_sub_le E hP hM x₀ K hr (half_pos hε)
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_zero_right, norm_norm]
    exact (hN m (n m) hm (hn m) h hmem hnorm _ (hK m t le_rfl)).trans_lt (half_lt_self hε)
  have h1 := h0.add (hτ t c)
  rw [zero_add] at h1
  refine h1.congr' (hc.mono fun m hm => ?_)
  simp only [← hm, heisenberg_commutator]
  noncomm_ring

include hP hM hmem hsa hnorm hτ hτc

/-- **Invariance.** A ground state is invariant under the limit dynamics. -/
theorem apply_limit_dynamics_eq (hdense : Dense (⋃ S, (P S : Set A)))
    (hω : CStarAlgebra.IsState ω)
    (hnn : ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
      0 ≤ ω (star x * (volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n)))
    (t : ℝ) (a : A) : ω (τ t a) = ω a := by
  have hbound : ∀ x, ‖ω x‖ ≤ ‖x‖ := hω.norm_apply_le
  let f : StrongDual ℂ A := ω.mkContinuous 1 fun x => by rw [one_mul]; exact hbound x
  have hτn : ∀ x y, ‖τ t x - τ t y‖ ≤ ‖x - y‖ := fun x y =>
    le_of_tendsto ((hτ t x).sub (hτ t y)).norm (.of_forall fun n => by
      simp only [heisenberg, ← mul_sub, ← sub_mul]
      exact norm_heisenberg_le (isSelfAdjoint_volumeHamiltonian E hsa n) t _)
  have hcont : Continuous fun x => f (τ t x) :=
    f.continuous.comp (LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact hτn x y))
  refine congrFun (Continuous.ext_on hdense hcont f.continuous ?_) a
  intro x hx
  obtain ⟨S, hx⟩ := Set.mem_iUnion.1 hx
  obtain ⟨N, hN⟩ := exists_forall_commutator_eq E hP (X := S)
  set c := volumeHamiltonian G E h N * x - x * volumeHamiltonian G E h N
  have hc : ∀ᶠ n in atTop, volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n = c :=
    (eventually_ge_atTop N).mono fun n hn => hN h hmem x hx n hn
  have hzero : ∀ s, ω (τ s c) = 0 := fun s => by
    have hmemS : ∀ m, heisenberg (volumeHamiltonian G E h m) s x ∈ P (E.volume m ∪ S) := fun m =>
      heisenberg_mem (hP.isClosed _) (sum_mem fun (i : E.terms m) _ =>
        hP.mono (((E.mem_terms m i).1 i.2).trans Finset.subset_union_left) (hmem i))
        (hP.mono Finset.subset_union_right hx) s
    choose k hk using fun m => eventually_atTop.1 (apply_commutator_eq_zero hnn (hmemS m))
    have h1 := (f.continuous.tendsto _).comp (tendsto_commutator_heisenberg hP hM hmem hsa hnorm hτ
      hx hc s (n := fun m => max m (k m)) fun m => le_max_left _ _)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun m => ?_)
    exact (hk m _ (le_max_right _ _)).symm
  have hd : ∀ s, HasDerivAt (fun r => f (τ r x)) 0 s := fun s =>
    ((f.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_limit_dynamics hsa hτ hτc hc s)).congr_deriv
      (show f (I • τ s c) = 0 by rw [map_smul, show f (τ s c) = 0 from hzero s, smul_zero])
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [show τ 0 x = x from tendsto_nhds_unique (hτ 0 x) (by simp)] at h
  exact h

/-- **The weight inverts the derivation in a gapped ground state.** -/
theorem apply_inverse_commutator_eq_zero (hdense : Dense (⋃ S, (P S : Set A)))
    (hω : CStarAlgebra.IsState ω) {γ : ℝ} (hγ : 0 < γ)
    (hnn : ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
      0 ≤ ω (star x * (volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n)))
    (hgap : ∀ S, ∀ x ∈ P S, ∀ᶠ n in atTop,
      γ * ((ω (star x * x)).re - ‖ω x‖ ^ 2) ≤
        (ω (star x * (volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n))).re)
    {W : ℝ → ℝ} (hW : Integrable W)
    (htr : ∀ x : ℝ, γ ≤ |x| → ∫ t, (W t : ℂ) * Complex.exp (I * x * t) = -I / x)
    {S : Finset V} {a c : A} (ha : a ∈ P S)
    (hc : ∀ᶠ n in atTop, volumeHamiltonian G E h n * a - a * volumeHamiltonian G E h n = c) :
    ω (star (a - I • (∫ t, (W t : ℂ) • τ t c) - ω a • 1) *
      (a - I • (∫ t, (W t : ℂ) • τ t c) - ω a • 1)) = 0 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let f : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ ω fun x hx => by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hx
    exact hω.apply_star_mul_self_nonneg y
  have hHsa := isSelfAdjoint_volumeHamiltonian E hsa
  -- the vectors of the representation
  let e₀ : A →ₗ[ℂ] f.GNS :=
    (UniformSpace.Completion.toComplL : f.PreGNS →L[ℂ] f.GNS).toLinearMap ∘ₗ
      f.toPreGNS.toLinearMap
  have hinner : ∀ x y, ⟪e₀ x, e₀ y⟫_ℂ = ω (star x * y) := fun x y =>
    (UniformSpace.Completion.inner_coe _ _).trans rfl
  have he₀ : ∀ x, ‖e₀ x‖ ≤ 1 * ‖x‖ := fun x => by
    rw [one_mul]
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg x) ?_
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner, sq ‖x‖, ← CStarRing.norm_star_mul_self]
    exact (RCLike.re_le_norm _).trans (hω.norm_apply_le _)
  let e : A →L[ℂ] f.GNS := e₀.mkContinuous 1 he₀
  have he : ∀ x y, ⟪e x, e y⟫_ℂ = ω (star x * y) := hinner
  have hrange : DenseRange e :=
    UniformSpace.Completion.denseRange_coe.comp f.toPreGNS.surjective.denseRange
      (UniformSpace.Completion.continuous_coe _)
  set Ω := e 1
  have hΩ : ∀ x, ⟪Ω, e x⟫_ℂ = ω x := fun x => by rw [he, star_one, one_mul]
  -- the evolution
  have hadd : ∀ t x y, τ t (x + y) = τ t x + τ t y := fun t x y => tendsto_nhds_unique (hτ t _)
    (((hτ t x).add (hτ t y)).congr fun n => by simp [heisenberg, mul_add, add_mul])
  have hsmul : ∀ t (z : ℂ) x, τ t (z • x) = z • τ t x := fun t z x => tendsto_nhds_unique (hτ t _)
    (((hτ t x).const_smul z).congr fun n => by simp [heisenberg])
  have hmul : ∀ t x y, τ t (star x * y) = star (τ t x) * τ t y := fun t x y =>
    tendsto_nhds_unique (hτ t _) (((hτ t x).star.mul (hτ t y)).congr fun n => by
      rw [heisenberg_mul_mul (hHsa n)]
      congr 1
      simp only [heisenberg_eq_conj (hHsa n), star_mul, star_star, mul_assoc])
  have hτn : ∀ t x, ‖τ t x‖ ≤ ‖x‖ := fun t x =>
    le_of_tendsto (hτ t x).norm (.of_forall fun n => norm_heisenberg_le (hHsa n) t x)
  let L : ℝ → f.PreGNS →ₗ[ℂ] f.PreGNS := fun t =>
    { toFun := fun x => f.toPreGNS (τ t (f.ofPreGNS x))
      map_add' := fun x y => by rw [map_add, hadd, map_add]
      map_smul' := fun z x => by rw [map_smul, hsmul, map_smul, RingHom.id_apply] }
  have hinv := apply_limit_dynamics_eq hP hM hmem hsa hnorm hτ hτc hdense hω hnn
  have hiso : ∀ t x, ‖L t x‖ ≤ 1 * ‖x‖ := fun t x => by
    rw [one_mul, f.preGNS_norm_def, f.preGNS_norm_def]
    refine Real.sqrt_le_sqrt (le_of_eq ?_)
    show (ω (star (τ t (f.ofPreGNS x)) * τ t (f.ofPreGNS x))).re = _
    rw [← hmul, hinv]
    rfl
  let U : ℝ → f.GNS →L[ℂ] f.GNS := fun t => ((L t).mkContinuous 1 (hiso t)).completion
  have hUe : ∀ t x, U t (e x) = e (τ t x) := fun t x =>
    ContinuousLinearMap.completion_apply_coe _ _
  have hnm : ∀ t x, ‖U t x‖ = ‖x‖ := fun t x => by
    refine congrFun (hrange.equalizer (U t).continuous.norm continuous_norm ?_) x
    funext y
    show ‖U t (e y)‖ = ‖e y‖
    rw [hUe, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), he, he, ← hmul, hinv]
  have hU : UnitaryGroup U := by
    refine ⟨?_, fun s t => ?_, hnm, fun x => ?_⟩
    · refine DFunLike.coe_injective (hrange.equalizer (U 0).continuous continuous_id ?_)
      funext x
      show U 0 (e x) = e x
      rw [hUe, show τ 0 x = x from tendsto_nhds_unique (hτ 0 x) (by simp)]
    · refine DFunLike.coe_injective (hrange.equalizer (U _).continuous (U s * U t).continuous ?_)
      funext x
      show U (s + t) (e x) = U s (U t (e x))
      rw [hUe, hUe, hUe]
      refine congrArg e (tendsto_nhds_unique (hτ (s + t) x) ?_)
      have h1 : Tendsto (fun n => heisenberg (volumeHamiltonian G E h n) s
          (heisenberg (volumeHamiltonian G E h n) t x - τ t x)) atTop
          (𝓝 0) := squeeze_zero_norm (fun n => norm_heisenberg_le (hHsa n) s _)
        (tendsto_iff_norm_sub_tendsto_zero.1 (hτ t x))
      have h2 := h1.add (hτ s (τ t x))
      rw [zero_add] at h2
      refine h2.congr fun n => ?_
      rw [heisenberg_add_time]
      simp [heisenberg, mul_sub, sub_mul]
    · refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
      obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
      obtain ⟨y, hy⟩ := hrange.exists_dist_lt x hε
      refine ⟨fun t => U t (e y), ?_, fun t => hεu ?_⟩
      · simp only [hUe]
        exact e.continuous.comp (hτc y)
      · rwa [dist_eq_norm, ← map_sub, hnm, ← dist_eq_norm]
  have hUΩ : ∀ t, U t Ω = Ω := fun t => by
    refine (hUe t 1).trans (congrArg e (tendsto_nhds_unique (hτ t 1) (tendsto_const_nhds.congr
      fun n => ?_)))
    rw [heisenberg_eq_conj (hHsa n), mul_one,
      Unitary.star_mul_self_of_mem (expPropagator_mem_unitary (hHsa n) t)]
  -- the graph of the derivation on local elements
  let L₀ : Submodule ℂ (A × A) :=
    { carrier := {p | (∃ S, p.1 ∈ P S) ∧ ∀ᶠ n in atTop,
        volumeHamiltonian G E h n * p.1 - p.1 * volumeHamiltonian G E h n = p.2}
      zero_mem' := ⟨⟨∅, zero_mem _⟩, .of_forall fun n => by simp⟩
      add_mem' := fun {p q} ⟨⟨S, hp⟩, hp'⟩ ⟨⟨T, hq⟩, hq'⟩ => ⟨⟨S ∪ T,
        add_mem (hP.mono Finset.subset_union_left hp) (hP.mono Finset.subset_union_right hq)⟩, by
        filter_upwards [hp', hq'] with n h1 h2
        rw [Prod.fst_add, Prod.snd_add, mul_add, add_mul, add_sub_add_comm, h1, h2]⟩
      smul_mem' := fun z p ⟨⟨S, hp⟩, hp'⟩ => ⟨⟨S, SMulMemClass.smul_mem z hp⟩, by
        filter_upwards [hp'] with n h1
        rw [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, smul_mul_assoc, ← smul_sub, h1]⟩ }
  set 𝒢 := (L₀.map (e.prodMap e : A × A →ₗ[ℂ] f.GNS × f.GNS)).topologicalClosure
  have hderiv : ∀ p ∈ 𝒢, HasDerivAt (fun t => U t p.1) (I • p.2) 0 := fun p hp => by
    obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
    choose r hr hqr using fun n => Submodule.mem_map.1 (hq n)
    refine hU.generator_closed (x := fun n => (q n).1) (z := fun n => I • (q n).2) (fun n => ?_)
      ((continuous_fst.tendsto _).comp hlim)
      (((continuous_snd.tendsto _).comp hlim).const_smul I)
    rw [← hqr n]
    have h2 := (e.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_limit_dynamics hsa hτ hτc (hr n).2 0)
    rw [show τ 0 (r n).2 = (r n).2 from tendsto_nhds_unique (hτ 0 _) (by simp)] at h2
    refine (h2.congr_deriv (map_smul e I _)).congr_of_eventuallyEq (.of_forall fun t => ?_)
    exact hUe t (r n).1
  have hgap' : ∀ p ∈ 𝒢, γ * (‖p.1‖ ^ 2 - ‖⟪Ω, p.1⟫_ℂ‖ ^ 2) ≤ (⟪p.1, p.2⟫_ℂ).re := by
    intro p hp
    refine closure_minimal (t := {q : f.GNS × f.GNS |
      γ * (‖q.1‖ ^ 2 - ‖⟪Ω, q.1⟫_ℂ‖ ^ 2) ≤ (⟪q.1, q.2⟫_ℂ).re}) ?_
      (isClosed_le (by fun_prop) (by fun_prop)) hp
    rintro q hq
    obtain ⟨⟨x, c'⟩, ⟨⟨S', hx⟩, hxc⟩, rfl⟩ := Submodule.mem_map.1 hq
    obtain ⟨n, h1, h2⟩ := ((hgap S' x hx).and hxc).exists
    show γ * (‖e x‖ ^ 2 - ‖⟪Ω, e x⟫_ℂ‖ ^ 2) ≤ (⟪e x, e c'⟫_ℂ).re
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he, hΩ, he]
    rwa [h2] at h1
  -- local vectors are a core
  set T := (UnitaryGroup.generator U).domRestrict (𝒢.map (LinearMap.fst ℂ f.GNS f.GNS))
  have hle : ∀ x : T.domain, HasDerivAt (fun t => U t (x : f.GNS)) (I • T x) 0 := fun x => by
    have hd : DifferentiableAt ℝ (fun t => U t (x : f.GNS)) 0 := x.2.2
    refine hd.hasDerivAt.congr_deriv ?_
    show _ = I • (-I • deriv (fun t => U t (x : f.GNS)) 0)
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  set D : Set f.GNS := {v | ∃ t, ∃ x ∈ ⋃ S, (P S : Set A), v = U t (e x)}
  have hD : Dense D := (hrange.dense_image e.continuous hdense).mono (by
    rintro v ⟨x, hx, rfl⟩
    exact ⟨0, x, hx, by rw [hU.zero_apply]⟩)
  have hsub : D ⊆ T.domain := by
    rintro v ⟨t, x, hx, rfl⟩
    obtain ⟨S', hx⟩ := Set.mem_iUnion.1 hx
    obtain ⟨N, hN⟩ := exists_forall_commutator_eq E hP (X := S')
    have hc' : ∀ᶠ n in atTop, volumeHamiltonian G E h n * x - x * volumeHamiltonian G E h n =
        volumeHamiltonian G E h N * x - x * volumeHamiltonian G E h N :=
      (eventually_ge_atTop N).mono fun n hn => hN h hmem x hx n hn
    have hmemS : ∀ m, heisenberg (volumeHamiltonian G E h m) t x ∈ P (E.volume m ∪ S') := fun m =>
      heisenberg_mem (hP.isClosed _) (sum_mem fun (i : E.terms m) _ =>
        hP.mono (((E.mem_terms m i).1 i.2).trans Finset.subset_union_left) (hmem i))
        (hP.mono Finset.subset_union_right hx) t
    choose k hk using fun m => exists_forall_commutator_eq E hP (X := E.volume m ∪ S')
    have hp : (e (τ t x), e (τ t (volumeHamiltonian G E h N * x -
        x * volumeHamiltonian G E h N))) ∈ 𝒢 := by
      refine mem_closure_of_tendsto (b := atTop)
        (f := fun m => (e (heisenberg (volumeHamiltonian G E h m) t x),
          e (volumeHamiltonian G E h (max m (k m)) * heisenberg (volumeHamiltonian G E h m) t x -
            heisenberg (volumeHamiltonian G E h m) t x * volumeHamiltonian G E h (max m (k m)))))
        (((e.continuous.tendsto _).comp (hτ t x)).prodMk_nhds ((e.continuous.tendsto _).comp
          (tendsto_commutator_heisenberg hP hM hmem hsa hnorm hτ hx hc' t
            fun m => le_max_left m (k m))))
        (.of_forall fun m => Submodule.mem_map.2 ⟨(_, _), ⟨⟨_, hmemS m⟩, ?_⟩, rfl⟩)
      filter_upwards [eventually_ge_atTop (k m)] with n hn
      exact (hk m h hmem _ (hmemS m) n hn).trans
        (hk m h hmem _ (hmemS m) _ (le_max_right _ _)).symm
    rw [hUe]
    exact ⟨Submodule.mem_map.2 ⟨_, hp, rfl⟩, (hderiv _ hp).differentiableAt⟩
  have hDinv : ∀ t, ∀ v ∈ D, U t v ∈ D := by
    rintro t v ⟨s, x, hx, rfl⟩
    exact ⟨t + s, x, hx, hU.apply_apply t s _⟩
  obtain ⟨hclos, heq⟩ := hU.closure_eq_generator_of_invariant hle hD hsub hDinv
  have hgraph : T.graph.topologicalClosure ≤ 𝒢 := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro ⟨v, w⟩ hvw
    obtain ⟨x, hxv, hxw⟩ := (LinearPMap.mem_graph_iff T).1 hvw
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.1 x.2.1
    have hpx' : p.1 = (x : f.GNS) := hpx
    have h2 := (hderiv p hp).unique (by rw [hpx']; exact hle x)
    have h3 : p = (v, w) := Prod.ext (hpx'.trans hxv)
      ((smul_right_injective f.GNS I_ne_zero h2).trans hxw)
    exact h3 ▸ hp
  have hgapU : ∀ x y, ⟪Ω, x⟫_ℂ = 0 → HasDerivAt (fun t => U t x) (I • y) 0 →
      γ * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re := by
    intro x y hx hd
    have hmemG : (x, y) ∈ 𝒢 := by
      refine hgraph ?_
      rw [hclos.graph_closure_eq_closure_graph, heq]
      refine (LinearPMap.mem_graph_iff _).2 ⟨⟨x, hd.differentiableAt⟩, rfl, ?_⟩
      show -I • deriv (fun t => U t x) 0 = y
      rw [hd.deriv, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
    simpa [hx] using hgap' _ hmemG
  -- the inversion
  have hv : ⟪Ω, e a - ω a • Ω⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, hΩ, hΩ 1, hω.apply_one, mul_one, sub_self]
  have hw : HasDerivAt (fun t => U t (e a - ω a • Ω)) (I • e c) 0 := by
    have h2 := hderiv (e a, e c)
      (Submodule.le_topologicalClosure _ (Submodule.mem_map.2 ⟨(a, c), ⟨⟨S, ha⟩, hc⟩, rfl⟩))
    simpa [map_sub, hUΩ] using h2.sub_const (ω a • Ω)
  have hfin := hU.integral_smul_eq_of_gap hγ hUΩ hgapU hW htr hv hw
  have hint : Integrable fun t => (W t : ℂ) • τ t c := by
    simpa [Pi.smul_def'] using (hW.ofReal (𝕜 := ℂ)).smul_bdd ‖c‖
      (hτc c).aestronglyMeasurable (.of_forall fun t => hτn t c)
  have hzero : e (a - I • (∫ t, (W t : ℂ) • τ t c) - ω a • 1) = 0 := by
    rw [map_sub, map_sub, map_smul, map_smul, ← e.integral_comp_comm hint, ← integral_smul,
      sub_right_comm, sub_eq_zero]
    refine hfin.symm.trans (integral_congr_ae (.of_forall fun t => ?_))
    simp only [map_smul, hUe, smul_comm I]
  rw [← he, hzero, inner_zero_left]

end

end LatticeDynamics
