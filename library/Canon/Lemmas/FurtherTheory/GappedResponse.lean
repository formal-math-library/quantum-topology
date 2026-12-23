/-
The Kubo response of a gapped ground state does not depend on the filter.
-/
import Canon.Lemmas.FurtherTheory.FilterIndependence
import Canon.Lemmas.LatticeDynamics.GappedGroundState
import Canon.Lemmas.LatticeDynamics.SetTerms
import Canon.Lemmas.Quantum.Lattice.VolumeFlow
import Mathlib.Analysis.Convolution

/-!
# Independence of the filter in a gapped ground state

For bounded terms of finite range a filter inverts the derivation in a gapped ground state.  The
average of a local element against the difference of two filters is then, up to a scalar and to
elements invisible in the state, the average of its derivative against the convolution of the
difference with a filter.  Adding this convolution to the filter gives again a weight that inverts
the derivation, so that average is invisible too.

* `FurtherTheory.exists_isNegligible_sub_of_gap`: two averages differ by a scalar and a negligible
  element.
* `FurtherTheory.kuboSummand_eq_of_gap`: the responses agree.
-/

open Filter Topology MeasureTheory ComplexOrder
open CStarAlgebra (IsState)
open Quantum.Lattice LatticeDynamics
open scoped Convolution

namespace FurtherTheory

/-- An integral against a convolution is the iterated integral of the translates. -/
theorem integral_convolution_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g W : ℝ → ℝ} (hg : Integrable g) (hW : Integrable W) {φ : ℝ → E}
    (hφ : Continuous φ) {C : ℝ} (hC : ∀ u, ‖φ u‖ ≤ C) :
    ∫ u, (((g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] W) u : ℝ) : ℂ) • φ u =
      ∫ s, (g s : ℂ) • ∫ t, (W t : ℂ) • φ (s + t) := by
  have hint : Integrable (Function.uncurry fun u s => (((g s * W (u - s) : ℝ) : ℂ)) • φ u)
      (volume.prod volume) :=
    (((hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hW).ofReal).smul_bdd
      (f := fun p : ℝ × ℝ => φ p.1) C (hφ.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun p => hC p.1)).congr (.of_forall fun _ => rfl)
  calc _ = ∫ u, ∫ s, (((g s * W (u - s) : ℝ) : ℂ)) • φ u := by
        refine integral_congr_ae (.of_forall fun u => ?_)
        simp only [convolution_def, ContinuousLinearMap.mul_apply']
        rw [integral_smul_const, integral_complex_ofReal]
    _ = ∫ s, ∫ u, (((g s * W (u - s) : ℝ) : ℂ)) • φ u := integral_integral_swap hint
    _ = _ := integral_congr_ae (.of_forall fun s => by
        simp only [Complex.ofReal_mul, mul_smul, integral_smul]
        congr 1
        rw [← integral_add_right_eq_self (fun u => (W (u - s) : ℂ) • φ u) s]
        simp [add_comm s])

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}

/-- **Two filters at a gap** average a local element alike up to a scalar and a negligible
element, in a ground state of bounded terms of finite range with that gap. -/
theorem exists_isNegligible_sub_of_gap (G : SiteGeometry V) (x₀ : V) {M : ℝ} (R : ℕ)
    (hM : ∀ X, ‖Φ X‖ ≤ M) (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)
    {ψ : A →ₗ[ℂ] ℂ} (hψ : IsGroundState ι Φ ψ) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ (X : Finset V) (a : VolumeOp d X) (b : A), HasCommutator ι Φ (ι X a) b →
      γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re)
    {W W' : ℝ → ℝ} (hW : IsGapFilter γ W) (hW' : IsGapFilter γ W') {τ τ' : ℝ → (A ≃⋆ₐ[ℂ] A)}
    (hτ : IsDynamics ι Φ τ) (hτ' : IsDynamics ι Φ τ') (X : Finset V) (a : VolumeOp d X) :
    ∃ c : ℂ, IsNegligible ψ
      (filteredEvolution τ W (ι X a) - filteredEvolution τ' W' (ι X a) - c • 1) := by
  classical
  have hι := hψ.isQuasiLocalAlgebra
  have hs := hψ.isState
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ∅)
  have hττ : ∀ t x, τ' t x = τ t x := fun t x => congrFun (Continuous.ext_on hι.dense
    (StarAlgEquiv.isometry (τ' t)).continuous (StarAlgEquiv.isometry (τ t)).continuous
    fun y hy => by
      obtain ⟨Y, b, rfl⟩ := Set.mem_iUnion.1 hy
      exact tendsto_nhds_unique (hτ'.tendsto t Y b) (hτ.tendsto t Y b)) x
  -- the terms of small sets and the balls as volumes
  let Λ : ℕ → Finset V := fun n => G.ball x₀ n
  let E := smallSetSequence G R Λ (fun m n h => G.ball_mono _ h)
    fun x => ⟨G.dist x₀ x, (G.mem_ball _ _ _).2 le_rfl⟩
  let h : SmallSet G R → A := fun i => ι i.1 (Φ i.1)
  let H := LatticeDynamics.volumeHamiltonian G E h
  have hP := hι.isLocalNet_localRange
  have hmem : ∀ i, h i ∈ localRange ι (E.supp i) := fun i => apply_mem_localRange _ _
  have hsa : ∀ i, IsSelfAdjoint (h i) := fun i => (hψ.isSelfAdjoint _).map (ι i.1)
  have hnorm : ∀ i, ‖h i‖ ≤ M := fun i => by simpa [h, hι.norm_apply] using hM i.1
  have hΛ : Tendsto Λ atTop atTop := tendsto_atTop.2 fun s => by
    obtain ⟨N, hN⟩ := E.exists_subset_volume s
    exact eventually_atTop.2 ⟨N, hN⟩
  set e := ι ∅ (Φ ∅) with he
  have hec : ∀ x, Commute e x := fun x =>
    congrFun (Continuous.ext_on hι.dense (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const) fun y hy => by
        obtain ⟨Y, b, rfl⟩ := Set.mem_iUnion.1 hy
        exact hι.commute_apply (Finset.disjoint_empty_left Y) _ b) x
  have hHΛ : ∀ n, ι (Λ n) (Quantum.Lattice.volumeHamiltonian Φ (Λ n)) = e + H n := fun n => by
    rw [hι.apply_volumeHamiltonian, sum_powerset_eq_add_sum_smallSetsIn (G := G) (R := R) (Λ n)
      (fun Z => ι Z (Φ Z)) fun Z ⟨x, hx, y, hy, hxy⟩ => by
        rw [show Φ Z = 0 from by_contra fun h0 => hxy.not_ge (hR Z h0 x hx y hy), map_zero]]
    exact congrArg (e + ·) (Finset.sum_coe_sort (smallSetsIn G R (Λ n)) h).symm
  -- the commutators settle
  have hcomm : ∀ S, ∀ x ∈ localRange ι S, ∃ (b : VolumeOp d S) (c : A), ι S b = x ∧
      HasCommutator ι Φ x c ∧ (∀ᶠ n in atTop, H n * x - x * H n = c) ∧ 0 ≤ ψ (star x * c) := by
    rintro S _ ⟨b, rfl⟩
    obtain ⟨c, hc, hc0⟩ := hψ.nonneg S b
    obtain ⟨N, hN⟩ := LatticeDynamics.exists_forall_commutator_eq E hP (X := S)
    refine ⟨b, c, rfl, hc, ?_, hc0⟩
    have hev : ∀ᶠ n in atTop, H n * ι S b - ι S b * H n = H N * ι S b - ι S b * H N :=
      (eventually_ge_atTop N).mono fun n hn => hN h hmem _ (apply_mem_localRange S b) n hn
    rwa [tendsto_nhds_unique (hc.comp hΛ) (tendsto_const_nhds.congr' (hev.mono fun n hn => ?_))]
    show _ = _
    simp only [Function.comp_apply, hHΛ, add_mul, mul_add, (hec (ι S b)).eq]
    rw [← hn]
    abel
  have hnn : ∀ S, ∀ x ∈ localRange ι S, ∀ᶠ n in atTop,
      0 ≤ ψ (star x * (H n * x - x * H n)) := fun S x hx => by
    obtain ⟨b, c, -, -, hev, hc0⟩ := hcomm S x hx
    exact hev.mono fun n hn => by rwa [hn]
  have hgap' : ∀ S, ∀ x ∈ localRange ι S, ∀ᶠ n in atTop,
      γ * ((ψ (star x * x)).re - ‖ψ x‖ ^ 2) ≤ (ψ (star x * (H n * x - x * H n))).re :=
    fun S x hx => by
      obtain ⟨b, c, rfl, hc, hev, -⟩ := hcomm S x hx
      exact hev.mono fun n hn => by rw [hn]; exact hgap S b c hc
  -- the dynamics is the limit along these volumes
  obtain ⟨σ, hσ, hσc⟩ := exists_limit_dynamics E hP hM0 hmem hsa hnorm hι.dense_localRange
  have hHsa := LatticeDynamics.isSelfAdjoint_volumeHamiltonian E hsa
  have hσsub : ∀ t x y, σ t x - σ t y = σ t (x - y) := fun t x y =>
    tendsto_nhds_unique ((hσ t x).sub (hσ t y))
      ((hσ t _).congr fun n => by simp [heisenberg, mul_sub, sub_mul])
  have hστ : ∀ t x, σ t x = τ t x := fun t x => by
    have hcont : Continuous (σ t) := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, hσsub]
      exact le_of_tendsto (hσ t _).norm (.of_forall fun n =>
        norm_heisenberg_le (hHsa n) t _)).continuous
    refine congrFun (Continuous.ext_on hι.dense hcont (StarAlgEquiv.isometry (τ t)).continuous
      fun y hy => ?_) x
    obtain ⟨Y, b, rfl⟩ := Set.mem_iUnion.1 hy
    refine tendsto_nhds_unique (hσ t _) (((hτ.tendsto t Y b).comp hΛ).congr fun n => ?_)
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have hc : Commute (NormedSpace.exp ((Complex.I * t) • e))
        (NormedSpace.exp ((Complex.I * t) • H n) * ι Y b) :=
      ((hec _).smul_left _).exp_left
    simp only [Function.comp_apply, heisenberg, hHΛ, smul_add]
    rw [NormedSpace.exp_add_of_commute (((hec (H n)).smul_left _).smul_right _),
      neg_add_rev, NormedSpace.exp_add_of_commute
        ((((hec (H n)).symm.smul_left _).smul_right _).neg_left.neg_right),
      mul_assoc (NormedSpace.exp ((Complex.I * t) • e)), hc.eq, mul_assoc, mul_assoc,
      ← mul_assoc (NormedSpace.exp ((Complex.I * t) • e)),
      (((hec _).smul_left _).exp_left).eq, mul_assoc,
      ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel,
      NormedSpace.exp_zero, mul_one, mul_assoc]
  have hinv : ∀ t x, ψ (τ t x) = ψ x := fun t x => by
    rw [← hστ]
    exact apply_limit_dynamics_eq hP hM0 hmem hsa hnorm hσ hσc hι.dense_localRange hs hnn t x
  let f : StrongDual ℂ A := ψ.mkContinuous 1 fun x => by rw [one_mul]; exact hs.norm_apply_le x
  have hzero : ∀ {z : A}, ψ (star z * z) = 0 → ∀ y, ψ (y * z) = 0 := fun hz y =>
    CStarAlgebra.IsState.mul_eq_zero (φ := f) hs hz y
  have hint : ∀ {u : ℝ → ℝ}, Integrable u → ∀ x, Integrable fun t => (u t : ℂ) • τ t x :=
    fun hu x => ((hu.ofReal (𝕜 := ℂ)).smul_bdd ‖x‖ (hτ.continuous x).aestronglyMeasurable
      (.of_forall fun t => le_of_eq (StarAlgEquiv.norm_map _ _))).congr (.of_forall fun _ => rfl)
  -- the inversion
  set g : ℝ → ℝ := fun t => W t - W' t with hg
  have hgi : Integrable g := hW.integrable.sub hW'.integrable
  set k := g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] W with hk
  have hki : Integrable k := hgi.integrable_convolution _ hW.integrable
  have hexp : ∀ (ω : ℝ) (u : ℝ), ‖Complex.exp (Complex.I * ω * u)‖ ≤ 1 := fun ω u =>
    le_of_eq (by simp [Complex.norm_exp])
  have hkt : ∀ ω : ℝ, γ ≤ |ω| → ∫ t, (k t : ℂ) * Complex.exp (Complex.I * ω * t) = 0 :=
    fun ω hω => by
    have h1 := integral_convolution_smul hgi hW.integrable (φ := fun u : ℝ =>
      Complex.exp (Complex.I * ω * u)) (by fun_prop) (hexp ω)
    simp only [smul_eq_mul] at h1
    have hm : ∀ {u : ℝ → ℝ}, Integrable u →
        Integrable fun t : ℝ => (u t : ℂ) * Complex.exp (Complex.I * ω * t) := fun hu =>
      hu.ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall (hexp ω))
    have hs : ∀ s : ℝ, (g s : ℂ) * ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * ↑(s + t)) =
        ((W s : ℂ) * Complex.exp (Complex.I * ω * s) -
          (W' s : ℂ) * Complex.exp (Complex.I * ω * s)) * (Complex.I / ω) := fun s => by
      rw [← sub_mul, ← Complex.ofReal_sub, ← hW.transform ω hω, ← integral_const_mul,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [hg, Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
    simp only [hk, h1, hs]
    rw [integral_mul_const, integral_sub (hm hW.integrable) (hm hW'.integrable),
      hW.transform ω hω, hW'.transform ω hω, sub_self, zero_mul]
  have key : ∀ (Y : Finset V) (b : VolumeOp d Y),
      ψ (star ((∫ t, (g t : ℂ) • τ t (ι Y b)) - ((∫ t, g t : ℝ) : ℂ) • ψ (ι Y b) • 1) *
        ((∫ t, (g t : ℂ) • τ t (ι Y b)) - ((∫ t, g t : ℝ) : ℂ) • ψ (ι Y b) • 1)) = 0 := by
    intro Y b
    obtain ⟨b', c, -, -, hev, -⟩ := hcomm Y _ (apply_mem_localRange Y b)
    have hnull : ∀ {u : ℝ → ℝ}, Integrable u →
        (∀ x : ℝ, γ ≤ |x| → ∫ t, (u t : ℂ) * Complex.exp (Complex.I * x * t) = -Complex.I / x) →
        ψ (star (ι Y b - Complex.I • (∫ t, (u t : ℂ) • τ t c) - ψ (ι Y b) • 1) *
          (ι Y b - Complex.I • (∫ t, (u t : ℂ) • τ t c) - ψ (ι Y b) • 1)) = 0 := fun hu htr => by
      have := apply_inverse_commutator_eq_zero hP hM0 hmem hsa hnorm hσ hσc hι.dense_localRange hs
        hγ hnn hgap' hu htr (apply_mem_localRange Y b) hev
      simpa only [hστ] using this
    have hWn : Integrable fun t => -W t := hW.integrable.neg
    have htrW : ∀ x : ℝ, γ ≤ |x| →
        ∫ t, ((-W t : ℝ) : ℂ) * Complex.exp (Complex.I * x * t) = -Complex.I / x := fun x hx => by
      simp only [Complex.ofReal_neg, neg_mul, integral_neg, hW.transform x hx, neg_div]
    set z := ι Y b + Complex.I • (∫ t, (W t : ℂ) • τ t c) - ψ (ι Y b) • 1 with hz
    have hz0 : ψ (star z * z) = 0 := by
      simpa [hz, integral_neg, sub_neg_eq_add] using hnull hW.integrable.neg htrW
    set w := Complex.I • (∫ t, (k t : ℂ) • τ t c) with hw
    have hw0 : ∀ y, ψ (y * w) = 0 := fun y => by
      have h1 : ψ (star (z - w) * (z - w)) = 0 := by
        have := hnull (u := fun t => -W t + k t) (hWn.add hki) fun x hx => by
          simp only [Complex.ofReal_add, add_mul]
          have hmul : ∀ {u : ℝ → ℝ}, Integrable u →
              Integrable fun t : ℝ => (u t : ℂ) * Complex.exp (Complex.I * x * t) := fun hu =>
            hu.ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall (hexp x))
          rw [integral_add (hmul hWn) (hmul hki), htrW x hx, hkt x hx, add_zero]
        simp only [Complex.ofReal_add, add_smul] at this
        rw [integral_add (hint hWn c) (hint hki c)] at this
        simp only [Complex.ofReal_neg, neg_smul, integral_neg, smul_add, smul_neg] at this
        rwa [show z - w = ι Y b - (-(Complex.I • ∫ t, (W t : ℂ) • τ t c) +
          Complex.I • ∫ t, (k t : ℂ) • τ t c) - ψ (ι Y b) • 1 by rw [hz, hw]; abel]
      rw [show w = z - (z - w) by abel, mul_sub, map_sub, hzero hz0, hzero h1, sub_zero]
    have hI : ∀ t, τ t z = τ t (ι Y b) + Complex.I • (∫ s, (W s : ℂ) • τ (t + s) c) -
        ψ (ι Y b) • 1 := fun t => by
      simp only [hz, map_sub, map_add, map_smul, map_one, hτ.apply_add]
      congr 3
      let L : A →L[ℂ] A :=
        ⟨(τ t).toAlgEquiv.toLinearMap, (StarAlgEquiv.isometry (τ t)).continuous⟩
      refine (L.integral_comp_comm (hint hW.integrable c)).symm.trans
        (integral_congr_ae (.of_forall fun s => ?_))
      exact map_smul (τ t) _ _
    have hD : (∫ t, (g t : ℂ) • τ t (ι Y b)) - ((∫ t, g t : ℝ) : ℂ) • ψ (ι Y b) • 1 =
        (∫ t, (g t : ℂ) • τ t z) - w := by
      rw [hw, hk, integral_convolution_smul hgi hW.integrable (hτ.continuous c)
        (fun t => le_of_eq (StarAlgEquiv.norm_map _ _)), ← integral_complex_ofReal,
        ← integral_smul_const, ← integral_smul, eq_sub_iff_add_eq]
      have h1 := hint hgi (ι Y b)
      have h2 : Integrable fun t => (g t : ℂ) • ψ (ι Y b) • (1 : A) := hgi.ofReal.smul_const _
      have h3 : Integrable fun t => (g t : ℂ) • τ t z := hint hgi z
      have h4 : Integrable fun t => Complex.I • (g t : ℂ) • ∫ s, (W s : ℂ) • τ (t + s) c := by
        refine (h3.sub (h1.sub h2)).congr (.of_forall fun t => ?_)
        simp only [Pi.sub_apply, hI, smul_add, smul_sub, smul_comm Complex.I]
        abel
      have h12 : Integrable fun t => (g t : ℂ) • τ t (ι Y b) - (g t : ℂ) • ψ (ι Y b) • (1 : A) :=
        h1.sub h2
      rw [← integral_sub h1 h2, ← integral_add h12 h4]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [hI, smul_add, smul_sub, smul_comm Complex.I]
      abel
    have hz' : ∀ y, ψ (y * ∫ t, (g t : ℂ) • τ t z) = 0 := fun y => by
      let L : A →L[ℂ] ℂ := f.comp (ContinuousLinearMap.mul ℂ A y)
      refine (L.integral_comp_comm (hint hgi z)).symm.trans ?_
      refine (integral_congr_ae (.of_forall fun t => ?_)).trans (integral_zero ℝ ℂ)
      show ψ (y * ((g t : ℂ) • τ t z)) = 0
      rw [mul_smul_comm, map_smul, hzero ?_ y, smul_zero]
      rw [← map_star, ← map_mul, hinv, hz0]
    rw [hD, mul_sub, map_sub, hz', hw0, sub_zero]
  have hJ : filteredEvolution τ W (ι X a) - filteredEvolution τ' W' (ι X a) =
      ∫ t, (g t : ℂ) • τ t (ι X a) := by
    simp only [filteredEvolution, hττ, hg, Complex.ofReal_sub, sub_smul]
    exact (integral_sub (hint hW.integrable _) (hint hW'.integrable _)).symm
  refine ⟨((∫ t, g t : ℝ) : ℂ) * ψ (ι X a), ?_⟩
  rw [hJ, mul_smul]
  refine isNegligible_of_apply_eq_zero hs (key X a) ?_
  have hstar : star ((∫ t, (g t : ℂ) • τ t (ι X a)) - ((∫ t, g t : ℝ) : ℂ) • ψ (ι X a) • 1) =
      (∫ t, (g t : ℂ) • τ t (ι X (star a))) - ((∫ t, g t : ℝ) : ℂ) • ψ (ι X (star a)) • 1 := by
    rw [star_sub, ← starL'_apply ℝ, ← ContinuousLinearEquiv.integral_comp_comm]
    simp [star_smul, map_star, apply_star hs]
  have := key X (star a)
  rwa [← hstar, star_star] at this

/-- **Independence of dynamics, gap and filter** of the response in a ground state of bounded
terms of finite range with the gap inequality. -/
theorem kuboSummand_eq_of_gap (G : SiteGeometry V) (x₀ : V) {M : ℝ} (R : ℕ)
    (hM : ∀ X, ‖Φ X‖ ≤ M) (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)
    {ψ : A →ₗ[ℂ] ℂ} (hψ : IsGroundState ι Φ ψ) {γ γ' : ℝ} (hγ : 0 < γ)
    (hgap : ∀ (X : Finset V) (a : VolumeOp d X) (b : A), HasCommutator ι Φ (ι X a) b →
      γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re)
    (hgap' : ∀ (X : Finset V) (a : VolumeOp d X) (b : A), HasCommutator ι Φ (ι X a) b →
      γ' * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re)
    {W W' : ℝ → ℝ} (hW : IsGapFilter γ W) (hW' : IsGapFilter γ' W')
    {τ τ' : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ) (hτ' : IsDynamics ι Φ τ')
    (Q : ∀ j : V, VolumeOp d {j}) (S₁ S₂ : Set V) (p : Finset V × Finset V) :
    kuboSummand hτ ψ W Q S₁ S₂ p = kuboSummand hτ' ψ W' Q S₁ S₂ p := by
  have hm : IsGapFilter (max γ γ') W :=
    ⟨hW.integrable, hW.decay, fun ω hω => hW.transform ω ((le_max_left _ _).trans hω)⟩
  have hm' : IsGapFilter (max γ γ') W' :=
    ⟨hW'.integrable, hW'.decay, fun ω hω => hW'.transform ω ((le_max_right _ _).trans hω)⟩
  have hgm : ∀ (X : Finset V) (a : VolumeOp d X) (b : A), HasCommutator ι Φ (ι X a) b →
      max γ γ' * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤
        (ψ (star (ι X a) * b)).re := by
    rcases max_choice γ γ' with h | h <;> rw [h] <;> assumption
  obtain ⟨a, ha⟩ := exists_apply_eq_boundaryCurrent hψ.isQuasiLocalAlgebra (Φ := Φ) Q S₁ p.1
  obtain ⟨b, hb⟩ := exists_apply_eq_boundaryCurrent hψ.isQuasiLocalAlgebra (Φ := Φ) Q S₂ p.2
  obtain ⟨c, hca⟩ := exists_isNegligible_sub_of_gap G x₀ R hM hR hψ (lt_max_of_lt_left hγ) hgm
    hm hm' hτ hτ' p.1 a
  obtain ⟨e, heb⟩ := exists_isNegligible_sub_of_gap G x₀ R hM hR hψ (lt_max_of_lt_left hγ) hgm
    hm hm' hτ hτ' p.2 b
  simp only [kuboSummand, ha, hb, apply_commutator_eq_of_isNegligible hca heb]

end FurtherTheory
