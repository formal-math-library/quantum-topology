/-
Sequences of solutions with insertions which lose no charge have convergent subsequences.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InsertionLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.SolutionSequence

/-!
# Compactness of spaces of solutions with insertions

A sequence of solutions of the equations of a path of perturbations, together with points at which
the conditions of insertions hold, has a convergent subsequence modulo gauge transformations, or it
has a limit of smaller charge.  Then some of the conditions may be lost, but not more than charge.

## Main results

* `FurtherProofs.PropertyP.IsPerturbationPath.exists_isClose_or_charge_add_lt`: **compactness**.
* `FurtherProofs.PropertyP.SolutionSpace.exists_tendsto_or_charge_add_lt`: the same for solutions
  of one class.
* `FurtherProofs.PropertyP.SolutionSpace.exists_tendsto_smul`: compactness without insertions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ : M → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {ι κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ Φ} {m : ℕ} {F : ι → κ → Set M} {W : Λ → ι → κ → M → ℝ}
  {φ : Λ → ι → M → Φ}

variable {κ' : Type*} [Fintype κ'] {P : Λ → Perturbation (I := I) e q}
  {Q : κ' → Perturbation (I := I) e q} {c : κ' → Λ → ℝ}

/-- **Compactness with insertions.**  A sequence of solutions with points has a subsequence which
converges modulo gauge transformations, or a limit of smaller charge at which some of the conditions
hold: fewer conditions are lost than charge, if the translates of a point lie in few of the sets
`T i` in which the paths run. -/
theorem IsPerturbationPath.exists_isClose_or_charge_add_lt [Fintype G] [Finite ι]
    (hP : IsPerturbationPath P Q c) (ht : IsTwist e q) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
    (hτ : IsExhaustion e τ) {N₀ : ℝ} (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀)
    {C₁ : ℝ≥0} (hC₁ : IsSobolevPiece I e univ C₁) {K : Set Λ} (hK : IsCompact K)
    (hPK : ∀ t ∈ K, frameVolume e (P t).support ≠ ⊤) {R : ℝ}
    (hR : ∀ m, (Q m).support ⊆ {x | τ x ≤ R}) (hQ : ∀ t ∈ K, ∃ 𝓑, HasQuietEnds he (P t) τ 𝓑)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) (hO : ∀ x : M, HasOuterExtension I q x)
    (hC : C.IsFamily m F W φ)
    {L T : ι → Set M} (hL : ∀ i, IsCompact (L i))
    (hT : ∀ i k, ∀ x ∈ L i, x ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x) ∈ T i)
    (hTG : ∀ x, {i | ∃ g : G, g • x ∈ T i}.ncard < Nat.card G) {s : ℕ → Λ} (hs : ∀ n, s n ∈ K)
    {A : ℕ → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, IsSolution he (P (s n)) (A n)) {a : ℝ}
    (ha : ∀ n, charge he (A n) ≤ a) {J : Finset ι} {x : ℕ → ι → M} (hx : ∀ n, ∀ i ∈ J, x n i ∈ L i)
    (h0 : ∀ n, ∀ i ∈ J, (C.vary (W (s n)) (φ (s n))).value q (A n) (x n) i = 0) :
    ∃ (ψ : ℕ → ℕ) (t : Λ) (x' : ι → M) (B : Fin 4 → M → ℍ[ℝ]), StrictMono ψ ∧ t ∈ K ∧
      Tendsto (s ∘ ψ) atTop (𝓝 t) ∧ (∀ i ∈ J, Tendsto (fun n => x (ψ n) i) atTop (𝓝 (x' i))) ∧
      IsSolution he (P t) B ∧ (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) ∧
      (((∀ i ∈ J, (C.vary (W t) (φ t)).value q B x' i = 0) ∧ ∃ g : ℕ → M → ℍ[ℝ], ∀ n,
        g n ∈ gaugeGroup I q ∧ ∃ L, IsClose e L (gaugeTransform e (g n) (A (ψ n))) B (2⁻¹ ^ n)) ∨
      ∃ J' ⊆ J, (∀ i ∈ J', (C.vary (W t) (φ t)).value q B x' i = 0) ∧
        charge he B + J.card < a + J'.card) := by
  set l := hyperfilter ℕ
  obtain ⟨t, htK, hst⟩ := hK.ultrafilter_le_nhds (l.map s)
    (tendsto_principal (f := s).2 (.of_forall hs))
  obtain ⟨𝓑, h𝓑⟩ := hQ t htK
  obtain ⟨ψ, x', B, h1, h2, h3⟩ := h𝓑.exists_isClose_or_charge_add_lt ht hχ hτ hτG hN₀ hC₁ hO
    (hPK t htK) hC hL hT hTG (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop) one_pos
    (fun ε hε => hP.isApproximateSolution hst hA ha (hPK t htK) hR hε.1.le) (R := R)
    (.of_forall fun n x hx i => by
      rw [hP.toFun_eq_of_lt (hA n).isConnection hR (s n) t hx i]
      exact (hA n).selfDualCurvature_add i x) (.of_forall ha) hst hx h0
  exact ⟨ψ, t, x', B, h1, htK, h2, h3⟩

namespace SolutionSpace

variable [ht : Fact (IsTwist e q)] {A₀ : Fin 4 → M → ℍ[ℝ]}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [NormedSpace ℝ Λ] in
/-- Solutions whose transforms converge to a solution converge modulo gauge transformations. -/
theorem exists_tendsto_smul_of_isClose [BoundarylessManifold I M] (y : ℕ → SolutionSpace he P A₀)
    {t : Λ} (hs : Tendsto (fun n => (y n).time) atTop (𝓝 t)) {B : Fin 4 → M → ℍ[ℝ]}
    (hB : IsSolution he (P t) B) {g : ℕ → M → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup I q ∧
      ∃ K, IsClose e K (gaugeTransform e (g n) (y n).form) B (2⁻¹ ^ n)) :
    ∃ (z : SolutionSpace he P A₀) (w : ℕ → nearGauge e q A₀), z.time = t ∧
      IsGaugeEquivalent e q B z.form ∧ Tendsto (fun n => w n • y n) atTop (𝓝 z) := by
  choose hg K hgB using hg
  have hv := inv_mem_gaugeGroup (hg 0)
  set v : M → ℍ[ℝ] := fun x => (g 0 x)⁻¹
  have hmul : ∀ n, gaugeTransform e (g n * v) (y n).form =
      gaugeTransform e v (gaugeTransform e (g n) (y n).form) := fun n =>
    gaugeTransform_mul ((hg n).1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup (hg n)) _
  have hclose : ∀ n, IsClose e (K n) (gaugeTransform e (g n * v) (y n).form)
      (gaugeTransform e v B) (2⁻¹ ^ n) := fun n => hmul n ▸ (hgB n).gaugeTransform hv.2.1
  have hsol : ∀ n, IsSolution he (P (y n).time) (gaugeTransform e (g n * v) (y n).form) := fun n =>
    (y n).isSolution.gaugeTransform ((gaugeGroup I q).mul_mem (hg n) hv) ht.out
  have hBv := hB.gaugeTransform hv ht.out
  have hnear' : ∀ n, IsNear e (gaugeTransform e (g n * v) (y n).form) (gaugeTransform e v B) :=
    fun n => (hclose n).isNear (ENNReal.pow_ne_top (by simp)) (hsol n).isConnection hBv.isConnection
  have h0 : gaugeTransform e (g 0 * v) (y 0).form = (y 0).form := by
    have h3 : g 0 * v = 1 := funext fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup (hg 0) x)
    rw [h3, gaugeTransform_one]
  have hBA := (h0 ▸ hnear' 0).symm.trans (y 0).isNear
  let y' : ℕ → SolutionSpace he P A₀ := fun n =>
    ⟨(y n).time, gaugeTransform e (g n * v) (y n).form, hsol n, (hnear' n).trans hBA⟩
  have hy' : ∀ n, ∃ w : nearGauge e q A₀, w • y n = y' n := fun n =>
    exists_smul_eq_iff.2 ⟨rfl, _, (gaugeGroup I q).mul_mem (hg n) hv, rfl⟩
  choose w hw using hy'
  have h1 : Tendsto (fun n => max (edist (y n).time t) (2⁻¹ ^ n)) atTop (𝓝 0) := by
    have h2 := (tendsto_iff_edist_tendsto_0.1 hs).max
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
    rwa [max_self] at h2
  refine ⟨⟨t, gaugeTransform e v B, hBv, hBA⟩, w, rfl, ⟨v, hv, rfl⟩, tendsto_iff_edist_tendsto_0.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_)⟩
  rw [hw, edist_def]
  exact max_le_max le_rfl (max_le ((hclose n).eLpNorm_le 2 (by simp))
    ((hclose n).eLpNorm_le 4 (by simp)))

variable [Fintype G] {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) (hτ : IsExhaustion e τ) {N₀ : ℝ}
  (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {C₁ : ℝ≥0}
  (hC₁ : IsSobolevPiece I e univ C₁) (hP : IsPerturbationPath P Q c)

include hχ hτ hN₀ hC₁ hP

/-- **Compactness with insertions** for the solutions of one class: convergence modulo gauge
transformations, or a limit of smaller charge at which some of the conditions hold. -/
theorem exists_tendsto_or_charge_add_lt [Fintype ι] {K : Set Λ} (hK : IsCompact K)
    (hPK : ∀ t ∈ K, frameVolume e (P t).support ≠ ⊤) {R : ℝ}
    (hR : ∀ m, (Q m).support ⊆ {x | τ x ≤ R}) (hQ : ∀ t ∈ K, ∃ 𝓑, HasQuietEnds he (P t) τ 𝓑)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) (hO : ∀ x : M, HasOuterExtension I q x)
    (hC : C.IsFamily m F W φ)
    {L T : ι → Set M} (hL : ∀ i, IsCompact (L i))
    (hT : ∀ i k, ∀ x ∈ L i, x ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x) ∈ T i)
    (hTG : ∀ x, {i | ∃ g : G, g • x ∈ T i}.ncard < Nat.card G) (y : ℕ → SolutionSpace he P A₀)
    (hy : ∀ n, (y n).time ∈ K) (x : ℕ → ι → M) (hx : ∀ n i, x n i ∈ L i)
    (h0 : ∀ n, (C.vary (W (y n).time) (φ (y n).time)).value q (y n).form (x n) = 0) :
    (∃ (z : SolutionSpace he P A₀) (x' : ι → M) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
      (C.vary (W z.time) (φ z.time)).value q z.form x' = 0 ∧ StrictMono ψ ∧
      Tendsto (fun n => (g n • y (ψ n), x (ψ n))) atTop (𝓝 (z, x'))) ∨
    ∃ t ∈ K, ∃ (ψ : ℕ → ℕ) (B : Fin 4 → M → ℍ[ℝ]) (J : Finset ι) (x' : ι → M), StrictMono ψ ∧
      Tendsto (fun n => (y (ψ n)).time) atTop (𝓝 t) ∧ IsSolution he (P t) B ∧
      (∃ b : ℝ, ∀ i x, ‖B i x‖ ≤ b) ∧
      (∀ i ∈ J, x' i ∈ L i ∧ (C.vary (W t) (φ t)).value q B x' i = 0) ∧
      ∀ n, charge he B + Fintype.card ι < charge he (y n).form + J.card := by
  have hcharge : ∀ n, charge he (y n).form = charge he (y 0).form := fun n =>
    ((y n).isNear.trans (y 0).isNear.symm).charge_eq hτ (y n).isSolution.isConnection
      (y 0).isSolution.isConnection (y n).isSolution.integrable (y 0).isSolution.integrable
  obtain ⟨ψ, t, x', B, hψ, ht', hs, hx', hB, hb, ⟨h1, g, hg⟩ | ⟨J, -, h1, h2⟩⟩ :=
    hP.exists_isClose_or_charge_add_lt ht.out hχ hτ hN₀ hC₁ hK hPK hR hQ hτG hO hC hL hT hTG hy
      (fun n => (y n).isSolution) (fun n => (hcharge n).le) (J := Finset.univ)
      (fun n i _ => hx n i) fun n i _ => congrFun (h0 n) i
  · obtain ⟨z, w, rfl, ⟨u, hu, hz⟩, hlim⟩ :=
      exists_tendsto_smul_of_isClose (fun n => y (ψ n)) hs hB hg
    exact .inl ⟨z, x', ψ, w, hz ▸ hC.value_gaugeTransform_eq_zero ht.out he hB.isConnection hu
      (funext fun i => h1 i (Finset.mem_univ i)), hψ, hlim.prodMk_nhds (tendsto_pi_nhds.2
        fun i => hx' i (Finset.mem_univ i))⟩
  · exact .inr ⟨t, ht', ψ, B, J, x', hψ, hs, hB, hb, fun i hi =>
      ⟨(hL i).isClosed.mem_of_tendsto (hx' i (Finset.mem_univ i)) (.of_forall fun n => hx _ i),
        h1 i hi⟩, fun n => hcharge n ▸ h2⟩

/-- **Compactness of spaces of solutions** modulo gauge transformations, if there are no solutions
of smaller charge. -/
theorem exists_tendsto_smul {K : Set Λ} (hK : IsCompact K)
    (hPK : ∀ t ∈ K, frameVolume e (P t).support ≠ ⊤) {R : ℝ}
    (hR : ∀ m, (Q m).support ⊆ {x | τ x ≤ R}) (hQ : ∀ t ∈ K, ∃ 𝓑, HasQuietEnds he (P t) τ 𝓑)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) (hO : ∀ x : M, HasOuterExtension I q x)
    (hno : ∀ t ∈ K, ∀ B, IsSolution he (P t) B → ∀ z : SolutionSpace he P A₀,
      charge he z.form ≤ charge he B)
    (y : ℕ → SolutionSpace he P A₀) (hy : ∀ n, (y n).time ∈ K) :
    ∃ (z : SolutionSpace he P A₀) (ψ : ℕ → ℕ) (g : ℕ → nearGauge e q A₀),
      StrictMono ψ ∧ Tendsto (fun n => g n • y (ψ n)) atTop (𝓝 z) := by
  let C : Insertions e G Empty Empty ℝ := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  have hC : C.IsFamily 0 nofun (fun _ : Λ => nofun) fun _ => nofun := ⟨nofun, nofun, nofun, nofun⟩
  obtain ⟨z, _, ψ, g, -, hψ, h⟩ | ⟨t, ht, -, B, J, -, -, -, hB, -, -, h⟩ :=
    exists_tendsto_or_charge_add_lt (L := nofun) (T := nofun) hχ hτ hN₀ hC₁ hP hK hPK hR hQ hτG hO
      hC nofun nofun (fun x => by simpa [Set.eq_empty_of_isEmpty] using Fintype.card_pos) y hy
        (fun _ => nofun) (fun _ => nofun) fun _ => funext nofun
  · exact ⟨z, ψ, g, hψ, (continuous_fst.tendsto _).comp h⟩
  · have h1 := h 0
    simp only [Fintype.card_empty, J.eq_empty_of_isEmpty, Finset.card_empty] at h1
    linarith [hno t ht B hB (y 0)]

end SolutionSpace

end FurtherProofs.PropertyP
