/-
Compactness for the discs of low index of nearby paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.LowIndexLimit
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.DomainOrder
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Gradient
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Persistence

/-!
# Compactness in low index

On a diagram with one basepoint let a set of generators be closed under classes of discs and let the
index be monotone in the domain on it, as on a strongly admissible diagram for the generators of a
`Spin^c` structure.  Let the non-constant discs of index at most one of a path of the data between
these generators be regular.  Then non-constant discs of index at most one of nearby paths have,
after translations, a subsequence in one class that converges to a non-constant disc of that path:
their classes have finitely many domains, and for one domain the gradient is bounded.

## Main results

* `FurtherTheory.FloerNaturality.IsNearbyPaths.exists_tendsto_translate_of_exponent`: one domain.
* `FurtherTheory.FloerNaturality.IsNearbyPaths.exists_tendsto_translate`: all domains.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality.IsNearbyPaths

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {τ : ι → E}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a₀ : E}
  {l : Filter ι} [l.IsCountablyGenerated] (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
  (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
  (hreg : IsLowRegular p S J₀)

include H hF hWV hJ₀ hk hp hp' hS hreg

/-- **Compactness for one domain.**  Non-constant discs of index at most one of nearby paths with
one exponent at the marked points have translates of a subsequence in one class that converge to a
non-constant disc. -/
theorem exists_tendsto_translate_of_exponent {m : ℕ} {w : Fin m → D.Surface}
    (hw : range w = A.marked) {x y : D.Generator} (hx : x ∈ S) {k : Fin m →₀ ℕ} {i : ℕ → ι}
    (hi : Tendsto i atTop l) {φ : ℕ → Cls D.lower D.upper x y} {μ : ℕ → ℤ}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) (μ n)) (hμ1 : ∀ n, μ n ≤ 1)
    (hexp : ∀ n, exponent D.lower D.upper w (φ n) = k)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i n)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n)) (hne : ∀ n, ∃ z z', u n z ≠ u n z') :
    ∃ (σ : ℕ → ℕ) (ψ : Cls D.lower D.upper x y)
      (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      (∀ n, φ (σ n) = ψ) ∧ v₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ ∧ (∃ z z', v₀ z ≠ v₀ z') ∧
      (∀ n, IsTranslate (u (σ n)) (v n)) ∧ Tendsto v atTop (𝓝 v₀) := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := H.exists_eventually_dirichlet hF hWV hJ₀ T.contMDiff
  obtain ⟨G, hG⟩ := H.exists_eventually_gradient_le hF hWV hJ₀ hk hp hp' hS hreg hw T hx y k
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hi.eventually (hC.and (hG.and (H.isSmooth.and
    (H.eventually_nonneg_domain hF hWV)))))
  have hoff := A.mem_offCurves_of_range_eq hw
  have hB : ∀ n, dirichletIntegral (e ∘ stripForm (u (n + K))) univ ≤
      ENNReal.ofReal (C * ((∑ j, k j : ℕ) : ℝ≥0)) := fun n => by
    obtain ⟨hC', -, -, hnn⟩ := hK (n + K) le_add_self
    obtain ⟨f, hf, hf0⟩ := hnn x y _ _ (hu (n + K))
    refine (hC' x y _ _ (hu (n + K)) (∑ j, k j) fun z hz a ha => ?_).trans_eq (by simp)
    obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
    have h1 := exponent_apply hoff (φ := φ (n + K)) ha
    rw [hexp] at h1
    have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h3 := (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j)
    omega
  have hsm := fun n => (hK (n + K) le_add_self).2.2.1 x y _ _ (hu (n + K))
  have hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u (n + K))) w‖ ^ 2) ≤ ENNReal.ofReal η :=
    fun η hη => by
      obtain ⟨r, hr, hrs⟩ := Persistence.exists_radius_small_energy_of_gradient_bound
        (W := EuclideanSpace ℝ (Fin N)) G hη
      exact ⟨r, hr, fun n z _ => hrs _ ((hK (n + K) le_add_self).2.1 _ _ (hμ _) (hμ1 _) (hexp _) _
        (hu (n + K))) z⟩
  have hiK : Tendsto (fun n => i (n + K)) atTop l := hi.comp (tendsto_add_atTop_nat K)
  -- a subsequence in one class
  obtain ⟨σ, hσ, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => J (i (n + K))) (H.tendsto_path.comp hiK) (φ := fun n => φ (n + K))
    (u := fun n => u (n + K)) (fun n => hu _) (fun n => (hsm n).1) hB
    fun η hη => (hsmall η hη).imp fun r hr => ⟨hr.1, Eventually.of_forall hr.2⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hψ
  set ρ : ℕ → ℕ := fun n => σ (n + L)
  have hρ : Tendsto ρ atTop atTop := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat L)
  have hφρ : ∀ n, φ (ρ n + K) = ψ := fun n => hL _ le_add_self
  have hμψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ (μ (ρ 0 + K)) := hφρ 0 ▸ hμ _
  have huρ : ∀ n, u (ρ n + K) ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i (ρ n + K)))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ := fun n => hφρ n ▸ hu _
  have hchain := Persistence.hasChainSubseq A.toNearlySymmetricData hJ₀
    (J := fun n => J (i (ρ n + K))) (fun n => (hu _).1) (H.tendsto_path.comp (hiK.comp hρ)) T
    (u := fun n => u (ρ n + K)) (fun n => (huρ n).2.choose) (fun n => (huρ n).2.choose_spec.2)
    (fun n => (hsm (ρ n)).1)
    (fun η hη => (hsmall η hη).imp fun r hr => ⟨hr.1, Eventually.of_forall fun n => hr.2 (ρ n)⟩)
    fun n => hB (ρ n)
  rcases exists_tendsto_translate_of_low hS
    (fun a ha b hb χ ν hν v hv hne' => hreg.one_le hp hp' hJ₀ ha hb hν hv hne') hJ₀.1 hx hμψ (hμ1 _)
    T.isClosedEmbedding.isEmbedding (fun n => (huρ n).2.choose)
    (fun n => (huρ n).2.choose_spec.1) hchain with hzero | ⟨σ', v, v₀, hσ', hv₀, hne₀, hv, hlim⟩
  · -- a disc without multiplicities is constant
    obtain ⟨f, hf⟩ := exists_isDomain ψ
    have h0 := (hK (ρ 0 + K) le_add_self).1 x y _ _ (huρ 0) 0 fun z hz a ha => by
      obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
      have h1 := (hf _ (hoff j) a).1 ha
      have h2 := (hf _ (hoff j) 0).1 (hzero _ (hoff j))
      omega
    rw [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h0
    have hconst := D.eq_const_of_dirichletIntegral_eq_zero T (huρ 0) (hsm _).1 h0
    obtain ⟨z, z', hz⟩ := hne (ρ 0 + K)
    exact absurd ((hconst z).trans (hconst z').symm) hz
  · exact ⟨fun n => σ (σ' n + L) + K, ψ, v, v₀, fun a b hab =>
      Nat.add_lt_add_right (hσ (Nat.add_lt_add_right (hσ' hab) L)) K, fun n => hφρ (σ' n), hv₀,
      hne₀, hv, hlim⟩

/-- **Compactness in low index.**  Non-constant discs of index at most one of nearby paths between
two generators of `S` have translates of a subsequence in one class that converge to a non-constant
disc. -/
theorem exists_tendsto_translate (hord : HasDomainOrder D S) {x y : D.Generator} (hx : x ∈ S)
    {i : ℕ → ι} (hi : Tendsto i atTop l) {φ : ℕ → Cls D.lower D.upper x y} {μ : ℕ → ℤ}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) (μ n)) (hμ1 : ∀ n, μ n ≤ 1)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i n)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n)) (hne : ∀ n, ∃ z z', u n z ≠ u n z') :
    ∃ (σ : ℕ → ℕ) (ψ : Cls D.lower D.upper x y)
      (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      (∀ n, φ (σ n) = ψ) ∧ v₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ ∧ (∃ z z', v₀ z ≠ v₀ z') ∧
      (∀ n, IsTranslate (u (σ n)) (v n)) ∧ Tendsto v atTop (𝓝 v₀) := by
  obtain ⟨m, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  have hfin := hord.finite_exponent A hw hx (hS x hx y ⟨φ 0⟩) 1
  have hmem : ∀ᶠ n in atTop, exponent D.lower D.upper w (φ n) ∈ {k | ∃ (φ : Cls D.lower D.upper x y)
      (μ : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧ μ ≤ 1 ∧
      (∀ j a, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w j) φ a → 0 ≤ a) ∧
      exponent D.lower D.upper w φ = k} := by
    filter_upwards [hi.eventually (H.eventually_nonneg_domain hF hWV)] with n hn
    obtain ⟨f, hf, hf0⟩ := hn x y _ _ (hu n)
    exact ⟨φ n, μ n, hμ n, hμ1 n, fun j a ha => (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j), rfl⟩
  obtain ⟨k, hk'⟩ : ∃ k, ∃ᶠ n in atTop, exponent D.lower D.upper w (φ n) = k := by
    by_contra! hcon
    obtain ⟨n, hn, hn'⟩ := (hmem.and (hfin.eventually_all.2 fun k _ => hcon k)).exists
    exact hn' _ hn rfl
  obtain ⟨ρ, hρ, hρk⟩ := extraction_of_frequently_atTop hk'
  obtain ⟨σ, ψ, v, v₀, hσ, h⟩ := H.exists_tendsto_translate_of_exponent hF hWV hJ₀ hk hp hp' hS hreg
    hw hx (hi.comp hρ.tendsto_atTop) (fun n => hμ (ρ n)) (fun n => hμ1 _) hρk (fun n => hu (ρ n))
    fun n => hne _
  exact ⟨ρ ∘ σ, ψ, v, v₀, hρ.comp hσ, h⟩

end FurtherTheory.FloerNaturality.IsNearbyPaths
