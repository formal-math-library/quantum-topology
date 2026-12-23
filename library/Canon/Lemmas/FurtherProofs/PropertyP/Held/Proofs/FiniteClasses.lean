/-
Regular solutions with insertions between held ends are finitely many.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Isolated
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldSequence

/-!
# Finitely many solutions with insertions

On the product of the line with a closed three-manifold let both ends be held.  If all solutions of
the equation of anti-self-duality with insertions are regular, then they are finitely many, modulo
gauge transformations: a sequence of solutions has a limit, and the limit is isolated.

## Main result

* `FurtherProofs.PropertyP.IsHeldEnd.exists_finite_list`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o o' : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {f' : OrientedFrame o'} [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Fintype G] [MulAction G N] {q : G → ℍ[ℝ]}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {τ σ : M → ℝ}
  {R R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j j' : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q} {S' : SliceTerm f'.isFrame q}
  {ρ ρ' : ℝ → ℝ} {A₀ : Fin 4 → M → ℍ[ℝ]} {γ γ' : Form N} {c d δ : ℝ}
  {ι K Φ : Type*} [Fintype ι] [Fintype K] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι K Φ} [ConnectedSpace N]
  (h : IsProductPart G f.toFun e univ τ R j)
  (hE : IsHeldEnd P R j S ρ A₀ γ c) (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
  (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
  (ht'' : IsTwist f'.toFun q) (hd : 0 < d) (hl : HasFlatLevels f q d) (hl' : HasFlatLevels f' q d)
  (hc : HasCommutingHarmonicForms f q) (hc' : HasCommutingHarmonicForms f' q)
  (hγ : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0)
  (hγ' : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f'.toFun γ' g i y = 0) → g = 0)
  (hA₀ : IsConnection I q A₀) (hA₀b : ∃ b : ℝ, ∀ i x, ‖A₀ i x‖ ≤ b)
  (hi : Integrable (energyDensity he A₀) (frameVolume e)) (hcd : charge he A₀ ≤ d)
  (hcG : charge he A₀ < Nat.card G) (hC : C.IsAdmissible P)
  (hL : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0})
  (hR : ∀ i, ∀ x ∈ C.region i, |τ x| < c - 3)
  (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
  (hno : ∀ X, IsConnection I q X → ((∀ t, IsConstantAt R j X γ t) ∨
    ∀ t, IsConstantAt R' j' X γ' t) → ∀ x, (∀ i, x i ∈ C.domain i) → C.value q X x ≠ 0)
include h hE h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ' hA₀ hA₀b hi hcd hcG hC hL hR hrun hno

/-- **Regular solutions with insertions are finitely many**, modulo gauge transformations. -/
theorem IsHeldEnd.exists_finite_list {K₀ : ℝ≥0} {hK₀ : IsEmbedded he q K₀}
    {hdense : DenseRange (smoothJet (twistForm q) imaginaryForms he)} {hσ : IsExhaustion e σ}
    (hσT : HasTranslations e σ) {hσG : ∀ (g : G) (x : M), σ (g • x) = σ x} {hδ : 0 ≤ δ}
    {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ) {S₀ : ℝ≥0} (hS₀ : IsSobolevPiece I e univ S₀)
    (hreg : ∀ z ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀, ∃ B,
      IsGaugeEquivalent e q z.1 B ∧
        IsRegularWithWeight ht hK₀ hdense hσ hσG hδ P C A₀ B z.2) :
    ∃ (n : ℕ) (A : Fin n → Fin 4 → M → ℍ[ℝ]) (x : Fin n → ι → M),
      (∀ k, IsRegularWithWeight ht hK₀ hdense hσ hσG hδ P C A₀ (A k) (x k)) ∧
      (∀ k l, IsGaugeEquivalent e q (A k) (A l) → x k = x l → k = l) ∧
      ∀ w ∈ insertionsNear he (0 : Perturbation (I := I) e q) C A₀,
        ∃ k, IsGaugeEquivalent e q w.1 (A k) ∧ w.2 = x k := by
  let Z := insertionsNear he (0 : Perturbation (I := I) e q) C A₀
  let s : Setoid Z := insertionSetoid he 0 C A₀
  choose B hB hBr using fun z : Z => hreg z z.2
  have hfin : Finite (Quotient s) := by
    refine not_infinite_iff_finite.1 fun hinf => ?_
    let φ := Infinite.natEmbedding (Quotient s)
    let z (n : ℕ) : Z := (φ n).out
    obtain ⟨w, hw, hlim, -, hclose⟩ := hE.exists_limit h h' hE' ht ht' ht'' hd hl hl' hc hc' hγ hγ'
      hA₀ hA₀b hi hcd hcG hC.zero hL hR hno (l := hyperfilter ℕ) (κ := fun _ => 0)
      (fun _ => le_rfl) tendsto_const_nhds (A := fun n => (z n).1.1)
      (fun n => ⟨(z n).2.1.1.congr (zero_smul ℝ (P.toFun _)), (z n).2.1.2⟩)
      (x := fun n => (z n).1.2)
      (fun n i => ⟨(z n).2.2.1 i, congrArg Prod.snd (congrFun (z n).2.2.2 i)⟩)
      (tendsto_const_nhds.congr fun n => (z n).2.2.2.symm)
    obtain ⟨r, hr, H⟩ := (hBr ⟨w, hw⟩).exists_isGaugeEquivalent (by simp) hσT hS₀ hχ hA₀b hC hrun
    obtain ⟨u, hu, huB⟩ := hB ⟨w, hw⟩
    have key : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        IsGaugeEquivalent e q (z n).1.1 (B ⟨w, hw⟩) ∧ (z n).1.2 = w.2 := by
      filter_upwards [(tendsto_pi_nhds.2 hlim).eventually H, hclose r (ENNReal.coe_pos.2 hr)]
        with n hn ⟨g, hg, L, hgw⟩
      have h2 := hgw.gaugeTransform hu.2.1
      rw [huB, ← gaugeTransform_mul (hg.1.mdifferentiable (by simp))
        (hu.1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup hg)] at h2
      obtain ⟨h3, h4⟩ := hn (B (z n)) _ (hBr (z n)) ((hB (z n)).symm.trans
        ⟨g * u, mul_mem hg hu, rfl⟩) (h2.eLpNorm_le 2 (by simp)) (h2.eLpNorm_le 4 (by simp))
      exact ⟨(hB _).trans h3, h4⟩
    obtain ⟨m, hm⟩ := key.exists
    obtain ⟨n, hn, hmn⟩ := (key.and ((eventually_cofinite_ne m).filter_mono
      hyperfilter_le_cofinite)).exists
    exact hmn (φ.injective (Quotient.out_equiv_out.1 ⟨hn.1.trans hm.1.symm, hn.2.trans hm.2.symm⟩))
  obtain ⟨n, ⟨φ⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  refine ⟨n, fun k => B (φ.symm k).out, fun k => (φ.symm k).out.1.2, fun k => hBr _,
    fun k l hkl hx => φ.symm.injective (Quotient.out_equiv_out.1
      ⟨((hB _).trans hkl).trans (hB _).symm, hx⟩), fun w hw => ⟨φ (Quotient.mk s ⟨w, hw⟩), ?_⟩⟩
  have h1 : IsGaugeEquivalent e q _ w.1 ∧ _ = w.2 := Quotient.mk_out (s := s) ⟨w, hw⟩
  simp only [Equiv.symm_apply_apply]
  exact ⟨h1.1.symm.trans (hB _), h1.2.symm⟩

end FurtherProofs.PropertyP
