/-
The square of the minus differential at a path all whose non-constant discs are regular.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.GLUA.PairGluable
import Canon.Lemmas.FloerAnalysis.GLUB.DiagramOrbitChart
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain
import Canon.Lemmas.FloerAnalysis.MINUS.SquareZero
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.Proofs.Finiteness
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.Proofs.RegularCounts

/-!
# The minus differential at a regular path

On a diagram with one basepoint whose periodic domains vanish and with a grading `μ - 2 n_w`, at a
path all whose non-constant discs are regular the discs of index one are finitely many, the discs
of index two between different generators have chain subsequences, their orbit spaces have charts
on the line and the pairs of discs of index one can be glued.  So the square of the minus
differential vanishes when the degeneration parity of every generator vanishes: a class of index
two from a generator to itself covers the surface once.

## Main results

* `FloerAnalysis.AnalyticData.finite_indexOneDiscs_of_sum`,
  `FloerAnalysis.AnalyticData.finite_indexOneDiscs_of_isMinusRegular`: finitely many discs, with
  any number of basepoints and with one.
* `FloerAnalysis.AnalyticData.natCard_loopPairs_eq_zero`: the pairs over the loops, from the parity.
* `FloerAnalysis.AnalyticData.minusDifferential_comp_self_eq_zero`: the square is zero.
* `FloerAnalysis.DoublyPointed.differential_comp_self_eq_zero`: for a doubly pointed diagram.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticData

open _root_.FloerAnalysis _root_.FloerAnalysis.AnalyticData
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞}
  [Fact (1 ≤ p)]
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
  (hreg : D.IsMinusRegular p J) {M : D.Generator → ℤ}

include hreg in
/-- The discs of a path regular for the minus complex are regular as discs of the path space. -/
theorem isRegularDisc_of_isMinusRegular {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : TR.IsDisc A ⟨J, hJ⟩ x y u) (hne : ∃ c c', u c ≠ u c') :
    TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  obtain ⟨c, c', hc⟩ := hne
  refine hreg x y (Quot.mk _ ⟨u, hu.1⟩) u ⟨hJ.1, hu.1, rfl, hu.2⟩ ?_
  by_contra h
  push Not at h
  exact hc ((h c).trans (h c').symm)

include hp hp' hJ hreg in
/-- **Finitely many discs of index one** between any two generators of an admissible
diagram with a grading `μ - 2 ∑ n_w`, at a regular path. -/
theorem finite_indexOneDiscs_of_sum (hadm : D.IsAdmissible)
    (hM : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
          M x - M y = maslovDifference μ nw) (x y : D.Generator) :
    Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J x.1 y.1) := by
  have hindex : TR.HasDiscIndex A p := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  have hTR := moduli_of_isMinusRegular hp hp' hindex hJ hreg
  set S : Set (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :=
    {φ | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}
  have hS : S.Finite := Set.Finite.subset
    ((A.finite_classes_of_sum hJ hTR hM hadm x).preimage
      (f := fun φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 =>
        (⟨y, φ⟩ : Σ a : D.Generator, WhitneyClass _ _ x.1 a.1))
      fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    fun φ h => h
  have := hS.to_subtype
  have (φ : S) : Finite ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ.1) :=
    (A.finite_unparametrizedModuli_of_sum hJ hTR hM φ.2.1).to_subtype
  refine Finite.of_injective (β := Σ φ : S, ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ.1))
    (fun q => ⟨⟨q.1.1, q.1.2, q.2.1, q.2.2⟩, q.2⟩) ?_
  rintro ⟨⟨φ, h⟩, O⟩ ⟨⟨φ', h'⟩, O'⟩ he
  cases he
  rfl

variable [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
        μ - 2 * n = M x - M y)
  (hnull : ∀ f : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
    (Manifold3.circleSet D.upper) (range D.w) f →
      ∀ p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, f p = 0)

include hp hp' hJ hreg hM hnull in
/-- **Finitely many discs of index one** between any two generators at a regular path. -/
theorem finite_indexOneDiscs_of_isMinusRegular (x y : D.Generator) :
    Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J x.1 y.1) :=
  A.finite_indexOneDiscs_of_sum hp hp' hJ hreg (fun f hf _ q hq => hnull f hf q hq.2)
    (maslovDifference_of_subsingleton i₀ hM) x y

include hM hnull in
omit A [Fact (1 ≤ p)] in
/-- The pairs over the loops of index two of a generator are those that cover the surface once, so
a vanishing parity makes them even in number. -/
theorem natCard_loopPairs_eq_zero (x : D.Generator)
    (hc : Degeneration.parity D.lower D.upper J x = 0) (k : Fin 1 →₀ ℕ) :
    (Nat.card (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 x.1 //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 ∧
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper)
          ((fun _ : Fin 1 => D.w i₀) i) φ (k i)},
      MinusDifferential.BrokenPair D J φ.1) : ZMod 2) = 0 := by
  by_cases hk : k 0 = 1
  swap
  · have : IsEmpty {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 //
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 ∧
          ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper)
            ((fun _ : Fin 1 => D.w i₀) i) φ (k i)} := by
      refine ⟨fun φ => hk ?_⟩
      have := hM x x φ.1 2 _ φ.2.1 (φ.2.2 0)
      omega
    simp
  have hk1 : ∀ i, k i = 1 := fun i => by rw [Subsingleton.elim i 0, hk]
  -- a loop of index two covers the surface once
  have hfull : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ (1 : ℤ) →
        Degeneration.IsFull D.lower D.upper φ := fun φ hφ q hq => by
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have h1 : ∀ m, f (D.w m) = 1 := fun m => by
      rw [Subsingleton.elim m i₀]
      exact ((hf _ (D.w_notMem i₀) _).1 hφ).symm
    have := hnull _ (D.isPeriodicDomain_sub_const hf h1) q hq
    exact (hf q hq 1).2 (by omega)
  refine Eq.trans (congrArg Nat.cast (Nat.card_congr ?_)) hc
  exact
    { toFun := fun t => ⟨⟨t.1.1, hfull t.1.1 (by simpa [hk1] using t.1.2.2 0)⟩, t.2⟩
      invFun := fun s => ⟨⟨s.1.1, s.2.2.2.1.2.2 ▸ (isMaslovIndex_juxtapose D.isCurveFamily_lower
          D.isCurveFamily_upper D.crosses x.2 s.2.1.2 x.2 s.2.2.1.2 s.2.2.2.1.2.1 2).2 rfl,
        fun i => by simpa [hk1] using s.1.2 (D.w i₀) (D.w_notMem i₀)⟩, s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

include hp hp' hJ hreg hM hnull in
/-- **The square of the minus differential at a regular path is zero**, when the degeneration
parities of the generators vanish. -/
theorem minusDifferential_comp_self_eq_zero
    (hparity : ∀ x : D.Generator, Degeneration.parity D.lower D.upper J x = 0) :
    minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J ∘ₗ
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J = 0 := by
  have hindex : TR.HasDiscIndex A p := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  have hTR := moduli_of_isMinusRegular hp hp' hindex hJ hreg
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  have hnc : ∀ {a b : D.Generator}
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a.1 b.1} {μ : ℤ},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ a.1 b.1 ψ,
        TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 v := by
    intro a b ψ μ hμ h0 v hv
    obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc (J := ⟨J, hJ⟩).1 hv
    exact A.isRegularDisc_of_isMinusRegular hJ hreg hd
      (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses a.2 hμ
        h0 hd.1 hc)
  refine MinusDifferential.comp_self_eq_zero_of_ends A.toNearlySymmetricData hJ
    (fun _ => D.w_notMem i₀) (A.finite_indexOneDiscs_of_isMinusRegular hp hp' hJ hreg i₀
      hM hnull)
    (fun _ hq _ hr _ _ hu hne _ hμ => GLUA.one_le_index_of_transversality hTR hq hr hu hne hμ)
    T.isClosedEmbedding.isEmbedding (fun x z φ hne h2 u => ?_) (fun x z φ _ h2 => ?_)
    (fun x y z φ₁ φ₂ _ h₁ h₂ u₁ hu₁ u₂ hu₂ => ?_)
    fun x k => natCard_loopPairs_eq_zero i₀ hM hnull x (hparity x) k
  · obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x z φ
    exact A.hasChainSubseq_of_index hJ T i₀ hM
      (fun a b _ _ hv hc _ hν => GLUA.one_le_index_of_transversality hTR a.2 b.2 hv hc hν)
      (fun n => (u n).2) (fun _ => h2) (fun n => hB _ (u n).2) (Or.inr ⟨rfl, hne⟩)
  · exact GLUB.exists_chart_of_index_two hp hp' hindex (TR.hasSmoothDiscs A x z ⟨J, hJ⟩) h2
      (hnc h2 two_ne_zero)
  · exact GLUA.isGluable_of_isRegularDisc A (J := ⟨J, hJ⟩) hp hp' hindex
      (fun a b => TR.hasSmoothDiscs A a b ⟨J, hJ⟩) T.isClosedEmbedding.isEmbedding h₁ h₂ rfl
      hu₁ hu₂ (hnc h₁ one_ne_zero _ hu₁) (hnc h₂ one_ne_zero _ hu₂)

end FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticData

namespace FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **The square of the minus differential of a doubly pointed diagram is zero** at a path of the
data that is regular for the minus complex, when the degeneration parities of the generators
vanish. -/
theorem differential_comp_self_eq_zero (P : DoublyPointed) (A : AnalyticData P.D) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {J : P.Path} (hJ : A.IsPath J)
    (hreg : P.D.IsMinusRegular p J) {M : P.D.Generator → ℤ}
    (hM : ∀ (x y : P.D.Generator)
      (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ →
        IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.D.w P.m) φ n →
          μ - 2 * n = M x - M y)
    (hnull : ∀ f : P.D.Surface → ℤ, Manifold3.IsPeriodicDomain univ
      (Manifold3.circleSet P.D.lower) (Manifold3.circleSet P.D.upper) (range P.D.w) f →
        ∀ q ∉ Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper, f q = 0)
    (hparity : ∀ x : P.D.Generator, Degeneration.parity P.D.lower P.D.upper J x = 0) :
    P.differential J ∘ₗ P.differential J = 0 := by
  have : Subsingleton (Fin P.D.k) := by rw [P.k_eq_one]; infer_instance
  exact A.minusDifferential_comp_self_eq_zero hp hp' hJ hreg P.m hM hnull hparity

end FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed
