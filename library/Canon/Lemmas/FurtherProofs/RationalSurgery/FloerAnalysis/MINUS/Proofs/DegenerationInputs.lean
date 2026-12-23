/-
Finiteness and even pairs for the degeneration parity at a regular path.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Degeneration.ChainIndex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.SquareZeroPath

/-!
# The inputs of the degeneration parity

Let a diagram with one basepoint, possibly inadmissible and without gradings, have a regular path,
and let the points `w` be the marked points of the data.  An exponent at `w` fixes the domain of a
class, hence its index and energy.  When bubbles take a positive multiple of the surface from the
domain, discs of a fixed domain and index at most one do not bubble, and discs of index two only
when their class covers the surface once from a generator to itself.  So the inputs of the parity
hold.

## Main results

* `FloerAnalysis.AnalyticData.hasChainSubseq_of_domain`: compactness for one domain.
* `FloerAnalysis.AnalyticData.squareInputs_of_isMinusRegular`: the inputs.
-/

open Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticData

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J : ℝ → ∀ q : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J) (hk : D.k = 1)
  (hbub : ∀ {N : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)},
    IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e →
    ∀ {x y : D.Generator}
      {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
      {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      (∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 (φ n)) →
      (∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ r,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ n) r ↔
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) r) →
      ∀ {B : ℝ}, (∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B) →
      ∀ {P : ℕ → ℝ × ℝ}, (∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
        atTop atTop →
      ∃ (l : ℕ) (p : Fin (l + 1) → D.Generator)
        (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i.castSucc).1 (p i.succ).1) (K : ℤ), p 0 = x ∧ p (Fin.last l) = y ∧
        (∀ i, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
          ∃ z z', v i z ≠ v i z') ∧ 1 ≤ K ∧
        ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ r : Fin l → ℤ,
          (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (ψ i) (r i)) ∧
            IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) (∑ i, r i + K))

include hp hp' hJ hreg in
/-- A non-constant disc at a regular path has index at least one. -/
theorem one_le_index_of_isMinusRegular (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', v z ≠ v z') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ :=
  fun _ hv hne _ hμ => GLUA.one_le_index_of_transversality
    (moduli_of_isMinusRegular hp hp' (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)) hJ
      hreg) x.2 y.2 hv hne hμ

include hp hp' hJ hreg hk hbub in
/-- **Compactness for one domain.**  Discs of one domain and index `μ` with bounded Dirichlet
integrals have a chain subsequence if `μ ≤ 1`, or if `μ = 2` and they do not cover the surface
once from a generator to itself. -/
theorem hasChainSubseq_of_domain {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    {μ : ℤ} (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) μ)
    (hdom : ∀ n m, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ r,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ n) r ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ m) r)
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    (hlow : μ ≤ 1 ∨ μ = 2 ∧ ¬ (x = y ∧ ∀ n, Degeneration.IsFull D.lower D.upper (φ n))) :
    HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J u := by
  refine (A.hasChainSubseq_or_exists_gradient_tendsto hJ T (fun n => (hu n).2.1)
    (fun n => (hu n).2.2.2)
    (fun n => (holomorphicDisk_isSmooth_and_decays_proved D A J hJ x y (φ n) (u n) (hu n)).1)
    hB).resolve_right ?_
  rintro ⟨σ, P, -, hP, hbig⟩
  obtain ⟨l, q, v, ψ, K, hp0, hp1, hv, hK, hdq⟩ :=
    hbub T (fun n => hu (σ n)) (fun n => hdom (σ n) (σ 0)) (fun n => hB (σ n)) hP hbig
  choose ν hν _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ i)
  have hone : ∀ i, 1 ≤ ν i := fun i =>
    A.one_le_index_of_isMinusRegular hp hp' hJ hreg _ _ _ (v i) (hv i).1 (hv i).2 _ (hν i)
  have hlen : (l : ℤ) ≤ ∑ i, ν i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hone i
  have he := D.index_eq_sum_add_of_chain (hμ (σ 0)) hp0 hp1 hν hdq
  rw [hk, Nat.cast_one, mul_one] at he
  rcases hlow with h | ⟨h, hne⟩
  · omega
  · obtain rfl : l = 0 := by omega
    refine hne ⟨hp0.symm.trans hp1, fun n r hr => (hdom n (σ 0) r hr 1).2 ?_⟩
    obtain ⟨s, -, hs⟩ := hdq r hr
    have hK1 : K = 1 := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at he
      omega
    simpa [hK1] using hs

variable {l : ℕ} {w : Fin l → D.Surface} (hw : range w = A.marked)

include hw in
omit [Fact (1 ≤ p)] in
/-- The marked points lie off the circles. -/
theorem mem_offCurves_of_range_eq (i : Fin l) :
    w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  obtain ⟨J₀, ⟨-, hoff, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  intro h
  exact Set.disjoint_left.1 hoff (hw ▸ mem_range_self i) (by rwa [iUnion_union_distrib])

include hw in
omit [Fact (1 ≤ p)] in
/-- The multiplicities at the marked points fix those at all points off the circles. -/
theorem multiplicity_congr {x y : D.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (h : ∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ' r)
    {q : D.Surface} (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (r : ℤ) :
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ r ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ' r := by
  have ha : ∀ k, IsClosed ((range ∘ D.lower) k) := fun k =>
    (isCompact_range (D.isCurveFamily_lower.continuous k)).isClosed
  have hb : ∀ k, IsClosed ((range ∘ D.upper) k) := fun k =>
    (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  have hq' : q ∉ ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
    rwa [offCurves_eq] at hq
  obtain ⟨z, hz, hzc⟩ := A.meetsEveryRegion q hq'
  obtain ⟨i, rfl⟩ : z ∈ range w := hw.symm ▸ hz
  rw [← offCurves_eq] at hzc
  have e : f q = f' q := by
    have hwi := A.mem_offCurves_of_range_eq hw i
    rw [← hf.eq_of_mem_connectedComponentIn ha hb hq hzc,
      ← hf'.eq_of_mem_connectedComponentIn ha hb hq hzc]
    exact (hf' _ hwi _).1 ((h i _).1 ((hf _ hwi _).2 rfl))
  rw [hf q hq, hf' q hq, e]

include hw in
omit [Fact (1 ≤ p)] in
/-- Classes of one exponent that are non-negative at the marked points have one domain. -/
theorem multiplicity_congr_of_exponent {x y : D.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (h : ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n)
    (h' : ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ' n → 0 ≤ n)
    (he : Degeneration.exponent D.lower D.upper w φ = Degeneration.exponent D.lower D.upper w φ') :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ r,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ r ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ' r := by
  intro q hq r
  have hoff := A.mem_offCurves_of_range_eq hw
  refine A.multiplicity_congr hw (fun i s => ?_) hq r
  obtain ⟨n, hn, hu⟩ := Degeneration.existsUnique_mult φ (hoff i)
  obtain ⟨n', hn', hu'⟩ := Degeneration.existsUnique_mult φ' (hoff i)
  have h1 := h i n hn
  have h2 := h' i n' hn'
  have e1 := Degeneration.exponent_apply hoff hn
  have e2 := Degeneration.exponent_apply hoff hn'
  have : n = n' := by
    have := DFunLike.congr_fun he i
    omega
  exact ⟨fun hs => (hu s hs).trans this ▸ hn', fun hs => ((hu' s hs).trans this.symm) ▸ hn⟩

include hp hp' hJ hreg hk hbub hw in
/-- **The inputs of the degeneration parity at a regular path.** -/
theorem squareInputs_of_isMinusRegular :
    Degeneration.SquareInputs D.lower D.upper w J := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have hindex : TR.HasDiscIndex A p := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  have hTR := moduli_of_isMinusRegular hp hp' hindex hJ hreg
  have hoff := A.mem_offCurves_of_range_eq hw
  have hpos : ∀ (x y : Degeneration.Gen D.lower D.upper) (φ : Degeneration.Cls D.lower D.upper x y),
      (Degeneration.Orbits D.lower D.upper J φ).Nonempty → ∀ i n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n := by
    rintro x y φ ⟨-, u, hu, rfl⟩ i n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (hoff i) hn
  -- one exponent is one domain
  have hsame : ∀ {x y : D.Generator}
      (φ φ' : Degeneration.Cls D.lower D.upper x y),
      (Degeneration.Orbits D.lower D.upper J φ).Nonempty →
      (Degeneration.Orbits D.lower D.upper J φ').Nonempty →
      Degeneration.exponent D.lower D.upper w φ = Degeneration.exponent D.lower D.upper w φ' →
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ r,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ r ↔
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ' r :=
    fun φ φ' hne hne' he =>
      A.multiplicity_congr_of_exponent hw (hpos _ _ φ hne) (hpos _ _ φ' hne') he
  suffices hfin : ∀ (x y : D.Generator) (k : Fin l →₀ ℕ),
      Finite {t : Degeneration.Disc D.lower D.upper J x y //
        Degeneration.exponent D.lower D.upper w t.1.1 = k} by
    refine ⟨hoff, hfin, hpos, fun x z χ h2 hχ => ?_⟩
    -- the pairs over a class that is no full loop bound a one-manifold
    obtain ⟨N, e, T⟩ := A.exists_isStripTarget
    have : Finite D.Generator := D.finite_generator
    set k := Degeneration.exponent D.lower D.upper w χ
    have : Finite (MinusDifferential.BrokenPair D J χ) := by
      classical
      let f : MinusDifferential.BrokenPair D J χ →
          Σ y : D.Generator, Σ q : ↥(Finset.HasAntidiagonal.antidiagonal k),
            {t : Degeneration.Disc D.lower D.upper J x y //
              Degeneration.exponent D.lower D.upper w t.1.1 = q.1.1} ×
            {t : Degeneration.Disc D.lower D.upper J y z //
              Degeneration.exponent D.lower D.upper w t.1.1 = q.1.2} := fun t =>
        ⟨t.1, ⟨(Degeneration.exponent D.lower D.upper w t.2.1.1,
          Degeneration.exponent D.lower D.upper w t.2.2.1.1),
          Finset.HasAntidiagonal.mem_antidiagonal.2
            ((Degeneration.exponent_juxtapose hoff (hpos x t.1 t.2.1.1 ⟨_, t.2.2.2.1.2⟩)
              (hpos t.1 z t.2.2.1.1 ⟨_, t.2.2.2.2.2⟩)).symm.trans
                (congrArg (Degeneration.exponent D.lower D.upper w) t.2.2.1.2.2))⟩,
          ⟨⟨t.2.1, t.2.2.2.1⟩, rfl⟩, ⟨⟨⟨t.2.2.1.1, t.2.2.1.2.1⟩, t.2.2.2.2⟩, rfl⟩⟩
      have := fun y k => hfin x y k
      have := fun y k => hfin y z k
      refine Finite.of_injective f ?_
      rintro ⟨y, φ₁, ⟨φ₂, h₂⟩, O₁, O₂⟩ ⟨y', φ₁', ⟨φ₂', h₂'⟩, O₁', O₂'⟩ h
      have h' := congrArg (fun s => (⟨s.1, s.2.2.1.1, s.2.2.2.1⟩ : Σ y : D.Generator,
        Degeneration.Disc D.lower D.upper J x y × Degeneration.Disc D.lower D.upper J y z)) h
      dsimp only [f] at h'
      clear h
      cases h'
      rfl
    have hnc : ∀ {a b : D.Generator} {ψ : Degeneration.Cls D.lower D.upper a b} {μ : ℤ},
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
        ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J _ _ a.1 b.1 ψ,
          TR.IsRegularDisc p J (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1 v := by
      intro a b ψ μ hμ h0 v hv
      obtain ⟨hd, hc⟩ := TR.mem_moduliSpace_iff_isDisc (J := ⟨J, hJ⟩).1 hv
      exact A.isRegularDisc_of_isMinusRegular hJ hreg hd
        (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
          a.2 hμ h0 hd.1 hc)
    refine MinusDifferential.natCard_brokenPair_eq_zero_of_finite
      (fun _ hq _ hr ψ => A.one_le_index_of_isMinusRegular hp hp' hJ hreg ⟨_, hq⟩ ⟨_, hr⟩ ψ)
      T.isClosedEmbedding.isEmbedding h2 (fun u => ?_)
      (GLUB.exists_chart_of_index_two hp hp' hindex (TR.hasSmoothDiscs A x z ⟨J, hJ⟩) h2
        (hnc h2 two_ne_zero)) fun y φ₁ φ₂ h₁ h₂ hj u₁ hu₁ u₂ hu₂ => ?_
    · obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x z χ
      exact A.hasChainSubseq_of_domain hp hp' hJ hreg hk hbub T (fun n => (u n).2)
        (fun _ => h2) (fun _ _ _ _ _ => Iff.rfl) (fun n => hB _ (u n).2)
        (Or.inr ⟨rfl, fun hh => hχ ⟨hh.1, hh.2 0⟩⟩)
    · exact hj ▸ GLUA.isGluable_of_isRegularDisc A (J := ⟨J, hJ⟩) hp hp' hindex
        (fun a b => TR.hasSmoothDiscs A a b ⟨J, hJ⟩) T.isClosedEmbedding.isEmbedding h₁ h₂ rfl
        hu₁ hu₂ (hnc h₁ one_ne_zero _ hu₁) (hnc h₂ one_ne_zero _ hu₂)
  intro x y k
  -- one exponent has finitely many classes with discs, each with finitely many
  · obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :=
      CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
        (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
        D.isCurveFamily_upper
    obtain ⟨N, e, T⟩ := A.exists_isStripTarget
    obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
      (M := SymmetricProductSpace D.Surface D.d)
    obtain ⟨C, hC⟩ := exists_energy_le_mul_marked A.toNearlySymmetricData G hJ
    let Q : Degeneration.Cls D.lower D.upper x y → Prop := fun φ =>
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        Degeneration.exponent D.lower D.upper w φ = k
    have hS : {φ | Q φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite := by
      refine (finite_classes_of_bounded_multiplicity A.toNearlySymmetricData Q G T.contMDiff
        ⟨C, fun φ _ u hu K hK =>
          hC x.1 y.1 φ u hu (energy_ne_top_of_mem_moduliSpace G A hJ hu) K hK⟩ (fun B => ?_)
        (∑ i, k i)).subset fun φ hφ => ⟨hφ.1, hφ.2, fun q hq n hn => ?_⟩
      · by_contra hinf
        set f := Set.Infinite.natEmbedding _ hinf
        choose hQ u hu hB using fun n => (f n).2
        obtain ⟨σ, hσ, Φ, hΦ⟩ := (A.hasChainSubseq_of_domain hp hp' hJ hreg hk hbub T hu
          (fun n => (hQ n).1) (fun n m => hsame _ _ ⟨_, u n, hu n, rfl⟩ ⟨_, u m, hu m, rfl⟩
            ((hQ n).2.trans (hQ m).2.symm)) (B := (B : ℝ))
          (fun n => (hB n).trans (ENNReal.ofReal_coe_nnreal).ge) (Or.inl le_rfl)
          ).exists_subseq_class_eq P T.isClosedEmbedding.isEmbedding hu
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hΦ
        exact (hσ K.lt_succ_self).ne
          (f.injective (Subtype.ext ((hK K le_rfl).trans (hK (K + 1) K.le_succ).symm)))
      · obtain ⟨i, rfl⟩ : q ∈ range w := hw.symm ▸ hq
        have h0 := hpos x y φ hφ.2 i n hn
        have hk' : k i = n.toNat := by
          rw [← hφ.1.2]
          exact Degeneration.exponent_apply hoff hn
        have := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
        omega
    have := hS.to_subtype
    have (φ : {φ | Q φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}) :
        Finite ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ.1) := by
      refine (CPT.finite_unparametrizedModuli_of_seq_compact φ.2.1.1 (hTR x y φ.1)
        fun u hu => ?_).to_subtype
      obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x y φ.1
      exact (A.hasChainSubseq_of_domain hp hp' hJ hreg hk hbub T hu (fun _ => φ.2.1.1)
        (fun _ _ _ _ _ => Iff.rfl) (fun n => hB _ (hu n)) (Or.inl le_rfl)).exists_tendsto_translate
          D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
          (w := fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0) φ.2.1.1
          (fun _ _ _ _ _ i => i.elim0)
          (fun a ha b hb ψ _ => A.one_le_index_of_isMinusRegular hp hp' hJ hreg ⟨a, ha⟩ ⟨b, hb⟩ ψ)
          T.isClosedEmbedding.isEmbedding hu
    refine Finite.of_injective (β := Σ φ : {φ | Q φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty},
        ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ.1))
      (fun t => ⟨⟨t.1.1.1, ⟨t.1.1.2, t.2⟩, t.1.2.1, t.1.2.2⟩, t.1.2⟩) ?_
    rintro ⟨⟨⟨φ, h⟩, O⟩, ht⟩ ⟨⟨⟨φ', h'⟩, O'⟩, ht'⟩ he
    cases he
    rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticData
