/-
The counts of the minus complex are finite.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.EndsInputs
import Canon.Lemmas.FloerAnalysis.HAT.FiniteClasses
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.IndexBound

/-!
# Finiteness of the counts of the minus complex

On a diagram with a grading `μ - 2 ∑ n_w` and a path with transversality, every class of index
one has finitely many discs up to translation: its discs have no unbounded gradient, so they
break, and a chain of index one has one member.  In an admissible diagram finitely many of these
classes carry discs, and there are finitely many generators.

## Main results

* `FloerAnalysis.AnalyticData.finite_unparametrizedModuli_of_sum`,
  `FloerAnalysis.AnalyticData.finite_unparametrizedModuli_of_grading`: finitely many orbits.
* `FloerAnalysis.AnalyticData.finite_classes_of_sum`,
  `FloerAnalysis.AnalyticData.finite_classes_of_grading`: finitely many classes at a generator.
-/

open Set Filter Metric MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace AnalyticData

open _root_.FloerAnalysis.AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D)
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  (hJ : A.IsPath J)
  (hTR : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∃ μ : ℤ, (∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = μ) ∧
      let M := {u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ | ∃ z z' : closedBall (0 : ℂ) 1, u z ≠ u z'}
      (μ ≤ 0 → M = ∅) ∧
      (∀ n : ℕ, μ = n → T2Space M ∧ SecondCountableTopology M ∧
        Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)) ∧
      (∀ τ : ℝ, ∀ u ∈ M, FloerAnalysis.translate τ u = u → τ = 0) ∧
      ∃ h : ∀ τ : ℝ, ∀ u ∈ M, FloerAnalysis.translate τ u ∈ M,
        IsProperMap fun p : ℝ × M => ((⟨FloerAnalysis.translate p.1 p.2, h p.1 p.2 p.2.2⟩ : M),
            p.2))
  {M : D.Generator → ℤ}

section Sum

variable
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
        M x - M y = maslovDifference μ nw)

include hJ hTR hM in
/-- **Finitely many orbits in index one.**  A class of index one, of any multiplicities at
the basepoints, has finitely many discs up to translation. -/
theorem finite_unparametrizedModuli_of_sum {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x y φ
  have h1 : ∀ p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q,
      ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        p q ψ, (∃ z z', v z ≠ v z') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ :=
    fun _ hp _ hq _ _ hv hne _ hν => GLUA.one_le_index_of_transversality hTR hp hq hv hne hν
  refine CPT.finite_unparametrizedModuli_of_seq_compact hμ (hTR x y φ) fun u hu => ?_
  exact (A.hasChainSubseq_of_index_sum hJ T (fun x y => h1 x.1 x.2 y.1 y.2) hu (fun _ => hμ)
    (fun n => hB _ (hu n)) hM (Or.inl le_rfl)).exists_tendsto_translate D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses (w := fun i : Fin 0 => i.elim0) (fun i => i.elim0)
      (fun i => i.elim0) hμ (fun _ _ _ _ _ i => i.elim0) (fun p hp q hq ψ _ => h1 p hp q hq ψ)
      T.isClosedEmbedding.isEmbedding hu

include hJ hTR hM in
/-- **Finitely many classes of index one.**  In an admissible diagram finitely many classes of
index one at a generator carry discs: their multiplicities at the basepoints are non-negative and
have a fixed sum, and for given ones admissibility leaves finitely many domains. -/
theorem finite_classes_of_sum
    (hadm : D.IsAdmissible)
    (x : D.Generator) :
    {p : Σ y : D.Generator,
        WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) p.2 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 p.1.1 p.2).Nonempty}.Finite := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : Finite D.Generator := D.finite_generator
  suffices h : ∀ y : D.Generator,
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite by
    refine (finite_iUnion fun y => (h y).image (Sigma.mk y)).subset ?_
    rintro ⟨y, φ⟩ hφ
    exact mem_iUnion.2 ⟨y, mem_image_of_mem _ hφ⟩
  intro y
  obtain ⟨S⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := exists_energy_le_mul_marked A.toNearlySymmetricData G hJ
  -- finitely many tuples of multiplicities at the basepoints occur
  have hm : (Set.univ.pi fun _ : Fin D.k => Icc (0 : ℤ) (1 - (M x - M y))).Finite :=
    Finite.pi fun _ => finite_Icc _ _
  refine (hm.biUnion fun m _ => finite_classes_with_disc_of_eq A.toNearlySymmetricData hJ hadm
    (P := fun φ => IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (m i))
    (fun φ φ' hφ hφ' i n hn => by
      obtain ⟨f, hf⟩ := exists_isDomain φ
      rw [(hf _ (D.w_notMem i) n).1 hn, ← (hf _ (D.w_notMem i) _).1 (hφ.2 i)]
      exact hφ'.2 i)
    fun K => (finite_classes_of_bounded_multiplicity A.toNearlySymmetricData
      (fun φ => IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (m i))
      G T.contMDiff
      ⟨C, fun φ _ u hu K hK =>
        hC x.1 y.1 φ u hu (energy_ne_top_of_mem_moduliSpace G A hJ hu) K hK⟩
      (fun B => ?_) K).subset fun φ h => ⟨h.1, h.2⟩).subset ?_
  · by_contra hinf
    set f := Set.Infinite.natEmbedding _ hinf
    choose hp u hu hB using fun n => (f n).2
    obtain ⟨σ, hσ, Φ, hΦ⟩ := (A.hasChainSubseq_of_index_sum hJ T
      (fun _ _ _ _ hv hne _ hν => GLUA.one_le_index_of_transversality hTR (Subtype.prop _)
        (Subtype.prop _) hv hne hν) hu (fun n => (hp n).1) (B := (B : ℝ))
      (fun n => (hB n).trans (ENNReal.ofReal_coe_nnreal).ge) hM
      (Or.inl le_rfl)).exists_subseq_class_eq S T.isClosedEmbedding.isEmbedding hu
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hΦ
    exact (hσ K.lt_succ_self).ne
      (f.injective (Subtype.ext ((hK K le_rfl).trans (hK (K + 1) K.le_succ).symm)))
  rintro φ ⟨h1, hne⟩
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hw : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (f (D.w i)) :=
    fun i => (hf _ (D.w_notMem i) _).2 rfl
  have hnn : ∀ i, 0 ≤ f (D.w i) := fun i => by
    obtain ⟨-, u, hu, -⟩ := hne
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem i) (hw i)
  refine mem_biUnion (x := fun i => f (D.w i)) (fun i _ => ⟨hnn i, ?_⟩) ⟨⟨h1, hw⟩, hne⟩
  have htot := hM x y φ 1 _ h1 hw
  simp only [maslovDifference] at htot
  have hle := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  have hge : 0 ≤ ∑ j, f (D.w j) := Finset.sum_nonneg fun j _ => hnn j
  linarith

end Sum

section OneBasepoint

variable [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  (hM : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) φ n →
        μ - 2 * n = M x - M y)

include hJ hTR hM in
/-- **Finitely many orbits in index one.**  A class of index one, of any multiplicity at the
basepoint, has finitely many discs up to translation. -/
theorem finite_unparametrizedModuli_of_grading {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ).Finite :=
  A.finite_unparametrizedModuli_of_sum hJ hTR
    (maslovDifference_of_subsingleton i₀ hM) hμ

include hJ hTR hM in
/-- **Finitely many classes of index one.**  If the periodic domains vanish, finitely many
classes of index one at a generator carry discs. -/
theorem finite_classes_of_grading
    (hnull : ∀ f : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) f →
        ∀ p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, f p = 0)
    (x : D.Generator) :
    {p : Σ y : D.Generator,
        WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) p.2 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 p.1.1 p.2).Nonempty}.Finite :=
  A.finite_classes_of_sum hJ hTR (maslovDifference_of_subsingleton i₀ hM)
    (fun f hf _ p hp => hnull f hf p hp.2) x

end OneBasepoint

end AnalyticData

end FurtherProofs.RationalSurgery.FloerAnalysis
