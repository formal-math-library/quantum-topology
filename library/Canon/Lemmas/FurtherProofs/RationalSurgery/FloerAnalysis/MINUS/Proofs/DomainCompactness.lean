/-
Compactness of continuation discs of one domain and index at most one.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Compactness
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.ContinuationDomain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DualMaps

/-!
# Compactness of continuation discs of one domain

Let a diagram with one basepoint have a family that joins two paths, neither admissible data nor
gradings being asked.  A bubble takes a positive multiple of the surface from the domain and so at
least two from the index.  Hence, when non-constant discs of the two paths have index at least one
and solutions index at least zero, solutions of one domain and index at most one are uniformly
bounded, and finitely many of one exponent at the marked points have index zero once isolated.

## Main results

* `FloerAnalysis.Continuation.exists_isBoundedSolution_of_domain`: the bounds.
* `FloerAnalysis.Continuation.finite_points_of_exponent`: finitely many points of one exponent.
-/

open Set Function Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Continuation

open _root_.FloerAnalysis _root_.FloerAnalysis.Continuation
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} (A : AnalyticData D)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  (hk : D.k = 1)
  (h₀ : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', v z ≠ v z') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
  (h₁ : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∀ v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ, (∃ z z', v z ≠ v z') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
  (hK₀ : ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∀ v ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 0 ≤ μ)

include hk h₀ h₁ hK₀

/-- **Solutions of one domain and index at most one are bounded**, in the Dirichlet integral and
in all derivatives. -/
theorem exists_isBoundedSolution_of_domain (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    {x y : D.Generator} {ι : Type*} (i₁ : ι)
    {φ : ι → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hdom : ∀ i, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ i) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ i₁) a)
    (hμ : ∀ i, ∃ μ ≤ 1, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ i) μ)
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ i, u i ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (φ i)) :
    ∃ (B : ℝ) (C : ℕ → ℝ), 0 ≤ B ∧ ∀ i,
      IsBoundedSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e (pointFamily K) B C
        (stripForm (u i)) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨F, ⟨hfin, hoff, -, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  have hmarked : ∀ z ∈ A.marked, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun z hz h => Set.disjoint_left.1 hoff hz (by rwa [iUnion_union_distrib])
  obtain ⟨L, hL⟩ := exists_natCast_bound hfin hoff (φ i₁)
  obtain ⟨C₀, hC₀⟩ := exists_dirichletIntegral_le_mul A h hK Tg.contMDiff
  set B : ℝ := ((C₀ * L : ℝ≥0) : ℝ)
  have hdir : ∀ i, dirichletIntegral (e ∘ stripForm (u i)) univ ≤ ENNReal.ofReal B := fun i =>
    hC₀ x y (φ i) (u i) (hu i) L fun z hz a ha => hL z hz a ((hdom i z (hmarked z hz) a).1 ha)
  -- a bubble takes at least two from the index
  obtain ⟨G, hG⟩ : ∃ G : ℝ, ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      ‖fderivWithin ℝ (e ∘ stripForm (u i)) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ G := by
    by_contra hcon
    push Not at hcon
    choose n P hP hbig using fun j : ℕ => hcon j
    have hm : (0 : ℕ) < D.k := by omega
    obtain ⟨U, V, hU, hV⟩ := D.exists_dual_circleMaps ⟨0, hm⟩
    obtain ⟨l, p, v, ψ, c, hp0, hp1, hv, hc, hsum⟩ := exists_bubbled_chain_domain A h hK Tg
      ⟨0, hm⟩ hU hV (fun j => hu (n j))
      (fun j q hq a => (hdom (n j) q hq a).trans (hdom (n 0) q hq a).symm) (fun j => hdir (n j))
      hP (tendsto_atTop_mono (fun j => (hbig j).le) tendsto_natCast_atTop_atTop)
    choose ν hν _ using fun i => DiagramClasses.existsUnique_hasClassMaslovIndex
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (ψ i)
    have hnn : 0 ≤ ∑ i, ν i := Finset.sum_nonneg fun i _ => by
      rcases hv i with ⟨hm, hne⟩ | ⟨hm, hne⟩ | hm
      · linarith [h₀ _ _ _ (v i) hm hne _ (hν i)]
      · linarith [h₁ _ _ _ (v i) hm hne _ (hν i)]
      · exact hK₀ _ _ _ (v i) hm _ (hν i)
    obtain ⟨μ, hle, hμn⟩ := hμ (n 0)
    have he := D.index_eq_sum_add_of_chain hμn hp0 hp1 hν hsum
    rw [hk, Nat.cast_one, mul_one] at he
    omega
  have hfam : IsStructureFamily (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun _ : ι => pointFamily K) :=
    translates_zero (K := K) (J₀ := J₀) (J₁ := J₁) ▸
      (isStructureFamily_translates A h hK).comp fun _ : ι => ((0 : ℝ) : EReal)
  have hsol : ∀ i, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (pointFamily K) univ (stripForm
          (u i)) := fun i => Continuation.isStripSolution_stripForm A h hK (hu i)
  choose C hC using exists_deriv_bound_of_gradient_bound Tg hfam hsol isCompact_univ
    (fun _ _ _ => mem_univ _) hG
  exact ⟨B, C, NNReal.coe_nonneg _, fun i => ⟨hsol i, hdir i, fun k => hC k i⟩⟩

/-- **Finitely many points of one exponent.**  Between two generators the solutions of index zero
of one exponent at the marked points are finitely many once those of each class are isolated. -/
theorem finite_points_of_exponent (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t))
    {l : ℕ} {w : Fin l → D.Surface} (hw : range w = A.marked) (x y : D.Generator)
    (hchart : ∀ χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 0 →
      ∀ u : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ,
      ∃ e : OpenPartialHomeomorph
        (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 χ)
        (EuclideanSpace ℝ (Fin 0)), u ∈ e.source)
    (k : Fin l →₀ ℕ) :
    Finite {p : Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          x.1 y.1 // IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0},
        discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ.1 //
      Degeneration.exponent D.lower D.upper w p.1.1 = k} := by
  obtain ⟨N, e, Tg⟩ := A.toNearlySymmetricData.exists_isStripTarget
  set S := {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
      Degeneration.exponent D.lower D.upper w φ = k ∧
      (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}
  have hnonneg : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ n → 0 ≤ n := by
    rintro φ ⟨u, hu⟩ i n hn
    obtain ⟨f, hf, hpos⟩ := Continuation.exists_nonneg_isDomain A hK hu
    have hoff := A.mem_offCurves_of_range_eq hw i
    exact (hf _ hoff n).1 hn ▸ hpos _ hoff
  have : Finite S := by
    refine (Set.not_infinite.1 fun hinf => ?_).to_subtype
    set g := hinf.natEmbedding _
    choose u hu using fun n => (g n).2.2.2
    have hdom : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (g n).1 a ↔
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (g 0).1 a := fun n =>
      A.multiplicity_congr_of_exponent hw (hnonneg _ ⟨_, hu n⟩) (hnonneg _ ⟨_, hu 0⟩)
        ((g n).2.2.1.trans (g 0).2.2.1.symm)
    obtain ⟨B, C, hB, hC⟩ := exists_isBoundedSolution_of_domain A hk h₀ h₁ hK₀ h hK Tg 0 hdom
      (fun n => ⟨0, zero_le_one, (g n).2.1⟩) hu
    obtain ⟨σ, m, i, p, v, ψ, c, hσ, -, -, -, -, -, -, -, hev⟩ :=
      exists_subseq_chain_of_bounded A h hK Tg hB hu hC
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    have hg := g.injective
      (Subtype.ext (eq_of_heq ((hN₀ N₀ le_rfl).trans (hN₀ _ N₀.le_succ).symm)))
    exact (hσ N₀.lt_succ_self).ne hg
  have (φ : S) : Finite (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ.1) := finite_of_zero_dimensional (hchart φ.1 φ.2.1) fun f => by
    obtain ⟨B, C, hB, hC⟩ := exists_isBoundedSolution_of_domain A hk h₀ h₁ hK₀ h hK Tg 0
      (φ := fun _ : ℕ => φ.1) (fun _ _ _ _ => Iff.rfl) (fun _ => ⟨0, zero_le_one, φ.2.1⟩)
      fun n => (f n).2
    exact exists_tendsto_subseq_of_chain h₀ h₁ hK₀ Tg φ.2.1 f
      (exists_subseq_chain_of_bounded A h hK Tg hB (φ := fun _ => φ.1) (fun n => (f n).2) hC)
  refine Finite.of_injective (β := Σ φ : S, discs K (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ.1)
    (fun q => ⟨⟨q.1.1.1, q.1.1.2, q.2, q.1.2.1, q.1.2.2⟩, q.1.2⟩) ?_
  rintro ⟨⟨⟨φ, hφ⟩, u⟩, hk⟩ ⟨⟨⟨φ', hφ'⟩, u'⟩, hk'⟩ he
  cases he
  rfl

end FurtherProofs.RationalSurgery.FloerAnalysis.Continuation
