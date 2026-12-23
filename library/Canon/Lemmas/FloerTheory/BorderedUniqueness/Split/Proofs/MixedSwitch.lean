/-
No discs of index at most zero for a path switched near few tuples of holomorphic discs.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.MixedMeeting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.MixedSquares
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.MixedChain
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.Stability

/-!
# No mixed discs for a small switch set

Let holomorphic discs of an admissible based diagram, in classes avoiding the basepoints, have
values in a closed set, and let sets `U n` shrink to a closed set without generators which in that
closed set holds only tuples with a repeated point or a point among finitely many marks.  Then
along a subsequence the times at which the discs are in `U n` lie in small squares.  So, if discs
of index at most zero of a second diagram are scaled only at these times, they are eventually
constant.

## Main results

* `FloerTheory.BorderedUniqueness.exists_squares_of_holomorphic`: the squares.
* `FloerTheory.BorderedUniqueness.eventually_forall_eq_of_switched`: the switched discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Topology
open Set Metric Filter HeegaardFloer FloerAnalysis FarFloer.Based
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {B D : BasedDiagram}

/-- **The times of switching.**  Along a subsequence the times at which holomorphic discs avoiding
the basepoints are in the shrinking sets lie in boundedly many squares with sides tending to
zero. -/
theorem exists_squares_of_holomorphic (AD : AnalyticData D) (hD : D.IsAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : AD.IsPath J)
    (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d) (v : Fin D.d → ℂ),
      J s q v = Complex.I • v)
    {x y : D.Generator} {φ : ℕ → WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1}
    (hfree : ∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (φ n))
    {v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ n, v n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
      x.1 y.1 (φ n))
    {C₀ Q : Set (SymmetricProductSpace D.Surface D.d)} (hC₀ : IsClosed C₀)
    (hvC₀ : ∀ n z, v n z ∈ C₀) (hQ : IsClosed Q)
    (hQT : ∀ g : D.Generator, g.1 ∉ Q) {P : Set D.Surface} (hP : P.Finite)
    (hPoff : P ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hQC₀ : ∀ q ∈ C₀ ∩ Q, ¬ (points q).Nodup ∨ ∃ a ∈ P, a ∈ points q)
    {U : ℕ → Set (SymmetricProductSpace D.Surface D.d)}
    (hU : ∀ V : Set (SymmetricProductSpace D.Surface D.d), IsOpen V → Q ⊆ V →
      ∀ᶠ n in atTop, U n ⊆ V) :
    ∃ (ψ : ℕ → ℕ) (M : ℕ) (Z : ℕ → Fin M → ℝ × ℝ) (δ : ℕ → ℝ),
      StrictMono ψ ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (v (ψ n)) z ∈ U (ψ n) →
        ∃ i, dist z (Z n i) ≤ δ n := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨-, ⟨-, -, -, hdiag, -, hT, -⟩, -⟩ := AD.exists_isNearlySymmetric
  obtain ⟨N, e, T⟩ := AD.exists_isStripTarget
  obtain ⟨M₀, hM₀⟩ := exists_forall_multiplicity_le AD hD x y
  obtain ⟨⟨K₀, hK₀⟩, -⟩ := exists_eventually_dirichlet_le_and_small AD hJ T x y M₀
  have hdir : ∀ n, dirichletIntegral (e ∘ stripForm (v n)) univ ≤ ENNReal.ofReal K₀ := fun n =>
    (hK₀.self_of_nhdsWithin hJ) (φ n) (hM₀ J hJ _ (hfree n) _ (hv n)) _ (hv n)
  have hsol : ∀ n, IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
      (fun z => J z.1) univ (stripForm (v n)) := fun n =>
    isStripSolution_stripForm (fun s hs => AD.sq_apply_of_isPath hJ s hs) (hv n).2.1
      (hv n).2.2.2
      (isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath AD hJ (hv n).2.1 (hv n).2.2.2).1
  refine exists_squares_of_shrinking T (AD.isStructureFamily_const hJ Unit)
    (fun i a => ⟨(), by funext z; simp⟩)
    (fun r => ⟨id, (), strictMono_id, fun q z hz z' hz' => AD.tendsto_chartCoeff hJ q hz hz'⟩)
    (r := fun _ => ()) hsol hdir ⟨x.2.2, x.2.1⟩ ⟨y.2.2, y.2.1⟩ (fun n ε hε => ?_)
    (fun n ε hε => ?_) hC₀ (fun n z hz => ?_) hQ
    (disjoint_left.2 fun q hq hqT => hQT ⟨q, hqT.2, hqT.1⟩ hq)
    (fun i g a b hg _ ha hb hga hgb hgC => ?_) hU
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot (hv n).2.1
      (T.isClosedEmbedding.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (e x.1) hε))
    refine ⟨R, fun z hz => ?_⟩
    have := hR (x := (z.1, -z.2)) ⟨hz.1, by simpa [le_neg] using hz.2⟩
    simpa using this
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top (hv n).2.1
      (T.isClosedEmbedding.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (e y.1) hε))
    exact ⟨R, fun z hz => by simpa using hR (x := z) hz⟩
  · have hre : (Complex.equivRealProdCLM.symm z).re ∈ Icc (0 : ℝ) 1 := by
      rw [StripDisc.re_equivRealProdCLM_symm]
      exact hz.1
    rw [StripDisc.stripForm_eq, diskExtension,
      dif_pos (StripDisc.stripMap_mem_closedBall hre)]
    exact hvC₀ _ _
  · refine (finite_setOf_meets_marks hP (fun p hp => notMem_of_mem_offCurves (hPoff hp))
      (fun q hq => nodup_points_of_notMem hdiag fun h => disjoint_left.1 hT h hq)
      T.isClosedEmbedding.isEmbedding.isInducing (fun z hz q v => hJI _ hz.1 q v) hg ha hb hga
      hgb).subset fun z hz => ⟨hz.1, hQC₀ _ ⟨hgC z hz.1, hz.2⟩⟩

/-- **No mixed discs.**  Discs of index at most zero that avoid the basepoints of `B` and are
scaled only while holomorphic discs of `D` are in the shrinking sets are eventually constant. -/
theorem eventually_forall_eq_of_switched (AD : AnalyticData D) (hD : D.IsAdmissible)
    {JD : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJD : AD.IsPath JD)
    (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (q : SymmetricProductSpace D.Surface D.d) (v : Fin D.d → ℂ),
      JD s q v = Complex.I • v)
    {a b : D.Generator} {χ : ℕ → WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a.1 b.1}
    (hfreeD : ∀ n, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (χ n))
    {v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : ∀ n, v n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) JD (TR.lowerTorus D) (TR.upperTorus D)
      a.1 b.1 (χ n))
    {C₀ Q : Set (SymmetricProductSpace D.Surface D.d)} (hC₀ : IsClosed C₀)
    (hvC₀ : ∀ n z, v n z ∈ C₀) (hQ : IsClosed Q) (hQT : ∀ g : D.Generator, g.1 ∉ Q)
    {P : Set D.Surface} (hP : P.Finite)
    (hPoff : P ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hQC₀ : ∀ q ∈ C₀ ∩ Q, ¬ (points q).Nodup ∨ ∃ p ∈ P, p ∈ points q)
    {U : ℕ → Set (SymmetricProductSpace D.Surface D.d)}
    (hU : ∀ V : Set (SymmetricProductSpace D.Surface D.d), IsOpen V → Q ⊆ V →
      ∀ᶠ n in atTop, U n ⊆ V)
    (AB : AnalyticData B) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hB : B.IsAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hJ : AB.IsPath J)
    (hreg : ∀ (x y : B.Generator)
      (ψ : WhitneyClass (TR.lowerTorus B) (TR.upperTorus B) x.1 y.1) (μ : ℤ), μ ≤ 0 →
      IsWFree (range ∘ B.lower) (range ∘ B.upper) B.w ψ →
      IsMaslovIndex (range ∘ B.lower) (range ∘ B.upper) ψ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin B.d → ℂ) J (TR.lowerTorus B) (TR.upperTorus B) x.1 y.1 ψ,
        (∃ z z', u z ≠ u z') →
          TR.IsRegularDisc p J (TR.lowerTorus B) (TR.upperTorus B) x.1 y.1 u)
    {x y : B.Generator} {φ : ℕ → WhitneyClass (TR.lowerTorus B) (TR.upperTorus B) x.1 y.1}
    (hfree : ∀ n, IsWFree (range ∘ B.lower) (range ∘ B.upper) B.w (φ n))
    (hμ : ∀ n μ, IsMaslovIndex (range ∘ B.lower) (range ∘ B.upper) (φ n) μ → μ ≤ 0)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace B.Surface B.d)}
    (hcls : ∀ n, ∃ h : IsWhitneyDisk (TR.lowerTorus B) (TR.upperTorus B) x.1 y.1 (u n),
      Quot.mk _ ⟨u n, h⟩ = φ n)
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin B.d → ℂ) (u n))
    (hfin : ∀ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin B.d → ℂ) ∞ (Fin B.d → ℂ)
      fun q : SymmetricProductSpace B.Surface B.d => TangentSpace 𝓘(ℝ, Fin B.d → ℂ) q) n,
      energy G (ball 0 1) (diskExtension (u n)) ≠ ⊤)
    {c : ℕ → ℂ → ℝ} (hscaled : ∀ n, IsScaledDisc J (c n) (u n))
    (hswitch : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, diskExtension (v n) z ∉ U n → c n z = 1) :
    ∀ᶠ n in atTop, ∀ z, u n z = x.1 := by
  by_contra hev
  obtain ⟨σ, hσ, hnc⟩ := extraction_of_frequently_atTop (not_eventually.1 hev)
  obtain ⟨ψ, M, Z, δ, -, hδ, hZ⟩ := exists_squares_of_holomorphic AD hD hJD hJI
    (fun n => hfreeD (σ n)) (fun n => hv (σ n)) hC₀ (fun n => hvC₀ (σ n)) hQ hQT hP hPoff hQC₀
    (U := fun n => U (σ n)) fun V hV hQV => hσ.tendsto_atTop.eventually (hU V hV hQV)
  have hlim := eventually_forall_eq_of_scaled_offSquares AB hp hp' hB hJ hreg
    (fun n => hfree (σ (ψ n))) (fun n => hμ (σ (ψ n))) (fun n => hcls (σ (ψ n)))
    (fun n => hsm (σ (ψ n))) (fun G n => hfin G (σ (ψ n))) (fun n => hscaled (σ (ψ n))) hδ
    (Z := Z) fun n q hq hfar => ?_
  · obtain ⟨n, hn⟩ := hlim.exists
    exact hnc (ψ n) hn
  · have hre : (Complex.equivRealProdCLM.symm q).re ∈ Ioo (0 : ℝ) 1 := by
      rw [StripDisc.re_equivRealProdCLM_symm]
      exact hq.1
    have hq' : (Complex.equivRealProdCLM.symm q : ℂ) = q.1 + q.2 * Complex.I := by
      simp [Complex.equivRealProdCLM_symm_apply]
    rw [← hq']
    refine hswitch _ _ (StripDisc.stripMap_mem_ball hre) fun h => ?_
    obtain ⟨i, hi⟩ := hZ n q ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
      (by rw [StripDisc.stripForm_eq]; exact h)
    exact (hfar i).not_ge hi

end FloerTheory.BorderedUniqueness

end
