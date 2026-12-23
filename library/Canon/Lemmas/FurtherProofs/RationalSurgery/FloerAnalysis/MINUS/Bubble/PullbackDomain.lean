/-
Bubbling near a parameter changes the domain of a chain by a positive constant.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.PullbackBubbles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.DomainIdentity

/-!
# The domain of a bubbled chain near a parameter

On a diagram with one basepoint whose circles have dual maps to the circle let paths tend to a
path of the data and be, near the diagonal, pulled back from the surfaces of a trivialised family
at parameters tending to the base.  If discs of these paths have one domain, bounded Dirichlet
integrals and unbounded gradient, then a chain of non-constant discs of the limit path joins
their ends, and its domains sum, off the curves, to that domain less a positive constant.  The
constant is topological; it is positive because the deficit in windows is, near a parameter, the
same as for one structure.  No grading is used.

## Main result

* `FloerAnalysis.AnalyticData.exists_bubbled_chain_domain_of_pullbacks`: the chain and the
  constant.
-/

open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticData

open _root_.FloerAnalysis

variable {D : PointedDiagram} (A : AnalyticData D) {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {S : E → Type*} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace ℂ (S a)]
  [∀ a, RiemannSurface (S a)] [∀ a, Nonempty (S a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (S a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : S a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U₀ : Set E} {a₀ : E} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ A.metric g' U₀ a₀ W) (hWV : W ⊆ A.nearDiagonal)
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀)

include hF hWV hJ₀

/-- **The domain of a bubbled chain near a parameter.**  Discs of one domain of pulled back
structures tending to a path of the data, with bounded Dirichlet integrals and gradient tending to
infinity, give a chain of non-constant discs of that path between their ends whose multiplicities
off the curves sum to theirs less one positive constant. -/
theorem exists_bubbled_chain_domain_of_pullbacks [Subsingleton (Fin D.k)] {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (i₀ : Fin D.k) {U V : Fin D.d → C(D.Surface, Circle)}
    (hU : ∀ i j, Circle.degree ((U i).comp ⟨D.lower j, D.isCurveFamily_lower.continuous j⟩) =
      if j = i then 1 else 0)
    (hV : ∀ i j, Circle.degree ((V i).comp ⟨D.upper j, D.isCurveFamily_upper.continuous j⟩) =
      if j = i then 1 else 0)
    {τ : ℕ → E} (hτ : Tendsto τ atTop (𝓝 a₀))
    {K : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : Tendsto K atTop (𝓝 J₀))
    (hKV : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, K n s x =
      pullbackPath (Φ (τ n)) (complexStructurePath (SymmetricProductSpace (S (τ n)) D.d)) s x)
    {x y : D.Generator}
    {φ : ℕ → WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (K n) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n))
    (hsm : ∀ n, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (u n))
    (hdom : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ n) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) a)
    {B : ℝ} (hB : ∀ n, dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal B)
    {P : ℕ → ℝ × ℝ} (hP : ∀ n, P n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
    (hbig : Tendsto (fun n => ‖fderivWithin ℝ (e ∘ stripForm (u n)) (Icc (0 : ℝ) 1 ×ˢ univ) (P n)‖)
      atTop atTop) :
    ∃ (l : ℕ) (p : Fin (l + 1) → D.Generator)
      (v : Fin l → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (ψ : ∀ i, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (p i.castSucc).1 (p i.succ).1)
      (c : ℤ), p 0 = x ∧ p (Fin.last l) = y ∧
      (∀ i, v i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc).1 (p i.succ).1 (ψ i) ∧
        ∃ z z', v i z ≠ v i z') ∧ 1 ≤ c ∧
      ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ n : Fin l → ℤ,
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (ψ i) (n i)) ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) (∑ i, n i + c) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  -- a tail of the paths is a structure family with their limit
  obtain ⟨L, hL⟩ := eventually_atTop.1 (hτ.eventually (ball_mem_nhds a₀ hr₀))
  obtain ⟨M, hfam⟩ := Persistence.exists_isStructureFamily_onePoint A.toNearlySymmetricData hJ₀
    (J := fun n => K (n + L)) (fun n => (hu (n + L)).1) (hK.comp (tendsto_add_atTop_nat L)) T
  have hshiftn : Tendsto (fun n => n + M + L) atTop atTop :=
    (tendsto_add_atTop_nat L).comp (tendsto_add_atTop_nat M)
  have hdom' : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ (n + M + L)) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ (0 + M + L)) a :=
    fun n q hq a => (hdom _ q hq a).trans (hdom _ q hq a).symm
  obtain ⟨l, p, v, idx, ψ, c, hp0, hp1, hv, hc, hsum⟩ :=
    Bubble.exists_bubbled_family_domain_of_deficit T hfam
      (fun i a => ⟨i, funext fun z => by simp [pathFamily]⟩)
      (r := fun n => (n : OnePoint ℕ)) (Λ := {OnePoint.infty})
      (fun φ' τ' r' hφ' hr' => ⟨id, OnePoint.infty, strictMono_id, rfl, fun x' z hz y' hy' => by
        have he : ∀ k, pathFamily (fun i : OnePoint ℕ => i.elim J₀ fun n => K (n + M + L)) (r' k) =
            fun z => K (φ' k + M + L) z.1 := fun k => by
          rw [← hr' k]
          funext z
          simp [pathFamily]
        simp only [id_eq, he]
        exact tendsto_chartCoeff_of_tendsto (fun n => (hu _).1) hJ₀.1
          (hK.comp (hshiftn.comp hφ'.tendsto_atTop)) x' hz hy'⟩)
      i₀ hU hV (φ := fun n => φ (n + M + L)) (u := fun n => u (n + M + L))
      (fun n => ⟨(hu _).2.1, (hu _).2.2.1⟩)
      (fun n => isStripSolution_stripForm (hu _).1.1 (hu _).2.1 (hu _).2.2.2 (hsm _))
      hdom'
      (fun σ hσ q hq k cs hgap Bc a b v idx hidx hv hvsol hlim n hn m hm => by
        have hν : Tendsto (fun s => σ s + M + L) atTop atTop := hshiftn.comp hσ.tendsto_atTop
        refine (A.sum_window_multiplicity_le_of_pullbacks hF hWV hJ₀ T i₀ (hτ.comp hν) hr₀U
          (fun s => hL _ le_add_self) (hK.comp hν) (fun s => hKV _) (fun s => hu _)
          (fun s => hsm _) (fun s => ⟨m, le_rfl, hm (σ s)⟩) hq hgap hv (fun j => ?_) hlim hn).2
        have hsol := hvsol j
        rw [show idx j = OnePoint.infty from hidx j] at hsol
        exact Bubble.IsHolomorphicIn.of_strip (fun z hz => hJ₀.1.1 z.1 hz.1)
          (fun z hz => hJ₀.2.1 z.1 hz.1) hsol fun _ _ => rfl)
      (fun n => hB _) (P := fun n => P (n + M + L)) (fun n => hP _) (hbig.comp hshiftn)
  refine ⟨l, p, v, ψ, c, hp0, hp1, fun i => ?_, hc, fun q hq => ?_⟩
  · obtain ⟨hi, ⟨hw, hcls⟩, hsol, hne⟩ := hv i
    rw [show idx i = OnePoint.infty from hi] at hsol
    exact ⟨⟨hJ₀.1, hw, hcls, isHolomorphicDisk_of_strip hJ₀.1.1
      (fun _ _ => rfl) (hsol.contMDiffOn.mono fun z hz =>
        ⟨mem_univ z, prod_mono Ioo_subset_Icc_self subset_rfl hz⟩)
      fun z hz => hsol.equation z ⟨mem_univ _, hz⟩⟩, hne⟩
  · obtain ⟨n, hn, hn'⟩ := hsum q hq
    exact ⟨n, hn, (hdom _ q hq _).1 hn'⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.AnalyticData

end
