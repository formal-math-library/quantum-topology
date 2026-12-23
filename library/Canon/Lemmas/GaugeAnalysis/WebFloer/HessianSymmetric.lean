/-
The extended Hessian of a closed bifold without singular set: symmetry and the meaning of
non-degeneracy at a flat connection.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.HodgeSplit
import Canon.Lemmas.GaugeAnalysis.CritFinite.NondegenerateParallel
import Canon.Lemmas.GaugeAnalysis.WebCritical
import Canon.Lemmas.GaugeAnalysis.WebFlowLinesHessian
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation

/-!
# Symmetry and non-degeneracy of the extended Hessian

On a closed oriented bifold without singular set the extended Hessian of a connection, without
perturbation, is symmetric for the `L²` product of pairs of forms.  With the Hodge splitting this
gives the meaning of non-degeneracy at a flat connection: there are no parallel sections and every
closed 1-form is the covariant derivative of a section.  So a non-degenerate critical connection
has no deformations to first order other than the gauge ones.

## Main results

* `GaugeAnalysis.integral_pairProduct_extendedHessian_symm`: the symmetry.
* `GaugeAnalysis.isNondegenerate_nil_iff`: non-degeneracy at a flat connection.
* `GaugeAnalysis.exists_covDeriv_eq_of_mem_criticalSet`: infinitesimal isolation.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking Manifold MeasureTheory Bundle
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M}
  {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A} {B : FrameOneForm A}
  {i : A.Index} {x : Coord 3}

/-- The covariant curl of a 1-form is skew. -/
theorem covCurl_swap (B b : FrameOneForm A) (i : A.Index) (x : Coord 3) (μ ν : Fin 3) :
    covCurl B b i x ν μ = -covCurl B b i x μ ν := by
  simp only [covCurl]
  abel

/-- The covariant curl at a point depends on the 1-form near the point only. -/
theorem covCurl_congr {b b' : FrameOneForm A} (h : b i =ᶠ[𝓝 x] b' i) :
    covCurl B b i x = covCurl B b' i x := by
  funext μ ν
  rw [covCurl_eq, covCurl_eq, covAt_congr (h.mono fun y hy => congrFun hy ν),
    covAt_congr (h.mono fun y hy => congrFun hy μ)]

/-- The adjoint of the covariant derivative at a point depends on the 1-form near the point
only. -/
theorem covAdjoint_eq_of_eventuallyEq {b b' : FrameOneForm A} (h : b i =ᶠ[𝓝 x] b' i) :
    covAdjoint g B b i x = covAdjoint g B b' i x := by
  have hr : ∀ μ, raised g b i μ =ᶠ[𝓝 x] raised g b' i μ := fun μ =>
    h.mono fun y hy => by simp only [raised, hy]
  simp only [covAdjoint, pderiv, fun μ => (hr μ).fderiv_eq (𝕜 := ℝ),
    fun μ => (hr μ).eq_of_nhds]

/-- In the domain of a chart the extended Hessian without perturbation is the free part. -/
theorem extendedHessian_nil_eq_freePart (g : BifoldMetric A) (L : SpinLift P (U \ (S ∪ w)))
    (B : FrameOneForm A) (u : FramePair A) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    (extendedHessian g ([] : Perturbation A U w) L B u).1 i x = (freePart g B u).1 i x ∧
      (extendedHessian g ([] : Perturbation A U w) L B u).2 i x = (freePart g B u).2 i x := by
  simp [extendedHessian, gradientDeriv_nil_eq, freePart, indicator_of_mem hx]

/-- The unperturbed Hessian of a section: minus its covariant derivative. -/
theorem freePart_section (g : BifoldMetric A) (B : FrameOneForm A) (γ : FrameZeroForm A) :
    freePart g B (γ, 0) =
      (0, fun i => (A.domain i).indicator fun y μ => -covDeriv B γ i y μ) := by
  refine Prod.ext (funext fun i => funext fun x => ?_) (funext fun i => funext fun x => ?_)
  · by_cases hx : x ∈ A.domain i
    · have hr : ∀ μ, raised g (0 : FrameOneForm A) i μ = fun _ => 0 := fun μ => by
        funext y; simp [raised]
      simp [freePart, hx, covAdjoint, hr, pderiv]
    · simp [freePart, hx]
  · funext μ
    by_cases hx : x ∈ A.domain i <;>
      simp [freePart, hx, starTwo, covCurl, pderiv]

/-- The unperturbed Hessian of the zero pair. -/
theorem freePart_zero (g : BifoldMetric A) (B : FrameOneForm A) :
    freePart g B (0 : FramePair A) = 0 := by
  rw [show (0 : FramePair A) = ((0 : FrameZeroForm A), (0 : FrameOneForm A)) from rfl,
    freePart_section]
  refine Prod.ext rfl (funext fun i => funext fun x => funext fun μ => ?_)
  by_cases hx : x ∈ A.domain i <;> simp [hx, covDeriv, pderiv]

/-- At a flat connection the square of the Hessian of a section has no 1-form. -/
theorem snd_freePart_freePart_section (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) (hF : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0)
    {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) :
    (freePart g B (freePart g B (γ, 0))).2 = 0 := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · have hn := (A.isOpen_domain i).mem_nhds hx
    have hu : ((0 : FrameZeroForm A), fun i => (A.domain i).indicator (covDeriv B γ i)) ∈
        pairForms P := ⟨(pairForms P).zero_mem.1, isOneForm_covDeriv hB hγ⟩
    have hc : covCurl B (fun i => (A.domain i).indicator (covDeriv B γ i)) i x = 0 := by
      rw [covCurl_congr (b' := covDeriv B γ)
        (eventually_of_mem hn fun y hy => indicator_of_mem hy _)]
      funext μ ν
      rw [covCurl_covDeriv (fun μ => ((hB.1 i μ).contDiffAt hn).differentiableAt (by simp))
        ((hγ.1 i).contDiffAt hn), hF i x hx]
      simp
    have he : freePart g B (γ, 0) = (-1 : ℝ) •
        (((0 : FrameZeroForm A), fun i => (A.domain i).indicator (covDeriv B γ i)) : FramePair A) +
          0 := by
      rw [freePart_section]
      refine Prod.ext (by simp) (funext fun j => funext fun y => funext fun μ => ?_)
      by_cases hy : y ∈ A.domain j <;> simp [hy]
    rw [he, freePart_smul_add g hA hB hu (pairForms P).zero_mem, freePart_zero, add_zero]
    funext μ
    simp [freePart, hx, starTwo, hc, covDeriv, pderiv]
  · simp [freePart, hx]

end General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {B : FrameOneForm A}
  {g : BifoldMetric A} {U w : Set M} (L : SpinLift P (U \ ((∅ : Set M) ∪ w)))

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Pairs that agree in the domains of the charts have the same products. -/
theorem pairProduct_congr
    (G : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) {u u' v v' : FramePair A}
    (hu : ∀ i, ∀ x ∈ A.domain i, u.1 i x = u'.1 i x ∧ u.2 i x = u'.2 i x)
    (hv : ∀ i, ∀ x ∈ A.domain i, v.1 i x = v'.1 i x ∧ v.2 i x = v'.2 i x) :
    pairProduct G g P u v = pairProduct G g P u' v' := by
  funext p
  have hd := ChartSection.mapsTo _ ((pairCore P).mem_baseSet_at p)
  simp only [pairProduct, pairDensity, Perturbation.innerDensity, (hu _ _ hd).1, (hu _ _ hd).2,
    (hv _ _ hd).1, (hv _ _ hd).2]

/-- **The extended Hessian without perturbation is symmetric** for the `L²` product of sections
and 1-forms of the adjoint bundle. -/
theorem integral_pairProduct_extendedHessian_symm (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) {u v : FramePair A} (hu : u ∈ pairForms P) (hv : v ∈ pairForms P) :
    ∫ p, pairProduct (bifoldRiemannMetric g) g P
        (extendedHessian g ([] : Perturbation A U w) L B u) v p
          ∂Riemannian.volumeMeasure (bifoldRiemannMetric g) =
      ∫ p, pairProduct (bifoldRiemannMetric g) g P u
        (extendedHessian g ([] : Perturbation A U w) L B v) p
          ∂Riemannian.volumeMeasure (bifoldRiemannMetric g) := by
  have h : ∀ (z : FramePair A) i, ∀ x ∈ A.domain i,
      (extendedHessian g ([] : Perturbation A U w) L B z).1 i x = (freePart g B z).1 i x ∧
        (extendedHessian g ([] : Perturbation A U w) L B z).2 i x = (freePart g B z).2 i x :=
    fun z i x hx => extendedHessian_nil_eq_freePart g L B z hx
  rw [pairProduct_congr _ (h u) (fun i x _ => ⟨rfl, rfl⟩),
    pairProduct_congr _ (fun i x _ => ⟨rfl, rfl⟩) (h v)]
  exact integral_pairProduct_freePart_symm _ g hA hB hu hv

/-- At a flat connection the derivative of a section is orthogonal to the Hessian of every
1-form, so it vanishes in the kernel. -/
theorem freePart_section_eq_zero (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B)
    (hF : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0) {u : FramePair A}
    (hu : u ∈ pairForms P) (h0 : freePart g B u = 0) : freePart g B (u.1, 0) = 0 := by
  have hγ : ((u.1, 0) : FramePair A) ∈ pairForms P := ⟨hu.1, (pairForms P).zero_mem.2⟩
  have ha := freePart_mem g hA hB hγ
  refine eq_zero_of_integral_pairProduct_self g ha ?_
  rw [← integral_pairProduct_freePart_symm _ g hA hB ha hγ]
  have e : pairProduct (bifoldRiemannMetric g) g P (freePart g B (freePart g B (u.1, 0))) (u.1, 0) =
      pairProduct (bifoldRiemannMetric g) g P (freePart g B (freePart g B (u.1, 0))) u := by
    funext p
    simp [pairProduct, pairDensity, Perturbation.innerDensity,
      snd_freePart_freePart_section g hA hB hF hu.1, innerEnd]
  rw [e, integral_pairProduct_freePart_symm _ g hA hB ha hu, h0]
  simp [pairProduct, pairDensity, Perturbation.innerDensity, innerEnd]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Non-degeneracy at a flat connection**: no parallel sections, and every 1-form with
vanishing covariant curl is the covariant derivative of a section. -/
theorem isNondegenerate_nil_iff (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B)
    (hF : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0) :
    IsNondegenerate g ([] : Perturbation A U w) L B ↔
      (∀ γ, P.IsZeroForm γ → (∀ i, ∀ x ∈ A.domain i, covDeriv B γ i x = 0) → γ = 0) ∧
        ∀ b, P.IsOneForm b → (∀ i, ∀ x ∈ A.domain i, ∀ μ ν, covCurl B b i x μ ν = 0) →
          ∃ γ, P.IsZeroForm γ ∧ ∀ i, ∀ x ∈ A.domain i, b i x = covDeriv B γ i x := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  refine ⟨fun hn => ⟨fun γ => eq_zero_of_covDeriv_eq_zero hn, fun b hb hc => ?_⟩,
    fun ⟨hpar, hone⟩ u hu1 hu2 hker => ?_⟩
  · obtain ⟨γ, hγ, hd⟩ := exists_covAdjoint_sub_covDeriv_eq_zero g hA hB
      (fun γ => eq_zero_of_covDeriv_eq_zero hn) hb
    have hb0 : (((0 : FrameZeroForm A), b) : FramePair A) ∈ pairForms P :=
      ⟨(pairForms P).zero_mem.1, hb⟩
    have hγ0 : ((γ, 0) : FramePair A) ∈ pairForms P := ⟨hγ, (pairForms P).zero_mem.2⟩
    have hz2 : ∀ i, ∀ x ∈ A.domain i,
        ((1 : ℝ) • (((0 : FrameZeroForm A), b) : FramePair A) + freePart g B (γ, 0)).2 i x =
          fun μ => b i x μ - covDeriv B γ i x μ := fun i x hx => by
      funext μ
      simp [freePart_section, hx, sub_eq_add_neg]
    set z := (1 : ℝ) • (((0 : FrameZeroForm A), b) : FramePair A) + freePart g B (γ, 0) with hzdef
    have hz : z ∈ pairForms P :=
      (pairForms P).add_mem ((pairForms P).smul_mem 1 hb0) (freePart_mem g hA hB hγ0)
    have hz0 : z = 0 := hn z hz.1 hz.2 fun i x hx => by
      obtain ⟨h1, h2⟩ := extendedHessian_nil_eq_freePart g L B z hx
      refine ⟨?_, ?_⟩
      · have hev : z.2 i =ᶠ[𝓝 x] fun y μ => b i y μ - covDeriv B γ i y μ :=
          eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) (hz2 i)
        rw [h1]
        simp only [freePart, indicator_of_mem hx, Pi.neg_apply, neg_eq_zero]
        exact (covAdjoint_eq_of_eventuallyEq hev).trans (hd i x hx)
      · rw [h2, hzdef, freePart_smul_add g hA hB hb0
          (freePart_mem g hA hB hγ0), Prod.snd_add, Prod.smul_snd, one_smul,
          snd_freePart_freePart_section g hA hB hF hγ]
        funext μ
        simp [freePart, hx, starTwo, hc i x hx, covDeriv, pderiv]
    refine ⟨γ, hγ, fun i x hx => funext fun μ => sub_eq_zero.1 ?_⟩
    have h := congrFun (hz2 i x hx) μ
    rw [hz0] at h
    exact h.symm
  · have h0 : freePart g B u = 0 := by
      have key : ∀ i x, (freePart g B u).1 i x = 0 ∧ (freePart g B u).2 i x = 0 := fun i x => by
        by_cases hx : x ∈ A.domain i
        · obtain ⟨h1, h2⟩ := extendedHessian_nil_eq_freePart g L B u hx
          exact ⟨h1.symm.trans (hker i x hx).1, h2.symm.trans (hker i x hx).2⟩
        · simp [freePart, hx]
      exact Prod.ext (funext₂ fun i x => (key i x).1) (funext₂ fun i x => (key i x).2)
    have hγ : u.1 = 0 := hpar u.1 hu1 fun i x hx => funext fun μ => by
      have h := congrFun (congrFun (congrFun
        (congrArg Prod.snd (freePart_section_eq_zero g hA hB hF ⟨hu1, hu2⟩ h0)) i) x) μ
      simpa [freePart_section, hx] using h
    have hc : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, covCurl B u.2 i x μ ν = 0 := fun i x hx => by
      refine (starTwo_eq_zero_iff g (covCurl_swap B u.2) hx).1 (funext fun μ => ?_)
      simpa [freePart, hx, hγ, covDeriv, pderiv] using
        congrFun (congrFun (congrFun (congrArg Prod.snd h0) i) x) μ
    obtain ⟨η, hη, he⟩ := hone u.2 hu2 hc
    have hη0 : ((η, 0) : FramePair A) ∈ pairForms P := ⟨hη, (pairForms P).zero_mem.2⟩
    have ha : freePart g B (η, 0) = (-1 : ℝ) • u + 0 := by
      rw [freePart_section]
      refine Prod.ext (by simp [hγ]) (funext fun i => funext fun x => funext fun μ => ?_)
      by_cases hx : x ∈ A.domain i
      · simp [hx, he i x hx]
      · simp [hx, hu2.2.1 i x hx]
    have hu0 : freePart g B (η, 0) = 0 := by
      refine eq_zero_of_integral_pairProduct_self g (freePart_mem g hA hB hη0) ?_
      rw [← integral_pairProduct_freePart_symm _ g hA hB (freePart_mem g hA hB hη0) hη0, ha,
        freePart_smul_add g hA hB ⟨hu1, hu2⟩ (pairForms P).zero_mem, h0, freePart_zero]
      simp [pairProduct, pairDensity, Perturbation.innerDensity, innerEnd]
    rw [ha, add_zero, neg_one_smul, neg_eq_zero] at hu0
    exact hu0

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Infinitesimal isolation**: at a non-degenerate critical connection the only first order
deformations of the equation are the infinitesimal gauge transformations. -/
theorem exists_covDeriv_eq_of_mem_criticalSet (g : BifoldMetric A) (hA : A.IsOriented)
    (hc : B ∈ criticalForms g ([] : Perturbation A U w) L)
    (hn : IsNondegenerate g ([] : Perturbation A U w) L B) {b : FrameOneForm A}
    (hb : P.IsOneForm b)
    (h : ∀ i, ∀ x ∈ A.domain i, ∀ μ,
      deriv (fun s : ℝ => vectorField g ([] : Perturbation A U w) L (B + s • b) i x μ) 0 = 0) :
    ∃ γ, P.IsZeroForm γ ∧ ∀ i, ∀ x ∈ A.domain i, b i x = covDeriv B γ i x := by
  obtain ⟨hB, hF⟩ := (mem_criticalSet_nil_iff g L).1 hc
  refine ((isNondegenerate_nil_iff L g hA hB hF).1 hn).2 b hb fun i x hx =>
    (starTwo_eq_zero_iff g (covCurl_swap B b) hx).1 (funext fun μ => ?_)
  have hn := (A.isOpen_domain i).mem_nhds hx
  exact ((hasDerivAt_vectorField_line g L
    (fun ν => ((hB.1 i ν).contDiffAt hn).differentiableAt (by simp))
    (fun ν => ((hb.1 i ν).contDiffAt hn).differentiableAt (by simp)) μ).deriv).symm.trans
      (h i x hx μ)

end GaugeAnalysis

end
