import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FreeHessian
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairForms
import Canon.Lemmas.Manifold.DifferentialOperator.Basic

/-!
# The unperturbed extended Hessian is elliptic

* `GaugeAnalysis.freeOperator`: the unperturbed extended Hessian on the sections of the bundle of
  pairs.
* `GaugeAnalysis.operatorSymbol`: the symbol of the extended Hessian in the bundle of pairs.
* `GaugeAnalysis.sectionValue_smulFun`: the coefficients of the product of a section with a function.
* `GaugeAnalysis.pderiv_comp_chart`: the partial derivatives of a function read in a chart.
* `GaugeAnalysis.pairValue_freePart_smulFun`: the unperturbed Hessian on the product of a pair with a
  function.
* `GaugeAnalysis.freeOperator_smulFun`: the operator on the product of a section with a function.
* `GaugeAnalysis.smulFun_pow_one`: a section of the bundle of pairs multiplied by a power with exponent
  one.
* `GaugeAnalysis.isEllipticOperator_freeOperator`: the unperturbed extended Hessian is elliptic of
  order one.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Forms

variable {S : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : FrameOneForm A}

/-- A pair of forms is determined by its coefficients on the domains of the charts. -/
theorem eq_of_pairValue_eq {u w : FramePair A} (hu : u ∈ pairForms P) (hw : w ∈ pairForms P)
    (h : ∀ i, ∀ x ∈ A.domain i, pairValue u i x = pairValue w i x) : u = w := by
  have hs : ∀ a b : End3, star a = -a → star b = -b → skewPart a = skewPart b → a = b :=
    fun a b ha hb e => ((congrArg Subtype.val (skewPart_coe ⟨a, ha⟩)).symm.trans
      (congrArg Subtype.val e)).trans (congrArg Subtype.val (skewPart_coe ⟨b, hb⟩))
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · by_cases hx : x ∈ A.domain i
    · exact hs _ _ (hu.1.2.2.1 i x) (hw.1.2.2.1 i x) (congrArg Prod.fst (h i x hx))
    · rw [hu.1.2.1 i x hx, hw.1.2.1 i x hx]
  · by_cases hx : x ∈ A.domain i
    · exact hs _ _ (hu.2.2.2.1 i x μ) (hw.2.2.2.1 i x μ)
        (congrFun (congrArg Prod.snd (h i x hx)) μ)
    · rw [hu.2.2.1 i x hx, hw.2.2.1 i x hx]

/-- The symbol of the zero covector vanishes. -/
theorem pairSymbol_zero (G : Matrix (Fin 3) (Fin 3) ℝ) : pairSymbol G 0 = 0 := by
  refine LinearMap.ext fun v => PairFibre.ext ?_ fun μ => ?_
  · show symbolFst G 0 v.2 = 0
    simp [symbolFst]
  · show symbolSnd G 0 v.1 v.2 μ = 0
    simp [symbolSnd]

/-- The coefficients of a combination of pairs. -/
theorem pairValue_smul_add (c : ℝ) (u w : FramePair A) (i : A.Index) (x : Coord 3) :
    pairValue (c • u + w) i x = c • pairValue u i x + pairValue w i x := by
  refine PairFibre.ext ?_ fun μ => ?_
  · show (pairValue (c • u + w) i x).1 = c • (pairValue u i x).1 + (pairValue w i x).1
    simp [pairValue]
  · show (pairValue (c • u + w) i x).2 μ = c • (pairValue u i x).2 μ + (pairValue w i x).2 μ
    simp [pairValue]

/-- The unperturbed Hessian respects combinations. -/
theorem freePart_smul_add (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B)
    {u w : FramePair A} (hu : u ∈ pairForms P) (hw : w ∈ pairForms P) (c : ℝ) :
    freePart g B (c • u + w) = c • freePart g B u + freePart g B w := by
  refine eq_of_pairValue_eq (freePart_mem g hA hB ((pairForms P).add_mem
    ((pairForms P).smul_mem c hu) hw)) ((pairForms P).add_mem ((pairForms P).smul_mem c
    (freePart_mem g hA hB hu)) (freePart_mem g hA hB hw)) fun i x hx => ?_
  rw [pairValue_smul_add, pairValue_freePart_smul_add hu hw hx (differentiableAt_const c)
    (Eventually.of_forall fun y => rfl) (Eventually.of_forall fun y μ => rfl),
    show (fun μ : Fin 3 => pderiv μ (fun _ => c) x) = 0 from funext fun μ => by simp [pderiv],
    pairSymbol_zero]
  simp

/-- The unperturbed extended Hessian on pairs of forms. -/
def freeHessian (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B) :
    pairForms P →ₗ[ℝ] pairForms P where
  toFun u := ⟨freePart g B u.1, freePart_mem g hA hB u.2⟩
  map_add' u w := Subtype.ext (by simpa using freePart_smul_add g hA hB u.2 w.2 1)
  map_smul' c u := Subtype.ext (by
    have h0 : freePart g B (0 : FramePair A) = 0 := by
      simpa using freePart_smul_add g hA hB (pairForms P).zero_mem (pairForms P).zero_mem 1
    simpa [h0] using freePart_smul_add g hA hB u.2 (pairForms P).zero_mem c)

end Forms

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {B : FrameOneForm A}

/-- The unperturbed extended Hessian on the sections of the bundle of pairs. -/
def freeOperator (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B) :
    PairSections P →ₗ[ℝ] PairSections P :=
  (pairSectionsEquiv P).symm.toLinearMap ∘ₗ freeHessian g hA hB ∘ₗ
    (pairSectionsEquiv P).toLinearMap

variable (P) in
/-- The symbol of the extended Hessian in the bundle of pairs. -/
def operatorSymbol (g : BifoldMetric A) (p : M) (ξ : TangentSpace I p →L[ℝ] ℝ) :
    (pairCore P).Fiber p →ₗ[ℝ] (pairCore P).Fiber p :=
  pairSymbol (g.gram ((pairCore P).indexAt p).index (((pairCore P).indexAt p).toFun p))
    fun μ => (ξ : E →L[ℝ] ℝ) (mfderiv 𝓘(ℝ, Coord 3) I (A.chart ((pairCore P).indexAt p).index)
      (((pairCore P).indexAt p).toFun p) (EuclideanSpace.single μ 1))

set_option synthInstance.maxHeartbeats 100000 in
/-- The coefficients of the product of a section with a function. -/
theorem sectionValue_smulFun (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : PairSections P) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) :
    sectionValue P (contMDiffSections.smulFun f s) i x =
      f (A.chart i x) • sectionValue P s i x := by
  simp only [sectionValue, if_pos hx]
  exact (turn _ _).map_smul (f (A.chart i x)) (show PairFibre 3 from s.1 (A.chart i x))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The partial derivatives of a function read in a chart. -/
theorem pderiv_comp_chart (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (μ : Fin 3) :
    DifferentiableAt ℝ (fun y => f (A.chart i y)) x ∧
      pderiv μ (fun y => f (A.chart i y)) x = (mvfderiv I f (A.chart i x) : E →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single μ 1)) := by
  have hch := (A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)).mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (A.chart i x) :=
    f.contMDiff.contMDiffAt.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  refine ⟨mdifferentiableAt_iff_differentiableAt.1 (hf.comp x hch), ?_⟩
  have e := congrArg (fun L : Coord 3 →L[ℝ] ℝ => L (EuclideanSpace.single μ 1))
    (mfderiv_comp x hf hch)
  simp only [mfderiv_eq_fderiv] at e
  exact e

/-- The unperturbed Hessian on the product of a pair with a function. -/
theorem pairValue_freePart_smulFun (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (u z : pairForms P) {i : A.Index}
    (hz : ∀ y ∈ A.domain i, pairValue z.1 i y = f (A.chart i y) • pairValue u.1 i y)
    {x : Coord 3} (hx : x ∈ A.domain i) {q : M} (hq : A.chart i x = q) :
    pairValue (freePart g B z.1) i x = f q • pairValue (freePart g B u.1) i x +
      pairSymbol (g.gram i x) (fun μ => (mvfderiv I f q : E →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) x (EuclideanSpace.single μ 1)))
        (pairValue u.1 i x) := by
  subst hq
  have h0 : freePart g B (0 : FramePair A) = 0 := by
    simpa using freePart_smul_add g hA hB (pairForms P).zero_mem (pairForms P).zero_mem 1
  have hcoe : ∀ (v : pairForms P) y,
      v.1.1 i y = (pairValue v.1 i y).1 ∧ ∀ μ, v.1.2 i y μ = (pairValue v.1 i y).2 μ :=
    fun v y => ⟨(congrArg Subtype.val (skewPart_coe ⟨_, v.2.1.2.2.1 i y⟩)).symm,
      fun μ => (congrArg Subtype.val (skewPart_coe ⟨_, v.2.2.2.2.1 i y μ⟩)).symm⟩
  rw [pairValue_freePart_smul_add (g := g) (B := B) (z := z.1) u.2 (pairForms P).zero_mem hx
    (pderiv_comp_chart f hx 0).1
    (eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy => by
      rw [(hcoe z y).1, (hcoe u y).1, hz y hy]
      exact (add_zero _).symm)
    (eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy μ => by
      rw [(hcoe z y).2, (hcoe u y).2, hz y hy]
      exact (add_zero _).symm), h0,
    show pairValue (0 : FramePair A) i x = 0 from
      Prod.ext (map_zero _) (funext fun μ => map_zero _), add_zero]
  simp only [fun μ => (pderiv_comp_chart f hx μ).2]

/-- The operator on the product of a section with a function. -/
theorem freeOperator_smulFun (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B)
    (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : PairSections P) (p : M) :
    (freeOperator g hA hB (contMDiffSections.smulFun f s)).1 p =
      f p • (freeOperator g hA hB s).1 p + operatorSymbol P g p (mvfderiv I f p) (s.1 p) := by
  have hp := (pairCore P).mem_baseSet_at p
  have key := pairValue_freePart_smulFun g hA hB f (pairSectionsEquiv P s)
    (pairSectionsEquiv P (contMDiffSections.smulFun f s))
    (fun y hy => by rw [pairSectionsEquiv_apply, pairSectionsEquiv_apply,
      sectionValue_smulFun f s hy]) (((pairCore P).indexAt p).mapsTo hp)
    (((pairCore P).indexAt p).chart_toFun p hp)
  have h1 : pairValue (pairSectionsEquiv P s).1 ((pairCore P).indexAt p).index
      (((pairCore P).indexAt p).toFun p) = s.1 p :=
    (pairSectionsEquiv_apply P s _ _).trans ((sectionValue_toFun P s hp).trans
      ((pairCore P).coordChange_self _ p hp _))
  refine key.trans ?_
  exact congrArg (fun v : PairFibre 3 => (f p • (freeOperator g hA hB s).1 p : PairFibre 3) +
    operatorSymbol P g p (mvfderiv I f p) v) h1

/-- A section of the bundle of pairs multiplied by a power with exponent one. -/
theorem smulFun_pow_one (f : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : PairSections P) :
    contMDiffSections.smulFun (f ^ 1) s = contMDiffSections.smulFun f s := by
  rw [pow_one]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
/-- The unperturbed extended Hessian is elliptic of order one. -/
theorem isEllipticOperator_freeOperator (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) : IsEllipticOperator 1 (freeOperator g hA hB) := by
  refine ⟨fun f => ?_, operatorSymbol P g, fun p f hf s => ?_, fun p ξ hξ => ?_⟩
  · refine isDifferentialOperator_zero_iff.2 fun h s p => ?_
    have e : ∀ t : PairSections P, (commutatorFun (freeOperator g hA hB) f t).1 p =
        operatorSymbol P g p (mvfderiv I f p) (t.1 p) := fun t => by
      simp [commutatorFun, freeOperator_smulFun]
    rw [e, e]
    exact map_smul (operatorSymbol P g p (mvfderiv I f p)) (h p) (s.1 p)
  · rw [smulFun_pow_one, freeOperator_smulFun, hf, zero_smul, zero_add]
    simp
  · have hp := (pairCore P).mem_baseSet_at p
    set σ := (pairCore P).indexAt p
    refine bijective_pairSymbol (g.posDef_gram σ.index _ (σ.mapsTo hp)) fun h0 => hξ ?_
    set L := mfderiv 𝓘(ℝ, Coord 3) I (A.chart σ.index) (σ.toFun p)
    have hL := A.bijective_mfderiv σ.index _ (σ.mapsTo hp) (isFree_of_mem_domain (σ.mapsTo hp))
    have hz : (ξ : E →L[ℝ] ℝ).comp (L : Coord 3 →L[ℝ] E) = 0 := by
      refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
        fun μ => ?_)
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact congrFun h0 μ
    refine ContinuousLinearMap.ext fun (w : E) => ?_
    obtain ⟨v, rfl⟩ := hL.2 w
    exact congrArg (fun T : Coord 3 →L[ℝ] ℝ => T v) hz

end GaugeAnalysis

end
