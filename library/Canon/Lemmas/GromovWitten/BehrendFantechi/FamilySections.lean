/-
The sections of the obstruction sheaf of an algebraic family of stable maps are continuous.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.EtaleCoordinates
import Canon.Lemmas.GromovWitten.BehrendFantechi.ExpansionLimit
import Canon.Lemmas.GromovWitten.BehrendFantechi.FibreDerivative
import Canon.Lemmas.GromovWitten.BehrendFantechi.FibreFunctionals
import Canon.Lemmas.GromovWitten.BehrendFantechi.PrincipalClass
import Canon.Lemmas.GromovWitten.PointSurface.ObstructionTotalSpace

/-!
# The obstruction sheaf of an algebraic family of stable maps

Let `π : C ⟶ Spec A` and `f : C ⟶ ℙ¹` be a family of stable maps of complex curves.  An element of
`R¹π_* f^* O(-1)` has a value in `H¹(C_p, f_p^* O(-1))` for every complex point `p` of `Spec A`.
These values are points of the bundle `ObstructionBundle` over the space of stable maps of nodal
Riemann surfaces.  They depend continuously on `p`.

## Main results

* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.continuous_ofClasses`
* `GromovWitten.FixedMaps.StableMap.exists_isExpansion`: elements of `R¹π_* f^* O(-1)` give the
  expansions of the differentials on all fibres.
-/

open AlgebraicGeometry CategoryTheory Limits Filter Function Set Topology StableMappingClass.Moduli
open AlgebraicGeometry.Scheme.Modules (baseToSections cohomologyModule)
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open FurtherTheory.AnalyticPoints FurtherNotions.StableMap StatementNotions.SchemePoints
open RiemannSurface (branches)
open StatementNotions.GromovWitten (IsStableFamily)
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] Algebra.pointTopology sphereChartedSpace sphere_isManifold
  sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}} {π : C ⟶ Spec (CommRingCat.of A)}
  {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ} [∀ X : Scheme.{0}, HasDerivedCategory.{1} X.Modules]
  [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)] [HasDerivedCategory.{1} (ModuleCat.{0} A)]

/-- **Elements of `R¹π_* f^* O(-1)` give the expansions of the differentials** on all fibres of a
family, near each point of a fibre that is no node. -/
theorem exists_isExpansion (h : IsStableFamily π f g d) (hd : 0 < d) {p₀ : A →ₐ[ℂ] ℂ}
    {F₀ : StableMap g 0 d} {q₀ : _} (h₀ : IsPointMap (lineHom (fibreMap π f p₀)) F₀ q₀)
    {y : F₀.curve.carrier} (hy : y ∉ branches F₀.curve.node) :
    ∃ (b : Bool) (O : Set (analyticPoints (totalSpace π))) (T : analyticPoints (totalSpace π) → ℂ)
      (n : ℕ → ℕ) (a : ∀ k, Fin (n k) → analyticPoints (totalSpace π) → ℂ)
      (x : ∀ k, Fin (n k) → cohomologyModule π (pullbackTautologicalLine f) 1),
      F₀.toFun y ≠ framePole b ∧ IsOpen O ∧
        map (fibreInclusion (isPullback_fibre h p₀)) (q₀ y) ∈ O ∧ ContinuousOn T O ∧
          (∀ k s, ContinuousOn (a k s) O) ∧
            deriv ((T ∘ fun y => map (fibreInclusion (isPullback_fibre h p₀)) (q₀ y)) ∘
              (chartAt ℂ y).symm) (chartAt ℂ y y) ≠ 0 ∧
              ∀ {p : A →ₐ[ℂ] ℂ} {F : StableMap g 0 d} {q : _}
                (hq : IsPointMap (lineHom (fibreMap π f p)) F q),
                IsExpansion (fun y => map (fibreInclusion (isPullback_fibre h p)) (q y))
                  ((hq.classEquiv (h.isStableMap p)).toLinearMap.comp
                    (lineCohomologyPullback π _ _ (isPullback_fibre h p).w rfl)) b O T a x := by
  have := h.isProper
  have := h.flat
  have (p : A →ₐ[ℂ] ℂ) : IsProper (Over.mk ((fibreMap π f p).hom ≫ (projectiveLine ℂ).hom)).hom :=
    (h.isStableMap p).isProper
  obtain ⟨b, hb⟩ := exists_ne_framePole (F₀.toFun y)
  obtain ⟨V, T, hV, hVf, hyV, hT⟩ := h₀.exists_etale_coordinate h hd hy hb
  choose n a x hx using exists_sum_lineCohomologyPullback_eq h.comp_hom hV hVf hT
  have hc (s : Γ(C, V)) : ContinuousOn (fun e : analyticPoints (totalSpace π) => evalOrZero s e)
      (pointsIn (X := totalSpace π) V) :=
    continuousOn_iff_continuous_domRestrict.2 ((continuous_evalHom (X := totalSpace π) s).congr
      fun e => (StatementNotions.evalOrZero_of_mem (X := totalSpace π) s e.2).symm)
  refine ⟨b, _, fun e => evalOrZero T e, n, fun k s e => evalOrZero (a k s) e, x, hb,
    isOpen_pointsIn _, hyV, hc T, fun k s => hc _,
    h₀.isPointSurface.deriv_fibre_ne_zero (h.isStableMap p₀).exists_etale _ hV hT hyV,
    fun {p F q} hq => ⟨fun y hy =>
      ((isFibreSurface_of_isPointMap h hq).mdifferentiableAt T hy).mdifferentiableWithinAt,
      fun k y hy => hx k (h.isStableMap p).exists_etale _ rfl hq
        (hq.isPointSurface.notMem_branches_fibre (h.isStableMap p).exists_etale _ hV hT hy) hy⟩⟩

/-- **The sections of the obstruction sheaf of a family are continuous**: the values of elements of
`R¹π_* f^* O(-1)` on the fibres are a continuous family of points of the bundle. -/
theorem ObstructionBundle.continuous_ofClasses (h : IsStableFamily π f g d) (hd : 0 < d) {ι : Type}
    [Finite ι] (x : ι → cohomologyModule π (pullbackTautologicalLine f) 1) :
    Continuous fun p : A →ₐ[ℂ] ℂ => ofClasses (φ := fibreMap π f p) (h.isStableMap p) fun i =>
      lineCohomologyPullback π _ _ (isPullback_fibre h p).w rfl (x i) := by
  have := h.finiteType
  have := h.isProper
  have := (h.cohomology hd).2.1
  have : FirstCountableTopology (A →ₐ[ℂ] ℂ) := by
    obtain ⟨m, a, ha⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 h.finiteType
    exact (Algebra.isClosedEmbedding_generators ha).isInducing.firstCountableTopology
  refine continuous_iff_seqContinuous.2 fun p p₀ hp => ?_
  obtain ⟨F₀, q₀, h₀⟩ := exists_isPointMap (φ := lineHom (fibreMap π f p₀)) (h.isStableMap p₀)
  choose F q hF using fun k => exists_isPointMap (φ := lineHom (fibreMap π f (p k)))
    (h.isStableMap (p k))
  obtain ⟨u, y, H₀, hu⟩ := F₀.exists_numbersFibres hd (finite_singleton OnePoint.infty)
  obtain ⟨N, X, H, i, L, hi⟩ := exists_isNearLimit_of_tendsto h hd hp h₀ hF H₀ hu
  obtain ⟨z₀, hz₀⟩ := OnePoint.ne_infty_iff_exists.1 (hu 0)
  have key := tendsto_mk_of_isExpansion (A := A) hd H₀ H hz₀.symm L
    (isFibreSurface_of_isPointMap h h₀).continuous
    (fun k => (isFibreSurface_of_isPointMap h (hF (k + N))).continuous) hi (p₀ := p₀)
    (fun a => (((continuous_apply a).comp continuous_induced_dom).tendsto p₀).comp
      (hp.comp (tendsto_add_atTop_nat N)))
    (v := fun k => ((hF (k + N)).classEquiv (h.isStableMap _)).toLinearMap.comp
      (lineCohomologyPullback π _ _ (isPullback_fibre h (p (k + N))).w rfl))
    (v₀ := (h₀.classEquiv (h.isStableMap _)).toLinearMap.comp
      (lineCohomologyPullback π _ _ (isPullback_fibre h p₀).w rfl))
    (fun ν => ?_) (S := branches F₀.curve.node) ((finite_range _).union (finite_range _))
    (fun y hy => ?_) x
  · refine (tendsto_add_atTop_iff_nat N).1 ((key.congr fun k => ?_).trans_eq (congrArg 𝓝 ?_))
    · exact (ofClasses_eq_mk (h.isStableMap (p (k + N))) (hF (k + N)) _).symm
    · exact (ofClasses_eq_mk (h.isStableMap p₀) h₀ _).symm
  · have := F₀.curve.compactSpace
    have := finite_lineForms (l := 1) F₀.mdifferentiable F₀.toFun_node
    obtain ⟨δ, hδ⟩ := exists_eq_lineCohomologyPullback h hd (isPullback_fibre h p₀) rfl ν
    refine ⟨(Module.evalEquiv ℂ _).symm (δ ∘ₗ (h₀.classEquiv (h.isStableMap p₀)).symm.toLinearMap),
      fun x => (hδ x).trans (.trans ?_ (Module.apply_evalEquiv_symm_apply ℂ _ _ _).symm)⟩
    exact congrArg δ (LinearEquiv.symm_apply_apply _ _).symm
  · obtain ⟨b, O, T, n, a, m, hb, hO, hyO, hT, ha, hT', hm⟩ := exists_isExpansion h hd h₀ hy
    exact ⟨b, O, T, n, a, m, hb, hO, hyO, hT, ha, hT', hm h₀, fun k => hm (hF (k + N))⟩

end GromovWitten.FixedMaps.StableMap
