import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.CurveTransport
import Canon.Lemmas.LanglandsSpectral.HK.HeckeOutputs

/-!
# Pushes of the module from transports of chains on the curve

The chains of all outputs over an operation with the module as output are the chains on the curve
with roots, compatibly with transports.  So their transports along maps of such operations to
operations with one cut are universally left adjointable with those of chains without roots.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_moduleTransport`
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_modulePush`: the pushes of the module.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! χ' : b ⟶ c, (HeckeChain.toBase χ hχ).map χ' = w ∧ φ ≫ χ' = g)

omit [CharZero k] in
/-- Chains on the curve as chains of all outputs keep operations and algebras. -/
theorem inclLeft_comp_toBase :
    (Collage.inclLeft : RootedGlobalChain.{u, u + 1} L ⥤ HeckeChain χ hχ) ⋙
        HeckeChain.toBase χ hχ =
      rootedCurveBase L ⋙ ModuleOperation.toOperation.prod (𝟭 _) :=
  rfl

/-- The chains on the curve with roots over an operation among those of all outputs. -/
abbrev curveInclusion (ρ : ModuleOperation.{u + 1}) :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ
      (operationFibre (HeckeChain.toBase χ hχ) hlift hfac
        (ModuleOperation.toOperation.obj ρ)).toBasedCategory :=
  fibreFunctor Collage.inclLeft ModuleOperation.toOperation (inclLeft_comp_toBase χ hχ)
    (rootedCurveBase_exists_lift L) (rootedCurveBase_existsUnique_factor L) hlift hfac ρ

omit [CharZero k] in
/-- **Over an operation with the module as output the chains are those on the curve with roots.** -/
theorem isEquivalence_fiber_curveInclusion (ρ : ModuleOperation.{u + 1}) (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (curveInclusion χ hχ hlift hfac ρ) R)).IsEquivalence := by
  let E := Functor.Fiber.inducedFunctor
    (fiberInclusion_comp_eq (curveInclusion χ hχ hlift hfac ρ) R)
  have : E.Faithful := ⟨fun h => Subtype.ext (Subtype.ext
    (congrArg Subtype.val (congrArg Subtype.val h) :))⟩
  have : ModuleOperation.toOperation.{u + 1}.Faithful := ⟨fun h => h⟩
  have : E.Full := ⟨fun {a b} m => by
    let m₀ : a.1.1 ⟶ b.1.1 := m.1.1
    have hop : ((rootedCurveBase L).map m₀).1 = eqToHom (a.1.2.trans b.1.2.symm) :=
      ModuleOperation.toOperation.map_injective
        ((fiber_map_fst (HeckeChain.toBase χ hχ) m.1).trans
          (eqToHom_map ModuleOperation.toOperation (a.1.2.trans b.1.2.symm)).symm)
    let m₁ : a.1 ⟶ b.1 := ⟨m₀, IsHomLift.of_fac' _ _ _ a.1.2 b.1.2 (hop.trans (by simp))⟩
    exact ⟨⟨m₁, IsHomLift.of_fac' _ _ _ a.2 b.2
      (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ m.1 m.2)⟩, Subtype.ext (Subtype.ext rfl)⟩⟩
  have : E.EssSurj := ⟨fun z => by
    obtain ⟨⟨c, hc⟩, hR⟩ := z
    rcases c with A | B | s
    · have hA : A.chain.operation = ρ := by
        have h : A.chain.operation.toOperationObj = ρ.toOperationObj := hc
        revert h
        generalize A.chain.operation = τ
        intro h
        obtain ⟨τ₁, τ₂, τ₃⟩ := τ
        obtain ⟨ρ₁, ρ₂, ρ₃⟩ := ρ
        simp only [ModuleOperation.toOperationObj] at h
        cases h
        rfl
      exact ⟨⟨⟨A, hA⟩, hR⟩, ⟨Iso.refl _⟩⟩
    · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom hc)).elim
    · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom hc)).elim⟩
  exact { }

include hlift hfac in
/-- **Transports of the module are universally left adjointable** with those of chains on the
curve without roots, to operations with one cut. -/
theorem isUniversallyLeftAdjointable_moduleTransport {ρ σ : ModuleOperation.{u + 1}}
    [Subsingleton (GlobalCut σ)] (c : GlobalCut σ) (f : ρ ⟶ σ)
    (hdesc : ∀ a : (curveFibre X (hopfGroup k H) ρ).obj,
      IsReduced ((curveFibre X (hopfGroup k H) ρ).p.obj a) →
      ∃ v : (curveFibre X (hopfGroup k H) ρ).obj, Nonempty (v ⟶ a) ∧
        Algebra.FiniteType k ((curveFibre X (hopfGroup k H) ρ).p.obj v) ∧
        IsReduced ((curveFibre X (hopfGroup k H) ρ).p.obj v))
    (hU : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (curveTransport X (hopfGroup k H) f))) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) hlift hfac
        (ModuleOperation.toOperation.map f))) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hI : ∀ ρ, Prestack.IsPointwiseEquivalence
      (ClassicalPrestack.deRhamMap (curveInclusion χ hχ hlift hfac ρ)) := fun ρ =>
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
      fun R _ => isEquivalence_fiber_curveInclusion χ hχ hlift hfac ρ R
  have h₁ : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      ((rootedCurveTransport L f).comp (curveInclusion χ hχ hlift hfac σ))) := by
    rw [deRhamMap_comp]
    exact Prestack.IsUniversallyLeftAdjointable.comp
      (fun A t => (isUniversallyLeftAdjointable_rootedCurveTransport c f hdesc
        hU).isLeftAdjointableAt_field _)
      (isUniversallyLeftAdjointable_of_isPointwiseEquivalence (hI σ))
  have h₂ := isUniversallyLeftAdjointable_deRhamMap_congr
    (fibreTransportIso Collage.inclLeft ModuleOperation.toOperation (inclLeft_comp_toBase χ hχ)
      (rootedCurveBase_exists_lift L) (rootedCurveBase_existsUnique_factor L) hlift hfac f)
    (fun a => map_fibreTransportIso_hom Collage.inclLeft ModuleOperation.toOperation
      (inclLeft_comp_toBase χ hχ) (rootedCurveBase_exists_lift L)
      (rootedCurveBase_existsUnique_factor L) hlift hfac f a) h₁
  refine Prestack.isUniversallyLeftAdjointable_iff_forall.2 fun A t => ?_
  exact (Prestack.hasKeptUniversalArrows_comp_iff (hI ρ)
    (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ) hlift hfac
      (ModuleOperation.toOperation.map f))) t).1
    (Prestack.isUniversallyLeftAdjointable_iff_forall.1 h₂ A t)

/-- An identity operation with the module as output has only the cut after nothing. -/
theorem subsingleton_globalCut_id (b : HeckeActionOperad.{u + 1}) :
    Subsingleton (GlobalCut (⟨b, b, 𝟙 b⟩ : ModuleOperation.{u + 1})) :=
  ⟨fun m n => Subtype.ext (GlobalNode.ext
    (Set.Subset.antisymm (fun _ ha => (Bool.false_ne_true (m.1.inputs_subset ha).1).elim)
      fun _ ha => (Bool.false_ne_true (n.1.inputs_subset ha).1).elim)
    (m.2.trans n.2.symm))⟩

include hlift hfac in
/-- **The pushes of the module**: the hypothesis on pushes with the module as output from that on
transports of chains on the curve without roots. -/
theorem isUniversallyLeftAdjointable_modulePush
    (hdesc : ∀ (ρ : ModuleOperation.{u + 1}) (a : (curveFibre X (hopfGroup k H) ρ).obj),
      IsReduced ((curveFibre X (hopfGroup k H) ρ).p.obj a) →
      ∃ v : (curveFibre X (hopfGroup k H) ρ).obj, Nonempty (v ⟶ a) ∧
        Algebra.FiniteType k ((curveFibre X (hopfGroup k H) ρ).p.obj v) ∧
        IsReduced ((curveFibre X (hopfGroup k H) ρ).p.obj v))
    (hU : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
      (f : (⟨a, b, h⟩ : ModuleOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b⟩), f.pre = h → f.post = 𝟙 b →
        Prestack.IsUniversallyLeftAdjointable
          (ClassicalPrestack.deRhamMap (curveTransport X (hopfGroup k H) f)))
    {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
    (f : (ModuleOperation.toOperationObj ⟨a, b, h⟩) ⟶ ModuleOperation.toOperationObj ⟨b, b, 𝟙 b⟩)
    (h₁ : f.pre = h) (h₂ : f.post = 𝟙 b) :
    Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
      (operationTransport (HeckeChain.toBase χ hχ) hlift hfac f)) :=
  have := subsingleton_globalCut_id b
  isUniversallyLeftAdjointable_moduleTransport χ hχ hlift hfac
    (ρ := ⟨a, b, h⟩) (σ := ⟨b, b, 𝟙 b⟩)
    ⟨⟨∅, ∅, Set.empty_subset _, fun _ _ _ hb => hb.elim⟩, rfl⟩ f (hdesc _) (hU h f h₁ h₂)

end LanglandsTheory.Hecke

end
