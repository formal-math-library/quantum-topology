import Canon.Lemmas.LanglandsTheory.ColourChains.GlobalMorphisms
import Canon.Lemmas.LanglandsTheory.Hecke.CurveFibres
import Canon.Lemmas.LanglandsTheory.Hecke.FirstColour
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepExtension
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BottomModification
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.CurvePushes
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.TargetAdjointable

/-!
# Chains on the curve descend

Where no Hecke colour acts a chain on the curve is that of its bundle at the start, which comes
from an algebra of finite type with the tuple of points.  Splitting off the first colour that acts
reduces the other chains to this case, as soon as modifications below node extensions give chains.
Transports along pushes of the module are then universally left adjointable.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*,
Section 4.

## Main results

* `LanglandsTheory.Hecke.exists_descended_curveFibre_of_no_acting`
* `LanglandsTheory.Hecke.exists_descended_curveFibre`
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_curvePush_of_modifications`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry InfinityCat
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory.ColourChains (nodeι constantChain constantFst constantFst_restrict bundleHom
  restrictDomain_nodeι)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

section Bundle

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- Without modifications every bundle of a chain is the restriction of that at the start,
compatibly. -/
theorem exists_nodeMaps_to_cutBundle (A : GlobalChain.{u, u + 1} X G)
    (hA : ∀ n : GlobalNode A.operation, n.inputs = ∅) :
    ∃ eA : ∀ n : GlobalNode A.operation, MapOver (nodeι A.points n) (A.torsor n)
        (A.cutBundle (GlobalCut.start A.operation).1 (GlobalCut.start A.operation).2).torsor,
      ∀ {n n' : GlobalNode A.operation} (h : n ≤ n'),
        (A.restrict h).compOver (eA n) (restrictDomain_nodeι A.points h) = eA n' :=
  ⟨fun n => (A.restrict (start_le_of_inputs_eq_empty (hA n))).compOver
      (toCutBundle A (GlobalCut.start A.operation))
      (restrictDomain_nodeι A.points (start_le_of_inputs_eq_empty (hA n))),
    fun {_ _} h => SchemeTorsor.MapOver.ext ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (toCutBundle A (GlobalCut.start A.operation)).hom)
        (A.restrict_trans _ h)))⟩

end Bundle

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : HopfAlgebra.IsReductive k H)

include hG

/-- **Chains without acting Hecke colours descend**: the bundle at the start does, with the
points. -/
theorem exists_descended_curveFibre_of_no_acting {ρ : ModuleOperation.{u + 1}}
    (hρ : ModuleOperation.actingInputs ρ = ∅) (x : (curveFibre X (hopfGroup k H) ρ).obj)
    (hx : IsReduced x.1.algebra) :
    ∃ v : (curveFibre X (hopfGroup k H) ρ).obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k v.1.algebra ∧ IsReduced v.1.algebra := by
  obtain ⟨A, hA⟩ := x
  have hop : A.operation = ρ := hA
  have hin : ∀ n : GlobalNode A.operation, n.inputs = ∅ := fun n =>
    Set.subset_empty_iff.1 (n.inputs_subset.trans (by rw [hop, hρ]))
  obtain ⟨eA, heA⟩ := exists_nodeMaps_to_cutBundle A hin
  let y : (bunStack X (hopfGroup k H)).obj :=
    A.cutBundle (GlobalCut.start A.operation).1 (GlobalCut.start A.operation).2
  obtain ⟨a, φ, ha, -⟩ := BunG.exists_descend_bunStack X hG y
  obtain ⟨b, χ, c₀, hb, hb', hc⟩ := SatakeTheory.Hecke.exists_descend_with_tuple
    (bunStack X (hopfGroup k H)) X (ULift.{u} (Fin A.operation.tgt.size))
    (bunStack X (hopfGroup k H)).exists_lift φ ha hx fun i => A.points i.down
  let C : GlobalChain.{u, u + 1} X (hopfGroup k H) :=
    constantChain A.operation (fun i => c₀ ⟨i⟩) b.torsor
  have hp : ∀ i, A.points i =
      testHom χ.map ≫ C.points (ModuleOperation.labelMap (𝟙 A.operation) i) := fun i =>
    (hc ⟨i⟩).symm
  exact ⟨⟨C, hop⟩, ⟨⟨bundleHom (A := C) (B := A) (constantFst b.torsor)
      (fun h => constantFst_restrict b.torsor h) eA heA (𝟙 A.operation) χ.map hp χ.torsor,
    IsHomLift.of_fac' _ _ _ hop hA (by
      subst hop
      exact ((Category.id_comp _).trans (Category.id_comp _)).symm)⟩⟩, hb, hb'⟩

/-- **Chains on the curve descend** when modifications below node extensions give chains. -/
theorem exists_descended_curveFibre
    (hsurj : ∀ {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'}, IsNodeExtension o →
      ∀ {N : GlobalNode ρ'} (hN : IsLeastOverStart o N)
        (v : (curveFibre X (hopfGroup k H) ρ').obj) (A : CommAlgCat.{u} k),
        IsReduced A → ∀ M : Modification A (stepPoints N v) (stepBundle v).torsor,
          ∃ (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
            (e : (stepChain y).1.algebra = A),
            Modification.IsPush (eqToHom e).hom
              (stepModification hN.inputs_eq_empty hN.start_le y) M)
    (ρ : ModuleOperation.{u + 1}) (x : (curveFibre X (hopfGroup k H) ρ).obj)
    (hx : IsReduced x.1.algebra) :
    ∃ v : (curveFibre X (hopfGroup k H) ρ).obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k v.1.algebra ∧ IsReduced v.1.algebra := by
  induction n : (ModuleOperation.actingInputs ρ).ncard using Nat.strong_induction_on
    generalizing ρ with
  | _ n ih =>
    rcases (ModuleOperation.actingInputs ρ).eq_empty_or_nonempty with he | hne
    · exact exists_descended_curveFibre_of_no_acting hG he x hx
    · obtain ⟨a, ha, hmin⟩ := exists_first_acting hne
      exact exists_descended_curveFibre_nodeExtension hG (isNodeExtension_toLater a ha hmin)
        (isLeastOverStart_firstNode a ha hmin)
        (fun x' hx' => ih _ (n ▸ Set.ncard_lt_ncard (actingInputs_later_ssubset a ha)) _ x' hx' rfl)
        (hsurj (isNodeExtension_toLater a ha hmin) (isLeastOverStart_firstNode a ha hmin)) x hx

/-- **Transports along pushes of the module are universally left adjointable** when modifications
below node extensions give chains. -/
theorem isUniversallyLeftAdjointable_curvePush_of_modifications
    (hsurj : ∀ {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'}, IsNodeExtension o →
      ∀ {N : GlobalNode ρ'} (hN : IsLeastOverStart o N)
        (v : (curveFibre X (hopfGroup k H) ρ').obj) (A : CommAlgCat.{u} k),
        IsReduced A → ∀ M : Modification A (stepPoints N v) (stepBundle v).torsor,
          ∃ (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
            (e : (stepChain y).1.algebra = A),
            Modification.IsPush (eqToHom e).hom
              (stepModification hN.inputs_eq_empty hN.start_le y) M)
    {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
    (f : (⟨a, b, h⟩ : ModuleOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b⟩) (h₁ : f.pre = h)
    (h₂ : f.post = 𝟙 b) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (curveTransport X (hopfGroup k H) f)) :=
  isUniversallyLeftAdjointable_curvePush (fun _ ho _ hN =>
    isUniversallyLeftAdjointable_curveTransport_nodeExtension hG ho hN
      (fun x hx => exists_descended_curveFibre hG hsurj _ x hx) (hsurj ho hN)) h f h₁ h₂

end LanglandsTheory.Hecke
