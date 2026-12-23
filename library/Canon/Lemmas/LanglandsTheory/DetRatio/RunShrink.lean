import Canon.Lemmas.LanglandsTheory.DetRatio.LatticeShrink
import Canon.Lemmas.LanglandsTheory.DetRatio.RunClassBase
import Canon.Lemmas.LanglandsTheory.DetRatio.StageTransfer

/-!
# Shrinking the stage of a run

At two exponents the ratios of the two sides of a run are carried into each other along an
identification of classes under which the first member of an agreeing pair goes to the second.
Maps at the two stages of agreeing pairs that are sent to maps of classes so carried are carried
in the relative determinant.

## Main results

* `LanglandsTheory.exists_kerEquiv_runShrink`
* `LanglandsTheory.carries_powerStage`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open AlgebraicGeometry.DetCohomology
open LanglandsStatement.RankedDet LanglandsSpectral _root_.DetCohomology
open _root_.DetCohomology.Inclusion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {n n' n₀ : ChainNode B.chain.operation} (hL : L.Nonempty)
  (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀ L) {e e₂ : ℕ}

variable [(X ⊗ testScheme B.chain.algebra).left.IsSeparated]

omit [IsAlgClosed k] [(X ⊗ testScheme B.chain.algebra).left.IsSeparated] in
/-- The stages decrease with the exponent. -/
theorem powerStage_anti (he : e ≤ e₂) (hn : ChainNode.AgreesOff n n' L) :
    powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e₂ ≤
      powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e :=
  inf_le_inf_left _ (Submodule.comap_mono
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right he)))

omit [(X ⊗ testScheme B.chain.algebra).left.IsSeparated] in
/-- The class at the smaller exponent comes from that at the larger. -/
theorem classFactor_runClassLinear (he : e ≤ e₂) (t : B.chain.SectionsOn L n') :
    runClassLinear f hL h h' e t =
      classFactor (runSide f hL h) (runSide f hL h') (adjointComodule k H) (runBase B) he
        (runClassLinear f hL h h' e₂ t) :=
  rfl

/-- **The ratios at two exponents are carried into each other**, an agreeing pair giving
identified classes. -/
theorem exists_kerEquiv_runShrink (hn : ChainNode.AgreesOff n n' L) (he : e ≤ e₂) {e' e₂' : ℕ}
    (hl : (runSide f hL h).IsLattice (runSide f hL h') (adjointComodule k H) e e')
    (hl₂ : (runSide f hL h).IsLattice (runSide f hL h') (adjointComodule k H) e₂ e₂')
    {U₀ U₁ : X.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤) :
    ∃ ε : LinearMap.ker (classFactor (runSide f hL h) (runSide f hL h) (adjointComodule k H)
          (runBase B) he) ≃ₗ[Γ((testScheme B.chain.algebra).left, (runBase B).1)]
        LinearMap.ker (classFactor (runSide f hL h) (runSide f hL h') (adjointComodule k H)
          (runBase B) he),
      (∀ p ∈ powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e, ∀ a,
        Subtype.val a = runClassLinear f hL h h e₂ p.1 →
          Subtype.val (ε a) = runClassLinear f hL h h' e₂ p.2) ∧
      ∀ {r m : ℕ}
        (_ : Module.Basis (Fin m) Γ((testScheme B.chain.algebra).left, (runBase B).1)
          (LinearMap.ker (classFactor (runSide f hL h) (runSide f hL h) (adjointComodule k H)
            (runBase B) he)))
        (a : Res (latticeDiff (runDiscSquare f L n₀) (runSide f hL h) (adjointComodule k H) e
          (runBase B) U₀ U₁))
        (a'' : Res (latticeDiff (runDiscSquare f L n₀) (runSide f hL h) (adjointComodule k H) e₂
          (runBase B) U₀ U₁))
        (b : Res (pairDiff (bundle (runSide f hL h) (adjointComodule k H)) (runBase B).1
          U₀.1 U₁.1))
        (b' : Res (pairDiff (bundle (runSide f hL h') (adjointComodule k H)) (runBase B).1
          U₀.1 U₁.1))
        (β : Module.Basis (Fin r) Γ((testScheme B.chain.algebra).left, (runBase B).1)
          (ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h)
            (adjointComodule k H) e (runBase B)))
        (β' : Module.Basis (Fin r) Γ((testScheme B.chain.algebra).left, (runBase B).1)
          (ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h')
            (adjointComodule k H) e (runBase B)))
        (γ : Module.Basis (Fin (r + m)) Γ((testScheme B.chain.algebra).left, (runBase B).1)
          (ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h)
            (adjointComodule k H) e₂ (runBase B)))
        (γ' : Module.Basis (Fin (r + m)) Γ((testScheme B.chain.algebra).left, (runBase B).1)
          (ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h')
            (adjointComodule k H) e₂ (runBase B))),
        CarriesWedge (classFactor (runSide f hL h) (runSide f hL h) (adjointComodule k H)
            (runBase B) he)
          (classFactor (runSide f hL h) (runSide f hL h') (adjointComodule k H) (runBase B) he) ε
          (ratioMap (latticeClasses hcov (isLattice_self (runSide f hL h) (adjointComodule k H) e))
            (latticeClasses hcov hl) a b b' β β')
          (ratioMap (latticeClasses hcov (isLattice_self (runSide f hL h) (adjointComodule k H) e₂))
            (latticeClasses hcov hl₂) a'' b b' γ γ') := by
  obtain ⟨ε, hε, hr⟩ := exists_kerEquiv_carriesWedge (W := runBase B) hcov hl hl₂ he
  refine ⟨ε, fun p hp a ha => hε _ _ a ?_ ha, hr⟩
  exact (runGlobal_mem_partners_iff f (hL := hL) h h' hn p.1 p.2).2 hp.1

omit [(X ⊗ testScheme B.chain.algebra).left.IsSeparated] in
/-- **Maps at the two stages sent to carried maps of classes are carried.** -/
theorem carries_powerStage (hn : ChainNode.AgreesOff n n' L) (he : e ≤ e₂) {r m : ℕ}
    (hs : IsStage B.chain.algebra (B.chain.graphsSumIdeal L) (B.chain.agreeing hn)
      (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e) r)
    (ht : IsStage B.chain.algebra (B.chain.graphsSumIdeal L) (B.chain.agreeing hn)
      (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e₂) (r + m))
    {ε : LinearMap.ker (classFactor (runSide f hL h) (runSide f hL h) (adjointComodule k H)
          (runBase B) he) ≃ₗ[Γ((testScheme B.chain.algebra).left, (runBase B).1)]
        LinearMap.ker (classFactor (runSide f hL h) (runSide f hL h') (adjointComodule k H)
          (runBase B) he)}
    (hε : ∀ p ∈ powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e, ∀ a,
      Subtype.val a = runClassLinear f hL h h e₂ p.1 →
        Subtype.val (ε a) = runClassLinear f hL h h' e₂ p.2)
    {φ ψ φ' ψ'}
    (hφ : SendsTo (n := r) (K := powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e)
      (runClassLinear f hL h h e) (runClassLinear f hL h h' e) φ φ')
    (hψ : SendsTo (n := r + m)
      (K := powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e₂)
      (runClassLinear f hL h h e₂) (runClassLinear f hL h h' e₂) ψ ψ')
    (hc : CarriesWedge (classFactor (runSide f hL h) (runSide f hL h) (adjointComodule k H)
        (runBase B) he)
      (classFactor (runSide f hL h) (runSide f hL h') (adjointComodule k H) (runBase B) he) ε
      φ' ψ') :
    Carries (⟨(_, r), hs⟩ : Stage B.chain.algebra (B.chain.graphsSumIdeal L)
      (B.chain.agreeing hn)) ⟨(_, r + m), ht⟩ φ ψ := by
  refine carries_of_carriesWedge bijective_runParamHom ht
    (surjective_runClass f (hL := hL) h h' e₂) (classFactor_runClassLinear f hL h h he)
    (classFactor_runClassLinear f hL h h' he)
    (fun z hz => (runClass_eq_zero f (hL := hL) h h' hn e₂ z).1 hz) (fun p hp => ?_) hε hφ hψ hc
  refine (runClass_eq_zero f (hL := hL) h h (agreesOff_refl n L) e p.1).2 ?_
  exact ⟨(p.1, p.1), ⟨rfl, hp.2⟩, rfl⟩

end LanglandsTheory

end
