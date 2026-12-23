import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Forget

/-!
# The roots of runs on a slice of the transport

On a slice of the transport of chains every run of the source operation has a line, its relative
determinant, and a point of the slice of the transport of chains with roots carries a square root
of it.

## Main definitions

* `LanglandsTheory.Hecke.runLineOn`: the line of a run;
* `LanglandsTheory.Hecke.sliceRoots`: the roots, as a family under `sliceForget`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hinv : ∀ (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (D : RootSet A.operation),
    Module.Invertible A.algebra (A.RunDet D))
  (hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation}
    (h : RootSet.IsComap f.operation D E),
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x)
  (hR : ∀ (a : RootedChainPoint.{u, u + 1} k H X) {d : OperationWithAlgebra k}
    (f : (RootedChainPoint.toBase k H X).obj a ⟶ d),
    ∃ (b : RootedChainPoint.{u, u + 1} k H X) (φ : a ⟶ b),
      (RootedChainPoint.toBase k H X).IsHomLift f φ)
  (hR' : ∀ {a b c : RootedChainPoint.{u, u + 1} k H X} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (RootedChainPoint.toBase k H X).obj b ⟶ (RootedChainPoint.toBase k H X).obj c),
    (RootedChainPoint.toBase k H X).map φ ≫ w = (RootedChainPoint.toBase k H X).map g →
      ∃! χ : b ⟶ c, (RootedChainPoint.toBase k H X).map χ = w ∧ φ ≫ χ = g)
  (hC : ∀ (a : ChainPoint.{u, u + 1} X (hopfGroup k H)) {d : OperationWithAlgebra k}
    (f : (chainBase k H X).obj a ⟶ d),
    ∃ (b : ChainPoint.{u, u + 1} X (hopfGroup k H)) (φ : a ⟶ b),
      (chainBase k H X).IsHomLift f φ)
  (hC' : ∀ {a b c : ChainPoint.{u, u + 1} X (hopfGroup k H)} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (chainBase k H X).obj b ⟶ (chainBase k H X).obj c),
    (chainBase k H X).map φ ≫ w = (chainBase k H X).map g →
      ∃! χ : b ⟶ c, (chainBase k H X).map χ = w ∧ φ ≫ χ = g)
  {ρ σ : FactorisationOperation.{u + 1}} (f : ρ ⟶ σ)

/-- The square of a root, as a pairing. -/
def squarePairing (A : RootedChainPoint.{u, u + 1} k H X) (D : RootSet A.chain.operation) :
    A.root D →ₗ[A.chain.algebra] A.root D →ₗ[A.chain.algebra] A.chain.RunDet D :=
  TensorProduct.curry (A.square D)

/-- The pairing of a root is surjective. -/
theorem surjective_squarePairing (A : RootedChainPoint.{u, u + 1} k H X)
    (D : RootSet A.chain.operation) :
    Function.Surjective (TensorProduct.lift (squarePairing A D)) := by
  rw [show TensorProduct.lift (squarePairing A D) = A.square D from
    TensorProduct.ext' fun _ _ => rfl]
  exact (A.square_bijective D).surjective

section General

variable {M : ∀ A : ChainPoint.{u, u + 1} X (hopfGroup k H),
    RootSet A.operation → ModuleCat.{u} A.algebra}
  (hM : ∀ A D, Module.Invertible A.algebra (M A D))
  (m : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation},
    RootSet.IsComap g.operation D E → (M A D →ₛₗ[g.map.hom.toRingHom] M B E))
  (hspan : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap g.operation D E),
    Submodule.span B.algebra (Set.range (m g h)) = ⊤)
  (hid : ∀ {A : ChainPoint.{u, u + 1} X (hopfGroup k H)} {D : RootSet A.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) (x : M A D),
    m (ChainPoint.Hom.id A) h x = x)
  (hcomp : ∀ {A B C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : ChainPoint.Hom A B)
    (g' : ChainPoint.Hom B C) {D : RootSet A.operation} {E : RootSet B.operation}
    {F : RootSet C.operation} (h : RootSet.IsComap g.operation D E)
    (h' : RootSet.IsComap g'.operation E F)
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp g g').operation D F) (x : M A D),
    m (ChainPoint.Hom.comp g g') h'' x = m g' h' (m g h x))

/-- A line at the runs of chains, on a slice of the transport of chains. -/
def sliceLine (v : ChainFibre k H X σ) (D : RootSet ρ) :
    StackLine (sliceTotal (operationTransport (chainBase k H X) hC hC' f) v) where
  module z := M z.1.1 (runAt z.1 D)
  invertible z := hM z.1.1 (runAt z.1 D)
  map φ := (m φ.1.1 (isComap_runAt φ.1 D)).toAddMonoidHom
  map_smul φ r x := (m φ.1.1 (isComap_runAt φ.1 D)).map_smulₛₗ r x
  span_range_map φ := hspan φ.1.1 (isComap_runAt φ.1 D)
  map_id z x := hid (isComap_runAt (𝟙 z.1) D) x
  map_comp φ ψ x := hcomp φ.1.1 ψ.1.1 (isComap_runAt φ.1 D) (isComap_runAt ψ.1 D)
    (isComap_runAt (φ.1 ≫ ψ.1) D) x

/-- Roots at the runs of chains with roots, with a pairing to a line at the runs of chains, on a
slice of the transport of chains with roots. -/
def sliceFamily
    (sq : ∀ (A : RootedChainPoint.{u, u + 1} k H X) (D : RootSet A.chain.operation),
      A.root D →ₗ[A.chain.algebra] A.root D →ₗ[A.chain.algebra] M A.chain D)
    (hsq : ∀ A D, Function.Surjective (TensorProduct.lift (sq A D)))
    (hnat : ∀ {A B : RootedChainPoint.{u, u + 1} k H X} (φ : A ⟶ B)
      {D : RootSet A.chain.operation} {E : RootSet B.chain.operation}
      (h : RootSet.IsComap φ.chain.operation D E) (x y : A.root D),
      m φ.chain h (sq A D x y) = sq B E (φ.root h x) (φ.root h y))
    (v : RootedFibre k H X σ) :
    RootFamily (sliceForget hR hR' hC hC' f v)
      (sliceLine hC hC' f hM m hspan hid hcomp (forgetObj v)) where
  root D z :=
    RootAt.mk (z.1.1.root (runAt (forgetObj z.1) D)) (z.1.1.invertible _)
      (sq z.1.1 _) (hsq z.1.1 _)
  map D {_ _} φ := (φ.1.1.root (isComap_runAt (forgetMap φ.1) D)).toAddMonoidHom
  map_smul D {_ _} φ r x := (φ.1.1.root (isComap_runAt (forgetMap φ.1) D)).map_smulₛₗ r x
  map_square D {_ _} φ x y := hnat φ.1.1 (isComap_runAt (forgetMap φ.1) D) x y
  map_id D z x := z.1.1.rootCast_rfl (RootSet.isComap_id_iff.1
    (isComap_runAt (forgetMap (𝟙 z.1)) D)) x
  map_comp D {_ _ _} φ ψ x :=
    RootedChainPoint.Hom.comp_root φ.1.1 ψ.1.1 (isComap_runAt (forgetMap (φ.1 ≫ ψ.1)) D)
      (isComap_runAt (forgetMap φ.1) D) (isComap_runAt (forgetMap ψ.1) D) x

end General

/-- **The line of a run on a slice of the transport of chains.** -/
def runLineOn (v : ChainFibre k H X σ) (D : RootSet ρ) :
    StackLine (sliceTotal (operationTransport (chainBase k H X) hC hC' f) v) :=
  sliceLine hC hC' f (M := fun A D => A.RunDet D) hinv (fun {_ _} g {_ _} h => runPush hpush g h)
    (fun {_ _} g {_ _} h => span_runPush hpush g h) (fun {_ _} h x => runPush_id hpush h x)
    (fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm) v D

/-- **The roots of runs on a slice of the transport of chains with roots.** -/
def sliceRoots (v : RootedFibre k H X σ) :
    RootFamily (sliceForget hR hR' hC hC' f v)
      (runLineOn hinv hpush hC hC' f (forgetObj v)) :=
  sliceFamily hR hR' hC hC' f (M := fun A D => A.RunDet D) hinv
    (fun {_ _} g {_ _} h => runPush hpush g h)
    (fun {_ _} g {_ _} h => span_runPush hpush g h) (fun {_ _} h x => runPush_id hpush h x)
    (fun {_ _ _} _ g' {_ _ _} _ h' h'' x => (runPush_comp hpush g' h' rfl h'' x).symm)
    squarePairing surjective_squarePairing
    (fun {_ _} φ {_ _} h x y => (square_root hpush φ h x y).symm) v

end LanglandsTheory.Hecke
