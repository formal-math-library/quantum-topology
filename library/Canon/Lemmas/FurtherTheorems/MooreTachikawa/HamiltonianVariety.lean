/-
Correspondences as Hamiltonian varieties of two groups.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.MomentMap

/-!
# Correspondences as Hamiltonian varieties of two groups

## Main definitions

* `FurtherTheorems.MooreTachikawa.Correspondence.toAlgebra`: the Hamiltonian algebra of the two groups.
* `FurtherTheorems.MooreTachikawa.Correspondence.toVariety`: the same with the symplectic form and the
  scaling.
* `FurtherTheorems.MooreTachikawa.Correspondence.IsModel`: the variety with its symplectic form,
  actions and scaling, without the moment maps.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.exists_isModel`: a Hamiltonian variety with finitely
  many symplectic leaves and a scaling is a correspondence.
-/

noncomputable section

open TensorProduct HopfAlgebra GarsideBaxter.MooreTachikawa

namespace FurtherTheorems.MooreTachikawa.Correspondence

variable {G H : ComplexAlgebraicGroup}

/-- The Hamiltonian algebra of the two groups of a correspondence. -/
abbrev toAlgebra (X : Correspondence G H) :
    HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H) where
  carrier := X.carrier
  poisson := X.poisson
  action
    | .inl _ => X.source
    | .inr _ => X.target
  act_comm
    | .inl _, .inl _, h => absurd rfl h
    | .inl _, .inr _, _ => X.act_comm
    | .inr _, .inl _, _ => fun h g x ↦ (X.act_comm g h x).symm
    | .inr _, .inr _, h => absurd rfl h
  act_comoment
    | .inl _, .inl _, h => absurd rfl h
    | .inl _, .inr _, _ => X.source_comoment
    | .inr _, .inl _, _ => X.target_comoment
    | .inr _, .inr _, h => absurd rfl h

/-- The symplectic Hamiltonian algebra of the two groups of a correspondence. -/
abbrev toVariety (X : Correspondence G H) :
    HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H) True :=
  { X.toAlgebra with
    isSymplectic := fun _ ↦ X.isSymplectic
    scaling := fun _ ↦ X.scaling
    scale_act := fun
      | _, .inl _ => X.scale_source
      | _, .inr _ => X.scale_target
    scale_comoment := fun
      | _, .inl _ => X.scale_source_comoment
      | _, .inr _ => X.scale_target_comoment }

/-- The isomorphism `e` identifies the variety of a correspondence, with its symplectic form, its
two actions and its scaling, with a Hamiltonian algebra of the two groups that has a scaling `s`.
The moment maps may differ. -/
structure IsModel (X : Correspondence G H)
    (V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H)) (s : Scaling V.poisson)
    (e : X.carrier ≃ₐ[ℂ] V.carrier) : Prop where
  bracket : ∀ a b, e (X.poisson.bracket a b) = V.poisson.bracket (e a) (e b)
  source_act : ∀ g a, e (X.source.act g a) = (V.action (.inl ())).act g (e a)
  target_act : ∀ h a, e (X.target.act h a) = (V.action (.inr ())).act h (e a)
  scaling_act : ∀ t a, e (X.scaling.act t a) = s.act t (e a)

/-- A symplectic variety with finitely many symplectic leaves, with a Hamiltonian action of two
groups and with a scaling that commutes with them, is a correspondence, with the parts of weight two
of its moment maps. -/
theorem exists_isModel {V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H)}
    {s : Scaling V.poisson} (hV : V.poisson.IsHolomorphicSymplecticVariety)
    (hs : ∀ t i g x, s.act t ((V.action i).act g x) = (V.action i).act g (s.act t x))
    (hP : IsHolonomic V.poisson) :
    ∃ (X : Correspondence G H) (e : X.carrier ≃ₐ[ℂ] V.carrier), X.IsModel V s e := by
  have := hV.finiteType
  have := hV.isReduced
  let a : HamiltonianAction V.poisson G := V.action (.inl ())
  let b : HamiltonianAction V.poisson H := V.action (.inr ())
  have ha : ∀ t g x, s.act t (a.act g x) = a.act g (s.act t x) := fun t ↦ hs t (.inl ())
  have hb : ∀ t h x, s.act t (b.act h x) = b.act h (s.act t x) := fun t ↦ hs t (.inr ())
  have hab : ∀ g h x, a.act g (b.act h x) = b.act h (a.act g x) := fun g h x ↦
    V.act_comm (.inl ()) (.inr ()) (by simp) g h x
  exact ⟨{
    carrier := V.carrier
    poisson := V.poisson
    isSymplectic := hV
    isHolonomic := hP
    source := s.normalize a ha
    target := s.normalize b hb
    act_comm := hab
    source_comoment := act_comoment_eq (a := s.normalize a ha) (b := s.normalize b hb) hP hab ha
      fun t η ↦ s.act_weightTwo t _
    target_comoment := act_comoment_eq (a := s.normalize b hb) (b := s.normalize a ha) hP
      (fun h g x ↦ (hab g h x).symm) hb fun t ξ ↦ s.act_weightTwo t _
    scaling := s
    scale_source := ha
    scale_target := hb
    scale_source_comoment := fun t ξ ↦ s.act_weightTwo t _
    scale_target_comoment := fun t η ↦ s.act_weightTwo t _ }, AlgEquiv.refl,
      ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

end FurtherTheorems.MooreTachikawa.Correspondence
