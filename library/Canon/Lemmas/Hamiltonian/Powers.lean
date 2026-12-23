/-
Hamiltonian algebras of powers of a group: levels, products of planes, gluing with points.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Reduction
import Canon.Lemmas.Hamiltonian.Level
import Mathlib.GroupTheory.Perm.Basic

/-!
# Hamiltonian algebras of powers of the torus

## Main definitions

* `HamiltonianWitness.levels c`: the point with level `c a` at the factor `a`.
* `HamiltonianWitness.unsplit X`: incoming and outgoing factors as one family.
* `HamiltonianWitness.planeSquare`: the plane times the plane.

## Main results

* `HamiltonianWitness.isCompositeAt_inert`: gluing a trivial algebra with a point.
-/

noncomputable section

open TensorProduct HopfAlgebra HamiltonianAlgebra

namespace HamiltonianWitness

variable {α β γ : Type}

/-- The point with level `c a` at the factor `a`. -/
def levels (c : α → ℂ) : HamiltonianAlgebra fun _ : α ↦ multiplicativeGroup where
  carrier := ℂ
  poisson := PoissonPlane.zeroBracket ℂ ℂ
  action a := levelAction (c a)
  act_comm i j _ g h x := by simp only [act_levelAction]
  act_comoment i j _ g ξ := by simp only [act_levelAction]

/-- The moment map of the point of levels. -/
theorem comoment_levels (c : α → ℂ) (a : α) (ξ : multiplicativeGroup.LieAlg) :
    ((levels c).action a).comoment ξ =
      c a * PointDerivation.toForm ℂ _ ξ (character 1) :=
  rfl

/-- The moment map of the point of levels at the standard tangent vector. -/
theorem comoment_levels_tangent (c : α → ℂ) (a : α) :
    ((levels c).action a).comoment (tangent 1) = c a :=
  (comoment_levels c a _).trans (by rw [toForm_tangent, mul_one])

/-- An isomorphism between points of levels matches the levels. -/
theorem eq_of_isomorphic_levels {c : α → ℂ} {d : β → ℂ} {e : α ≃ β}
    (h : (levels c).Isomorphic ((levels d).reindex e)) (a : α) : c a = d (e a) := by
  obtain ⟨f, -, -, hf⟩ := HamiltonianAlgebra.isomorphic_iff.1 h
  have h' := hf a (tangent 1)
  rw [comoment_levels_tangent] at h'
  exact (f.commutes (c a)).symm.trans (h'.trans (comoment_levels_tangent d (e a)))

/-- Two families of factors seen as one family. -/
def unsplit {H : ComplexAlgebraicGroup} {symplectic : Prop}
    (X : HamiltonianAlgebra (Sum.elim (fun _ : α ↦ H) (fun _ : β ↦ H)) symplectic) :
    HamiltonianAlgebra (fun _ : α ⊕ β ↦ H) symplectic where
  carrier := X.carrier
  poisson := X.poisson
  action
    | .inl a => X.action (.inl a)
    | .inr b => X.action (.inr b)
  act_comm
    | .inl i, .inl j, h => X.act_comm (.inl i) (.inl j) h
    | .inl i, .inr j, h => X.act_comm (.inl i) (.inr j) h
    | .inr i, .inl j, h => X.act_comm (.inr i) (.inl j) h
    | .inr i, .inr j, h => X.act_comm (.inr i) (.inr j) h
  act_comoment
    | .inl i, .inl j, h => X.act_comoment (.inl i) (.inl j) h
    | .inl i, .inr j, h => X.act_comoment (.inl i) (.inr j) h
    | .inr i, .inl j, h => X.act_comoment (.inr i) (.inl j) h
    | .inr i, .inr j, h => X.act_comoment (.inr i) (.inr j) h
  isSymplectic := X.isSymplectic
  scaling := X.scaling
  scale_act
    | h, .inl i => X.scale_act h (.inl i)
    | h, .inr i => X.scale_act h (.inr i)
  scale_comoment
    | h, .inl i => X.scale_comoment h (.inl i)
    | h, .inr i => X.scale_comoment h (.inr i)

/-- The plane times the plane, for two copies of the torus. -/
def planeSquare : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ multiplicativeGroup :=
  unsplit (plane.prod plane)

/-- The trivial Hamiltonian algebra of a group on a Poisson algebra. -/
abbrev inert (G : ComplexAlgebraicGroup) (α : Type) {A : Type} [CommRing A] [Algebra ℂ A]
    (P : PoissonAlgebra ℂ A) : HamiltonianAlgebra fun _ : α ↦ G :=
  trivial _ P

/-- The gluing of a trivial algebra with a point is that algebra, at every ideal whose only
element is zero. -/
theorem isCompositeAt_inert (G : ComplexAlgebraicGroup) {A : Type} [CommRing A] [Algebra ℂ A]
    (P : PoissonAlgebra ℂ A) (I : Ideal (A ⊗[ℂ] ℂ)) (hI : ∀ x ∈ I, x = 0) :
    IsCompositeAt (inert G (α ⊕ β) P).split
      (inert G (β ⊕ γ) (PoissonPlane.zeroBracket ℂ ℂ)).split (inert G (α ⊕ γ) P).split I := by
  let e : A ⊗[ℂ] ℂ ≃ₐ[ℂ] A := Algebra.TensorProduct.rid ℂ ℂ A
  have hact : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (Q : PoissonAlgebra ℂ B) (g : G.Point)
      (x : B), (trivialAction Q G).act g x = x := fun Q g x ↦ by
    rw [HamiltonianAction.act_apply]
    change (RightComodule.trivialAlgebra ℂ G.functions _).formAction g.toLinearMap x = x
    rw [formAction_trivialAlgebra, AlgHom.toLinearMap_apply, map_one, one_smul]
  have hid : ∀ {B : Type} [CommRing B] [Algebra ℂ B] (Q : PoissonAlgebra ℂ B) (g : G.Point),
      (trivialAction Q G).act g = AlgHom.id ℂ B := fun Q g ↦ AlgHom.ext (hact Q g)
  have hmap : ∀ g h (p : A ⊗[ℂ] ℂ), Algebra.TensorProduct.map ((trivialAction P G).act g)
      ((trivialAction (PoissonPlane.zeroBracket ℂ ℂ) G).act h) p = p := fun g h p ↦ by
    rw [hid, hid, Algebra.TensorProduct.map_id]
    rfl
  have hfix : ∀ p : A ⊗[ℂ] ℂ, p ∈ invariantsModulo (inert G (α ⊕ β) P).split
      (inert G (β ⊕ γ) (PoissonPlane.zeroBracket ℂ ℂ)).split I := fun p b g ↦ by
    have hd : diagonalAct (inert G (α ⊕ β) P).split
        (inert G (β ⊕ γ) (PoissonPlane.zeroBracket ℂ ℂ)).split b g p = p := hmap g g p
    exact (sub_eq_zero.2 hd).symm ▸ Ideal.zero_mem _
  have hl : ∀ (g : G.Point) (p : A ⊗[ℂ] ℂ), e (Algebra.TensorProduct.map
      ((trivialAction P G).act g) (AlgHom.id ℂ ℂ) p) = (trivialAction P G).act g (e p) :=
    fun g p ↦ by rw [hid, Algebra.TensorProduct.map_id]; rfl
  have hr : ∀ (g : G.Point) (p : A ⊗[ℂ] ℂ), e (Algebra.TensorProduct.map (AlgHom.id ℂ A)
      ((trivialAction (PoissonPlane.zeroBracket ℂ ℂ) G).act g) p) =
      (trivialAction P G).act g (e p) :=
    fun g p ↦ by rw [hid, hid, Algebra.TensorProduct.map_id]; rfl
  refine ⟨e.toAlgHom.comp (invariantsModulo (inert G (α ⊕ β) P).split
      (inert G (β ⊕ γ) (PoissonPlane.zeroBracket ℂ ℂ)).split I).val,
    fun x ↦ ⟨⟨e.symm x, hfix _⟩, e.apply_symm_apply x⟩,
    fun z ↦ ⟨fun h0 ↦ (e.injective (h0.trans (map_zero e).symm) : z.1 = 0) ▸ Ideal.zero_mem _,
      fun h0 ↦ (congrArg e (hI z.1 h0)).trans (map_zero e)⟩,
    fun z w ↦ ⟨⟨_, hfix _⟩, rfl, rid_bracket P z.1 w.1⟩,
    fun a g z ↦ ⟨⟨_, hfix _⟩, rfl, hl g z.1⟩, fun c g z ↦ ⟨⟨_, hfix _⟩, rfl, hr g z.1⟩,
    fun a ξ ↦ ⟨⟨_, hfix _⟩, rfl, (congrArg e (zero_tmul A (1 : ℂ))).trans (map_zero e)⟩,
    fun c ξ ↦ ⟨⟨_, hfix _⟩, rfl, (congrArg e (tmul_zero ℂ (1 : A))).trans (map_zero e)⟩⟩

/-- The moment map of trivial algebras vanishes. -/
theorem momentIdeal_inert (G : ComplexAlgebraicGroup) {A B : Type} [CommRing A] [Algebra ℂ A]
    [CommRing B] [Algebra ℂ B] (P : PoissonAlgebra ℂ A) (Q : PoissonAlgebra ℂ B) :
    ∀ x : A ⊗[ℂ] B, x ∈ momentIdeal (inert G (α ⊕ β) P).split (inert G (β ⊕ γ) Q).split →
      x = 0 := by
  intro x hx
  refine Ideal.mem_bot.1 ((Ideal.span_le.2 ?_) hx)
  rintro _ ⟨⟨b, ξ⟩, rfl⟩
  refine Ideal.mem_bot.2 ?_
  change (0 : A) ⊗ₜ[ℂ] (1 : B) + (1 : A) ⊗ₜ[ℂ] (0 : B) = 0
  rw [zero_tmul, tmul_zero, add_zero]

end HamiltonianWitness

end
