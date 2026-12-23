/-
Trinions and the pairings of joins.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Join
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Mathlib.GroupTheory.Perm.Support

/-!
# Trinions

A trinion is an involution of the group and a Hamiltonian algebra of `G³` symmetric in its
factors, with a cap, such that capping gives `T*G`, the second factor read through the involution,
and gluing two copies through the involution gives an algebra symmetric in the four factors left.
These are the generators and relations of genus zero of a two-dimensional theory.

## Main definitions

* `GarsideBaxter.MooreTachikawa.Trinion G`: the data.

## Main results

* `GarsideBaxter.MooreTachikawa.IsJoinPairing.exists_equiv`: two pairings with the same pair differ
  by a bijection.
* `GarsideBaxter.MooreTachikawa.IsJoinPairing.of_injective`: a pairing by counting.
-/

noncomputable section

namespace GarsideBaxter.MooreTachikawa

variable {α β γ γ' : Type}

/-- The legs of a join are those of the two algebras other than the two joined. -/
def IsJoinPairing (a : α) (b : β) (e : γ → α ⊕ β) : Prop :=
  IsPairing (fun _ : Unit ↦ Sum.inl a) (fun _ ↦ Sum.inr b) e

namespace IsJoinPairing

variable {a : α} {b : β} {e : γ → α ⊕ β} {e' : γ' → α ⊕ β}

/-- The legs of a join avoid the joined legs. -/
theorem ne (h : IsJoinPairing a b e) (c : γ) : e c ≠ Sum.inl a ∧ e c ≠ Sum.inr b :=
  ⟨h.injective.ne (Sum.inl_ne_inr (a := c) (b := Sum.inl ())),
    h.injective.ne (Sum.inl_ne_inr (a := c) (b := Sum.inr ()))⟩

/-- Every other leg is a leg of the join. -/
theorem exists_eq (h : IsJoinPairing a b e) {x : α ⊕ β} (ha : x ≠ Sum.inl a)
    (hb : x ≠ Sum.inr b) : ∃ c, e c = x := by
  obtain ⟨c | u | u, hc⟩ := h.surjective x
  · exact ⟨c, hc⟩
  · exact absurd hc.symm ha
  · exact absurd hc.symm hb

/-- Two families of legs of joins along the same legs differ by a bijection. -/
theorem exists_equiv (h : IsJoinPairing a b e) (h' : IsJoinPairing a b e') :
    ∃ ρ : γ' ≃ γ, e ∘ ρ = e' := by
  choose ρ hρ using fun c ↦ h.exists_eq (h'.ne c).1 (h'.ne c).2
  have he : Function.Injective e := fun x y hxy ↦
    Sum.inl_injective (h.injective (a₁ := Sum.inl x) (a₂ := Sum.inl y) hxy)
  refine ⟨Equiv.ofBijective ρ ⟨fun x y hxy ↦ ?_, fun c ↦ ?_⟩, funext hρ⟩
  · exact Sum.inl_injective (h'.injective (a₁ := Sum.inl x) (a₂ := Sum.inl y)
      ((hρ x).symm.trans ((congrArg e hxy).trans (hρ y))))
  · obtain ⟨x, hx⟩ := h'.exists_eq (h.ne c).1 (h.ne c).2
    exact ⟨x, he ((hρ x).trans hx)⟩

/-- Legs that avoid the joined ones without repetition and are numerous enough form the legs of
a join. -/
theorem of_injective [Finite α] [Finite β] [Finite γ] (he : Function.Injective e)
    (hne : ∀ c, e c ≠ Sum.inl a ∧ e c ≠ Sum.inr b)
    (hcard : Nat.card γ + 2 = Nat.card α + Nat.card β) : IsJoinPairing a b e := by
  have hinj : Function.Injective
      (Sum.elim e (Sum.elim (fun _ : Unit ↦ Sum.inl a) fun _ : Unit ↦ Sum.inr b)) := by
    refine he.sumElim ?_ fun c x ↦ ?_
    · exact (Function.injective_of_subsingleton _).sumElim (Function.injective_of_subsingleton _)
        fun _ _ ↦ Sum.inl_ne_inr
    · rcases x with u | u
      · exact (hne c).1
      · exact (hne c).2
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite γ
  exact (Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, by simpa [Nat.card_eq_fintype_card] using hcard⟩

/-- Counting the legs of a join. -/
theorem card_add_two [Finite γ] (h : IsJoinPairing a b e) :
    Nat.card γ + 2 = Nat.card (α ⊕ β) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_sum, Nat.card_sum]
  simp

end IsJoinPairing

variable {G : ComplexAlgebraicGroup}

/-- An involution of `G`, a Hamiltonian algebra `pants` of `G³` and a `cap` of `G` with the
relations of genus zero. -/
structure Trinion (G : ComplexAlgebraicGroup) where
  /-- The involution through which glued legs are read. -/
  involution : GroupInvolution G
  /-- The value of the sphere with three holes. -/
  pants : HamiltonianAlgebra fun _ : Fin 3 ↦ G
  /-- The value of the disc. -/
  cap : HamiltonianAlgebra fun _ : Unit ↦ G
  /-- The trinion is of finite type. -/
  finiteType_pants : Algebra.FiniteType ℂ pants.carrier
  /-- The trinion is reduced. -/
  isReduced_pants : IsReduced pants.carrier
  /-- The cap is of finite type. -/
  finiteType_cap : Algebra.FiniteType ℂ cap.carrier
  /-- The cap is reduced. -/
  isReduced_cap : IsReduced cap.carrier
  /-- The trinion has a tame cover. -/
  tameCover_pants : HasTameCover pants
  /-- The cap has a tame cover. -/
  tameCover_cap : HasTameCover cap
  /-- The trinion is symmetric. -/
  pants_symm : ∀ σ : Equiv.Perm (Fin 3), pants.Isomorphic (pants.reindex σ)
  /-- Capping the trinion gives the cotangent bundle, its right copy read through the
  involution. -/
  pants_cap : ∀ T : HamiltonianAlgebra fun _ : Unit ⊕ Unit ↦ G,
    IsJoin involution pants cap 2 () (Sum.elim (fun _ ↦ Sum.inl 0) fun _ ↦ Sum.inl 1) T →
      (twist involution T Sum.isRight).split.IsCotangent
  /-- Two trinions glued are symmetric in the middle legs. -/
  pants_swap : ∀ Q : HamiltonianAlgebra fun _ : Fin 4 ↦ G,
    IsJoin involution pants pants 2 0 ![Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 2] Q →
      Q.Isomorphic (Q.reindex (Equiv.swap 1 2))

end GarsideBaxter.MooreTachikawa
