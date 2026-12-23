import Canon.Lemmas.Jacobi.StateSumValues
import Canon.Lemmas.Jacobi.ConnSum
import Mathlib.Algebra.CharZero.Defs

/-!
# Weight systems on the spaces of diagrams from state sums

The state sum of a tensor that is alternating and satisfies the Jacobi identity is a linear
functional on the spaces of diagrams modulo AS and IHX. For the alternating tensor on three
colours (the structure constants of the Lie algebra of the cross product) its values on the theta
graph, on the tripod and on the necklace graph show that the classes of these graphs do not
vanish.

A graph with two trivalent vertices and no legs has a loop, and then its class vanishes when `2`
is invertible, or it is the theta graph up to the cyclic order at one vertex: its class is an
integral multiple of the class of the theta graph.
-/

noncomputable section

namespace Jacobi

open Diagram

namespace Space

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The weight system of a tensor with three indices that is alternating and satisfies the Jacobi
identity: the linear functional on the space of diagrams that sends the class of a graph to its
state sum, for prescribed colours `c` of the legs. -/
def weight (f : ι → ι → ι → R) (hf12 : ∀ a b c, f b a c = - f a b c)
    (hf23 : ∀ a b c, f a c b = - f a b c)
    (hJ : ∀ a b c d, ∑ e, f e a b * f e c d = ∑ e, f e a c * f e b d + ∑ e, f e a d * f e c b)
    (c : L → ι) : Space R L →ₗ[R] R :=
  Space.lift (fun _ D => D.stateSum f c) (fun _ D e => D.stateSum_relabel f e c)
    (fun _ D v _ _ hij => D.stateSum_swap_slots f hf12 hf23 v hij c)
    (fun _ D _ _ hvw h => D.stateSum_ihx f hJ hvw h c)

/-- The weight system on the class of a graph on any finite set of vertices is its state sum. -/
theorem weight_cls {V : Type*} [Fintype V] [DecidableEq V] (f : ι → ι → ι → R)
    (hf12 : ∀ a b c, f b a c = - f a b c) (hf23 : ∀ a b c, f a c b = - f a b c)
    (hJ : ∀ a b c d, ∑ e, f e a b * f e c d = ∑ e, f e a c * f e b d + ∑ e, f e a d * f e c b)
    (c : L → ι) (D : Diagram V L) :
    weight f hf12 hf23 hJ c (D.cls R) = D.stateSum f c := by
  rw [Diagram.cls, weight, Space.lift_of, Diagram.stateSum_relabel]

end Space

section ring

variable (R : Type*) [CommRing R]

namespace Space

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The weight system of the alternating tensor on three colours: the linear functional on the
space of diagrams that sends the class of a graph to its state sum, for prescribed colours `c` of
the legs. -/
def epsilonWeight (c : L → Fin 3) : Space R L →ₗ[R] R :=
  weight (epsilon R) (epsilon_swap12 R) (epsilon_swap23 R) (epsilon_jacobi R) c

/-- The weight system of the alternating tensor on the class of a graph is its integral state
sum. -/
theorem epsilonWeight_cls {V : Type*} [Fintype V] [DecidableEq V] (c : L → Fin 3)
    (D : Diagram V L) :
    epsilonWeight R c (D.cls R) = ((D.stateSum epsilonInt c : ℤ) : R) := by
  rw [epsilonWeight, weight_cls]
  exact stateSum_ringHom (Int.castRingHom R) epsilonInt D c

end Space

end ring

section nonzero

variable (R : Type*) [CommRing R]

/-- The class of the theta graph does not vanish in characteristic zero. -/
theorem cls_theta_ne_zero [CharZero R] : theta.cls R ≠ 0 := by
  intro h
  have h1 := Space.epsilonWeight_cls R (fun e : Empty => e.elim) theta
  rw [h, map_zero, stateSum_epsilonInt_theta] at h1
  norm_num at h1

/-- The class of the necklace graph does not vanish in characteristic zero. -/
theorem cls_necklace_ne_zero [CharZero R] : necklace.cls R ≠ 0 := by
  intro h
  have h1 := Space.epsilonWeight_cls R (fun e : Empty => e.elim) necklace
  rw [h, map_zero, stateSum_epsilonInt_necklace] at h1
  norm_num at h1

/-- The class of two disjoint theta graphs does not vanish in characteristic zero. -/
theorem cls_theta_sum_theta_ne_zero [CharZero R] : (theta.sum theta).cls R ≠ 0 := by
  intro h
  have h1 := Space.epsilonWeight_cls R (fun e : Empty ⊕ Empty => e.elim Empty.elim Empty.elim)
    (theta.sum theta)
  rw [h, map_zero, stateSum_epsilonInt_theta_sum_theta] at h1
  norm_num at h1

/-- The class of the tripod does not vanish over a nontrivial ring. -/
theorem cls_tripod_ne_zero [Nontrivial R] : tripod.cls R ≠ 0 := by
  intro h
  have h1 := Space.epsilonWeight_cls R (fun i : Fin 3 => i) tripod
  rw [h, map_zero, stateSum_epsilonInt_tripod, epsilonInt_zero_one_two] at h1
  norm_num at h1

/-- The classes of the necklace graph and of the theta graph differ in characteristic zero. -/
theorem cls_necklace_ne_cls_theta [CharZero R] : necklace.cls R ≠ theta.cls R := by
  intro h
  have h1 := Space.epsilonWeight_cls R (fun e : Empty => e.elim) necklace
  rw [h, Space.epsilonWeight_cls, stateSum_epsilonInt_necklace, stateSum_epsilonInt_theta] at h1
  exact absurd (Int.cast_injective h1) (by decide)

end nonzero

namespace Diagram

/-- The theta graph is connected. -/
theorem theta_connected : theta.Connected := by
  have h01 : theta.Linked (Sum.inl 0) (Sum.inl 1) :=
    Relation.ReflTransGen.single ⟨Sum.inl (0, 0), rfl, rfl⟩
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have all : ∀ a : Fin 2 ⊕ Empty, theta.Linked (Sum.inl 0) a := by
    rintro (a | e)
    · fin_cases a
      · exact Linked.refl _ _
      · exact h01
    · exact e.elim
  exact fun a b => (all a).symm.trans (all b)

/-- A graph with two trivalent vertices, no legs and no loop is the theta graph with the
half-edges at one vertex permuted. -/
theorem exists_eq_theta_conj_slotPerm (D : Diagram (Fin 2) Empty)
    (h : ∀ i j, D.pair (Sum.inl (0, i)) ≠ Sum.inl (0, j)) :
    ∃ τ : Equiv.Perm (Fin 3), D = theta.conj (slotPerm Empty 1 τ) := by
  have h1 : ∀ i, ∃ j, D.pair (Sum.inl (0, i)) = Sum.inl (1, j) := by
    intro i
    rcases hx : D.pair (Sum.inl (0, i)) with ⟨v, j⟩ | e
    · fin_cases v
      · exact absurd hx (h i j)
      · exact ⟨j, rfl⟩
    · exact e.elim
  choose σ hσ using h1
  have hinj : Function.Injective σ := fun i i' hii => by
    have h2 : D.pair (Sum.inl (0, i)) = D.pair (Sum.inl (0, i')) := by rw [hσ, hσ, hii]
    simpa using D.pair.injective h2
  let σ' : Equiv.Perm (Fin 3) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
  have hσ' : ∀ i, σ' i = σ i := fun _ => rfl
  have hfix : ∀ (g : Equiv.Perm (Fin 3)) (i : Fin 3),
      (slotPerm Empty (1 : Fin 2) g)⁻¹ (Sum.inl (0, i)) = Sum.inl (0, i) := fun g i => by
    rw [Equiv.Perm.inv_eq_iff_eq, slotPerm_inl_of_ne (by decide)]
  have hinv : ∀ (g : Equiv.Perm (Fin 3)) (i : Fin 3),
      (slotPerm Empty (1 : Fin 2) g)⁻¹ (Sum.inl (1, g i)) = Sum.inl (1, i) := fun g i => by
    rw [Equiv.Perm.inv_eq_iff_eq, slotPerm_inl_self]
  have htheta : ∀ (v : Fin 2) (i : Fin 3), theta.pair (Sum.inl (v, i)) = Sum.inl (v + 1, -i) :=
    fun _ _ => rfl
  refine ⟨(Equiv.neg (Fin 3)).trans σ', Diagram.ext fun x => ?_⟩
  rw [conj_pair_eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  rcases x with ⟨v, i⟩ | e
  · revert v
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · rw [hfix, htheta, hσ]
      change _ = slotPerm Empty (1 : Fin 2) _ (Sum.inl (1, -i))
      rw [slotPerm_inl_self, Equiv.trans_apply, Equiv.neg_apply, neg_neg, hσ']
    · obtain ⟨k, rfl⟩ := σ'.surjective i
      have hk : σ' k = ((Equiv.neg (Fin 3)).trans σ') (-k) := by
        rw [Equiv.trans_apply, Equiv.neg_apply, neg_neg]
      rw [hσ', ← hσ, D.pair_pair, hσ, ← hσ', hk, hinv, htheta, neg_neg]
      exact (slotPerm_inl_of_ne (by decide) _ _).symm
  · exact e.elim

/-- The class of a graph with two trivalent vertices and no legs is an integral multiple of the
class of the theta graph, when `2` is invertible: it is zero if the graph has a loop, and the
graph is the theta graph up to a permutation of the half-edges at one vertex otherwise. -/
theorem exists_cls_eq_zsmul_cls_theta {R : Type*} [CommRing R] [Invertible (2 : R)]
    (D : Diagram (Fin 2) Empty) : ∃ c : ℤ, D.cls R = c • theta.cls R := by
  by_cases h : ∃ i j, D.pair (Sum.inl (0, i)) = Sum.inl (0, j)
  · obtain ⟨i, j, hij⟩ := h
    exact ⟨0, by rw [cls_eq_zero_of_loop D hij, zero_smul]⟩
  · push Not at h
    obtain ⟨τ, rfl⟩ := exists_eq_theta_conj_slotPerm D h
    exact ⟨_, cls_conj_slotPerm theta 1 τ⟩

/-- The class of the connected sum of two theta graphs is the class of the necklace graph. -/
theorem cls_connSum_theta_theta (R : Type*) [CommRing R] :
    Space.relabelLegs R (Equiv.sumEmpty Empty Empty)
        ((theta.connSum theta (Sum.inl (0, 0)) (Sum.inl (0, 0))).cls R) = necklace.cls R := by
  rw [← connSum_theta_theta, cls_relabel, cls_relabelLegs]

end Diagram

end Jacobi
