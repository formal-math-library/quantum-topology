/-
The relations AS and IHX at all places of an open Jacobi diagram.
-/
import Canon.Lemmas.Jacobi.FullOpenSpace
import Canon.Lemmas.Jacobi.VogelLadder

/-!
# The relations between open Jacobi diagrams

The space of all open Jacobi diagrams is defined by graphs on the standard finite sets and by IHX at
the edges that join first half-edges.  It satisfies IHX at every edge between two vertices, and it
is the universal space with this property for the graphs on all finite sets.

## Main results

* `Jacobi.FullOpenSpace.cls_eq_sum_of_edge`: IHX at every edge.
* `Jacobi.FullOpenSpace.existsUnique_linearMap_cls_iff`: the linear maps on the space.
-/

open Equiv

namespace Jacobi.FullOpenSpace

open Diagram

variable {R : Type*} [CommRing R]

section

variable {V L : Type*} [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

/-- A permutation of the half-edges at every vertex multiplies the class by its sign. -/
theorem cls_conj_slotsPerm (D : Diagram V L) (σ : V → Perm (Fin 3)) :
    cls R (D.conj (slotsPerm L σ)) = ((∏ v, Perm.sign (σ v) : ℤˣ) : ℤ) • cls R D := by
  rw [← ofSpace_cls, Diagram.cls_conj_slotsPerm, map_zsmul, ofSpace_cls]

/-- **IHX at every edge** between two vertices `v` and `w`: a further half-edge `k` at `v` is
exchanged with each of the two further half-edges at `w`. -/
theorem cls_eq_sum_of_edge (D : Diagram V L) {v w : V} (hvw : v ≠ w) {i j k : Fin 3}
    (h : D.pair (.inl (v, i)) = .inl (w, j)) (hk : k ≠ i) :
    cls R D = ∑ l ∈ {j}ᶜ, cls R (D.conj (swap (.inl (v, k)) (.inl (w, l)))) := by
  have hs : ∀ i k : Fin 3, k ≠ i → ∃ s : Perm (Fin 3), s i = 0 ∧ s k = 2 := by decide
  obtain ⟨s, hs, hs'⟩ := hs i k hk
  let σ : V → Perm (Fin 3) := fun u => if u = v then s else if u = w then swap 0 j else 1
  have hv (x : Fin 3) : slotsPerm L σ (.inl (v, x)) = .inl (v, s x) := by simp [σ]
  have hw (x : Fin 3) : slotsPerm L σ (.inl (w, x)) = .inl (w, swap 0 j x) := by
    simp [σ, hvw.symm]
  have h0 : (D.conj (slotsPerm L σ)).pair (.inl (v, 0)) = .inl (w, 0) := by
    have h0 := hv i
    rw [hs] at h0
    rw [← h0, Diagram.conj, map_pair_apply, h, hw, swap_apply_right]
  have hx (l : Fin 3) : (D.conj (slotsPerm L σ)).conj (swap (.inl (v, 2)) (.inl (w, l))) =
      (D.conj (swap (.inl (v, k)) (.inl (w, swap 0 j l)))).conj (slotsPerm L σ) := by
    rw [← Diagram.conj_mul, ← Diagram.conj_mul, mul_swap_eq_swap_mul, hv, hw, hs', swap_apply_self]
  have key := cls_ihx (R := R) _ hvw h0
  rw [hx, hx, cls_conj_slotsPerm, cls_conj_slotsPerm, cls_conj_slotsPerm, ← smul_add] at key
  have hj : ∀ j : Fin 3, ({j}ᶜ : Finset (Fin 3)) = {swap 0 j 1, swap 0 j 2} := by decide
  rw [hj, Finset.sum_pair ((swap 0 j).injective.ne (by decide))]
  rcases Int.units_eq_one_or (∏ v, Perm.sign (σ v)) with h' | h'
  · simpa only [h', Units.val_one, one_smul] using key
  · simpa only [h', Units.val_neg, Units.val_one, neg_smul, one_smul, neg_inj] using key

end

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- **The space of all open Jacobi diagrams** is spanned by the classes of the graphs on all finite
sets, and its relations are that isomorphic graphs have the same class, AS at every vertex and IHX
at every edge between two vertices: a function on graphs comes from a linear map exactly when it
respects these relations, and the map is unique. -/
theorem existsUnique_linearMap_cls_iff (f : ∀ {V L : Type}, Diagram V L → M) :
    (∃! φ : FullOpenSpace R →ₗ[R] M,
      ∀ (V L : Type) [Fintype V] [Fintype L] (D : Diagram V L), φ (cls R D) = f D) ↔
    (∀ (V V' L L' : Type) [Finite V] [Finite L] (D : Diagram V L) (e : V ≃ V') (g : L ≃ L'),
      f ((D.relabel e).relabelLegs g) = f D) ∧
    ∀ (V L : Type) [Finite V] [Finite L] [DecidableEq V] [DecidableEq L] (D : Diagram V L) (v : V)
      (i : Fin 3),
      (∀ j ≠ i, f (D.conj (swap (.inl (v, i)) (.inl (v, j)))) = -f D) ∧
      ∀ w ≠ v, ∀ j, D.pair (.inl (v, i)) = .inl (w, j) → ∀ k ≠ i,
        f D = ∑ l ∈ {j}ᶜ, f (D.conj (swap (.inl (v, k)) (.inl (w, l)))) := by
  constructor
  · rintro ⟨φ, hφ, -⟩
    refine ⟨fun V V' L L' _ _ D e g => ?_, fun V L _ _ _ _ D v i =>
      ⟨fun j hj => ?_, fun w hw j h k hk => ?_⟩⟩
    · have := Fintype.ofFinite V
      have := Fintype.ofFinite L
      have := Fintype.ofEquiv V e
      have := Fintype.ofEquiv L g
      rw [← hφ, ← hφ, cls_rename]
    · have := Fintype.ofFinite V
      have := Fintype.ofFinite L
      rw [← hφ, ← hφ, cls_swap_slots D v hj.symm, map_neg]
    · have := Fintype.ofFinite V
      have := Fintype.ofFinite L
      simp_rw [← hφ]
      rw [cls_eq_sum_of_edge D hw.symm h hk, map_sum]
  · rintro ⟨hiso, hrel⟩
    let φ : FullOpenSpace R →ₗ[R] M := lift (fun n m D => f D) (fun n m D e g => hiso _ _ _ _ D e g)
      (fun n m D v i j hij => (hrel _ _ D v i).1 j hij.symm) fun n m D v w hvw h => by
        rw [(hrel _ _ D v 0).2 w hvw.symm 0 h 2 (by decide),
          show ({0}ᶜ : Finset (Fin 3)) = {1, 2} by decide, Finset.sum_pair (by decide)]
    refine ⟨φ, fun V L _ _ D => ?_, fun ψ hψ => hom_ext fun n m D => ?_⟩
    · rw [cls, lift_of, hiso]
    · rw [← cls_fin, hψ, cls_fin, lift_of]

end Jacobi.FullOpenSpace
