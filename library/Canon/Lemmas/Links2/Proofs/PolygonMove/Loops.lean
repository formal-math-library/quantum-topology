/-
Families of closed polygons as periodic sequences of vertices.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.LoopStates
import Mathlib.Geometry.Polygon.Basic

/-!
# Families of closed polygons

The proof on tower maps gives a closed polygon by a periodic sequence of vertices.  Mathlib gives it
by the finite list of its vertices.  These are the same families of polygons, and a new vertex on an
edge is a new member of the list.

## Main results

* `Published2.Links.PolygonMove.loopsEquiv`, `Published2.Links.PolygonMove.loopsEquiv_apply`
* `Published2.Links.PolygonMove.loopsEquiv_insert`
-/

namespace Published2.Links.PolygonMove

open LowDimensionalTopology.Tower

/-- **Families of polygons.** The families of `k` closed polygons of the proof, given by periodic
sequences, are the families of `k` polygons of Mathlib with at least one vertex each. -/
def loopsEquiv (k : ℕ) (E : Type*) :
    Loops k E ≃ {L : Fin k → Σ n, Polygon E n // ∀ i, 0 < (L i).1} where
  toFun P := ⟨fun i => ⟨P.len i, ⟨fun j => P.pt i (j : ℕ)⟩⟩, P.len_pos⟩
  invFun L :=
    { len := fun i => (L.1 i).1
      len_pos := L.2
      pt := fun i j => (L.1 i).2 ⟨(j % (L.1 i).1).toNat, by
        have h := Int.emod_lt_of_pos j (Int.natCast_pos.2 (L.2 i))
        have := L.2 i
        omega⟩
      periodic := fun i j => by simp }
  left_inv P := Loops.ext' rfl <| funext₂ fun i j => by
    have h := Int.emod_nonneg j (Int.natCast_pos.2 (P.len_pos i)).ne'
    change P.pt i ((j % P.len i).toNat : ℕ) = P.pt i j
    rw [Int.toNat_of_nonneg h]
    have hj := (Function.Periodic.int_mul (f := P.pt i) (P.periodic i) (j / P.len i)) (j % P.len i)
    rwa [Int.cast_id, mul_comm, Int.emod_add_mul_ediv, eq_comm] at hj
  right_inv L := Subtype.ext <| funext fun i => Sigma.ext rfl <| heq_of_eq <|
    congrArg Polygon.mk <| funext fun j => congrArg (L.1 i).2 <| Fin.ext <| by
      simp [← Int.natCast_mod, Nat.mod_eq_of_lt j.2]

/-- Corresponding polygons have the same number of vertices and the same vertices, in their order
from the vertex with number zero. -/
theorem loopsEquiv_apply {k : ℕ} {E : Type*} (P : Loops k E) (i : Fin k) :
    (loopsEquiv k E P).1 i = ⟨P.len i, ⟨fun j => P.pt i (j : ℕ)⟩⟩ := rfl

/-- **New vertices.** A new vertex after the vertex `p` of one of the polygons is put into the list
of its vertices at this place, and the other polygons stay as they are. -/
theorem loopsEquiv_insert {k : ℕ} {E : Type*} (P : Loops k E) (i : Fin k) (p : Fin (P.len i))
    (z : E) : (loopsEquiv k E (P.insert i p z)).1 = Function.update (loopsEquiv k E P).1 i
      ⟨P.len i + 1, ⟨p.succ.insertNth z fun r : Fin (P.len i) => P.pt i (r : ℕ)⟩⟩ := by
  have hext : ∀ {n m : ℕ} {Q : Fin n → E} {R : Fin m → E}, n = m →
      (∀ j hn hm, Q ⟨j, hn⟩ = R ⟨j, hm⟩) →
        (⟨n, ⟨Q⟩⟩ : Σ n, Polygon E n) = ⟨m, ⟨R⟩⟩ := by
    rintro n _ Q R rfl h
    exact congrArg (fun S => (⟨n, ⟨S⟩⟩ : Σ n, Polygon E n)) (funext fun j => h j j.2 j.2)
  funext l
  rcases eq_or_ne l i with rfl | hl
  · rw [Function.update_self]
    refine hext (Function.update_self ..) fun j _ hj => ?_
    obtain ⟨q, rfl⟩ : ∃ q : Fin (P.len l + 1), q.1 = j := ⟨⟨j, hj⟩, rfl⟩
    change (P.insert l p z).pt l (q : ℕ) =
      (p.succ.insertNth z (fun r : Fin (P.len l) => P.pt l (r : ℕ)) : _ → E) q
    rcases Fin.eq_self_or_eq_succAbove p.succ q with rfl | ⟨r, rfl⟩
    · rw [Fin.insertNth_apply_same]
      exact (congrArg _ (by simp)).trans (P.insert_pt_mid l p z 0)
    rw [Fin.insertNth_apply_succAbove]
    rcases lt_or_ge r.castSucc p.succ with hr | hr
    · rw [Fin.succAbove_of_castSucc_lt _ _ hr, Fin.val_castSucc, ← P.periodic l (r : ℕ)]
      have hr' : (r : ℕ) < p + 1 := hr
      have h := P.insert_pt_other l p z (r := r + P.len l - p) (-1) (by omega) (by omega)
      exact (congrArg _ (by omega)).trans (h.trans (congrArg _ (by omega)))
    · rw [Fin.succAbove_of_le_castSucc _ _ hr, Fin.val_succ]
      have hr' : (p : ℕ) + 1 ≤ r := hr
      have h := P.insert_pt_other l p z (r := r - p) 0 (by omega) (by omega)
      exact (congrArg _ (by omega)).trans (h.trans (congrArg _ (by omega)))
  · rw [Function.update_of_ne hl]
    refine hext (Function.update_of_ne hl ..) fun j _ _ => ?_
    exact if_neg hl

end Published2.Links.PolygonMove
