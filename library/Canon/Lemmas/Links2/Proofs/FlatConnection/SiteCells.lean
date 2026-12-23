/-
Flat weights of the faces of a cell decomposition are flat connections on the dual complex.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.EdgePotential
import Canon.Published2.FlatConnection

/-!
# Flat weights and flat connections

The tetrahedra of the decomposition given by some sites and the centres of its cells are glued along
their faces, and corresponding vertices have the same number.  Weights of the faces are flat, in the
sense of the construction of lifts to the spin group, exactly when their inverses are a flat
connection on the dual complex of this triangulation.  There the condition is asked only for the
first return to a positive tetrahedron, and only for one of the two ways around each edge; the other
cases follow.

## Main result

* `Published2.Links.FlatConnection.isFlat_iff`
-/

open Hyperbolic.SiteCells Hyperbolic.SiteCells.Sites FiniteTypeFoundations.SpinLift
open Published2.EdgeDegree

namespace Published2.Links.FlatConnection

variable {ι : Type*} {S : Sites ι} (C : S.Centres) {G : Type*} [Group G]

/-- The triangulation by the tetrahedra of some sites and centres. -/
noncomputable def ofCentres : TetrahedralGluing S.Tetrahedron where
  partner f := (Tetrahedron.neighbour C f.1 f.2, f.2)
  vertexMap _ := 1
  partner_partner f := Prod.ext (Tetrahedron.neighbour_neighbour C f.1 f.2) rfl
  partner_ne f h := Tetrahedron.neighbour_ne C f.1 f.2 (congrArg Prod.fst h)
  vertexMap_self _ := rfl
  vertexMap_partner _ := inv_one.symm

variable {C} {u : S.Tetrahedron → Fin 4 → G}

/-- The product of the weights on a longer way. -/
theorem loopProd_add (k l : Fin 4) (T : S.Tetrahedron) (r s : ℕ) :
    loopProd C u k l T (r + s) =
      loopProd C u k l (edgePoint C k l T s) r * loopProd C u k l T s := by
  induction r with
  | zero => rw [Nat.zero_add, loopProd, one_mul]
  | succ r ih =>
    have h : edgePoint C k l T (r + s) = edgePoint C k l (edgePoint C k l T s) r :=
      Function.iterate_add_apply ..
    simp only [Nat.add_right_comm r 1 s, loopProd, ih, edgeMid, h, mul_assoc]

/-- A way around an edge and back. -/
theorem loopProd_edgePoint_mul (hu : ∀ T k, u (Tetrahedron.neighbour C T k) k * u T k = 1)
    (k l : Fin 4) (T : S.Tetrahedron) (m : ℕ) :
    loopProd C u k l (edgePoint C l k T m) m * loopProd C u l k T m = 1 := by
  induction m with
  | zero => exact mul_one 1
  | succ m ih =>
    set X := edgePoint C l k T m
    set Y := Tetrahedron.neighbour C X l
    have hX : edgePoint C l k T (m + 1) = Tetrahedron.neighbour C Y k := edgePoint_succ C l k T m
    have h1 : edgePoint C k l (Tetrahedron.neighbour C Y k) 1 = X := by
      simp only [edgePoint, Function.iterate_one, edgeStep, Y, Tetrahedron.neighbour_neighbour]
    have h2 : loopProd C u k l (Tetrahedron.neighbour C Y k) 1 =
        u Y l * u (Tetrahedron.neighbour C Y k) k := by
      simp [loopProd, edgeMid, edgePoint, Tetrahedron.neighbour_neighbour]
    rw [hX, loopProd_add, h1, h2]
    change _ * (u Y k * u X l * loopProd C u l k T m) = 1
    calc _ = loopProd C u k l X m * (u Y l * (u (Tetrahedron.neighbour C Y k) k * u Y k) * u X l) *
        loopProd C u l k T m := by group
      _ = 1 := by rw [hu, mul_one, hu, mul_one, ih]

/-- The ways around an edge from the two sides of a face. -/
theorem loopProd_neighbour_mul (hu : ∀ T k, u (Tetrahedron.neighbour C T k) k * u T k = 1)
    (k l : Fin 4) (T : S.Tetrahedron) (m : ℕ) :
    edgePoint C k l (Tetrahedron.neighbour C T k) m =
        Tetrahedron.neighbour C (edgePoint C l k T m) k ∧
      loopProd C u k l (Tetrahedron.neighbour C T k) m * u T k =
        u (edgePoint C l k T m) k * loopProd C u l k T m := by
  induction m with
  | zero => exact ⟨rfl, by simp [loopProd, edgePoint]⟩
  | succ m ih =>
    set X := edgePoint C l k T m
    have hX : edgePoint C l k T (m + 1) =
      Tetrahedron.neighbour C (Tetrahedron.neighbour C X l) k := edgePoint_succ C l k T m
    refine ⟨?_, ?_⟩
    · rw [edgePoint_succ, edgeMid, ih.1, hX]
      simp only [Tetrahedron.neighbour_neighbour]
    · rw [loopProd, loopProd, mul_assoc, ih.2, edgeMid, ih.1, Tetrahedron.neighbour_neighbour, hX]
      change _ = _ * (u (Tetrahedron.neighbour C X l) k * u X l * loopProd C u l k T m)
      calc _ = u X l * (u (Tetrahedron.neighbour C X k) k * u X k) * loopProd C u l k T m := by
            group
        _ = u X l * loopProd C u l k T m := by rw [hu, mul_one]
        _ = u (Tetrahedron.neighbour C (Tetrahedron.neighbour C X l) k) k *
              u (Tetrahedron.neighbour C X l) k * (u X l * loopProd C u l k T m) := by
          rw [hu, one_mul]
        _ = _ := by group

/-- Flat weights have the product one on every closed way around an edge. -/
theorem loopProd_eq_one (hu : IsFlat C u) {k l : Fin 4} (hkl : k ≠ l) {T : S.Tetrahedron} {m : ℕ}
    (hm : edgePoint C k l T m = T) : loopProd C u k l T m = 1 := by
  have h0 : ∀ {k l : Fin 4} {T : S.Tetrahedron} {m : ℕ}, edgePoint C k l T m = T →
      edgePoint C l k T m = T := fun {k l T m} h => by
    have hinv : Function.LeftInverse (edgeStep (S := S) C l k) (edgeStep C k l) := fun T => by
      simp only [edgeStep, Tetrahedron.neighbour_neighbour]
    exact (congrArg (edgeStep C l k)^[m] h.symm).trans (hinv.iterate m T)
  have h1 : ∀ {k l : Fin 4} {T : S.Tetrahedron} {m : ℕ}, edgePoint C k l T m = T →
      loopProd C u l k T m = 1 → loopProd C u k l T m = 1 := fun {k l T m} h h' => by
    have := loopProd_edgePoint_mul hu.inv l k T m
    rwa [h, h', one_mul] at this
  have h2 : ∀ {k l : Fin 4}, k < l → ∀ {T : S.Tetrahedron}, T.orientation C = 1 → ∀ m,
      edgePoint C k l T m = T → loopProd C u k l T m = 1 := by
    intro k l hkl T hT m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | h0
    · rfl
    have hex : ∃ r, 0 < r ∧ edgePoint C k l T r = T := ⟨m, h0, hm⟩
    classical
    obtain ⟨hr0, hr⟩ := Nat.find_spec hex
    have hrm := Nat.find_min' hex ⟨h0, hm⟩
    set r := Nat.find hex
    obtain ⟨s, rfl⟩ : ∃ s, m = s + r := ⟨m - r, by omega⟩
    have hs : edgePoint C k l T s = T := by
      rwa [edgePoint, Function.iterate_add_apply, show (edgeStep C k l)^[r] T = T from hr] at hm
    rw [loopProd_add, hr, ih s (by omega) hs, one_mul]
    exact hu.loop k l hkl T hT r hr0 hr fun q hq hqr h => Nat.find_min hex hqr ⟨hq, h⟩
  have h3 : ∀ {k l : Fin 4}, k ≠ l → ∀ {T : S.Tetrahedron}, T.orientation C = 1 → ∀ {m},
      edgePoint C k l T m = T → loopProd C u k l T m = 1 := fun hkl T hT m hm => by
    rcases lt_or_gt_of_ne hkl with h | h
    exacts [h2 h hT m hm, h1 hm (h2 h hT m (h0 hm))]
  rcases orientation_eq_or C T with hT | hT
  · exact h3 hkl hT hm
  · have hT' : (Tetrahedron.neighbour C T k).orientation C = 1 := by
      rw [Tetrahedron.orientation_neighbour C (Tetrahedron.neighbour_ne C T k)
        fun j hj => Tetrahedron.neighbour_vertex C T hj, hT, neg_neg]
    obtain ⟨e, e'⟩ := loopProd_neighbour_mul hu.inv k l T m
    rw [h0 hm] at e e'
    rw [h3 hkl hT' e, one_mul, left_eq_mul] at e'
    exact h1 hm e'

/-- The way around an edge in the triangulation. -/
theorem next_iterate (t : S.Tetrahedron) {a b : Fin 4} (hab : a ≠ b) (m : ℕ) :
    (next (ofCentres C))^[2 * m] ⟨(t, a, b), hab⟩ = ⟨(edgePoint C b a t m, a, b), hab⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih]
    exact Subtype.ext (Prod.ext (edgePoint_succ C b a t m).symm rfl)

/-- The product of the inverse weights on the way around an edge. -/
theorem prod_next (t : S.Tetrahedron) {a b : Fin 4} (hab : a ≠ b) (m : ℕ) :
    ((List.range (2 * m)).map fun i => (u ((next (ofCentres C))^[i] ⟨(t, a, b), hab⟩).1.1
      ((next (ofCentres C))^[i] ⟨(t, a, b), hab⟩).1.2.2)⁻¹).prod = (loopProd C u b a t m)⁻¹ := by
  induction m with
  | zero => exact inv_one.symm
  | succ m ih =>
    have h : (next (ofCentres C))^[2 * m + 1] ⟨(t, a, b), hab⟩ =
        ⟨(edgeMid C b a t m, b, a), hab.symm⟩ := by
      rw [Function.iterate_succ_apply', next_iterate]
      rfl
    rw [Nat.mul_succ, List.range_succ, List.range_succ, List.map_append, List.map_append,
      List.prod_append, List.prod_append, ih, List.map_singleton, List.map_singleton, h,
      next_iterate, List.prod_singleton, List.prod_singleton, loopProd, mul_inv_rev, mul_inv_rev,
      mul_assoc]

/-- **Link.** Weights of the faces of a decomposition into cells are flat exactly when their
inverses are a flat connection on the dual complex of the triangulation by its tetrahedra. -/
theorem isFlat_iff : IsFlat C u ↔ IsFlatConnection (ofCentres C) fun f => (u f.1 f.2)⁻¹ := by
  constructor
  · refine fun hu => ⟨fun f => ?_, fun ⟨⟨T, a, b⟩, hab⟩ n hn => ?_⟩
    · exact (inv_eq_of_mul_eq_one_right (hu.inv f.1 f.2)).trans (inv_inv _).symm
    · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [next_iterate] at hn
        rw [prod_next, loopProd_eq_one hu hab.symm (congrArg (fun x => x.1.1) hn), inv_one]
      · rw [Function.iterate_succ_apply', next_iterate] at hn
        exact absurd (congrArg (fun x => x.1.2.1) hn).symm hab
  · refine fun hu => ⟨fun T k => ?_, fun k l hkl T _ m _ hm _ => ?_⟩
    · have h := hu.apply_partner (T, k)
      rw [inv_inv] at h
      rw [← h]
      exact mul_inv_cancel _
    · have h := hu.prod_eq_one ⟨(T, l, k), hkl.ne'⟩ (2 * m) (by rw [next_iterate, hm])
      rwa [prod_next, inv_eq_one] at h

end Published2.Links.FlatConnection
