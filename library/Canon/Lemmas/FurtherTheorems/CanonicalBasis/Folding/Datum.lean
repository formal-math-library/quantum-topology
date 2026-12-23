import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Sigma.Order
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Unfolding a Cartan datum

A Cartan datum is the quotient of a symmetric one by a permutation of its vertices: a vertex `i`
is replaced by a fibre of `d i = (i · i) / 2` vertices with `v · v = 2`, orthogonal to each other,
and the permutation rotates every fibre. The pairings of the vertices of two fibres do not change
under the rotation and add up to `i · j`.

* `FurtherTheorems.CanonicalBasis.FoldVertex`: the vertices of the fibres.
* `FurtherTheorems.CanonicalBasis.unfold`: the symmetric datum.
* `FurtherTheorems.CanonicalBasis.rotation`: the permutation.
* `FurtherTheorems.CanonicalBasis.sum_pairing_unfold`: the pairings of two fibres.
-/

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The vertices of the unfolded datum: a vertex `i` gives a fibre of `d i` vertices. -/
@[ext]
structure FoldVertex where
  /-- The vertex below. -/
  vertex : I
  /-- The place in the fibre. -/
  index : Fin (C.d vertex)

/-- The vertices of the fibres as pairs. -/
def foldVertexEquiv : FoldVertex C ≃ Σ i, Fin (C.d i) where
  toFun x := ⟨x.vertex, x.index⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance [Fintype I] : Fintype (FoldVertex C) :=
  Fintype.ofEquiv _ (foldVertexEquiv C).symm

/-- The fibres follow each other in the order of the vertices. -/
noncomputable instance [LinearOrder I] : LinearOrder (FoldVertex C) :=
  LinearOrder.lift' (fun x => toLex (foldVertexEquiv C x))
    (toLex.injective.comp (foldVertexEquiv C).injective)

/-- Vertices of different fibres are ordered as the vertices below. -/
theorem foldVertex_lt_iff [LinearOrder I] {x y : FoldVertex C} (h : x.vertex ≠ y.vertex) :
    x < y ↔ x.vertex < y.vertex := by
  change toLex (foldVertexEquiv C x) < toLex (foldVertexEquiv C y) ↔ _
  rw [Sigma.Lex.lt_def]
  exact ⟨fun h' => h'.resolve_right fun ⟨e, _⟩ => h e, Or.inl⟩

/-- The rotation of the fibres. -/
def rotation : Equiv.Perm (FoldVertex C) where
  toFun x := ⟨x.vertex, finRotate _ x.index⟩
  invFun x := ⟨x.vertex, (finRotate _).symm x.index⟩
  left_inv x := congrArg (FoldVertex.mk x.vertex) (Equiv.symm_apply_apply _ _)
  right_inv x := congrArg (FoldVertex.mk x.vertex) (Equiv.apply_symm_apply _ _)

@[simp] theorem rotation_vertex (x : FoldVertex C) : (rotation C x).vertex = x.vertex := rfl

theorem rotation_mk (i : I) (s : Fin (C.d i)) : rotation C ⟨i, s⟩ = ⟨i, finRotate _ s⟩ := rfl

/-- A rotated index is the next one modulo the length of the fibre. -/
theorem finRotate_modEq {n : ℕ} (s : Fin n) : (finRotate n s : ℕ) ≡ s + 1 [MOD n] := by
  rcases n with _ | n
  · exact s.elim0
  rcases lt_or_ge (s : ℕ) n with h | h
  · rw [show s = ⟨s, by omega⟩ from rfl, finRotate_of_lt h]
  · obtain rfl : s = Fin.last n := Fin.ext (by have := s.2; simp; omega)
    rw [finRotate_last]
    simp [Nat.ModEq]

/-- A function on a fibre that does not change under the rotation is constant. -/
theorem eq_of_finRotate {n : ℕ} {X : Type*} {f : Fin n → X} (h : ∀ s, f (finRotate n s) = f s)
    (s t : Fin n) : f s = f t := by
  rcases n with _ | n
  · exact s.elim0
  suffices ∀ (k : ℕ) (hk : k < n + 1), f ⟨k, hk⟩ = f 0 from (this s s.2).trans (this t t.2).symm
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro hk
    rw [← ih (by omega), ← h ⟨k, by omega⟩, finRotate_of_lt (by omega)]

open Classical in
/-- The symmetric datum on the fibres: the vertices of a fibre are orthogonal, and the vertices
`(i, s)` and `(j, t)` of two fibres are joined when `s` and `t` agree modulo the greatest common
divisor of `d i` and `d j`. -/
noncomputable def unfold : CartanDatum (FoldVertex C) where
  cartan := Matrix.of fun x y => if x.vertex = y.vertex then if x = y then 2 else 0 else
    if (x.index : ℕ) ≡ y.index [MOD (C.d x.vertex).gcd (C.d y.vertex)] then
      C.pairing x.vertex y.vertex / (C.d x.vertex).lcm (C.d y.vertex) else 0
  d _ := 1
  cartan_diag x := by simp
  cartan_nonpos x y h := by
    rw [Matrix.of_apply, if_neg h]
    split_ifs with h1
    · exact le_rfl
    · exact Int.ediv_nonpos_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _)
        (C.cartan_nonpos _ _ h1)) (by exact_mod_cast Nat.lcm_pos (C.d_pos _) (C.d_pos _))
    · exact le_rfl
  d_pos _ := Nat.one_pos
  symm x y := by
    simp only [Matrix.of_apply, Nat.gcd_comm (C.d x.vertex), Nat.lcm_comm (C.d x.vertex),
      eq_comm (a := x.vertex), eq_comm (a := x), Nat.ModEq.comm (a := (x.index : ℕ)),
      show C.pairing x.vertex y.vertex = C.pairing y.vertex x.vertex from C.symm _ _]

open Classical in
/-- The values of the unfolded pairing. -/
theorem pairing_unfold (x y : FoldVertex C) :
    (unfold C).pairing x y = if x.vertex = y.vertex then if x = y then 2 else 0 else
      if (x.index : ℕ) ≡ y.index [MOD (C.d x.vertex).gcd (C.d y.vertex)] then
        C.pairing x.vertex y.vertex / (C.d x.vertex).lcm (C.d y.vertex) else 0 := by
  simp only [CartanDatum.pairing, unfold, Nat.cast_one, one_mul, Matrix.of_apply]

/-- The unfolded datum is symmetric. -/
theorem pairing_unfold_self (x : FoldVertex C) : (unfold C).pairing x x = 2 := by
  rw [pairing_unfold, if_pos rfl, if_pos rfl]

/-- Different vertices of a fibre are orthogonal. -/
theorem pairing_unfold_of_vertex_eq {x y : FoldVertex C} (h : x.vertex = y.vertex) (hxy : x ≠ y) :
    (unfold C).pairing x y = 0 := by
  rw [pairing_unfold, if_pos h, if_neg hxy]

/-- The unfolded pairing does not change under the rotation. -/
theorem pairing_unfold_rotation (x y : FoldVertex C) :
    (unfold C).pairing (rotation C x) (rotation C y) = (unfold C).pairing x y := by
  classical
  obtain ⟨i, s⟩ := x
  obtain ⟨j, t⟩ := y
  have h : (finRotate _ s : ℕ) ≡ finRotate _ t [MOD (C.d i).gcd (C.d j)] ↔
      (s : ℕ) ≡ t [MOD (C.d i).gcd (C.d j)] := by
    have hx := (finRotate_modEq s).of_dvd (Nat.gcd_dvd_left (C.d i) (C.d j))
    have hy := (finRotate_modEq t).of_dvd (Nat.gcd_dvd_right (C.d i) (C.d j))
    exact ⟨fun h => Nat.ModEq.add_right_cancel' 1 ((hx.symm.trans h).trans hy),
      fun h => (hx.trans (h.add_right 1)).trans hy.symm⟩
  rw [pairing_unfold, pairing_unfold, if_congr (rotation C).injective.eq_iff rfl rfl]
  simp only [rotation_mk, h]

/-- The numbers below `n` in a class modulo a divisor `g` of `n`. -/
theorem card_filter_modEq {n g : ℕ} (hg : 0 < g) (h : g ∣ n) (s : ℕ) :
    (Finset.univ.filter fun t : Fin n => s ≡ t [MOD g]).card = n / g := by
  have h1 := Nat.count_modEq_card n hg s
  rw [Nat.mod_eq_zero_of_dvd h, if_neg (Nat.not_lt_zero _), add_zero,
    Nat.count_eq_card_filter_range] at h1
  rw [← h1, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext t
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
    Fin.valEmbedding_apply]
  exact ⟨fun ⟨t, h, e⟩ => e ▸ ⟨t.2, h.symm⟩, fun h => ⟨⟨t, h.1⟩, h.2.symm, rfl⟩⟩

/-- The pairings of the vertices of two fibres add up to the pairing of the datum. -/
theorem sum_pairing_unfold (i j : I) :
    ∑ s : Fin (C.d i), ∑ t : Fin (C.d j), (unfold C).pairing ⟨i, s⟩ ⟨j, t⟩ = C.pairing i j := by
  classical
  simp only [pairing_unfold]
  by_cases hij : i = j
  · subst hij
    simp [CartanDatum.pairing, C.cartan_diag]
  · have hg := Nat.gcd_pos_of_pos_left (C.d j) (C.d_pos i)
    have hl : ((C.d i).lcm (C.d j) : ℤ) ∣ C.pairing i j := Int.natCast_dvd.2 (Nat.lcm_dvd
      (Int.natCast_dvd.1 (dvd_mul_right _ _))
      (Int.natCast_dvd.1 ((dvd_mul_right _ _).trans (C.symm i j).symm.dvd)))
    simp only [if_neg hij, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_filter_modEq hg (Nat.gcd_dvd_right (C.d i) (C.d j)), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc]
    rw [← Nat.cast_mul, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    exact Int.mul_ediv_cancel' hl

end FurtherTheorems.CanonicalBasis
