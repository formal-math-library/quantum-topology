import Canon.Lemmas.KLR.BraidCorrection
import Canon.Lemmas.Soergel.DemazureRelations

/-!
# The operators of the crossings in the polynomial representation of `R(ν)`

Let `G` be a simple graph on `I` with an orientation of its edges, given by a relation `o` on
`I` of which exactly one of `o c d`, `o d c` holds for every edge. In the action of the ring
`R(ν)` of Khovanov and Lauda on polynomials (Khovanov–Lauda I, Proposition 2.3) a crossing of
two neighbouring strands with colours `c` (left), `d` (right) and variables `X p`, `X q` takes a
polynomial `f` to

* the divided difference `(f - s f) / (X p - X q)` if `c = d`;
* `s f` if `c`, `d` are different and not joined, or joined by an edge oriented from `d` to `c`;
* `(X p + X q) * s f` if they are joined by an edge oriented from `c` to `d`,

where `s` exchanges `X p` and `X q`. This file defines these operators on `MvPolynomial σ k` and
proves the relations between them which are the defining relations of `R(ν)`.

## Main definitions and results

* `KLRAlgebra.colourOp`: the operator of a crossing of two strands of given colours.
* `KLRAlgebra.colourOp_colourOp_of_ne`: a double crossing of strands of different colours is the
  multiplication by `X p + X q` for an edge and the identity otherwise.
* `KLRAlgebra.colourOp_braid`, `KLRAlgebra.colourOp_braid_of_eq`: the braid relations, with the
  correction term for colours `c d c` joined by an edge.
-/

universe u v

open MvPolynomial

namespace Soergel

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

/-- Renaming the variables by a permutation `e` carries the divided difference in the variables
`X c`, `X d` to the divided difference in `X (e c)`, `X (e d)`. -/
theorem rename_equiv_demazure (e : σ ≃ σ) {c d : σ} (hcd : c ≠ d) (f : MvPolynomial σ k) :
    rename e (demazure c d f) = demazure (e c) (e d) (rename e f) := by
  symm
  apply demazure_eq_of_mul_eq (e.injective.ne hcd)
  have h := congrArg (rename e) (demazure_spec c d f)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename] at h
  have hfun : (e : σ → σ) ∘ (Equiv.swap c d) = (Equiv.swap (e c) (e d) : σ → σ) ∘ e := by
    funext x
    have hx : Equiv.swap (e c) (e d) (e x) = e (Equiv.swap c d x) := by
      rw [Equiv.swap_apply_apply]
      simp [Equiv.Perm.mul_apply]
    simp only [Function.comp_apply, hx]
  rw [h, rename_rename, hfun]

/-- The exchanges of the variables in the pairs `(x, y)`, `(y, z)` of three different variables
satisfy `s_xy s_yz s_xy = s_xz`. -/
theorem rename_swap_braid {x y z : σ} (hxz : x ≠ z) (hyz : y ≠ z) (g : MvPolynomial σ k) :
    rename (Equiv.swap x y) (rename (Equiv.swap y z) (rename (Equiv.swap x y) g)) =
      rename (Equiv.swap x z) g := by
  have e : Equiv.swap x y * Equiv.swap y z * Equiv.swap x y = Equiv.swap x z := by
    rw [Equiv.swap_comm x y, Equiv.swap_comm y z, Equiv.swap_mul_swap_mul_swap hyz.symm hxz.symm]
  have hfun : ((Equiv.swap x y : σ → σ) ∘ (Equiv.swap y z)) ∘ (Equiv.swap x y) =
      Equiv.swap x z := by
    funext t
    have := congrArg (fun τ : Equiv.Perm σ => τ t) e
    simpa [Equiv.Perm.mul_apply] using this
  rw [rename_rename, rename_rename, hfun]

/-- The exchanges of the variables in the pairs `(x, y)`, `(y, z)` of three different variables
satisfy `s_yz s_xy s_yz = s_xz`. -/
theorem rename_swap_braid' {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (g : MvPolynomial σ k) :
    rename (Equiv.swap y z) (rename (Equiv.swap x y) (rename (Equiv.swap y z) g)) =
      rename (Equiv.swap x z) g := by
  have e : Equiv.swap y z * Equiv.swap x y * Equiv.swap y z = Equiv.swap x z := by
    rw [Equiv.swap_mul_swap_mul_swap hxy hxz, Equiv.swap_comm]
  have hfun : ((Equiv.swap y z : σ → σ) ∘ (Equiv.swap x y)) ∘ (Equiv.swap y z) =
      Equiv.swap x z := by
    funext t
    have := congrArg (fun τ : Equiv.Perm σ => τ t) e
    simpa [Equiv.Perm.mul_apply] using this
  rw [rename_rename, rename_rename, hfun]

/-- The exchanges of the variables in two disjoint pairs commute. -/
theorem rename_swap_comm_of_disjoint {a b c d : σ} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (g : MvPolynomial σ k) :
    rename (Equiv.swap a b) (rename (Equiv.swap c d) g) =
      rename (Equiv.swap c d) (rename (Equiv.swap a b) g) := by
  have hfun : (Equiv.swap a b : σ → σ) ∘ (Equiv.swap c d) =
      (Equiv.swap c d : σ → σ) ∘ (Equiv.swap a b) := by
    funext t
    simp only [Function.comp_apply]
    by_cases hta : t = a
    · subst hta
      rw [Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hbc hbd]
    by_cases htb : t = b
    · subst htb
      rw [Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hac had]
    rw [Equiv.swap_apply_of_ne_of_ne hta htb]
    by_cases htc : t = c
    · subst htc
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
    by_cases htd : t = d
    · subst htd
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
    rw [Equiv.swap_apply_of_ne_of_ne htc htd, Equiv.swap_apply_of_ne_of_ne hta htb]
  rw [rename_rename, rename_rename, hfun]

end Soergel

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (G : SimpleGraph I) (o : I → I → Prop)

section Colour

variable {σ : Type*}

open Classical in
/-- The factor of the crossing of two strands of different colours `c` (left) and `d` (right)
with variables `x`, `y`: it is `x + y` if `c` and `d` are joined by an edge oriented from `c` to
`d`, and `1` otherwise. -/
noncomputable def edgeFactor (c d : I) (x y : MvPolynomial σ k) : MvPolynomial σ k :=
  if G.Adj c d ∧ o c d then x + y else 1

/-- The factor `edgeFactor G o c d x y` of a crossing is symmetric in the two variables `x`, `y`. -/
theorem edgeFactor_comm (c d : I) (x y : MvPolynomial σ k) :
    edgeFactor G o c d x y = edgeFactor G o c d y x := by
  unfold edgeFactor
  rw [add_comm]

/-- Renaming the variables by a map `e` carries the factor `edgeFactor G o c d x y` of a crossing to
the factor of the renamed polynomials `rename e x`, `rename e y`. -/
theorem rename_edgeFactor (e : σ → σ) (c d : I) (x y : MvPolynomial σ k) :
    rename e (edgeFactor G o c d x y) = edgeFactor G o c d (rename e x) (rename e y) := by
  unfold edgeFactor
  split_ifs <;> simp

variable {G o} in
open Classical in
/-- The factors of the two crossings of a double crossing of strands of different colours
multiply to `x + y` for an edge and to `1` otherwise: the value of `graphDatum G`. -/
theorem edgeFactor_mul_edgeFactor (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c)) (c d : I)
    (x y : MvPolynomial σ k) :
    edgeFactor G o c d x y * edgeFactor G o d c x y = if G.Adj c d then x + y else 1 := by
  unfold edgeFactor
  by_cases h : G.Adj c d
  · by_cases h1 : o c d
    · rw [if_pos ⟨h, h1⟩, if_neg (fun h2 => (ho c d h).1 h1 h2.2), mul_one, if_pos h]
    · rw [if_neg (fun h2 => h1 h2.2),
        if_pos ⟨h.symm, not_not.1 (fun h2 => h1 ((ho c d h).2 h2))⟩, one_mul, if_pos h]
  · rw [if_neg (fun h2 => h h2.1), if_neg (fun h2 => h h2.1.symm), mul_one, if_neg h]

variable [DecidableEq σ]

open Classical in
/-- The operator on polynomials by which a crossing of two neighbouring strands acts, when the
left strand has colour `c` and variable `X p` and the right strand has colour `d` and variable
`X q`: the divided difference `(f - s f) / (X p - X q)` if `c = d`, and `f ↦ s f` times the
factor `edgeFactor` if `c ≠ d`, where `s` exchanges `X p` and `X q`. -/
noncomputable def colourOp (c d : I) (p q : σ) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  if c = d then Soergel.demazure p q
  else (LinearMap.mulLeft k (edgeFactor G o c d (X p) (X q))).comp
    (rename (Equiv.swap p q)).toLinearMap

/-- For two strands of the same colour the operator `colourOp` of the crossing is the divided
difference `Soergel.demazure p q` in the variables `X p`, `X q`. -/
theorem colourOp_self (c : I) (p q : σ) (g : MvPolynomial σ k) :
    colourOp G o c c p q g = Soergel.demazure p q g := by
  unfold colourOp
  rw [if_pos rfl]

/-- For two strands of different colours `c`, `d` the operator `colourOp` of the crossing exchanges
the variables `X p`, `X q` and multiplies by the factor `edgeFactor G o c d (X p) (X q)`. -/
theorem colourOp_of_ne {c d : I} (h : c ≠ d) (p q : σ) (g : MvPolynomial σ k) :
    colourOp G o c d p q g = edgeFactor G o c d (X p) (X q) * rename (Equiv.swap p q) g := by
  unfold colourOp
  rw [if_neg h]
  rfl

/-- A double crossing of strands of the same colour acts by zero. -/
theorem colourOp_colourOp_self (c : I) {p q : σ} (hpq : p ≠ q) (g : MvPolynomial σ k) :
    colourOp G o c c p q (colourOp G o c c p q g) = 0 := by
  rw [colourOp_self, colourOp_self, Soergel.demazure_demazure hpq]

variable {G o} in
open Classical in
/-- A double crossing of strands of different colours `c`, `d` acts by `X p + X q` if `c`, `d`
are joined by an edge and by the identity otherwise. -/
theorem colourOp_colourOp_of_ne (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c)) {c d : I}
    (h : c ≠ d) (p q : σ) (g : MvPolynomial σ k) :
    colourOp G o d c p q (colourOp G o c d p q g) =
      (if G.Adj c d then X p + X q else 1) * g := by
  rw [colourOp_of_ne G o h, colourOp_of_ne G o h.symm, map_mul, rename_edgeFactor, rename_X,
    rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right, Soergel.rename_swap_rename_swap,
    ← mul_assoc, edgeFactor_comm G o c d, mul_comm (edgeFactor G o d c _ _),
    edgeFactor_mul_edgeFactor ho]

/-- Crossings of two disjoint pairs of strands commute. -/
theorem colourOp_comm_of_disjoint (c d c' d' : I) {p q r s : σ} (hpq : p ≠ q) (hrs : r ≠ s)
    (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (g : MvPolynomial σ k) :
    colourOp G o c d p q (colourOp G o c' d' r s g) =
      colourOp G o c' d' r s (colourOp G o c d p q g) := by
  have inv1 : rename (Equiv.swap p q) (edgeFactor G o c' d' (X r) (X s) : MvPolynomial σ k) =
      edgeFactor G o c' d' (X r) (X s) := by
    rw [rename_edgeFactor, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hpr.symm hqr.symm,
      Equiv.swap_apply_of_ne_of_ne hps.symm hqs.symm]
  have inv2 : rename (Equiv.swap r s) (edgeFactor G o c d (X p) (X q) : MvPolynomial σ k) =
      edgeFactor G o c d (X p) (X q) := by
    rw [rename_edgeFactor, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hpr hps,
      Equiv.swap_apply_of_ne_of_ne hqr hqs]
  by_cases h : c = d
  · subst h
    by_cases h' : c' = d'
    · subst h'
      simp only [colourOp_self]
      exact Soergel.demazure_comm_of_disjoint hpq hrs hpr hps hqr hqs g
    · simp only [colourOp_self, colourOp_of_ne G o h']
      rw [Soergel.demazure_invariant_mul hpq inv1,
        Soergel.rename_swap_demazure_of_disjoint hpq hpr.symm hqr.symm hps.symm hqs.symm]
  · by_cases h' : c' = d'
    · subst h'
      simp only [colourOp_self, colourOp_of_ne G o h]
      rw [Soergel.demazure_invariant_mul hrs inv2,
        Soergel.rename_swap_demazure_of_disjoint hrs hpr hps hqr hqs]
    · simp only [colourOp_of_ne G o h, colourOp_of_ne G o h', map_mul, inv1, inv2]
      rw [Soergel.rename_swap_comm_of_disjoint hpr hps hqr hqs]
      ring

/-- A crossing commutes with the variable of a third strand. -/
theorem colourOp_X_mul_of_ne (c d : I) {p q r : σ} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (g : MvPolynomial σ k) :
    colourOp G o c d p q (X r * g) = X r * colourOp G o c d p q g := by
  have inv : rename (Equiv.swap p q) (X r : MvPolynomial σ k) = X r := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hrp hrq]
  by_cases h : c = d
  · subst h
    simp only [colourOp_self]
    exact Soergel.demazure_invariant_mul hpq inv g
  · simp only [colourOp_of_ne G o h, map_mul, inv]
    ring

/-- A crossing of strands of different colours carries the variable of the left strand to the
variable of the right strand. -/
theorem colourOp_X_left_mul_of_ne {c d : I} (h : c ≠ d) (p q : σ) (g : MvPolynomial σ k) :
    colourOp G o c d p q (X p * g) = X q * colourOp G o c d p q g := by
  simp only [colourOp_of_ne G o h, map_mul, rename_X, Equiv.swap_apply_left]
  ring

/-- A crossing of strands of different colours carries the variable of the right strand to the
variable of the left strand. -/
theorem colourOp_X_right_mul_of_ne {c d : I} (h : c ≠ d) (p q : σ) (g : MvPolynomial σ k) :
    colourOp G o c d p q (X q * g) = X p * colourOp G o c d p q g := by
  simp only [colourOp_of_ne G o h, map_mul, rename_X, Equiv.swap_apply_right]
  ring

/-- The nilHecke relation `τ x_a = x_{a+1} τ + 1` for a crossing of strands of one colour. -/
theorem colourOp_X_left_mul_self (c : I) {p q : σ} (hpq : p ≠ q) (g : MvPolynomial σ k) :
    colourOp G o c c p q (X p * g) = X q * colourOp G o c c p q g + g := by
  simp only [colourOp_self]
  rw [Soergel.demazure_mul hpq, Soergel.demazure_X_left hpq, rename_X, Equiv.swap_apply_left]
  ring

/-- The nilHecke relation `τ x_{a+1} + 1 = x_a τ` for a crossing of strands of one colour. -/
theorem colourOp_X_right_mul_self (c : I) {p q : σ} (hpq : p ≠ q) (g : MvPolynomial σ k) :
    colourOp G o c c p q (X q * g) + g = X p * colourOp G o c c p q g := by
  simp only [colourOp_self]
  rw [Soergel.demazure_mul hpq, Soergel.demazure_X_right hpq, rename_X, Equiv.swap_apply_right]
  ring

/-- The braid relation for strands coloured `c c d` with `c ≠ d`. -/
theorem colourOp_braid_left {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {c d : I}
    (h : c ≠ d) (g : MvPolynomial σ k) :
    colourOp G o c d x y (colourOp G o c d y z (colourOp G o c c x y g)) =
      colourOp G o c c y z (colourOp G o c d x y (colourOp G o c d y z g)) := by
  have s1y : rename (Equiv.swap x y) (X y : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_right]
  have s1z : rename (Equiv.swap x y) (X z : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
  have s2x : rename (Equiv.swap y z) (X x : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxy hxz]
  have s2y : rename (Equiv.swap y z) (X y : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_left]
  have s2z : rename (Equiv.swap y z) (X z : MvPolynomial σ k) = X y := by
    rw [rename_X, Equiv.swap_apply_right]
  have inv : rename (Equiv.swap y z)
      (edgeFactor G o c d (X x) (X y) * edgeFactor G o c d (X x) (X z) : MvPolynomial σ k) =
      edgeFactor G o c d (X x) (X y) * edgeFactor G o c d (X x) (X z) := by
    rw [map_mul, rename_edgeFactor, rename_edgeFactor, s2x, s2y, s2z, mul_comm]
  simp only [colourOp_self, colourOp_of_ne G o h, map_mul, rename_edgeFactor, s1y, s1z]
  rw [← mul_assoc, ← mul_assoc, Soergel.demazure_invariant_mul hyz inv,
    Soergel.rename_equiv_demazure (Equiv.swap y z) hxy, Equiv.swap_apply_of_ne_of_ne hxy hxz,
    Equiv.swap_apply_left, Soergel.rename_equiv_demazure (Equiv.swap x y) hxz,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]

/-- The braid relation for strands coloured `c d d` with `c ≠ d`. -/
theorem colourOp_braid_right {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {c d : I}
    (h : c ≠ d) (g : MvPolynomial σ k) :
    colourOp G o d d x y (colourOp G o c d y z (colourOp G o c d x y g)) =
      colourOp G o c d y z (colourOp G o c d x y (colourOp G o d d y z g)) := by
  have s1x : rename (Equiv.swap x y) (X x : MvPolynomial σ k) = X y := by
    rw [rename_X, Equiv.swap_apply_left]
  have s1y : rename (Equiv.swap x y) (X y : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_right]
  have s1z : rename (Equiv.swap x y) (X z : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
  have s2x : rename (Equiv.swap y z) (X x : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxy hxz]
  have s2y : rename (Equiv.swap y z) (X y : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_left]
  have inv : rename (Equiv.swap x y)
      (edgeFactor G o c d (X y) (X z) * edgeFactor G o c d (X x) (X z) : MvPolynomial σ k) =
      edgeFactor G o c d (X y) (X z) * edgeFactor G o c d (X x) (X z) := by
    rw [map_mul, rename_edgeFactor, rename_edgeFactor, s1x, s1y, s1z, mul_comm]
  simp only [colourOp_self, colourOp_of_ne G o h, map_mul, rename_edgeFactor, s2x, s2y]
  rw [← mul_assoc, ← mul_assoc, Soergel.demazure_invariant_mul hxy inv,
    Soergel.rename_equiv_demazure (Equiv.swap x y) hyz, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
    Soergel.rename_equiv_demazure (Equiv.swap y z) hxz, Equiv.swap_apply_of_ne_of_ne hxy hxz,
    Equiv.swap_apply_right]

/-- The braid relation between the crossings of three neighbouring strands coloured `p q r`,
unless `p = r ≠ q`. -/
theorem colourOp_braid {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {p q r : I}
    (h : ¬ (p = r ∧ p ≠ q)) (g : MvPolynomial σ k) :
    colourOp G o q r x y (colourOp G o p r y z (colourOp G o p q x y g)) =
      colourOp G o p q y z (colourOp G o p r x y (colourOp G o q r y z g)) := by
  by_cases hpq : p = q
  · subst hpq
    by_cases hpr : p = r
    · subst hpr
      simp only [colourOp_self]
      exact Soergel.demazure_braid hxy hxz hyz g
    · exact colourOp_braid_left G o hxy hxz hyz hpr g
  · by_cases hqr : q = r
    · subst hqr
      exact colourOp_braid_right G o hxy hxz hyz hpq g
    · have hpr : p ≠ r := fun h' => h ⟨h', hpq⟩
      have s1x : rename (Equiv.swap x y) (X x : MvPolynomial σ k) = X y := by
        rw [rename_X, Equiv.swap_apply_left]
      have s1y : rename (Equiv.swap x y) (X y : MvPolynomial σ k) = X x := by
        rw [rename_X, Equiv.swap_apply_right]
      have s1z : rename (Equiv.swap x y) (X z : MvPolynomial σ k) = X z := by
        rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
      have s2x : rename (Equiv.swap y z) (X x : MvPolynomial σ k) = X x := by
        rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxy hxz]
      have s2y : rename (Equiv.swap y z) (X y : MvPolynomial σ k) = X z := by
        rw [rename_X, Equiv.swap_apply_left]
      have s2z : rename (Equiv.swap y z) (X z : MvPolynomial σ k) = X y := by
        rw [rename_X, Equiv.swap_apply_right]
      simp only [colourOp_of_ne G o hpq, colourOp_of_ne G o hqr, colourOp_of_ne G o hpr, map_mul,
        rename_edgeFactor, s1x, s1y, s1z, s2x, s2y, s2z]
      rw [Soergel.rename_swap_braid hxz hyz, Soergel.rename_swap_braid' hxy hxz]
      ring

variable {G o} in
open Classical in
/-- The braid relation between the crossings of three neighbouring strands coloured `p q p`,
`p ≠ q`: the two sides differ by the identity if `p`, `q` are joined by an edge, and agree
otherwise. -/
theorem colourOp_braid_of_eq (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c)) {x y z : σ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {p q : I} (hpq : p ≠ q) (g : MvPolynomial σ k) :
    colourOp G o q p x y (colourOp G o p p y z (colourOp G o p q x y g)) =
      colourOp G o p q y z (colourOp G o p p x y (colourOp G o q p y z g)) +
        (if G.Adj p q then g else 0) := by
  have s1x : rename (Equiv.swap x y) (X x : MvPolynomial σ k) = X y := by
    rw [rename_X, Equiv.swap_apply_left]
  have s1y : rename (Equiv.swap x y) (X y : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_right]
  have s2y : rename (Equiv.swap y z) (X y : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_left]
  have s2z : rename (Equiv.swap y z) (X z : MvPolynomial σ k) = X y := by
    rw [rename_X, Equiv.swap_apply_right]
  have s3x : rename (Equiv.swap x z) (X x : MvPolynomial σ k) = X z := by
    rw [rename_X, Equiv.swap_apply_left]
  have s3y : rename (Equiv.swap x z) (X y : MvPolynomial σ k) = X y := by
    rw [rename_X, Equiv.swap_apply_of_ne_of_ne hxy.symm hyz]
  have s3z : rename (Equiv.swap x z) (X z : MvPolynomial σ k) = X x := by
    rw [rename_X, Equiv.swap_apply_right]
  simp only [colourOp_self, colourOp_of_ne G o hpq, colourOp_of_ne G o hpq.symm]
  rw [Soergel.rename_equiv_demazure (Equiv.swap x y) hyz, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm,
    Soergel.rename_equiv_demazure (Equiv.swap y z) hxy, Equiv.swap_apply_of_ne_of_ne hxy hxz,
    Equiv.swap_apply_left]
  simp only [map_mul, rename_edgeFactor, s1x, s1y, s2y, s2z, Soergel.rename_swap_rename_swap]
  by_cases hadj : G.Adj p q
  · by_cases ho1 : o p q
    · have ho2 : ¬ o q p := (ho p q hadj).1 ho1
      have e1 : ∀ u v : MvPolynomial σ k, edgeFactor G o p q u v = u + v :=
        fun u v => if_pos ⟨hadj, ho1⟩
      have e2 : ∀ u v : MvPolynomial σ k, edgeFactor G o q p u v = 1 :=
        fun u v => if_neg fun h => ho2 h.2
      simp only [e1, e2, one_mul, if_pos hadj]
      rw [Soergel.demazure_mul hxz, map_add, Soergel.demazure_X_left hxz,
        Soergel.demazure_X_of_ne hxz hxy.symm hyz, map_add, s3x, s3y]
      ring
    · have ho2 : o q p := not_not.1 fun h => ho1 ((ho p q hadj).2 h)
      have e1 : ∀ u v : MvPolynomial σ k, edgeFactor G o p q u v = 1 :=
        fun u v => if_neg fun h => ho1 h.2
      have e2 : ∀ u v : MvPolynomial σ k, edgeFactor G o q p u v = u + v :=
        fun u v => if_pos ⟨hadj.symm, ho2⟩
      simp only [e1, e2, one_mul, if_pos hadj]
      rw [Soergel.demazure_mul hxz, map_add, Soergel.demazure_X_right hxz,
        Soergel.demazure_X_of_ne hxz hxy.symm hyz, map_add, s3z, s3y]
      ring
  · have e1 : ∀ u v : MvPolynomial σ k, edgeFactor G o p q u v = 1 :=
      fun u v => if_neg fun h => hadj h.1
    have e2 : ∀ u v : MvPolynomial σ k, edgeFactor G o q p u v = 1 :=
      fun u v => if_neg fun h => hadj h.1.symm
    simp only [e1, e2, one_mul, if_neg hadj, add_zero]

end Colour

end KLRAlgebra
