import Canon.Lemmas.KhovanovRozansky.Moves.QuotientCube

/-!
# Cubes of quotients whose differential runs along the edges

The cube of resolutions of a braid word has the vertices `Fin L → Bool`, one coordinate for each
letter, and its differential goes along the edges: it changes one coordinate `j` from a value
`e j` to the other value.  This file treats such a cube of quotients, whose coefficient from a
vertex `ε'` to a vertex `ε` is a sum, over the coordinates `j`, of terms supported on the edge
that changes the coordinate `j` from `e j` to `!e j`.

* `KhovanovRozansky.QuotientCube.D_eq_zero_of_coef`: the differential between two vertices
  vanishes when its coefficient does.
* `KhovanovRozansky.QuotientCube.coef_update_of_coef`: the coefficient of an edge is its term.
* `KhovanovRozansky.QuotientCube.sum_D_eq_of_coef`: the sum of the differentials into a vertex
  over all sources is the sum over the coordinates.
-/

open MvPolynomial MatrixFactorization

namespace KhovanovRozansky

namespace QuotientCube

/-- The differential of a cube of quotients between two vertices vanishes when its coefficient
is zero. -/
theorem D_eq_zero_of_coef {ι T : Type} (C : QuotientCube ι T) {t u : T} (h : C.coef t u = 0)
    (y : MvPolynomial ι ℚ ⧸ C.I t) : C.D t u y = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [D_mk, h, zero_mul, map_zero]

/-- **The coefficient of an edge** of a cube whose coefficients are supported on the edges: from
the vertex that differs from `ε` at the coordinate `j` only, where it has the value `e j`, to
`ε`, it is the term of the coordinate `j`. -/
theorem coef_update_of_coef {L : ℕ} {ι : Type} (C : QuotientCube ι (Fin L → Bool))
    (e : Fin L → Bool) (c : Fin L → (Fin L → Bool) → MvPolynomial ι ℚ)
    (hcoef : ∀ ε' ε, C.coef ε' ε =
      ∑ j, if ε' j = e j ∧ ε = Function.update ε' j (!e j) then c j ε' else 0)
    (ε : Fin L → Bool) (j : Fin L) (hj : ε j = !e j) :
    C.coef (Function.update ε j (e j)) ε = c j (Function.update ε j (e j)) := by
  rw [hcoef, Finset.sum_eq_single j]
  · rw [if_pos]
    refine ⟨Function.update_self .., ?_⟩
    rw [Function.update_idem, ← hj, Function.update_eq_self]
  · intro j' _ hj'
    refine if_neg fun h => ?_
    have h2 := congrFun h.2 j
    rw [Function.update_of_ne (Ne.symm hj'), Function.update_self, hj] at h2
    cases h' : e j <;> simp [h'] at h2
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- **The differential of a cube whose coefficients are supported on the edges**: the sum of the
differentials into a vertex `ε` over all sources is the sum, over the coordinates `j` at which
`ε` has the value `!e j`, of the differential from the vertex that differs from `ε` at `j`
only. -/
theorem sum_D_eq_of_coef {L : ℕ} {ι : Type} (C : QuotientCube ι (Fin L → Bool))
    (e : Fin L → Bool) (c : Fin L → (Fin L → Bool) → MvPolynomial ι ℚ)
    (hcoef : ∀ ε' ε, C.coef ε' ε =
      ∑ j, if ε' j = e j ∧ ε = Function.update ε' j (!e j) then c j ε' else 0)
    (x : ∀ ε, MvPolynomial ι ℚ ⧸ C.I ε) (ε : Fin L → Bool) :
    ∑ ε', C.D ε' ε (x ε') = ∑ j, if ε j = !e j then
      C.D (Function.update ε j (e j)) ε (x (Function.update ε j (e j))) else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (fun j => Function.update ε j (e j))
      ↑(Finset.univ.filter fun j => ε j = !e j) := by
    intro j hj j' _ h
    by_contra hne
    have h2 := congrFun h j
    simp only at h2
    rw [Function.update_self, Function.update_of_ne hne,
      (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2] at h2
    cases h' : e j <;> simp [h'] at h2
  rw [← Finset.sum_image (f := fun ε' => C.D ε' ε (x ε')) hinj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun ε' _ hε' => ?_
  refine D_eq_zero_of_coef C ?_ _
  rw [hcoef]
  refine Finset.sum_eq_zero fun j _ => if_neg fun h => hε' ?_
  refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · rw [h.2, Function.update_self]
  · rw [h.2, Function.update_idem, ← h.1, Function.update_eq_self]

end QuotientCube

end KhovanovRozansky
