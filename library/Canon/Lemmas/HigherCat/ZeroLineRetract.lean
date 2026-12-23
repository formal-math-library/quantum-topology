import Canon.Lemmas.HigherCat.ZeroLineNerve

/-!
# The zero space is a retract of the line

In the category of the zero space and the line over the field with two elements
(`Canon.Lemmas.HigherCat.ZeroLineNerve`) the zero maps `c`, from the line to the zero space, and
`v`, from the zero space to the line, compose to the identity of the zero space, but `c`
followed by `v` is the zero map of the line and not its identity: the zero space is a retract
of the monoidal unit that is not isomorphic to it. In the 2-category with one object this gives
a unit and a counit that satisfy one triangle identity and not the other.

This file reads off, from an arrow of the homotopy category of a row of the double nerve
`HigherCat.zeroLineNerve`, whether it is the identity of the line, and proves that the
identity of the line does not factor through the zero space, also in composites of three maps.

## Main definitions

* `HigherCat.zeroLineNerve.isId u p q`: whether the arrow `u` between tuples of spaces is the
  identity of the line on the tensor product of the entries number `p + 1, …, q`.

## Main results

* `HigherCat.zeroLineNerve.isId_of_isComposite`: a composite is the identity of the line exactly
  when both maps are.
* `HigherCat.zeroLineNerve.isLine_tgt_of_isComposite_left`,
  `HigherCat.zeroLineNerve.isLine_tgt_of_isComposite_right`: if an identity is a composite of
  three maps, the spaces in between are the line wherever the given one is.
* `HigherCat.zeroLineNerve.exists_retract`: the zero maps between the line and the zero space
  exhibit the zero space as a retract of the line, and not the line as a retract of the zero
  space.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

section Arrows

variable {k : ℕ}

/-- Whether an arrow `u` of the homotopy category of the row `k` of the double nerve, a map
between `k`-tuples of spaces, is the identity of the line on the tensor product of the entries
number `p + 1, …, q`: `true` for the identity of the line and `false` for a zero map. -/
noncomputable def zeroLineNerve.isId (u : HoArrow (zeroLineNerve _⦋k⦌)) (p q : Fin (k + 1)) :
    Bool :=
  (((HoArrow.discreteEquiv (zeroLineRow k)).symm u).1 p q).val 0 1

/-- The arrow given by a chain of one map is the identity of the line where its map is. -/
theorem zeroLineNerve.isId_ofEdge (e : ((zeroLineNerve _⦋k⦌) _⦋1⦌) _⦋0⦌) (p q : Fin (k + 1)) :
    zeroLineNerve.isId (HoArrow.ofEdge e) p q =
      ((show MonoidChain (ZeroLineChain 1) k from e).1 p q).val 0 1 := by
  rw [zeroLineNerve.isId]
  exact congrArg (fun c : MonoidChain (ZeroLineChain 1) k => (c.1 p q).val 0 1)
    ((HoArrow.discreteEquiv (zeroLineRow k)).symm_apply_apply e)

/-- The identity arrow of a tuple is the identity of the line on the tensor products that are
the line. -/
theorem zeroLineNerve.isId_id (x : ((zeroLineNerve _⦋k⦌) _⦋0⦌) _⦋0⦌) (p q : Fin (k + 1)) :
    zeroLineNerve.isId (HoArrow.id x) p q = zeroLineNerve.isLine x p q := by
  rw [HoArrow.id_eq_ofEdge, zeroLineNerve.isId_ofEdge]
  rfl

/-- A composite is the identity of the line exactly when both maps are: the identity of the
line does not factor through the zero space. -/
theorem zeroLineNerve.isId_of_isComposite {u v w : HoArrow (zeroLineNerve _⦋k⦌)}
    (h : HoArrow.IsComposite u v w) (p q : Fin (k + 1)) :
    zeroLineNerve.isId w p q = (zeroLineNerve.isId u p q && zeroLineNerve.isId v p q) := by
  rw [HoArrow.isComposite_iff_exists_triangle
    (hasConstantPaths_discrete ((zeroLineRow k).obj (op ⦋0⦌)))] at h
  obtain ⟨t, rfl, rfl, rfl⟩ := h
  rw [zeroLineNerve.isId_ofEdge, zeroLineNerve.isId_ofEdge, zeroLineNerve.isId_ofEdge]
  exact (((show MonoidChain (ZeroLineChain 2) k from t).1 p q).and_val 0 1 2 (by decide)
    (by decide)).symm

/-- A map that is the identity of the line ends at the line. -/
theorem zeroLineNerve.isLine_tgt_of_isId {u : HoArrow (zeroLineNerve _⦋k⦌)} {p q : Fin (k + 1)}
    (h : zeroLineNerve.isId u p q = true) : zeroLineNerve.isLine u.tgt p q = true := by
  obtain ⟨e, rfl⟩ := HoArrow.exists_eq_ofEdge (X := zeroLineNerve _⦋k⦌)
    (hasConstantPaths_discrete ((zeroLineRow k).obj (op ⦋0⦌))) u
  rw [zeroLineNerve.isId_ofEdge] at h
  exact ((show MonoidChain (ZeroLineChain 1) k from e).1 p q).val_self_of_val (a := 0) (b := 1)
    (c := 1) (by decide) le_rfl h

/-- If the identity of a tuple `x` is the composite of a map `u` followed by the composite of
`a` and `b`, then every tensor product that is the line in `x` is the line in the tuple
between `a` and `b`. -/
theorem zeroLineNerve.isLine_tgt_of_isComposite_left {u a b z : HoArrow (zeroLineNerve _⦋k⦌)}
    {x : ((zeroLineNerve _⦋k⦌) _⦋0⦌) _⦋0⦌} (h : HoArrow.IsComposite a b z)
    (h' : HoArrow.IsComposite u z (HoArrow.id x)) (p q : Fin (k + 1))
    (hx : zeroLineNerve.isLine x p q = true) : zeroLineNerve.isLine a.tgt p q = true := by
  have h1 := zeroLineNerve.isId_of_isComposite h' p q
  rw [zeroLineNerve.isId_id, hx, eq_comm, Bool.and_eq_true] at h1
  have h2 := zeroLineNerve.isId_of_isComposite h p q
  rw [h1.2, eq_comm, Bool.and_eq_true] at h2
  exact zeroLineNerve.isLine_tgt_of_isId h2.1

/-- If the identity of a tuple `x` is the composite of the composite of `a` and `b` followed by
a map `w`, then every tensor product that is the line in `x` is the line in the tuple between
`a` and `b`. -/
theorem zeroLineNerve.isLine_tgt_of_isComposite_right {a b z w : HoArrow (zeroLineNerve _⦋k⦌)}
    {x : ((zeroLineNerve _⦋k⦌) _⦋0⦌) _⦋0⦌} (h : HoArrow.IsComposite a b z)
    (h' : HoArrow.IsComposite z w (HoArrow.id x)) (p q : Fin (k + 1))
    (hx : zeroLineNerve.isLine x p q = true) : zeroLineNerve.isLine a.tgt p q = true := by
  have h1 := zeroLineNerve.isId_of_isComposite h' p q
  rw [zeroLineNerve.isId_id, hx, eq_comm, Bool.and_eq_true] at h1
  have h2 := zeroLineNerve.isId_of_isComposite h p q
  rw [h1.1, eq_comm, Bool.and_eq_true] at h2
  exact zeroLineNerve.isLine_tgt_of_isId h2.1

end Arrows

section Faces

/-- The composite of the triangle on `a ≤ b ≤ c` of a simplex is the tensor product of the
entries between `a` and `c`. -/
theorem zeroLineNerve.isLine_δ_one_triangleOf {n : ℕ} (ω : ((zeroLineNerve _⦋n⦌) _⦋0⦌) _⦋0⦌)
    {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    zeroLineNerve.isLine (((zeroLineNerve.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf zeroLineNerve ω a b c)) 0 1 = zeroLineNerve.isLine ω a c := by
  change zeroLineNerve.isLine ω a (a ⊔ b ⊔ c) = zeroLineNerve.isLine ω a c
  rw [sup_eq_right.2 hab, sup_eq_right.2 hbc]

end Faces

section Retract

/-- The zero space is a retract of the line, and the line is not a retract of the zero space:
there are 2-morphisms `c`, from the identity 1-morphism of the object, the line, to the zero
space, and `v` back, such that `v` followed by `c` is the identity of the zero space, while `c`
followed by `v` is not the identity of the line. -/
theorem zeroLineNerve.exists_retract (x : ((zeroLineNerve _⦋0⦌) _⦋0⦌) _⦋0⦌) :
    ∃ c v : HoArrow (zeroLineNerve _⦋1⦌),
      c.src = degenerateSimplex zeroLineNerve 1 x ∧ c.tgt = zeroLineNerve.zeroPoint 1 ∧
      v.src = zeroLineNerve.zeroPoint 1 ∧ v.tgt = degenerateSimplex zeroLineNerve 1 x ∧
      HoArrow.IsComposite v c (HoArrow.id (zeroLineNerve.zeroPoint 1)) ∧
      ¬ HoArrow.IsComposite c v (HoArrow.id (degenerateSimplex zeroLineNerve 1 x)) := by
  have hx : degenerateSimplex zeroLineNerve 1 x =
      (MonoidChain.ofList [] 1 : MonoidChain (ZeroLineChain 0) 1) :=
    zeroLineNerve.ext_one ((zeroLineNerve.isLine_degenerateSimplex x).trans (by decide))
  rw [hx]
  let t : ((zeroLineNerve _⦋1⦌) _⦋2⦌) _⦋0⦌ :=
    (MonoidChain.ofList [⟨fun i j => decide (i = 1 ∧ j = 1), by decide, by decide⟩] 1 :
      MonoidChain (ZeroLineChain 2) 1)
  have ht := HoArrow.isComposite_of_triangle (X := zeroLineNerve _⦋1⦌) t
  have h1 : ((zeroLineNerve _⦋1⦌).δ 1).app (op ⦋0⦌) t =
      ((zeroLineNerve _⦋1⦌).σ 0).app (op ⦋0⦌) (zeroLineNerve.zeroPoint 1) :=
    MonoidChain.ext_val (by decide)
  rw [h1, ← HoArrow.id_eq_ofEdge] at ht
  refine ⟨_, _, ?_, ?_, ?_, ?_, ht, ?_⟩
  · exact MonoidChain.ext_val (by decide)
  · exact MonoidChain.ext_val (by decide)
  · exact MonoidChain.ext_val (by decide)
  · exact MonoidChain.ext_val (by decide)
  · intro h
    have h2 := zeroLineNerve.isLine_tgt_of_isComposite_id h 0 1 (by decide)
    exact absurd h2 (by decide)

end Retract

end HigherCat
