import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Arrows between 1-morphisms, placed in the third direction

A 3-uple simplicial space with discrete levels, used as a test object. It has one object; its
1-morphisms of the first direction are the integers, composed by addition; it has no
non-identity 1-morphism in the second direction; and in the third direction any two
1-morphisms of the first direction are joined by exactly one arrow. So it is not essentially
constant behind a `0` at its second place, although all its levels with first index `0` are
points.

## Main definitions and results

* `HigherCat.chaoticDeloop`: the 3-uple simplicial space.
* `HigherCat.isIso_chaoticDeloop_map`: its structure maps between levels with first index `0`
  are isomorphisms.
* `HigherCat.not_isWeakEquivalence_chaoticDeloop_map`: its degeneracies in the third direction,
  over a 1-morphism of the first, are not weak homotopy equivalences.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The sets of multi-simplices of `chaoticDeloop`: a multi-simplex of shape `(a, b, c)` is a
family `v` of integers indexed by the vertices of `⦋a⦌` and the vertices of `⦋c⦌` that vanishes
at the vertex `0` of `⦋a⦌`. A map of multi-indices reindexes the family and subtracts its values
at the image of the vertex `0`. -/
def chaoticDeloopSet : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj K := {v : Fin ((K.unop 0).len + 1) → Fin ((K.unop 2).len + 1) → ℤ // v 0 = 0}
  map {K K'} φ := ↾fun v => ⟨fun i j =>
    v.1 ((φ.unop 0).toOrderHom i) ((φ.unop 2).toOrderHom j) -
      v.1 ((φ.unop 0).toOrderHom 0) ((φ.unop 2).toOrderHom j), funext fun _ => sub_self _⟩
  map_id K := by
    ext v i j
    show v.1 i j - v.1 0 j = v.1 i j
    rw [v.2]
    exact sub_zero _
  map_comp φ ψ := by
    ext v i j
    exact (sub_sub_sub_cancel_right _ _ _).symm

/-- The 3-uple simplicial space with discrete levels whose multi-simplices of shape `(a, b, c)`
are the families of integers indexed by the vertices of `⦋a⦌` and of `⦋c⦌` that vanish at the
vertex `0` of `⦋a⦌`: one object, the integers as 1-morphisms of the first direction, nothing in
the second direction, and exactly one arrow of the third direction between any two 1-morphisms
of the first. -/
def chaoticDeloop : NUpleSimplicialSpace.{0} 3 :=
  chaoticDeloopSet ⋙ discrete

/-- A level of `chaoticDeloop` with first index `0` has at most one multi-simplex. -/
theorem chaoticDeloopSet.eq_of_len_eq_zero {K : Fin 3 → SimplexCategory} (h : (K 0).len = 0)
    (v w : chaoticDeloopSet.obj (op K)) : v = w := by
  refine Subtype.ext (funext fun i => ?_)
  have hi : i = 0 := Fin.ext (by have := i.isLt; simp only [unop_op] at this ⊢; omega)
  rw [hi]
  exact v.2.trans w.2.symm

/-- The structure maps of `chaoticDeloop` between levels with first index `0` are
isomorphisms: these levels are points. -/
theorem isIso_chaoticDeloop_map {K K' : Fin 3 → SimplexCategory} (φ : K ⟶ K')
    (h : (K 0).len = 0) (h' : (K' 0).len = 0) : IsIso (chaoticDeloop.map φ.op) := by
  have : IsIso (chaoticDeloopSet.map φ.op) := by
    rw [isIso_iff_bijective]
    exact ⟨fun v w _ => chaoticDeloopSet.eq_of_len_eq_zero h' v w,
      fun v => ⟨⟨0, rfl⟩, chaoticDeloopSet.eq_of_len_eq_zero h _ v⟩⟩
  exact Functor.map_isIso discrete (chaoticDeloopSet.map φ.op)

/-- A structure map of `chaoticDeloop` into a level `(a, b, c)` with `a ≠ 0` and `c ≠ 0` from a
level with third index `0` is not a weak homotopy equivalence: it misses the families that are
not constant in the third direction. -/
theorem not_isWeakEquivalence_chaoticDeloop_map {K K' : Fin 3 → SimplexCategory} (φ : K ⟶ K')
    (h : (K' 2).len = 0) (h₀ : (K 0).len ≠ 0) (h₂ : (K 2).len ≠ 0) :
    ¬ IsWeakEquivalence (chaoticDeloop.map φ.op) := by
  intro hw
  have hi : IsIso (chaoticDeloopSet.map φ.op) := (isWeakEquivalence_discrete_map_iff_isIso _).1 hw
  rw [isIso_iff_bijective] at hi
  let v₀ : chaoticDeloopSet.obj (op K) :=
    ⟨fun i j => if i = 0 then 0 else ((j : ℕ) : ℤ), funext fun _ => if_pos rfl⟩
  obtain ⟨w, hw⟩ := hi.2 v₀
  have hc : (φ 2).toOrderHom 0 = (φ 2).toOrderHom (Fin.last _) :=
    Fin.ext (by have h₁ := ((φ 2).toOrderHom 0).isLt
                have h₂ := ((φ 2).toOrderHom (Fin.last _)).isLt
                omega)
  have e : v₀.1 (Fin.last _) 0 = v₀.1 (Fin.last _) (Fin.last _) := by
    rw [← hw]
    exact congrArg (fun t => w.1 ((φ 0).toOrderHom (Fin.last _)) t -
      w.1 ((φ 0).toOrderHom 0) t) hc
  have hl : (Fin.last (K 0).len) ≠ 0 := fun hl => h₀ (congrArg Fin.val hl)
  have e' : (0 : ℤ) = (((Fin.last (K 2).len : Fin ((K 2).len + 1)) : ℕ) : ℤ) := by
    have := e
    simp only [v₀] at this
    rw [if_neg hl, if_neg hl] at this
    exact this
  exact h₂ (by simpa using e'.symm)

end HigherCat
