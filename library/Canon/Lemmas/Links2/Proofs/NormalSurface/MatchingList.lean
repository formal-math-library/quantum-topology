import Canon.Lemmas.NormalSurface.Gluing.CoordinateList
import Canon.NormalSurfaces.Counting

/-!
# The matching equations as a check on lists

The check `NormalSurface.isMatchingList` reads a gluing of all faces of `n` tetrahedra and ten
numbers for each tetrahedron from two lists: four triangles, three squares and three octagons.
The official matching equations `NormalSurfaces.SatisfiesMatching` are those of the first seven
numbers, for gluings that may have free faces. On the common domain, all faces glued and no
octagon, the two conditions are the same.

## Main results

* `Published2.Links.NormalSurface.isMatchingList_iff_satisfiesMatching`
* `Published2.Links.NormalSurface.satisfiesMatching_iff_isMatchingList`
-/

open NormalSurface NormalSurfaces

namespace Published2.Links.NormalSurface

/-- The arcs of one piece of each of the first seven kinds, in the two versions. -/
theorem arcNumber_castLE : ∀ (k : Fin 7) (a b : Fin 4), b ≠ a →
    arcNumber (k.castLE (by norm_num)) a b = (if k = b.castLE (by norm_num) then 1 else 0) +
      if 4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k) then 1 else 0 := by
  decide

variable {n : ℕ}

/-- The arcs that triangles and squares leave at a corner are counted in the same way. -/
theorem sum_arcNumber_mul_eq_arcsAt (x : Fin n × Fin 7 → ℕ) (t : Fin n) {a b : Fin 4}
    (hab : b ≠ a) :
    ∑ k : Fin 7, arcNumber (k.castLE (by norm_num)) a b * x (t, k) = arcsAt x t a b := by
  simp only [arcNumber_castLE _ a b hab, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, arcsAt, Finset.sum_filter]

/-- The arcs counted on a list without octagons are those that its triangles and squares leave. -/
theorem arcListSum_eq_arcsAt {l : List ℕ}
    (hl : ∀ (t : Fin n) (k : Fin 3), coordAt l t (7 + k) = 0) (t : Fin n) {a b : Fin 4}
    (hab : b ≠ a) :
    arcListSum l t a b = arcsAt (fun p : Fin n × Fin 7 => coordAt l p.1 p.2) t a b := by
  rw [← sum_arcNumber_mul_eq_arcsAt _ t hab, arcListSum, sumBelow_eq_univ]
  refine (Fin.sum_univ_add (a := 7) (b := 3) fun k => arcNat k a b * coordAt l t k).trans ?_
  simp only [Fin.val_natAdd, hl, mul_zero, Finset.sum_const_zero, add_zero, Fin.val_castAdd]
  exact Finset.sum_congr rfl fun k _ =>
    congrArg (· * coordAt l t k) (arcNat_eq (k.castLE (by norm_num)) a b)

/-- No arc of a face goes round the corner opposite it. -/
theorem arcListSum_self (l : List ℕ) (t : ℕ) (a : Fin 4) : arcListSum l t a a = 0 := by
  have h : ∀ k : Fin 10, arcNat k a a = 0 := fun k => by simp [arcNat_eq, arcNumber]
  simp only [arcListSum, sumBelow_eq_univ, h, zero_mul, Finset.sum_const_zero]

/-- **The check of the matching equations.** For a gluing `g` of all faces of `n` tetrahedra and a
list `l` of coordinates, ten for each tetrahedron, whose octagon coordinates are zero, the check
`isMatchingList` succeeds exactly when the seven triangle and square coordinates satisfy the
official matching equations of `g`. -/
theorem isMatchingList_iff_satisfiesMatching (g : TetrahedralGluing (Fin n)) {l : List ℕ}
    (hl : ∀ (t : Fin n) (k : Fin 3), coordAt l t (7 + k) = 0) :
    isMatchingList g.numberList l = true ↔
      SatisfiesMatching g.toPartialGluing fun p => coordAt l p.1 p.2 := by
  simp only [isMatchingList, g.headI_numberList, allBelow_iff_forall_fin, beq_iff_eq,
    g.partnerAt_numberList, g.partnerFaceAt_numberList, g.imageAt_numberList]
  constructor
  · rintro h t a u σ hu b hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
    have hb' : g.vertexMap (t, a) b ≠ (g.partner (t, a)).2 := fun e =>
      hb ((g.vertexMap (t, a)).injective (e.trans (g.vertexMap_self (t, a)).symm))
    rw [← arcListSum_eq_arcsAt hl t hb, ← arcListSum_eq_arcsAt hl _ hb']
    exact h t a b
  · intro h t a b
    by_cases hb : b = a
    · subst hb
      rw [arcListSum_self, g.vertexMap_self (t, b), arcListSum_self]
    · have hb' : g.vertexMap (t, a) b ≠ (g.partner (t, a)).2 := fun e =>
        hb ((g.vertexMap (t, a)).injective (e.trans (g.vertexMap_self (t, a)).symm))
      rw [arcListSum_eq_arcsAt hl t hb, arcListSum_eq_arcsAt hl _ hb']
      exact h t a _ _ rfl b hb

/-- **The official matching equations as a check.** A vector of triangle and square coordinates
satisfies the official matching equations of a gluing of all faces exactly when the list that adds
three zeros for the octagons of each tetrahedron passes the check. -/
theorem satisfiesMatching_iff_isMatchingList (g : TetrahedralGluing (Fin n))
    (x : Fin n × Fin 7 → ℕ) :
    SatisfiesMatching g.toPartialGluing x ↔
      isMatchingList g.numberList
        (coordinateList fun p => if h : p.2.val < 7 then x (p.1, ⟨p.2, h⟩) else 0) = true := by
  have hc := coordAt_coordinateList fun p : Fin n × Fin 10 =>
    if h : p.2.val < 7 then x (p.1, ⟨p.2, h⟩) else 0
  rw [isMatchingList_iff_satisfiesMatching g fun t k => by simpa using hc t (k.natAdd 7)]
  refine iff_of_eq (congrArg _ (funext fun p => ?_))
  simpa using (hc p.1 (p.2.castLE (by norm_num))).symm

end Published2.Links.NormalSurface
