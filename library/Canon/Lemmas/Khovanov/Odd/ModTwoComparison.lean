/-
Over a ring with `2 = 0` the odd complex is Khovanov's complex.
-/
import Canon.Khovanov.Odd.Homology
import Canon.Khovanov.Homology
import Canon.Lemmas.Homology.Subquotient
import Canon.Lemmas.Khovanov.LadybugFace
import Canon.Lemmas.Khovanov.Odd.ChainBasis
import Canon.Lemmas.Khovanov.Odd.EdgeDegree
import Canon.Lemmas.Khovanov.Odd.EvenEdge
import Canon.Lemmas.Khovanov.Odd.ModTwoEdges

/-!
# The odd complex modulo two

When `2 = 0` in the coefficient ring, the matrix of the odd differential in the basis of
enhanced states is the matrix of Khovanov's differential, for any arrows and any signs.  So the
two homologies agree in every bidegree.
-/

namespace KhovanovOdd

open Module Diagram OddKhovanov KhovanovB Function

universe u

variable {R : Type u} [CommRing R] {D : PD}

/-- The map of circles along an edge is the one that the arcs determine. -/
theorem circleTransfer_eq {s t : D.State} {f : D.Circle s → D.Circle t}
    (hf : ∀ e, f (D.circleOf s e) = D.circleOf t e) (z : D.Circle s) :
    circleTransfer D s t z = f z := by
  rcases z with ⟨d, hd⟩ | k
  · show D.dartCircle t d = f (Sum.inl ⟨d, hd⟩)
    have e : D.dartCircle s d = Sum.inl ⟨d, hd⟩ :=
      congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff s d).2 hd))
    rw [← e]
    exact (hf (D.edgeOf d)).symm
  · exact (hf (Sum.inr k)).symm

/-- The induced map of exterior algebras sends a circle to its image. -/
theorem transferHom_ι_basis (s t : D.State) (z : D.Circle s) :
    transferHom R D s t (ExteriorAlgebra.ι R ((Finsupp.basisSingleOne (R := R)) z)) =
      ExteriorAlgebra.ι R ((Finsupp.basisSingleOne (R := R)) (circleTransfer D s t z)) := by
  rw [transferHom, ExteriorAlgebra.map_apply_ι]
  simp only [Finsupp.coe_basisSingleOne, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- In a state in which the crossing `c` separates its strands, the circles through the turned
arrow are those through the darts `0` and `2`, in one order or the other. -/
theorem dartCircle_turned (a : Arrows D) (t : D.State) (c : D.Crossing)
    (hne : D.dartCircle t (c, 0) ≠ D.dartCircle t (c, 2)) :
    (D.dartCircle t (a.turnedTail c) = D.dartCircle t (c, 0) ∧
        D.dartCircle t (a.turnedHead c) = D.dartCircle t (c, 2)) ∨
      (D.dartCircle t (a.turnedTail c) = D.dartCircle t (c, 2) ∧
        D.dartCircle t (a.turnedHead c) = D.dartCircle t (c, 0)) := by
  have key : ∀ i : ZMod 4, (D.dartCircle t (c, i) = D.dartCircle t (c, 0) ∧
      D.dartCircle t (c, i + 2) = D.dartCircle t (c, 2)) ∨
      (D.dartCircle t (c, i) = D.dartCircle t (c, 2) ∧
        D.dartCircle t (c, i + 2) = D.dartCircle t (c, 0)) := by
    intro i
    have hopp := LadybugFace.dartCircle_ne_opp hne i
    rcases LadybugFace.dartCircle_eq_or t c i with h | h <;>
      rcases LadybugFace.dartCircle_eq_or t c (i + 2) with h' | h'
    · exact absurd (h.trans h'.symm) hopp
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd (h.trans h'.symm) hopp
  unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head PD.rot
  cases a c
  · simpa [show (1 + 2 : ZMod 4) = 2 + 1 from rfl] using key (0 + 1)
  · simpa [show (2 + 1 + 2 : ZMod 4) = 1 from rfl] using key (2 + 1)

/-- A unit of `ℤ` acts trivially when `2 = 0`. -/
theorem intCast_units_eq_one (h2 : (2 : R) = 0) (u : ℤˣ) : ((u : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_eq_iff_add_eq_zero,
      one_add_one_eq_two]
    exact h2

/-- The transfer of circles along a split picks, on every circle, a part of it. -/
theorem circleMap_circleTransfer {s t : D.State} {g : D.Circle t → D.Circle s}
    (hg : ∀ e, g (D.circleOf t e) = D.circleOf s e) (z : D.Circle s) :
    g (circleTransfer D s t z) = z := by
  rcases z with ⟨d, hd⟩ | k
  · show g (D.dartCircle t d) = _
    rw [← D.circleOf_edgeOf, hg, D.circleOf_edgeOf]
    exact congrArg Sum.inl (Subtype.ext ((D.circleRoot_eq_self_iff s d).2 hd))
  · exact hg (Sum.inr k)

/-- The generator of a circle is its basis vector. -/
theorem circleGen_eq_ι_basis (t : D.State) (d : D.Dart) :
    circleGen R D t d =
      ExteriorAlgebra.ι R (Finsupp.basisSingleOne (R := R) (D.dartCircle t d)) := by
  rw [circleGen, Finsupp.coe_basisSingleOne]

/-- **An odd edge map is the even one when `2 = 0`.** -/
theorem repr_edgeMap_circleBasis (h2 : (2 : R) = 0) (a : Arrows D) {s : D.State} {c : D.Crossing}
    (hs : s c = false) (l : D.Circle s → Bool) (l' : D.Circle (update s c true) → Bool) :
    (circleBasis R D (update s c true)).repr
        (edgeMap R a ⟨(s, c), hs⟩ (circleBasis R D s l)) l' =
      ((edgeIncidence mulCoeff comulCoeff D c ⟨s, l⟩ ⟨update s c true, l'⟩ : ℤ) : R) := by
  classical
  have hF0 : ∀ z, transferHom R D s (update s c true) (ExteriorAlgebra.ι R
      ((Finsupp.basisSingleOne (R := R)) z)) = ExteriorAlgebra.ι R
        ((Finsupp.basisSingleOne (R := R)) (circleTransfer D s (update s c true) z)) :=
    transferHom_ι_basis s (update s c true)
  by_cases heq : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
  · obtain ⟨hne, g, hg, -, hga, hgp⟩ := exists_circleMap_split D.isPlanar hs heq
    rw [edgeIncidence_of_split _ _ hs heq hne hg hgp, apply_ite (Int.cast : ℤ → R), Int.cast_zero]
    have hmap : edgeMap R a ⟨(s, c), hs⟩ (circleBasis R D s l) =
        (ExteriorAlgebra.ι R ((Finsupp.basisSingleOne (R := R))
            (D.dartCircle (update s c true) (a.turnedTail c))) -
          ExteriorAlgebra.ι R ((Finsupp.basisSingleOne (R := R))
            (D.dartCircle (update s c true) (a.turnedHead c)))) *
          transferHom R D s (update s c true) (circleBasis R D s l) := by
      rw [← circleGen_eq_ι_basis, ← circleGen_eq_ι_basis, edgeMap,
        if_pos (show Edge.IsSplit ⟨(s, c), hs⟩ from heq)]
      rfl
    rw [hmap]
    exact repr_split_pair_labelBasis (Finsupp.basisSingleOne (R := R) (ι := D.Circle s))
      (Finsupp.basisSingleOne (R := R) (ι := D.Circle (update s c true))) h2
      (transferHom R D s (update s c true)) hF0 hne hga (circleMap_circleTransfer hg) hgp
      (dartCircle_turned a _ c hne) l l'
  · obtain ⟨heq', f, hf, hsurj, hfa, hfp⟩ := exists_circleMap_merge D.isPlanar hs heq
    rw [edgeIncidence_of_merge _ _ hs heq heq' hf, apply_ite (Int.cast : ℤ → R), Int.cast_zero]
    have hmap : edgeMap R a ⟨(s, c), hs⟩ (circleBasis R D s l) =
        transferHom R D s (update s c true) (circleBasis R D s l) := by
      rw [edgeMap, if_neg (show ¬ Edge.IsSplit ⟨(s, c), hs⟩ from heq)]
      rfl
    rw [hmap]
    have hF : ∀ z, transferHom R D s (update s c true)
        (ExteriorAlgebra.ι R ((Finsupp.basisSingleOne (R := R)) z)) =
          ExteriorAlgebra.ι R ((Finsupp.basisSingleOne (R := R)) (f z)) := fun z => by
      rw [hF0, circleTransfer_eq hf]
    exact repr_merge_labelBasis (Finsupp.basisSingleOne (R := R) (ι := D.Circle s))
      (Finsupp.basisSingleOne (R := R) (ι := D.Circle (update s c true))) h2
      (transferHom R D s (update s c true)) hF heq hfa hsurj hfp l l'

/-- **The matrix of the odd differential is the even one when `2 = 0`.** -/
theorem repr_differential_chainBasis (h2 : (2 : R) = 0) (a : Arrows D)
    (ε : OddKhovanov.Edge D → ℤˣ) (x y : EnhancedState D) :
    (chainBasis R D).repr (OddKhovanov.differential R a ε (chainBasis R D x)) y =
      ((incidence D x y : ℤ) : R) := by
  classical
  simp only [OddKhovanov.differential, LinearMap.sum_apply,
    intCast_units_eq_one h2, one_smul, map_sum, Finsupp.finsetSum_apply]
  obtain ⟨T, hT⟩ : ∃ T : D.State × D.Crossing → R, ∀ p, T p =
      if p.1 = x.state then ((edgeIncidence mulCoeff comulCoeff D p.2 x y : ℤ) : R) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hedge : ∀ e : OddKhovanov.Edge D,
      (chainBasis R D).repr (edgeHom R a e (chainBasis R D x)) y = T e.1 := by
    rintro ⟨⟨s, c⟩, hs⟩
    rw [hT, chainBasis_repr, chainBasis_apply]
    obtain ⟨sx, lx⟩ := x
    obtain ⟨sy, ly⟩ := y
    change (circleBasis R D sy).repr (Pi.single (update s c true)
      (edgeMap R a ⟨(s, c), hs⟩ (Pi.single sx (circleBasis R D sx lx) s)) sy) ly = _
    by_cases h : s = sx
    · subst h
      rw [if_pos rfl, Pi.single_eq_same]
      by_cases hy : sy = update s c true
      · subst hy
        rw [Pi.single_eq_same]
        exact repr_edgeMap_circleBasis h2 a hs lx ly
      · rw [Pi.single_eq_of_ne hy, map_zero, Finsupp.zero_apply]
        unfold edgeIncidence
        rw [if_neg fun h' => hy h'.2.1, Int.cast_zero]
    · rw [if_neg h, Pi.single_eq_of_ne h, map_zero, Pi.single_zero, Pi.zero_apply, map_zero,
        Finsupp.zero_apply]
  rw [Finset.sum_congr rfl fun e _ => hedge e,
    ← Finset.sum_subtype (Finset.univ.filter fun p : D.State × D.Crossing => p.1 p.2 = false)
      (fun p => by simp) T,
    Finset.sum_filter_of_ne (fun p _ hp => by
      rw [hT] at hp
      split_ifs at hp with h
      · by_contra hne
        apply hp
        unfold edgeIncidence
        rw [if_neg (fun h' => hne (by rw [h]; exact h'.1)), Int.cast_zero]
      · exact absurd rfl hp),
    Fintype.sum_prod_type]
  simp only [hT]
  rw [Finset.sum_eq_single x.state (fun s _ h => by simp [h])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [if_true]
  unfold incidence cubeIncidence
  push_cast
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show ((edgeSign x.state c : ℤ) : R) = 1 from ?_, one_mul]
  unfold edgeSign
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one,
    neg_eq_iff_add_eq_zero.2 (show (1 : R) + 1 = 0 by rw [one_add_one_eq_two, h2]), one_pow]

/-- **Odd and even Khovanov homology agree when `2 = 0`**, in every bidegree. -/
theorem nonempty_homology_linearEquiv_of_two_eq_zero (h2 : (2 : R) = 0) (o : D.Orientation)
    (a : Arrows D) (ε : OddKhovanov.Edge D → ℤˣ) (i j : ℤ) :
    Nonempty (OddKhovanov.homology R D o a ε i j ≃ₗ[R] KhovanovB.homology R D o i j) := by
  classical
  -- the coordinates in the basis of enhanced states
  obtain ⟨J, hJ⟩ : ∃ J : (∀ s, CircleExterior R D s) ≃ₗ[R] (EnhancedState D → R),
      ∀ f x, J f x = (chainBasis R D).repr f x :=
    ⟨(chainBasis R D).equivFun, fun f x => (chainBasis R D).equivFun_apply f ▸ rfl⟩
  have hcomm : ∀ f, KhovanovB.differential R D (J f) =
      J (OddKhovanov.differential R a ε f) := by
    intro f
    funext y
    rw [KhovanovB.differential_apply, hJ]
    conv_rhs => rw [← (chainBasis R D).sum_repr f]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      repr_differential_chainBasis h2, hJ]
  have hpiece : ∀ i' j' : ℤ, (chainPiece R D o i' j').map J.toLinearMap = bracketPiece R D
      (i' + (Finset.univ.filter fun c => D.sign o c = -1).card)
      (j' - (Finset.univ.filter fun c => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card) := by
    intro i' j'
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩ x hx
      rw [LinearEquiv.coe_coe, hJ] at hx
      exact (mem_chainPiece_iff o i' j' f).1 hf x hx
    · intro hg
      refine ⟨J.symm g, (mem_chainPiece_iff o i' j' _).2 fun x hx => hg x ?_, J.apply_symm_apply g⟩
      rwa [← hJ, J.apply_symm_apply] at hx
  obtain ⟨e⟩ := Submodule.nonempty_subquotient_linearEquiv_of_injective (KhovanovB.differential R D)
    (OddKhovanov.differential R a ε) J.toLinearMap J.injective hcomm
    (chainPiece R D o i j) (chainPiece R D o (i - 1) j)
  rw [hpiece, hpiece] at e
  rw [show i - 1 + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) =
    i + ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) - 1 by ring] at e
  exact ⟨e⟩

end KhovanovOdd
