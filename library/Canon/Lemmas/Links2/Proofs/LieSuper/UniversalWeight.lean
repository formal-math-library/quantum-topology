/-
The two universal weight systems of a metrised Lie superalgebra on chord diagrams agree.
-/
import Canon.Bridge.Proofs.ChordDiagram.Circles
import Canon.Lemmas.LieSuper.ClosedChord
import Canon.Lemmas.Links2.Proofs.LieSuper.Basic
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Universal

/-!
# The universal weight system of a Lie superalgebra in the two parts of the library

`Canon.FiniteType.universalLieWeightSystem` sends a chord diagram on the circle to an element of the
universal enveloping superalgebra: a sum over labellings of the points of the circle, with the
inverse Gram matrix at every chord and one sign for every crossing.  The official
`LieSuper.universalWeightSystem` is a sum over labellings of the chords, with dual vectors at the
second end points and the Koszul sign of a word.  They are equal on every chord diagram.

## Main results

* `Published2.Links.SuperLie.crossingSign_eq_crossSign`: the two signs of a matching of places.
* `Published2.Links.SuperLie.envelopingEquiv_envelopingWordValue`: the two values of a word.
* `Published2.Links.SuperLie.coe_universalWeightSystem_ofOther`: the two universal weight systems.
-/

noncomputable section

namespace Published2.Links.SuperLie

open Canon.FiniteType (chordEnds chordCrossings crossingSign koszulSign)

section Signs

variable {α : Type*} [DecidableEq α] {m : ℕ} {w : Fin m → α} {π : Equiv.Perm (Fin m)}

/-- The chords of a word, read off the involution that exchanges equal letters. -/
theorem mem_chordEnds_iff (h : ∀ i j, π i = j ↔ j ≠ i ∧ w j = w i) {q : Fin m × Fin m} :
    q ∈ chordEnds w ↔ q.1 < q.2 ∧ π q.1 = q.2 := by
  rw [Canon.FiniteType.mem_chordEnds, h]
  exact ⟨fun hq => ⟨hq.1, hq.1.ne', hq.2.symm⟩, fun hq => ⟨hq.1, hq.2.2.symm⟩⟩

/-- A product over the chords of a word is a product over their first ends. -/
theorem prod_chordEnds {M : Type*} [CommMonoid M] (h : ∀ i j, π i = j ↔ j ≠ i ∧ w j = w i)
    (f : Fin m → Fin m → M) :
    ∏ q ∈ chordEnds w, f q.1 q.2 = ∏ x, if x < π x then f x (π x) else 1 := by
  rw [← Finset.prod_filter]
  refine Finset.prod_nbij' Prod.fst (fun x => (x, π x)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h1, h2⟩ := (mem_chordEnds_iff h).1 hq
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 ▸ h1⟩
  · intro x hx
    exact (mem_chordEnds_iff h).2 ⟨(Finset.mem_filter.1 hx).2, rfl⟩
  · intro q hq
    exact Prod.ext rfl ((mem_chordEnds_iff h).1 hq).2
  · intro x _
    rfl
  · intro q hq
    rw [((mem_chordEnds_iff h).1 hq).2]

/-- **The two signs agree**: the product of the Koszul signs of the crossings of a word is the
official sign of the matching of its places. -/
theorem crossingSign_eq_crossSign (K : Type*) [CommRing K]
    (h : ∀ i j, π i = j ↔ j ≠ i ∧ w j = w i) (s : Fin m → ZMod 2) :
    crossingSign K w s = Jacobi.Diagram.crossSign K (fun y : Fin m => (y : ℕ)) π s := by
  have hk : ∀ a b : ZMod 2, koszulSign K a b = if a = 1 ∧ b = 1 then -1 else 1 := fun a b => by
    rcases Canon.FiniteType.zmod_two_eq a with rfl | rfl <;>
      rcases Canon.FiniteType.zmod_two_eq b with rfl | rfl <;> simp [koszulSign, ZMod.val_one]
  have h2 : Jacobi.Diagram.crossSign K (fun y : Fin m => (y : ℕ)) π s =
      ∏ p : Fin m × Fin m, if p.1 < p.2 ∧ p.2 < π p.1 ∧ π p.1 < π p.2 then
        koszulSign K (s p.1) (s p.2) else 1 := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
    simp only [Fin.val_fin_lt, hk]
    split_ifs with h3 h4 h5 h5 <;> first | rfl | (exfalso; tauto)
  rw [h2, ← Finset.prod_filter]
  refine Finset.prod_nbij' (fun r => (r.1.1, r.2.1)) (fun p => ((p.1, π p.1), (p.2, π p.2)))
    ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 hr
    obtain ⟨h6, h7⟩ := Finset.mem_product.1 h3
    have e1 := ((mem_chordEnds_iff h).1 h6).2
    have e2 := ((mem_chordEnds_iff h).1 h7).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    simp only [e1, e2]
    exact ⟨h4, h5⟩
  · intro p hp
    obtain ⟨-, h3, h4, h5⟩ := Finset.mem_filter.1 hp
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, h3, h4, h5⟩
    · exact (mem_chordEnds_iff h).2 ⟨h3.trans h4, rfl⟩
    · exact (mem_chordEnds_iff h).2 ⟨h4.trans h5, rfl⟩
  · intro r hr
    obtain ⟨h3, -⟩ := Finset.mem_filter.1 hr
    obtain ⟨h6, h7⟩ := Finset.mem_product.1 h3
    exact Prod.ext (Prod.ext rfl ((mem_chordEnds_iff h).1 h6).2)
      (Prod.ext rfl ((mem_chordEnds_iff h).1 h7).2)
  · intro p _
    rfl
  · intro r _
    rfl

end Signs

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  (g : Canon.FiniteType.LieSuperalgebra K L) {B : LinearMap.BilinForm K L}

/-- The homogeneous basis of the proofs, as a homogeneous basis of the official Lie
superalgebra. -/
def homogeneousBasis : (toOfficial g).HomogeneousBasis
    (Fin (Module.finrank K (g.part 0)) ⊕ Fin (Module.finrank K (g.part 1))) where
  basis := g.toSuperGrading.homogeneousBasis
  degree := g.toSuperGrading.homogeneousParity
  mem_part := g.toSuperGrading.isHomogeneousBasis_homogeneousBasis

/-- **The values of a word agree**: for a word in which every letter occurs twice, the product in
the enveloping superalgebra with the Casimir tensor at each pair of equal letters is the official
weight of the word. -/
theorem envelopingEquiv_envelopingWordValue (hB : g.IsMetric B) (l : List ℕ)
    (hl : ∀ a ∈ l, l.count a = 2) :
    envelopingEquiv g (g.envelopingWordValue B l.get) =
      LieSuper.universalWeightSystem.codeWeight (toOfficial g) B hB.nondegenerate l := by
  have h := isMetric_iff.1 hB
  let b := homogeneousBasis g
  let D : Jacobi.Diagram (Fin 0) (Fin l.length) := (Jacobi.chordTangle l hl).graph
  have hD : ∀ i j : Fin l.length, D.pair (Sum.inr i) = Sum.inr j ↔ j ≠ i ∧ l.get j = l.get i :=
    fun i j => Sum.inr_injective.eq_iff.trans (Jacobi.chordPartner_spec hl i j)
  have hπ : ∀ i j, LieSuper.legPerm D i = j ↔ j ≠ i ∧ l.get j = l.get i := fun i j => by
    rw [← hD i j, LieSuper.pair_inr_eq, Sum.inr_injective.eq_iff]
  have hG := h.isUnit_det_toMatrix b.basis
  rw [← LieSuper.sum_tensorCoeff_smul_prod_eq_codeWeight h b l hl D fun i j hij =>
    ((hD i j).1 hij).2, Canon.FiniteType.LieSuperalgebra.envelopingWordValue, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have key := Jacobi.Diagram.edgeWeight_eq_crossSign_mul Fin.val_injective (LieSuper.legPerm D)
    (LieSuper.legPerm_legPerm D) (LieSuper.legPerm_ne D) b.degree
    (fun i j => LieSuperalgebraB.casimirMatrix B b.basis i j)
    (fun i j hij => LieSuperalgebraB.casimirMatrix_eq_zero h b.mem_part hG hij) a
  rw [map_smul, map_list_prod, List.map_ofFn, LieSuper.tensorCoeff_eq_edgeWeight, key]
  congr 1
  · rw [crossingSign_eq_crossSign K hπ, prod_chordEnds hπ fun x y =>
      (LinearMap.BilinForm.toMatrix g.toSuperGrading.homogeneousBasis B)⁻¹ (a x) (a y)]
    rfl
  · refine congrArg List.prod (congrArg List.ofFn (funext fun k => ?_))
    exact envelopingEquiv_toEnvelopingAlgebra g _

variable {g} [CharZero K]

/-- **The universal weight systems agree**: on every chord diagram with `n` chords on the circle,
the official universal weight system of a metrised Lie superalgebra takes the value of
`Canon.FiniteType.universalLieWeightSystem`, under the isomorphism of the two universal enveloping
superalgebras.  The field has characteristic zero, as the official notion asks. -/
theorem coe_universalWeightSystem_ofOther (hB : g.IsMetric B) {n : ℕ}
    (D : Canon.FiniteType.ChordDiagram Canon.FiniteType.Skeleton.circle n) :
    (LieSuper.universalWeightSystem (toOfficial g) B (isMetric_iff.1 hB)
        (ChordDiagram.OnCircles.ofOther D) : LieSuper.UniversalEnveloping (toOfficial g)) =
      envelopingEquiv g (Canon.FiniteType.universalLieWeightSystem hB n D) := by
  obtain ⟨v, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  have hw := ChordDiagram.isCode_otherWords v
  have hspec := Classical.choose_spec (ChordDiagram.OnCircles.mk _ hw).2
  have hD : ChordDiagram.OnCircles.mk _ hspec.1 = ChordDiagram.OnCircles.mk _ hw :=
    Subtype.ext hspec.2
  have h := isMetric_iff.1 hB
  have e1 := LieSuperalgebraB.closedUniversalWeightSystem_ofChordDiagram_mk h hspec.1
  rw [hD, LieSuperalgebraB.closedUniversalWeightSystem_ofChordDiagram_mk h hw] at e1
  refine e1.symm.trans ?_
  rw [← envelopingEquiv_envelopingWordValue g hB _ (Jacobi.count_eq_two_of_isCode hw)]
  exact congrArg _ (g.envelopingWordValue_map Fin.val_injective _)

end Published2.Links.SuperLie

end
