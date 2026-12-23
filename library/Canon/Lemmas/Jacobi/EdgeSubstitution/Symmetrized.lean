/-
Symmetrization of diagrams with a two-legged series in their edges.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Stu
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.SymmetrizationPairing

/-!
# Symmetrization of diagrams with a two-legged series in their edges

What is put into the edges of a diagram does not see the legs, so it commutes with the
symmetrization.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram
open SkeinStructure.LoopExpansion (PlacesAt symmetrizationAt_of_eq symmetrizationAt_diffOp)

variable {k : Type*} [Field k] [CharZero k] {S : Type} {κ κ' : S → SiteKind} {n : ℕ}

/-- Gluing a product is gluing one factor after the other, for combinations of diagrams. -/
theorem cutPairing_diffOp_apply (i : Colour n) (x : OpenSpace k)
    (X : TangleSpace k (cutKinds κ n SiteKind.asterisk)) (z : TangleSpace k (colourKinds n)) :
    cutPairing k κ (diffOp k (Sum.inr i) (Or.inl rfl) x X) z =
      cutPairing k κ X (atChord k i x * z) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, add_mul, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, ha]
  | hof C =>
    induction X using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
    | hof F => rw [diffOp_of_of, cutPairing_diffOp]

variable [DecidableEq S] {s : S} (hs : PlacesAt s κ κ') (hκ : ∀ u, u ≠ s → κ' u = κ u)

omit [DecidableEq S] in
include hκ in
/-- The kinds of the sites of the skeleton with colours differ at one site. -/
theorem cutKinds_of_ne (n : ℕ) (t : SiteKind) (u : S ⊕ Colour n) (hu : u ≠ Sum.inl s) :
    cutKinds κ' n t u = cutKinds κ n t u := by
  rcases u with u | u
  · exact hκ u fun h => hu (congrArg _ h)
  · rfl

omit [DecidableEq S] in
include hs in
theorem placesAt_cutKinds (n : ℕ) (t : SiteKind) :
    PlacesAt (Sum.inl s : S ⊕ Colour n) (cutKinds κ n t) (cutKinds κ' n t) := hs

/-- The symmetrization of a diagram from which the coloured legs are removed. -/
theorem symmetrizationAt_skeletonClass (F : TangleDiagram (S ⊕ Colour n)) :
    symmetrizationAt k s κ κ' hs hκ (F.skeletonClass k (cutKinds κ n SiteKind.asterisk)) =
      ((F.numLegs (Sum.inl s)).factorial : k)⁻¹ • ((F.legs (Sum.inl s)).permutations.map fun l =>
        (F.setLegs (Sum.inl s) l).skeletonClass k (cutKinds κ' n SiteKind.asterisk)).sum := by
  by_cases h : ∀ y, F.numLegs (Sum.inr y) = 0
  · have h' : ∀ l y, (F.setLegs (Sum.inl s) l).numLegs (Sum.inr y) = 0 := fun l y =>
      (numLegs_setLegs F _ _ _).trans (h y)
    refine (congrArg _ (dif_pos h)).trans ((symmetrizationAt_of_eq hs hκ _).trans ?_)
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun l _ => ?_))
    refine Eq.trans ?_ (dif_pos (h' l)).symm
    refine congrArg (of k κ') (mk_legs_congr _ (funext fun t => ?_) ..)
    by_cases ht : t = s
    · subst ht
      exact (Function.update_self _ _ _).trans (Function.update_self (β := fun _ => List F.L)
        (Sum.inl t) _ F.legs).symm
    · exact (Function.update_of_ne ht _ _).trans (Function.update_of_ne (β := fun _ => List F.L)
        (Sum.inl_injective.ne ht) _ F.legs).symm
  · refine (congrArg _ (dif_neg h)).trans ((map_zero _).trans
      ((smul_zero ((F.numLegs (Sum.inl s)).factorial : k)⁻¹).symm.trans ?_))
    refine congrArg _ (List.sum_eq_zero fun y hy => ?_).symm
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hy
    exact dif_neg fun h' => h fun y => (numLegs_setLegs F _ _ _).symm.trans (h' y)

/-- The symmetrization at a site commutes with gluing products at the colours. -/
theorem symmetrizationAt_cutPairing (x : Colour n → OpenSpace k) (l : List (Colour n))
    (X : TangleSpace k (cutKinds κ n SiteKind.asterisk)) :
    symmetrizationAt k s κ κ' hs hκ
        (cutPairing k κ X (l.map fun i => atChord k i (x i)).prod) =
      cutPairing k κ' (symmetrizationAt k (Sum.inl s) (cutKinds κ n SiteKind.asterisk)
        (cutKinds κ' n SiteKind.asterisk) (placesAt_cutKinds hs n _) (cutKinds_of_ne hκ n _) X)
        (l.map fun i => atChord k i (x i)).prod := by
  induction l generalizing X with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    induction X using TangleSpace.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
    | hof F =>
      refine (congrArg _ (cutPairing_one k κ F)).trans
        ((symmetrizationAt_skeletonClass hs hκ F).trans ?_)
      have e := symmetrizationAt_of_eq (k := k) (placesAt_cutKinds hs n SiteKind.asterisk)
        (cutKinds_of_ne hκ n _) F
      refine Eq.trans ?_ (congrArg ((cutPairing k κ').flip 1) e).symm
      rw [map_smul, map_list_sum, List.map_map]
      exact congrArg _ (congrArg List.sum (List.map_congr_left fun l _ =>
        (cutPairing_one k κ' (F.setLegs (Sum.inl s) l)).symm))
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← cutPairing_diffOp_apply, ih, ← cutPairing_diffOp_apply]
    exact congrArg (fun Y => cutPairing k κ' Y _) (symmetrizationAt_diffOp
      (placesAt_cutKinds hs n SiteKind.asterisk) (cutKinds_of_ne hκ n _) Sum.inr_ne_inl rfl (x i) X)

/-- The legs at a site of a cut diagram in another order. -/
theorem setLegs_cutDiagram (D : TangleDiagram S) (c : Fin n → HalfEdge D.V D.L)
    {l : List (Fin n)} (hl : l.Nodup) {m : List D.L} (hm : m.Perm (D.legs s)) :
    (D.cutDiagram c hl).setLegs (Sum.inl s) (m.map Sum.inl) = (D.setLegs s m).cutDiagram c hl := by
  refine mk_legs_congr _ (funext fun t => ?_) ..
  have hm' : (m.map Sum.inl).Perm ((D.cutDiagram c hl).legs (Sum.inl s)) := hm.map Sum.inl
  by_cases ht : t = Sum.inl s
  · subst ht
    refine (setLegs_legs_self (D.cutDiagram c hl) hm').trans ?_
    exact congrArg (List.map Sum.inl) (setLegs_legs_self D hm).symm
  · refine (setLegs_legs_of_ne (D.cutDiagram c hl) _ ht).trans ?_
    rcases t with t | t
    · exact congrArg (List.map Sum.inl) (setLegs_legs_of_ne D m fun h => ht (congrArg _ h)).symm
    · rfl

/-- The symmetrization of a diagram with the series in its edges. -/
theorem symmetrizationAt_edgeInserted
    (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) (N : ℕ)
    (D : TangleDiagram S) :
    symmetrizationAt k s κ κ' hs hκ (edgeInserted k β κ N D) =
      ((D.numLegs s).factorial : k)⁻¹ •
        ((D.legs s).permutations.map fun l => edgeInserted k β κ' N (D.setLegs s l)).sum := by
  obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
  have hc' : ∀ l, edgeInserted k β κ' N (D.setLegs s l) = ((2 : k) ^ n)⁻¹ •
      cutValue k κ' (D.setLegs s l) c (List.nodup_finRange n) (seriesAtCuts k β n N) := fun l =>
    edgeInserted_eq k β κ' N (D := D.setLegs s l) hc
  rw [edgeInserted_eq k β κ N hc, map_smul, List.map_congr_left fun l _ => hc' l]
  have hz : ∀ X, symmetrizationAt k s κ κ' hs hκ (cutPairing k κ X (seriesAtCuts k β n N)) =
      cutPairing k κ' (symmetrizationAt k (Sum.inl s) (cutKinds κ n SiteKind.asterisk)
        (cutKinds κ' n SiteKind.asterisk) (placesAt_cutKinds hs n _) (cutKinds_of_ne hκ n _) X)
        (seriesAtCuts k β n N) := fun X => by
    rw [seriesAtCuts, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [List.ofFn_eq_map]
    exact symmetrizationAt_cutPairing hs hκ (fun i => GradedCompletion.component _ (d i) β) _ X
  have hnum : (D.cutDiagram c (List.nodup_finRange n)).numLegs (Sum.inl s) = D.numLegs s :=
    List.length_map _
  have hp : ∀ f : List (D.L ⊕ Fin n × Fin 2) → TangleSpace k (cutKinds κ' n SiteKind.asterisk),
      (((D.legs s).map Sum.inl).permutations.map f).sum =
        ((D.legs s).permutations.map fun l => f (l.map Sum.inl)).sum := fun f => by
    rw [← List.map_permutations, List.map_map]
    rfl
  have e := (symmetrizationAt_of_eq (k := k) (placesAt_cutKinds hs n SiteKind.asterisk)
    (cutKinds_of_ne hκ n _) (D.cutDiagram c (List.nodup_finRange n))).trans
      (congrArg _ (hp fun l => of k _
        ((D.cutDiagram c (List.nodup_finRange n)).setLegs (Sum.inl s) l)))
  rw [hnum] at e
  have hsum : ∀ (r : k) (f : List D.L → TangleSpace k κ') (L : List (List D.L)),
      (L.map fun q => r • f q).sum = r • (L.map f).sum := fun r f L => by
    rw [List.smul_sum, List.map_map]
    rfl
  rw [hsum, smul_comm]
  refine congrArg _ ((hz _).trans ((congrArg ((cutPairing k κ').flip _) e).trans ?_))
  rw [map_smul, map_list_sum, List.map_map]
  refine congrArg _ (congrArg List.sum (List.map_congr_left fun l hl => ?_))
  exact congrArg (fun F => cutPairing k κ' (of k _ F) (seriesAtCuts k β n N))
    (setLegs_cutDiagram D c _ (List.mem_permutations.mp hl))

/-- The symmetrization commutes with the series in the edges. -/
theorem symmetrizationAt_insertEdges
    (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) (N : ℕ)
    (h : ∀ t, κ t ≠ SiteKind.circledAsterisk) (h' : ∀ t, κ' t ≠ SiteKind.circledAsterisk)
    (x : TangleSpace k κ) :
    symmetrizationAt k s κ κ' hs hκ (insertEdges k β N h x) =
      insertEdges k β N h' (symmetrizationAt k s κ κ' hs hκ x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [insertEdges_of, symmetrizationAt_edgeInserted, symmetrizationAt_of_eq, map_smul,
      map_list_sum, List.map_map]
    exact congrArg _ (congrArg List.sum (List.map_congr_left fun l _ =>
      (insertEdges_of k β N h' _).symm))

end Jacobi

end
