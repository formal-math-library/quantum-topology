/-
Symmetrising several colours of Jacobi diagrams to circles.
-/
import Canon.Lemmas.Jacobi.Wheeling.SymmetrizationProduct
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.RingStep

/-!
# Symmetrising several colours to circles

The proofs on the loop expansion place the free legs of several colours on circles, one colour after
the other.  For one colour this is the official symmetrisation map at a site.  For several colours
it is the average over all orders of the legs of all of them, as in the official map along a list of
colours, whose legs are placed on intervals.

## Main results

* `Published2.Links.Jacobi.symmetrizeOn_singleton`: one colour.
* `Published2.Links.Jacobi.symmetrizeOn_of`: several colours.
-/

open SkeinStructure.LoopExpansion (IsPlainOn symmetrizeOn)

namespace Published2.Links.Jacobi

open _root_.Jacobi _root_.Jacobi.TangleSpace _root_.Jacobi.TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {l : List S}
  {κ κ' : S → SiteKind}

/-- **Several colours.**  For every list of colours without repetitions that become circles: the
symmetrisation of the proofs sends a diagram to the average, over all orders of the legs of each
colour of the list, of the diagram with the legs in these orders along the circles. -/
theorem symmetrizeOn_of (h : IsPlainOn l κ κ') (D : TangleDiagram S) :
    symmetrizeOn k l κ κ' h (TangleSpace.of k κ D) =
      (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
        ((D.reorderings l).map (TangleSpace.of k κ')).sum := by
  induction l generalizing κ D with
  | nil =>
    obtain rfl := h.nil_eq
    simp [symmetrizeOn]
  | cons a l ih =>
    have hat : symmetrizationAt k a κ (Function.update κ a SiteKind.circle) h.head
          (fun _ ht => Function.update_of_ne ht _ _) (of k κ D) =
        ((D.numLegs a).factorial : k)⁻¹ • ((D.legs a).permutations.map fun q =>
          of k (Function.update κ a SiteKind.circle) (D.setLegs a q)).sum :=
      lift_of _ _ _ _ _ _ D
    have hterm : ∀ q ∈ (D.legs a).permutations,
        symmetrizeOn k l (Function.update κ a SiteKind.circle) κ' h.tail
            (of k (Function.update κ a SiteKind.circle) (D.setLegs a q)) =
          (l.map fun s => ((D.numLegs s).factorial : k)⁻¹).prod •
            (((D.setLegs a q).reorderings l).map (of k κ')).sum := fun q _ => by
      rw [ih]
      refine congrArg (fun c : k => c • _)
        (congrArg List.prod (List.map_congr_left fun s _ => ?_))
      rw [numLegs_setLegs]
    have hsum : ∀ (c : k) (f : List D.L → TangleSpace k κ') (L : List (List D.L)),
        (L.map fun q => c • f q).sum = c • (L.map f).sum := fun c f L => by
      rw [List.smul_sum, List.map_map]
      rfl
    rw [symmetrizeOn, LinearMap.comp_apply, hat, map_smul, map_list_sum, List.map_map,
      Function.comp_def, List.map_congr_left hterm, hsum, smul_smul, List.map_cons, List.prod_cons,
      ((D.reorderings_perm (List.perm_append_singleton a l).symm).map _).sum_eq,
      reorderings_concat, list_sum_map_flatMap, List.map_map]
    rfl

/-- **One colour.**  For a list of one colour, the symmetrisation of the proofs is the official
symmetrisation map at this colour, from free legs to legs on a circle. -/
theorem symmetrizeOn_singleton {a : S} (h : IsPlainOn [a] κ κ') :
    symmetrizeOn k [a] κ κ' h = symmetrizationAt k a κ κ'
      (Or.inr ⟨Or.inl (h.plain a (List.mem_singleton_self a)),
        h.circle a (List.mem_singleton_self a)⟩)
      fun t ht => h.others t fun h' => ht (List.mem_singleton.1 h') := by
  refine hom_ext fun D => (symmetrizeOn_of h D).trans (Eq.trans ?_ (lift_of _ _ _ _ _ _ D).symm)
  simp [reorderings_cons, Function.comp_def]

end Published2.Links.Jacobi
