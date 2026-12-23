import Canon.Jacobi.SupportReversal
import Canon.Lemmas.Checks.JacobiDiagrams.BoundaryConnectedPart
import Canon.Lemmas.SkeinStructure.LoopExpansion.Cabling.Reverse

/-!
# Reversing components of the support of Jacobi diagrams

The proof of the loop expansion reverses a set of sites of a Jacobi diagram in one step,
`SkeinStructure.LoopExpansion.reverseSites`.  On a skeleton of intervals and circles this is the
composite of the official orientation-reversal maps `Jacobi.SupportSpace.reversal` of these
components.  At a coloured site, where the legs have no order, it is a sign.

## Main statements

* `Published2.Links.Jacobi.eq_reverseSites_iff`: skeletons of intervals and circles.
* `Published2.Links.Jacobi.reverseSites_of_asterisk`: coloured sites.
-/

noncomputable section

namespace Published2.Links.Jacobi

open _root_.Jacobi SkeinStructure.LoopExpansion

variable (k : Type*) [CommRing k] {S : Type}

/-- The diagram in which the legs on the components `r` of the support are met in the opposite
order. -/
private def reverseOn (r : S → Bool) (D : ListedDiagram S) : ListedDiagram S :=
  D.withLegs (fun s => if r s then (D.legs s).reverse else D.legs s) fun s => by
    split
    · exact List.reverse_perm _
    · exact .refl _

/-- The composite of the orientation-reversal maps of different components, on a diagram. -/
private theorem prod_reversal_of [DecidableEq S] (closed : S → Bool) (D : ListedDiagram S)
    {l : List S} (hl : l.Nodup) :
    (l.map fun s => (SupportSpace.reversal k closed s : Module.End k _)).prod
        (SupportSpace.of k closed D) =
      (-1 : k) ^ (l.map fun s => (D.legs s).length).sum •
        SupportSpace.of k closed (reverseOn (fun s => decide (s ∈ l)) D) := by
  induction l with
  | nil =>
    have h : reverseOn (fun s => decide (s ∈ [])) D = D :=
      ListedDiagram.mk_congr_legs D.V D.L D.graph (fun s => by simp) _ _ _ D.legs_nodup
        D.legs_disjoint D.legs_cover
    rw [h, List.map_nil, List.map_nil, List.prod_nil, List.sum_nil, pow_zero, one_smul,
      Module.End.one_apply]
  | cons s l ih =>
    obtain ⟨hs, hl⟩ := List.nodup_cons.1 hl
    have h : (reverseOn (fun t => decide (t ∈ l)) D).reverseAt s =
        reverseOn (fun t => decide (t ∈ s :: l)) D :=
      ListedDiagram.mk_congr_legs D.V D.L D.graph (fun t => by
        change (if t = s then (if decide (t ∈ l) then (D.legs t).reverse else D.legs t).reverse
          else if decide (t ∈ l) then (D.legs t).reverse else D.legs t) = _
        by_cases ht : t = s
        · subst ht
          simp [hs]
        · simp [ht]) _ _ _ _ _ _
    have hn : ((reverseOn (fun t => decide (t ∈ l)) D).legs s).length = (D.legs s).length := by
      change (if decide (s ∈ l) then (D.legs s).reverse else D.legs s).length = _
      simp [hs]
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih hl, map_smul, SupportSpace.reversal,
      SupportSpace.lift_of, h, hn, smul_smul, ← pow_add, List.map_cons, List.sum_cons, add_comm]

variable [Fintype S]

/-- **Reversing components.**  On a skeleton of intervals and circles, reversing the components
`r` is the composite of the orientation-reversal maps of the components in `r`, listed in any order
`l`, for all combinations of Jacobi diagrams in which every component has a leg. -/
theorem eq_reverseSites_iff [DecidableEq S] {closed r : S → Bool}
    (hκ : ∀ s, skeletonKinds closed s ≠ SiteKind.circledAsterisk) {l : List S} (hl : l.Nodup)
    (hr : ∀ s, s ∈ l ↔ r s) (x y : TangleSpace k (skeletonKinds closed)) :
    y = reverseSites k (skeletonKinds closed) r hκ x ↔
      SupportSpace.ofTangle y =
        (l.map fun s => (SupportSpace.reversal k closed s : Module.End k _)).prod
          (SupportSpace.ofTangle x) := by
  have key : SupportSpace.ofTangle ∘ₗ reverseSites k (skeletonKinds closed) r hκ =
      (l.map fun s => (SupportSpace.reversal k closed s : Module.End k _)).prod ∘ₗ
        SupportSpace.ofTangle := by
    refine TangleSpace.hom_ext fun D => ?_
    have h : (reverseDiagram r D).toSupport = reverseOn (fun s => decide (s ∈ l)) D.toSupport :=
      ListedDiagram.mk_congr_legs D.V D.L D.graph (fun s => by
        change (if r s then (D.legs s).reverse else D.legs s) =
          if decide (s ∈ l) then (D.legs s).reverse else D.legs s
        simp [hr]) _ _ _ _ _ _
    have hn : reversedLegs r D = (l.map fun s => (D.toSupport.legs s).length).sum := by
      rw [← List.sum_toFinset _ hl, reversedLegs, ← Finset.sum_filter]
      exact Finset.sum_congr (Finset.ext fun s => by simp [hr]) fun s _ => rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, reverseSites_of, map_smul,
      SupportSpace.ofTangle_of, SupportSpace.ofTangle_of, prod_reversal_of k closed _ hl, h, hn]
  have hinj := Function.LeftInverse.injective
    (Checks.BoundaryConnectedPart.drop_ofTangle (k := k) (closed := closed))
  rw [← hinj.eq_iff]
  exact Eq.congr_right (LinearMap.congr_fun key x)

/-- At coloured sites, where the legs have no order, reversing the sites `r` changes the sign of a
diagram once for every leg there. -/
theorem reverseSites_of_asterisk {κ : S → SiteKind} {r : S → Bool}
    (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (hr : ∀ s, r s → κ s = SiteKind.asterisk)
    (D : TangleDiagram S) :
    reverseSites k κ r hκ (TangleSpace.of k κ D) =
      (-1 : k) ^ reversedLegs r D • TangleSpace.of k κ D := by
  have he : ∀ x, TangleDiagram.halfEdgeEquiv (.refl D.V) (.refl D.L) x = x := fun x => by
    rw [TangleDiagram.halfEdgeEquiv_refl, Equiv.refl_apply]
  have h : TangleDiagram.Iso κ D (reverseDiagram r D) :=
    .of_pair (.refl D.V) (.refl D.L) (fun x => (congrArg _ (he x)).trans (he _).symm) fun s => by
      change (κ s).SameLegs (if r s then (D.legs s).reverse else D.legs s) ((D.legs s).map id)
      rw [List.map_id]
      split
      · next h =>
        rw [hr s h]
        exact List.reverse_perm _
      · exact .of_eq _ rfl
  rw [reverseSites_of, TangleSpace.of_iso h]

end Published2.Links.Jacobi
