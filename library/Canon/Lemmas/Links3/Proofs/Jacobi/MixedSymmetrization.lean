import Canon.Jacobi.LabelSymmetrization
import Canon.Lemmas.Checks.JacobiDiagrams.LegOrders
import Canon.Lemmas.Jacobi.MixedSites
import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing
import Canon.Lemmas.Links3.Proofs.Jacobi.MixedSpace
import Canon.Other.Proofs.FiniteType.Jacobi.Symmetrization

/-!
# Symmetrization of mixed Jacobi diagrams

The proofs about finite type invariants symmetrize mixed Jacobi diagrams with respect to a colour:
the legs of this colour are attached to a new circle, the last one of the skeleton, in all orders,
and the results are averaged. This is the official map `Jacobi.labelSymmetrization`, in which the
colour itself becomes the name of the new circle.

## Main definitions and results

* `Published3.Links.Jacobi.attachPlace`: the colour becomes the last circle.
* `Published3.Links.Jacobi.tangleEquiv_symmetrizeLegs`: the two maps before link relations are
  imposed.
* `Published3.Links.Jacobi.mixedEquiv_mixedSymmetrization`: the two maps on mixed diagrams.
-/

noncomputable section

open Canon.FiniteType (Skeleton JacobiModule StarredSpace MixedJacobiSpace linkRelations)
open Canon.FiniteType.JacobiDiagram (attachedLegs attachEnd attachComponent attachLegs)
open Canon.FiniteType.JacobiSpace (cls cls_of attachSum attachMean symmetrizeLegs orderWeight)
open Jacobi (TangleDiagram TangleSpace SiteKind MixedSpace mixedKinds)

namespace Published3.Links.Jacobi

variable {X : Skeleton} {C C' : Type} (e : C ≃ Option C')

section Places

/-- The places of the univalent vertices after the legs whose colour `e` sends to `none` have been
attached to a new circle. -/
def attachPlace : Place X C → Place X.addCircle C'
  | .inl x => .inl (attachComponent x)
  | .inr c => (e c).elim (.inl (.inl (Fin.last _))) .inr

/-- The attached colour becomes the last circle. -/
theorem attachPlace_none :
    attachPlace (X := X) e (.inr (e.symm none)) = .inl (.inl (Fin.last _)) := by
  simp [attachPlace]

/-- The other colours are renamed. -/
theorem attachPlace_some (c : C') : attachPlace (X := X) e (.inr (e.symm (some c))) = .inr c := by
  simp [attachPlace]

/-- The places before and after correspond to each other. -/
theorem bijective_attachPlace : Function.Bijective (attachPlace (X := X) e) := by
  have hlast (x : X.Component) : attachComponent x ≠ .inl (Fin.last _) := by
    rcases x with c | i
    · exact fun h => (Fin.castSucc_lt_last c).ne (Sum.inl_injective h)
    · exact fun h => nomatch h
  constructor
  · rintro (x | c) (x' | c') h
    · exact congrArg Sum.inl (Canon.FiniteType.JacobiDiagram.attachComponent_injective
        (Sum.inl_injective h))
    · obtain ⟨c' | c', rfl⟩ := e.symm.surjective c'
      · rw [attachPlace_none] at h
        exact (hlast x (Sum.inl_injective h)).elim
      · rw [attachPlace_some] at h
        cases h
    · obtain ⟨c | c, rfl⟩ := e.symm.surjective c
      · rw [attachPlace_none] at h
        exact (hlast x' (Sum.inl_injective h).symm).elim
      · rw [attachPlace_some] at h
        cases h
    · obtain ⟨c | c, rfl⟩ := e.symm.surjective c <;>
        obtain ⟨c' | c', rfl⟩ := e.symm.surjective c' <;>
        simp only [attachPlace_none, attachPlace_some] at h
      · rfl
      · cases h
      · cases h
      · rw [Sum.inr_injective h]
  · rintro ((i | i) | c)
    · exact i.lastCases ⟨.inr (e.symm none), attachPlace_none e⟩ fun c => ⟨.inl (.inl c), rfl⟩
    · exact ⟨.inl (.inr i), rfl⟩
    · exact ⟨.inr (e.symm (some c)), attachPlace_some e c⟩

/-- The inverse of `attachPlace` as a partial inverse. -/
theorem isPartialInv_attachPlace : Function.IsPartialInv (attachPlace (X := X) e) fun s =>
    some ((Equiv.ofBijective _ (bijective_attachPlace e)).symm s) := fun _ _ =>
  (Option.some_inj).trans (Equiv.symm_apply_eq _ |>.trans eq_comm)

end Places

section Diagram

variable (D : Canon.FiniteType.JacobiDiagram X C)
  (o : Fin (attachedLegs e D.colour).card ≃ attachedLegs e D.colour)

/-- The univalent vertices of a diagram and of the diagram with some legs attached to a circle. -/
def attachUnivalent : Univalent D ≃ Univalent (D.attachLegs e o) :=
  .ofBijective _ (Canon.FiniteType.JacobiDiagram.attachEnd_bijective D.numPoints e D.colour o)

/-- The points on the old components keep their numbers. -/
theorem attachUnivalent_inl (x : X.Component) (p : Fin (D.numPoints x)) :
    attachUnivalent e D o (.inl ⟨x, p⟩) = .inl ⟨attachComponent x, Fin.cast
      (Canon.FiniteType.JacobiDiagram.attachPoints_attachComponent D.numPoints _ x).symm p⟩ :=
  Canon.FiniteType.JacobiDiagram.attachEnd_point e D.numPoints D.colour o x p

/-- The number of points on the new circle. -/
theorem numPoints_attachLegs_last :
    (D.attachLegs e o).numPoints (.inl (Fin.last _)) = (attachedLegs e D.colour).card := by
  show Canon.FiniteType.JacobiDiagram.attachPoints D.numPoints (attachedLegs e D.colour).card
    (.inl (Fin.last _)) = _
  simp [Canon.FiniteType.JacobiDiagram.attachPoints]

/-- The attached legs follow each other along the new circle in the order `o`. -/
theorem attachUnivalent_order (i : Fin (attachedLegs e D.colour).card) :
    attachUnivalent e D o (.inr (o i)) =
      .inl ⟨.inl (Fin.last _), Fin.cast (numPoints_attachLegs_last e D o).symm i⟩ := by
  refine (dif_pos (o i).2).trans (congrArg (fun p => (.inl ⟨.inl (Fin.last _), p⟩ :
    Univalent (D.attachLegs e o))) (Fin.ext ?_))
  show (o.symm (o i) : ℕ) = i
  rw [o.symm_apply_apply]

/-- Attaching legs to a circle changes the places accordingly. -/
theorem place_attachUnivalent (a : Univalent D) :
    place (D.attachLegs e o) (attachUnivalent e D o a) = attachPlace e (place D a) := by
  rcases a with ⟨x, p⟩ | j
  · rw [attachUnivalent_inl]
    rfl
  · by_cases h : j ∈ attachedLegs e D.colour
    · obtain ⟨i, hi⟩ := o.surjective ⟨j, h⟩
      obtain rfl : (o i).1 = j := congrArg Subtype.val hi
      rw [attachUnivalent_order]
      have hn : e (D.colour (o i)) = none := by simpa [attachedLegs] using h
      exact (congrArg (fun c : Option C' => (c.elim (.inl (.inl (Fin.last _))) .inr :
        Place X.addCircle C')) hn).symm
    · have hs : ∃ c, e (D.colour j) = some c :=
        Option.ne_none_iff_exists'.1 (by simpa [attachedLegs] using h)
      obtain ⟨c, hc⟩ := hs
      refine (congrArg (place (D.attachLegs e o)) (dif_neg h)).trans ?_
      refine Eq.trans (congrArg Sum.inr ?_) (congrArg (fun c : Option C' =>
        (c.elim (.inl (.inl (Fin.last _))) .inr : Place X.addCircle C')) hc).symm
      show Canon.FiniteType.JacobiDiagram.keptColour e D.colour _ = c
      refine Option.some_injective _ ?_
      simp [Canon.FiniteType.JacobiDiagram.keptColour, hc]

omit e in
/-- The points on a component of the skeleton, when their number is given as `n`. -/
theorem placed_inl {x : X.Component} {n : ℕ} (hn : D.numPoints x = n) :
    placed D (.inl x) = (List.finRange n).map fun p => .inl ⟨x, Fin.cast hn.symm p⟩ := by
  subst hn
  rfl

omit o in
/-- The legs to be attached are the legs of their colour. -/
theorem mem_placed_iff {a : Univalent D} :
    a ∈ placed D (.inr (e.symm none)) ↔ ∃ j : attachedLegs e D.colour, .inr j.1 = a := by
  rw [mem_placed]
  constructor
  · rcases a with a | j
    · exact fun h => nomatch h
    · exact fun hj => ⟨⟨j, by
        simp [attachedLegs, (Equiv.eq_symm_apply e).1 (Sum.inr_injective hj)]⟩, rfl⟩
  · rintro ⟨⟨j, hj⟩, rfl⟩
    exact congrArg Sum.inr ((Equiv.eq_symm_apply e).2 (by simpa [attachedLegs] using hj))

/-- The legs to be attached, in any order, are the legs of their colour. -/
theorem ofFn_perm_placed :
    (List.ofFn fun i => (.inr (o i) : Univalent D)).Perm (placed D (.inr (e.symm none))) := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 fun i j hij =>
    o.injective (Subtype.ext (Sum.inr_injective hij))) (nodup_placed _ _)).2 fun a => ?_
  rw [List.mem_ofFn, mem_placed_iff, o.surjective.exists]

omit o in
/-- The number of legs to be attached. -/
theorem length_placed :
    (placed D (.inr (e.symm none))).length = (attachedLegs e D.colour).card := by
  simpa using (ofFn_perm_placed e D (attachedLegs e D.colour).equivFin.symm).length_eq.symm

omit o in
/-- The sum over the permutations of the list of the legs of one colour is the sum over the orders
of these legs. -/
theorem sum_permutations_placed {M : Type*} [AddCommMonoid M] (f : List (Univalent D) → M) :
    ((placed D (.inr (e.symm none))).permutations.map f).sum =
      ∑ o : Fin (attachedLegs e D.colour).card ≃ attachedLegs e D.colour,
        f (List.ofFn fun i => .inr (o i)) := by
  classical
  let β : attachedLegs e D.colour ≃ {a : Univalent D // a ∈ placed D (.inr (e.symm none))} :=
    .ofBijective (fun j => ⟨.inr j.1, (mem_placed_iff e D).2 ⟨j, rfl⟩⟩)
      ⟨fun i j h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h)), fun a => by
        obtain ⟨j, hj⟩ := (mem_placed_iff e D).1 a.2
        exact ⟨j, Subtype.ext hj⟩⟩
  rw [Checks.LegOrders.sum_permutations (nodup_placed D _)]
  refine (Fintype.sum_equiv (Equiv.equivCongr (finCongr (length_placed e D).symm) β) _ _
    fun o => ?_).symm
  exact congrArg f (List.ofFn_congr (length_placed e D).symm _)

variable [DecidableEq C] (h : D.HasNoClosedComponent)

/-- A diagram with its legs attached in a given order is the official diagram whose legs are listed
in this order. -/
theorem iso_attachLegs : TangleDiagram.Iso (starredKinds X.addCircle C')
    (((tangle D h).setLegs (.inr (e.symm none)) (List.ofFn fun i => .inr (o i))).embedSites
      (isPartialInv_attachPlace e)) (tangle (D.attachLegs e o) (h.reboundary _ _ _)) := by
  refine ⟨Equiv.refl _, attachUnivalent e D o, Jacobi.Diagram.ext fun x => ?_, fun s => ?_⟩
  · let e' := Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin D.numVertices))
      (Equiv.refl (Fin 3))) (attachUnivalent e D o)
    have he (a : D.Ends) : e' a = Sum.map id (attachEnd D.numPoints e D.colour o) a := by
      rcases a with a | a <;> rfl
    obtain ⟨x, rfl⟩ := e'.surjective x
    refine Eq.trans ?_ (Jacobi.Diagram.map_pair_apply e' _ _).symm
    exact (congrArg (D.attachLegs e o).mate (he x)).trans
      ((D.mate_attachLegs e o x).trans (he _).symm)
  · obtain ⟨s, rfl⟩ := (bijective_attachPlace e).2 s
    rw [TangleDiagram.embedSites_legs_apply]
    by_cases hs : s = .inr (e.symm none)
    · subst hs
      rw [TangleDiagram.setLegs_legs_self _ (ofFn_perm_placed e D o), attachPlace_none]
      refine SiteKind.SameLegs.of_eq _ ?_
      refine (placed_inl (D.attachLegs e o) (numPoints_attachLegs_last e D o)).trans ?_
      refine Eq.trans ?_ (List.map_ofFn ..).symm
      refine (List.ofFn_eq_map ..).symm.trans (congrArg List.ofFn (funext fun i => ?_))
      exact (attachUnivalent_order e D o i).symm
    · rw [TangleDiagram.setLegs_legs_of_ne _ _ hs]
      rcases s with x | y
      · refine SiteKind.SameLegs.of_eq _ ?_
        refine (placed_inl (D.attachLegs e o)
          (Canon.FiniteType.JacobiDiagram.attachPoints_attachComponent D.numPoints _ x)).trans ?_
        refine Eq.trans ?_ (List.map_map ..).symm
        exact List.map_congr_left fun p _ => (attachUnivalent_inl e D o x p).symm
      · obtain ⟨c | c, rfl⟩ := e.symm.surjective y
        · exact (hs rfl).elim
        have hp : (placed (D.attachLegs e o) (attachPlace e (.inr (e.symm (some c))))).Perm
            ((placed D (.inr (e.symm (some c)))).map (attachUnivalent e D o)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_placed _ _)
            ((nodup_placed D _).map (Equiv.injective _))).2 fun a => ?_
          obtain ⟨a, rfl⟩ := (attachUnivalent e D o).surjective a
          rw [List.mem_map_of_injective (Equiv.injective _), mem_placed, mem_placed,
            place_attachUnivalent, (bijective_attachPlace e).1.eq_iff]
        rw [attachPlace_some] at hp ⊢
        exact hp

end Diagram

/-- Imposing link relations and moving the places can be exchanged. -/
theorem toLinked_embedSites {k : Type*} [CommRing k] {S T : Type} {f : T → S} {r : S → Option T}
    (hf : Function.IsPartialInv f r) {κ κ' : T → SiteKind} {μ μ' : S → SiteKind}
    (hκ : ∀ t, κ' t = κ t ∨ (κ t = SiteKind.asterisk ∧ κ' t = SiteKind.circledAsterisk))
    (hμ : ∀ s, μ' s = μ s ∨ (μ s = SiteKind.asterisk ∧ μ' s = SiteKind.circledAsterisk))
    (h : ∀ t, μ (f t) = κ t) (h' : ∀ t, μ' (f t) = κ' t) (x : TangleSpace k κ) :
    TangleSpace.toLinked μ μ' hμ (TangleSpace.embedSites k κ μ hf h x) =
      TangleSpace.embedSites k κ' μ' hf h' (TangleSpace.toLinked κ κ' hκ x) := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D => simp only [TangleSpace.embedSites_of, TangleSpace.toLinked_of]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

section Space

variable [DecidableEq C] (K : Type*) [Field K] [CharZero K]

/-- The attached colour becomes a circle and the other places keep their kinds. -/
theorem kinds_attachPlace (a : SiteKind) (s : Place X C) :
    (Sum.elim (fun x => cond x.isLeft .circle .interval) fun _ => a :
      Place X.addCircle C' → SiteKind) (attachPlace e s) =
      Function.update (Sum.elim (fun x => cond x.isLeft .circle .interval) fun _ => a)
        (.inr (e.symm none)) SiteKind.circle s := by
  by_cases hs : s = .inr (e.symm none)
  · subst hs
    rw [attachPlace_none, Function.update_self]
    rfl
  · rw [Function.update_of_ne hs]
    rcases s with (x | x) | y
    · rfl
    · rfl
    · obtain ⟨c | c, rfl⟩ := e.symm.surjective y
      · exact (hs rfl).elim
      · rw [attachPlace_some]
        rfl

variable [Algebra ℚ K]

/-- The symmetrization of the proofs is the official one, before link relations are imposed. -/
theorem tangleEquiv_symmetrizeLegs (v : StarredSpace K X C) :
    tangleEquiv K X.addCircle C' (symmetrizeLegs K e v) =
      TangleSpace.embedSites K _ _ (isPartialInv_attachPlace e) (kinds_attachPlace e .asterisk)
        (Jacobi.symmetrizationAt K (.inr (e.symm none)) (starredKinds X C)
          (Function.update (starredKinds X C) (.inr (e.symm none)) SiteKind.circle)
          (.inr ⟨.inl rfl, Function.update_self ..⟩) (fun _ ht => Function.update_of_ne ht ..)
          (tangleEquiv K X C v)) := by
  refine LinearMap.congr_fun (f := (tangleEquiv K X.addCircle C').toLinearMap ∘ₗ symmetrizeLegs K e)
    (g := TangleSpace.embedSites K _ _ _ (kinds_attachPlace e .asterisk) ∘ₗ
      Jacobi.symmetrizationAt K _ (starredKinds X C) _ (.inr ⟨.inl rfl, Function.update_self ..⟩)
        (fun _ ht => Function.update_of_ne ht ..) ∘ₗ (tangleEquiv K X C).toLinearMap)
    (JacobiModule.linearMap_ext fun D h => ?_) v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Canon.FiniteType.JacobiSpace.symmetrizeLegs_mk, attachMean, attachSum, map_smul, map_sum,
    tangleEquiv_mk]
  refine Eq.symm ((congrArg _ (TangleSpace.lift_of _ _ _ _ _ _ _)).trans ?_)
  rw [map_smul, map_list_sum, List.map_map]
  refine congrArg₂ (· • ·) ?_ ((sum_permutations_placed e D _).trans
    (Finset.sum_congr rfl fun o _ => ?_))
  · rw [orderWeight, one_div, map_inv₀, map_natCast]
    exact congrArg (fun n => ((Nat.factorial n : K))⁻¹) (length_placed e D)
  · refine (TangleSpace.embedSites_of ..).trans
      ((TangleSpace.of_iso (iso_attachLegs e D o h)).symm.trans ?_)
    exact (tangleEquiv_mk _).symm.trans (congrArg _ (cls_of (h.reboundary _ _ _)).symm)

/-- **Symmetrization of mixed diagrams agrees.** Over a field of characteristic zero the
symmetrization of the proofs is the official one with respect to the colour that `e` sends to
`none`; the map `Jacobi.TangleSpace.embedSites` only renames the places, this colour being the last
circle of the new skeleton. -/
theorem mixedEquiv_mixedSymmetrization [DecidableEq C'] (v : MixedJacobiSpace K X C) :
    mixedEquiv K X.addCircle C' (Canon.FiniteType.mixedSymmetrization K e v) =
      TangleSpace.embedSites K _ (mixedKinds Sum.isLeft C') (isPartialInv_attachPlace e)
        (kinds_attachPlace e .circledAsterisk) (Jacobi.labelSymmetrization K
          (mixedKinds Sum.isLeft C) (.inr (e.symm none)) rfl (mixedEquiv K X C v)) := by
  obtain ⟨v, rfl⟩ := (linkRelations K).mkQ_surjective v
  refine (congrArg (imposeLink K X.addCircle C') (tangleEquiv_symmetrizeLegs e K v)).trans ?_
  have h (s : Place X C) :
      Function.update (mixedKinds Sum.isLeft C) (.inr (e.symm none)) SiteKind.circle s =
        Function.update (starredKinds X C) (.inr (e.symm none)) SiteKind.circle s ∨
      Function.update (starredKinds X C) (.inr (e.symm none)) SiteKind.circle s =
        SiteKind.asterisk ∧
      Function.update (mixedKinds Sum.isLeft C) (.inr (e.symm none)) SiteKind.circle s =
        SiteKind.circledAsterisk := by
    by_cases hs : s = .inr (e.symm none)
    · subst hs
      rw [Function.update_self, Function.update_self]
      exact .inl rfl
    · rw [Function.update_of_ne hs, Function.update_of_ne hs]
      exact mixedKinds_eq_or X C s
  refine Eq.trans ?_ (congrArg _ (Jacobi.toLinked_symmetrizationAt (mixedKinds_eq_or X C) h
    (.inr ⟨.inl rfl, Function.update_self ..⟩) (fun _ ht => Function.update_of_ne ht ..)
    (.inr ⟨.inr rfl, Function.update_self ..⟩) (fun _ ht => Function.update_of_ne ht ..)
    (tangleEquiv K X C v)))
  exact toLinked_embedSites ..

end Space

end Published3.Links.Jacobi

end
