/-
Legs attached to a new circle.
-/
import Canon.Jacobi.SymmetrizationAt
import Canon.Lemmas.Jacobi.FullWheelingLink
import Canon.Lemmas.Jacobi.Wheeling.ContractStrut
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Other.Proofs.FiniteType.Jacobi.MapColour
import Canon.Other.Proofs.FiniteType.Jacobi.Symmetrization

/-!
# Symmetrization

The proofs put the legs of some colours on a new circle, in all orders, and the official map does so
for the legs at one site. For every skeleton and all colours the sums over all orders agree, and
over a field of characteristic zero so do the means. For open diagrams with one colour this compares
the symmetrization map `Canon.FiniteType.chi` with the official ones.

## Main statements

* `Published2.Links.Jacobi.spaceEquiv_attachSum`: the sums over all orders agree.
* `Published2.Links.Jacobi.spaceEquiv_attachMean`: the means agree.
* `Published2.Links.Jacobi.closedSpaceEquiv_chi`,
  `Published2.Links.Jacobi.symmetrization_openSpaceEquiv`: the symmetrization maps of open diagrams
  agree.
-/

noncomputable section

open Function Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram
  Canon.FiniteType.JacobiSpace

namespace Published2.Links.Jacobi

/-- The places of the legs of a diagram, one colour of which becomes a new circle. -/
def addCircleSites (X : Skeleton) (C : Type) :
    X.Component ⊕ Option C ≃ X.addCircle.Component ⊕ C where
  toFun
    | .inl x => .inl (attachComponent x)
    | .inr none => .inl (.inl (Fin.last _))
    | .inr (some c) => .inr c
  invFun
    | .inl (.inl c) => Fin.lastCases (.inr none) (fun c => .inl (.inl c)) c
    | .inl (.inr i) => .inl (.inr i)
    | .inr c => .inr (some c)
  left_inv := by
    rintro ((c | i) | (_ | c)) <;> simp [attachComponent]
  right_inv := by
    rintro ((c | i) | c)
    · refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [attachComponent]
    · rfl
    · rfl

variable {S : Type} [DecidableEq S] {X : Skeleton} {C C' : Type} {f : C → Option C'}
  {e : S ≃ X.Component ⊕ Option C'} {T : TangleDiagram S} {D : JacobiDiagram X C}

omit [DecidableEq S] in
/-- The legs sent to `none` are those of the site that becomes a circle. -/
theorem mem_attachedLegs_iff (m : Matching (T.embedSites (isPartialInv_equiv e)) (D.mapColour f))
    {j : Fin D.numLegs} :
    j ∈ attachedLegs f D.colour ↔ m.leg.symm (.inr j) ∈ T.legs (e.symm (.inr none)) := by
  refine Iff.trans ?_ m.mem_legs.symm
  rw [Equiv.apply_symm_apply]
  simp [attachedLegs, site, mapColour]

/-- Attaching the legs to the new circle in a given order is listing them in this order. -/
theorem nonempty_matching_attachLegs
    (m : Matching (T.embedSites (isPartialInv_equiv e)) (D.mapColour f))
    (o : Fin (attachedLegs f D.colour).card ≃ attachedLegs f D.colour) {l : List T.L}
    (hl : l.Perm (T.legs (e.symm (.inr none))))
    (hlo : l.map m.leg = List.ofFn fun i => .inr (o i).1) :
    Nonempty (Matching ((T.setLegs (e.symm (.inr none)) l).embedSites
      (isPartialInv_equiv (e.trans (addCircleSites X C')))) (D.attachLegs f o)) := by
  let F : D.Ends ≃ (D.attachLegs f o).Ends := .ofBijective _
    (bijective_id.sumMap (attachEnd_bijective D.numPoints f D.colour o))
  have hne : ∀ t, t ≠ .inr none → (T.setLegs (e.symm (.inr none)) l).legs (e.symm t) =
      T.legs (e.symm t) := fun t ht => T.setLegs_legs_of_ne l (e.symm.injective.ne ht)
  have step : ∀ {n : ℕ} {u : List T.L} {g : Fin n → Tip D}, u.map m.leg = List.ofFn g →
      u.map (fun l => F (.inr (m.leg l))) = List.ofFn fun p => F (.inr (g p)) := fun h =>
    (List.map_map (f := m.leg) (g := fun a => F (.inr a))).symm.trans
      ((congrArg (List.map _) h).trans List.map_ofFn)
  refine Matching.nonempty_of_equiv ((halfEdgeEquiv m.vertex m.leg).trans F) m.vertex
    (fun v i => rfl) (fun a => (D.mate_attachLegs f o _).trans (congrArg F (m.mate_apply a)))
    (fun x => ?_) fun c l h => ?_
  · have key : ∀ t, addCircleSites X C' t = .inl x →
        (((T.setLegs (e.symm (.inr none)) l).embedSites (isPartialInv_equiv (e.trans
          (addCircleSites X C')))).legs (.inl x)) = (T.setLegs (e.symm (.inr none)) l).legs
            (e.symm t) := fun t ht => congrArg (fun u => (T.setLegs _ l).legs (e.symm u))
              ((Equiv.symm_apply_eq _).2 ht.symm)
    obtain ⟨t, ht⟩ := (addCircleSites X C').surjective (.inl x)
    rw [key t ht]
    rcases t with x' | _ | c
    · obtain rfl : attachComponent x' = x := Sum.inl_injective ht
      rw [hne _ (by simp)]
      refine (step (m.point x')).trans (List.ext_getElem ?_ fun i h h' => ?_)
      · exact (List.length_ofFn.trans (attachPoints_attachComponent _ _ _).symm).trans
          List.length_ofFn.symm
      · rw [List.getElem_ofFn, List.getElem_ofFn]
        exact congrArg Sum.inr (attachEnd_point ..)
    · obtain rfl : .inl (Fin.last _) = x := Sum.inl_injective ht
      rw [T.setLegs_legs_self hl]
      refine (step hlo).trans (List.ext_getElem ?_ fun i h h' => ?_)
      · refine List.length_ofFn.trans (Eq.trans ?_ List.length_ofFn.symm)
        exact (Fin.snoc_last (α := fun _ => ℕ) (attachedLegs f D.colour).card
          fun c => D.numPoints (.inl c)).symm
      · rw [List.getElem_ofFn, List.getElem_ofFn]
        refine congrArg Sum.inr ((dif_pos (o _).2).trans ?_)
        simp
        rfl
    · cases ht
  · obtain ⟨j, hj, hc⟩ := m.exists_leg_eq_inr (c := some c) (l := l)
      ((hne (.inr (some c)) (by simp)).subst (motive := (l ∈ ·)) h)
    have hj' : j ∈ keptLegs f D.colour := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [show f (D.colour j) = some c from hc]; rfl⟩
    have hj'' : j ∉ attachedLegs f D.colour := fun h => by
      have := (Finset.mem_filter.1 h).2
      rw [show f (D.colour j) = some c from hc] at this
      cases this
    refine ⟨((keptLegs f D.colour).orderIsoOfFin rfl).symm ⟨j, hj'⟩, ?_, ?_⟩
    · exact congrArg (fun a => F (.inr a)) hj |>.trans (congrArg Sum.inr (dif_neg hj''))
    · refine Option.some_injective _ ((Option.some_get _).trans ?_)
      rw [OrderIso.apply_symm_apply]
      exact hc

/-- The legs sent to `none` as the legs of the site that becomes a circle. -/
def attachedEquiv (m : Matching (T.embedSites (isPartialInv_equiv e)) (D.mapColour f)) :
    attachedLegs f D.colour ≃ {l : T.L // l ∈ T.legs (e.symm (.inr none))} :=
  .ofBijective (fun j => ⟨m.leg.symm (.inr j.1), (mem_attachedLegs_iff m).1 j.2⟩)
    ⟨fun i j h => Subtype.ext (Sum.inr_injective (m.leg.symm.injective (congrArg Subtype.val h))),
      fun l => by
        obtain ⟨j, hj, -⟩ := m.exists_leg_eq_inr l.2
        have h : m.leg.symm (.inr j) = l.1 := (Equiv.symm_apply_eq _).2 hj.symm
        exact ⟨⟨j, (mem_attachedLegs_iff m).2 (by rw [h]; exact l.2)⟩, Subtype.ext h⟩⟩

omit [DecidableEq S] in
theorem length_legs_eq_card (m : Matching (T.embedSites (isPartialInv_equiv e)) (D.mapColour f)) :
    (T.legs (e.symm (.inr none))).length = (attachedLegs f D.colour).card := by
  classical
  rw [← List.toFinset_card_of_nodup (T.legs_nodup _), ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun l => List.mem_toFinset).trans
    (attachedEquiv m).symm)

variable (R : Type*) [CommRing R] {κ κ' : S → SiteKind}
  (hκ' : ∀ s, kinds X.addCircle C' false (e.trans (addCircleSites X C') s) = κ' s)

/-- **The sums over all orders agree.** The sum of the diagrams of the proofs whose legs of the
colours sent to `none` lie on a new circle is the sum of the official diagrams in which these legs
are listed in all orders. -/
theorem spaceEquiv_attachSum
    (m : Matching (T.embedSites (isPartialInv_equiv e)) (D.mapColour f)) :
    spaceEquiv R (e.trans (addCircleSites X C')) hκ' (attachSum R f D) =
      ((T.legs (e.symm (.inr none))).permutations.map fun l =>
        TangleSpace.of R κ' (T.setLegs (e.symm (.inr none)) l)).sum := by
  rw [List.sum_map_permutations_eq_sum_equiv_subtype (T.legs_nodup _) (length_legs_eq_card m),
    attachSum, map_sum]
  refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) (attachedEquiv m)) _ _ fun o => ?_
  let β := o.trans (attachedEquiv m)
  have hl : (List.ofFn fun i => (β i).1).Perm (T.legs (e.symm (.inr none))) :=
    (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 (Subtype.val_injective.comp β.injective))
      (T.legs_nodup _)).2 fun a => List.mem_ofFn.trans ⟨fun ⟨i, h⟩ => h ▸ (β i).2,
        fun h => ⟨β.symm ⟨a, h⟩, congrArg Subtype.val (β.apply_symm_apply ⟨a, h⟩)⟩⟩
  obtain ⟨m'⟩ := nonempty_matching_attachLegs m o hl (List.map_ofFn.trans (congrArg List.ofFn
    (funext fun i => m.leg.apply_symm_apply (.inr (o i).1))))
  exact (congrArg _ (JacobiSpace.cls_of m'.hasNoClosedComponent)).trans (spaceEquiv_mk R hκ' m' _)

omit [DecidableEq S] in
theorem spaceEquiv_congr {C : Type} {e e' : S ≃ X.Component ⊕ C} (h : e = e')
    (hκ : ∀ s, kinds X C false (e s) = κ s) (hκ' : ∀ s, kinds X C false (e' s) = κ s) :
    spaceEquiv R e hκ = spaceEquiv R e' hκ' := by
  subst h
  rfl

variable (k : Type*) [Field k] [CharZero k]

/-- **The symmetrizations of one colour agree.** The mean over all orders of the diagrams of the
proofs whose legs of the colours sent to `none` lie on a new circle is the official symmetrization
at the site of these legs. -/
theorem spaceEquiv_attachMean (hs hκ)
    (m : Matching (T.embedSites (isPartialInv_equiv e)) (D.mapColour f)) :
    spaceEquiv k (e.trans (addCircleSites X C')) hκ' (attachMean k f D) =
      symmetrizationAt k (e.symm (.inr none)) κ κ' hs hκ (TangleSpace.of k κ T) := by
  refine ((map_smul _ _ _).trans ?_).trans (TangleSpace.lift_of _ _ _ _ _ _ T).symm
  rw [spaceEquiv_attachSum k hκ' m, orderWeight, TangleDiagram.numLegs, length_legs_eq_card m]
  simp

/-- The sum over all orders is the official symmetrization times the number of the orders. -/
theorem spaceEquiv_attachSum_eq_smul (hs hκ)
    (m : Matching (T.embedSites (isPartialInv_equiv e)) (D.mapColour f)) :
    spaceEquiv k (e.trans (addCircleSites X C')) hκ' (attachSum k f D) =
      ((T.numLegs (e.symm (.inr none))).factorial : k) •
        symmetrizationAt k (e.symm (.inr none)) κ κ' hs hκ (TangleSpace.of k κ T) := by
  have h : symmetrizationAt k (e.symm (.inr none)) κ κ' hs hκ (TangleSpace.of k κ T) = _ :=
    TangleSpace.lift_of _ _ _ _ _ _ T
  rw [h, smul_inv_smul₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)),
    spaceEquiv_attachSum k hκ' m]

/-- **The symmetrization maps of open diagrams agree.** The map of the proofs is the official
symmetrization of the open diagrams with a leg on every component. -/
theorem closedSpaceEquiv_chi (hs hκ) (x : OpenJacobiSpace k Unit) :
    closedSpaceEquiv k (chi k x) = symmetrizationAt k () (fun _ => SiteKind.asterisk)
      (fun _ => SiteKind.circle) hs hκ (openSpaceEquiv k x) := by
  refine LinearMap.congr_fun (f := (closedSpaceEquiv k).toLinearMap ∘ₗ chi k)
    (g := symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle) hs hκ ∘ₗ
      (openSpaceEquiv k).toLinearMap) (JacobiModule.linearMap_ext fun D h => ?_) x
  obtain ⟨T, ⟨m⟩⟩ := exists_matching_embedSites openSites D h
  let g : Unit ≃ Option Empty := ⟨fun _ => none, fun _ => (), fun _ => rfl, fun x => by
    rcases x with _ | x
    exacts [rfl, x.elim]⟩
  have h₁ : chi k (JacobiModule.mk D h) = attachMean k g D :=
    symmetrizeLegs_mk k (X := Skeleton.circles 0) g D h
  have h₂ := spaceEquiv_attachMean (κ := fun _ => .asterisk) (κ' := fun _ => .circle)
    (fun _ => rfl) k hs hκ (m.mapColour g)
  have h₃ := LinearEquiv.congr_fun (spaceEquiv_congr k (X := Skeleton.circle) (e := circleSites)
    (e' := (openSites.trans ((Equiv.refl _).sumCongr g)).trans (addCircleSites _ _))
    (Equiv.ext fun _ => rfl) (fun _ => rfl) fun _ => rfl) (attachMean k g D)
  exact (congrArg _ h₁).trans (h₃.trans (h₂.trans (congrArg _ (openSpaceEquiv_mk k m h).symm)))

/-- **The symmetrization maps agree**, also with the official map of all open diagrams. -/
theorem symmetrization_openSpaceEquiv (x : OpenJacobiSpace k Unit) :
    FullOpenSpace.symmetrization k (fun _ => true) (FullOpenSpace.ofOpen k (openSpaceEquiv k x)) =
      SupportSpace.ofTangle (closed := fun _ => true) (closedSpaceEquiv k (chi k x)) := by
  rw [closedSpaceEquiv_chi k (Or.inr ⟨Or.inl rfl, rfl⟩) fun t ht => absurd rfl ht]
  exact FullOpenSpace.symmetrization_ofOpen_circle _

end Published2.Links.Jacobi
