import Canon.Bridge.Proofs.Diagram.Cable
import Canon.Lemmas.Links3.Knot.Longitude
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.Knot.WirtingerGroup
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SurgeredGroup

/-!
# Longitudes and surgery in the Wirtinger presentation of a code

The proofs read longitudes in the code `P.toLinkDiagram o` of an oriented link diagram `(P, o)` and
multiply later passages on the left, with inverse meridians. So their longitudes are the inverses of
the official ones. For a diagram without free circles, a group is surgered in the sense of the
proofs exactly when it is the official group after surgery on all components but one.

## Main results

* `Published3.Links.SurgeredGroup.framedLongitude_eq`: the longitudes are inverse.
* `Published3.Links.SurgeredGroup.isSurgeredGroup_iff`: the groups after surgery.
* `Published3.Links.SurgeredGroup.loops_eq_zero`: with free circles they differ.
-/

noncomputable section

namespace Published3.Links.SurgeredGroup

open Diagram Published3.Wirtinger

/-! ### Passages and visits -/

section Visits

variable {D : Canon.LinkDiagram} {P : PD} (M : PD.SlotMatch D.toUnorientedDiagram P)
  {o : P.Orientation} {G : Type*} [Group G]

private theorem nextPassage_inDart (v : Fin D.numCrossings × Bool) :
    nextPassage P (M.inDart v) = M.inDart (D.nextVisit v) := by
  rw [nextPassage, M.opp_inDart, M.edge_outDart]

private theorem inDart_injective : Function.Injective M.inDart := fun v w h => by
  have h' := congrArg D.visitOfSlot (M.dart.injective h)
  rwa [D.visitOfSlot_inSlot, D.visitOfSlot_inSlot] at h'

private theorem iterate_inDart (v : Fin D.numCrossings × Bool) (j : ℕ) :
    (nextPassage P)^[j] (M.inDart v) = M.inDart (D.nextVisit^[j] v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, nextPassage_inDart, Function.iterate_succ_apply']

private theorem minimalPeriod_inDart (v : Fin D.numCrossings × Bool) :
    Function.minimalPeriod (nextPassage P) (M.inDart v) =
      Function.minimalPeriod D.nextVisit v :=
  Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_inDart, (inDart_injective M).eq_iff]
    rfl

private theorem componentAt_eq_componentOf (v : Fin D.numCrossings × Bool) :
    D.componentAt v = D.componentOf (v.1, D.outSlot v.1 v.2) := by
  rw [← D.componentAt_visitOfSlot, D.visitOfSlot_outSlot]

variable (hs : ∀ c, P.sign o (M.crossing c) = D.sign c)

include hs in
private theorem underWord_inDart (φ : LinkGroup P o →* G) (v : Fin D.numCrossings × Bool) :
    (φ (meridian o (arcOf (M.dart (v.1, 1)))))⁻¹ ^ D.longitudeExponent v =
      (φ (underWord o [M.inDart v]))⁻¹ := by
  have h : P.isOver (M.inDart v) = v.2 := M.isOver_inDart v
  obtain ⟨c, b⟩ := v
  cases b
  · have h1 : P.rot (M.inDart (c, false)) = M.dart (c, 1) := (M.dart_turn (c, 0)).symm
    have h2 : (M.inDart (c, false)).1 = M.crossing c := M.dart_fst _
    have h3 : underWord o [M.inDart (c, false)] =
        meridian o (arcOf (M.dart (c, 1))) ^ D.sign c := by
      simp [underWord, h, h1, h2, hs]
    rw [h3, map_zpow, inv_zpow]
    rfl
  · simp [underWord, h, Canon.LinkDiagram.longitudeExponent]

include hs in
private theorem upperProduct_eq (φ : LinkGroup P o →* G) (v : Fin D.numCrossings × Bool) (j : ℕ) :
    D.upperProduct (fun s => (φ (meridian o (arcOf (M.dart s))))⁻¹) v j =
      (φ (underWord o (List.iterate (nextPassage P) (M.inDart (D.nextVisit v)) j)))⁻¹ := by
  induction j with
  | zero => simp [underWord]
  | succ j ih =>
    rw [Canon.LinkDiagram.upperProduct_succ, ih, List.iterate_add, underWord_append, map_mul,
      mul_inv_rev, iterate_inDart, ← Function.iterate_succ_apply, underWord_inDart M hs]
    rfl

end Visits

/-! ### Longitudes -/

variable {P : PD} (o : P.Orientation) {G : Type*} [Group G]

/-- The component of a visit is the component through the dart at which the visit leaves. -/
private theorem componentAt_eq (v : Fin (P.toLinkDiagram o).numCrossings × Bool) :
    (P.toLinkDiagram o).componentAt v = P.componentEquiv o
      (P.componentOf (P.slotDart o (v.1, (P.toLinkDiagram o).outSlot v.1 v.2))) :=
  (componentAt_eq_componentOf v).trans (P.componentEquiv_componentOf o _).symm

/-- **Longitudes.** For the inverse images of the meridians in a group, the longitude of the code is
the inverse image of the official longitude of the same framing, from the same place on. -/
theorem framedLongitude_eq (φ : LinkGroup P o →* G) (f : (P.toLinkDiagram o).Component → ℤ)
    (v : Fin (P.toLinkDiagram o).numCrossings × Bool) :
    (P.toLinkDiagram o).framedLongitude (fun s => (φ (meridian o (arcOf (P.slotDart o s))))⁻¹)
        f v =
      (φ (framedLongitude o (f ((P.toLinkDiagram o).componentAt v))
        (.inl (P.slotDart o (v.1, (P.toLinkDiagram o).outSlot v.1 v.2)))))⁻¹ := by
  have hout : o.out ((P.slotMatch o).outDart v) = true := by
    obtain ⟨c, b⟩ := v
    refine (P.out_slotDart o (c, (P.toLinkDiagram o).outSlot c b)).trans ?_
    cases b <;> cases h : P.isPositiveAt o c <;> simp [Canon.LinkDiagram.outSlot, h]
  have h1 : arrival o ((P.slotMatch o).outDart v) =
      (P.slotMatch o).inDart ((P.toLinkDiagram o).nextVisit v) := by
    rw [arrival, if_pos hout, (P.slotMatch o).edge_outDart]
  have h2 : (P.toLinkDiagram o).selfWrithe ((P.toLinkDiagram o).componentAt v) =
      P.linking o (P.componentOf ((P.slotMatch o).outDart v))
        (P.componentOf ((P.slotMatch o).outDart v)) := by
    rw [← selfWrithe_toLinkDiagram]
    exact congrArg _ (componentAt_eq o v)
  have h3 : Function.minimalPeriod (nextPassage P)
      ((P.slotMatch o).inDart ((P.toLinkDiagram o).nextVisit v)) =
        Function.minimalPeriod (P.toLinkDiagram o).nextVisit v := by
    rw [minimalPeriod_inDart, Function.minimalPeriod_apply
      ((P.toLinkDiagram o).nextVisit.injective.mem_periodicPts v)]
  have h4 := upperProduct_eq (P.slotMatch o) (fun _ => rfl) φ v
    (Function.minimalPeriod (P.toLinkDiagram o).nextVisit v)
  refine (congrArg₂ (· * ·) (congrArg (fun k => (φ (meridian o (arcOf
    ((P.slotMatch o).outDart v))))⁻¹ ^ (f ((P.toLinkDiagram o).componentAt v) - k)) h2) h4).trans ?_
  change _ = (φ (framedLongitude o _ (.inl ((P.slotMatch o).outDart v))))⁻¹
  rw [framedLongitude_inl, map_mul, mul_inv_rev, aroundWord, h1, h3, map_zpow, ← inv_zpow]

/-! ### Groups after surgery -/

private theorem framedLongitude_eq_mul (n : ℤ) (d : P.Dart) :
    framedLongitude o n (.inl d) =
      meridian o (arcOf d) ^ n * framedLongitude o 0 (.inl d) ^ (1 : ℤ) := by
  have h : Commute (meridian o (arcOf d)) (framedLongitude o 0 (.inl d)) :=
    commute_meridian_framedLongitude o 0 (.inl d)
  rw [zpow_one, (h.zpow_left n).eq, framedLongitude_inl, framedLongitude_inl, mul_assoc, ← zpow_add]
  congr 2
  ring

variable (K : P.Component) (f : P.Component → ℤ)

/-- The inverse of the meridian at an end of an edge, in the group after surgery on all components
but `K` with the framings `f`. -/
private def surgeryGen (s : Fin (P.toLinkDiagram o).numCrossings × Fin 4) :
    SurgeryGroup o {K}ᶜ f 1 :=
  (toSurgeryGroup o {K}ᶜ f 1 (meridian o (arcOf (P.slotDart o s))))⁻¹

private theorem isWirtingerLabelling_of_hom (φ : LinkGroup P o →* G) :
    (P.toLinkDiagram o).IsWirtingerLabelling
      fun s => (φ (meridian o (arcOf (P.slotDart o s))))⁻¹ :=
  (Wirtinger.isLabelling_iff o _).1 (homEquiv G o φ).2

private theorem closure_surgeryGen (h0 : P.loops = 0) :
    Subgroup.closure (Set.range (surgeryGen o K f)) = ⊤ := by
  have h1 : Subgroup.closure (Set.range (meridian o)) = ⊤ := PresentedGroup.closure_range_of _
  rw [eq_top_iff, ← Subgroup.map_top_of_surjective (toSurgeryGroup o {K}ᶜ f 1)
    (QuotientGroup.mk'_surjective _), ← h1, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨s | k, rfl⟩ := Wirtinger.indexArc_surjective o a
  · exact inv_mem_iff.1 (Subgroup.subset_closure ⟨s, rfl⟩)
  · exact (Fin.elim0 (h0 ▸ k) : _)

private theorem framedLongitude_surgeryGen (ψ : SurgeryGroup o {K}ᶜ f 1 →* G)
    (v : Fin (P.toLinkDiagram o).numCrossings × Bool)
    (hv : (P.toLinkDiagram o).componentAt v ≠ P.componentEquiv o K) :
    (P.toLinkDiagram o).framedLongitude (fun s => ψ (surgeryGen o K f s))
      (f ∘ (P.componentEquiv o).symm) v = 1 := by
  have h := framedLongitude_eq o (ψ.comp (toSurgeryGroup o {K}ᶜ f 1))
    (f ∘ (P.componentEquiv o).symm) v
  simp only [surgeryGen, map_inv]
  refine h.trans (inv_eq_one.2 ?_)
  rw [componentAt_eq] at hv ⊢
  rw [Function.comp_apply, Equiv.symm_apply_apply, framedLongitude_eq_mul, MonoidHom.comp_apply]
  refine (congrArg ψ ((QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure
    ⟨_, fun h => hv (congrArg _ h), _, rfl, rfl⟩))).trans (map_one ψ)

private theorem exists_hom (h0 : P.loops = 0)
    {g : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → G}
    (hg : (P.toLinkDiagram o).IsWirtingerLabelling g)
    (hl : ∀ v, (P.toLinkDiagram o).componentAt v ≠ P.componentEquiv o K →
      (P.toLinkDiagram o).framedLongitude g (f ∘ (P.componentEquiv o).symm) v = 1) :
    ∃ ψ : SurgeryGroup o {K}ᶜ f 1 →* G, ∀ s, ψ (surgeryGen o K f s) = g s := by
  let x := (Wirtinger.labellingEquiv o).symm (⟨g, hg⟩, fun _ => 1)
  let φ := (homEquiv G o).symm x
  have hx : ∀ a, φ (meridian o a) = x.1 a :=
    congrFun (congrArg Subtype.val ((homEquiv G o).apply_symm_apply x))
  have h1 : ∀ s, (φ (meridian o (arcOf (P.slotDart o s))))⁻¹ = g s := fun s => by
    rw [hx]
    exact congrFun (congrArg (fun p => p.1.1)
      ((Wirtinger.labellingEquiv (G := G) o).apply_symm_apply (⟨g, hg⟩, fun _ => 1))) s
  obtain ⟨ψ, hψ⟩ := exists_surgeryHom (s := {K}ᶜ) (p := f) (q := 1) o φ fun c hc => by
    obtain ⟨v, hv⟩ : ∃ v, (P.toLinkDiagram o).componentAt v = P.componentEquiv o c := by
      rcases c with q | k
      · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
        exact ⟨_, ((P.toLinkDiagram o).componentAt_visitOfSlot _).trans
          (P.componentEquiv_componentOf_dart o d).symm⟩
      · exact (Fin.elim0 (h0 ▸ k) : _)
    have h2 := (hl v (by rwa [hv, (P.componentEquiv o).injective.ne_iff])).symm.trans
      ((congrArg (fun g => (P.toLinkDiagram o).framedLongitude g (f ∘ (P.componentEquiv o).symm) v)
        (funext h1).symm).trans (framedLongitude_eq o φ _ v))
    rw [hv, Function.comp_apply, Equiv.symm_apply_apply, framedLongitude_eq_mul, map_mul, map_zpow,
      map_zpow, eq_comm, inv_eq_one] at h2
    exact ⟨.inl _, (P.componentEquiv o).injective ((componentAt_eq o v).symm.trans hv), h2⟩
  exact ⟨ψ, fun s => by
    rw [surgeryGen, map_inv, hψ]
    exact h1 s⟩

/-- **Groups after surgery.** Let the diagram have no free circles. A group with an element for each
end of an edge is the surgered group of the code, for a component `K` and framings `f`, exactly when
it is the official group after surgery on the other components along the longitudes with these
framings, the elements being the inverses of the meridians. -/
theorem isSurgeredGroup_iff (h0 : P.loops = 0)
    (g : Fin (P.toLinkDiagram o).numCrossings × Fin 4 → G) :
    (P.toLinkDiagram o).IsSurgeredGroup (P.componentEquiv o K) (f ∘ (P.componentEquiv o).symm) g ↔
      ∃ e : SurgeryGroup o {K}ᶜ f 1 ≃* G, ∀ s,
        e (toSurgeryGroup o {K}ᶜ f 1 (meridian o (arcOf (P.slotDart o s))))⁻¹ = g s := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := exists_hom o K f h0 h.labelling h.longitude
    obtain ⟨χ, hχ⟩ := h.lift _ (surgeryGen o K f) (isWirtingerLabelling_of_hom o _)
      (framedLongitude_surgeryGen o K f (MonoidHom.id _))
    refine ⟨MonoidHom.toMulEquiv ψ χ ?_ ?_, hψ⟩
    · refine MonoidHom.eq_of_eqOn_dense (closure_surgeryGen o K f h0) ?_
      rintro _ ⟨s, rfl⟩
      rw [MonoidHom.comp_apply, hψ, hχ]
      rfl
    · refine MonoidHom.eq_of_eqOn_dense h.generates ?_
      rintro _ ⟨s, rfl⟩
      rw [MonoidHom.comp_apply, hχ, hψ]
      rfl
  · rintro ⟨e, he⟩
    obtain rfl : (fun s => e (surgeryGen o K f s)) = g := funext he
    refine ⟨?_, ?_, framedLongitude_surgeryGen o K f e.toMonoidHom, fun H _ h hh hl => ?_⟩
    · simp only [surgeryGen, map_inv]
      exact isWirtingerLabelling_of_hom o (e.toMonoidHom.comp (toSurgeryGroup o {K}ᶜ f 1))
    · have h := congrArg (Subgroup.map e.toMonoidHom) (closure_surgeryGen o K f h0)
      rwa [MonoidHom.map_closure, ← Set.range_comp,
        Subgroup.map_top_of_surjective _ e.surjective] at h
    · obtain ⟨ψ, hψ⟩ := exists_hom o K f h0 hh hl
      exact ⟨ψ.comp e.symm.toMonoidHom, fun s => by simp [hψ]⟩

/-- **Circles without crossings.** The condition of `isSurgeredGroup_iff` is needed: for framings
zero the official group is the surgered group of the code only if there are no free circles. Else
the meridians of these circles are not generated by the others. -/
theorem loops_eq_zero (h : (P.toLinkDiagram o).IsSurgeredGroup (P.componentEquiv o K) 0
    fun s => (toSurgeryGroup o {K}ᶜ 0 1 (meridian o (arcOf (P.slotDart o s))))⁻¹) :
    P.loops = 0 := by
  let x : {x : Arc P → Multiplicative ℤ // IsLabelling o x} :=
    ⟨Sum.elim (fun _ => 1) fun _ => .ofAdd 1, fun d _ _ => by simp [arcOf]⟩
  let φ := (homEquiv _ o).symm x
  have hx : ∀ a, φ (meridian o a) = x.1 a :=
    congrFun (congrArg Subtype.val ((homEquiv _ o).apply_symm_apply x))
  have h1 d : φ (meridian o (arcOf d)) = 1 := hx _
  obtain ⟨ψ, hψ⟩ := exists_surgeryHom (s := {K}ᶜ) (p := 0) (q := 1) o φ fun c _ => by
    rcases c with q | k
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      refine ⟨.inl d, rfl, ?_⟩
      show φ (meridian o (arcOf d)) ^ (0 : ℤ) * φ (framedLongitude o 0 (.inl d)) ^ (1 : ℤ) = 1
      simp [framedLongitude, map_list_prod, Function.comp_def, h1]
    · refine ⟨.inr k, rfl, ?_⟩
      show φ (meridian o (loopArc k)) ^ (0 : ℤ) * φ (framedLongitude o 0 (.inr k)) ^ (1 : ℤ) = 1
      simp [framedLongitude]
  have h2 : ψ = 1 := MonoidHom.eq_of_eqOn_dense h.generates (by
    rintro _ ⟨s, rfl⟩
    simp [hψ, h1])
  by_contra h0
  have h3 : (1 : Multiplicative ℤ) = .ofAdd 1 :=
    (DFunLike.congr_fun h2 _).symm.trans ((hψ _).trans (hx (loopArc ⟨0, Nat.pos_of_ne_zero h0⟩)))
  exact absurd h3 (by decide)

end Published3.Links.SurgeredGroup
