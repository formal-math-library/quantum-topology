import Canon.Bridge.Proofs.KhovanovRozansky.AddedMark
import Canon.Lemmas.FurtherTheorems.TangleCobordism.OneMark.AddsMark

/-!
# A marking with one mark more collapses onto the one without it

Where one marking of a link diagram has one mark more than another, it collapses onto the other by
setting the added mark equal to the last mark of the arc that it divides.  So some homotopy
equivalence inside the disc around the added mark induces a nonzero multiple of the identity.

## Main results

* `FurtherTheorems.TangleCobordism.AddsMark.exists_collapse`.
* `FurtherTheorems.TangleCobordism.AddsMark.exists_isLocalEquivalence_smul_id`.
-/

noncomputable section

open MvPolynomial hiding X
open Canon.Bridge.KhovanovRozansky KhovanovRozansky
open Canon.LinkHomology.KhovanovRozansky (LinkMarking.Collapse LinkMarking.toMark)

namespace FurtherTheorems.TangleCobordism

variable {X : Σ P : Diagram.PD, P.Orientation} {n : ℕ}

/-- The marking with the added mark collapses onto the one without it, and the collapse is undone
outside the disc by the matching. -/
theorem AddsMark.exists_collapse {m m' : LinkMarking X}
    {σ : Fin X.1.numCrossings ≃. Fin X.1.numCrossings}
    {τ : (toLinkMarking X.2 m).InternalMark ≃. (toLinkMarking X.2 m').InternalMark}
    {α : Fin (toLinkMarking X.2 m).arcs.length ≃. Fin (toLinkMarking X.2 m').arcs.length}
    (h₁ : ∀ k, 0 < (toLinkMarking X.2 m).circleMarks k)
    (h₄ : ∀ c c', c' ∈ σ c → ∀ k : Fin 4, ∃ u u', u' ∈ τ u ∧
      (toLinkMarking X.2 m).slotVariable (c, k) = MvPolynomial.X u ∧
      (toLinkMarking X.2 m').slotVariable (c', k) = MvPolynomial.X u')
    (h₅ : ∀ j j', j' ∈ α j → ∃ u u' v v', u' ∈ τ u ∧ v' ∈ τ v ∧
      (toLinkMarking X.2 m).arcs.get j = (MvPolynomial.X u, MvPolynomial.X v) ∧
      (toLinkMarking X.2 m').arcs.get j' = (MvPolynomial.X u', MvPolynomial.X v'))
    {a : Fin m.linkArcs.length} {b b' : Fin m'.linkArcs.length} {x : m'.MarkVar}
    (h : AddsMark (discMatching m m' σ τ α) a b b' x) :
    ∃ C : LinkMarking.Collapse (toLinkMarking X.2 m) (toLinkMarking X.2 m'),
      (∀ c c', c' ∈ σ c → c = c') ∧ (∀ u u', u' ∈ τ u → C.mark u = u') ∧
        ∀ j j', j' ∈ α j → C.arc j = j' := by
  let ι := internalMarkEquiv X.2 m
  let ι' := internalMarkEquiv X.2 m'
  -- what is matched
  have hτ : ∀ u, ∃ u', u' ∈ τ u := fun u => by
    have := h.marks_ne_none (ι u)
    erw [Ne, markMatching_eq_none, Equiv.symm_apply_apply] at this
    exact Option.ne_none_iff_exists'.1 this
  have hσ : ∀ c, c ∈ σ c := fun c => by
    have hc : (positionMatching m m' σ α) (.inl c) ≠ none := fun e => by
      simpa using (h.positions_eq_none_iff (.inl c)).1 e
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1
      (fun e => hc (positionMatching_crossing_eq_none.2 e))
    obtain rfl := h.crossing_eq c c' (mem_positionMatching_crossing.2 ⟨c', hc', rfl⟩)
    exact hc'
  have hx : τ.symm (ι'.symm x) = none := by
    have := (h.marks_symm_eq_none_iff x).2 rfl
    erw [symm_markMatching, markMatching_eq_none] at this
    exact this
  have hα : ∀ j, α j = none → j = arcEquiv m a := fun j hj => by
    have := (h.positions_eq_none_iff (.inr (.inl ((arcEquiv m).symm j)))).1
      (positionMatching_arc_eq_none.2 (by rwa [Equiv.apply_symm_apply]))
    exact (arcEquiv m).symm_apply_eq.1 (Sum.inl_injective (Sum.inr_injective this))
  have ha : α (arcEquiv m a) = none :=
    positionMatching_arc_eq_none.1 ((h.positions_eq_none_iff _).2 rfl)
  have hb : α.symm (arcEquiv m' b) = none :=
    symm_positionMatching_arc_eq_none.1 ((h.positions_symm_eq_none_iff _).2 (.inl rfl))
  have hα' : ∀ k, α.symm k = none → k = arcEquiv m' b ∨ k = arcEquiv m' b' := fun k hk => by
    have := (h.positions_symm_eq_none_iff (.inr (.inl ((arcEquiv m').symm k)))).1
      (symm_positionMatching_arc_eq_none.2 (by rwa [Equiv.apply_symm_apply]))
    exact this.imp
      (fun e => (arcEquiv m').symm_apply_eq.1 (Sum.inl_injective (Sum.inr_injective e)))
      fun e => (arcEquiv m').symm_apply_eq.1 (Sum.inl_injective (Sum.inr_injective e))
  -- the maps of the collapse
  choose mark hmark using hτ
  let q := ι.symm (m.linkArcs.get a).2
  let retract : (toLinkMarking X.2 m').InternalMark → (toLinkMarking X.2 m).InternalMark :=
    fun u' => (τ.symm u').getD q
  let arc : Fin (toLinkMarking X.2 m).arcs.length → Fin (toLinkMarking X.2 m').arcs.length :=
    fun j => (α j).getD (arcEquiv m' b)
  have hret : ∀ u u', u' ∈ τ u → retract u' = u := fun u u' hu => by
    show (τ.symm u').getD q = u
    rw [Option.mem_def.1 ((PEquiv.mem_iff_mem _).2 hu)]
    rfl
  have harc : ∀ j k, k ∈ α j → arc j = k := fun j k hk => by
    show (α j).getD _ = k
    rw [Option.mem_def.1 hk]
    rfl
  have harca : arc (arcEquiv m a) = arcEquiv m' b := by
    show (α (arcEquiv m a)).getD _ = _
    rw [ha]
    rfl
  have hretx : retract (ι'.symm x) = q := by
    show (τ.symm (ι'.symm x)).getD q = q
    rw [hx]
    rfl
  -- the arcs between marks
  have get_arc : ∀ c, (toLinkMarking X.2 m).arcs.get (arcEquiv m c) =
      (MvPolynomial.X (ι.symm (m.linkArcs.get c).2),
        MvPolynomial.X (ι.symm (m.linkArcs.get c).1)) :=
    get_arcEquiv m
  have get_arc' : ∀ c, (toLinkMarking X.2 m').arcs.get (arcEquiv m' c) =
      (MvPolynomial.X (ι'.symm (m'.linkArcs.get c).2),
        MvPolynomial.X (ι'.symm (m'.linkArcs.get c).1)) :=
    get_arcEquiv m'
  have hfst : retract (ι'.symm (m'.linkArcs.get b).1) = ι.symm (m.linkArcs.get a).1 :=
    hret _ _ (mem_markMatching.1 h.fst_mem)
  have hsnd : retract (ι'.symm (m'.linkArcs.get b').2) = q :=
    hret _ _ (mem_markMatching.1 h.snd_mem)
  have hxb : (m'.linkArcs.get b).2 = x := h.snd_eq
  have hxb' : (m'.linkArcs.get b').1 = x := h.fst_eq
  refine ⟨.ofArcs mark retract arc (fun u => hret u _ (hmark u)) (fun y => ?_) (fun j j' e => ?_)
    (fun j => ?_) (fun k hk => ?_) fun f => ?_,
    fun c c' hc => Option.some.inj ((hσ c).symm.trans hc),
    fun u u' hu => Option.some.inj ((hmark u).symm.trans hu), harc⟩
  · obtain ⟨u, u', hu, e, e'⟩ := h₄ y.1 y.1 (hσ y.1) y.2
    rw [show y = (y.1, y.2) from rfl, e, e', rename_X, hret u u' hu]
  · rcases hj : α j with _ | k
    · rcases hj' : α j' with _ | k'
      · rw [hα j hj, hα j' hj']
      · rw [hα j hj, harca, harc j' k' hj'] at e
        rw [e, Option.mem_def.1 ((PEquiv.mem_iff_mem _).2 hj')] at hb
        cases hb
    · rcases hj' : α j' with _ | k'
      · rw [hα j' hj', harca, harc j k hj] at e
        rw [← e, Option.mem_def.1 ((PEquiv.mem_iff_mem _).2 hj)] at hb
        cases hb
      · rw [harc j k hj, harc j' k' hj'] at e
        exact α.inj hj (e ▸ hj')
  · rcases hj : α j with _ | k
    · rw [hα j hj, harca, get_arc, get_arc', Prod.map_apply, rename_X, rename_X, hfst, hxb, hretx]
    · obtain ⟨u, u', v, v', hu, hv, e, e'⟩ := h₅ j k hj
      rw [harc j k hj, e, e', Prod.map_apply, rename_X, rename_X, hret u u' hu, hret v v' hv]
  · rcases hk' : α.symm k with _ | j
    · obtain rfl := (hα' k hk').resolve_left fun e => hk ⟨_, harca.trans e.symm⟩
      rw [get_arc', rename_X, rename_X, hsnd, hxb', hretx]
    · exact absurd ⟨j, harc j k ((PEquiv.mem_iff_mem _).1 hk')⟩ hk
  · refine ⟨mark (.inr ⟨f, ⟨0, h₁ f⟩⟩), ?_, ?_⟩
    · have e : m'.markLocation (ι' (mark (.inr ⟨f, ⟨0, h₁ f⟩⟩))) =
          m.markLocation (ι (.inr ⟨f, ⟨0, h₁ f⟩⟩)) :=
        h.location_eq _ _ (mem_markMatching.2 (by
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact hmark _))
      rw [markLocation_internalMarkEquiv, markLocation_internalMarkEquiv] at e
      rcases hu : LinkMarking.toMark (toLinkMarking X.2 m') (mark (.inr ⟨f, ⟨0, h₁ f⟩⟩)) with y | g
      · rw [hu] at e
        cases e
      · rw [hu] at e
        exact congrArg Sum.inr (Sum.inr_injective e)
    · rw [hret _ _ (hmark _)]
      rfl

/-- **Some equivalence** inside the disc around the added mark induces a nonzero multiple of the
identity. -/
theorem AddsMark.exists_isLocalEquivalence_smul_id {L : DiscMatching X X}
    {a : Fin L.marking.linkArcs.length} {b b' : Fin L.marking'.linkArcs.length}
    {x : L.marking'.MarkVar} (h : AddsMark L a b b' x) :
    ∃ (g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) (ε : ℚ), ε ≠ 0 ∧
      L.IsLocalEquivalence n 0 g ∧ L.Induces n 0 0 0 g (ε • LinearMap.id) := by
  obtain ⟨m, m', σ, τ, α, h₁, h₂, h₃, h₄, h₅, rfl⟩ :=
    exists_eq_discMatching L h.loopMarks_pos h.loopMarks_pos' h.matched
  obtain ⟨C, hσ, hτ, hα⟩ := AddsMark.exists_collapse h₁ h₄ h₅ h
  exact exists_isLocalEquivalence_induces_smul_id h₁ h₂ h₃ h₄ h₅ C hσ hτ hα

end FurtherTheorems.TangleCobordism
