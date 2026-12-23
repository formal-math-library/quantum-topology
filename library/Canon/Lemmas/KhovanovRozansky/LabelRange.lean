import Canon.Lemmas.KhovanovRozansky.MirrorState
import Canon.Khovanov.Basic

/-!
# Labellings of the circles of a state and the circles without crossings

The components of a link diagram that meet no crossing are circles of every state of the diagram,
and they carry no mark of the minimal marking.  This file describes, for a state of the mirror
image, the labellings of the circles with a given restriction to these components and a given
Khovanov degree by a count of the labels `true`:

* `KhovanovRozansky.loopEdges`: the arcs that are components without crossings, selected by a
  function to the Booleans;
* `KhovanovRozansky.labelRange_iff`: a labelling is `true` on the selected components, `true`
  only there and on circles with a mark, and has the right number of labels `true`, exactly when
  it restricts to the selection on the components without crossings and has the given degree.
-/

namespace KhovanovRozansky

/-- The arcs of the circles without crossings whose coordinate is `true`. -/
def loopEdges (D : Diagram.PD) (u : Fin D.loops → Bool) : Finset D.Edge :=
  (Finset.univ.filter fun l => u l = true).map ⟨Sum.inr, Sum.inr_injective⟩

/-- An arc is one of the selected circles without crossings exactly when it is such a circle and
its coordinate is `true`. -/
theorem mem_loopEdges (D : Diagram.PD) (u : Fin D.loops → Bool) (e : D.Edge) :
    e ∈ loopEdges D u ↔ ∃ l, u l = true ∧ Sum.inr l = e := by
  unfold loopEdges
  rw [Finset.mem_map]
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, (Finset.mem_filter.1 hl).2, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩, rfl⟩

variable (D : Diagram.PD) (o : D.Orientation)

/-- The number of these arcs. -/
theorem card_loopEdges (u : Fin D.mirror.loops → Bool) :
    (loopEdges D.mirror u).card = (Finset.univ.filter fun l => u l = true).card :=
  Finset.card_map _

/-- Different circles without crossings are different circles of every state. -/
theorem injOn_circleOf_loopEdges (s : D.mirror.State) (u : Fin D.mirror.loops → Bool) :
    Set.InjOn (D.mirror.circleOf s) (loopEdges D.mirror u : Set D.mirror.Edge) := by
  intro e he e' he' h
  obtain ⟨l, -, rfl⟩ := (mem_loopEdges D.mirror u e).1 he
  obtain ⟨l', -, rfl⟩ := (mem_loopEdges D.mirror u e').1 he'
  exact congrArg Sum.inr (D.mirror.loopCircle_injective s h)

/-- No mark lies on a circle without crossings. -/
theorem circleOf_markEdge_ne_of_mem_loopEdges (s : D.mirror.State)
    (u : Fin D.mirror.loops → Bool) :
    ∀ e ∈ loopEdges D.mirror u, ∀ m, D.mirror.circleOf s (markEdge D o m)
      ≠ D.mirror.circleOf s e := by
  intro e he m
  obtain ⟨l, -, rfl⟩ := (mem_loopEdges D.mirror u e).1 he
  obtain ⟨d, hd⟩ := exists_markEdge_eq_edgeOf D o m
  rw [hd]
  exact D.mirror.dartCircle_ne_loopCircle s d l

/-- A labelling `ℓ` of the circles of the state `s` of the mirror image is `true` on the
circles without crossings with coordinate `true`, `true` only on those and on circles with a
mark, and has `(-j - p + 2 n - d) / 2 + #{l | u l}` labels `true`, where
`d = -#circles - |s| - p + 2 n + 2 #{l | u l}`, exactly when it restricts to `u` on the circles
without crossings and has the Khovanov degree `j`. -/
theorem labelRange_iff (s : D.mirror.State) (u : Fin D.mirror.loops → Bool)
    (ℓ : D.mirror.Circle s → Bool) (j d p n : ℤ)
    (hd : d = -(Fintype.card (D.mirror.Circle s) : ℤ)
      - ((Finset.univ.filter fun c : D.mirror.Crossing => s c = true).card : ℤ) - p + 2 * n
      + 2 * ((Finset.univ.filter fun l : Fin D.mirror.loops => u l = true).card : ℤ)) :
    ((∀ e ∈ loopEdges D.mirror u, ℓ (D.mirror.circleOf s e) = true) ∧
      (∀ a, ℓ a = true → (∃ m, D.mirror.circleOf s (markEdge D o m) = a) ∨
        ∃ e ∈ loopEdges D.mirror u, D.mirror.circleOf s e = a) ∧
      2 * ((Finset.univ.filter fun a => ℓ a = true).card : ℤ)
        = (-j - p + 2 * n) - d + 2 * ((loopEdges D.mirror u).card : ℤ)) ↔
    ((∀ l, ℓ (D.mirror.loopCircle s l) = u l) ∧
      (KhovanovB.EnhancedState.mk s ℓ).qDegree = j) := by
  have hcard : ((Finset.univ.filter fun a => ℓ a = false).card : ℤ)
      + ((Finset.univ.filter fun a => ℓ a = true).card : ℤ)
      = (Fintype.card (D.mirror.Circle s) : ℤ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (D.mirror.Circle s))) (fun a => ℓ a = true)
    have h' : (Finset.univ.filter fun a => ¬ ℓ a = true)
        = Finset.univ.filter fun a => ℓ a = false := by
      refine Finset.filter_congr fun a _ => ?_
      cases ℓ a <;> simp
    rw [h', Finset.card_univ] at h
    rw [← h]
    push_cast
    exact add_comm _ _
  have hdeg : (KhovanovB.EnhancedState.mk s ℓ).qDegree
      = ((Finset.univ.filter fun a => ℓ a = false).card : ℤ)
        - ((Finset.univ.filter fun a => ℓ a = true).card : ℤ)
        + ((Finset.univ.filter fun c : D.mirror.Crossing => s c = true).card : ℤ) := rfl
  have hloop := card_loopEdges D u
  constructor
  · rintro ⟨hA, hB, hC⟩
    refine ⟨fun l => ?_, ?_⟩
    · cases hu : u l with
      | true => exact hA _ ((mem_loopEdges D.mirror u _).2 ⟨l, hu, rfl⟩)
      | false =>
        by_contra hne
        have hl : ℓ (D.mirror.loopCircle s l) = true := by
          cases h : ℓ (D.mirror.loopCircle s l) with
          | true => rfl
          | false => exact absurd h hne
        rcases hB _ hl with ⟨m, hm⟩ | ⟨e, he, hee⟩
        · obtain ⟨d', hd'⟩ := exists_markEdge_eq_edgeOf D o m
          rw [hd'] at hm
          exact D.mirror.dartCircle_ne_loopCircle s d' l hm
        · obtain ⟨l', hl', rfl⟩ := (mem_loopEdges D.mirror u e).1 he
          have : l' = l := D.mirror.loopCircle_injective s hee
          rw [this, hu] at hl'
          exact Bool.false_ne_true hl'
    · rw [hdeg]
      rw [hloop] at hC
      linarith
  · rintro ⟨hu, hj⟩
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      obtain ⟨l, hl, rfl⟩ := (mem_loopEdges D.mirror u e).1 he
      exact (hu l).trans hl
    · intro a ha
      rcases D.mirror.exists_eq_dartCircle_or_eq_loopCircle s a with ⟨⟨c, i⟩, rfl⟩ | ⟨l, rfl⟩
      · exact Or.inl ⟨_, congrArg (D.mirror.circleOf s) (markEdge_nearMark D o c i)⟩
      · exact Or.inr ⟨Sum.inr l, (mem_loopEdges D.mirror u _).2 ⟨l, (hu l).symm.trans ha, rfl⟩,
          rfl⟩
    · rw [hdeg] at hj
      rw [hloop]
      linarith

end KhovanovRozansky
