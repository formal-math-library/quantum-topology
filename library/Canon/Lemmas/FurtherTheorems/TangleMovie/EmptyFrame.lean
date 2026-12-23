import Canon.Lemmas.Tangle.EmptyTangle
import Canon.Lemmas.Tangle.SmallCodes
import Canon.FurtherTheorems.TangleMovie

/-!
# The empty frame

The tangle without components, with the diagram that has no crossings and no circles, is a frame
without marks.
-/

namespace FurtherTheorems.TangleMovie

open Set

/-- The frame of a tangle without components. -/
noncomputable def emptyFrame : Frame fun p : Fin 0 ⊕ Fin 0 => isEmptyElim p where
  numArcs := 0
  numCircles := 0
  tangle := ⟨1, 1, one_pos, one_pos, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  diagram :=
    { code := TangleB.PD.Example.circles 0
      orientation := ⟨Sum.elim (fun x => x.1.elim0) fun p => isEmptyElim p, by
        rintro (x | p)
        · exact x.1.elim0
        · exact isEmptyElim p, fun x => x.1.elim0, fun j => j.elim0⟩
      marking := ⟨fun _ => 0, fun _ => rfl, fun x => x.1.elim0, fun j => j.elim0⟩
      out_eq := fun p => isEmptyElim p }
  place _ := 0
  isPlaced := by
    have hd : ∀ d : (TangleB.PD.Example.circles 0).Dart, False := by
      rintro (x | p)
      · exact x.1.elim0
      · exact isEmptyElim p
    have hc := TangleB.crossings_eq_empty
    refine ⟨⟨1, one_pos, fun i => i.elim0⟩, TangleB.hasGenericProjection_of_isEmpty _,
      fun j => j.elim0, fun d => (hd d).elim, fun d => (hd d).elim, Equiv.equivOfIsEmpty _ _,
      ⟨fun x => x.1.elim0, fun d => (hd d).elim, fun c => c.elim0, fun c => c.elim0,
        fun c => c.elim0, ?_, fun i => i.elim0, Subsingleton.strictMono _, fun e => e.1.elim0,
        fun i => i.elim0, Subsingleton.strictMono _, fun e => e.1.elim0, fun d => (hd d).elim, ?_⟩,
      fun p => isEmptyElim p, fun e => (hd e.1).elim, fun j => j.elim0⟩
    · rw [hc]
      exact ⟨fun c _ => c.elim0, fun c _ => c.elim0, fun p hp => hp.elim⟩
    · simp
  loopDir_iff j := j.elim0

/-- The empty frame has no marks. -/
instance : IsEmpty emptyFrame.diagram.Mark := ⟨by
  rintro (p | ⟨⟨x | p, -⟩, -⟩ | ⟨j, -⟩)
  · exact isEmptyElim p
  · exact x.1.elim0
  · exact isEmptyElim p
  · exact j.elim0⟩

/-- No Reidemeister move takes place in the empty frame. -/
theorem not_shows_reidemeister (R : emptyFrame.diagram.Mark → emptyFrame.diagram.Mark → Prop)
    {k l k' l' : ℕ} {T₀ : TangleB k l} {T₁ : TangleB k' l'} (S : TangleCobordism T₀ T₁) (r t : ℝ) :
    ¬ S.Shows emptyFrame emptyFrame (some .reidemeister) R r t := by
  have h : IsEmpty (SubArc 0 0) := ⟨fun A => A.1.elim (fun i => i.elim0) fun i => i.elim0⟩
  rintro ⟨-, -, -, Φ, c, ρ, t₀, -, -, -, -, -, ⟨A, -⟩ | ⟨A, -⟩ | ⟨A, -⟩ | ⟨A, -⟩ | ⟨A, -⟩, -⟩ <;>
    exact h.elim (A 0)

/-- The cobordism without points shows that the empty frame rests. -/
theorem exists_shows_isotopy (R : emptyFrame.diagram.Mark → emptyFrame.diagram.Mark → Prop) :
    ∃ S : TangleCobordism emptyFrame.tangle emptyFrame.tangle,
      S.Shows emptyFrame emptyFrame (some .isotopy) R 0 1 := by
  have hx : ∀ x, x ∉ longCarrier emptyFrame.tangle := fun x hx => (mem_iUnion.1 hx).elim fun i _ =>
    i.elim (fun i => i.elim0) fun i => i.elim0
  have hl : ∀ t, IsLevel emptyFrame.tangle.width emptyFrame.tangle.height ∅ (fun _ => 0)
      emptyFrame.tangle t := fun t => ⟨rfl, rfl, emptyFrame.isPlaced.1,
    fun x => iff_of_false id (hx x), fun i => i.elim (fun i => i.elim0) fun i => i.elim0⟩
  refine ⟨⟨∅, fun _ => 0, isClosed_empty, fun p hp => hp.elim, ⟨∅, empty_subset _, isCompact_empty,
      fun x _ t => iff_of_false id (hx x)⟩, ⟨1, one_pos, fun t _ => hl t⟩,
      ⟨1, one_pos, fun t _ => hl t⟩⟩,
    one_pos, .of_forall hl, .of_forall hl, fun _ => emptyFrame.tangle, fun _ => .refl _ _ _, ?_, ?_,
    fun _ => rfl, fun _ _ _ => rfl, fun _ _ i => ?_, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x⟩
  · exact ⟨⟨fun _ => rfl, fun _ => rfl, fun i => i.elim0, fun i => i.elim0⟩, rfl,
      ⟨.refl _, fun _ => rfl⟩, fun _ _ => ⟨emptyFrame.isPlaced.1, fun x => iff_of_false id (hx x)⟩⟩
  · exact contDiff_snd
  · exact i.elim (fun i => i.elim0) fun i => i.elim0

end FurtherTheorems.TangleMovie
