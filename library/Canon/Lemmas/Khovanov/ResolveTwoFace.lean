/-
The cube of a diagram with two crossings smoothed is a face of the cube of the diagram.
-/
import Canon.Lemmas.Burnside.CubeFace
import Canon.Lemmas.Khovanov.CubeFaceTrans
import Canon.Lemmas.Khovanov.ResolveFace
import Canon.Lemmas.Khovanov.SpectrumRelabel

/-!
# The face of a diagram with two crossings smoothed

Smoothing a crossing of a diagram code `D` gives a code whose cube of circles is the face of
the cube of `D` in which that crossing keeps its smoothing (`Diagram.PD.isFace_resolve`).  This
file smooths two crossings `p` and `q`, and relabels the result: if a code `Y` is a relabelling
of `D` with `p` and `q` smoothed, the cube of circles of `Y` is a face of the cube of `D`, the
image of a face functor of the cube categories, and the face is given on the darts by a
relabelling that carries over strands to over strands.  This is the form in which the
Khovanov functor of `D`, restricted to the face, is recognised as a Khovanov functor of `Y`.

## Main results

* `Diagram.PD.dartCircle_resolveArc`, `Diagram.PD.isOver_skip`: the face of one smoothing, on
  the darts.
* `KhovanovB.CubeFace.exists_isFace_of_iso_resolve_resolve`: the face of two smoothings and a
  relabelling.
-/

namespace Diagram

namespace PD

variable (D : PD) (c : D.Crossing) (e : Bool)

/-- The face of a smoothing on the darts: the circle through the arc of `D` chosen for the arc
at a dart of the smoothed code is the circle through the dart of `D` it comes from. -/
theorem dartCircle_resolveArc (t : (D.resolve c e).State) (u : (D.resolve c e).Dart) :
    D.circleOf (D.insertState c e t) (D.resolveArc c e ((D.resolve c e).edgeOf u)) =
      D.dartCircle (D.insertState c e t) (PD.relabelDart (skip c) (fun _ => 0) u) :=
  (D.circleOf_resolveArc_edgeOf c (D.insertState_self c e t) u).trans
    (congrArg _ (Prod.ext rfl (add_zero _).symm))

/-- The over strands of a smoothed code are those of the code. -/
theorem isOver_skip (x : (D.resolve c e).Crossing) (i : ZMod 4) :
    D.isOver (skip c x, i + 0) = (D.resolve c e).isOver (x, i) := by
  rw [add_zero]
  rfl

end PD

end Diagram

namespace KhovanovB

namespace CubeFace

open Diagram PD Function

/-- **The face of two smoothings.**  Let `Y` be a relabelling of the code `D` with the
crossing `p` smoothed by `b₁` and the crossing `q` smoothed by `b₂`.  Then the cube of circles
of `Y` is a face of the cube of circles of `D`, without spectator circle: the image of the face
functor of an embedding `f` of the crossings of `Y`, whose range misses exactly `p` and `q`,
and of a state `σ` with the values `b₁` at `p` and `b₂` at `q`.  The face is given on the darts
by the relabelling `f`, `r`, which carries over strands to over strands. -/
theorem exists_isFace_of_iso_resolve_resolve {D Y : PD} (p q : D.Crossing) (hpq : q ≠ p)
    (b₁ b₂ : Bool) (hiso : Y.Iso ((D.resolve p b₁).resolve (unskip p q hpq) b₂)) :
    ∃ (f : Y.Crossing ↪ D.Crossing) (r : Y.Crossing → ZMod 4) (σ : D.State)
      (φ : Y.Edge → D.Edge),
      IsFace Y.circleOf (fun c => Y.edgeOf (c, 0)) (fun c => Y.edgeOf (c, 2))
        D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) f
        (fun s => ((Burnside.Cube.face f σ).obj ⟨s⟩).vertex) φ ∅ ∧
      σ p = b₁ ∧ σ q = b₂ ∧ (∀ c', c' = p ∨ c' = q ∨ ∃ c, f c = c') ∧
      p ∉ Set.range f ∧ q ∉ Set.range f ∧
      (∀ (t : Y.State) (x : Y.Dart),
        D.circleOf ((Burnside.Cube.face f σ).obj ⟨t⟩).vertex (φ (Y.edgeOf x)) =
          D.dartCircle ((Burnside.Cube.face f σ).obj ⟨t⟩).vertex (PD.relabelDart f r x)) ∧
      ∀ x i, D.isOver (f x, i + r x) = Y.isOver (x, i) := by
  obtain ⟨e, r, h⟩ := (PD.iso_iff _ _).1 hiso
  -- the three faces
  have F₀ := h.isFace
  have F₂ := (D.resolve p b₁).isFace_resolve (unskip p q hpq) b₂
  have F₁ := D.isFace_resolve p b₁
  have F := (F₀.trans F₂).trans F₁
  have hd₀₂ := dartCircle_relabelDart_trans F₂ h.circleOf_edgeMap_edgeOf
    ((D.resolve p b₁).dartCircle_resolveArc (unskip p q hpq) b₂)
  have hd := dartCircle_relabelDart_trans F₁ hd₀₂ (D.dartCircle_resolveArc p b₁)
  have ho₀₂ := isOver_relabelDart_trans (r₁ := r) (r₂ := fun _ => 0) h.2.2
    ((D.resolve p b₁).isOver_skip (unskip p q hpq) b₂)
  have ho := isOver_relabelDart_trans (r₂ := fun _ => 0) ho₀₂ (D.isOver_skip p b₁)
  -- the state of the face at the two smoothed crossings
  have hq : skip p (unskip p q hpq) = q := skip_unskip p q hpq
  have hextp : ∀ s, (D.insertState p b₁ ∘ (D.resolve p b₁).insertState (unskip p q hpq) b₂ ∘
      ⇑(CubeRelabel.relabelState e)) s p = b₁ := fun s => D.insertState_self p b₁ _
  have hextq : ∀ s, (D.insertState p b₁ ∘ (D.resolve p b₁).insertState (unskip p q hpq) b₂ ∘
      ⇑(CubeRelabel.relabelState e)) s q = b₂ := by
    intro s
    have h1 := D.insertState_skip p b₁ ((D.resolve p b₁).insertState (unskip p q hpq) b₂
      (CubeRelabel.relabelState e s)) (unskip p q hpq)
    rw [hq] at h1
    exact h1.trans ((D.resolve p b₁).insertState_self _ b₂ _)
  have hp : ∀ c, (skip p ∘ skip (unskip p q hpq) ∘ ⇑e) c ≠ p := fun c => skip_ne p _
  have hqr : ∀ c, (skip p ∘ skip (unskip p q hpq) ∘ ⇑e) c ≠ q := by
    intro c hc
    exact skip_ne _ _ (skip_injective p (hc.trans hq.symm))
  have hcases : ∀ c', c' = p ∨ c' = q ∨ ∃ c, (skip p ∘ skip (unskip p q hpq) ∘ ⇑e) c = c' := by
    intro c'
    by_cases h1 : c' = p
    · exact Or.inl h1
    · by_cases h2 : unskip p c' h1 = unskip p q hpq
      · refine Or.inr (Or.inl ?_)
        rw [← skip_unskip p c' h1, h2, hq]
      · refine Or.inr (Or.inr ⟨e.symm (unskip (unskip p q hpq) (unskip p c' h1) h2), ?_⟩)
        exact (congrArg (fun k => skip p (skip (unskip p q hpq) k)) (e.apply_symm_apply _)).trans
          ((congrArg (skip p) (skip_unskip (unskip p q hpq) (unskip p c' h1) h2)).trans
            (skip_unskip p c' h1))
  -- the face functor
  have hext : (D.insertState p b₁ ∘ (D.resolve p b₁).insertState (unskip p q hpq) b₂ ∘
      ⇑(CubeRelabel.relabelState e)) = fun s =>
      ((Burnside.Cube.face ⟨_, F.inj⟩ (((D.insertState p b₁ ∘
        (D.resolve p b₁).insertState (unskip p q hpq) b₂) ∘
          ⇑(CubeRelabel.relabelState e)) fun _ => false)).obj ⟨s⟩).vertex := by
    funext s i
    by_cases hi : i ∈ Set.range (⟨_, F.inj⟩ : Y.Crossing ↪ D.Crossing)
    · obtain ⟨c, rfl⟩ := hi
      exact (F.ext_apply s c).trans (Burnside.Cube.face_obj_apply ⟨_, F.inj⟩ _ ⟨s⟩ c).symm
    · rw [Burnside.Cube.face_obj_apply_of_notMem _ _ _ hi]
      exact F.ext_off s _ i fun c hc => hi ⟨c, hc⟩
  have key : ∀ ext' : Y.State → D.State,
      (D.insertState p b₁ ∘ (D.resolve p b₁).insertState (unskip p q hpq) b₂ ∘
        ⇑(CubeRelabel.relabelState e)) = ext' →
      IsFace Y.circleOf (fun c => Y.edgeOf (c, 0)) (fun c => Y.edgeOf (c, 2))
        D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        (skip p ∘ skip (unskip p q hpq) ∘ ⇑e) ext'
        (D.resolveArc p b₁ ∘ (D.resolve p b₁).resolveArc (unskip p q hpq) b₂ ∘ h.edgeMap) ∅ ∧
      ∀ (t : Y.State) (x : Y.Dart),
        D.circleOf (ext' t) ((D.resolveArc p b₁ ∘
          (D.resolve p b₁).resolveArc (unskip p q hpq) b₂ ∘ h.edgeMap) (Y.edgeOf x)) =
        D.dartCircle (ext' t) (PD.relabelDart (skip p ∘ skip (unskip p q hpq) ∘ ⇑e)
          (fun c => r c + 0 + 0) x) := by
    rintro _ rfl
    exact ⟨F, hd⟩
  exact ⟨⟨_, F.inj⟩, fun c => r c + 0 + 0, _, _, (key _ hext).1, hextp _, hextq _, hcases,
    fun ⟨c, hc⟩ => hp c hc, fun ⟨c, hc⟩ => hqr c hc, (key _ hext).2, ho⟩

end CubeFace

end KhovanovB
