import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.SeifertAlgorithm.Loops
import Canon.Lemmas.Diagram.Vogel.Basic
import Canon.Published2.YamadaVogel.SeifertPermutation

/-!
# Seifert circles of the two codes of an oriented diagram

A planar oriented code `D : Canon.LinkDiagram` is read as an official code with labelled darts and
directions by `Diagram.PD.ofUnoriented` and `Diagram.PD.ofLinkOrientation`.  A strand through a
crossing of `D` is named by the crossing and a truth value for upper or lower, officially by the
dart at which it leaves.  With this renaming a step along a Seifert circle is the official step
`Published2.YamadaVogel.seifertPerm`, the cycles of `D` are the official circles through crossings,
and for a projection of a link its Seifert circles are all official ones.

## Main results

* `Published3.Links.SeifertCycles.passageEquiv_seifertNext`: the steps.
* `Published3.Links.SeifertCycles.cycleEquiv`: the cycles and the components without crossings.
* `Published3.Links.SeifertCycles.exists_seifertCircle_equiv`: the circles of a projection.
-/

open Diagram Diagram.PD

noncomputable section

namespace Published3.Links.SeifertCycles

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-- The official code of a planar code. -/
abbrev code : PD := ofUnoriented D.toUnorientedDiagram h

/-- The directions of the strands in the official code. -/
abbrev directions : (code D h).Orientation := ofLinkOrientation D h

/-- The oriented smoothing of all crossings. -/
abbrev seifertState : (code D h).State := (code D h).seifertResolution (directions D h)

/-- The passages of strands through the crossings, by the darts at which they leave. -/
def passageEquiv : Fin D.numCrossings × Bool ≃
    {d : (code D h).Dart // (directions D h).out d = true} where
  toFun v := ⟨(v.1, D.outSlot v.1 v.2), D.isOutgoing_outSlot v.1 v.2⟩
  invFun d := D.visitOfSlot d.1
  left_inv v := D.visitOfSlot_outSlot v.1 v.2
  right_inv d := Subtype.ext (by
    have e := D.eq_slot_of_isOutgoing d.1
    rw [if_pos (show D.isOutgoing d.1 = true from d.2)] at e
    exact e.symm)

/-- The set of the crossings with the second smoothing. -/
theorem mem_trueSet_iff {n : ℕ} (s : Fin n → Bool) (c : Fin n) : c ∈ trueSet s ↔ s c = true := by
  simp [trueSet]

variable {D} in
/-- The oriented smoothing of a crossing joins the end of a strand to the start of the other. -/
theorem smoothPartner_inSlot {B : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (hB : c ∈ B ↔ D.isPositive c = false) (b : Bool) :
    D.smoothPartner B (c, D.inSlot c b) = (c, D.outSlot c (!b)) := by
  cases hp : D.isPositive c <;> cases b <;>
    simp [Canon.UnorientedDiagram.smoothPartner, Canon.LinkDiagram.inSlot,
      Canon.LinkDiagram.outSlot, hp, hB]

/-- The same in the code with labelled darts. -/
theorem smooth_inSlot (c : Fin D.numCrossings) (b : Bool) :
    (code D h).smooth (seifertState D h) (c, D.inSlot c b) = (c, D.outSlot c (!b)) :=
  (smooth_ofUnoriented D.toUnorientedDiagram h _ _).trans (smoothPartner_inSlot
    ((mem_trueSet_iff _ c).trans
      (decide_eq_true_iff.trans (sign_ofLinkOrientation_eq_neg_one_iff D h c))) b)

/-- **The steps along the Seifert circles agree.** -/
theorem passageEquiv_seifertNext (v : Fin D.numCrossings × Bool) :
    (passageEquiv D h (D.seifertNext v) : (code D h).Dart) =
      Published2.YamadaVogel.seifertPerm (code D h) (directions D h) (passageEquiv D h v) := by
  obtain ⟨c, b⟩ := v
  have e := D.edge_outSlot c b
  generalize D.visitOfSlot (D.edge (c, D.outSlot c b)) = w at e
  obtain ⟨c', b'⟩ := w
  rw [D.seifertNext_eq e]
  exact ((congrArg ((code D h).smooth (seifertState D h)) e).trans (smooth_inSlot D h c' b')).symm

/-- Strands on one cycle of the steps leave on one official circle, and conversely. -/
theorem sameCycle_seifertNext_iff (v w : Fin D.numCrossings × Bool) :
    D.seifertNext.SameCycle v w ↔
      (code D h).dartCircle (seifertState D h) (passageEquiv D h v).1 =
        (code D h).dartCircle (seifertState D h) (passageEquiv D h w).1 := by
  let σ : Equiv.Perm {d : (code D h).Dart // (directions D h).out d = true} :=
    ((code D h).seifertPerm (directions D h)).subtypePerm fun d => by rw [out_seifertPerm]
  have hf : (passageEquiv D h).permCongrHom D.seifertNext = σ :=
    Equiv.ext fun d => Subtype.ext ((passageEquiv_seifertNext D h _).trans
      (congrArg (fun d => (code D h).seifertPerm (directions D h) d.1)
        ((passageEquiv D h).apply_symm_apply d)))
  have hpow : ∀ i : ℤ, (σ ^ i) (passageEquiv D h v) =
      passageEquiv D h ((D.seifertNext ^ i) v) := fun i => by
    rw [← hf, ← map_zpow]
    exact congrArg (fun x => passageEquiv D h ((D.seifertNext ^ i) x))
      ((passageEquiv D h).symm_apply_apply v)
  have h₁ : D.seifertNext.SameCycle v w ↔ σ.SameCycle (passageEquiv D h v) (passageEquiv D h w) :=
    exists_congr fun i => by rw [hpow, (passageEquiv D h).injective.eq_iff]
  rw [h₁, Equiv.Perm.sameCycle_subtypePerm, dartCircle_eq_iff]
  refine ⟨Or.inl, fun h' => h'.resolve_right fun h'' => ?_⟩
  have e := (code D h).out_eq_of_sameCycle (directions D h) h''
  rw [(passageEquiv D h v).2] at e
  exact absurd (e.trans ((directions D h).out_edge _)) (by rw [(passageEquiv D h w).2]; decide)

/-- The official circle on which the strands of a cycle leave. -/
def cycleCircle : D.SeifertCycle → (code D h).Circle (seifertState D h) :=
  Quotient.lift (fun v => (code D h).dartCircle (seifertState D h) (passageEquiv D h v).1)
    fun v w hvw => (sameCycle_seifertNext_iff D h v w).1 hvw

/-- Every dart is on the circle of a strand. -/
theorem exists_passageEquiv (d : (code D h).Dart) :
    ∃ v, (code D h).dartCircle (seifertState D h) (passageEquiv D h v).1 =
      (code D h).dartCircle (seifertState D h) d := by
  cases ho : (directions D h).out d
  · refine ⟨(passageEquiv D h).symm ⟨(code D h).edge d, by rw [(directions D h).out_edge, ho]; rfl⟩,
      ?_⟩
    rw [Equiv.apply_symm_apply, dartCircle_edge]
  · exact ⟨(passageEquiv D h).symm ⟨d, ho⟩, by rw [Equiv.apply_symm_apply]⟩

/-- **The cycles of the steps are the official Seifert circles through crossings**: with the
components without crossings they are all official Seifert circles. -/
def cycleEquiv : D.SeifertCycle ⊕ Fin (code D h).loops ≃ (code D h).Circle (seifertState D h) :=
  .ofBijective (Sum.elim (cycleCircle D h) ((code D h).loopCircle (seifertState D h))) <| by
    refine ⟨Function.Injective.sumElim ?_ (loopCircle_injective _ _) ?_, fun C => ?_⟩
    · exact Quotient.ind₂ fun v w hvw => Quotient.sound ((sameCycle_seifertNext_iff D h v w).2 hvw)
    · exact Quotient.ind fun v l => dartCircle_ne_loopCircle _ _ _ l
    · rcases exists_eq_dartCircle_or_eq_loopCircle _ _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩
      · obtain ⟨v, hv⟩ := exists_passageEquiv D h d
        exact ⟨.inl ⟦v⟧, hv⟩
      · exact ⟨.inr l, rfl⟩

variable {D}

/-- **The Seifert circles of a projection are the official ones**: the circle that leaves a crossing
by a strand is the official circle through the dart there, and the components of the link without a
crossing are the official components without crossings. -/
theorem exists_seifertCircle_equiv {L : Canon.Link} (F : D.ProjectionFrame L) :
    ∃ (hD : D.IsPlanar) (e : F.SeifertCircle ≃ (code D hD).Circle (seifertState D hD)),
      (∀ v, e (F.circleThrough v) =
        (code D hD).dartCircle (seifertState D hD) (passageEquiv D hD v).1) ∧
      ∀ i, ∃ l, e (.inr i) = (code D hD).loopCircle (seifertState D hD) l := by
  have hD : D.IsPlanar := Canon.LinkDiagram.IsProjectionOf.isPlanar ⟨F.isGeneric, F.strand, F.isVia⟩
  have hcard : Nat.card {i : Fin L.numComponents // ∀ x, (F.strand x).1 ≠ i} =
      Nat.card (Fin (code D hD).loops) := by
    rw [Nat.card_fin]
    exact F.isVia.2.2.2.2.symm
  obtain ⟨e⟩ := Finite.card_eq.1 hcard
  exact ⟨hD, (Equiv.sumCongr (.refl _) e).trans (cycleEquiv D hD), fun v => rfl,
    fun i => ⟨e i, rfl⟩⟩

end Published3.Links.SeifertCycles
