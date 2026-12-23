/-
Moves of one arc of a tangle are isotopies which keep the other components.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.MoveArc
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Published2.SurfaceTangle

/-!
# Moves of one arc

`Skein.MarkedBridge.IsArcMove α i Φ` says that the framed arcs `Φ (u, ·)` with `u` in `[0, 1]` move
the arc `i` of a stated tangle `α`.  It is a special case of the official
`Published2.SurfaceTangle.IsotopyStep`, a smooth isotopy of tangles: the case where all components
but the arc `i` stay where they are.  All marked points are supposed to lie on the boundary.

## Main definitions and results

* `Published2.Links.StatedTangle.IsArcReplacement α i γ β`: the stated tangle `β` is `α` with the
  framed arc `γ` in the place of the arc `i`.
* `Published2.Links.StatedTangle.isArcMove_iff`: the moves of the arc `i` are the smooth families
  of framed arcs which start at this arc and can take its place in the tangle at every time.
* `Published2.Links.StatedTangle.isotopyStep_of_isArcMove`: a move of one arc is a smooth isotopy
  of the bands along the tangle.
-/

noncomputable section

open Set Canon Canon.Skein Skein Skein.MarkedBridge
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {S : Canon.MarkedSurface}

/-- The stated tangle `β` is `α` with the framed arc `γ` in the place of the arc `i`: it has the
loops, the other arcs and the states of `α`. -/
def IsArcReplacement (α : Canon.Skein.StatedTangle S.punctured) (i : Fin α.numArcs)
    (γ : ℝ → FramedPoint S.carrier) (β : Canon.Skein.StatedTangle S.punctured) : Prop :=
  ∃ (arc : Fin α.numArcs → ℝ → FramedPoint S.punctured) (h : IsTangleBand α.loop arc),
    β = ⟨⟨α.numLoops, α.numArcs, α.loop, arc, h⟩, α.state⟩ ∧ (∀ j, j ≠ i → arc j = α.arc j) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, inclPoint (arc i t) = γ t

variable {α β : Canon.Skein.StatedTangle S.punctured} {i : Fin α.numArcs}
  {Φ : ℝ × ℝ → FramedPoint S.carrier}

/-- The ends of a moved arc stay on their boundary edges. -/
theorem end_mem_of_isArcReplacement
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ Φ (Icc 0 1 ×ˢ Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = inclPoint (α.arc i t))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∃ β, IsArcReplacement α i (fun t => Φ (u, t)) β) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (b : Bool) : (Φ (u, endTime b)).proj.1 ∈
      connectedComponentIn (S.boundary \ (S.marked : Set S.carrier))
        ((α.endPoint (i, b)).proj.1 : S.carrier) := by
  have hb := endTime_mem_Icc b
  have hc : ContinuousOn (fun u => (Φ (u, endTime b)).proj.1) (Icc 0 1) :=
    (continuous_fst.comp (Bundle.contMDiff_proj (n := ∞) (IB := thickeningModel)
      (TangentSpace thickeningModel : S.carrier × ℝ → Type _)).continuous).comp_continuousOn
        (hΦ.continuousOn.comp (by fun_prop) fun u hu => ⟨hu, hb⟩)
  refine (isPreconnected_Icc.image _ hc).subset_connectedComponentIn
    ⟨0, left_mem_Icc.2 zero_le_one, congrArg (fun p => p.proj.1) (h0 _ hb)⟩ ?_ ⟨u, hu, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨-, arc, ht, -, -, hi⟩ := h v hv
  have e : ((arc i (endTime b)).proj.1 : S.carrier) = (Φ (v, endTime b)).proj.1 :=
    congrArg (fun p => p.proj.1) (hi _ hb)
  show (Φ (v, endTime b)).proj.1 ∈ _
  exact e ▸ ⟨(𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (ht.end_boundary i b),
    (arc i (endTime b)).proj.1.2⟩

/-- **The moves of the arc `i` of a tangle** are the smooth families of framed arcs which start at
this arc and can take its place in the tangle at every time. -/
theorem isArcMove_iff (hb : S.BoundaryMarked) : IsArcMove α i Φ ↔
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ Φ (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = inclPoint (α.arc i t)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ β, IsArcReplacement α i (fun t => Φ (u, t)) β := by
  constructor
  · refine fun h => ⟨h.smooth, h.start, fun u hu => ⟨_, _, h.isTangleBand hb hu, rfl,
      fun j hj => funext fun t => if_neg hj, fun t ht => ?_⟩⟩
    rw [if_pos rfl]
    exact h.inclPoint_lifted hb hu ht
  rintro ⟨hΦ, h0, h⟩
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ b, _ := fun u hu b =>
    end_mem_of_isArcReplacement hΦ h0 h hu b
  have hvel : ∀ u ∈ Icc (0 : ℝ) 1, ∀ arc : ℝ → FramedPoint S.punctured,
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ arc (Icc 0 1) →
      (∀ t ∈ Icc (0 : ℝ) 1, inclPoint (arc t) = Φ (u, t)) → ∀ t ∈ Icc (0 : ℝ) 1,
        arcVelocity (fun t => (Φ (u, t)).proj) t = arcVelocity (fun t => (arc t).proj) t := by
    intro u hu arc hs hi t ht
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, (Φ (u, t)).proj = inclMap S.punctured (arc t).proj :=
      fun t ht => congrArg Bundle.TotalSpace.proj (hi t ht).symm
    have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) thickeningModel (fun t => (arc t).proj)
        (Icc 0 1) t :=
      (((Bundle.contMDiff_proj (IB := thickeningModel)
        (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp_contMDiffOn hs) t
          ht).mdifferentiableWithinAt (by simp)
    rw [← arcVelocity_inclMap ht hd]
    simp only [arcVelocity]
    rw [mfderivWithin_congr (fun s hs => hp s hs) (hp t ht)]
    rfl
  have hinj {x y : S.punctured × ℝ} (e : inclMap S.punctured x = inclMap S.punctured y) : x = y :=
    Prod.ext (Subtype.ext (congrArg (fun z => z.1) e)) (congrArg (fun z => z.2) e)
  have key : ∀ u ∈ Icc (0 : ℝ) 1, ∃ arc, IsTangleBand α.loop arc ∧
      (∀ j, j ≠ i → arc j = α.arc j) ∧ ∀ t ∈ Icc (0 : ℝ) 1, inclPoint (arc i t) = Φ (u, t) :=
    fun u hu => by
      obtain ⟨-, arc, hT, -, h⟩ := h u hu
      exact ⟨arc, hT, h⟩
  refine ⟨hΦ, h0, fun u hu s hs t ht e => ?_, fun u hu t ht e => ?_, fun u hu t ht => ?_, hend,
    fun u hu b q hq hc e => ?_, fun u hu b => ?_, fun u hu t ht => ?_, fun u hu b => ?_⟩ <;>
    obtain ⟨arc, hT, hne, hi⟩ := key u hu <;>
    have hp : ∀ t ∈ Icc (0 : ℝ) 1, inclMap S.punctured (arc i t).proj = (Φ (u, t)).proj :=
      fun t ht => congrArg Bundle.TotalSpace.proj (hi t ht)
  · exact (hT.injective i i s hs t ht (hinj ((hp s hs).trans (e.trans (hp t ht).symm)))).2
  · rw [← hp t ht] at e
    rcases e with (e | e) | e
    · obtain ⟨j, s, e⟩ := mem_iUnion.1 e
      exact hT.disjoint j i s t ht (hinj e)
    · obtain ⟨j, hj, s, hs, e⟩ := mem_iUnion₂.1 e
      exact hj (hT.injective j i s hs t ht (hinj (hne j hj ▸ e))).1
    · exact e.2 (hT.arc_height i t ht)
  · rw [← hp t (Ioo_subset_Icc_self ht)]
    exact (𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (hT.arc_interior i t ht)
  · have hfst (b) : ((arc i (endTime b)).proj.1 : S.carrier) = (Φ (u, endTime b)).proj.1 :=
      congrArg Prod.fst (hp _ (endTime_mem_Icc b))
    have hsnd (b) : (arc i (endTime b)).height = (Φ (u, endTime b)).proj.2 :=
      congrArg Prod.snd (hp _ (endTime_mem_Icc b))
    refine hT.heights_ne (i, b) q hq.symm (sameBoundaryEdge_of_mem_connectedComponentIn ?_) ?_
    · show _ ∈ connectedComponentIn _ ((arc i (endTime b)).proj.1 : S.carrier)
      rw [hfst, ← connectedComponentIn_eq (hend u hu b)]
      obtain ⟨j, d⟩ := q
      by_cases hj : j = i
      · subst hj
        rw [hfst, connectedComponentIn_eq hc]
        exact hend u hu d
      · rwa [hne j hj]
    · refine (hsnd b).trans (e.trans ?_)
      obtain ⟨j, d⟩ := q
      by_cases hj : j = i
      · subst hj
        exact (if_pos rfl).trans (hsnd d).symm
      · rw [movedHeight, if_neg hj, hne j hj]
        rfl
  · rw [hvel u hu _ (hT.smooth i) hi _ (endTime_mem_Icc b)]
    exact hT.transverse i b
  · rw [hvel u hu _ (hT.smooth i) hi t ht, ← hi t ht]
    exact hT.independent i t ht
  · rw [← hi _ (endTime_mem_Icc b)]
    exact hT.vertical i b

/-- A move of one arc is an isotopy to the tangle with the last arc of the family. -/
theorem isIsotopic_of_isArcMove (hb : S.BoundaryMarked) (h : IsArcMove α i Φ)
    (hβ : IsArcReplacement α i (fun t => Φ (1, t)) β) : α.IsIsotopic β := by
  obtain ⟨arc, hT, rfl, hne, hi⟩ := hβ
  obtain ⟨arc', hT', h', -, hne', hi'⟩ := h.exists_isIsotopic hb
  refine h'.trans _ _ _ (isIsotopic_of_turn _ _ (.refl _) (fun _ => false) (.refl _)
    (fun _ => false) (fun _ _ => rfl) (fun j t ht => ?_) fun _ b => by cases b <;> rfl)
  by_cases hj : j = i
  · subst hj
    exact injective_inclPoint ((hi' t ht).trans (hi t ht).symm)
  · exact congrFun ((hne' j hj).trans (hne j hj).symm) t

/-- **A move of one arc of a tangle is a smooth isotopy of tangles**: it leads from the bands along
the tangle to the bands along the tangle with the last arc of the family. -/
theorem isotopyStep_of_isArcMove (hb : S.BoundaryMarked) (h : IsArcMove α i Φ)
    (hβ : IsArcReplacement α i (fun t => Φ (1, t)) β) {T T' : SurfaceTangle (𝓡∂ 2) S.punctured ℤˣ}
    (hT : IsBandsOf α T) (hT' : IsBandsOf β T') : SurfaceTangle.IsotopyStep T T' :=
  hT.isotopicB S.puncturedOrientation hT' (isIsotopic_of_isArcMove hb h hβ)

end Published2.Links.StatedTangle
