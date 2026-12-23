/-
The Kirby tangles in the cube which show elementary diagrams.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnClass
import Canon.Lemmas.Kirby.EmbeddedTangle.PlainClass
import Canon.Lemmas.Kirby.EmbeddedTangle.Shown

/-!
# The classes of elementary diagrams

A Kirby tangle in the cube that shows the picture of an elementary diagram is in the class of this
diagram.

## Main results

* `Kirby.CubeTangle.Shows.hasClass_of_isPiece`: elementary diagrams without dotted unknots.
* `Kirby.CubeTangle.exists_shows_ring`: a dotted unknot round vertical strands.
* `Kirby.CubeTangle.HasClass.of_simpleCrossings`: the crossing of two bundles of strands is composed
  of crossings of two strands.
-/

open Function Metric Set TangleB StatementNotions
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open scoped ContDiff

noncomputable section

variable {a c m p q : ℕ}

namespace StatementNotions

/-- Spanning disks may be parametrised in the opposite direction. -/
theorem AreSpanningDisks.comp {T : TangleB a c} {Δ : Fin m → ℂ → ℝ × ℝ × ℝ}
    (h : AreSpanningDisks T Δ) (φ : ℂ ≃ₗᵢ[ℝ] ℂ) : AreSpanningDisks T fun i => Δ i ∘ φ := by
  have hφ {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : φ w ∈ closedBall (0 : ℂ) 1 := by simpa using hw
  have hd (i : Fin m) (w : ℂ) :
      fderiv ℝ (Δ i ∘ φ) w = (fderiv ℝ (Δ i) (φ w)).comp (φ : ℂ →L[ℝ] ℂ) :=
    φ.toContinuousLinearEquiv.comp_right_fderiv
  refine ⟨fun i => (h.1 i).comp φ.contDiff, fun i j w hw w' hw' e => ?_, fun i w hw => ?_,
    fun i w hw v hv => ?_⟩
  · exact (h.2.1 i j _ (hφ hw) _ (hφ hw') e).imp_right fun h => φ.injective h
  · rw [hd]
    exact ⟨(h.2.2.1 i _ (hφ hw)).1.comp φ.injective, (h.2.2.1 i _ (hφ hw)).2⟩
  · obtain ⟨h1, h2⟩ := h.2.2.2 i _ (hφ hw) v hv
    rw [hd]
    exact ⟨by simpa using h1, fun ⟨u, e⟩ => h2 ⟨φ u, e⟩⟩

/-- The undotted parts of isotopic Kirby tangles are isotopic. -/
theorem KirbyTangle.FreeEndIsotopic.toFramedTangleB {K K' : KirbyTangle a c m}
    (h : K.FreeEndIsotopic K') : K.toFramedTangleB.FreeEndIsotopic K'.toFramedTangleB := by
  obtain ⟨K₁, T, hK, hT, h0, h1⟩ := h
  obtain ⟨f, g, hf, hg, hf0, hg0, hr⟩ := hK.exists_isReparam
  exact ⟨_, FramedTangleB.isRescaling_rescale _ hf hg hf0 hg0, _, hT.1, hr.1.trans h0.1, h1.1⟩

end StatementNotions

namespace Kirby

theorem KirbyDiagram.isUndotted_of_numDots_eq_zero {D : KirbyDiagram p q} (h : numDots D = 0) :
    D.IsUndotted := by
  induction D with
  | id a => exact isUndotted_id a
  | comp f g hf hg => exact (hf (Nat.add_eq_zero_iff.1 h).1).comp (hg (Nat.add_eq_zero_iff.1 h).2)
  | tensor f g hf hg =>
    exact (hf (Nat.add_eq_zero_iff.1 h).1).tensor (hg (Nat.add_eq_zero_iff.1 h).2)
  | crossing a b => exact ⟨.braid a b, rfl⟩
  | crossingInv a b => exact ⟨.braidInv a b, rfl⟩
  | cup => exact isUndotted_cup
  | cap => exact isUndotted_cap
  | ring n => exact absurd h one_ne_zero

namespace CubeTangle

variable {X Y : Finset ℝ} {L : CubeTangle X Y}

/-- **The crossing of two bundles of strands** has the class of the composite of crossings of two
strands. -/
theorem HasClass.of_simpleCrossings {o : Bool} (h : HasClass (simpleCrossings o p q) L) :
    HasClass (KirbyDiagram.bundleCrossing o p q) L :=
  have hp := List.length_replicate (n := p) (a := true)
  have hq := List.length_replicate (n := q) (a := true)
  h.of_undot_eq (KirbyDiagram.isUndotted_of_numDots_eq_zero (numDots_simpleCrossings o p q))
    (KirbyDiagram.isUndotted_bundleCrossing o p q)
      ((drawsClass_undot (drawsClass_simpleCrossings o hp hq)).eq
        (drawsClass_undot (drawsClass_bundleCrossing o hp hq)))

namespace Shows

/-- **Elementary diagrams without dotted unknots.** -/
theorem hasClass_of_isPiece {K : KirbyTangle a c 0} (h : L.Shows K) {D : KirbyDiagram p q}
    (hD : IsPiece D K) : HasClass D L := by
  obtain ⟨M, hK, hw, hh, hc, hd⟩ := h
  obtain ⟨h₀, -, -, v, w, F, hF, hF'⟩ := hD
  refine IsPlain.hasClass ⟨hd.symm.trans (range_eq_empty _), ?_⟩
    (KirbyDiagram.isUndotted_of_numDots_eq_zero h₀)
  exact (((drawsClass_undot hF).draws hF').of_freeEndIsotopic hK.toFramedTangleB).of_carrier_eq
    M.isBlackboard L.toKirbyTangle.isBlackboard (hw.trans L.width_eq.symm)
      (hh.trans L.height_eq.symm) hc

/-- The disks may be parametrised in the opposite direction. -/
theorem of_disk_comp {K K' : KirbyTangle a c m} (h : L.Shows K) (φ : ℂ ≃ₗᵢ[ℝ] ℂ)
    (hT : K'.toFramedTangleB = K.toFramedTangleB) (hd : ∀ i, K'.disk i = K.disk i ∘ φ) :
    L.Shows K' := by
  obtain ⟨M, ⟨K₁, T, ⟨f, g, hf, hfg⟩, hs, h0, h1⟩, hw, hh, hc, hL⟩ := h
  let C (K : KirbyTangle a c m) : KirbyTangle a c m :=
    .ofDisks K.toFramedTangleB (fun i => K.disk i ∘ φ) K.isBlackboard (K.areSpanningDisks.comp φ)
  have hC {K K' : KirbyTangle a c m} (h : K.IsReparam K') : (C K).IsReparam (C K') :=
    ⟨h.1, (range_comp (· ∘ φ) K.disk).trans
      ((congrArg _ h.2).trans (range_comp (· ∘ φ) K'.disk).symm)⟩
  refine ⟨C M, ⟨C K₁, fun s => C (T s), ⟨f, g, by rwa [hT], fun i w => ?_⟩, ⟨hs.1, fun i => ?_⟩,
    hC h0, hC h1⟩, hw, hh, hc, Eq.trans (congrArg range (funext fun i => ?_)) hL⟩
  · rw [hd]
    exact hfg i (φ w)
  · exact (hs.2 i).comp (contDiff_fst.prodMk (φ.contDiff.comp contDiff_snd))
  · change (M.disk i ∘ φ) '' closedBall 0 1 = _
    rw [image_comp, φ.image_closedBall, map_zero]

end Shows

/-- **The dotted unknot round vertical strands** is shown by a Kirby tangle in its class. -/
theorem exists_shows_ring (v : List Bool) (s : Bool) : ∃ (X Y : Finset ℝ) (L : CubeTangle X Y),
    L.Shows (KirbyTangle.ring v s) ∧ HasClass (KirbyDiagram.ring v.length) L := by
  obtain ⟨M, X, K, hw, hh, h₁, h₂, hv, x, r, z, hM, hb, -, hK, hr, hi⟩ :=
    exists_isPlanarIsotopic_ring v
  have h : (⟨M, hw, hh, h₁, h₂, hv⟩ : CubeTangle X X).Shows (KirbyTangle.ring v true) :=
    ⟨M, .of_isPlanarIsotopic hM, hw, hh, rfl, rfl⟩
  refine ⟨X, X, _, ?_, (hasClass_ring hK hr (by rw [← h₁, M.card_source, hb])).of_twoEquivalent
    hi.twoEquivalent⟩
  cases s
  exacts [h.of_disk_comp Complex.conjLIE rfl fun _ => rfl, h]

end CubeTangle

end Kirby

end
