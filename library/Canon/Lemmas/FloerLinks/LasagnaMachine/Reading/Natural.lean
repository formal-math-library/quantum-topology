/-
The lasagna machine without quantum degrees: values of readings of diagrams
(Reading, Natural).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Congr
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.Value
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Reading.Natural

/-!
# Without quantum degrees: values of readings of diagrams

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Reading.Natural`,
whose other lemmas are used as they are.

## Main definitions and results

* `Reading.sphereValue_transfer`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {k : Type} [Field k] {A : SpaceTheory k}

namespace Reading

open Lasagna.GlTwo.Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}
  {T T' : SphereLink} {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {e : ι ≃ ι'}
  {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {D : Lasagna.Diagram L T} {D' : Lasagna.Diagram L' T'}

variable [LinearOrder ι] [LinearOrder ι'] (B : SphereTheory A) (Bp : BallProduct A)

/-- **The value of a reading is natural**: carried classes give the carried value, times the
Koszul sign of the renumbering of the inner spheres. -/
theorem sphereValue_transfer (Ψ : Reading P D') (h : Carries f e g g₀ D D') (p : P)
    (hi : ∀ i, RoundLink.IsImage (mirrorConj (g i)) (mirrorRound (L i)) (mirrorRound (L' (e i))))
    (h₀ : RoundLink.IsImage (mirrorConj g₀) (mirrorRound T) (mirrorRound T'))
    {h' : ι' → ℤ} {m : ℤ} (hm : ∑ j, h' j = m) (hm' : ∑ i, h' (e i) = m)
    (v : ∀ i, B.space (mirrorRound (L i)) (h' (e i)))
    (v' : ∀ j, B.space (mirrorRound (L' j)) (h' j))
    (hv : ∀ i, v' (e i) =
      B.transport (mirrorConj (g i)) (preserves_mirrorConj (h.preserves i)) _ _ (hi i) _ (v i)) :
    Reading.sphereValue Ψ B Bp p hm v' = (koszulSign e (fun i => (h' (e i), 0)) : ℤ) •
      B.transport (mirrorConj g₀) (preserves_mirrorConj h.outer_preserves) _ _ h₀ m
        (Reading.sphereValue (Ψ.transfer h) B Bp p hm' v) := by
  set Φ := Ψ.transfer h
  have hag := Ψ.agreeAt_transfer h p
  have hb : ∀ j, (p, Ψ.toConed.toCapped.height j p + Ψ.toConed.toCapped.cap j p / 2) ∈
      (Ψ.toConed.toCapped.sect j).dom := fun j => CappedSystem.SphereEnds.mid_mem j p
  have hτ := (CappedSystem.isLevel_reindex Ψ.toConed.toCapped e (J := ∅) (q := (p, 1))).2
    (Ψ.isLevel_empty p one_pos)
  -- the classes of the sections
  have hin : ∀ i, hag.sectMap A (CappedSystem.SphereEnds.mid_mem i p) (hb (e i)) (h' (e i))
      (Φ.ends.sectClass B (CappedSystem.SphereEnds.mid_mem i p) (h' (e i)) (v i)) =
        Ψ.ends.sectClass B (hb (e i)) (h' (e i)) (v' (e i)) := fun i => by
    have hq : (p, Φ.toConed.toCapped.height i p + Φ.toConed.toCapped.cap i p / 2) ∈
        (Φ.toConed.toCapped.sect i).dom := CappedSystem.SphereEnds.mid_mem i p
    set M := Ψ.toConed.toCapped.sectLink (hb (e i))
    set V := Ψ.ends.input (e i) _
    have hM := Ψ.ends.input_image' (e i) _ (hb (e i)) M
      (Ψ.toConed.toCapped.isLevelLink_sectLink (hb (e i)))
    have hN := Ψ.ends.input_image' (e i) _ (hb (e i)) _ (hag.isLevelLink_sect hq (hb (e i))
      (Φ.toConed.toCapped.isLevelLink_sectLink hq))
    refine (B.chart M _).symm.injective ((B.transport V
      (Ψ.ends.input_preserves' (e i) _ (hb (e i))) M.round _ hM _).injective ?_)
    refine (B.transport_relabel _ _ _ _ hN hM _ _).trans ?_
    have key : ∀ z, ((Φ.ends.input i (p, Φ.toConed.toCapped.height i p +
        Φ.toConed.toCapped.cap i p / 2)).trans (mirrorConj (g i))) z = V z := fun z => by
      show mirrorConj (g i) (Φ.inputView i _ z) = Ψ.inputView (e i) _ z
      rw [Φ.inputView_eq hq.1, Ψ.inputView_eq (hb (e i)).1]
      simp [Φ, sectionView, transfer, (g i).apply_symm_apply]
      rfl
    have hgg := (Φ.ends.input_preserves' i _ hq).diffeomorph_trans
      (preserves_mirrorConj (h.preserves i))
    have hII := (Φ.ends.input_image' i _ hq _ (Φ.toConed.toCapped.isLevelLink_sectLink hq)).comp
      (hi i)
    rw [← B.transport_congr key (hg := hgg) (hi := hII) _ _,
      B.transport_trans' _ _ (Φ.ends.input_preserves' i _ hq)
        (preserves_mirrorConj (h.preserves i)) hgg _ _ _
        (Φ.ends.input_image' i _ hq _ (Φ.toConed.toCapped.isLevelLink_sectLink hq)) (hi i) hII]
    simp [CappedSystem.SphereEnds.sectClass, hv i, V, M]
  -- the classes of the top
  have hout : ∀ y, Ψ.ends.topClass B p m
      (hag.linkMap A (Φ.isLevel_empty p one_pos) hτ m y) =
        B.transport (mirrorConj g₀) (preserves_mirrorConj h.outer_preserves) _ _ h₀ m
          (Φ.ends.topClass B p m y) := fun y => by
    set M := Ψ.toConed.toCapped.link (Ψ.ends.isLevel' p)
    have hN := Ψ.ends.output_image' p _ (hag.isLevelLink (Φ.isLevel_empty p one_pos) hτ
      (Φ.toConed.toCapped.isLevelLink_link (Φ.isLevel_empty p one_pos)))
    refine (B.transport_relabel _ (Ψ.ends.output_preserves' p) _ _ hN _ _ _).trans ?_
    have key : ∀ z, (Φ.ends.output p).trans (mirrorConj g₀) z = Ψ.ends.output p z := fun z => by
      show mirrorConj g₀ (mirrorConj (Φ.output p) z) = mirrorConj (Ψ.output p) z
      simp [Φ, transfer]
    have hgg := (Φ.ends.output_preserves' p).diffeomorph_trans
      (preserves_mirrorConj h.outer_preserves)
    have hII := (Φ.ends.output_image' p _
      (Φ.toConed.toCapped.isLevelLink_link (Φ.ends.isLevel' p))).comp h₀
    rw [← B.transport_congr key (hg := hgg) (hi := hII) _ _,
      B.transport_trans' _ _ (Φ.ends.output_preserves' p)
        (preserves_mirrorConj h.outer_preserves) hgg _ _ _
        (Φ.ends.output_image' p _
          (Φ.toConed.toCapped.isLevelLink_link (Φ.ends.isLevel' p))) h₀ hII]
    rfl
  show Ψ.ends.topClass B p m (CappedSystem.value Ψ.toConed.toCapped Bp hb (Ψ.ends.isLevel' p)
      orderRank hm
    fun j => Ψ.ends.sectClass B (hb j) (h' j) (v' j)) = _
  have hr := CappedSystem.value_reindex Ψ.toConed.toCapped e Bp (fun i => (h' (e i), 0))
    (fun _ => rfl) hτ (Ψ.ends.isLevel' p) hb hm' hm
    fun j => Ψ.ends.sectClass B (hb j) (h' j) (v' j)
  have hc := CappedSystem.AgreeAt.value_congr hag Bp (fun i => CappedSystem.SphereEnds.mid_mem i p)
    (fun i => hb (e i)) (Φ.isLevel_empty p one_pos) hτ orderRank_injective hm'
    fun i => Φ.ends.sectClass B (CappedSystem.SphereEnds.mid_mem i p) (h' (e i)) (v i)
  simp only [hin] at hc
  have hA := ((hout _).symm.trans (congrArg (Ψ.ends.topClass B p m) (hc.symm.trans hr))).trans
    (map_zsmul _ _ _)
  have hs := congrArg ((koszulSign e fun i => (h' (e i), 0) : ℤ) • ·) hA
  simp only [smul_smul, koszulSign_mul_self, one_smul] at hs
  exact hs.symm

end Reading

end FloerLinks.LasagnaMachine

end
