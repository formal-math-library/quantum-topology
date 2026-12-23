/-
Values of readings moved along diffeomorphisms of diagrams.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Congr
import Canon.Lemmas.Lasagna.GlTwo.Reading.Transfer
import Canon.Lemmas.Lasagna.GlTwo.Reading.Value

/-!
# Naturality of the values of readings

A reading of a carried diagram gives one of the first diagram with the same coned surface, its
cone points renumbered.  Its value is that of the first reading up to the Koszul sign of the
renumbering, seen through the conjugates of the diffeomorphisms of the spheres.

## Main results

* `SphereTheory.transport_relabel`: the classes in the sphere do not see parametrisations.
* `Reading.agreeAt_transfer`: the capped systems agree.
* `Reading.sphereValue_transfer`: the value is natural.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {k : Type} [Field k] {A : SpaceTheory k}

/-- One diffeomorphism gives one class for all parametrisations of a level link. -/
theorem SphereTheory.transport_relabel (B : SphereTheory A) {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {W : LevelFamily Q} {q : Q} (hq : W.IsRegular q)
    {g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {L M : SpaceLink} (hL : W.IsLevelLink q L) (hM : W.IsLevelLink q M) {K : RoundLink}
    (iL : RoundLink.IsImage g L.round K) (iM : RoundLink.IsImage g M.round K) (n : ℤ)
    (y : A.space L n) :
    B.transport g hg M.round K iM n ((B.chart M n).symm (A.relabel hq hL hM n y)) =
      B.transport g hg L.round K iL n ((B.chart L n).symm y) :=
  B.transport_pathMap hq.isTransversal_const (φ := fun _ => g)
    (g.symm.contMDiff.comp contMDiff_snd) (K := K) (fun _ => ⟨L, hL, iL⟩) hL hM rfl rfl hg hg iL iM
    n y

namespace Reading

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι ι' : Type} [Fintype ι] [Fintype ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}
  {T T' : SphereLink} {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {e : ι ≃ ι'}
  {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {D : Lasagna.Diagram L T} {D' : Lasagna.Diagram L' T'}

/-- **The capped system of a transferred reading is that of the reading, renumbered.** -/
theorem agreeAt_transfer [DecidableEq ι] [DecidableEq ι'] (Ψ : Reading P D')
    (h : Carries f e g g₀ D D') (p : P) :
    (Ψ.transfer h).toConed.toCapped.AgreeAt (Ψ.toConed.toCapped.reindex e) p p := by
  refine CappedSystem.AgreeAt.of_agreeOn (X := (Ψ.transfer h).toConed.toCapped)
    (Y := Ψ.toConed.toCapped.reindex e) (fun _ _ => rfl) (fun _ _ => rfl) (fun J => ?_)
    (fun i => ?_) p
  · refine LevelFamily.AgreeOn.symm ⟨(LevelFamily.isOpen_dom' _).inter (LevelFamily.isOpen_dom' _),
      ⟨inter_subset_right, inter_subset_left⟩, fun q _ x => ?_, ?_⟩
    · show (_ ∈ Ψ.toConed.carrier ∧ ∀ j ∈ J.map e.toEmbedding, _) ↔
        (_ ∈ (Ψ.transfer h).toConed.carrier ∧ _)
      rw [Ψ.toConed_transfer_carrier h, Finset.forall_mem_map]
      exact Iff.rfl
    · rintro _ k _ k' ⟨U, hk, rfl⟩ ⟨U', hk', rfl⟩ q hq - hU hU' a b ha hb
      exact Ψ.pairDet_transfer_pos h hk hk' (Ψ.toConed_transfer_carrier h ▸ hq.1) hU.1.1
        hU'.1.1 ha hb
  · refine LevelFamily.AgreeOn.symm ⟨(LevelFamily.isOpen_dom' _).inter (LevelFamily.isOpen_dom' _),
      ⟨inter_subset_right, inter_subset_left⟩, fun q _ x => ?_, ?_⟩
    · show (_ ∈ Ψ.toConed.carrier ∧ _) ↔ (_ ∈ (Ψ.transfer h).toConed.carrier ∧ _)
      rw [Ψ.toConed_transfer_carrier h]
      exact Iff.rfl
    · rintro _ k _ k' ⟨U, hk, rfl⟩ ⟨U', hk', rfl⟩ q hq - hU hU' a b ha hb
      exact Ψ.pairDet_transfer_pos h hk hk' (Ψ.toConed_transfer_carrier h ▸ hq.1) hU.1.1
        hU'.1.1 ha hb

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
    Ψ.sphereValue B Bp p hm v' = (koszulSign e (fun i => (h' (e i), 0)) : ℤ) •
      B.transport (mirrorConj g₀) (preserves_mirrorConj h.outer_preserves) _ _ h₀ m
        ((Ψ.transfer h).sphereValue B Bp p hm' v) := by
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
  show Ψ.ends.topClass B p m (Ψ.toConed.toCapped.value Bp hb (Ψ.ends.isLevel' p) orderRank hm
    fun j => Ψ.ends.sectClass B (hb j) (h' j) (v' j)) = _
  have hr := CappedSystem.value_reindex Ψ.toConed.toCapped e Bp (fun i => (h' (e i), 0))
    (fun _ => rfl) hτ (Ψ.ends.isLevel' p) hb hm' hm
    fun j => Ψ.ends.sectClass B (hb j) (h' j) (v' j)
  have hc := hag.value_congr Bp (fun i => CappedSystem.SphereEnds.mid_mem i p)
    (fun i => hb (e i)) (Φ.isLevel_empty p one_pos) hτ orderRank_injective hm'
    fun i => Φ.ends.sectClass B (CappedSystem.SphereEnds.mid_mem i p) (h' (e i)) (v i)
  simp only [hin] at hc
  have hA := ((hout _).symm.trans (congrArg (Ψ.ends.topClass B p m) (hc.symm.trans hr))).trans
    (map_zsmul _ _ _)
  have hs := congrArg ((koszulSign e fun i => (h' (e i), 0) : ℤ) • ·) hA
  simp only [smul_smul, koszulSign_mul_self, one_smul] at hs
  exact hs.symm

end Reading

end Lasagna.GlTwo

end
