/-
Discs that an isometry carries to the common part of two knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CorrespondingDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Signs

/-!
# Discs over the common part of a knot and an image

If an isometry carries the discs of a chord to a part of space where the image of the knot agrees
with another knot, then the discs of this knot there are counted alike.

## Main results

* `KnotContact.KnotIsometry.wordTotal_eq`: the numbers of discs with corresponding words are equal.
-/

open ComplementaryLemmas (lineWord)

noncomputable section

namespace KnotContact.KnotIsometry

variable {K K₁ K' : SpaceKnot} (σ : KnotIsometry K K₁) {U : Set Space}
  {J : Phase → Phase →L[ℝ] Phase}

/-- Rigid discs are carried to rigid discs. -/
theorem isRigid_disc_iff (D : ConeDisc K J) : (σ.disc D).IsRigid ↔ D.IsRigid := by
  simp only [ConeDisc.IsRigid, disc, degree_chord]
  rfl

variable (h : AgreesOver U K₁ K') (h' : AgreesOver U K' K₁) {N N' : ℝ → Space}
  {hN : IsSeifertNormal K N} {hN' : IsSeifertNormal K' N'}
  {cap : ∀ c : ReebChord K, FramedCapping J c}
  {cap' : ∀ c : ReebChord K', FramedCapping (σ.carry J) c}
  (hcap : ∀ c (hc : (σ.chord c).IsOver U), (cap' ((σ.chord c).carry h hc)).toEndOperator =
    (cap c).toEndOperator.conj σ.coordinates σ.frameSigns)
  {path : ∀ c : ReebChord K, FramedPath K N c} {path' : ∀ c : ReebChord K', FramedPath K' N' c}
  {x : FreeAlgebra Coefficient (ReebChord K)} {x' : FreeAlgebra Coefficient (ReebChord K')}
  {w : List (ReebChord K)} {w' : List (ReebChord K')}
  (hw : List.Forall₂ (fun a b => ∃ ha, (σ.chord a).carry h ha = b) w w')
include h' hcap hw

/-- **Discs that an isometry carries to the common part of two knots** are counted alike. -/
theorem wordTotal_eq
    {counted : ConeDisc K J → Prop} {counted' : ConeDisc K' (σ.carry J) → Prop}
    (hU : ∀ D, counted D → (σ.disc D).IsOver U) (hU' : ∀ D, counted' D → D.IsOver U)
    (hcounted : ∀ D (hD : (σ.disc D).IsOver U), counted' ((σ.disc D).carry h hD) ↔ counted D)
    (hx : IsSumOverClasses counted ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN path m) lineWord x)
    (hx' : IsSumOverClasses counted' ConeDisc.IsSame
      (fun D s m => D.HasFramedSign cap' s ∧ D.HasFramedWeight hN' path' m) lineWord x') :
    wordTotal w x = wordTotal w' x' := by
  have hcap₁ (c₁ : ReebChord K₁) : ∃ C : FramedCapping (σ.carry J) c₁, ∀ c, σ.chord c = c₁ →
      C.toEndOperator = (cap c).toEndOperator.conj σ.coordinates σ.frameSigns := by
    obtain ⟨c, rfl⟩ := σ.bijective_chord.2 c₁
    obtain ⟨C, hC⟩ := σ.exists_framedCapping (cap c)
    exact ⟨C, fun d hd => σ.bijective_chord.1 hd ▸ hC⟩
  choose cap₁ hcap₁ using hcap₁
  refine wordTotal_eq_of_discs ⟨?_, fun a b b' ⟨_, e⟩ ⟨_, e'⟩ => e ▸ e'⟩ hw
    (fun D hD => (σ.disc D).carry h (hU D hD))
    (fun D hD => ⟨rfl, fun i => ⟨(hU D hD).negative i, rfl⟩⟩) (fun D hD v => ?_)
    (fun D hD E hE => ((σ.disc D).isSame_carry h _ _ _).trans σ.isSame_disc_iff)
    (fun D hD => (hcounted D _).2 hD) (fun E hE => ?_) hx hx'
  · rintro a b a' ⟨ha, e⟩ ⟨hb, e'⟩
    exact σ.bijective_chord.1 ((ReebChord.carry_inj h ha hb).1 (e.trans e'.symm))
  · refine ((σ.disc D).hasSign_carry h (hU D hD) (cap := cap₁) (fun c hc => ?_) v).trans
      (σ.hasSign_disc_iff (fun c => hcap₁ _ c rfl) D v)
    obtain ⟨c, rfl⟩ := σ.bijective_chord.2 c
    rw [hcap c hc, hcap₁ _ c rfl]
  · obtain ⟨D, hD⟩ := σ.surjective_disc (E.carry h' (hU' E hE))
    have hO : (σ.disc D).IsOver U := hD ▸ E.isOver_carry h' (hU' E hE)
    have key (D : ConeDisc K₁ (σ.carry J)) (hO : D.IsOver U) (e : D = E.carry h' (hU' E hE)) :
        D.carry h hO = E := by
      subst e
      rfl
    exact ⟨D, (hcounted D hO).1 (key _ hO hD ▸ hE), key _ hO hD⟩

/-- The rigid discs of one chord are counted alike. -/
theorem wordTotal_eq_of_positive {c : ReebChord K} (hc : (σ.chord c).IsOver U)
    (hU : ∀ D : ConeDisc K J, D.positive = c → D.IsRigid → (σ.disc D).IsOver U)
    (hU' : ∀ D : ConeDisc K' (σ.carry J), D.positive = (σ.chord c).carry h hc → D.IsRigid →
      D.IsOver U)
    (hx : IsSumOverClasses (fun D : ConeDisc K J => D.positive = c ∧ D.IsRigid)
      ConeDisc.IsSame (fun D s m => D.HasFramedSign cap s ∧ D.HasFramedWeight hN path m)
      lineWord x)
    (hx' : IsSumOverClasses (fun D : ConeDisc K' (σ.carry J) =>
        D.positive = (σ.chord c).carry h hc ∧ D.IsRigid)
      ConeDisc.IsSame (fun D s m => D.HasFramedSign cap' s ∧ D.HasFramedWeight hN' path' m)
      lineWord x') : wordTotal w x = wordTotal w' x' :=
  σ.wordTotal_eq h h' hcap hw (fun D hD => hU D hD.1 hD.2) (fun D hD => hU' D hD.1 hD.2)
    (fun D hD => and_congr ((ReebChord.carry_inj h hD.positive hc).trans σ.bijective_chord.1.eq_iff)
      (((σ.disc D).isRigid_carry h hD).trans (σ.isRigid_disc_iff D))) hx hx'

end KnotContact.KnotIsometry

end
