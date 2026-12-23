/-
Rigid discs of a kind, turned about, with the signs of the discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TurnedKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedSigns

/-!
# The signs of turned discs of a kind

The rigid discs from chords to the point to chords to the point, turned about, are signed marked
discs.  Their signs are those of the discs, up to a sign that depends on the degree of the first
chord alone.

## Main results

* `KnotContact.CountData.IsGenericProduct.exists_isSigned_turned`,
  `KnotContact.Cobordism.IsGenericProduct.exists_isSigned_turned`
-/

open Set

noncomputable section

namespace KnotContact

open Compactness Gluing
open LinkCoordinates (turnedPoint)

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type}
  {𝒯 : Set Target} {T : Target} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord}
  {κ : ℤ →+ ℤ} {flip : ι → ι} {N : Phase → Phase} {x : LinkChord K p → ι} {k : ℕ} {σ : ℤˣ}

/-- **The rigid discs of a link, turned about**, have the signs of the discs, up to a sign that
depends on the degree of the first chord. -/
theorem CountData.IsGenericProduct.exists_isSigned_turned {J : Phase → Phase →L[ℝ] Phase}
    {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}
    (h : M.IsGenericProduct cocap J) (hs : IsSetting 𝒯 (conormalCone K ∪ fibreCone p) R V)
    (hr : (M.kind J).IsRealised id T (conormalCone K ∪ fibreCone p) R V F κ x x)
    (hf : IsFlip V F flip) (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) (hT : T ∈ 𝒯)
    (hTJ : EqOn T.acs J punctured) {d : (M.kind J).Disc} (hd : (M.kind J).IsRigid d)
    (hσ : (M.kind J).HasSign d σ) (hk : k + 1 = (M.kind J).arity d)
    (h₀ : ((M.kind J).chord d (Fin.cast hk 0)).IsFromKnot) (h₁ : ((M.kind J).top d).IsFromKnot) :
    ∃ E : MarkedDisc (k + 1) 3,
      (M.kind J).IsMarkedTurned 𝒯 T (conormalCone K ∪ fibreCone p) R V flip N x x d hk E ∧
        E.IsSigned (linkTarget K p J) ((M.chord ((M.kind J).chord d (Fin.cast hk 0))).radial J)
          (cocap ((M.kind J).chord d (Fin.cast hk 0)))
          (Fin.snoc (α := fun _ => EndOperator)
            (fun i : Fin k => M.cap ((M.kind J).chord d (Fin.cast hk i.succ)))
              (cocap ((M.kind J).top d)))
                (-(-1) ^ ((M.kind J).chord d (Fin.cast hk 0)).degree * σ) := by
  have hco {c : LinkChord K p} (hc : c.IsFromKnot) : IsCocapping J (M.chord c) (cocap c) ∧
      AreCoherent J (M.chord c) (M.cap c) (cocap c) := (h.chord_eq c).symm ▸ h.isCocapping c hc
  have he : ((M.kind J).chord d (Fin.cast hk 0)).degree =
      (M.chord ((M.kind J).chord d (Fin.cast hk 0))).degree := by rw [h.chord_eq]
  rw [he]
  refine h.exists_isMarkedTurned hs hr hf hN hT hTJ hd hk (hco h₀).1 (hco h₁).1 ?_
  have hreg := h.isRegular d
  obtain ⟨D₀, ⟨a, c⟩, ha, hc⟩ := d
  dsimp only at ha hc
  have hu := D₀.isDisc
  rw [ha] at hu
  simp only [hc] at hu
  have hdeg : (M.chord a).degree = ∑ i, (M.chord (c i)).degree + 1 := hd
  obtain ⟨r, pt, hpt, pos, u, top, ch, h0, h1, h2, h3, h4, h5, h6, h7⟩ := D₀
  change k + 1 = r at hk
  subst hk
  have key := hu.hasSign_turn h.isAdmissible h.hasMorseLinkChords (ha ▸ hreg) hdeg
    (h.isCapping a) (fun i => h.isCapping (c i)) (hco h₁).1 (hco h₀).1 (hco h₁).2 (hco h₀).2
      (σ := σ) (ha ▸ hσ)
  exact key

/-- **The rigid discs of a cobordism, turned about**, have the signs of the discs. -/
theorem Cobordism.IsGenericProduct.exists_isSigned_turned {J : Phase → Phase →L[ℝ] Phase}
    {K₁ : SpaceKnot} {p₁ : Space} {J₁ : Phase → Phase →L[ℝ] Phase} {B : Cobordism K p J K₁ p₁ J₁}
    {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)} {M₀ : CountData K p (LinkChord K p)}
    {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
    {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K p → EndOperator}
    {x₁ : LinkChord K₁ p₁ → ι}
    (h : B.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)
    (hs : IsSetting 𝒯 (conormalCone K ∪ fibreCone p) R V)
    (hr : (B.countKind M₁ M₀ τ).IsRealised id T (conormalCone K ∪ fibreCone p) R V F κ x₁ x)
    (hf : IsFlip V F flip) (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) (hT : T ∈ 𝒯)
    (hTB : EqOn T.acs B.acs punctured) {d : (B.countKind M₁ M₀ τ).Disc}
    (hd : (B.countKind M₁ M₀ τ).IsRigid d) (hσ : (B.countKind M₁ M₀ τ).HasSign d σ)
    (hk : k + 1 = (B.countKind M₁ M₀ τ).arity d)
    (h₀ : ((B.countKind M₁ M₀ τ).chord d (Fin.cast hk 0)).IsFromKnot)
    (h₁ : ((B.countKind M₁ M₀ τ).top d).IsFromKnot) :
    ∃ E : MarkedDisc (k + 1) 2, (B.countKind M₁ M₀ τ).IsMarkedTurned 𝒯 T
      (conormalCone K ∪ fibreCone p) R V flip N x₁ x d hk E ∧
        E.IsSigned B.target ((M₀.chord ((B.countKind M₁ M₀ τ).chord d (Fin.cast hk 0))).radial J)
          (cocap₀ ((B.countKind M₁ M₀ τ).chord d (Fin.cast hk 0)))
          (Fin.snoc (α := fun _ => EndOperator)
            (fun i : Fin k => M₀.cap ((B.countKind M₁ M₀ τ).chord d (Fin.cast hk i.succ)))
              (cocap₁ ((B.countKind M₁ M₀ τ).top d))) (-σ) := by
  have hco₀ {c : LinkChord K p} (hc : c.IsFromKnot) : IsCocapping J (M₀.chord c) (cocap₀ c) ∧
      AreCoherent J (M₀.chord c) (M₀.cap c) (cocap₀ c) :=
    (h.lower_product.chord_eq c).symm ▸ h.lower_product.isCocapping c hc
  have hco₁ {c : LinkChord K₁ p₁} (hc : c.IsFromKnot) : IsCocapping J₁ (M₁.chord c) (cocap₁ c) ∧
      AreCoherent J₁ (M₁.chord c) (M₁.cap c) (cocap₁ c) :=
    (h.upper_product.chord_eq c).symm ▸ h.upper_product.isCocapping c hc
  refine h.exists_isMarkedTurned hs hr hf hN hT hTB hd hk (hco₀ h₀).1 (hco₁ h₁).1 ?_
  have hreg := h.isRegular d
  obtain ⟨D₀, ⟨a, c⟩, ha, hc⟩ := d
  dsimp only at ha hc
  have hu := D₀.isDisc
  rw [ha] at hu
  simp only [hc] at hu
  have hdeg : (M₁.chord a).degree = ∑ i, (M₀.chord (c i)).degree := hd
  obtain ⟨r, pt, u, top, ch, h1⟩ := D₀
  change k + 1 = r at hk
  subst hk
  have key := hasSign_turn h.isShort hu h.lower.isAdmissible h.upper.isAdmissible
    h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords (ha ▸ hreg) hdeg
    (h.upper.isCapping a) (fun i => h.lower.isCapping (c i)) (hco₁ h₁).1 (hco₀ h₀).1 (hco₁ h₁).2
      (hco₀ h₀).2 (σ := σ) (ha ▸ hσ)
  exact key

end KnotContact

end
