/-
The rigid discs of a generic cobordism can be counted.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismGluing
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ExistsCount
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RigidDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SignedKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.IsolatedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialSigns

/-!
# Counts of the discs of a cobordism

The rigid discs of a generic cobordism have signs, and there are finitely many with given ends.

## Main result

* `KnotContact.Cobordism.IsGeneric.nonempty_count`: counts exist.
-/

open Set

noncomputable section

namespace KnotContact.Cobordism

open Compactness Gluing

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}

/-- Rigid discs of a generic cobordism have signs. -/
theorem IsGeneric.exists_hasSign (h : C.IsGeneric M₁ M₀ τ) {D : (C.countKind M₁ M₀ τ).Disc}
    (hD : (C.countKind M₁ M₀ τ).IsRigid D) : ∃ σ, (C.countKind M₁ M₀ τ).HasSign D σ := by
  have hreg := h.isRegular D
  obtain ⟨⟨k, x, u, top, chord, hu⟩, ⟨a, b⟩, ha, hb⟩ := D
  dsimp only at ha b hb
  subst ha
  obtain rfl : chord = fun i => .inl (M₀.chord (b i)) := funext hb
  have hD' : (M₁.chord a).degree = ∑ i, (M₀.chord (b i)).degree := hD
  refine (Disc.existsUnique_hasSign _ h.isShort h.lower.isAdmissible.1
    h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords hreg ?_
    (h.upper.isCapping a) fun i => h.lower.isCapping (b i)).exists
  simp [hD']

/-- There is a count of the rigid discs of a cobordism. -/
theorem IsGeneric.nonempty_count (h : C.IsGeneric M₁ M₀ τ) :
    Nonempty (C.countKind M₁ M₀ τ).Count := by
  obtain ⟨f, κ, R, hs⟩ := h.exists_isCountSetting
  replace hs := hs R le_rfl
  obtain ⟨deg, hd⟩ := h.exists_isCountDegree hs
  obtain ⟨N, δ, hG⟩ := hs.exists_isGluingSetting h
  have hS := hG.toIsSetting
  have hT : (⟨C.acs, f⟩ : Target) ∈ cobordismTargets C f κ :=
    .inr (.inr ⟨1, one_pos, Target.scale_one _ ▸ .refl _⟩)
  refine DiscKind.nonempty_count _ (hs.isRealised.exists_finset hS hT
    (degX := fun a => M₁.degree a) (deg := fun b => M₀.degree b) (r := 0) (fun D => ?_)
    (fun a k e b u hdeg hb hu => ?_) fun D hD => ?_) (fun D hD => h.exists_hasSign hD)
    fun D _ => ?_
  · rw [add_zero]
    exact_mod_cast Iff.rfl
  · have hc := hs.isRealised.action_pos.1 a
    have he i := hs.isRealised.action_pos.2 (e i)
    have hi : deg (.inr (M₁.cylinder a)) ≤ ∑ i, deg (.inl (M₀.cylinder (e i))) := by
      simpa [hd.lower, hd.upper] using hdeg.le
    obtain ⟨s⟩ := hS.nonempty_starLimit_of_levels (A := range Sum.inr)
      (fun T hT m b c e w hw hc he hne => (hd.levels T hT m b c e w hw hc he hne).imp And.left
        And.left) hb (fun n => ⟨hT, hu n⟩) he hc ⟨_, rfl⟩ (by simp) (by omega)
    exact ⟨s, hd.broken_eq_empty hS s he ⟨_, rfl⟩ (by simp) hc hi⟩
  · obtain ⟨σ, hσ⟩ := h.exists_hasSign hD
    obtain ⟨E, hE, -⟩ := h.isSigned hs.isRealised hG.isRetraction hT (eqOn_refl _ _) D σ hD hσ
    exact hE.eventually_isMoved hG hT hs.isRealised
  · obtain ⟨hb, u, -, hu, h1⟩ := hs.isRealised.exists_isEndDisc D
    obtain ⟨A, hA⟩ := (hs.isFramedSetting.isFramedDisc hu).exists_hasClasses hb
    exact ⟨_, _, (h1 _ _).2 ⟨A, hA, rfl, rfl⟩⟩

end KnotContact.Cobordism

end
