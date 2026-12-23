/-
The rigid discs of a link can be counted.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ExistsCount
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RigidDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SignedKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.IsolatedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Links
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.IndependentSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SymmetrySolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialSigns

/-!
# The discs of a link

The rigid discs of a link with a generic structure can be counted: they have signs, and there are
finitely many with a given chord at infinity.

## Main result

* `KnotContact.CountData.IsGeneric.nonempty_count`: counts exist.
-/

open Set

noncomputable section

namespace KnotContact.CountData

open Compactness Gluing

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {X : Type}
  {M : CountData K p X}

/-- Rigid discs of a link have signs. -/
theorem IsGeneric.exists_hasSign (h : M.IsGeneric J) (D : (M.kind J).Disc)
    (hD : (M.kind J).IsRigid D) : ∃ σ, (M.kind J).HasSign D σ := by
  have hreg := h.isRegular D
  obtain ⟨D, ⟨a, c⟩, ha, hc⟩ := D
  replace ha : D.top = M.chord a := ha
  replace hc : ∀ i, D.isPositive i = false ∧ D.chord i = M.chord (c i) := hc
  replace hD : (M.chord a).degree = ∑ i, (M.chord (c i)).degree + 1 := hD
  have hcap : IsCapping J D.top (M.cap a) := ha ▸ h.isCapping a
  refine (IsDisc.existsUnique_hasSign (T := linkTarget K p J) (n := 3) rfl Subset.rfl
    (fun _ _ => rfl) h.hasMorseLinkChords D.isDisc hreg ?_ hcap (fun i => ?_)
    (D.isSolution_symmetryFields h.hasMorseLinkChords.notMem)
    (D.linearIndependent_symmetryFields fun ⟨h1, h2⟩ => ?_)).exists
  · simp only [ha, hc, hD]
    push_cast
    simp
    ring
  · rw [(hc i).1, (hc i).2]
    exact h.isCapping (c i)
  · simp only [hc, ha] at h2
    simp [h2, h1] at hD

/-- There is a count of the rigid discs of a link. -/
theorem IsGeneric.nonempty_count (h : M.IsGeneric J) : Nonempty (M.kind J).Count := by
  obtain ⟨R₁, hR₁⟩ := h.exists_isRealised
  obtain ⟨N, R₂, hR₂⟩ := h.isAdmissible.exists_isGluingSetting h.hasMorseLinkChords
  obtain ⟨δ, hG⟩ := hR₂ (max R₁ R₂) (le_max_right _ _)
  obtain ⟨hs, h𝒟⟩ := hR₁ (max R₁ R₂) (le_max_left _ _)
  obtain ⟨deg, hdeg, hlt⟩ := h.exists_degree hs.toIsSetting
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hpos := h𝒟.action_pos
  refine DiscKind.nonempty_count _ (h𝒟.exists_finset (degX := fun b => (M.degree b : ℤ))
    (deg := fun b => (M.degree b : ℤ)) hs.toIsSetting hT isRigid_iff
      (fun a k e b u ha hb hu => ?_) fun D hD => ?_) h.exists_hasSign fun D _ => ?_
  · obtain ⟨s⟩ := hs.toIsSetting.nonempty_starLimit_of_ne hlt hb (fun n => ⟨hT, hu n⟩)
      (fun i => hpos.2 (e i)) (hpos.1 a) (by simp only [hdeg, ha]; omega)
      (by simp only [hdeg, ha]; omega)
    refine ⟨s, s.broken_eq_empty hs.toIsSetting hlt (fun i => hpos.2 (e i)) (hpos.1 a)
      (by simp only [hdeg, ha]; omega), 1, one_pos, ?_⟩
    rw [Target.scale_one]
    exact s.mem_target
  · obtain ⟨σ, hσ⟩ := h.exists_hasSign D hD
    obtain ⟨E, hE, -⟩ := h.isSigned hs.toIsSetting h𝒟 hG.isRetraction hT (eqOn_refl _ _) D σ hD hσ
    exact hE.eventually_isMoved hG hT h𝒟
  · obtain ⟨hb, u, -, hu, hA⟩ := h𝒟.exists_isEndDisc D
    obtain ⟨A, hA'⟩ := (hs.isFramedDisc hu).exists_hasClasses hb
    exact ⟨_, _, (hA _ _).2 ⟨A, hA', rfl, rfl⟩⟩

end KnotContact.CountData

end
