/-
Families of targets pulled back by a diffeomorphism of space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.SmoothCalculus

/-!
# Pulled back families

Diffeomorphisms of space pull back targets that converge to targets that converge, and families to
families.

## Main results

* `KnotContact.Compactness.TendstoTarget.pullBack`: the limits.
* `KnotContact.Compactness.IsFamily.image_pullBack`: the families.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact.Compactness

/-- Targets that agree off the zero section have the same limits. -/
theorem TendstoTarget.congr {T S : ℕ → Target} {T' : Target} (h : TendstoTarget T T')
    (hS : ∀ n, (S n).IsSame (T n)) : TendstoTarget S T' :=
  ⟨h.1.congr isOpen_punctured fun n => (hS n).1.symm,
    h.2.congr isOpen_punctured fun n => (hS n).2.symm⟩

/-- Targets that converge, pulled back by diffeomorphisms whose lifts converge. -/
theorem TendstoTarget.pullBack {T : ℕ → Target} {T' : Target} (h : TendstoTarget T T')
    (hT : ∀ n, ContDiffOn ℝ ∞ (T n).acs punctured ∧ ContDiffOn ℝ ∞ (T n).weight punctured)
    (hT' : ContDiffOn ℝ ∞ T'.acs punctured ∧ ContDiffOn ℝ ∞ T'.weight punctured)
    {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
    {φ₀ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
    (hφ : IsSmoothLimit punctured (fun n => cotangentLift (φ n)) (cotangentLift φ₀)) (κ : ℝ) :
    TendstoTarget (fun n => (T n).pullBack (φ n) κ) (T'.pullBack φ₀ κ) :=
  have h1 : IsSmoothLimit punctured (fun n => (T n).weight) T'.weight :=
    ⟨isOpen_punctured, fun n => (hT n).2, hT'.2, h.2⟩
  ⟨(hφ.pullBack ⟨isOpen_punctured, fun n => (hT n).1, hT'.1, h.1⟩).tendsto,
    ((h1.comp hφ (fun n _ => cotangentLift_snd_ne_zero (φ n))
      fun _ => cotangentLift_snd_ne_zero φ₀).comp_left (contDiff_const.mul contDiff_id)).tendsto⟩

variable {𝒯 : Set Target} {T : Target} {κ : ℝ} (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

/-- **Pulled back families** are families. -/
theorem IsFamily.image_pullBack (h : IsFamily 𝒯) (hκ : 0 < κ) :
    IsFamily {S | ∃ T ∈ 𝒯, S.IsSame (T.pullBack φ κ)} := by
  have ht {T : Target} (hT : T ∈ 𝒯) {x : Phase} (hx : x ∈ punctured) :
      IsTamed (T.acs (cotangentLift φ x)) :=
    ⟨h.apply_apply T hT _ (cotangentLift_snd_ne_zero φ hx),
      h.liouvillePairing_pos T hT _ (cotangentLift_snd_ne_zero φ hx)⟩
  constructor
  · exact fun S ⟨T, hT, hS⟩ => (contDiffOn_pullBack φ (h.contDiffOn_acs T hT)).congr hS.1
  · exact fun S ⟨T, hT, hS⟩ => (contDiffOn_const.mul ((h.contDiffOn_weight T hT).comp
      (contDiff_cotangentLift φ).contDiffOn fun x hx => cotangentLift_snd_ne_zero φ hx)).congr hS.2
  · exact fun S ⟨T, hT, hS⟩ x hx v => by
      rw [hS.1 hx]
      exact (isTamed_pullBack φ (ht hT hx)).apply_apply v
  · exact fun S ⟨T, hT, hS⟩ x hx v hv => by
      rw [hS.1 hx]
      exact (isTamed_pullBack φ (ht hT hx)).pairing_pos v hv
  · intro S ⟨T, hT, hS⟩ x hx v
    have hx' := cotangentLift_snd_ne_zero φ hx
    rw [hS.area_eq hx, Target.area_pullBack φ (((h.contDiffOn_weight T hT).contDiffAt
      (isOpen_punctured.mem_nhds hx')).differentiableAt (by simp)), hS.1 hx]
    refine mul_nonneg hκ.le ?_
    have h1 := h.area_nonneg T hT _ hx' (fderiv ℝ (cotangentLift φ) x v)
    rwa [← fderiv_pullBack_apply] at h1
  · exact fun S ⟨T, hT, hS⟩ c hc => ⟨T.scale c, h.scale_mem T hT c hc,
      Target.scale_pullBack φ T hc.ne' ▸ hS.scale hc.ne'⟩
  · intro S hS
    choose T hT hS using hS
    obtain ⟨T', hT', ψ, hψ, h1⟩ := h.exists_limit T hT
    refine ⟨T'.pullBack φ κ, ⟨T', hT', .refl _⟩, ψ, hψ, (h1.pullBack (fun n =>
      ⟨h.contDiffOn_acs _ (hT _), h.contDiffOn_weight _ (hT _)⟩) ⟨h.contDiffOn_acs _ hT',
        h.contDiffOn_weight _ hT'⟩ (.const isOpen_punctured (contDiff_cotangentLift φ).contDiffOn)
          κ).congr fun n => hS (ψ n)⟩

/-- The targets that agree with one target, pulled back by a diffeomorphism of space. -/
theorem IsFamily.pullBack (h : IsFamily {S | S.IsSame T}) (hκ : 0 < κ) :
    IsFamily {S | S.IsSame (T.pullBack φ κ)} := by
  convert h.image_pullBack φ hκ using 1
  exact Set.ext fun S => ⟨fun hS => ⟨T, .refl T, hS⟩, fun ⟨_, hT, hS⟩ => hS.trans (hT.pullBack φ)⟩

end KnotContact.Compactness

end
