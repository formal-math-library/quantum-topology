/-
Sequences of targets whose limits are the targets of a setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Setting

/-!
# Targets that tend to those of a setting

The targets of cobordisms whose ends change with the index belong to one family, but their curves
without energy are not the cylinders of the limit.  For compactness it is enough that all limits of
these targets, at any scales, are targets of a setting: then long necks are near translates of
cylinders on short pieces, though not near one translate.

## Main definition

* `KnotContact.Compactness.IsLimitSetting`: sequences of targets with limits in a setting.

## Main result

* `KnotContact.Compactness.IsSetting.isLimitSetting_of_tendsto`: targets that tend to one target at
  all scales.
-/

open Filter Set

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 𝒯₀ : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : ℕ → Target}

/-- The targets `T n` belong to the family `𝒯`, and their limits at any scales to the family `𝒯₀` of
a setting of compactness. -/
structure IsLimitSetting (𝒯 𝒯₀ : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (T : ℕ → Target) : Prop where
  isFamily : IsFamily 𝒯
  isSetting : IsSetting 𝒯₀ L R V
  mem : ∀ n, T n ∈ 𝒯
  mem_limit : ∀ (φ : ℕ → ℕ) (σ : ℕ → ℝ) (T' : Target), StrictMono φ → (∀ n, 0 < σ n) → T' ∈ 𝒯 →
    TendstoTarget (fun n => (T (φ n)).scale (σ n)) T' → T' ∈ 𝒯₀

/-- Targets of a setting have their limits there. -/
theorem IsSetting.isLimitSetting (h : IsSetting 𝒯 L R V) (hT : ∀ n, T n ∈ 𝒯) :
    IsLimitSetting 𝒯 𝒯 L R V T :=
  ⟨h.isFamily, h, hT, fun _ _ _ _ _ hT' _ => hT'⟩

/-- **Targets that tend to one target at all scales** have no other limits. -/
theorem IsSetting.isLimitSetting_of_tendsto (h : IsSetting 𝒯₀ L R V) (h𝒯 : IsFamily 𝒯)
    (hT : ∀ n, T n ∈ 𝒯) {T₀ : Target} (h₀ : ∀ S : Target, S.IsSame T₀ → S ∈ 𝒯₀)
    (hlim : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → TendstoTarget (fun n => (T n).scale (s n)) T₀) :
    IsLimitSetting 𝒯 𝒯₀ L R V T where
  isFamily := h𝒯
  isSetting := h
  mem := hT
  mem_limit φ σ T' hφ hσ _ H := by
    have h1 := hlim (Function.extend φ σ 1) fun n => by
      by_cases hn : ∃ k, φ k = n
      · obtain ⟨k, rfl⟩ := hn
        rw [hφ.injective.extend_apply]
        exact hσ k
      · rw [Function.extend_apply' _ _ _ hn]
        exact one_pos
    have h2 := h1.1.comp hφ.tendsto_atTop
    have h3 := h1.2.comp hφ.tendsto_atTop
    simp only [hφ.injective.extend_apply] at h2 h3
    exact h₀ T' ⟨fun x hx => tendsto_nhds_unique
        (H.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
        (h2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩),
      fun x hx => tendsto_nhds_unique
        (H.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
        (h3.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)⟩

namespace IsLimitSetting

variable (h : IsLimitSetting 𝒯 𝒯₀ L R V T)
include h

theorem isLagrangianCone : IsLagrangianCone L :=
  h.isSetting.isLagrangianCone

/-- Limits of the targets themselves. -/
theorem mem_of_tendsto {T' : Target} (hT' : T' ∈ 𝒯) (H : TendstoTarget T T') : T' ∈ 𝒯₀ :=
  h.mem_limit id (fun _ => 1) T' strictMono_id (fun _ => one_pos) hT'
    (by simpa only [id, Target.scale_one] using H)

/-- Subsequences have the same limits. -/
theorem comp {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    IsLimitSetting 𝒯 𝒯₀ L R V fun n => T (φ n) where
  isFamily := h.isFamily
  isSetting := h.isSetting
  mem n := h.mem (φ n)
  mem_limit ψ σ T' hψ hσ hT' H := h.mem_limit (φ ∘ ψ) σ T' (hφ.comp hψ) hσ hT' H

/-- Scaled targets have the same limits. -/
theorem scale {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) :
    IsLimitSetting 𝒯 𝒯₀ L R V fun n => (T n).scale (s n) where
  isFamily := h.isFamily
  isSetting := h.isSetting
  mem n := h.isFamily.scale_mem _ (h.mem n) _ (hs n)
  mem_limit φ σ T' hφ hσ hT' H := h.mem_limit φ (fun n => s (φ n) * σ n) T' hφ
    (fun n => mul_pos (hs _) (hσ n)) hT' (by simpa only [Target.scale_scale] using H)

end IsLimitSetting

end KnotContact.Compactness
