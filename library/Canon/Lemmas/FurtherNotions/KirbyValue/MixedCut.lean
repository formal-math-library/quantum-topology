/-
Straight bands when some handles are cut at other radii.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.ValueMoves

/-!
# Cuts at two radii

Bands that are straight at two pages of the front boundary are straight when some of the handles are
cut at the one radius and the others at the other.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.mix`: such cuts.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasValue.congr_cut`: the value depends only on the
  radii at the handles.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.hasValue_comp_iff`: isotopies off the page do not
  change the value.
-/

open Set Function Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

open KirbyIsotopy

variable {s t n : ℕ} {V : OneHandlebody s t} {ρ ρ' : AttachingMap → Bool → ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {a : Combination s t} {c c' : ℝ}

/-- The value depends only on the radii of the cut at the handles. -/
theorem HasValue.congr_cut (ha : V.HasValue ρ g a)
    (h : ∀ φ ∈ V.region.feet, ρ φ = ρ' φ) : V.HasValue ρ' g a := by
  obtain ⟨N, ι, u, D, hu, hD, rfl⟩ := ha
  have h1 : ∀ φ ∈ V.region.feet, ∀ e top, V.legCount ρ g φ e top = V.legCount ρ' g φ e top :=
    fun φ hφ e top => by simp only [legCount, legs, h φ hφ]
  have h2 : ∀ {ρ ρ' : AttachingMap → Bool → ℝ}, (∀ φ ∈ V.region.feet, ρ φ = ρ' φ) →
      ∀ {p τ ν}, V.IsPicturePoint ρ g p τ ν → V.IsPicturePoint ρ' g p τ ν := by
    intro ρ ρ' h p τ ν hp
    cases hp with
    | outside hf hp => exact .outside hf fun φ hφ => h φ hφ ▸ hp φ hφ
    | floor hi hz hz' => exact .floor hi hz (h _ (Or.inl (Or.inl ⟨_, hi, rfl⟩)) ▸ hz')
    | ceiling hi hz hz' => exact .ceiling hi (h _ (Or.inr ⟨_, hi, rfl⟩) ▸ hz) hz'
  have h3 : ∀ p τ ν, V.IsPicturePoint ρ g p τ ν ↔ V.IsPicturePoint ρ' g p τ ν := fun p τ ν =>
    ⟨h2 h, h2 fun φ hφ => (h φ hφ).symm⟩
  refine ⟨N, ι, u, D, ⟨hu.injective, hu.range_eq, fun j e => ?_⟩, hD.trans ?_, rfl⟩
  · have hj := hu.range_eq.le (mem_range_self j)
    rw [hu.colour_eq, h1 _ hj, h1 _ hj]
  · refine Prod.ext (by simp only [picture, h3]) (ext fun w => ?_)
    exact ⟨fun ⟨φ, hφ, e, hw⟩ => ⟨φ, hφ, e, h φ hφ ▸ hw⟩,
      fun ⟨φ, hφ, e, hw⟩ => ⟨φ, hφ, e, h φ hφ ▸ hw⟩⟩

/-- Bands that are straight at two radii are straight when some handles are cut at the one and the
others at the other. -/
theorem IsStraight.mix (hg : V.IsStraight (cutRadius fun _ => c) g)
    (hg' : V.IsStraight (cutRadius fun _ => c') g) {d : AttachingMap → ℝ}
    (hd : ∀ φ ∈ V.region.feet, d φ = c ∨ d φ = c') : V.IsStraight (cutRadius d) g := by
  obtain ⟨h, hc, δ, hδ, hr⟩ := hg
  obtain ⟨-, hc', δ', hδ', hr'⟩ := hg'
  have key : ∀ φ ∈ V.region.feet, cutRadius d φ = cutRadius (fun _ => c) φ ∨
      cutRadius d φ = cutRadius (fun _ => c') φ := fun φ hφ =>
    (hd φ hφ).imp (fun h => funext fun e => by simp only [cutRadius, h])
      fun h => funext fun e => by simp only [cutRadius, h]
  refine ⟨h, ⟨fun φ hφ e => ?_, fun φ hφ => ?_⟩, min δ δ', lt_min hδ hδ', fun φ hφ e v τ ν hv => ?_⟩
  · obtain h | h := key φ hφ <;> rw [h]
    exacts [hc.mem φ hφ e, hc'.mem φ hφ e]
  · obtain h | h := key φ hφ <;> rw [h]
    exacts [hc.one_le_mul φ hφ, hc'.one_le_mul φ hφ]
  · obtain h | h := key φ hφ <;> rw [h] at hv
    exacts [hr φ hφ e v τ ν (hv.trans_le (min_le_left _ _)),
      hr' φ hφ e v τ ν (hv.trans_le (min_le_right _ _))]

/-- Isotopies off the page at which the value is computed do not change it. -/
theorem hasValue_comp_iff (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hg : IsBandGerm (𝓡 3) g)
    {f : V.region.Front → V.region.Front} (hf : IsIsotopyEnd (𝓡 3) (V.region.pages {c})ᶜ f) :
    V.HasValue (cutRadius fun _ => c) (fun i => f ∘ g i) a ↔
      V.HasValue (cutRadius fun _ => c) g a := by
  refine ⟨fun ha => ?_, fun ha => ha.of_isIsotopyEnd hc (fun i => (hg.1 i).continuous) hf⟩
  obtain ⟨f', hf', hl, -⟩ := hf.exists_inverse
  have h1 := ha.of_isIsotopyEnd hc (fun i => ((hf.isBandGerm hg).1 i).continuous) hf'
  rwa [show (fun i => f' ∘ f ∘ g i) = g from funext fun i => funext fun q => hl _] at h1

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
