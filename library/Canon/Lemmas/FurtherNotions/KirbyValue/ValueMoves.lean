/-
Isotopies that do not change the value of a family of bands.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FrontStraight
import Canon.Lemmas.FurtherNotions.KirbyValue.Value

/-!
# Isotopies and the value of a family of bands

The value of a family of bands depends only on the bands near their cores.  It does not change when
the bands are moved by an isotopy off the page at which it is computed, nor when the 1-handles and
the bands are carried along by an isotopy of the front face.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasValue.congr_frame`
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasValue.of_isIsotopyEnd`
* `FurtherNotions.RelativeHandlebody.IsCarriedBy.hasValue`
-/

open Set Function Filter Metric Topology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open KirbyIsotopy KirbyPlug

variable {s t n n' : ℕ}

namespace OneHandlebody

variable {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {g' : Fin n' → ℝ × ℝ → V.region.Front} {a : Combination s t}

/-- The value depends only on the frames along the cores. -/
theorem HasValue.congr_frame (ha : V.HasValue ρ g a)
    (h : ∀ f v τ ν, V.region.IsFrame f g v τ ν ↔ V.region.IsFrame f g' v τ ν) :
    V.HasValue ρ g' a := by
  obtain ⟨N, ι, u, D, hu, hD, rfl⟩ := ha
  have h1 : ∀ φ e top, V.legs ρ g φ e top = V.legs ρ g' φ e top := fun φ e top => by
    simp only [legs, h]
  have h2 : ∀ φ e top, V.legCount ρ g φ e top = V.legCount ρ g' φ e top := fun φ e top => by
    rw [legCount, h1, legCount]
  have key : ∀ {m m' : ℕ} {k : Fin m → ℝ × ℝ → V.region.Front}
      {k' : Fin m' → ℝ × ℝ → V.region.Front}, (∀ f v τ ν, V.region.IsFrame f k v τ ν ↔
        V.region.IsFrame f k' v τ ν) → ∀ {p τ ν}, V.IsPicturePoint ρ k p τ ν →
          V.IsPicturePoint ρ k' p τ ν := by
    intro m m' k k' hk p τ ν hp
    cases hp with
    | outside h hp => exact .outside ((hk _ _ _ _).1 h) hp
    | floor hi hz hz' => exact .floor hi hz hz'
    | ceiling hi hz hz' => exact .ceiling hi hz hz'
  have h3 : ∀ p τ ν, V.IsPicturePoint ρ g p τ ν ↔ V.IsPicturePoint ρ g' p τ ν := fun p τ ν =>
    ⟨key h, key fun f v τ ν => (h f v τ ν).symm⟩
  refine ⟨N, ι, u, D, ⟨hu.injective, hu.range_eq, fun j e => ?_⟩, hD.trans ?_, rfl⟩
  · rw [hu.colour_eq, h2, h2]
  · simp only [picture, h3]

/-- The value depends only on the bands near their cores. -/
theorem HasValue.congr_germ {g' : Fin n → ℝ × ℝ → V.region.Front} (ha : V.HasValue ρ g a)
    (h : ∀ i s, g i =ᶠ[𝓝 (s, 0)] g' i) : V.HasValue ρ g' a :=
  ha.congr_frame fun _ _ _ _ =>
    ⟨fun hf => hf.congr_bands h, fun hf => hf.congr_bands fun i s => (h i s).symm⟩

/-- Isotopies off the page do not change the legs. -/
theorem legs_comp {c : ℝ} (hc : c ∈ Ioo (1 / 2 : ℝ) 2) {f : V.region.Front → V.region.Front}
    (hf : IsIsotopyEnd (𝓡 3) (V.region.pages {c})ᶜ f) {φ : AttachingMap} (hφ : φ ∈ V.region.feet)
    (e top : Bool) : V.legs (cutRadius fun _ => c) (fun i => f ∘ g i) φ e top =
      V.legs (cutRadius fun _ => c) g φ e top := by
  have key : ∀ {f : V.region.Front → V.region.Front} {g : Fin n → ℝ × ℝ → V.region.Front},
      IsIsotopyEnd (𝓡 3) (V.region.pages {c})ᶜ f →
        V.legs (cutRadius fun _ => c) (fun i => f ∘ g i) φ e top ⊆
          V.legs (cutRadius fun _ => c) g φ e top := by
    rintro f g hf v ⟨hv, hv', τ, ν, h⟩
    obtain ⟨δ, hδ, h1⟩ := exists_isFrame_of_comp (g := g) hc hf
    exact ⟨hv, hv', τ, ν, h1 φ hφ e v τ ν (by rwa [hv, sub_self, abs_zero]) h⟩
  refine (key hf).antisymm ?_
  obtain ⟨f', hf', hl, -⟩ := hf.exists_inverse
  have h1 := key (g := fun i => f ∘ g i) hf'
  rwa [show (fun i => f' ∘ f ∘ g i) = g from funext fun i => funext fun q => hl _] at h1

/-- **Isotopies off the page** at which the value is computed do not change it. -/
theorem HasValue.of_isIsotopyEnd {c : ℝ} (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hg : ∀ i, Continuous (g i))
    {f : V.region.Front → V.region.Front} (hf : IsIsotopyEnd (𝓡 3) (V.region.pages {c})ᶜ f)
    (ha : V.HasValue (cutRadius fun _ => c) g a) :
    V.HasValue (cutRadius fun _ => c) (fun i => f ∘ g i) a := by
  obtain ⟨N, ι, u, D, hu, hD, rfl⟩ := ha
  have hcount : ∀ φ ∈ V.region.feet, ∀ e top,
      V.legCount (cutRadius fun _ => c) (fun i => f ∘ g i) φ e top =
        V.legCount (cutRadius fun _ => c) g φ e top := fun φ hφ e top => by
    rw [legCount, legs_comp hc hf hφ, legCount]
  obtain ⟨Φ, h1, h0, ⟨K, hKU, hK, hKΦ⟩, hf⟩ := hf
  obtain ⟨x₀⟩ : Nonempty V.region.Front := inferInstance
  obtain ⟨D', hD', hDD'⟩ := hD.exists_of_isotopy (x₀ := x₀) (isCut_cutRadius fun _ _ => hc) hg h1 h0
    hK (by rwa [image_cut hc]) hKΦ
  refine ⟨N, ι, u, D', ⟨hu.injective, hu.range_eq, fun j e => ?_⟩, ?_,
    (closedVal_eq_of_isDeformableTo hDD').symm⟩
  · have hj : ι j ∈ V.region.feet := hu.range_eq.le (mem_range_self j)
    rw [hu.colour_eq, hcount _ hj, hcount _ hj]
  · have e : (fun i q => (Φ (1, g i q)).2) = fun i => f ∘ g i :=
      funext fun i => funext fun q => congrArg Prod.snd (hf _)
    rwa [e] at hD'

end OneHandlebody

/-- **Isotopies of the front face** do not change the value. -/
theorem IsCarriedBy.hasValue {V V' : OneHandlebody s t} {F : ℝ → Space → Space}
    {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n → ℝ × ℝ → V'.region.Front}
    (h : IsCarriedBy F V V' g g') {c : ℝ} (hc : c ∈ Ioo (1 / 2 : ℝ) 2) {a : Combination s t}
    (hex : ∀ {N : ℕ} (u : AttachingMap → Bool → Arrow (KirbyFeet N)),
      V'.IsColouring (cutRadius fun _ => c) g' (strands 1) u →
        ∃ D, V'.IsDrawn (cutRadius fun _ => c) g' (strands 1) u D)
    (ha : V.HasValue (cutRadius fun _ => c) g a) : V'.HasValue (cutRadius fun _ => c) g' a := by
  obtain ⟨N, ι, u, D, hu, hD, rfl⟩ := ha
  have hρ : V.IsCut (cutRadius fun _ => c) := OneHandlebody.isCut_cutRadius fun _ _ => hc
  have hι : ∀ j, ι j ∈ V.region.feet := fun j => hu.range_eq.le (mem_range_self j)
  choose ι' hι' hιι' using fun j => h.isCarriedTo.exists_feet h.isFaceIsotopy (hι j)
  have hr : range ι' = V'.region.feet := by
    refine Subset.antisymm (range_subset_iff.2 hι') fun φ' hφ' => ?_
    obtain ⟨φ, hφ, hφφ'⟩ := h.isCarriedTo.exists_feet' h.isFaceIsotopy hφ'
    obtain ⟨j, rfl⟩ := hu.range_eq.ge hφ
    exact ⟨j, (h.eq_iff_eq (hι j) (hι' j) (hιι' j) (hι j) hφ' hφφ').2 rfl⟩
  have hi : Injective ι' := fun j j' e => hu.injective
    ((h.eq_iff_eq (hι j) (hι' j) (hιι' j) (hι j') (hι' j') (hιι' j')).1 e)
  obtain ⟨u', hu'⟩ := OneHandlebody.exists_plugColours (cutRadius fun _ => c) g' hi hr
  obtain ⟨D', hD'⟩ := hex u' hu'.isColouring
  refine ⟨N, ι', u', D', hu', hD', (closedVal_eq_of_isDeformableTo
    (h.isDeformableTo hρ (fun φ hφ φ' hφ' hφφ' => ⟨rfl, funext fun e => ?_⟩) hD hD')).symm⟩
  obtain ⟨j, rfl⟩ := hu.range_eq.ge hφ
  obtain rfl : ι' j = φ' := (h.eq_iff_eq (hι j) (hι' j) (hιι' j) (hι j) hφ' hφφ').2 rfl
  rw [hu.colour_eq, hu'.colour_eq, h.legCount_eq (hι j) (hι' j) hφφ' (hρ.mem _ (hι j) e).2 rfl,
    h.legCount_eq (hι j) (hι' j) hφφ' (hρ.mem _ (hι j) e).2 rfl]

end FurtherNotions.RelativeHandlebody

end
