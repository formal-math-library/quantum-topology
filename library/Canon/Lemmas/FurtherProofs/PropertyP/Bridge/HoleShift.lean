/-
Cylinders whose holes are moved by isotopies.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Ring
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.MovedLabels

/-!
# Shifted holes

An isotopy of a cylinder moves its holes, and it lifts to the coverings.  If it is the identity off
a set, then moving the holes there does not matter for replacements.

## Main definition

* `FurtherProofs.PropertyP.HoledCylinder.IsShift K m`: the map `m` of the coverings is the
  identity off `K`.

## Main results

* `FurtherProofs.PropertyP.HoledCylinder.exists_isShift`: isotopies lift.
* `FurtherProofs.PropertyP.HoledCylinder.IsReplaceable.of_isShift`: replacements do not see it.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP.HoledCylinder

variable {C : HoledCylinder} {F F' G G' : ℝ × C → ℂ}
  {hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region}
  {hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F' C.region}
  {hG : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G C.region}
  {hG' : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ G' C.region} {K : Set (ℝ × C)}

/-- The covering with the holes of `F` is mapped onto that with the holes of `G`, and nothing is
changed off `K`. -/
structure IsShift (K : Set (ℝ × C)) (m : (C.withHole F hF).piece → (C.withHole G hG).piece) :
    Prop where
  isPart : Piece.IsPart m
  surjective : Function.Surjective m
  base_eq {x : (C.withHole F hF).piece} : (C.withHole F hF).base x ∉ K →
    (C.withHole G hG).base (m x) = (C.withHole F hF).base x
  base_mem {x : (C.withHole F hF).piece} : (C.withHole F hF).base x ∈ K →
    (C.withHole G hG).base (m x) ∈ K
  carriesField {v : C → ℍ[ℝ]} : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ y, v y * v y = -1) →
    Piece.CarriesField m (fun x => v ((C.withHole F hF).base x).2)
      fun x => v ((C.withHole G hG).base x).2

/-- **Isotopies of the cylinder** lift to the coverings. -/
theorem exists_isShift {θ θ' : ℝ × (ℝ × C) → ℝ × C}
    (hθ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) (𝓘(ℝ).prod (𝓡 3)) ∞ θ)
    (hθ' : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) (𝓘(ℝ).prod (𝓡 3)) ∞ θ')
    (h0 : ∀ p, θ (0, p) = p) (h1 : ∀ t p, θ' (t, θ (t, p)) = p) (h2 : ∀ t p, θ (t, θ' (t, p)) = p)
    (hC : ∀ p, θ (1, p) ∈ C.region ↔ p ∈ C.region) (hK : ∀ p ∉ K, θ (1, p) = p)
    (hFG : ∀ p ∈ C.region, G (θ (1, p)) = F p) :
    ∃ m : (C.withHole F hF).piece → (C.withHole G hG).piece, IsShift K m := by
  let P : TopologicalSpace.Opens (ℝ × C) := (C.withHole F hF).part
  have hr : ∀ {a : C → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ a → (∀ y, a y ≠ 0) →
      IsSquareTimes P (fun p => a p.2) fun p => a (θ (1, p)).2 :=
    fun {a} ha ha0 => by
      have h3 := IsSquareTimes.of_homotopy (U := (P : Set (ℝ × C))) (K := fun q => a (θ q).2)
        (ha.continuous.comp (continuous_snd.comp hθ.continuous)).continuousOn fun t _ p _ => ha0 _
      simpa only [h0] using h3
  have hl : IsSquareTimes P (fun p => C.left p.2 * F p)
      fun p => C.left (θ (1, p)).2 * G (θ (1, p)) :=
    (hr C.contMDiff_left C.left_ne_zero).mul
      ⟨fun _ => 1, continuousOn_const, fun p hp => ⟨one_ne_zero, (hFG p hp.1).trans (by ring)⟩⟩
  let P' : TopologicalSpace.Opens (ℝ × C) := (C.withHole G hG).part
  have hP : ∀ p, θ (1, p) ∈ P' ↔ p ∈ P := fun p =>
    (and_congr_left' (hC p)).trans (and_congr_right fun hp => by
      show G (θ (1, p)) ≠ 0 ↔ F p ≠ 0
      rw [hFG p hp])
  let A : Fin 2 → ℝ × C → ℂ := (C.withHole F hF).label
  let A' : Fin 2 → ℝ × C → ℂ := (C.withHole G hG).label
  have hA : IsLabelling (𝓘(ℝ).prod (𝓡 3)) A P := (C.withHole F hF).isLabelling
  have hA' : IsLabelling (𝓘(ℝ).prod (𝓡 3)) A' P' := (C.withHole G hG).isLabelling
  obtain ⟨m, hm, hms, hmθ, hmv⟩ : ∃ m : (C.withHole F hF).piece → (C.withHole G hG).piece,
      Piece.IsPart m ∧ Function.Surjective m ∧
        (∀ x, (C.withHole G hG).base (m x) = θ (1, (C.withHole F hF).base x)) ∧
        ∀ v : ℝ × C → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ p, v p * v p = -1) →
          Piece.CarriesField m (fun x => v ((C.withHole F hF).base x))
            fun x => v ((C.withHole G hG).base x) :=
    hA.exists_isPart_of_isotopy hA' finrank_cylinder (isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
      hθ (fun t => hθ'.comp (contMDiff_const.prodMk contMDiff_id)) h0 h1 (h2 1) hP
      (Fin.forall_fin_two.2 ⟨hl, hr C.contMDiff_right C.right_ne_zero⟩)
  refine ⟨m, hm, hms, fun {x} hx => (hmθ x).trans (hK _ hx), fun {x} hx => ?_, fun {v} hv hv1 =>
    hmv (fun p => v p.2) (hv.comp contMDiff_snd) fun p => hv1 p.2⟩
  by_contra h
  have h3 := hK _ h
  rw [hmθ x] at h h3
  exact h (((h1 1 _).symm.trans ((congrArg (fun p => θ' (1, p)) h3).trans (h1 1 _))).symm ▸ hx)

/-- Replacements do not see that the holes are shifted. -/
theorem IsReplaceable.of_isShift {n : Counting} (h : (C.withHole F' hF').IsReplaceable n G' K)
    {m : (C.withHole F' hF').piece → (C.withHole F hF).piece} (hm : IsShift K m)
    {m' : (C.withHole G hG).piece → (C.withHole G' hG').piece} (hm' : IsShift K m') :
    (C.withHole F hF).IsReplaceable n G K := by
  intro _ v hv hv1 X j hj hX
  have hK : (j ∘ m) '' ((C.withHole F' hF').base ⁻¹' K) ⊆ j '' ((C.withHole F hF).base ⁻¹' K) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨m x, hm.base_mem hx, rfl⟩
  obtain ⟨X', j', Z, ι, c, hj', hX', hι, hc, hl⟩ := h hG' hv hv1 (j := j ∘ m)
    ⟨hj.isPart.comp hm.isPart, hj.carriesField.comp (hm.carriesField hv hv1) hj.isPart hm.isPart⟩ hX
  refine ⟨X', j' ∘ m', Z, ι, c, ⟨hj'.isPart.comp hm'.isPart,
    hj'.carriesField.comp (hm'.carriesField hv hv1) hj'.isPart hm'.isPart⟩, hX',
    ⟨hι.isCompact, hι.subset_image.trans hK, hι.isPartOn, fun {x y} hxy hxK => ?_, fun {x} hx hx' =>
      hι.notMem_range (fun h => hx (range_comp_subset_range m j h))
        (range_comp_subset_range m' j' hx')⟩, hc, fun l l' hls hlK =>
    hl l l' hls fun p hp => ⟨(hlK p hp).1.mono_right hK, (hlK p hp).2⟩⟩
  obtain ⟨x, rfl⟩ := hm.surjective x
  have h1 : (C.withHole F' hF').base x ∉ K := fun h1 => hxK (hm.base_mem h1)
  rw [hm.base_eq h1] at hxy
  exact hι.apply_eq (hxy.trans (hm'.base_eq (hxy ▸ h1)).symm) h1

end FurtherProofs.PropertyP.HoledCylinder
