/-
Functions into the unit quaternions which are twisted up to sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Place

/-!
# Gauge transformations known up to sign

A gauge transformation acts on forms by conjugation, so it and its negative act alike, and only
its class up to sign matters.  Allowing this ambiguity brings in the twists by characters of the
fundamental group.

## Main definitions

* `FurtherProofs.PropertyP.IsSignedField J q S w`: the function `w` is twisted up to a sign, and
  on the set `S` it is smooth up to a sign.

## Main results

* `FurtherProofs.PropertyP.IsSignedField.comp`: the pullback along an equivariant map.
* `FurtherProofs.PropertyP.IsSignedField.extend_of_isPart`: the extension from a part to the
  piece that contains it.
-/

open scoped Topology Quaternion ContDiff Manifold
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs
namespace PropertyP

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {B : Type*} [TopologicalSpace B]
  {J : ModelWithCorners ℝ A B} {P : Type*} [TopologicalSpace P] [ChartedSpace B P]

variable {A' : Type*} [NormedAddCommGroup A'] [NormedSpace ℝ A'] {B' : Type*} [TopologicalSpace B']
  {J' : ModelWithCorners ℝ A' B'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace B' M']

variable (J) in
/-- The function `w` has values of norm one, satisfies the twisting rule for `q` up to a sign, and
around every point of `S` equals, up to a sign, some function that is smooth at the point. -/
structure IsSignedField {L : Type*} [Group L] [MulAction L P]
    (q : L → ℍ[ℝ]) (S : Set P) (w : P → ℍ[ℝ]) : Prop where
  norm_eq_one : ∀ p : P, ‖w p‖ = 1
  smul : ∀ (l : L) (p : P),
    w (l • p) = q l * w p * (q l)⁻¹ ∨ w (l • p) = -(q l * w p * (q l)⁻¹)
  exists_contMDiffAt : ∀ p : P, p ∈ S →
    ∃ v : P → ℍ[ℝ], ContMDiffAt J 𝓘(ℝ, ℍ[ℝ]) ∞ v p ∧ ∀ᶠ z in 𝓝 p, w z = v z ∨ w z = -v z

theorem IsSignedField.comp {L : Type*} [Group L] [MulAction L P]
    [MulAction L M'] {c : L → ℍ[ℝ]} {S : Set P} {w : P → ℍ[ℝ]}
    (hu : IsSignedField J c S w) {f : M' → P} {T : Set M'} (hk : ContMDiff J' J ∞ f)
    (hkL : ∀ (l : L) a, f (l • a) = l • f a) (hT : MapsTo f T S) :
    IsSignedField J' c T (w ∘ f) := by
  refine ⟨fun a => hu.norm_eq_one (f a), fun l a => ?_, fun a ha => ?_⟩
  · simpa only [Function.comp_apply, hkL] using hu.smul l (f a)
  · obtain ⟨v, hv, hvs⟩ := hu.exists_contMDiffAt (f a) (hT ha)
    have near := (hk.continuous.tendsto a).eventually hvs
    exact ⟨v ∘ f, hv.comp a (hk a), near⟩

/-- A field on a part which is `±1` away from a compact set extends to the whole piece, with the
value `1` at the points outside the part. -/
theorem IsSignedField.extend_of_isPart {L : Type} [Group L]
    {c : L → ℍ[ℝ]} {Q R : Piece L c} {S : Set Q} {u : Q → ℍ[ℝ]}
    (hu : IsSignedField (𝓡 4) c S u) {j : Q → R} (hj : Piece.IsPart j) {K : Set Q}
    (hK : IsCompact K) (huK : ∀ a ∉ K, u a = 1 ∨ u a = -1) :
    IsSignedField (𝓡 4) c (j '' Sᶜ)ᶜ (extend j u 1) := by
  have inside : ∀ a, extend j u 1 (j a) = u a := hj.injective.extend_apply u 1
  have outside : ∀ b, b ∉ range j → extend j u 1 b = 1 := by
    intro b hb
    calc extend j u 1 b = (1 : R → ℍ[ℝ]) b := extend_apply' _ _ _ hb
      _ = 1 := rfl
  refine ⟨fun b => ?_, fun l b => ?_, fun b hbS => ?_⟩
  · rcases Classical.em (b ∈ range j) with ⟨a, rfl⟩ | hb
    · exact (congrArg norm (inside a)).trans (hu.norm_eq_one a)
    · simp only [outside b hb, norm_one]
  · rcases Classical.em (b ∈ range j) with ⟨a, rfl⟩ | hb
    · simpa only [← hj.map_smul, inside] using hu.smul l a
    · -- The group preserves the complement of the part, and conjugation fixes `1`.
      have hlb : l • b ∉ range j := fun ⟨a, ha⟩ =>
        hb ⟨l⁻¹ • a, by rw [hj.map_smul, ha, inv_smul_smul]⟩
      have hnorm : ‖c l‖ = 1 := by rw [Q.isTwist.norm_eq_one]
      have hc : c l ≠ 0 := norm_ne_zero_iff.1 (hnorm.trans_ne one_ne_zero)
      refine .inl ((outside _ hlb).trans ?_)
      rw [outside _ hb, mul_one, mul_inv_cancel₀ hc]
  · rcases Classical.em (b ∈ range j) with ⟨a, rfl⟩ | hb
    · have ha : a ∈ S := not_not.1 fun h => hbS ⟨a, h, rfl⟩
      obtain ⟨v, hv, hvs⟩ := hu.exists_contMDiffAt a ha
      refine ⟨extend j v 1, ?_, ?_⟩
      · refine (hj.isLocalDiffeomorph a).contMDiffAt_comp_iff.1 (hv.congr_of_eventuallyEq ?_)
        exact Filter.Eventually.of_forall fun z => hj.injective.extend_apply v 1 z
      · simpa only [← hj.isOpenEmbedding.map_nhds_eq, eventually_map, inside,
          hj.injective.extend_apply v] using hvs
    · -- Near such a point the image of `K` is absent, and we compare with the constant `1`.
      have hclosed : IsClosed (j '' K) := (hK.image hj.contMDiff.continuous).isClosed
      have hbK : b ∈ (j '' K)ᶜ := fun h => hb (image_subset_range j K h)
      have hnear : (j '' K)ᶜ ∈ 𝓝 b := hclosed.isOpen_compl.mem_nhds hbK
      refine ⟨fun _ => 1, contMDiffAt_const, ?_⟩
      filter_upwards [hnear] with z hzK
      rcases Classical.em (z ∈ range j) with ⟨a, rfl⟩ | hz
      · simpa only [inside] using huK a fun h => hzK ⟨a, h, rfl⟩
      · exact .inl (outside z hz)

end PropertyP
end FurtherProofs
