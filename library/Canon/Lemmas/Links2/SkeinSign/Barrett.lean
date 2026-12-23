/-
The signs of framed links given by spin structures are sign functions.
-/
import Canon.Lemmas.Links2.SpinSign.ConnectedSign
import Canon.Lemmas.Links2.SpinSign.Crossing
import Canon.Lemmas.Links2.SpinSign.Isotopy
import Canon.Lemmas.Links2.SpinSign.TrivialUnion
import Canon.Published2.SkeinSign.Basic

/-!
# Barrett's theorem on signs

By Barrett's theorem the sign of framed links given by a spin structure of an oriented 3-manifold is
the same for isotopic links, changes when a crossing is smoothed, does not change when a trivial
framed knot is added, and is multiplicative for disjoint unions.

## Main statements

* `Manifold.RigidSpinStructure.isSignFunction_sign`: Barrett's theorem.
* `Published2.SkeinSign.isBarrettSign_iff_exists_spinSign`,
  `Published2.SkeinSign.isBarrettSign_iff_exists_sign`,
  `Published2.SkeinSign.IsBarrettSign.isSignFunction`: the Barrett signs of a connected manifold.
-/

open Module Manifold
open scoped Manifold ContDiff
open Skein Published2.Links.FrameSign

namespace Published2.SkeinSign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M}

/-- **Barrett's theorem.** The sign of framed links for a spin structure is the same for isotopic
framed links, changes when a crossing is smoothed, does not change when a trivial framed knot is
added, and is multiplicative for disjoint unions. -/
theorem _root_.Manifold.RigidSpinStructure.isSignFunction_sign (h : 3 = finrank ℝ E)
    (σ : RigidSpinStructure o) : IsSignFunction o (σ.sign : FramedLink I M → ℤˣ) where
  eq_of_isotopic _ _ := RigidSpinStructure.sign_eq_of_isotopic h
  eq_neg_of_smoothing _ _ _ := RigidSpinStructure.sign_skeinTriple h
  eq_of_trivialUnion _ _ := RigidSpinStructure.sign_trivialUnion h
  eq_mul_of_union _ _ _ := RigidSpinStructure.sign_union h

variable [ConnectedSpace M] {s : FramedLink I M → ℤˣ}

/-- A Barrett sign is the sign given by a spin structure, and the manifold has dimension `3`. -/
theorem isBarrettSign_iff_exists_spinSign : IsBarrettSign o s ↔ 3 = finrank ℝ E ∧
    ∃ (p₀ : OrientedFrameBundle o) (σ : SpinStructureB o p₀), spinSign σ = s := by
  constructor
  · rintro ⟨p₀, σ, hσ⟩
    obtain ⟨n, b, hb, hL⟩ := (∅ : FramedLink I M).exists_bands
    obtain ⟨-, h, -⟩ := hσ ∅ n b hb hL
    refine ⟨h, p₀, σ, funext fun L => ?_⟩
    obtain ⟨n, b, hb, hL⟩ := L.exists_bands
    exact ((isSpinSign_iff_eq_spinSign h hb hL _).1 (hσ L n b hb hL)).symm
  · rintro ⟨h, p₀, σ, rfl⟩
    exact ⟨p₀, σ, fun L n b hb hL => isSpinSign_spinSign h hb hL⟩

/-- The Barrett signs are the signs for spin structures in rigid form. -/
theorem isBarrettSign_iff_exists_sign : IsBarrettSign o s ↔ 3 = finrank ℝ E ∧
    ∃ σ : RigidSpinStructure o, (σ.sign : FramedLink I M → ℤˣ) = s := by
  rw [isBarrettSign_iff_exists_spinSign]
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · rintro ⟨p₀, σ, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨σ, rfl⟩
    have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (h ▸ three_pos)
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨p₀, -⟩ := OrientedFrameBundle.exists_proj_eq o (h ▸ three_pos) x
    exact ⟨p₀, _, spinSign_spinStructure h σ⟩

/-- A Barrett sign is a sign function. -/
theorem IsBarrettSign.isSignFunction (hs : IsBarrettSign o s) : IsSignFunction o s := by
  obtain ⟨h, σ, rfl⟩ := isBarrettSign_iff_exists_sign.1 hs
  exact σ.isSignFunction_sign h

end Published2.SkeinSign
