/-
A continuous height on a sutured manifold without tori.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SuturedHomeomorph
import Canon.Lemmas.Sutured.BoundaryHeight
import Canon.Lemmas.Sutured.CollarLift

/-!
# The height of a sutured manifold

A sutured manifold without tori has a continuous height between `-1` and `1` that is `1` just on
`R₊` and `-1` just on `R₋`, and that depends on the annuli on the coordinate across them only.

## Main definition

* `InstantonKnot.IsHeight γ f g`: such a height `f` and its form `g` on the annuli.

## Main results

* `InstantonKnot.exists_isHeight`
* `InstantonKnot.exists_isHeight_eq`: on the annuli the height may be the coordinate across them.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The function `f` is a height of the sutured manifold, and `g` is its form on the annuli. -/
structure IsHeight (γ : SuturedManifold o) (f : M → ℝ) (g : ℝ → ℝ) : Prop where
  continuous : Continuous f
  continuous' : Continuous g
  neg_one_le : ∀ x, -1 ≤ f x
  neg_one_le' : ∀ t, -1 ≤ g t
  eq_one_iff : ∀ x, f x = 1 ↔ x ∈ γ.rPlus
  eq_neg_one_iff : ∀ x, f x = -1 ↔ x ∈ γ.rMinus
  eq_one_iff' : ∀ t ∈ Icc (-1 : ℝ) 1, g t = 1 ↔ t = 1
  eq_neg_one_iff' : ∀ t ∈ Icc (-1 : ℝ) 1, g t = -1 ↔ t = -1
  apply_collar : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, f (γ.collar i (z, t)) = g t

/-- A homeomorphism of sutured manifolds carries heights along. -/
theorem IsHeight.comp_symm {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
    {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {f : M → ℝ} {g : ℝ → ℝ}
    (h : IsHeight γ f g) {μ : M ≃ₜ M'} {e : Fin γ.numAnnuli ≃ Fin γ'.numAnnuli}
    {r : Fin γ.numAnnuli → Circle ≃ₜ Circle} (hμ : IsSuturedHomeomorph γ γ' μ e r) :
    IsHeight γ' (f ∘ μ.symm) g where
  continuous := h.continuous.comp μ.symm.continuous
  continuous' := h.continuous'
  neg_one_le _ := h.neg_one_le _
  neg_one_le' := h.neg_one_le'
  eq_one_iff x := by
    rw [Function.comp_apply, h.eq_one_iff, ← hμ.apply_mem_rPlus, μ.apply_symm_apply]
  eq_neg_one_iff x := by
    rw [Function.comp_apply, h.eq_neg_one_iff, ← hμ.apply_mem_rMinus, μ.apply_symm_apply]
  eq_one_iff' := h.eq_one_iff'
  eq_neg_one_iff' := h.eq_neg_one_iff'
  apply_collar j z t ht := by
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨w, rfl⟩ := (r i).surjective z
    rw [← hμ.apply_collar i w t ht, Function.comp_apply, μ.symm_apply_apply,
      h.apply_collar i w t ht]

/-- The profile is strictly between its extremes inside. -/
theorem rise_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : Profile.rise t ∈ Ioo (-1 : ℝ) 1 := by
  have h0 := Real.smoothTransition.pos_of_pos (show 0 < (t + 1) / 2 by linarith [ht.1])
  have h1 := Real.smoothTransition.lt_one_of_lt_one (show (t + 1) / 2 < 1 by linarith [ht.2])
  constructor <;> unfold Profile.rise <;> linarith

/-- A sutured manifold without tori has a height that is the standard profile on the annuli. -/
theorem exists_isHeight_rise (hT : γ.tori = ∅) :
    ∃ f, IsHeight γ f Profile.rise ∧ ∀ x, f x ≤ 1 := by
  obtain ⟨f, -, c, T, δ, hδ, -, -, hc0, -, hT', -, -, hfc, hf, -, ⟨hm, hp, -⟩, hf1, hi, -⟩ :=
    γ.exists_boundaryHeight_collar hT
  have ha : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, f (γ.collar i (z, t)) = Profile.rise t := by
    intro i z t ht
    have h := hfc (Manifold.halfLineMk 0) (γ.collarToBoundary i (z, t)) (by simpa using hδ)
    rw [hc0, hT'] at h
    have h1 : |t| ≤ 3 / 2 := (abs_le.2 ht).trans (by norm_num)
    simpa [collarHeight, Profile.saturate_of_abs_le h1, SuturedManifold.collarToBoundary] using h
  have hb : ∀ x, x ∈ (𝓡∂ 3).interior M ∨ x ∈ γ.rPlus ∨ x ∈ γ.rMinus ∨
      ∃ i z, ∃ t ∈ Ioo (-1 : ℝ) 1, γ.collar i (z, t) = x := fun x => by
    rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · exact .inl hx
    · rcases γ.boundary_eq.subset hx with ((h | h) | h) | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact absurd (hT ▸ h) (notMem_empty x)
      · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 h
        exact .inr (.inr (.inr ⟨i, z, t, ht, he⟩))
  have hr : ∀ x, x ∉ γ.rPlus → x ∉ γ.rMinus → f x ∈ Ioo (-1 : ℝ) 1 := fun x h1 h2 => by
    rcases hb x with h | h | h | ⟨i, z, t, ht, rfl⟩
    · exact hi x h
    · exact absurd h h1
    · exact absurd h h2
    · exact ha i z t (Ioo_subset_Icc_self ht) ▸ rise_mem_Ioo ht
  refine ⟨f, ⟨hf.continuous, Profile.contDiff_rise.continuous, fun x => (hf1 x).1,
    fun t => (abs_le.1 (Profile.abs_rise_le t)).1, fun x => ⟨fun h => ?_, hp x⟩,
    fun x => ⟨fun h => ?_, hm x⟩, fun t ht => ⟨fun h => ?_, fun h => ?_⟩,
    fun t ht => ⟨fun h => ?_, fun h => ?_⟩, ha⟩, fun x => (hf1 x).2⟩
  · by_contra h1
    by_cases h2 : x ∈ γ.rMinus
    · linarith [hm x h2]
    · exact (hr x h1 h2).2.ne h
  · by_contra h1
    by_cases h2 : x ∈ γ.rPlus
    · linarith [hp x h2]
    · exact (hr x h2 h1).1.ne' h
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h1 | h1 | h1
    · rw [h1, Profile.rise_of_le le_rfl] at h
      norm_num at h
    · exact h1
    · exact absurd h (rise_mem_Ioo h1).2.ne
  · exact Profile.rise_of_ge h.ge
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h1 | h1 | h1
    · exact h1
    · rw [h1, Profile.rise_of_ge le_rfl] at h
      norm_num at h
    · exact absurd h (rise_mem_Ioo h1).1.ne'
  · exact Profile.rise_of_le h.le

/-- A sutured manifold without tori has a height. -/
theorem exists_isHeight (hT : γ.tori = ∅) : ∃ f g, IsHeight γ f g :=
  (exists_isHeight_rise hT).imp fun _ h => ⟨_, h.1⟩

/-- A sutured manifold without tori has a height that is, on the annuli, the coordinate across
them. -/
theorem exists_isHeight_eq (hT : γ.tori = ∅) :
    ∃ f g, IsHeight γ f g ∧ (∀ t ∈ Icc (-1 : ℝ) 1, g t = t) ∧ ∀ x, f x ≤ 1 := by
  obtain ⟨f, h, h1⟩ := exists_isHeight_rise hT
  obtain ⟨φ, hφ⟩ := exists_riseHomeomorph
  have h0 : (-1 : ℝ) ≤ 1 := by norm_num
  have hg : ∀ t ∈ Icc (-1 : ℝ) 1, (projIcc (-1 : ℝ) 1 h0 t : ℝ) = t := fun t ht =>
    congrArg Subtype.val (projIcc_of_mem h0 ht)
  have hρ : ∀ t ∈ Icc (-1 : ℝ) 1, (φ.symm (projIcc (-1) 1 h0 (Profile.rise t)) : ℝ) = t :=
    fun t ht => by
      rw [← hφ ⟨t, ht⟩, projIcc_val, φ.symm_apply_apply]
  have hf : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1,
      ((φ.symm (projIcc (-1) 1 h0 (f x)) : ℝ) = t ↔ f x = Profile.rise t) := fun x t ht => by
    refine ⟨fun h2 => ?_, fun h2 => h2 ▸ hρ t ht⟩
    have h3 : φ.symm (projIcc (-1) 1 h0 (f x)) = ⟨t, ht⟩ := Subtype.ext h2
    rw [φ.symm_apply_eq, projIcc_of_mem h0 ⟨h.neg_one_le x, h1 x⟩] at h3
    exact (congrArg Subtype.val h3).trans (hφ _)
  refine ⟨fun x => φ.symm (projIcc (-1) 1 h0 (f x)), fun t => projIcc (-1) 1 h0 t,
    ⟨?_, ?_, fun x => (φ.symm _).2.1, fun t => (projIcc (-1) 1 h0 t).2.1, fun x => ?_, fun x => ?_,
      fun t ht => by rw [hg t ht], fun t ht => by rw [hg t ht], fun i z t ht => ?_⟩, hg,
    fun x => (φ.symm _).2.2⟩
  · exact continuous_subtype_val.comp (φ.symm.continuous.comp
      (continuous_projIcc.comp h.continuous))
  · exact continuous_subtype_val.comp continuous_projIcc
  · rw [hf x 1 (by norm_num), Profile.rise_of_ge le_rfl, h.eq_one_iff]
  · rw [hf x (-1) (by norm_num), Profile.rise_of_le le_rfl, h.eq_neg_one_iff]
  · rw [h.apply_collar i z t ht, hρ t ht, hg t ht]

end FurtherProofs.InstantonKnot
