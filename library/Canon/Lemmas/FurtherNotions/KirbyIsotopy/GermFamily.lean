/-
Families of band germs are composed and run backwards.
-/
import Canon.Lemmas.Skein.Fibred.Shadow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth families of band germs

Band germs that are joined by a chain of smooth families of band germs, run in either direction,
are joined by one smooth family.

## Main definitions

* `FurtherNotions.KirbyIsotopy.GermIsotopic I g g'`: a smooth family of band germs joins `g` and `g'`.

## Main results

* `FurtherNotions.KirbyIsotopy.germIsotopic_of_eqvGen`: chains of families.
* `FurtherNotions.KirbyIsotopy.GermIsotopic.image`: images under an embedding.
-/

open Set Filter Topology Skein Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {G G' : ℝ → Fin n → ℝ × ℝ → M}

/-- A constant family of band germs is smooth. -/
theorem isGermFamily_const {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) :
    IsGermFamily I fun _ : ℝ => g :=
  ⟨fun i => (hg.1 i).comp contDiff_snd.contMDiff, fun _ _ => hg⟩

/-- A family of band germs with another parameter. -/
theorem isGermFamily_comp (hG : IsGermFamily I G) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (h : MapsTo τ (Icc 0 1) (Icc 0 1)) : IsGermFamily I fun u => G (τ u) :=
  ⟨fun i => (hG.1 i).comp
    ((hτ.comp contDiff_fst).prodMk contDiff_snd).contMDiff, fun _ hu => hG.2 _ (h hu)⟩

/-- Two families of band germs, the second of which begins at the end of the first, are joined to
one family. -/
theorem exists_isGermFamily_trans (hG : IsGermFamily I G) (hG' : IsGermFamily I G')
    (h : G 1 = G' 0) : ∃ K, IsGermFamily I K ∧ K 0 = G 0 ∧ K 1 = G' 1 := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  let K : ℝ → Fin n → ℝ × ℝ → M := fun u =>
    if u ≤ 1 / 2 then G (Real.smoothTransition (3 * u)) else G' (Real.smoothTransition (3 * u - 2))
  have h1 : ∀ u < 2 / 3, K u = G (Real.smoothTransition (3 * u)) := fun u hu => by
    by_cases hu' : u ≤ 1 / 2
    · exact if_pos hu'
    · rw [Real.smoothTransition.one_of_one_le (by linarith), h]
      exact (if_neg hu').trans
        (by rw [Real.smoothTransition.zero_of_nonpos (by linarith)])
  have h2 : ∀ u > 1 / 3, K u = G' (Real.smoothTransition (3 * u - 2)) := fun u hu => by
    by_cases hu' : u ≤ 1 / 2
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), ← h]
      exact (if_pos hu').trans
        (by rw [Real.smoothTransition.one_of_one_le (by linarith)])
    · exact if_neg hu'
  have hm : ∀ x : ℝ, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have c1 := isGermFamily_comp hG (hτ.comp (contDiff_const.mul contDiff_id : ContDiff ℝ ∞
    fun u : ℝ => 3 * u)) fun u _ => hm _
  have c2 := isGermFamily_comp hG' (hτ.comp ((contDiff_const.mul contDiff_id).sub contDiff_const :
    ContDiff ℝ ∞ fun u : ℝ => 3 * u - 2)) fun u _ => hm _
  refine ⟨K, ⟨fun i q => ?_, fun u hu => ?_⟩, ?_, ?_⟩
  · rcases lt_or_ge q.1 (2 / 3) with hq | hq
    · refine (c1.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt continuousAt_const hq] with z hz
      rw [h1 z.1 hz]
      rfl
    · refine (c2.1 i q).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_const.eventually_lt continuous_fst.continuousAt
        (show 1 / 3 < q.1 by linarith)] with z hz
      rw [h2 z.1 hz]
      rfl
  · rcases lt_or_ge u (2 / 3) with hu' | hu'
    · rw [h1 u hu']
      exact hG.2 _ (hm _)
    · rw [h2 u (by linarith)]
      exact hG'.2 _ (hm _)
  · rw [h1 0 (by norm_num), Real.smoothTransition.zero_of_nonpos (by norm_num)]
  · rw [h2 1 (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]

variable (I) in
/-- The band germs `g` and `g'` are joined by a smooth family of band germs. -/
def GermIsotopic (g g' : Fin n → ℝ × ℝ → M) : Prop :=
  ∃ G, IsGermFamily I G ∧ G 0 = g ∧ G 1 = g'

namespace GermIsotopic

variable {g g' g'' : Fin n → ℝ × ℝ → M}

/-- Band germs are joined to themselves. -/
theorem refl (hg : IsBandGerm I g) : GermIsotopic I g g :=
  ⟨_, isGermFamily_const hg, rfl, rfl⟩

/-- A smooth family of band germs may be run backwards. -/
theorem symm (h : GermIsotopic I g g') : GermIsotopic I g' g := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  exact ⟨fun u => G (1 - u), isGermFamily_comp hG (contDiff_const.sub contDiff_id) fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simp, by simp⟩

/-- Two smooth families of band germs with a common end are joined to one. -/
theorem trans (h : GermIsotopic I g g') (h' : GermIsotopic I g' g'') : GermIsotopic I g g'' := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  obtain ⟨G', hG', h0, rfl⟩ := h'
  exact exists_isGermFamily_trans hG hG' h0.symm

/-- The beginning of a smooth family of band germs consists of band germs. -/
theorem isBandGerm_left (h : GermIsotopic I g g') : IsBandGerm I g := by
  obtain ⟨G, hG, rfl, -⟩ := h
  exact hG.2 0 (by simp)

/-- The end of a smooth family of band germs consists of band germs. -/
theorem isBandGerm_right (h : GermIsotopic I g g') : IsBandGerm I g' :=
  h.symm.isBandGerm_left

end GermIsotopic

/-- **Chains of families of band germs** may be replaced by one family. -/
theorem germIsotopic_of_eqvGen {g g' : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g)
    (h : Relation.EqvGen (GermIsotopic I) g g') : GermIsotopic I g g' := by
  have key : g = g' ∨ GermIsotopic I g g' := by
    clear hg
    induction h with
    | rel g g' h => exact Or.inr h
    | refl g => exact Or.inl rfl
    | symm g g' _ ih => exact ih.imp Eq.symm GermIsotopic.symm
    | trans g g' g'' _ _ ih ih' =>
      rcases ih with rfl | h
      · exact ih'
      · exact Or.inr (ih'.elim (fun e => e ▸ h) h.trans)
  exact key.elim (fun e => e ▸ .refl hg) id

section Image

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [BoundarylessManifold J N] {f : M → N}

/-- An embedding carries band germs to band germs. -/
theorem isBandGerm_image {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) (hf : ContMDiff I J ∞ f)
    (hi : Function.Injective f) (hd : ∀ x, Function.Injective (mfderiv I J f x)) :
    IsBandGerm J fun i q => f (g i q) := by
  refine ⟨fun i => hf.comp (hg.1 i), fun i s t => congrArg f (hg.2.1 i s t), fun i s => ?_,
    fun i j s s' h => hg.2.2.2.1 i j s s' (hi h), fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  have e : mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun q => f (g i q)) (s, 0) =
      (mfderiv I J f (g i (s, 0))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)) :=
    mfderiv_comp _ (hf.mdifferentiable (by simp) _) ((hg.1 i).mdifferentiable (by simp) _)
  rw [e]
  exact (hd _).comp (hg.2.2.1 i s)

/-- An embedding carries isotopic band germs to isotopic ones. -/
theorem GermIsotopic.image {g g' : Fin n → ℝ × ℝ → M} (h : GermIsotopic I g g')
    (hf : ContMDiff I J ∞ f) (hi : Function.Injective f)
    (hd : ∀ x, Function.Injective (mfderiv I J f x)) :
    GermIsotopic J (fun i q => f (g i q)) fun i q => f (g' i q) := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  exact ⟨fun u i q => f (G u i q), ⟨fun i => hf.comp (hG.1 i),
    fun u hu => isBandGerm_image (hG.2 u hu) hf hi hd⟩, rfl, rfl⟩

end Image

end FurtherNotions.KirbyIsotopy

end
