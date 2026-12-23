/-
Paths of families that are pulled back from one path.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Moved

/-!
# Pulled back paths

Along a path a moved family is the pullback of the family by the motion's inverse in space-time.
Pullbacks compose, and two paths that are pulled back from one by the same map agree, so a family
moved twice agrees with the family moved by the composite.

## Main definitions and results

* `LevelFamily.IsPulled`, `LevelFamily.IsPulled.trans`, `LevelFamily.IsPulled.agreeAlong`;
* `LevelFamily.isPulled_moved`: moved paths are pulled back.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {Q Q' Q'' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup Q']
  [NormedSpace ℝ Q'] [NormedAddCommGroup Q''] [NormedSpace ℝ Q''] {W : LevelFamily Q}
  {W' : LevelFamily Q'} {W'' : LevelFamily Q''} {γ : ℝ → Q} {γ' : ℝ → Q'} {γ'' : ℝ → Q''}
  {Ψ Ψ' : R3 × ℝ → R3 × ℝ}

/-- Along `γ'` the levels and equations of `W'` are those of `W` along `γ` after the map `Ψ` of
space-time. -/
def IsPulled (W' : LevelFamily Q') (γ' : ℝ → Q') (W : LevelFamily Q) (γ : ℝ → Q)
    (Ψ : R3 × ℝ → R3 × ℝ) : Prop :=
  ∀ z, pathPoint γ' z ∈ W'.carrier → DifferentiableAt ℝ Ψ z ∧ pathPoint γ (Ψ z) ∈ W.carrier ∧
    ∀ U' g', W'.IsEquation U' g' → pathPoint γ' z ∈ U' →
      ∃ U g, W.IsEquation U g ∧ pathPoint γ (Ψ z) ∈ U ∧
        g' ∘ pathPoint γ' =ᶠ[𝓝 z] (g ∘ pathPoint γ) ∘ Ψ

/-- Pullbacks compose. -/
theorem IsPulled.trans (h' : IsPulled W'' γ'' W' γ' Ψ') (h : IsPulled W' γ' W γ Ψ) :
    IsPulled W'' γ'' W γ (Ψ ∘ Ψ') := by
  intro z hz
  obtain ⟨hd', hm', he'⟩ := h' z hz
  obtain ⟨hd, hm, he⟩ := h _ hm'
  refine ⟨hd.comp z hd', hm, fun U'' g'' hg'' hU'' => ?_⟩
  obtain ⟨U', g', hg', hU', e'⟩ := he' U'' g'' hg'' hU''
  obtain ⟨U, g, hg, hU, e⟩ := he U' g' hg' hU'
  exact ⟨U, g, hg, hU, e'.trans (e.comp_tendsto hd'.continuousAt)⟩

/-- Only the germs of the map on the levels matter. -/
theorem IsPulled.congr (h : IsPulled W' γ' W γ Ψ)
    (he : ∀ z, pathPoint γ' z ∈ W'.carrier → Ψ' =ᶠ[𝓝 z] Ψ) : IsPulled W' γ' W γ Ψ' := by
  intro z hz
  obtain ⟨hd, hm, hq⟩ := h z hz
  have e := he z hz
  refine ⟨hd.congr_of_eventuallyEq e, by rwa [e.self_of_nhds], fun U' g' hg' hU' => ?_⟩
  obtain ⟨U, g, hg, hU, eg⟩ := hq U' g' hg' hU'
  exact ⟨U, g, hg, by rwa [e.self_of_nhds], eg.trans (e.fun_comp (g ∘ pathPoint γ)).symm⟩

/-- Two paths pulled back from one by one map agree. -/
theorem IsPulled.agreeAlong (h₁ : IsPulled W' γ' W γ Ψ) (h₂ : IsPulled W'' γ'' W γ Ψ)
    (hγ : ContDiff ℝ ∞ γ)
    (hcar : ∀ z, pathPoint γ'' z ∈ W''.carrier ↔ pathPoint γ' z ∈ W'.carrier) :
    AgreeAlong W' γ' W'' γ'' := by
  refine ⟨hcar, fun z hz U' g' U'' g'' hg' hg'' hU' hU'' a b ha hb => ?_⟩
  obtain ⟨hd, hm, he₁⟩ := h₁ z hz
  obtain ⟨-, -, he₂⟩ := h₂ z ((hcar z).2 hz)
  obtain ⟨U₁, g₁, hg₁, hU₁, e₁⟩ := he₁ U' g' hg' hU'
  obtain ⟨U₂, g₂, hg₂, hU₂, e₂⟩ := he₂ U'' g'' hg'' hU''
  have hrule : ∀ U g, W.IsEquation U g → pathPoint γ (Ψ z) ∈ U → ∀ v,
      fderiv ℝ ((g ∘ pathPoint γ) ∘ Ψ) z v =
        fderiv ℝ g (pathPoint γ (Ψ z))
          ((fderiv ℝ Ψ z v).2 • deriv γ (Ψ z).2, (fderiv ℝ Ψ z v).1) := by
    intro U g hg hU v
    obtain ⟨hUo, hgs, -, -⟩ := W.isEquation' U g hg
    rw [fderiv_comp z (((hgs.contDiffAt (hUo.mem_nhds hU)).differentiableAt (by simp)).comp _
      ((contDiff_pathPoint hγ).differentiable (by simp) _)) hd, ContinuousLinearMap.comp_apply,
      fderiv_comp_pathPoint hγ hg hU]
  rw [e₁.fderiv_eq, hrule U₁ g₁ hg₁ hU₁] at ha hb
  rw [e₂.fderiv_eq, hrule U₂ g₂ hg₂ hU₂, hrule U₂ g₂ hg₂ hU₂]
  exact W.compatible' U₁ g₁ U₂ g₂ hg₁ hg₂ _ hm hU₁ hU₂ _ _ ha hb

variable {G : Motion} {D : Set ℝ} {hD : IsOpen D}
  {hA : ∀ u ∈ D, ∀ q ∈ W.dom, ∀ y, (q, y) ∈ W.carrier → (u, y) ∈ G.source}

/-- A moved path is pulled back by the inverse of the motion. -/
theorem isPulled_moved {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (T : ℝ → Q) :
    IsPulled (moved W G D hD hA) (fun t => (r t, T t)) W T
      fun z => (G.inv (r z.2, z.1), z.2) := by
  rintro z ⟨hO, hW⟩
  refine ⟨?_, hW, ?_⟩
  · have hi : DifferentiableAt ℝ G.inv (r z.2, z.1) :=
      (G.inv_local hO).2.differentiableAt (by simp)
    exact (hi.comp z (f := fun w : R3 × ℝ => (r w.2, w.1))
      (((hr.differentiable (by simp) _).comp z differentiableAt_snd).prodMk
        differentiableAt_fst)).prodMk differentiableAt_snd
  · rintro _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨-, hU⟩
    exact ⟨U, g, hg, hU, Eventually.of_forall fun _ => rfl⟩

end Lasagna.GlTwo.LevelFamily

end
