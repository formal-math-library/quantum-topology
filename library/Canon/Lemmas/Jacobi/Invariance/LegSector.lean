/-
The sectors of a face at which all the legs run together.
-/
import Canon.Lemmas.Jacobi.Invariance.AnchorChange
import Canon.Lemmas.Jacobi.Invariance.FaceChange
import Canon.Lemmas.Jacobi.Invariance.FaceWeight

/-!
# The sectors where all the legs run together

A face at a component with all the legs has one sector for each leg that comes first on the
screen.  The logarithm of the distance between the outermost legs is a gauge of the face, and a
change of variables reads the face from any of its legs.

## Main definitions

* `Jacobi.Invariance.Face.spanGauge`, `Jacobi.Invariance.Face.legSector`

## Main results

* `Jacobi.Invariance.Face.isGauge_spanGauge`
* `Jacobi.Invariance.Face.exists_anchorMap`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance.Face

open Convergence renaming Space → Vec
open Convergence (Config)

variable {t s : ℕ} (F : Face t s)

/-- The logarithm of the distance between the outermost legs on the screen. -/
def spanGauge (c : Config t s) : ℝ :=
  Real.log ((⨆ l, F.legOffset c l) - ⨅ l, F.legOffset c l)

/-- The screens with the legs in order from the leg `g` on. -/
def legSector (g : Fin s) : Set (Config t s) :=
  {c | StrictMono fun i => F.legOffset c (i + g)}

theorem spanGauge_eq {c : Config t s} {a b : Fin s} (ha : ∀ l, F.legOffset c l ≤ F.legOffset c a)
    (hb : ∀ l, F.legOffset c b ≤ F.legOffset c l) :
    F.spanGauge c = Real.log (F.legOffset c a - F.legOffset c b) := by
  have : Nonempty (Fin s) := ⟨a⟩
  rw [spanGauge, le_antisymm (ciSup_le ha) (le_ciSup (Finite.bddAbove_range _) a),
    le_antisymm (ciInf_le (Finite.bddBelow_range _) b) (le_ciInf hb)]

theorem continuous_legOffset (l : Fin s) : Continuous fun c : Config t s => F.legOffset c l := by
  by_cases h : Sum.inr l ∈ F.moving <;> simp only [legOffset, h, if_true, if_false] <;> fun_prop

theorem contDiff_legOffset (l : Fin s) : ContDiff ℝ ∞ fun c : Config t s => F.legOffset c l := by
  by_cases h : Sum.inr l ∈ F.moving <;> simp only [legOffset, h, if_true, if_false] <;> fun_prop

theorem legOffset_scale (μ : ℝ) (c : Config t s) (l : Fin s) :
    F.legOffset (F.scale μ c) l = μ * F.legOffset c l := by
  by_cases h : Sum.inr l ∈ F.moving <;> simp [legOffset, scale, h]

variable {F}

theorem screen_leg (l : Fin s) (γ : ℝ → Vec) (c : Config t s) :
    F.screen γ c (Sum.inr l) = F.legOffset c l • deriv γ (F.baseParam c) := by
  by_cases h : Sum.inr l ∈ F.moving <;> simp [screen, legOffset, h]

/-- The colliding legs have distinct offsets on the screen. -/
theorem legOffset_injective (hall : ∀ l : Fin s, Sum.inr l ∈ F.A) {γ : ℝ → Vec} {c : Config t s}
    (hc : c ∈ F.domain γ) : Function.Injective (F.legOffset c) := fun a b h =>
  Sum.inr_injective (hc.1 (hall a) (hall b) (by rw [screen_leg a, screen_leg b, h]))

/-- The logarithm of the span of the legs is a gauge. -/
theorem isGauge_spanGauge (hs : 2 ≤ s) (hall : ∀ l : Fin s, Sum.inr l ∈ F.A) (γ : ℝ → Vec) :
    F.IsGauge γ F.spanGauge := by
  have : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.2 hs
  have key : ∀ c ∈ F.domain γ, ∃ a b, F.legOffset c b < F.legOffset c a ∧
      (∀ l, l ≠ a → F.legOffset c l < F.legOffset c a) ∧
      ∀ l, l ≠ b → F.legOffset c b < F.legOffset c l := fun c hc => by
    have hinj := legOffset_injective hall hc
    obtain ⟨a, ha⟩ := Finite.exists_max (F.legOffset c)
    obtain ⟨b, hb⟩ := Finite.exists_min (F.legOffset c)
    have h1 : ∀ l, l ≠ a → F.legOffset c l < F.legOffset c a :=
      fun l hl => (ha l).lt_of_ne (hinj.ne hl)
    refine ⟨a, b, ?_, h1, fun l hl => (hb l).lt_of_ne (hinj.ne hl).symm⟩
    obtain ⟨l, hl⟩ := exists_ne a
    exact (hb l).trans_lt (h1 l hl)
  refine ⟨fun c hc => ?_, fun c hc μ hμ => ?_⟩
  · obtain ⟨a, b, hab, ha, hb⟩ := key c hc
    have hev : F.spanGauge =ᶠ[𝓝 c]
        fun c' => Real.log (F.legOffset c' a - F.legOffset c' b) := by
      have h1 : ∀ᶠ c' in 𝓝 c, ∀ l, F.legOffset c' l ≤ F.legOffset c' a :=
        eventually_all.2 fun l => by
          rcases eq_or_ne l a with rfl | hl
          · exact Eventually.of_forall fun _ => le_rfl
          · exact ((F.continuous_legOffset l).continuousAt.eventually_lt
              (F.continuous_legOffset a).continuousAt (ha l hl)).mono fun _ => le_of_lt
      have h2 : ∀ᶠ c' in 𝓝 c, ∀ l, F.legOffset c' b ≤ F.legOffset c' l :=
        eventually_all.2 fun l => by
          rcases eq_or_ne l b with rfl | hl
          · exact Eventually.of_forall fun _ => le_rfl
          · exact ((F.continuous_legOffset b).continuousAt.eventually_lt
              (F.continuous_legOffset l).continuousAt (hb l hl)).mono fun _ => le_of_lt
      filter_upwards [h1, h2] with c' h1 h2
      exact F.spanGauge_eq h1 h2
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact (Real.contDiffAt_log.2 (sub_ne_zero.2 hab.ne')).comp c
      ((F.contDiff_legOffset a).sub (F.contDiff_legOffset b)).contDiffAt
  · obtain ⟨a, b, hab, ha, hb⟩ := key c hc
    have h1 : ∀ l, F.legOffset c l ≤ F.legOffset c a := fun l => by
      rcases eq_or_ne l a with rfl | hl
      exacts [le_rfl, (ha l hl).le]
    have h2 : ∀ l, F.legOffset c b ≤ F.legOffset c l := fun l => by
      rcases eq_or_ne l b with rfl | hl
      exacts [le_rfl, (hb l hl).le]
    rw [F.spanGauge_eq h1 h2, F.spanGauge_eq (a := a) (b := b)
      (fun l => by simp only [legOffset_scale]; exact mul_le_mul_of_nonneg_left (h1 l) hμ.le)
      (fun l => by simp only [legOffset_scale]; exact mul_le_mul_of_nonneg_left (h2 l) hμ.le),
      legOffset_scale, legOffset_scale, ← mul_sub, Real.log_mul hμ.ne' (sub_ne_zero.2 hab.ne'),
      add_comm]

theorem isOpen_legSector (g : Fin s) : IsOpen (F.legSector g) := by
  have : F.legSector g = ⋂ (a : Fin s) (b : Fin s) (_ : a < b),
      {c | F.legOffset c (a + g) < F.legOffset c (b + g)} := by
    ext
    simp [legSector, StrictMono]
  rw [this]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    isOpen_iInter_of_finite fun _ =>
      isOpen_lt (F.continuous_legOffset _) (F.continuous_legOffset _)

/-- The first leg of a screen is one. -/
theorem eq_of_mem_legSector {g g' : Fin s} {c : Config t s} (h : c ∈ F.legSector g)
    (h' : c ∈ F.legSector g') : g = g' := by
  have : NeZero s := NeZero.of_pos g.pos
  have hle : ∀ {g g' : Fin s}, c ∈ F.legSector g → F.legOffset c g ≤ F.legOffset c g' :=
    fun {g g'} h => by simpa using StrictMono.monotone h (Fin.zero_le (g' - g))
  rcases eq_or_ne (g' - g) 0 with h0 | h0
  · exact (sub_eq_zero.1 h0).symm
  · have := h (Fin.pos_iff_ne_zero.2 h0)
    simp only [zero_add, sub_add_cancel] at this
    exact absurd (hle h') (not_le.2 this)

variable {Γ : CurveFamily} {u₀ : ℝ} (V : Variation Γ u₀) {D : Diagram (Fin t) (Fin s)}
  {T : Finset (HalfEdge (Fin t) (Fin s))}

/-- The change of variables to another anchor, the identity for the same. -/
theorem exists_anchorMap (hT : D.IsEdgeDirection T) {F' : Face t s} {l₀ l₁ : Fin s}
    (hA : F'.A = F.A) (ha : F.a = Sum.inr l₀) (ha' : F'.a = Sum.inr l₁) :
    ∃ Φ : Config t s ≃ᵐ Config t s, MeasurePreserving Φ ∧ Continuous Φ ∧
      (∀ c l, Sum.inr l ∈ F.A →
        F'.legOffset (Φ c) l = F.legOffset c l - F.legOffset c l₁) ∧
      (∀ c ρ ρ', (c ∈ F.domain (Γ.curve u₀) → ρ' (Φ c) = ρ c) →
        (Φ c ∈ F'.window (Γ.curve u₀) ρ' ↔ c ∈ F.window (Γ.curve u₀) ρ)) ∧
      ∀ c ρ ρ', ρ =ᶠ[𝓝 c] ρ' ∘ Φ → DifferentiableAt ℝ ρ' (Φ c) →
        F.density V D hT ρ c = F'.density V D hT ρ' (Φ c) := by
  by_cases h : l₀ = l₁
  · subst h
    obtain rfl : F' = F := by
      cases F
      cases F'
      simp_all
    refine ⟨.refl _, .id _, continuous_id, fun c l _ => ?_, fun c ρ ρ' hρ => ?_,
      fun c ρ ρ' hρ _ => ?_⟩
    · simp [legOffset, ← ha, F'.anchor_not_moving]
    · simp only [MeasurableEquiv.refl_apply, window, mem_ofPred_eq]
      exact and_congr_right fun hc => by rw [show ρ' c = ρ c from hρ hc]
    · show F'.density V D hT ρ c = F'.density V D hT ρ' c
      simp only [density, (show ρ =ᶠ[𝓝 c] ρ' from hρ).fderiv_eq]
  · refine ⟨reanchorEquiv F.A h (Γ.curve u₀), measurePreserving_reanchor h _, ?_,
      fun c l hl => ?_, fun c ρ ρ' hρ => reanchor_mem_window hA ha ha' h _ c hρ,
      fun c ρ ρ' hρ hρ' => density_reanchor V hA ha ha' h hT hρ hρ'⟩
    · exact ((reanchorParams F.A l₀ l₁).continuous_of_finiteDimensional.comp continuous_fst).prodMk
        (continuous_snd.add ((contDiff_reanchorShift F.A l₀ l₁).continuous.comp continuous_fst))
    · have h₁ : Sum.inr l₁ ∈ F.A := hA ▸ ha' ▸ F'.a_mem
      show F'.legOffset (reanchor F.A l₀ l₁ (Γ.curve u₀) c) l = _
      simp only [legOffset, mem_moving, hA, ha, ha', hl, h₁, true_and, Ne, Sum.inr.injEq]
      by_cases h1 : l = l₁
      · subst h1
        simp
      · by_cases h0 : l = l₀
        · subst h0
          simp [reanchor, reanchorParams, h, Ne.symm h]
        · simp [reanchor, reanchorParams, h0, h1, Ne.symm h, hl]

end Jacobi.Invariance.Face
