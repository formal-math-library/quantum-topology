/-
Paths of times and heights in a pulled back family.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.PulledFamily
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Profile

/-!
# Paths in a pulled back family

Every map of the shell keeps the two spheres and the cobordism is a product near its ends, so the
heights `0` and `1` are regular at every time.  A path that moves either the time at one of these
heights or the height at a rested time is transversal.

## Main results

* `FloerLinks.Ball.isRegular_pulledFamily`: the two ends are regular.
* `FloerLinks.Ball.isTransversal_pulledFamily`: those paths are transversal.
* `FloerLinks.Ball.agreeAlong_pulledFamily`: along paths over which the pulled maps are one,
  two pulled back families agree; `agreeAlong_pulledFamily_of_eventuallyEq`: so do they when the
  maps are one near the points carried into the cobordism.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

variable {L M : SpaceLink} {S : Knot.LinkCobordism L.2 M.2} {q₀ q q' : S₃} {τ₀ τ τ' : R3 → S₃}
  {F F' : ℝ → E₄ → E₄} {hF : IsShellFamily F} {hF' : IsShellFamily F'}
  {hτ₀ : IsSphereChart q₀ τ₀} {hτ : IsSphereChart q τ} {hτ' : IsSphereChart q' τ'}

/-- In the slab the family consists of the points carried into the laid cobordism. -/
theorem mem_pulledFamily_iff {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) {x : R3} :
    ((u, t), x) ∈ (pulledFamily S hF hτ₀ hτ).carrier ↔
      F u (polarPoint τ (t, x)) ∈ surfaceCone S q₀ τ₀ :=
  ⟨fun h => ⟨h.1.2.2, h.2⟩, fun h =>
    ⟨⟨by show -1 < t; linarith [ht.1], mem_shellRegion hF hu (shellAt_mem_roundShell _ ht), h.1⟩,
      h.2⟩⟩

/-- The heights `0` and `1` are regular. -/
theorem isRegular_pulledFamily {u t : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t = 0 ∨ t = 1)
    (hq : F u (shellAt q t) ∉ surfaceCone S q₀ τ₀) :
    (pulledFamily S hF hτ₀ hτ).IsRegular (u, t) := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
  refine ⟨mem_dom_pulledFamily S hF hτ₀ hτ hu htI hq, ?_⟩
  rintro U' g' ⟨U, g, hg, rfl, rfl⟩ x ⟨⟨hp, hU⟩, -, hc⟩ y
  set Φ := pulledMap τ₀ F τ
  obtain ⟨hUo, hgs, -, -⟩ := (LevelFamily.ofCobordism S).isEquation' U g hg
  have hΦ : DifferentiableAt ℝ Φ ((u, t), x) :=
    ((contDiffOn_pulledMap hF hτ₀ hτ).contDiffAt
      ((isOpen_pulledSource hF hτ).mem_nhds hp)).differentiableAt (by simp)
  have hlev : ∀ x', (Φ ((u, t), x')).1 = t := fun x' => by
    have hmem : polarPoint τ (t, x') ∈ roundShell := shellAt_mem_roundShell _ htI
    have hn : ‖F u (polarPoint τ (t, x'))‖ = 1 / 2 + 1 / 2 * t := by
      have h := norm_shellAt (τ x') (show -1 ≤ t by linarith [htI.1])
      rcases ht with rfl | rfl
      · have := ((hF.isShellMap u hu).norm_eq_half_iff _ hmem).2
          (show ‖shellAt (τ x') 0‖ = 1 / 2 by rw [h]; norm_num)
        rw [this]; norm_num
      · have := ((hF.isShellMap u hu).norm_eq_one_iff _ hmem).2
          (show ‖shellAt (τ x') 1‖ = 1 by rw [h]; norm_num)
        rw [this]; norm_num
    show 2 * ‖F u (polarPoint τ (t, x'))‖ - 1 = t
    rw [hn]; ring
  set A : R3 →L[ℝ] ℝ × R3 := (fderiv ℝ Φ ((u, t), x)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) R3)
  have hA1 : ∀ v, (A v).1 = 0 := fun v => by
    have h1 : HasFDerivAt (fun x' => Φ ((u, t), x')) A x :=
      hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (u, t) x)
    have h2 : HasFDerivAt (fun x' => (Φ ((u, t), x')).1)
        ((ContinuousLinearMap.fst ℝ ℝ R3).comp A) x :=
      hasFDerivAt_fst.comp x h1
    have h3 := h2.unique ((hasFDerivAt_const t x).congr_of_eventuallyEq
      (Eventually.of_forall hlev))
    exact DFunLike.congr_fun h3 v
  have hAi : Injective fun v => (A v).2 := fun v w e => by
    have := (bijective_fderiv_pulledMap_stage hF hτ₀ hτ hp).1 (a₁ := ((0 : ℝ), v)) (a₂ := (0, w))
      (Prod.ext ((hA1 v).trans (hA1 w).symm) e)
    exact congrArg Prod.snd this
  obtain ⟨τp, -, -, -, -, -, hr0, hr1, -, -⟩ := LevelFamily.exists_profile S
  have hreg : (LevelFamily.ofCobordism S).IsRegular t := by
    rcases ht with rfl | rfl <;> assumption
  have hfix : Φ ((u, t), x) = (t, (Φ ((u, t), x)).2) := Prod.ext (hlev x) rfl
  obtain ⟨w, hw⟩ := hreg.2 U g hg (Φ ((u, t), x)).2 ⟨hfix ▸ hU, hfix ▸ hc⟩ y
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
    (f := ((ContinuousLinearMap.snd ℝ ℝ R3).comp A).toLinearMap)).1 hAi w
  refine ⟨v, ?_⟩
  show fderiv ℝ (g ∘ Φ) ((u, t), x) (0, v) = y
  rw [fderiv_comp _ ((hgs.contDiffAt (hUo.mem_nhds hU)).differentiableAt (by simp)) hΦ,
    ContinuousLinearMap.comp_apply, ← hw, hfix]
  congr 1
  exact Prod.ext (hA1 v) hv

/-- A path of times and heights that at every moment either rests at a height `0` or `1`, or moves
the height alone, is transversal. -/
theorem isTransversal_pulledFamily {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hrest : ∃ ε > 0, (∀ t < ε, a t = a 0 ∧ b t = b 0) ∧ ∀ t > 1 - ε, a t = a 1 ∧ b t = b 1)
    (haI : ∀ t, a t ∈ Icc (0 : ℝ) 1) (hbI : ∀ t, b t ∈ Icc (0 : ℝ) 1)
    (hoff : ∀ t, F (a t) (shellAt q (b t)) ∉ surfaceCone S q₀ τ₀)
    (hmove : ∀ t, (b t = 0 ∨ b t = 1) ∨ deriv a t = 0 ∧ deriv b t ≠ 0) :
    (pulledFamily S hF hτ₀ hτ).IsTransversal fun t => (a t, b t) := by
  have hγ : ContDiff ℝ ∞ fun t => (a t, b t) := ha.prodMk hb
  obtain ⟨ε, hε, h0, h1⟩ := hrest
  refine ⟨hγ, ⟨ε, hε, fun t ht => Prod.ext (h0 t ht).1 (h0 t ht).2,
    fun t ht => Prod.ext (h1 t ht).1 (h1 t ht).2⟩,
    fun t => mem_dom_pulledFamily S hF hτ₀ hτ (haI t) (hbI t) (hoff t), fun U' g' hg' z hz y => ?_⟩
  rcases hmove z.2 with hb01 | ⟨ha0, hb0⟩
  · obtain ⟨v, hv⟩ := (isRegular_pulledFamily (hF := hF) (hτ₀ := hτ₀) (hτ := hτ) (haI z.2) hb01
      (hoff z.2)).2 U' g' hg' z.1 hz y
    refine ⟨(v, 0), ?_⟩
    rw [LevelFamily.fderiv_comp_pathPoint hγ hg' hz.1, zero_smul]
    exact hv
  obtain ⟨U, g, hg, rfl, rfl⟩ := hg'
  obtain ⟨hUo, hgs, -, hsurj⟩ := (LevelFamily.ofCobordism S).isEquation' U g hg
  obtain ⟨w, hw⟩ := hsurj _ ⟨hz.1.2, hz.2.2⟩ y
  obtain ⟨v, hv⟩ := (bijective_fderiv_pulledMap_stage hF hτ₀ hτ hz.1.1).2 w
  refine ⟨(v.2, v.1 / deriv b z.2), ?_⟩
  rw [LevelFamily.fderiv_comp_pathPoint hγ (W := pulledFamily S hF hτ₀ hτ) ⟨U, g, hg, rfl, rfl⟩
    hz.1, fderiv_comp _ ((hgs.contDiffAt (hUo.mem_nhds hz.1.2)).differentiableAt (by simp))
      (((contDiffOn_pulledMap hF hτ₀ hτ).contDiffAt
        ((isOpen_pulledSource hF hτ).mem_nhds hz.1.1)).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply]
  have hd : (v.1 / deriv b z.2) • deriv (fun t => (a t, b t)) z.2 = ((0 : ℝ), v.1) := by
    rw [((ha.differentiable (by simp) z.2).hasDerivAt.prodMk
      (hb.differentiable (by simp) z.2).hasDerivAt).deriv, ha0, Prod.smul_mk, smul_zero,
      smul_eq_mul, div_mul_cancel₀ _ hb0]
  rw [hd, ← hw, ← hv]

/-- Along paths over which the pulled maps agree near the points carried into the laid cobordism,
two pulled back families with the same levels agree. -/
theorem agreeAlong_pulledFamily_of_eventuallyEq {a a' b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (haI : ∀ t, a t ∈ Icc (0 : ℝ) 1) (haI' : ∀ t, a' t ∈ Icc (0 : ℝ) 1)
    (hbI : ∀ t, b t ∈ Icc (0 : ℝ) 1)
    (hiff : ∀ x t, F' (a' t) (polarPoint τ' (b t, x)) ∈ surfaceCone S q₀ τ₀ ↔
      F (a t) (polarPoint τ (b t, x)) ∈ surfaceCone S q₀ τ₀)
    (hev : ∀ z : R3 × ℝ, F (a z.2) (polarPoint τ (b z.2, z.1)) ∈ surfaceCone S q₀ τ₀ →
      (fun w : R3 × ℝ => F' (a' w.2) (polarPoint τ' (b w.2, w.1))) =ᶠ[𝓝 z]
        fun w => F (a w.2) (polarPoint τ (b w.2, w.1))) :
    LevelFamily.AgreeAlong (pulledFamily S hF hτ₀ hτ) (fun t => (a t, b t))
      (pulledFamily S hF' hτ₀ hτ') fun t => (a' t, b t) := by
  refine ⟨fun z => (mem_pulledFamily_iff (haI' z.2) (hbI z.2)).trans ((hiff z.1 z.2).trans
    (mem_pulledFamily_iff (haI z.2) (hbI z.2)).symm), ?_⟩
  rintro z hz _ _ _ _ ⟨U, g, hg, rfl, rfl⟩ ⟨U', g', hg', rfl, rfl⟩ hU hU' v w hv hw
  set Ψ : R3 × ℝ → ℝ × R3 := pulledMap τ₀ F τ ∘ pathPoint fun t => (a t, b t)
  set Ψ' : R3 × ℝ → ℝ × R3 := pulledMap τ₀ F' τ' ∘ pathPoint fun t => (a' t, b t)
  have he : Ψ' =ᶠ[𝓝 z] Ψ := (hev z ((mem_pulledFamily_iff (haI z.2) (hbI z.2)).1 hz)).mono
    fun y hy => congrArg (polarChart τ₀) hy
  obtain ⟨hUo, hgs, -, -⟩ := (LevelFamily.ofCobordism S).isEquation' U g hg
  obtain ⟨hUo', hgs', -, -⟩ := (LevelFamily.ofCobordism S).isEquation' U' g' hg'
  have hΨ : DifferentiableAt ℝ Ψ z :=
    (((contDiffOn_pulledMap hF hτ₀ hτ).contDiffAt
      ((isOpen_pulledSource hF hτ).mem_nhds hU.1)).differentiableAt (by simp)).comp z
        ((LevelFamily.contDiff_pathPoint (ha.prodMk hb)).differentiable (by simp) z)
  have hz' : Ψ z ∈ U' := he.self_of_nhds ▸ hU'.2
  rw [show (g ∘ pulledMap τ₀ F τ) ∘ pathPoint (fun t => (a t, b t)) = g ∘ Ψ from rfl,
    fderiv_comp z ((hgs.contDiffAt (hUo.mem_nhds hU.2)).differentiableAt (by simp)) hΨ,
    ContinuousLinearMap.comp_apply] at hv hw
  rw [show (g' ∘ pulledMap τ₀ F' τ') ∘ pathPoint (fun t => (a' t, b t)) = g' ∘ Ψ' from rfl,
    (he.fun_comp g').fderiv_eq,
    fderiv_comp z ((hgs'.contDiffAt (hUo'.mem_nhds hz')).differentiableAt (by simp)) hΨ,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (LevelFamily.ofCobordism S).compatible' U g U' g' hg hg' _ hz.2 hU.2 hz' _ _ hv hw

/-- Along paths over which the pulled maps are one map of space-time, two pulled back families
agree. -/
theorem agreeAlong_pulledFamily {a b a' : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (haI : ∀ t, a t ∈ Icc (0 : ℝ) 1) (haI' : ∀ t, a' t ∈ Icc (0 : ℝ) 1)
    (hbI : ∀ t, b t ∈ Icc (0 : ℝ) 1)
    (heq : ∀ x t, F' (a' t) (polarPoint τ' (b t, x)) = F (a t) (polarPoint τ (b t, x))) :
    LevelFamily.AgreeAlong (pulledFamily S hF hτ₀ hτ) (fun t => (a t, b t))
      (pulledFamily S hF' hτ₀ hτ') fun t => (a' t, b t) :=
  agreeAlong_pulledFamily_of_eventuallyEq ha hb haI haI' hbI (fun x t => by rw [heq x t])
    fun _ _ => Filter.Eventually.of_forall fun w => heq w.1 w.2

end FloerLinks.Ball

end
