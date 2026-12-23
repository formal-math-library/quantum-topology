import Canon.Lemmas.Knot.TubeFamily
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.TubeChange
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FindSyntax
import Mathlib.Topology.Homotopy.Lifting

/-!
# Shrinking a tube into another tube

Let `A` and `B` be tubes of the same link.  The image of `A` is an open neighbourhood of the
link, so it contains the part of `B` over small discs.  This file

* defines the radial maps `Knot.radialShrink s`, `w ↦ w / √(1 + s |w|²)`, of the plane onto the
  open disc of radius `1 / √s`, which form a core family that starts at the identity
  (`FurtherProofs.DInvariant.Knot.isCoreFamily_radialShrink`);
* lifts the shrunk tube `(t, w) ↦ B i (t, radialShrink S w)` through the covering
  `A i : ℝ × ℂ → M` of the image of `A`: there is a smooth map `G` of `ℝ × ℂ` to itself, a core
  family by itself, with `A i (G p) = B i (p.1, radialShrink S p.2)`
  (`FurtherProofs.DInvariant.Knot.Tube.exists_isCoreFamily_lift`).
-/

open scoped Manifold ContDiff Topology

open Real

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

/-! ### The radial shrinking maps -/

/-- The radial map `w ↦ w / √(1 + s |w|²)` of the plane; for `s > 0` it maps the plane onto the
open disc of radius `1 / √s`, and for `s = 0` it is the identity. -/
def radialShrink (s : ℝ) (w : ℂ) : ℂ := (√(1 + s * Complex.normSq w))⁻¹ • w

/-- The inverse of the radial shrinking map on its image: `v ↦ v / √(1 - s |v|²)`. -/
def radialGrow (s : ℝ) (v : ℂ) : ℂ := (√(1 - s * Complex.normSq v))⁻¹ • v

@[simp] theorem radialShrink_zero_left (w : ℂ) : radialShrink 0 w = w := by
  simp [radialShrink]

@[simp] theorem radialShrink_zero (s : ℝ) : radialShrink s 0 = 0 := by
  simp [radialShrink]

/-- The squared norm of a shrunk point. -/
theorem normSq_radialShrink {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    Complex.normSq (radialShrink s w) = Complex.normSq w / (1 + s * Complex.normSq w) := by
  have h1 : 0 < 1 + s * Complex.normSq w := by
    have := mul_nonneg hs (Complex.normSq_nonneg w)
    linarith
  rw [radialShrink, Complex.real_smul, Complex.normSq_mul, Complex.normSq_ofReal, ← sq,
    inv_pow, Real.sq_sqrt h1.le]
  field_simp

/-- A shrunk point lies in the open disc of radius `1 / √s`. -/
theorem mul_normSq_radialShrink_lt {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    s * Complex.normSq (radialShrink s w) < 1 := by
  have h0 := mul_nonneg hs (Complex.normSq_nonneg w)
  have h1 : 0 < 1 + s * Complex.normSq w := by linarith
  rw [normSq_radialShrink hs, ← mul_div_assoc, div_lt_one h1]
  linarith

/-- Growing a shrunk point gives the point back. -/
theorem radialGrow_radialShrink {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    radialGrow s (radialShrink s w) = w := by
  have h0 := mul_nonneg hs (Complex.normSq_nonneg w)
  have h1 : 0 < 1 + s * Complex.normSq w := by linarith
  have h2 : 1 - s * Complex.normSq (radialShrink s w) = (1 + s * Complex.normSq w)⁻¹ := by
    rw [normSq_radialShrink hs]
    field_simp
    ring
  rw [radialGrow, h2, Real.sqrt_inv, inv_inv]
  rw [radialShrink, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]

/-- The radial shrinking maps are injective. -/
theorem radialShrink_injective {s : ℝ} (hs : 0 ≤ s) : Function.Injective (radialShrink s) :=
  Function.LeftInverse.injective (radialGrow_radialShrink hs)

/-- The squared norm is a smooth function on the plane. -/
theorem contDiff_normSq : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := by
  have h : (fun w : ℂ => Complex.normSq w) = fun w : ℂ => w.re * w.re + w.im * w.im :=
    funext Complex.normSq_apply
  rw [h]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

/-- The radial shrinking maps depend smoothly on the point and on a nonnegative parameter. -/
theorem contDiff_radialShrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ}
    {h : E → ℂ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (h0 : ∀ x, 0 ≤ g x) :
    ContDiff ℝ ∞ fun x => radialShrink (g x) (h x) := by
  have h1 : ContDiff ℝ ∞ fun x => 1 + g x * Complex.normSq (h x) :=
    contDiff_const.add (hg.mul (contDiff_normSq.comp hh))
  have h2 : ∀ x, 1 + g x * Complex.normSq (h x) ≠ 0 := fun x => by
    have := mul_nonneg (h0 x) (Complex.normSq_nonneg (h x))
    linarith
  have h3 : ∀ x, √(1 + g x * Complex.normSq (h x)) ≠ 0 := fun x => by
    have := mul_nonneg (h0 x) (Complex.normSq_nonneg (h x))
    exact (Real.sqrt_pos.2 (by linarith)).ne'
  exact ((h1.sqrt h2).inv h3).smul hh

/-- The inverse of a radial shrinking map is differentiable on the open disc of radius
`1 / √s`. -/
theorem differentiableAt_radialGrow {s : ℝ} {v : ℂ} (hv : s * Complex.normSq v < 1) :
    DifferentiableAt ℝ (radialGrow s) v := by
  have h1 : DifferentiableAt ℝ (fun v : ℂ => 1 - s * Complex.normSq v) v :=
    (differentiableAt_const _).sub
      ((differentiableAt_const _).mul ((contDiff_normSq.differentiable (by simp)) v))
  have h2 : 1 - s * Complex.normSq v ≠ 0 := by linarith
  have h3 : √(1 - s * Complex.normSq v) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  exact ((h1.sqrt h2).inv h3).smul differentiableAt_id

/-- The differential of a radial shrinking map is injective. -/
theorem fderiv_radialShrink_injective {s : ℝ} (hs : 0 ≤ s) (w : ℂ) :
    Function.Injective (fderiv ℝ (radialShrink s) w) := by
  have hd : DifferentiableAt ℝ (radialShrink s) w :=
    ((contDiff_radialShrink (g := fun _ : ℂ => s) contDiff_const contDiff_id
      (fun _ => hs)).differentiable (by simp)) w
  have hg : DifferentiableAt ℝ (radialGrow s) (radialShrink s w) :=
    differentiableAt_radialGrow (mul_normSq_radialShrink_lt hs w)
  have h1 : HasFDerivAt (radialGrow s ∘ radialShrink s)
      ((fderiv ℝ (radialGrow s) (radialShrink s w)).comp (fderiv ℝ (radialShrink s) w)) w :=
    hg.hasFDerivAt.comp w hd.hasFDerivAt
  have h2 : radialGrow s ∘ radialShrink s = id := funext (radialGrow_radialShrink hs)
  rw [h2] at h1
  have h3 := h1.unique (hasFDerivAt_id w)
  intro x y hxy
  have hx := congrArg (fun A : ℂ →L[ℝ] ℂ => A x) h3
  have hy := congrArg (fun A : ℂ →L[ℝ] ℂ => A y) h3
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
  rw [← hx, ← hy, hxy]

/-- The differential of the map `(t, w) ↦ (t, radialShrink s w)` is injective. -/
theorem fderiv_prod_radialShrink_injective {s : ℝ} (hs : 0 ≤ s) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (fun p : ℝ × ℂ => (p.1, radialShrink s p.2)) p) := by
  have hd : DifferentiableAt ℝ (radialShrink s) p.2 :=
    ((contDiff_radialShrink (g := fun _ : ℂ => s) contDiff_const contDiff_id
      (fun _ => hs)).differentiable (by simp)) p.2
  have h1 : HasFDerivAt (Prod.map (id : ℝ → ℝ) (radialShrink s))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (radialShrink s) p.2)) p :=
    (hasFDerivAt_id p.1).prodMap p hd.hasFDerivAt
  have h2 : (fun p : ℝ × ℂ => (p.1, radialShrink s p.2)) =
      Prod.map (id : ℝ → ℝ) (radialShrink s) := rfl
  rw [h2, h1.fderiv]
  intro x y hxy
  have hx1 := congrArg Prod.fst hxy
  have hx2 := congrArg Prod.snd hxy
  simp only [ContinuousLinearMap.coe_prodMap', Prod.map_fst, Prod.map_snd,
    ContinuousLinearMap.id_apply] at hx1 hx2
  exact Prod.ext hx1 (fderiv_radialShrink_injective hs p.2 hx2)

/-- **The radial shrinking family.**  For `S ≥ 0` the maps
`(t, w) ↦ (t, radialShrink (S σ(u)) w)`, where `σ` is the smooth transition function, form a
core family; it is the identity for `u ≤ 0` and shrinks the discs to radius `1 / √S` for
`u ≥ 1`. -/
theorem isCoreFamily_radialShrink {S : ℝ} (hS : 0 ≤ S) :
    IsCoreFamily fun u p => (p.1, radialShrink (S * Real.smoothTransition u) p.2) := by
  have hσ : ∀ u, 0 ≤ S * Real.smoothTransition u := fun u =>
    mul_nonneg hS (Real.smoothTransition.nonneg u)
  refine ⟨?_, fun u t w => rfl, fun u t => by simp, fun u p q h₂ h₁ => ?_, fun u p => ?_⟩
  · refine (contDiff_fst.comp contDiff_snd).prodMk (contDiff_radialShrink ?_
      (contDiff_snd.comp contDiff_snd) fun x => hσ x.1)
    exact contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)
  · exact ⟨radialShrink_injective (hσ u) h₂, h₁⟩
  · exact fderiv_prod_radialShrink_injective (hσ u) p

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-! ### Lifting through a tube -/

/-- **Lifting through a tube.**  A continuous map `f` of `ℝ × ℂ` into the image of the `i`-th
solid torus of a tube `A` that is periodic in the circle coordinate and agrees with `A` on the
core factors through `A`: `f = A i ∘ G` for a continuous map `G` of `ℝ × ℂ` to itself that fixes
the core and commutes with the shift of the circle coordinate by `2π`. -/
theorem exists_continuous_lift (A : Tube L) (i : Fin n) {f : ℝ × ℂ → M} (hf : Continuous f)
    (hrange : ∀ p, f p ∈ Set.range (A i)) (hper : ∀ t w, f (t + 2 * π, w) = f (t, w))
    (hcore : ∀ t, f (t, 0) = A i (t, 0)) :
    ∃ G : ℝ × ℂ → ℝ × ℂ, Continuous G ∧ (∀ p, A i (G p) = f p) ∧ (∀ t, G (t, 0) = (t, 0)) ∧
      ∀ t w, G (t + 2 * π, w) = ((G (t, w)).1 + 2 * π, (G (t, w)).2) := by
  -- the tube as an open embedding of `Circle × ℂ`
  set Abar : Circle × ℂ → M := fun x => A i (Complex.arg (x.1 : ℂ), x.2) with hAbar
  have hAexp : ∀ (θ : ℝ) (w : ℂ), Abar (Circle.exp θ, w) = A i (θ, w) := fun θ w =>
    A.apply_arg_exp i θ w
  have hcont : Continuous Abar := by
    have h := A.continuous_apply_int_mul_arg i 1
    simpa only [Int.cast_one, one_mul] using h
  have hinj : Function.Injective Abar := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ h
    obtain ⟨-, hw, k, hk⟩ := A.injective h
    refine Prod.ext ?_ hw
    have h1 : Circle.exp (Complex.arg (z : ℂ)) = Circle.exp (Complex.arg (z' : ℂ)) :=
      Circle.exp_eq_exp.2 ⟨k, by linarith⟩
    rwa [Circle.exp_arg, Circle.exp_arg] at h1
  have hsurj : Function.Surjective (Prod.map Circle.exp (id : ℂ → ℂ)) :=
    Function.Surjective.prodMap (fun z => ⟨_, Circle.exp_arg z⟩) Function.surjective_id
  have hopen : IsOpenMap Abar := by
    intro W hW
    have e : Abar '' W = A i '' (Prod.map Circle.exp (id : ℂ → ℂ) ⁻¹' W) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨p, rfl⟩ := hsurj x
        exact ⟨p, hx, (hAexp p.1 p.2).symm⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, hp, hAexp p.1 p.2⟩
    rw [e]
    exact A.isOpenMap i _ (hW.preimage (Circle.exp.continuous.prodMap continuous_id))
  have hemb : Topology.IsOpenEmbedding Abar :=
    .of_continuous_injective_isOpenMap hcont hinj hopen
  have hrange' : ∀ p, f p ∈ Set.range Abar := by
    intro p
    obtain ⟨x, hx⟩ := hrange p
    exact ⟨(Circle.exp x.1, x.2), (hAexp x.1 x.2).trans hx⟩
  set e := hemb.isEmbedding.toHomeomorph with he
  set q : ℝ × ℂ → Circle × ℂ := fun p => e.symm ⟨f p, hrange' p⟩ with hq
  have hqc : Continuous q := e.symm.continuous.comp (hf.subtype_mk _)
  have hAq : ∀ p, Abar (q p) = f p := fun p =>
    congrArg Subtype.val (e.apply_symm_apply ⟨f p, hrange' p⟩)
  have hq_eq : ∀ p x, Abar x = f p → q p = x := fun p x h => hinj ((hAq p).trans h.symm)
  have hq_core : ∀ t, q (t, 0) = (Circle.exp t, 0) := fun t =>
    hq_eq _ _ ((hAexp t 0).trans (hcore t).symm)
  have hq_per : ∀ t w, q (t + 2 * π, w) = q (t, w) := fun t w =>
    hq_eq _ _ ((hAq (t, w)).trans (hper t w).symm)
  -- the circle coordinate lifts to the real line
  let ζ : C(ℝ × ℂ, Circle) := ⟨fun p => (q p).1, continuous_fst.comp hqc⟩
  have hζ0 : Circle.exp 0 = ζ (0, 0) := by
    show Circle.exp 0 = (q (0, 0)).1
    rw [hq_core]
  obtain ⟨α, ⟨hα0, hα⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ζ (0, 0) 0 hζ0
  have hα' : ∀ p, Circle.exp (α p) = (q p).1 := fun p => congrFun hα p
  have hα_core : ∀ t, α (t, 0) = t := by
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun t : ℝ => α (t, 0))
      (g₂ := fun t : ℝ => t) (α.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_id (funext fun t => by
        show Circle.exp (α (t, 0)) = Circle.exp t
        rw [hα', hq_core]) 0 hα0
    exact fun t => congrFun h t
  have hα_per : ∀ t w, α (t + 2 * π, w) = α (t, w) + 2 * π := by
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq
      (g₁ := fun p : ℝ × ℂ => α (p.1 + 2 * π, p.2) - 2 * π) (g₂ := fun p => α p)
      ((α.continuous.comp ((continuous_fst.add continuous_const).prodMk continuous_snd)).sub
        continuous_const) α.continuous (funext fun p => by
        show Circle.exp (α (p.1 + 2 * π, p.2) - 2 * π) = Circle.exp (α p)
        rw [Circle.exp_sub, Circle.exp_two_pi, div_one, hα', hα', hq_per]) (0, 0) (by
        show α (0 + 2 * π, 0) - 2 * π = α (0, 0)
        rw [hα_core, hα_core]
        ring)
    intro t w
    have h' := congrFun h (t, w)
    simp only at h'
    linarith
  refine ⟨fun p => (α p, (q p).2), α.continuous.prodMk (continuous_snd.comp hqc), fun p => ?_,
    fun t => ?_, fun t w => ?_⟩
  · show A i (α p, (q p).2) = f p
    rw [← hAq p, ← hAexp (α p) (q p).2, hα']
  · show (α (t, 0), (q (t, 0)).2) = (t, 0)
    rw [hα_core, hq_core]
  · show (α (t + 2 * π, w), (q (t + 2 * π, w)).2) = (α (t, w) + 2 * π, (q (t, w)).2)
    rw [hα_per, hq_per]

/-- A continuous map `G` into `ℝ × ℂ` whose composite with a tube is smooth is smooth: a tube is
locally invertible with a smooth inverse. -/
theorem contDiff_of_apply_comp (A : Tube L) (i : Fin n) {G : ℝ × ℂ → ℝ × ℂ} (hG : Continuous G)
    (hAG : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => A i (G p)) : ContDiff ℝ ∞ G := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  obtain ⟨g, hg1, hg2, hg3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((A.contMDiff_self i) (G p₀)) (A.mfderiv_self_bijective i (G p₀))
  have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (g ∘ fun p => A i (G p)) p₀ :=
    ContMDiffAt.comp p₀ hg2 (hAG p₀)
  have hc1 : ContinuousAt (fun p => A i (G p)) p₀ := (hAG p₀).continuousAt
  have hc2 : ContinuousAt (fun p => g (A i (G p))) p₀ := hcomp.continuousAt
  have hπ := Real.pi_pos
  have hev : ∀ᶠ p in 𝓝 p₀, G p = g (A i (G p)) := by
    have h1 : ∀ᶠ p in 𝓝 p₀, A i (g (A i (G p))) = A i (G p) := hc1.eventually hg3
    have h2 : ∀ᶠ p in 𝓝 p₀, dist (g (A i (G p))) (G p₀) < π := by
      have h := hc2.eventually (Metric.ball_mem_nhds (g (A i (G p₀))) hπ)
      rw [hg1] at h
      exact h
    have h3 : ∀ᶠ p in 𝓝 p₀, dist (G p) (G p₀) < π :=
      hG.continuousAt.eventually (Metric.ball_mem_nhds (G p₀) hπ)
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    obtain ⟨-, hw, k, hk⟩ := A.injective (s := (g (A i (G p))).1) (w := (g (A i (G p))).2)
      (t := (G p).1) (w' := (G p).2) hp1
    have hd1 : |(g (A i (G p))).1 - (G p₀).1| < π := by
      have h := (dist_prod_same_right (x₁ := (g (A i (G p))).1) (x₂ := (G p₀).1)
        (y := (0 : ℂ))).symm
      have h' : dist (g (A i (G p))).1 (G p₀).1 ≤ dist (g (A i (G p))) (G p₀) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      rw [Real.dist_eq] at h'
      linarith
    have hd2 : |(G p).1 - (G p₀).1| < π := by
      have h' : dist (G p).1 (G p₀).1 ≤ dist (G p) (G p₀) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      rw [Real.dist_eq] at h'
      linarith
    have hk0 : k = 0 := by
      have hlt : |(k : ℝ) * (2 * π)| < 2 * π := by
        rw [← hk]
        have h := abs_sub_le (g (A i (G p))).1 (G p₀).1 (G p).1
        rw [abs_sub_comm (G p₀).1 (G p).1] at h
        linarith
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hlt
      have h1 : |(k : ℝ)| < 1 := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ 2 * π)
        linarith
      have h2 : |k| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 h2
    rw [hk0] at hk
    exact (Prod.ext (by simp only [Int.cast_zero, zero_mul] at hk; linarith) hw).symm
  exact contMDiffAt_iff_contDiffAt.1 (hcomp.congr_of_eventuallyEq hev)

/-- **A tube, shrunk radially, factors through any other tube of the same link.**  For tubes `A`
and `B` of the same link there are a number `S ≥ 0` and a smooth map `G` of `ℝ × ℂ` to itself
that descends to an embedding of the open solid torus fixing the core, with
`A i (G (t, w)) = B i (t, radialShrink S w)`. -/
theorem exists_isCoreFamily_lift (A B : Tube L) (i : Fin n) :
    ∃ (S : ℝ) (G : ℝ × ℂ → ℝ × ℂ), 0 ≤ S ∧ IsCoreFamily (fun _ : ℝ => G) ∧
      ∀ p : ℝ × ℂ, A i (G p) = B i (p.1, radialShrink S p.2) := by
  obtain ⟨ε, hε, hεU⟩ := exists_pos_forall_mem_range A B i
  set S : ℝ := (ε ^ 2)⁻¹ with hS
  have hS0 : 0 ≤ S := by positivity
  set Φ : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, radialShrink S p.2) with hΦ
  have hΦs : ContDiff ℝ ∞ Φ :=
    contDiff_fst.prodMk (contDiff_radialShrink contDiff_const contDiff_snd fun _ => hS0)
  have hfs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => B i (Φ p) :=
    (B.contMDiff_self i).comp hΦs.contMDiff
  have hnorm : ∀ w, ‖radialShrink S w‖ < ε := by
    intro w
    have h := mul_normSq_radialShrink_lt hS0 w
    rw [Complex.normSq_eq_norm_sq, hS, inv_mul_lt_iff₀ (by positivity)] at h
    rw [mul_one] at h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨G, hGc, hAG, hGcore, hGper⟩ := A.exists_continuous_lift i hfs.continuous
    (fun p => hεU _ _ (hnorm _).le) (fun t w => B.periodic i t _)
    (fun t => by simp [hΦ, A.core, B.core])
  have hAG' : (fun p => A i (G p)) = fun p => B i (Φ p) := funext hAG
  have hGs : ContDiff ℝ ∞ G := A.contDiff_of_apply_comp i hGc (hAG' ▸ hfs)
  refine ⟨S, G, hS0, ⟨hGs.comp contDiff_snd, fun _ t w => hGper t w, fun _ t => hGcore t,
    fun _ p q h₂ h₁ => ?_, fun _ p => ?_⟩, hAG⟩
  · have h : A i (G p) = A i (G q) :=
      (A.apply_eq_iff (s := (G p).1) (w := (G p).2) (t := (G q).1) (w' := (G q).2)).2
        ⟨rfl, h₂, h₁⟩
    rw [hAG, hAG] at h
    obtain ⟨-, hw, hk⟩ := B.injective h
    exact ⟨radialShrink_injective hS0 hw, hk⟩
  · have h1 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A i ∘ G) p =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A i) (G p)).comp (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) G p) :=
      mfderiv_comp p (((A.contMDiff_self i).mdifferentiable (by simp)) _)
        ((hGs.contMDiff.mdifferentiable (by simp)) _)
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B i ∘ Φ) p =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B i) (Φ p)).comp (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) Φ p) :=
      mfderiv_comp p (((B.contMDiff_self i).mdifferentiable (by simp)) _)
        ((hΦs.contMDiff.mdifferentiable (by simp)) _)
    have h3 : A i ∘ G = B i ∘ Φ := hAG'
    rw [h3, h2, mfderiv_eq_fderiv, mfderiv_eq_fderiv] at h1
    intro v v' hv
    have h4 : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A i) (G p)) (fderiv ℝ G p v) =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B i) (Φ p)) (fderiv ℝ Φ p v) :=
      (congrArg (fun T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v) h1).symm
    have h5 : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (A i) (G p)) (fderiv ℝ G p v') =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B i) (Φ p)) (fderiv ℝ Φ p v') :=
      (congrArg (fun T : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T v') h1).symm
    have h6 : (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B i) (Φ p)) (fderiv ℝ Φ p v) =
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B i) (Φ p)) (fderiv ℝ Φ p v') := by
      rw [← h4, ← h5, hv]
    exact fderiv_prod_radialShrink_injective hS0 p (B.mfderiv_self_injective i _ h6)

end Tube

end FurtherProofs.DInvariant.Knot
