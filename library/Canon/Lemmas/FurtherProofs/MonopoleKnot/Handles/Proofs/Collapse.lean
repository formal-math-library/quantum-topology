/-
The handles of a closure of a knot are collapsed.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.CrossGluingCurve
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Coordinates
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Product
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Connected

/-!
# Collapsed handles

The closure of a knot by an annulus and the product of a torus with handles and the circle are cut
along a torus each and glued crosswise.  The result is mapped to the closure of the knot: this is
the identity on the closure, and the product goes to the torus part.  So maps to the circle on the
closure are pulled back.

## Main definitions and results

* `MonopoleKnot.IsCollapse`: the map that collapses the handles.
* `MonopoleKnot.exists_isCollapse`: it exists.
-/

noncomputable section

open Set Function Topology Filter
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis.KnotClosure
open Manifold (FlatTorus)
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

attribute [local instance] finrank_real_complex_fact'

variable {L : _root_.Knot.Link (𝓡 3) SphereThree 1} (T : _root_.Knot.Tube L)

/-- The dual function away from the core of the exterior. -/
theorem surfaceDual_inr_of_re_nonpos {q : piece} (hq : (torusCoord 1 q.1 : ℂ).re ≤ 0) :
    surfaceDual T ((gluing T).inr q) = -torusCoord 2 q.1 := by
  rw [surfaceDual, glueFun_inr T fun x hx => innerDual_toPiece T hx, innerDual_of_re_le]
  exact hq.trans (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

variable {K : Canon.Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {S W Z : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] {n : ℕ} {N : Set (Circle × Circle)}
  {J : Circle × Circle → S} {Q : S × Circle → W}

/-- The map `C` collapses the handles of a crosswise gluing.  The first coordinate of the torus with
handles becomes `x`, and `A` is the map to the circle that turns with the second one next to `i`. -/
structure IsCollapse (φ : SphereThree → ℂ) (N : Set (Circle × Circle)) (J : Circle × Circle → S)
    (Q : S × Circle → W) (Ψ : Closed T ⊕ W ≃ Z) (x : S → Circle) (C : Z → Closed T)
    (A : Z → ℂ) : Prop where
  continuous : Continuous x
  first_eq : ∀ p : Circle × Circle, 0 ≤ (p.2 : ℂ).re + (p.2 : ℂ).im → x (J p) = p.1
  first_or : ∀ p ∉ N, x (J p) = p.1 ∨ (p.1 : ℂ).re ≤ 0 ∧ (x (J p) : ℂ).re ≤ 0
  first_handle : ∀ y ∉ J '' Nᶜ, (x y : ℂ) = -1
  contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ C
  isCircleMap : IsCircleMap A
  apply_inl : ∀ y, C (Ψ (.inl y)) = y ∧ A (Ψ (.inl y)) = 1
  apply_inr : ∀ y b, ∃ q : piece, C (Ψ (.inr (Q (y, b)))) = (gluing T).inr q ∧
    torusCoord 0 q.1 = x y ∧ (torusCoord 1 q.1 : ℂ).re ≤ 0 ∧ torusCoord 2 q.1 = b
  sheet_iff : ∀ z, A z = -1 ↔ ∃ w b, z = Ψ (.inr (Q (J (w, Circle.exp (Real.pi / 2)), b)))
  local_or : ∀ z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ C z ∧ A =ᶠ[𝓝 z] 1 ∨
    (∀ᶠ z' in 𝓝 z, ∃ q : piece, C z' = (gluing T).inr q ∧ (torusCoord 1 q.1 : ℂ).re ≤ 0) ∧
    (∃ v : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => v) (closedAngle T φ ∘ C) z = 0 ∧
      turnRate (fun _ => v) (surfaceDual T ∘ C) z = 1) ∧
    (A z = -1 → ∀ r s t : ℝ, ∃ v : EuclideanSpace ℝ (Fin 3),
      turnRate (fun _ => v) (closedAngle T φ ∘ C) z = r ∧
      turnRate (fun _ => v) (surfaceDual T ∘ C) z = s ∧ turnRate (fun _ => v) A z = t)

variable [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 3) ∞ W] [IsManifold (𝓡 3) ∞ Z]
  {oY : Manifold.Orientation (𝓡 3) (Closed T)} {oW : Manifold.Orientation (𝓡 3) W}
  {oZ : Manifold.Orientation (𝓡 3) Z} {v₁ v₂ : FlatTorus 2 × ℝ → Z} {Ψ : Closed T ⊕ W ≃ Z}

/-- **The handles can be collapsed.** -/
theorem exists_isCollapse (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (hJ : IsHandledTorus n N J) (hQ : Bijective Q)
    (hQ' : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ Q)
    (X : IsCrossGluing oY oW oZ (middleCollar T) (handleCollar J Q) v₁ v₂ Ψ) :
    ∃ x C A, IsCollapse T φ N J Q Ψ x C A := by
  obtain ⟨x, w, a, ⟨hx, hx1, hx2, hx3⟩, ⟨hw, hw0, hw1⟩, ha, ha0, ha1, ha2⟩ := exists_coordinates hJ
  obtain ⟨σ, hσ, hσQ⟩ := exists_productMap T hx hw hw0 hQ hQ'
  let D := hQ'.diffeomorphOfBijective hQ
  let f (p : W) : ℂ := a (D.symm p).1
  have hf (y b) : f (Q (y, b)) = a y := congrArg (fun q : S × Circle => (a q.1 : ℂ))
    (D.symm_apply_apply (y, b))
  have hf' : IsCircleMap f := ⟨(contMDiff_coe_sphere.comp ha).comp
    (contMDiff_fst.comp D.symm.contMDiff), fun _ => Circle.norm_coe _⟩
  have hcol (p : FlatTorus 2) : ∀ᶠ q in 𝓝 (p, (0 : ℝ)),
      (middleCollar T q, (1 : ℂ)) = (σ (handleCollar J Q q), f (handleCollar J Q q)) := by
    have h1 : Tendsto (fun q : FlatTorus 2 × ℝ => (torusBand 0 (1 / 4) q).1) (𝓝 (p, 0))
        (𝓝 (FlatTorus.piCircle p 0, 1)) := by
      have h2 : ContinuousAt (fun q : FlatTorus 2 × ℝ => (torusBand 0 (1 / 4) q).1) (p, 0) :=
        ((isLocalDiffeomorph_torusBand 0 (k := 1 / 4) (by norm_num)).contMDiff.continuous.fst
          ).continuousAt
      simpa [ContinuousAt, torusBand] using h2
    have h2 : Continuous fun p : Circle × Circle => (p.2 : ℂ).re + (p.2 : ℂ).im := by fun_prop
    have h3 : Continuous fun p : Circle × Circle => (p.2 : ℂ).im := by fun_prop
    filter_upwards [h1.eventually (hw1 _),
      h1.eventually ((h2.tendsto _).eventually_const_lt (by simp : (0 : ℝ) < _)),
      h1.eventually ((h3.tendsto _).eventually_lt_const (by simp : _ < (1 / 2 : ℝ)))]
      with q k1 k2 k3
    obtain ⟨q', hq', hq''⟩ := hσQ (J (torusBand 0 (1 / 4) q).1) (torusBand 0 (1 / 4) q).2
    refine Prod.ext (((congrArg (gluing T).inr (Subtype.ext ?_)).trans hq'.symm))
      ((hf _ _).trans (Circle.coe_eq_one.2 (ha0 _ (hJ.notMem_torusBand q) k3.le))).symm
    have h4 : w (J (torusBand 0 (1 / 4) q).1) = (torusBand Real.pi (5 / 4) q).1.2 := by
      refine Circle.ext (k1.trans ?_)
      rw [torusBand, torusBand, Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add Real.pi, add_mul,
        Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul, ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [hq'', hx1 _ k2.le, h4]
    rfl
  obtain ⟨C, hC⟩ : ∃ C, C = Sum.elim id σ ∘ Ψ.symm := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Z → ℂ, A = Sum.elim (fun _ => 1) f ∘ Ψ.symm := ⟨_, rfl⟩
  have hl (y) : C (Ψ (.inl y)) = y ∧ A (Ψ (.inl y)) = 1 := by simp [hC, hA]
  have hr (p) : C (Ψ (.inr p)) = σ p ∧ A (Ψ (.inr p)) = f p := by simp [hC, hA]
  have key (z) : (∃ g : Z → Closed T, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z ∧
      ∀ᶠ z' in 𝓝 z, C z' = g z' ∧ A z' = 1) ∨ ∃ g : Z → W, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g z ∧
      ∀ᶠ z' in 𝓝 z, C z' = σ (g z') ∧ A z' = f (g z') := by
    have h1 (z) : (Sum.elim (fun y => (y, (1 : ℂ))) (fun p => (σ p, f p)) ∘ Ψ.symm) z =
        (C z, A z) := by
      obtain ⟨y | y, rfl⟩ := Ψ.surjective z
      · rw [(hl y).1, (hl y).2]; simp
      · rw [(hr y).1, (hr y).2]; simp
    obtain ⟨g, hg, h2⟩ | ⟨g, hg, h2⟩ := X.exists_isLocalDiffeomorphAt
      (f₁ := fun y => (y, (1 : ℂ))) (f₂ := fun p => (σ p, f p)) hcol z
    · exact .inl ⟨g, hg, h2.mono fun z' h3 => Prod.ext_iff.1 ((h1 z').symm.trans h3)⟩
    · exact .inr ⟨g, hg, h2.mono fun z' h3 => Prod.ext_iff.1 ((h1 z').symm.trans h3)⟩
  refine ⟨x, C, A, hx.continuous, hx1, hx2, hx3, fun z => ?_, ⟨fun z => ?_, fun z => ?_⟩, hl,
    fun y b => ?_, fun z => ?_, fun z => ?_⟩
  · obtain ⟨g, hg, h1⟩ | ⟨g, hg, h1⟩ := key z
    exacts [hg.contMDiffAt.congr_of_eventuallyEq (h1.mono fun _ h => h.1),
      ((hσ _).comp z hg.contMDiffAt).congr_of_eventuallyEq (h1.mono fun _ h => h.1)]
  · obtain ⟨g, hg, h1⟩ | ⟨g, hg, h1⟩ := key z
    exacts [contMDiffAt_const.congr_of_eventuallyEq (h1.mono fun _ h => h.2),
      ((hf'.contMDiff _).comp z hg.contMDiffAt).congr_of_eventuallyEq (h1.mono fun _ h => h.2)]
  · obtain ⟨y | y, rfl⟩ := Ψ.surjective z
    exacts [by rw [(hl y).2, norm_one], by rw [(hr y).2, hf'.norm_eq_one]]
  · obtain ⟨q, hq, hq'⟩ := hσQ y b
    refine ⟨q, (hr _).1.trans hq, ?_⟩
    rw [hq', torusCoord_zero, torusCoord_one, torusCoord_two]
    exact ⟨rfl, hw0 y, rfl⟩
  · constructor
    · intro hz
      obtain ⟨y | y, rfl⟩ := Ψ.surjective z
      · rw [(hl y).2] at hz
        norm_num at hz
      · obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective y
        rw [(hr _).2, hf] at hz
        obtain ⟨w, rfl⟩ := ha1 y hz
        exact ⟨w, b, rfl⟩
    · rintro ⟨w, b, rfl⟩
      rw [(hr _).2, hf, (ha2 w).self_of_nhds, Circle.coe_exp, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]
  · obtain ⟨g, hg, h1⟩ | ⟨g, hg, h1⟩ := key z
    · exact .inl ⟨hg.congr_of_eventuallyEq (h1.mono fun _ h => h.1), h1.mono fun _ h => h.2⟩
    refine .inr ⟨h1.mono fun z' h2 => ?_, ?_⟩
    · obtain ⟨⟨y, b⟩, hy⟩ := hQ.surjective (g z')
      obtain ⟨q, hq, hq'⟩ := hσQ y b
      exact ⟨q, by rw [h2.1, ← hy, hq], by rw [hq', torusCoord_one]; exact hw0 y⟩
    have hσ₁ : IsCircleMap (closedAngle T φ ∘ σ) := ⟨(contMDiff_closedAngle T hX hT).comp hσ,
      fun _ => norm_closedAngle T hX hT _⟩
    have hσ₂ : IsCircleMap (surfaceDual T ∘ σ) := ⟨(contMDiff_surfaceDual T).comp hσ,
      fun _ => norm_surfaceDual T _⟩
    obtain ⟨h3, h4⟩ := exists_turnRates_product hJ hQ.surjective hQ' hσ₁ hσ₂ hf' (x := x) (a := a)
      (fun y b => by
        obtain ⟨q, hq, hq'⟩ := hσQ y b
        rw [comp_apply, hq, closedAngle_inr T hX hT, hq', torusCoord_zero]) (fun y b => by
        obtain ⟨q, hq, hq'⟩ := hσQ y b
        rw [comp_apply, hq, surfaceDual_inr_of_re_nonpos T (by
          rw [hq', torusCoord_one]; exact hw0 y), hq', torusCoord_two]) hf hx1 ha1 ha2
    obtain ⟨D, -, hD⟩ := exists_rates_of_isLocalDiffeomorphAt hg
    have hD' {G' : Z → ℂ} {G : W → ℂ} (hG : IsCircleMap G)
        (h : ∀ᶠ z' in 𝓝 z, G' z' = G (g z')) (v) :
        turnRate (fun _ => D.symm v) G' z = turnRate (fun _ => v) G (g z) := by
      rw [hD (hG.contMDiff.mdifferentiableAt (by simp)) h, D.apply_symm_apply]
    have k₁ := hD' hσ₁ (G' := closedAngle T φ ∘ C) (h1.mono fun _ h => congrArg _ h.1)
    have k₂ := hD' hσ₂ (G' := surfaceDual T ∘ C) (h1.mono fun _ h => congrArg _ h.1)
    have k₃ := hD' hf' (h1.mono fun _ h => h.2)
    exact ⟨(h3 (g z)).imp' D.symm fun v hv => by rwa [k₁, k₂], fun hz r s t =>
      (h4 (g z) (h1.self_of_nhds.2.symm.trans hz) r s t).imp' D.symm fun v hv => by
        rwa [k₁, k₂, k₃]⟩

end FurtherProofs.MonopoleKnot
