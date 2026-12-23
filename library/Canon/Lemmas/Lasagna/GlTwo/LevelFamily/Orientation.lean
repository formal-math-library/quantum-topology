/-
The co-orientation of a level family read on the planes tangent to it over a path.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Basic
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Straighten

/-!
# Positive frames of the levels over a path

Over a transversal path the family is a surface of space-time.  A frame of a tangent plane is
positive when it is so for one, and then for every, pair of equations there.  Some pair of linear
forms has the sign of this orientation on the plane, and tangent vectors are killed by the
differential of the equations.

## Main definitions and results

* `LevelFamily.IsTangentFrame`, `LevelFamily.IsPositiveFrame`;
* `LevelFamily.isPositiveFrame_of_eqn`: one pair of equations decides;
* `LevelFamily.exists_forms`: the forms.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- A completing map for which the coordinate vectors form a positive frame. -/
theorem exists_positive_complement (D : R3 × ℝ →L[ℝ] ℝ × ℝ) (hD : Function.Surjective D) :
    ∃ π : R3 × ℝ →L[ℝ] ℝ × ℝ, Function.Bijective (π.prod D) ∧ ∀ u w a b : R3 × ℝ,
      π u = (1, 0) → D u = 0 → π w = (0, 1) → D w = 0 → π a = 0 → D a = (1, 0) →
        π b = 0 → D b = (0, 1) → 0 < frameDet u w a b := by
  obtain ⟨π, hπ⟩ := exists_complement (F := ℝ × ℝ) D hD (by simp)
  obtain ⟨u, hu⟩ := hπ.2 (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))
  obtain ⟨w, hw⟩ := hπ.2 (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ)))
  obtain ⟨a, ha⟩ := hπ.2 (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)))
  obtain ⟨b, hb⟩ := hπ.2 (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)))
  simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hu hw ha hb
  have hne : frameDet u w a b ≠ 0 := by
    refine frameDet_ne_zero hu.2 hw.2 (fun x y h => ?_) ha.2 hb.2
    have h' := congrArg π h
    simpa [hu.1, hw.1] using h'
  have huniq : ∀ {v v' : R3 × ℝ}, π v = π v' → D v = D v' → v = v' := fun h h' =>
    hπ.1 (by simp [h, h'])
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · set σ : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
    refine ⟨σ.comp π, ⟨fun x y h => ?_, fun y => ?_⟩, fun u' w' a' b' h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    · simp [σ, Prod.ext_iff] at h
      exact huniq (Prod.ext h.1.2 h.1.1) (Prod.ext h.2.1 h.2.2)
    · obtain ⟨x, hx⟩ := hπ.2 (y.1.swap, y.2)
      simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hx
      exact ⟨x, by simp [σ, hx.1, hx.2]⟩
    · simp [σ, Prod.ext_iff] at h1 h3 h5 h7
      rw [huniq (v := u') (v' := w) (by rw [hw.1]; exact Prod.ext h1.2 h1.1) (by rw [h2, hw.2]; rfl),
        huniq (v := w') (v' := u) (by rw [hu.1]; exact Prod.ext h3.2 h3.1) (by rw [h4, hu.2]; rfl),
        huniq (v := a') (v' := a) (by rw [ha.1]; exact Prod.ext h5.2 h5.1) (by rw [h6, ha.2]),
        huniq (v := b') (v' := b) (by rw [hb.1]; exact Prod.ext h7.2 h7.1) (by rw [h8, hb.2])]
      have h := frameDet_change_left u w a b 0 1 1 0
      simp at h
      linarith
  · refine ⟨π, hπ, fun u' w' a' b' h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
    rw [huniq (v := u') (v' := u) (by rw [hu.1, h1]) (by rw [h2, hu.2]; rfl),
      huniq (v := w') (v' := w) (by rw [hw.1, h3]) (by rw [h4, hw.2]; rfl),
      huniq (v := a') (v' := a) (by rw [ha.1, h5]; rfl) (by rw [h6, ha.2]),
      huniq (v := b') (v' := b) (by rw [hb.1, h7]; rfl) (by rw [h8, hb.2])]
    exact hlt

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {γ : ℝ → Q}

/-- Two independent vectors at `z` which all equations over the path kill. -/
def IsTangentFrame (W : LevelFamily Q) (γ : ℝ → Q) (z u w : R3 × ℝ) : Prop :=
  (∀ U g, W.IsEquation U g → pathPoint γ z ∈ U →
    fderiv ℝ (g ∘ pathPoint γ) z u = 0 ∧ fderiv ℝ (g ∘ pathPoint γ) z w = 0) ∧
    ∀ x y : ℝ, x • u + y • w = 0 → x = 0 ∧ y = 0

/-- The frame is positive for the co-orientation. -/
def IsPositiveFrame (W : LevelFamily Q) (γ : ℝ → Q) (z u w : R3 × ℝ) : Prop :=
  ∀ U g, W.IsEquation U g → pathPoint γ z ∈ U → ∀ a b,
    fderiv ℝ (g ∘ pathPoint γ) z a = (1, 0) → fderiv ℝ (g ∘ pathPoint γ) z b = (0, 1) →
      0 < frameDet u w a b

/-- Near a point over which an equation is defined it gives the zero set, smoothly. -/
theorem eqn_comp (hγ : ContDiff ℝ ∞ γ) {U : Set (Q × R3)} {g : Q × R3 → ℝ × ℝ}
    (hg : W.IsEquation U g) :
    IsOpen (pathPoint γ ⁻¹' U) ∧ ContDiffOn ℝ ∞ (g ∘ pathPoint γ) (pathPoint γ ⁻¹' U) ∧
      ∀ z ∈ pathPoint γ ⁻¹' U, pathPoint γ z ∈ W.carrier ↔ (g ∘ pathPoint γ) z = 0 := by
  obtain ⟨hU, hgs, hz, -⟩ := W.isEquation' U g hg
  exact ⟨hU.preimage (contDiff_pathPoint hγ).continuous,
    hgs.comp (contDiff_pathPoint hγ).contDiffOn (mapsTo_preimage _ U), fun z h => hz _ h⟩

/-- A differentiable map into the levels has tangent values. -/
theorem fderiv_eqn_eq_zero (hγ : ContDiff ℝ ∞ γ) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {φ : P → R3 × ℝ} {r : P} (hφ : DifferentiableAt ℝ φ r)
    (hmem : ∀ᶠ x in 𝓝 r, pathPoint γ (φ x) ∈ W.carrier) {U : Set (Q × R3)} {g : Q × R3 → ℝ × ℝ}
    (hg : W.IsEquation U g) (hr : pathPoint γ (φ r) ∈ U) (v : P) :
    fderiv ℝ (g ∘ pathPoint γ) (φ r) (fderiv ℝ φ r v) = 0 := by
  obtain ⟨hU, hs, hz⟩ := eqn_comp hγ hg
  have h0 : ((g ∘ pathPoint γ) ∘ φ) =ᶠ[𝓝 r] fun _ => (0 : ℝ × ℝ) := by
    filter_upwards [hmem, hφ.continuousAt.preimage_mem_nhds (hU.mem_nhds hr)] with x hx hxU
    exact (hz _ hxU).1 hx
  have h := h0.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp r ((hs.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)) hφ,
    fderiv_const_apply] at h
  exact DFunLike.congr_fun h v

/-- One pair of equations decides positivity. -/
theorem isPositiveFrame_of_eqn (hγ : W.IsTransversal γ) {z u w : R3 × ℝ}
    (hz : pathPoint γ z ∈ W.carrier) (ht : W.IsTangentFrame γ z u w) {U : Set (Q × R3)}
    {g : Q × R3 → ℝ × ℝ} (hg : W.IsEquation U g) (hU : pathPoint γ z ∈ U) {a b : R3 × ℝ}
    (ha : fderiv ℝ (g ∘ pathPoint γ) z a = (1, 0)) (hb : fderiv ℝ (g ∘ pathPoint γ) z b = (0, 1))
    (h : 0 < frameDet u w a b) : W.IsPositiveFrame γ z u w := by
  intro U' g' hg' hU' a' b' ha' hb'
  refine (frameDet_pos_iff (ht.1 U' g' hg' hU').1 (ht.1 U' g' hg' hU').2 ht.2 ha' hb' ?_).2 h
  have hc := W.compatible' U g U' g' hg hg' _ hz hU hU' (a.2 • deriv γ z.2, a.1)
    (b.2 • deriv γ z.2, b.1) (by rw [← fderiv_comp_pathPoint hγ.1 hg hU, ha])
    (by rw [← fderiv_comp_pathPoint hγ.1 hg hU, hb])
  rwa [← fderiv_comp_pathPoint hγ.1 hg' hU', ← fderiv_comp_pathPoint hγ.1 hg' hU'] at hc

/-- A combination of a positive frame is positive exactly when its determinant is. -/
theorem isPositiveFrame_combination_iff (hγ : W.IsTransversal γ) {z u w : R3 × ℝ}
    (hz : pathPoint γ z ∈ W.carrier) {x y p q : ℝ}
    (hpos : W.IsPositiveFrame γ z u w) :
    W.IsPositiveFrame γ z (x • u + y • w) (p • u + q • w) ↔ 0 < x * q - y * p := by
  obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hz (hγ.2.2.1 z.2)
  obtain ⟨a, ha⟩ := hγ.2.2.2 U g hg z ⟨hU, hz⟩ (1, 0)
  obtain ⟨b, hb⟩ := hγ.2.2.2 U g hg z ⟨hU, hz⟩ (0, 1)
  constructor
  · intro h
    have h1 := h U g hg hU a b ha hb
    rw [frameDet_change_left] at h1
    exact (mul_pos_iff_of_pos_right (hpos U g hg hU a b ha hb)).1 h1
  · intro h U' g' hg' hU' a' b' ha' hb'
    rw [frameDet_change_left]
    exact mul_pos h (hpos U' g' hg' hU' a' b' ha' hb')

/-- Linear forms with the sign of the co-orientation on the tangent plane. -/
theorem exists_forms (hγ : W.IsTransversal γ) {z : R3 × ℝ} (hz : pathPoint γ z ∈ W.carrier) :
    ∃ ab : ((R3 × ℝ) →L[ℝ] ℝ) × ((R3 × ℝ) →L[ℝ] ℝ), ∀ u w, W.IsTangentFrame γ z u w →
      (0 < Knot.wedge ab u w ↔ W.IsPositiveFrame γ z u w) := by
  obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hz (hγ.2.2.1 z.2)
  set D := fderiv ℝ (g ∘ pathPoint γ) z
  obtain ⟨π, hπ, hpos⟩ := exists_positive_complement D (hγ.2.2.2 U g hg z ⟨hU, hz⟩)
  refine ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).comp π, (ContinuousLinearMap.snd ℝ ℝ ℝ).comp π),
    fun u w ht => ?_⟩
  obtain ⟨u₀, hu₀⟩ := hπ.2 (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))
  obtain ⟨w₀, hw₀⟩ := hπ.2 (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ)))
  obtain ⟨a, ha⟩ := hπ.2 (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)))
  obtain ⟨b, hb⟩ := hπ.2 (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)))
  simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq] at hu₀ hw₀ ha hb
  have hD : ∀ v, D v = 0 → v = (π v).1 • u₀ + (π v).2 • w₀ := fun v hv =>
    hπ.1 (by simp [hv, hu₀.1, hu₀.2, hw₀.1, hw₀.2, Prod.ext_iff])
  have hkey : frameDet u w a b = ((π u).1 * (π w).2 - (π u).2 * (π w).1) *
      frameDet u₀ w₀ a b := by
    conv_lhs => rw [hD u (ht.1 U g hg hU).1, hD w (ht.1 U g hg hU).2]
    rw [frameDet_change_left]
  have h₀ : 0 < frameDet u₀ w₀ a b :=
    hpos u₀ w₀ a b hu₀.1 hu₀.2 hw₀.1 hw₀.2 ha.1 ha.2 hb.1 hb.2
  have hw : Knot.wedge ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp π,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp π) u w =
        (π u).1 * (π w).2 - (π u).2 * (π w).1 := by
    simp [Knot.wedge]
    ring
  rw [hw]
  constructor
  · intro h
    exact isPositiveFrame_of_eqn hγ hz ht hg hU ha.2 hb.2 (hkey ▸ mul_pos h h₀)
  · intro h
    have h1 := h U g hg hU a b ha.2 hb.2
    rw [hkey] at h1
    exact (mul_pos_iff_of_pos_right h₀).1 h1

end LevelFamily

end Lasagna.GlTwo

end
