import Canon.FurtherTheory.StolzTeichner.Bordism
import Canon.FurtherTheory.StolzTeichner.HarmonicSpinor
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneModel

/-!
# Scaled collars

The charts of a family of super Euclidean surfaces may be scaled, `z` by `r²` and `θ` by `r`.  This
multiplies all lengths by `r²`.

## Main definitions

* `FurtherTheory.EuclideanFamily.scale`: the scaled family.
* `FurtherTheory.Collar.scale`: the scaled collar.

## Main results

* `FurtherTheory.Collar.exists_scale`: curves of unit speed in the core and the coefficients of
  spinors along them, in the charts of the scaled collar.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

variable {M N S : CSManifold.{u}}

/-- The coefficient of a function in a multiple of `θ`. -/
theorem CSManifold.HasCoefficient.smul_right {U V : Opens M.space} {a : M.functions U}
    {θ : M.functions V} {x : M.space} {c : ℂ} (h : HasCoefficient a θ x c) {r : ℂ} (hr : r ≠ 0) :
    HasCoefficient a (r • θ) x (r⁻¹ * c) := by
  obtain ⟨W, hU, hV, f, hx, hf, e⟩ := h
  refine ⟨W, hU, hV, r⁻¹ • f, hx, hf.smul hx _, ?_⟩
  rw [e, map_smul, smul_mul_smul_comm, inv_mul_cancel₀ hr, one_smul]

namespace PlanePoint

variable {U : Opens M.space}

/-- The point scaled by `r`, where `z` has the weight two and `θ` the weight one. -/
def scale (m : PlanePoint M U) (r : ℝ) : PlanePoint M U where
  z := (r : ℂ) ^ 2 • m.z
  zbar := (r : ℂ) ^ 2 • m.zbar
  θ := (r : ℂ) • m.θ
  parity_z := by rw [(M.functions U).parity_smul, m.parity_z]
  parity_zbar := by rw [(M.functions U).parity_smul, m.parity_zbar]
  parity_θ := by rw [(M.functions U).parity_smul, m.parity_θ, smul_neg]
  conj x hx := by
    obtain ⟨c, hc, hc'⟩ := m.conj x hx
    refine ⟨_, hc.smul hx _, ?_⟩
    rw [map_mul, map_pow, Complex.conj_ofReal]
    exact hc'.smul hx _

theorem scale_scale_inv (m : PlanePoint M U) {r : ℝ} (hr : r ≠ 0) : (m.scale r).scale r⁻¹ = m := by
  have h : ((r⁻¹ : ℝ) : ℂ) * r = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr]; rfl
  refine PlanePoint.ext ?_ ?_ ?_
  · change _ ^ 2 • _ ^ 2 • _ = _
    rw [smul_smul, ← mul_pow, h, one_pow, one_smul]
  · change _ ^ 2 • _ ^ 2 • _ = _
    rw [smul_smul, ← mul_pow, h, one_pow, one_smul]
  · change _ • _ • _ = _
    rw [smul_smul, h, one_smul]

theorem scale_eq_iff {m m' : PlanePoint M U} {r : ℝ} (hr : r ≠ 0) :
    m.scale r = m' ↔ m = m'.scale r⁻¹ := by
  constructor
  · rintro rfl
    rw [scale_scale_inv m hr]
  · rintro rfl
    have := m'.scale_scale_inv (inv_ne_zero hr)
    rwa [inv_inv] at this

end PlanePoint

namespace PlaneIsometry

variable {V : Opens S.space}

/-- The isometry whose translation is scaled. -/
def scale (g : PlaneIsometry S V) (r : ℝ) : PlaneIsometry S V where
  shift := g.shift.scale r
  spin := g.spin
  parity_spin := g.parity_spin
  norm_spin := g.norm_spin

theorem scale_act (g : PlaneIsometry S V) (m : PlanePoint S V) (r : ℝ) :
    (g.scale r).act (m.scale r) = (g.act m).scale r := by
  refine PlanePoint.ext ?_ ?_ ?_
  · change (r : ℂ) ^ 2 • g.shift.z + (g.spin : S.functions V) ^ 2 * ((r : ℂ) ^ 2 • m.z) =
      (r : ℂ) ^ 2 • (g.shift.z + (g.spin : S.functions V) ^ 2 * m.z)
    rw [mul_smul_comm, smul_add]
  · change (r : ℂ) ^ 2 • g.shift.zbar + (↑g.spin⁻¹ : S.functions V) ^ 2 * ((r : ℂ) ^ 2 • m.zbar) +
      ((r : ℂ) • g.shift.θ) * ((↑g.spin⁻¹ : S.functions V) * ((r : ℂ) • m.θ)) =
        (r : ℂ) ^ 2 • (g.shift.zbar + (↑g.spin⁻¹ : S.functions V) ^ 2 * m.zbar +
          g.shift.θ * ((↑g.spin⁻¹ : S.functions V) * m.θ))
    rw [mul_smul_comm, mul_smul_comm, smul_mul_smul_comm, ← pow_two, smul_add, smul_add]
  · change (r : ℂ) • g.shift.θ + (↑g.spin⁻¹ : S.functions V) * ((r : ℂ) • m.θ) =
      (r : ℂ) • (g.shift.θ + (↑g.spin⁻¹ : S.functions V) * m.θ)
    rw [mul_smul_comm, smul_add]

theorem scale_along (g : PlaneIsometry S V) (p : Hom M S) {W : Opens M.space}
    (hW : W ≤ Opens.comap p.toContinuousMap V) (r : ℝ) :
    (g.scale r).along p hW = (g.along p hW).scale r := by
  refine PlaneIsometry.ext (PlanePoint.ext ?_ ?_ ?_) rfl
  · change M.restrict hW (p.pullback V (_ • _)) = _ • M.restrict hW (p.pullback V _)
    rw [map_smul, map_smul]
  · change M.restrict hW (p.pullback V (_ • _)) = _ • M.restrict hW (p.pullback V _)
    rw [map_smul, map_smul]
  · change M.restrict hW (p.pullback V (_ • _)) = _ • M.restrict hW (p.pullback V _)
    rw [map_smul, map_smul]

end PlaneIsometry

namespace PlaneChart

/-- The chart with scaled coordinates. -/
def scale (c : PlaneChart M) (r : ℝ) : PlaneChart M := ⟨c.domain, c.coords.scale r⟩

variable {p : Hom M S} {c c' : PlaneChart M} {r : ℝ}

theorem IsometricAt.scale {y : M.space} (h : IsometricAt p c c' y) (r : ℝ) :
    IsometricAt p (c.scale r) (c'.scale r) y := by
  obtain ⟨V, g, W, h, h', hV, hy, hs⟩ := h
  refine ⟨V, g.scale r, W, h, h', hV, hy, ?_⟩
  have e {d : PlaneChart M} (h : W ≤ d.domain) :
      (d.scale r).coords.restrict h = (d.coords.restrict h).scale r :=
    PlanePoint.ext (map_smul _ _ _) (map_smul _ _ _) (map_smul _ _ _)
  rw [PlaneIsometry.Sends, e, e, PlaneIsometry.scale_along, PlaneIsometry.scale_act]
  exact congrArg (PlanePoint.scale · r) hs

theorem IsOpenEmbedding.scale (h : c.IsOpenEmbedding p) (hr : r ≠ 0) :
    (c.scale r).IsOpenEmbedding p := by
  obtain ⟨O, hO, h₁, h₂⟩ := h
  refine ⟨(fun x : S.space × ℂ => (x.1, ((r⁻¹ : ℝ) : ℂ) ^ 2 * x.2)) ⁻¹' O,
    hO.preimage (by fun_prop), fun y hy => ?_, fun T f m hm => ?_⟩
  · obtain ⟨w, hw, hwO⟩ := h₁ y hy
    refine ⟨_, hw.smul hy ((r : ℂ) ^ 2), ?_⟩
    change (p y, ((r⁻¹ : ℝ) : ℂ) ^ 2 * ((r : ℂ) ^ 2 * w)) ∈ O
    rwa [← mul_assoc, ← mul_pow, ← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one,
      one_pow, one_mul]
  · refine (existsUnique_congr fun g => and_congr_right fun _ => and_congr_right fun _ => ?_).1
      (h₂ T f (m.scale r⁻¹) fun t => ?_)
    · have e₁ : (c.coords.scale r).pullback g = (c.coords.pullback g).scale r :=
        PlanePoint.ext (map_smul _ _ _) (map_smul _ _ _) (map_smul _ _ _)
      have e₂ : (m.scale r⁻¹).restrict (le_top : Opens.comap g.toContinuousMap c.domain ≤ ⊤) =
          (m.restrict le_top).scale r⁻¹ :=
        PlanePoint.ext (map_smul _ _ _) (map_smul _ _ _) (map_smul _ _ _)
      change c.coords.pullback g = (m.scale r⁻¹).restrict le_top ↔
        (c.coords.scale r).pullback g = m.restrict le_top
      rw [e₁, e₂, PlanePoint.scale_eq_iff hr]
    · obtain ⟨w, hw, hwO⟩ := hm t
      exact ⟨_, hw.smul (U := ⊤) trivial _, hwO⟩

end PlaneChart

variable {r : ℝ}

/-- The family with scaled charts. -/
def EuclideanFamily.scale (Y : EuclideanFamily S) (hr : r ≠ 0) : EuclideanFamily S where
  total := Y.total
  proj := Y.proj
  atlas := (PlaneChart.scale · r) '' Y.atlas
  isOpenEmbedding := by
    rintro _ ⟨c, hc, rfl⟩
    exact (Y.isOpenEmbedding c hc).scale hr
  exists_chart y := let ⟨c, hc, hy⟩ := Y.exists_chart y; ⟨_, ⟨c, hc, rfl⟩, hy⟩
  isometricAt := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ y hy hy'
    exact (Y.isometricAt c hc c' hc' y hy hy').scale r

namespace Collar

/-- The collar with scaled charts. -/
def scale (Y : Collar S) (hr : r ≠ 0) : Collar S where
  toEuclideanFamily := Y.toEuclideanFamily.scale hr
  core := Y.core
  incl := Y.incl
  isEmbedding_incl := Y.isEmbedding_incl
  evenDim_core := Y.evenDim_core
  oddDim_core := Y.oddDim_core
  z_eq_zbar := by
    rintro _ ⟨c, hc, rfl⟩
    exact (map_smul _ _ _).trans ((congrArg _ (Y.z_eq_zbar c hc)).trans (map_smul _ _ _).symm)
  isProperMap_core := Y.isProperMap_core
  plus := Y.plus
  minus := Y.minus
  disjoint_sides := Y.disjoint_sides
  compl_core := Y.compl_core
  core_subset_closure := Y.core_subset_closure

/-- A curve of unit speed in the core and the coefficients of two spinors, in the charts of the
scaled collar. -/
theorem exists_scale {Y : Collar S} (hr : r ≠ 0) {γ : ℝ → Y.core.space} {t : ℝ} {w : ℂ}
    {a b : Y.core.functions ⊤}
    (h : ∀ c ∈ Y.atlas, Y.incl (γ (t / r ^ 2)) ∈ c.domain → ∃ ε v : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ᶠ s in 𝓝 (t / r ^ 2), Y.total.HasValue c.coords.z (Y.incl (γ s)) ↑(v + ε * s)) ∧
      (∀ᶠ y in 𝓝 (Y.incl (γ (t / r ^ 2))), y ∈ Y.plus → ∃ z, Y.total.HasValue c.coords.z y z ∧
        0 < ε * z.im) ∧
      ∃ f g, HasCoefficient a (Y.incl.pullback c.domain c.coords.θ) (γ (t / r ^ 2)) f ∧
        HasCoefficient b (Y.incl.pullback c.domain c.coords.θ) (γ (t / r ^ 2)) g ∧ w = f * g * ε) :
    ∀ c ∈ (Y.scale hr).atlas, Y.incl (γ (t / r ^ 2)) ∈ c.domain → ∃ ε v : ℝ, (ε = 1 ∨ ε = -1) ∧
      (∀ᶠ s in 𝓝 t, Y.total.HasValue c.coords.z (Y.incl (γ (s / r ^ 2))) ↑(v + ε * s)) ∧
      (∀ᶠ y in 𝓝 (Y.incl (γ (t / r ^ 2))), y ∈ Y.plus → ∃ z, Y.total.HasValue c.coords.z y z ∧
        0 < ε * z.im) ∧
      ∃ f g, HasCoefficient a (Y.incl.pullback c.domain c.coords.θ) (γ (t / r ^ 2)) f ∧
        HasCoefficient b (Y.incl.pullback c.domain c.coords.θ) (γ (t / r ^ 2)) g ∧
          w / r ^ 2 = f * g * ε := by
  rintro _ ⟨c, hc, rfl⟩ hy
  obtain ⟨ε, v, hε, hz, hp, f, g, hf, hg, rfl⟩ := h c hc hy
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have hθ : Y.incl.pullback (c.scale r).domain (c.scale r).coords.θ =
      (r : ℂ) • Y.incl.pullback c.domain c.coords.θ := map_smul _ _ _
  refine ⟨ε, r ^ 2 * v, hε, ?_, ?_, (r : ℂ)⁻¹ * f, (r : ℂ)⁻¹ * g, hθ ▸ hf.smul_right hr',
    hθ ▸ hg.smul_right hr', by field_simp⟩
  · filter_upwards [(continuous_id.div_const (r ^ 2)).continuousAt.eventually hz] with s hs
    obtain ⟨O, hO, hsO, -⟩ := hs _ (add_ne_left.2 one_ne_zero)
    have := hs.smul (hO hsO) ((r : ℂ) ^ 2)
    have e : (r : ℂ) ^ 2 * ↑(v + ε * (s / r ^ 2)) = ↑(r ^ 2 * v + ε * s) := by
      push_cast
      field_simp
    exact e ▸ this
  · filter_upwards [hp, c.domain.2.mem_nhds hy] with y hy hyc hyp
    obtain ⟨z, hz, h⟩ := hy hyp
    refine ⟨_, hz.smul hyc ((r : ℂ) ^ 2), ?_⟩
    rw [← Complex.ofReal_pow, Complex.im_ofReal_mul, mul_left_comm]
    exact mul_pos (by positivity) h

end Collar

end FurtherTheory

end
