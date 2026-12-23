import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Submanifold
import Mathlib.Analysis.Calculus.Implicit

/-!
# Transverse functions on a submanifold

Functions on a complex submanifold are transverse at a point when those of them that vanish there
have linearly independent differentials.  The zero set of their product is a divisor with normal
crossings.

## Main definitions

* `FurtherNotions.WeightFiltration.IsTransverseAt Y h y`: on the submanifold `Y` the differentials at
  `y` of the functions `h k` that vanish at `y` are independent.
* `FurtherNotions.WeightFiltration.IsCrossingAt Y D y`: near `y` the subset `D` of the submanifold `Y`
  is a divisor with normal crossings.

## Main results

* `FurtherNotions.WeightFiltration.IsTransverseAt.exists_curve`: curves on which the functions have
  given derivatives.
* `FurtherNotions.WeightFiltration.IsSubmanifoldAt.isTransverseAt`: such curves show that the functions
  are transverse.
-/

open Filter Function Topology

namespace FurtherNotions.WeightFiltration

variable {E F κ κ' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {Y D : Set E} {h : κ → E → ℂ} {y : E}

/-- Near `y` the set `Y` is a submanifold, on which the differentials at `y` of the functions `h k`
that vanish at `y` are linearly independent. -/
def IsTransverseAt (Y : Set E) (h : κ → E → ℂ) (y : E) : Prop :=
  ∃ (r : ℕ) (g : E → Fin r → ℂ), ContDiffAt ℂ 1 g y ∧ (∀ᶠ x in 𝓝 y, x ∈ Y ↔ g x = 0) ∧
    ∀ (a : Fin r → ℂ) (b : κ → ℂ), ∃ v, fderiv ℂ g y v = a ∧
      ∀ k, h k y = 0 → fderiv ℂ (h k) y v = b k

/-- Near `y` the subset `D` of the submanifold `Y` is a divisor with normal crossings: the zero set
of a product of functions with independent differentials on `Y`. -/
def IsCrossingAt (Y D : Set E) (y : E) : Prop :=
  ∃ (s : ℕ) (h : Fin s → E → ℂ), (∀ k, ContDiffAt ℂ 1 (h k) y) ∧ IsTransverseAt Y h y ∧
    ∀ᶠ x in 𝓝 y, x ∈ Y → (x ∈ D ↔ ∃ k, h k x = 0)

/-- Equations with values in a finite-dimensional space show that functions are transverse. -/
theorem isTransverseAt_of_equation [FiniteDimensional ℂ F] {g : E → F} (hg : ContDiffAt ℂ 1 g y)
    (hY : ∀ᶠ x in 𝓝 y, x ∈ Y ↔ g x = 0)
    (hs : ∀ (a : F) (b : κ → ℂ), ∃ v, fderiv ℂ g y v = a ∧
      ∀ k, h k y = 0 → fderiv ℂ (h k) y v = b k) : IsTransverseAt Y h y := by
  let e : F ≃L[ℂ] (Fin (Module.finrank ℂ F) → ℂ) := (Module.finBasis ℂ F).equivFunL
  refine ⟨_, e ∘ g, e.contDiff.contDiffAt.comp y hg, hY.mono fun x hx => ?_, fun a b => ?_⟩
  · rw [hx, comp_apply, map_eq_zero_iff e e.injective]
  · obtain ⟨v, hv, hvb⟩ := hs (e.symm a) b
    refine ⟨v, ?_, hvb⟩
    rw [e.comp_fderiv, ContinuousLinearMap.comp_apply, hv]
    exact e.apply_symm_apply a

namespace IsTransverseAt

/-- Some of several transverse functions are transverse. -/
theorem of_injective {h' : κ' → E → ℂ} (hy : IsTransverseAt Y h y) {f : κ' → κ} (hf : Injective f)
    (hh : ∀ k, h' k = h (f k)) : IsTransverseAt Y h' y := by
  obtain ⟨r, g, hg, hgY, hs⟩ := hy
  obtain rfl := funext hh
  refine ⟨r, g, hg, hgY, fun a b => ?_⟩
  obtain ⟨v, hv, hvb⟩ := hs a (extend f b 0)
  exact ⟨v, hv, fun k hk => (hvb (f k) hk).trans (hf.extend_apply b 0 k)⟩

/-- Functions are transverse only on a submanifold. -/
theorem isSubmanifoldAt (hy : IsTransverseAt Y h y) : IsSubmanifoldAt Y y := by
  obtain ⟨r, g, hg, hgY, hs⟩ := hy
  exact ⟨r, g, hg, fun a => (hs a 0).imp fun v hv => hv.1, hgY⟩

/-- The compositions of transverse functions with a surjective linear map are transverse. -/
theorem preimage {y : F} {P : F →L[ℂ] E} (hy : IsTransverseAt Y h (P y)) (hP : Surjective P)
    (hh : ∀ k, DifferentiableAt ℂ (h k) (P y)) :
    IsTransverseAt (P ⁻¹' Y) (fun k x => h k (P x)) y := by
  obtain ⟨r, g, hg, hgY, hs⟩ := hy
  refine ⟨r, fun x => g (P x), hg.comp y P.contDiff.contDiffAt,
    P.continuous.continuousAt.eventually hgY, fun a b => ?_⟩
  obtain ⟨v, hv, hvb⟩ := hs a b
  obtain ⟨v, rfl⟩ := hP v
  refine ⟨v, ?_, fun k hk => ?_⟩
  · rw [← hv]
    exact congrArg (fun L : F →L[ℂ] Fin r → ℂ => L v)
      ((hg.differentiableAt one_ne_zero).hasFDerivAt.comp y P.hasFDerivAt).fderiv
  · rw [← hvb k hk]
    exact congrArg (fun L : F →L[ℂ] ℂ => L v) ((hh k).hasFDerivAt.comp y P.hasFDerivAt).fderiv

/-- **Transverse functions are independent on the submanifold**: there are curves in it on which
they have given derivatives. -/
theorem exists_curve [CompleteSpace E] (hy : IsTransverseAt Y h y) (hyY : y ∈ Y) (b : κ → ℂ) :
    ∃ (γ : ℂ → E) (v : E), γ 0 = y ∧ HasDerivAt γ v 0 ∧ (∀ᶠ s in 𝓝 0, γ s ∈ Y) ∧
      ∀ k, h k y = 0 → fderiv ℂ (h k) y v = b k := by
  obtain ⟨r, g, hg, hgY, hs⟩ := hy
  obtain ⟨v, hv, hvb⟩ := hs 0 b
  have hg0 : g y = 0 := hgY.self_of_nhds.1 hyY
  have hgs := hg.hasStrictFDerivAt one_ne_zero
  have hr : (fderiv ℂ g y).range = ⊤ :=
    LinearMap.range_eq_top.2 fun a => (hs a 0).imp fun v hv => hv.1
  let γ : ℂ → E := fun s =>
    hgs.implicitFunction g (fderiv ℂ g y) hr (g y) (s • (⟨v, hv⟩ : (fderiv ℂ g y).ker))
  have hγ0 : γ 0 = y := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    have h1 : HasDerivAt (fun s : ℂ => s • (⟨v, hv⟩ : (fderiv ℂ g y).ker)) ⟨v, hv⟩ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (⟨v, hv⟩ : (fderiv ℂ g y).ker)
    have h2 := (hgs.to_implicitFunction hr).hasFDerivAt
    rw [← zero_smul ℂ (⟨v, hv⟩ : (fderiv ℂ g y).ker)] at h2
    exact h2.comp_hasDerivAt 0 h1
  refine ⟨γ, v, hγ0, hγ, ?_, hvb⟩
  have h1 : Tendsto (fun s : ℂ => (g y, s • (⟨v, hv⟩ : (fderiv ℂ g y).ker))) (𝓝 0)
      (𝓝 (g y, 0)) :=
    (by fun_prop : Continuous _).tendsto' _ _ (by simp)
  have h2 : Tendsto γ (𝓝 0) (𝓝 y) := by simpa [ContinuousAt, hγ0] using hγ.continuousAt
  filter_upwards [h1.eventually (hgs.map_implicitFunction_eq hr), h2.eventually hgY] with s h3 h4
  exact h4.2 (h3.trans hg0)

/-- The zero set of a product of finitely many transverse functions is a divisor with normal
crossings. -/
theorem isCrossingAt [Finite κ] (hy : IsTransverseAt Y h y) (hh : ∀ k, ContDiffAt ℂ 1 (h k) y)
    (hD : ∀ᶠ x in 𝓝 y, x ∈ Y → (x ∈ D ↔ ∃ k, h k x = 0)) : IsCrossingAt Y D y := by
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  exact ⟨s, fun k => h (e.symm k), fun k => hh _, hy.of_injective e.symm.injective fun _ => rfl,
    hD.mono fun x hx hxY => (hx hxY).trans e.exists_congr_left⟩

end IsTransverseAt

namespace IsSubmanifoldAt

/-- On a submanifold the empty family of functions is transverse. -/
theorem isTransverseAt_of_isEmpty [IsEmpty κ] (hy : IsSubmanifoldAt Y y) :
    IsTransverseAt Y h y := by
  obtain ⟨r, g, hg, hs, hgY⟩ := hy
  exact ⟨r, g, hg, hgY, fun a b => (hs a).imp fun v hv => ⟨hv, isEmptyElim⟩⟩

/-- Functions are transverse on a submanifold when there are curves in it on which they have given
derivatives. -/
theorem isTransverseAt (hY : IsSubmanifoldAt Y y)
    (hc : ∀ b : κ → ℂ, ∃ (γ : ℂ → E) (v : E), γ 0 = y ∧ HasDerivAt γ v 0 ∧
      (∀ᶠ s in 𝓝 0, γ s ∈ Y) ∧ ∀ k, h k y = 0 → fderiv ℂ (h k) y v = b k) :
    IsTransverseAt Y h y := by
  obtain ⟨r, g, hg, hs, hgY⟩ := hY
  refine ⟨r, g, hg, hgY, fun a b => ?_⟩
  obtain ⟨w, hw⟩ := hs a
  obtain ⟨γ, v, hγ0, hγ, hγY, hv⟩ := hc fun k => b k - fderiv ℂ (h k) y w
  refine ⟨w + v, ?_, fun k hk => by rw [map_add, hv k hk, add_sub_cancel]⟩
  -- the equations vanish on the curve
  have h1 : HasDerivAt (g ∘ γ) (fderiv ℂ g y v) 0 := by
    rw [← hγ0] at hg ⊢
    exact (hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hγ
  have h2 : g ∘ γ =ᶠ[𝓝 0] fun _ => 0 := by
    have h3 : Tendsto γ (𝓝 0) (𝓝 y) := by simpa [ContinuousAt, hγ0] using hγ.continuousAt
    filter_upwards [hγY, h3.eventually hgY] with s h4 h5 using h5.1 h4
  rw [map_add, hw, h1.unique ((hasDerivAt_const (0 : ℂ) (0 : Fin r → ℂ)).congr_of_eventuallyEq h2),
    add_zero]

end IsSubmanifoldAt

namespace IsCrossingAt

/-- A divisor with normal crossings lies on a submanifold. -/
theorem isSubmanifoldAt (hy : IsCrossingAt Y D y) : IsSubmanifoldAt Y y := by
  obtain ⟨_, _, -, h, -⟩ := hy
  exact h.isSubmanifoldAt

/-- The preimage of a divisor with normal crossings under a surjective linear map is one. -/
theorem preimage {y : F} {P : F →L[ℂ] E} (hy : IsCrossingAt Y D (P y)) (hP : Surjective P) :
    IsCrossingAt (P ⁻¹' Y) (P ⁻¹' D) y := by
  obtain ⟨s, h, hh, hs, hD⟩ := hy
  exact ⟨s, fun k x => h k (P x), fun k => (hh k).comp y P.contDiff.contDiffAt,
    hs.preimage hP fun k => (hh k).differentiableAt one_ne_zero,
    P.continuous.continuousAt.eventually hD⟩

end IsCrossingAt

end FurtherNotions.WeightFiltration
