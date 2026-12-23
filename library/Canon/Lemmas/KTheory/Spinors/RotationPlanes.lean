/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isometric representations of connected commutative groups

A finite-dimensional real inner product space on which a connected commutative group acts
continuously by linear isometries is the orthogonal sum of lines on which the group is trivial
and planes that it turns by characters to the circle.  On a minimal invariant subspace a
symmetric endomorphism that commutes with the group is a scalar; so the group fixes it or turns
it by one complex structure.

## Main results

* `KTheory.Spinors.exists_fixed_or_turned`: a fixed vector or a turned plane.
* `KTheory.Spinors.exists_turn_coordinates`: the coordinates.
-/

noncomputable section

open Module Topology
open scoped RealInnerProductSpace

namespace KTheory.Spinors

variable {T E : Type*} [CommGroup T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : T →* Module.End ℝ E}

section Isometric

variable (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

/-- An element of the group and its inverse cancel. -/
theorem map_inv_apply_map_apply (g : T) (x : E) : ρ g⁻¹ (ρ g x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- An element of the group and its inverse cancel in the other order. -/
theorem map_apply_map_inv_apply (g : T) (x : E) : ρ g (ρ g⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

include hρ in
/-- The transpose of an element of the group is its inverse. -/
theorem inner_map_apply (g : T) (x y : E) : ⟪ρ g x, y⟫ = ⟪x, ρ g⁻¹ y⟫ := by
  conv_lhs => rw [← map_apply_map_inv_apply (ρ := ρ) g y]
  exact (⟨ρ g, hρ g⟩ : E →ₗᵢ[ℝ] E).inner_map_map x _

/-- The elements of the group commute. -/
theorem map_apply_comm (g h : T) (x : E) : ρ g (ρ h x) = ρ h (ρ g x) := by
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

end Isometric

variable [FiniteDimensional ℝ E]

/-- On a minimal invariant subspace a symmetric endomorphism that commutes with the group is a
scalar. -/
theorem exists_eq_smul_of_symmetric {W : Submodule ℝ E} (hW : W ≠ ⊥)
    (hmin : ∀ W' : Submodule ℝ E, W' ≠ ⊥ → (∀ g, ∀ x ∈ W', ρ g x ∈ W') → ¬W' < W)
    (hinv : ∀ g, ∀ x ∈ W, ρ g x ∈ W) (A : Module.End ℝ E) (hA : ∀ x ∈ W, A x ∈ W)
    (hsym : ∀ x ∈ W, ∀ y ∈ W, ⟪A x, y⟫ = ⟪x, A y⟫)
    (hcomm : ∀ g, ∀ x ∈ W, A (ρ g x) = ρ g (A x)) : ∃ a : ℝ, ∀ x ∈ W, A x = a • x := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  have hA' : (A.restrict hA).IsSymmetric := fun x y => hsym x x.2 y y.2
  obtain ⟨a, ha⟩ : ∃ a, Module.End.HasEigenvalue (A.restrict hA) a :=
    ⟨_, hA'.hasEigenvalue_iSup_of_finiteDimensional⟩
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  let W' : Submodule ℝ E := W ⊓ LinearMap.ker (A - a • 1)
  have hmem : ∀ {x}, x ∈ W' ↔ x ∈ W ∧ A x = a • x := fun {x} => by
    simp [W', sub_eq_zero]
  have hne : W' ≠ ⊥ := fun h => hv.2 <| Subtype.ext <| by
    have : (v : E) ∈ W' := hmem.2 ⟨v.2, congrArg Subtype.val hv.apply_eq_smul⟩
    simpa [h] using this
  have hinv' : ∀ g, ∀ x ∈ W', ρ g x ∈ W' := fun g x hx => hmem.2
    ⟨hinv g x (hmem.1 hx).1, by rw [hcomm g x (hmem.1 hx).1, (hmem.1 hx).2, map_smul]⟩
  have hWW : W' = W := eq_of_le_of_not_lt inf_le_left (hmin W' hne hinv')
  exact ⟨a, fun x hx => (hmem.1 (hWW ▸ hx)).2⟩

variable [TopologicalSpace T] [PreconnectedSpace T]

/-- **A connected commutative group of isometries of a space that is not zero fixes a unit vector
or turns an orthonormal pair by a character.** -/
theorem exists_fixed_or_turned [Nontrivial E] (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun g => ρ g x) :
    ∃ w : E, ‖w‖ = 1 ∧ ((∀ g, ρ g w = w) ∨
      ∃ (u : E) (χ : T →ₜ* Circle), ‖u‖ = 1 ∧ ⟪w, u⟫ = 0 ∧
        (∀ g, ρ g w = (χ g : ℂ).re • w + (χ g : ℂ).im • u) ∧
        ∀ g, ρ g u = -(χ g : ℂ).im • w + (χ g : ℂ).re • u) := by
  obtain ⟨W, ⟨hW, hinv⟩, hmin'⟩ := (InvImage.wf
      (fun W : Submodule ℝ E => finrank ℝ W) wellFounded_lt).has_min
    {W | W ≠ ⊥ ∧ ∀ g, ∀ x ∈ W, ρ g x ∈ W}
    ⟨⊤, top_ne_bot, fun _ _ _ => Submodule.mem_top⟩
  have hmin : ∀ W' : Submodule ℝ E, W' ≠ ⊥ → (∀ g, ∀ x ∈ W', ρ g x ∈ W') → ¬W' < W :=
    fun W' h₁ h₂ hlt => hmin' W' ⟨h₁, h₂⟩ (Submodule.finrank_lt_finrank_of_lt hlt)
  obtain ⟨w₀, hw₀W, hw₀⟩ := W.ne_bot_iff.1 hW
  obtain ⟨w, hwW, hw⟩ : ∃ w ∈ W, ‖w‖ = 1 :=
    ⟨(‖w₀‖⁻¹ : ℝ) • w₀, W.smul_mem _ hw₀W, norm_smul_inv_norm hw₀⟩
  have hww : ⟪w, w⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  refine ⟨w, hw, ?_⟩
  let a : T → ℝ := fun g => ⟪ρ g w, w⟫
  have ha : Continuous a := (hc w).inner continuous_const
  -- an element plus its inverse is a scalar on the minimal subspace
  have hsum : ∀ g, ∀ x ∈ W, ρ g x + ρ g⁻¹ x = (2 * a g) • x := fun g => by
    obtain ⟨c, hc'⟩ := exists_eq_smul_of_symmetric hW hmin hinv (ρ g + ρ g⁻¹)
      (fun x hx => W.add_mem (hinv g x hx) (hinv g⁻¹ x hx))
      (fun x _ y _ => by
        simp only [LinearMap.add_apply, inner_add_left, inner_add_right, inner_map_apply hρ,
          inv_inv]
        rw [add_comm])
      (fun h x _ => by
        simp only [LinearMap.add_apply, map_add, map_apply_comm (ρ := ρ) _ h])
    intro x hx
    have h₁ := congrArg (fun v => ⟪v, w⟫) (hc' w hwW)
    simp only [LinearMap.add_apply, inner_add_left, inner_smul_left, hww, conj_trivial,
      mul_one, inner_map_apply hρ g⁻¹ w w, inv_inv] at h₁
    rw [real_inner_comm (ρ g w) w] at h₁
    rw [← show c = 2 * a g by rw [two_mul]; exact h₁.symm]
    exact hc' x hx
  have hsq : ∀ g, ‖ρ g w - a g • w‖ ^ 2 = 1 - a g ^ 2 := fun g => by
    rw [norm_sub_sq_real, inner_smul_right, hρ, hw, norm_smul, hw, Real.norm_eq_abs]
    simp only [a, mul_one, sq_abs]
    ring
  by_cases htriv : ∀ g, a g ^ 2 = 1
  · left
    have hfix : ∀ g, ρ g w = a g • w := fun g =>
      sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((hsq g).trans (by rw [htriv g, sub_self]))))
    intro g
    rcases mul_self_eq_one_iff.1 ((sq (a g)).symm.trans (htriv g)) with h | h
    · rw [hfix, h, one_smul]
    · have h1 : a 1 = 1 := by simp [a, hw]
      obtain ⟨g', hg'⟩ := intermediate_value_univ g 1 ha
        (show (0 : ℝ) ∈ Set.Icc (a g) (a 1) by rw [h, h1]; norm_num)
      simpa [hg'] using htriv g'
  · right
    obtain ⟨g₀, hg₀⟩ := not_forall.1 htriv
    have hs : 0 < 1 - a g₀ ^ 2 := lt_of_le_of_ne (by rw [← hsq]; positivity)
      (fun h => hg₀ (by linarith))
    set s := Real.sqrt (1 - a g₀ ^ 2)
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    let J : Module.End ℝ E := s⁻¹ • (ρ g₀ - a g₀ • 1)
    have hJ : ∀ x, J x = s⁻¹ • (ρ g₀ x - a g₀ • x) := fun x => rfl
    have hJW : ∀ x ∈ W, J x ∈ W := fun x hx =>
      W.smul_mem _ (W.sub_mem (hinv g₀ x hx) (W.smul_mem _ hx))
    have hJskew : ∀ x ∈ W, ∀ y ∈ W, ⟪J x, y⟫ = -⟪x, J y⟫ := fun x _ y hy => by
      simp only [hJ, inner_smul_left, inner_sub_left, inner_smul_right, inner_sub_right,
        conj_trivial, inner_map_apply hρ]
      have h := congrArg (fun v => ⟪x, v⟫) (hsum g₀ y hy)
      simp only [inner_add_right, inner_smul_right] at h
      linear_combination s⁻¹ * h
    have hJcomm : ∀ h, ∀ x, J (ρ h x) = ρ h (J x) := fun h x => by
      rw [hJ, hJ, map_smul, map_sub, map_smul, map_apply_comm]
    have hJJ : ∀ x ∈ W, J (J x) = -x := fun x hx => by
      have h := hsum g₀ (ρ g₀ x) (hinv g₀ x hx)
      rw [map_inv_apply_map_apply, ← eq_sub_iff_add_eq] at h
      have hss : s ^ 2 = 1 - a g₀ ^ 2 := Real.sq_sqrt hs.le
      rw [hJ x, map_smul, map_sub, map_smul, hJ, hJ, h]
      match_scalars
      · ring
      · field_simp
        linear_combination hss
    let b : T → ℝ := fun g => ⟪ρ g w, J w⟫
    -- every element is a combination of the identity and the complex structure
    have hcomb : ∀ g, ∀ x ∈ W, ρ g x = a g • x + b g • J x := by
      intro g
      obtain ⟨c, hc'⟩ := exists_eq_smul_of_symmetric hW hmin hinv (J * (ρ g - ρ g⁻¹))
        (fun x hx => hJW _ (W.sub_mem (hinv g x hx) (hinv g⁻¹ x hx)))
        (fun x hx y hy => by
          rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.sub_apply,
            hJskew _ (W.sub_mem (hinv g x hx) (hinv g⁻¹ x hx)) y hy]
          simp only [inner_sub_left, inner_sub_right, inner_map_apply hρ,
            inv_inv, map_sub, hJcomm]
          ring)
        (fun h x _ => by
          simp only [Module.End.mul_apply, LinearMap.sub_apply, map_sub, hJcomm,
            map_apply_comm (ρ := ρ) _ h])
      have hdiff : ∀ x ∈ W, ρ g x - ρ g⁻¹ x = -c • J x := fun x hx => by
        have h := congrArg J (hc' x hx)
        rw [Module.End.mul_apply, LinearMap.sub_apply, hJJ _ (W.sub_mem (hinv g x hx) (hinv g⁻¹ x hx)), map_smul]
          at h
        rw [neg_smul, ← h, neg_neg]
      have hhalf : ∀ x ∈ W, ρ g x = a g • x + (-c / 2) • J x := fun x hx => by
        have h₂ : (2 : ℝ) • ρ g x = (2 * a g) • x + -c • J x := by
          rw [← hsum g x hx, ← hdiff x hx, two_smul]
          abel
        have h₃ := congrArg ((2 : ℝ)⁻¹ • ·) h₂
        simp only [smul_add, smul_smul] at h₃
        norm_num at h₃
        rw [h₃]
        module
      have hb : -c / 2 = b g := by
        have hJw : ⟪J w, J w⟫ = (1 : ℝ) := by
          rw [hJskew w hwW _ (hJW w hwW), hJJ w hwW, inner_neg_right, neg_neg, hww]
        have hwJ : ⟪w, J w⟫ = (0 : ℝ) := by
          have := hJskew w hwW w hwW
          rw [real_inner_comm] at this
          linarith
        simp only [b]
        rw [hhalf w hwW, inner_add_left, inner_smul_left, inner_smul_left, hwJ, hJw]
        simp
      exact fun x hx => hb ▸ hhalf x hx
    have hu : ⟪w, J w⟫ = (0 : ℝ) := by
      have := hJskew w hwW w hwW
      rw [real_inner_comm] at this
      linarith
    have hu1 : ⟪J w, J w⟫ = (1 : ℝ) := by
      rw [hJskew w hwW _ (hJW w hwW), hJJ w hwW, inner_neg_right, neg_neg, hww]
    have hnorm : ∀ g, ‖(⟨a g, b g⟩ : ℂ)‖ = 1 := fun g => by
      have h : ⟪ρ g w, ρ g w⟫ = (1 : ℝ) := by
        rw [real_inner_self_eq_norm_sq, hρ, hw, one_pow]
      rw [hcomb g w hwW] at h
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, hu, real_inner_comm w (J w), hu1, hww] at h
      rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
      linarith
    let χ : T →ₜ* Circle :=
      { toFun := fun g => ⟨⟨a g, b g⟩, mem_sphere_zero_iff_norm.2 (hnorm g)⟩
        map_one' := Subtype.ext (Complex.ext (by simp [a, hw]) (by simp [b, hu]))
        map_mul' := fun g h => by
          have hmul : ρ (g * h) w =
              (a g * a h - b g * b h) • w + (a g * b h + b g * a h) • J w := by
            rw [map_mul, Module.End.mul_apply, hcomb h w hwW, map_add, map_smul, map_smul,
              hcomb g w hwW, hcomb g _ (hJW w hwW), hJJ w hwW]
            module
          refine Subtype.ext (Complex.ext ?_ ?_)
          · show a (g * h) = a g * a h - b g * b h
            simp only [a] at hmul ⊢
            rw [hmul, inner_add_left, inner_smul_left, inner_smul_left,
              real_inner_comm w (J w), hu, hww]
            simp
          · show b (g * h) = a g * b h + b g * a h
            simp only [b] at hmul ⊢
            rw [hmul, inner_add_left, inner_smul_left, inner_smul_left, hu, hu1]
            simp
        continuous_toFun := Continuous.subtype_mk
          ((Complex.equivRealProdCLM.symm.continuous.comp
            (ha.prodMk ((hc w).inner (continuous_const (y := J w))))).congr fun g => Complex.ext (by simp [a])
              (by simp [b])) _ }
    refine ⟨J w, χ, ?_, hu, fun g => hcomb g w hwW, fun g => ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq, hu1]
    · rw [hcomb g _ (hJW w hwW), hJJ w hwW]
      show a g • J w + b g • -w = -b g • w + a g • J w
      module

/-- **Coordinates of fixed lines and turned planes.** -/
theorem exists_turn_coordinates (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => ρ g x) :
    ∃ (k n : ℕ) (χ : Fin n → (T →ₜ* Circle)) (L : E ≃ₗ[ℝ] (Fin k → ℝ) × (Fin n → ℂ)),
      (∀ g x, L (ρ g x) = ((L x).1, fun i => (χ i g : ℂ) * (L x).2 i)) ∧
      ∀ x, ‖x‖ ^ 2 = ∑ i, (L x).1 i ^ 2 + ∑ i, ‖(L x).2 i‖ ^ 2 := by
  induction hN : finrank ℝ E using Nat.strong_induction_on generalizing E with
  | _ N ih =>
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨0, 0, Fin.elim0, LinearEquiv.ofSubsingleton _ _, fun g x => Subsingleton.elim _ _,
      fun x => by simp [Subsingleton.elim x 0]⟩
  obtain ⟨w, hw, hcase⟩ := exists_fixed_or_turned hρ hc
  have hww : ⟪w, w⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
  -- the representation on an invariant subspace
  have hsub : ∀ (F : Submodule ℝ E), (∀ g, ∀ x ∈ F, ρ g x ∈ F) → F ≠ ⊤ →
      ∃ (k n : ℕ) (χ : Fin n → (T →ₜ* Circle)) (L : F ≃ₗ[ℝ] (Fin k → ℝ) × (Fin n → ℂ)),
        (∀ g (x : F) (y : F), (y : E) = ρ g x →
          L y = ((L x).1, fun i => (χ i g : ℂ) * (L x).2 i)) ∧
        ∀ x : F, ‖(x : E)‖ ^ 2 = ∑ i, (L x).1 i ^ 2 + ∑ i, ‖(L x).2 i‖ ^ 2 := by
    intro F hF hFtop
    let ρF : T →* Module.End ℝ F :=
      { toFun := fun g => (ρ g).restrict (hF g)
        map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
        map_mul' := fun g h => LinearMap.ext fun x => Subtype.ext (by simp) }
    obtain ⟨k, n, χ, L, hL, hn⟩ := ih (finrank ℝ F) (hN ▸ Submodule.finrank_lt hFtop)
      (ρ := ρF) (fun g x => hρ g x) (fun x => (hc (x : E)).subtype_mk _) rfl
    exact ⟨k, n, χ, L, fun g x y h => by rw [show y = ρF g x from Subtype.ext h]; exact hL g x, hn⟩
  rcases hcase with hfix | ⟨u, χ₀, hu, hwu, hρw, hρu⟩
  · let F : Submodule ℝ E := LinearMap.ker (innerₛₗ ℝ w)
    have hFmem : ∀ {x}, x ∈ F ↔ ⟪w, x⟫ = (0 : ℝ) := fun {x} => LinearMap.mem_ker
    have hinner : ∀ g x, ⟪w, ρ g x⟫ = ⟪w, x⟫ := fun g x => by
      rw [real_inner_comm, inner_map_apply hρ, hfix, real_inner_comm]
    have hF : ∀ g, ∀ x ∈ F, ρ g x ∈ F := fun g x hx =>
      hFmem.2 ((hinner g x).trans (hFmem.1 hx))
    obtain ⟨k, n, χ, L, hL, hn⟩ := hsub F hF fun h => by
      have := hFmem.1 (h ▸ Submodule.mem_top : w ∈ F)
      rw [hww] at this
      exact one_ne_zero this
    have hproj : ∀ x, x - ⟪w, x⟫ • w ∈ F := fun x => hFmem.2 <| by
      rw [inner_sub_right, inner_smul_right, hww, mul_one, sub_self]
    let P : E →ₗ[ℝ] F :=
      (LinearMap.id - (innerₛₗ ℝ w).smulRight w).codRestrict F hproj
    let Φ : E →ₗ[ℝ] (Fin (k + 1) → ℝ) × (Fin n → ℂ) :=
      { toFun := fun x => (Fin.cons ⟪w, x⟫ (L (P x)).1, (L (P x)).2)
        map_add' := fun x y => by
          refine Prod.ext (funext fun i => ?_) ?_
          · refine Fin.cases ?_ (fun j => ?_) i <;> simp [inner_add_right]
          · simp
        map_smul' := fun r x => by
          refine Prod.ext (funext fun i => ?_) ?_
          · refine Fin.cases ?_ (fun j => ?_) i <;> simp [inner_smul_right]
          · simp }
    have hsplit : ∀ x, (P x : E) + ⟪w, x⟫ • w = x := fun x => sub_add_cancel x _
    have hbij : Function.Bijective Φ := by
      refine ⟨fun x y h => ?_, fun ⟨r, z⟩ => ?_⟩
      · have h₀ : ⟪w, x⟫ = ⟪w, y⟫ := congrFun (congrArg Prod.fst h) 0
        have h₁ : P x = P y := L.injective (Prod.ext
          (funext fun j => congrFun (congrArg Prod.fst h) j.succ) (congrArg Prod.snd h :))
        rw [← hsplit x, ← hsplit y, h₀, h₁]
      · refine ⟨r 0 • w + (L.symm (Fin.tail r, z) : F), ?_⟩
        have h₀ : ⟪w, r 0 • w + (L.symm (Fin.tail r, z) : E)⟫ = r 0 := by
          rw [inner_add_right, inner_smul_right, hww, hFmem.1 (L.symm (Fin.tail r, z)).2]
          ring
        have h₁ : P (r 0 • w + (L.symm (Fin.tail r, z) : E)) = L.symm (Fin.tail r, z) :=
          Subtype.ext (by
            show _ - ⟪w, r 0 • w + (L.symm (Fin.tail r, z) : E)⟫ • w = _
            rw [LinearMap.id_apply, h₀, add_sub_cancel_left])
        exact Prod.ext (by simp [Φ, h₀, h₁, Fin.cons_self_tail]) (by simp [Φ, h₁])
    refine ⟨k + 1, n, χ, LinearEquiv.ofBijective Φ hbij, fun g x => ?_, fun x => ?_⟩
    · have h := hL g (P x) (P (ρ g x)) (by
        show ρ g x - ⟪w, ρ g x⟫ • w = ρ g (x - ⟪w, x⟫ • w)
        rw [hinner, map_sub, map_smul, hfix])
      exact Prod.ext (by simp [Φ, hinner, h]) (by simp [Φ, h])
    · have h : ⟪⟪w, x⟫ • w, (P x : E)⟫ = (0 : ℝ) := by
        rw [inner_smul_left, hFmem.1 (P x).2, mul_zero]
      conv_lhs => rw [← hsplit x, add_comm]
      rw [norm_add_sq_real, h, norm_smul, hw, hn (P x), Fin.sum_univ_succ]
      simp [Φ, Real.norm_eq_abs, sq_abs, add_assoc]
  · have huu : ⟪u, u⟫ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have huw : ⟪u, w⟫ = (0 : ℝ) := by rw [real_inner_comm, hwu]
    let co : E → ℂ := fun x => ⟨⟪w, x⟫, ⟪u, x⟫⟩
    have hco : ∀ g x, co (ρ g x) = (χ₀ g : ℂ) * co x := fun g x => by
      have hinv : ∀ v, ⟪v, ρ g x⟫ = ⟪ρ g⁻¹ v, x⟫ := fun v => by
        rw [inner_map_apply hρ, inv_inv]
      refine Complex.ext ?_ ?_
      · show ⟪w, ρ g x⟫ = _
        rw [hinv, hρw, map_inv, Circle.coe_inv_eq_conj]
        simp [co, inner_add_left, inner_smul_left]
        ring
      · show ⟪u, ρ g x⟫ = _
        rw [hinv, hρu, map_inv, Circle.coe_inv_eq_conj]
        simp [co, inner_add_left, inner_smul_left]
        ring
    let F : Submodule ℝ E := LinearMap.ker (innerₛₗ ℝ w) ⊓ LinearMap.ker (innerₛₗ ℝ u)
    have hFmem : ∀ {x}, x ∈ F ↔ ⟪w, x⟫ = (0 : ℝ) ∧ ⟪u, x⟫ = (0 : ℝ) := fun {x} => Iff.rfl
    have hF : ∀ g, ∀ x ∈ F, ρ g x ∈ F := fun g x hx => by
      have h := hco g x
      rw [show co x = 0 from Complex.ext (hFmem.1 hx).1 (hFmem.1 hx).2, mul_zero] at h
      exact hFmem.2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩
    obtain ⟨k, n, χ, L, hL, hn⟩ := hsub F hF fun h => by
      have := (hFmem.1 (h ▸ Submodule.mem_top : w ∈ F)).1
      rw [hww] at this
      exact one_ne_zero this
    have hproj : ∀ x, x - (⟪w, x⟫ • w + ⟪u, x⟫ • u) ∈ F := fun x => hFmem.2 ⟨by
        simp [inner_sub_right, inner_add_right, inner_smul_right, hw, hwu], by
        simp [inner_sub_right, inner_add_right, inner_smul_right, hu, huw]⟩
    let P : E →ₗ[ℝ] F := (LinearMap.id -
      ((innerₛₗ ℝ w).smulRight w + (innerₛₗ ℝ u).smulRight u)).codRestrict F hproj
    let Φ : E →ₗ[ℝ] (Fin k → ℝ) × (Fin (n + 1) → ℂ) :=
      { toFun := fun x => ((L (P x)).1, Fin.cons (co x) (L (P x)).2)
        map_add' := fun x y => by
          refine Prod.ext (by simp) (funext fun i => ?_)
          refine Fin.cases ?_ (fun j => ?_) i <;>
            simp [co, inner_add_right, Complex.ext_iff]
        map_smul' := fun r x => by
          refine Prod.ext (by simp) (funext fun i => ?_)
          refine Fin.cases ?_ (fun j => ?_) i <;>
            simp [co, inner_smul_right, Complex.ext_iff] }
    have hsplit : ∀ x, (P x : E) + (⟪w, x⟫ • w + ⟪u, x⟫ • u) = x := fun x => sub_add_cancel x _
    have hbij : Function.Bijective Φ := by
      refine ⟨fun x y h => ?_, fun ⟨r, z⟩ => ?_⟩
      · have h₀ : co x = co y := congrFun (congrArg Prod.snd h) 0
        have h₁ : P x = P y := L.injective (Prod.ext (congrArg Prod.fst h :)
          (funext fun j => congrFun (congrArg Prod.snd h) j.succ))
        rw [← hsplit x, ← hsplit y, h₁, show ⟪w, x⟫ = ⟪w, y⟫ from congrArg Complex.re h₀,
          show ⟪u, x⟫ = ⟪u, y⟫ from congrArg Complex.im h₀]
      · obtain ⟨y, hy⟩ : ∃ y : F, L y = (r, Fin.tail z) := ⟨_, L.apply_symm_apply _⟩
        refine ⟨(z 0).re • w + (z 0).im • u + y, ?_⟩
        have h₀ : co ((z 0).re • w + (z 0).im • u + y) = z 0 := Complex.ext
          (by simp [co, inner_add_right, inner_smul_right, hw, hwu, (hFmem.1 y.2).1])
          (by simp [co, inner_add_right, inner_smul_right, hu, huw, (hFmem.1 y.2).2])
        have h₁ : P ((z 0).re • w + (z 0).im • u + y) = y := Subtype.ext (by
          show _ - (⟪w, _⟫ • w + ⟪u, _⟫ • u) = _
          rw [show ⟪w, (z 0).re • w + (z 0).im • u + (y : E)⟫ = (z 0).re from
              congrArg Complex.re h₀,
            show ⟪u, (z 0).re • w + (z 0).im • u + (y : E)⟫ = (z 0).im from
              congrArg Complex.im h₀, LinearMap.id_apply, add_sub_cancel_left])
        show ((L (P _)).1, Fin.cons (co _) (L (P _)).2) = (r, z)
        rw [h₁, h₀, hy, Fin.cons_self_tail]
    refine ⟨k, n + 1, Fin.cons χ₀ χ, LinearEquiv.ofBijective Φ hbij, fun g x => ?_, fun x => ?_⟩
    · have h := hL g (P x) (P (ρ g x)) (by
        show ρ g x - (⟪w, ρ g x⟫ • w + ⟪u, ρ g x⟫ • u) =
          ρ g (x - (⟪w, x⟫ • w + ⟪u, x⟫ • u))
        rw [show ⟪w, ρ g x⟫ = ((χ₀ g : ℂ) * co x).re from congrArg Complex.re (hco g x),
          show ⟪u, ρ g x⟫ = ((χ₀ g : ℂ) * co x).im from congrArg Complex.im (hco g x),
          map_sub, map_add, map_smul, map_smul, hρw, hρu, Complex.mul_re, Complex.mul_im]
        module)
      refine Prod.ext (by simp [Φ, h]) (funext fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [Φ, h, hco]
    · have h : ⟪⟪w, x⟫ • w + ⟪u, x⟫ • u, (P x : E)⟫ = (0 : ℝ) := by
        rw [inner_add_left, inner_smul_left, inner_smul_left, (hFmem.1 (P x).2).1,
          (hFmem.1 (P x).2).2, mul_zero, mul_zero, add_zero]
      conv_lhs => rw [← hsplit x, add_comm]
      rw [norm_add_sq_real, h, norm_add_sq_real, inner_smul_left, inner_smul_right, hwu,
        norm_smul, norm_smul, hw, hu, hn (P x), Fin.sum_univ_succ]
      simp [Φ, co, Real.norm_eq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring

end KTheory.Spinors

end
