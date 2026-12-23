/-
Coordinates of the 3-sphere that straighten the knot and centre the pole.
-/
import Canon.Lemmas.Jacobi.Compactification.DividedDifference
import Canon.Jacobi.KnotCompactification
import Canon.Lemmas.Jacobi.Convergence.Form
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coordinates about the points of the 3-sphere

About each point of the unit sphere there are coordinates in `ℝ³`, smooth on the whole space on
both sides, in which the knot is the first axis and the pole the origin, with smooth families of
linear maps giving the increments.

## Main definitions

* `Jacobi.Compactification.Allowed`: the places of a vertex in a compactified configuration.
* `Jacobi.Compactification.axes`: the coordinate subspace of a vertex.
* `Jacobi.Compactification.LocalCoord`: the coordinates.

## Main results

* `Jacobi.Compactification.nonempty_localCoord`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space)

/-- The space around the 3-sphere. -/
abbrev Ambient : Type := EuclideanSpace ℝ (Fin 4)

variable {t s : ℕ} {γ : ℝ → Space}

/-- The pole. -/
def pole : Ambient := EuclideanSpace.single 3 1

/-- The places of a vertex: the further point at the pole, the legs on the knot, the others on
the sphere. -/
def Allowed (γ : ℝ → Space) : Option (Fin t ⊕ Fin s) → Ambient → Prop
  | none, p => p = pole
  | some (Sum.inl _), p => ‖p‖ = 1
  | some (Sum.inr _), p => ∃ u, p = (Knot.stereoInv (γ u) : Ambient)

/-- The coordinates in which a vertex varies. -/
def axes : Option (Fin t ⊕ Fin s) → Finset (Fin 3)
  | none => ∅
  | some (Sum.inl _) => Finset.univ
  | some (Sum.inr _) => {0}

theorem axes_total (v w : Option (Fin t ⊕ Fin s)) : axes v ⊆ axes w ∨ axes w ⊆ axes v := by
  rcases v with _ | v | v <;> rcases w with _ | w | w <;> simp [axes]

/-- The total number of axes. -/
theorem sum_card_axes :
    ∑ v : Option (Fin t ⊕ Fin s), (axes v).card = t * 3 + s := by
  simp [axes, Fintype.sum_option, Fintype.sum_sum_type]

/-- The inverse stereographic projection is smooth into the space. -/
theorem contDiff_stereoInv : ContDiff ℝ ∞ fun x : Space => (Knot.stereoInv x : Ambient) := by
  have hnum : ContDiff ℝ ∞ Knot.stereoVec := by
    refine contDiff_euclidean.2 fun i => ?_
    have hn := contDiff_norm_sq ℝ (n := (∞ : WithTop ℕ∞)) (E := Space)
    fin_cases i <;> simp only [Knot.stereoVec] <;> simp <;> fun_prop
  simp only [Knot.stereoInv_coe]
  exact ((contDiff_norm_sq ℝ).add contDiff_const).inv (fun x => by positivity) |>.smul hnum

theorem norm_stereoInv (x : Space) : ‖(Knot.stereoInv x : Ambient)‖ = 1 :=
  mem_sphere_zero_iff_norm.1 (Knot.stereoInv x).2

theorem contDiffOn_stereoProj : ContDiffOn ℝ ∞ Knot.stereoProj {p : Ambient | p 3 ≠ 1} := by
  have h3 : ContDiff ℝ ∞ fun p : Ambient => 1 - p 3 := by fun_prop
  have hv : ContDiff ℝ ∞ fun p : Ambient => (!₂[p 0, p 1, p 2] : Space) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  exact (h3.contDiffOn.inv fun p hp => sub_ne_zero.2 (Ne.symm hp)).smul hv.contDiffOn

theorem apply_three_eq_one_iff {p : Ambient} (hp : ‖p‖ = 1) : p 3 = 1 ↔ p = pole := by
  refine ⟨fun h => ?_, fun h => by simp [h, pole]⟩
  have h4 := Knot.norm_sq_eq_sum_four p
  rw [hp, h] at h4
  ext i
  fin_cases i <;> simp [pole, h] <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2)]

theorem continuous_curve (hγ : ContDiff ℝ ∞ γ) :
    Continuous fun u => (Knot.stereoInv (γ u) : Ambient) :=
  contDiff_stereoInv.continuous.comp hγ.continuous

theorem isClosed_allowed (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (v : Option (Fin t ⊕ Fin s)) : IsClosed {p | Allowed γ v p} := by
  rcases v with _ | v | v
  · exact isClosed_singleton
  · exact isClosed_eq continuous_norm continuous_const
  · have h : {p | Allowed γ (some (Sum.inr v) : Option (Fin t ⊕ Fin s)) p} =
        range fun u => (Knot.stereoInv (γ u) : Ambient) := by
      ext p
      exact ⟨fun ⟨u, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, hu.symm⟩⟩
    rw [h]
    exact ((hper.comp fun x => (Knot.stereoInv x : Ambient)).compact_of_continuous
      Real.two_pi_pos.ne' (continuous_curve hγ)).isClosed

/-- Coordinates about a point of the sphere. -/
structure LocalCoord (γ : ℝ → Space) (B : Finset (Option (Fin t ⊕ Fin s))) (q : Ambient) where
  /-- The parametrisation. -/
  φ : Space → Ambient
  /-- The coordinates. -/
  ψ : Ambient → Space
  /-- The increments of the parametrisation. -/
  dφ : Space × Space → Space →L[ℝ] Ambient
  /-- The increments of the coordinates. -/
  dψ : Ambient × Ambient → Ambient →L[ℝ] Space
  /-- The part of the space described. -/
  W : Set Ambient
  /-- The coordinates used. -/
  X : Set Space
  isOpen_W : IsOpen W
  mem_W : q ∈ W
  isOpen_X : IsOpen X
  zero_mem : 0 ∈ X
  contDiff_φ : ContDiff ℝ ∞ φ
  contDiff_ψ : ContDiff ℝ ∞ ψ
  contDiff_dφ : ContDiff ℝ ∞ dφ
  contDiff_dψ : ContDiff ℝ ∞ dψ
  dφ_sub : ∀ x y, dφ (x, y) (x - y) = φ x - φ y
  dψ_sub : ∀ x y, dψ (x, y) (x - y) = ψ x - ψ y
  ψ_center : ψ q = 0
  φ_center : φ 0 = q
  dψ_comp_dφ : ∀ z, dψ (q, q) (dφ (0, 0) z) = z
  φ_mem : ∀ x ∈ X, φ x ∈ W ∧ ψ (φ x) = x ∧
    ∀ v ∈ B, (∀ k, k ∉ axes v → x k = 0) → Allowed γ v (φ x)
  ψ_mem : ∀ v ∈ B, ∀ p ∈ W, Allowed γ v p →
    ψ p ∈ X ∧ φ (ψ p) = p ∧ ∀ k, k ∉ axes v → ψ p k = 0

/-- Coordinates from local maps. -/
theorem nonempty_localCoord_of_local {B : Finset (Option (Fin t ⊕ Fin s))} {q : Ambient}
    {φ : Space → Ambient} {ψ : Ambient → Space} {U : Set Space} {W : Set Ambient}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hW : IsOpen W) (hq : q ∈ W) (hφ : ContDiffOn ℝ ∞ φ U)
    (hψ : ContDiffOn ℝ ∞ ψ W) (hφ0 : φ 0 = q) (hψq : ψ q = 0)
    (hleft : ∀ x ∈ U, φ x ∈ W → ψ (φ x) = x)
    (hto : ∀ x ∈ U, ∀ v ∈ B, (∀ k, k ∉ axes v → x k = 0) → Allowed γ v (φ x))
    (hfrom : ∀ v ∈ B, ∀ p ∈ W, Allowed γ v p → φ (ψ p) = p ∧ ∀ k, k ∉ axes v → ψ p k = 0) :
    Nonempty (LocalCoord γ B q) := by
  obtain ⟨φ', U', hU', h0', hUU, hφ', hφe⟩ := exists_contDiff_eqOn_nhds hU h0 hφ
  obtain ⟨ψ', W', hW', hq', hWW, hψ', hψe⟩ := exists_contDiff_eqOn_nhds hW hq hψ
  obtain ⟨dφ, hdφc, hdφ, hdφ0⟩ := exists_dividedDifference hφ'
  obtain ⟨dψ, hdψc, hdψ, hdψ0⟩ := exists_dividedDifference hψ'
  have hW₁ : IsOpen (W' ∩ ψ' ⁻¹' U') := hW'.inter (hU'.preimage hψ'.continuous)
  have hqW₁ : q ∈ W' ∩ ψ' ⁻¹' U' := ⟨hq', by rw [mem_preimage, hψe hq', hψq]; exact h0'⟩
  have hX : IsOpen (U' ∩ φ' ⁻¹' (W' ∩ ψ' ⁻¹' U')) := hU'.inter (hW₁.preimage hφ'.continuous)
  have h0X : (0 : Space) ∈ U' ∩ φ' ⁻¹' (W' ∩ ψ' ⁻¹' U') :=
    ⟨h0', by rw [mem_preimage, hφe h0', hφ0]; exact hqW₁⟩
  have hinv : ∀ x ∈ U' ∩ φ' ⁻¹' (W' ∩ ψ' ⁻¹' U'), ψ' (φ' x) = x := fun x hx => by
    have h := hx.2.1
    rw [hψe h, hφe hx.1]
    exact hleft x (hUU hx.1) (hWW (hφe hx.1 ▸ h))
  refine ⟨{
    φ := φ', ψ := ψ', dφ := dφ, dψ := dψ, W := W' ∩ ψ' ⁻¹' U'
    X := U' ∩ φ' ⁻¹' (W' ∩ ψ' ⁻¹' U')
    isOpen_W := hW₁, mem_W := hqW₁, isOpen_X := hX, zero_mem := h0X
    contDiff_φ := hφ', contDiff_ψ := hψ', contDiff_dφ := hdφc, contDiff_dψ := hdψc
    dφ_sub := hdφ, dψ_sub := hdψ
    ψ_center := (hψe hq').trans hψq
    φ_center := (hφe h0').trans hφ0
    dψ_comp_dφ := ?_, φ_mem := ?_, ψ_mem := ?_ }⟩
  · intro z
    have hcomp : HasFDerivAt (ψ' ∘ φ') ((fderiv ℝ ψ' q).comp (fderiv ℝ φ' 0)) 0 := by
      refine HasFDerivAt.comp _ ?_ (hφ'.differentiable (by simp) 0).hasFDerivAt
      rw [hφe h0', hφ0]
      exact (hψ'.differentiable (by simp) q).hasFDerivAt
    have hid : HasFDerivAt (ψ' ∘ φ') (ContinuousLinearMap.id ℝ Space) 0 :=
      (hasFDerivAt_id 0).congr_of_eventuallyEq
        (eventually_of_mem (hX.mem_nhds h0X) fun x hx => hinv x hx)
    rw [hdψ0, hdφ0]
    exact DFunLike.congr_fun (hcomp.unique hid) z
  · intro x hx
    refine ⟨hx.2, hinv x hx, fun v hv hk => ?_⟩
    rw [hφe hx.1]
    exact hto x (hUU hx.1) v hv hk
  · intro v hv p hp hall
    obtain ⟨h1, h2⟩ := hfrom v hv p (hWW hp.1) hall
    have he : ψ' p = ψ p := hψe hp.1
    refine ⟨⟨hp.2, ?_⟩, ?_, he ▸ h2⟩
    · rw [mem_preimage, hφe hp.2, he, h1]
      exact hp
    · rw [hφe hp.2, he, h1]

/-- The reflection that exchanges the pole and its antipode. -/
def flip : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.id ℝ Ambient -
    (2 : ℝ) • (EuclideanSpace.proj (3 : Fin 4)).smulRight (EuclideanSpace.single 3 1)

theorem flip_apply_three (p : Ambient) : flip p 3 = -p 3 := by
  simp [flip]
  ring

theorem flip_apply_of_ne (p : Ambient) {i : Fin 4} (hi : i ≠ 3) : flip p i = p i := by
  simp [flip, hi]

theorem flip_flip (p : Ambient) : flip (flip p) = p := by
  ext i
  by_cases hi : i = 3
  · subst hi
    rw [flip_apply_three, flip_apply_three, neg_neg]
  · rw [flip_apply_of_ne _ hi, flip_apply_of_ne _ hi]

theorem norm_flip (p : Ambient) : ‖flip p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Knot.norm_sq_eq_sum_four,
    Knot.norm_sq_eq_sum_four, flip_apply_three, flip_apply_of_ne _ (by decide : (0 : Fin 4) ≠ 3),
    flip_apply_of_ne _ (by decide : (1 : Fin 4) ≠ 3),
    flip_apply_of_ne _ (by decide : (2 : Fin 4) ≠ 3), neg_sq]

theorem flip_pole : flip pole = (Knot.stereoInv 0 : Ambient) := by
  rw [Knot.stereoInv_zero]
  ext i
  fin_cases i <;> simp [flip, pole]
  norm_num

/-- Coordinates exist about every point of the sphere, for the vertices allowed there. -/
theorem nonempty_localCoord (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hγ' : ∀ u, deriv γ u ≠ 0)
    (hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, u - v = k * (2 * Real.pi))
    {q : Ambient} (hq : ‖q‖ = 1) (B : Finset (Option (Fin t ⊕ Fin s)))
    (hB : ∀ v ∈ B, Allowed γ v q) : Nonempty (LocalCoord γ B q) := by
  by_cases hpole : q = pole
  · subst hpole
    refine nonempty_localCoord_of_local (φ := fun y => flip (Knot.stereoInv y : Ambient))
      (ψ := fun p => Knot.stereoProj (flip p)) (U := univ)
      (W := {p | (flip p) 3 ≠ 1}) isOpen_univ (mem_univ _)
      (isOpen_ne_fun ((EuclideanSpace.proj (3 : Fin 4)).continuous.comp flip.continuous)
        continuous_const) ?_ (flip.contDiff.comp contDiff_stereoInv).contDiffOn
      (contDiffOn_stereoProj.comp flip.contDiff.contDiffOn fun p hp => hp) ?_ ?_ ?_ ?_ ?_
    · rw [mem_ofPred_eq, flip_pole]
      exact Knot.stereoInv_apply_three_ne_one 0
    · simp only [← flip_pole, flip_flip]
    · simp only [flip_pole, Knot.stereoProj_stereoInv]
    · intro x _ _
      simp only [flip_flip, Knot.stereoProj_stereoInv]
    · rintro x - v hv hk
      rcases v with _ | v | v
      · have hx : x = 0 := PiLp.ext fun k => hk k (by simp [axes])
        simp only [Allowed, hx, ← flip_pole, flip_flip]
      · exact (norm_flip _).trans (norm_stereoInv _)
      · obtain ⟨u, hu⟩ := hB _ hv
        exact absurd hu.symm (Knot.stereoInv_ne_pole _)
    · intro v hv p hp hall
      have hn : ‖p‖ = 1 := by
        rcases v with _ | v | v
        · rw [hall]; simp [pole]
        · exact hall
        · obtain ⟨u, hu⟩ := hall
          rw [hu, norm_stereoInv]
      refine ⟨?_, fun k hk => ?_⟩
      · simp only [Knot.stereoInv_stereoProj ((norm_flip p).trans hn) hp, flip_flip]
      · rcases v with _ | v | v
        · rw [show p = pole from hall, flip_pole, Knot.stereoProj_stereoInv]
          rfl
        · simp [axes] at hk
        · obtain ⟨u, hu⟩ := hB _ hv
          exact absurd hu.symm (Knot.stereoInv_ne_pole _)
  · have hq3 : q 3 ≠ 1 := fun h => hpole ((apply_three_eq_one_iff hq).1 h)
    have hnone : (none : Option (Fin t ⊕ Fin s)) ∉ B := fun h => hpole (hB _ h)
    have hop : IsOpen {p : Ambient | p 3 ≠ 1} :=
      isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const
    by_cases hleg : ∃ u, q = (Knot.stereoInv (γ u) : Ambient)
    · obtain ⟨u₀, rfl⟩ := hleg
      -- the straightening
      obtain ⟨k, hk⟩ : ∃ k, deriv γ u₀ k ≠ 0 := by
        by_contra! h
        exact hγ' u₀ (PiLp.ext h)
      let e₁ : Space := EuclideanSpace.single (k + 1) 1
      let e₂ : Space := EuclideanSpace.single (k + 2) 1
      let Φ : Space → Space := fun x => γ (u₀ + x 0) + x 1 • e₁ + x 2 • e₂
      have hΦ : ContDiff ℝ ∞ Φ := by fun_prop
      let L : Space →L[ℝ] Space :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (deriv γ u₀)) +
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight e₁ +
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight e₂
      have hL : HasFDerivAt Φ L 0 := by
        have h0 : HasFDerivAt (fun x : Space => γ (u₀ + x 0))
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (deriv γ u₀))) 0 := by
          have hd : HasDerivAt γ (deriv γ u₀) (u₀ + (0 : Space) 0) := by
            simpa using (hγ.differentiable (by simp) u₀).hasDerivAt
          exact (hd.hasFDerivAt.comp (0 : Space)
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.const_add u₀)).congr_fderiv
              (ContinuousLinearMap.ext fun x => by simp)
        exact (h0.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.smul_const e₁)).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.smul_const e₂)
      have hLinj : Function.Injective L := by
        refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
        have hc : ∀ i : Fin 3, L x i =
            x 0 * deriv γ u₀ i + (if i = k + 1 then x 1 else 0) +
              (if i = k + 2 then x 2 else 0) := fun i => by
          simp [L, e₁, e₂, PiLp.single_apply]
        have hk0 : x 0 = 0 := by
          have := hc k
          rw [hx] at this
          have n1 : k ≠ k + 1 := by fin_cases k <;> decide
          have n2 : k ≠ k + 2 := by fin_cases k <;> decide
          simp [n1, n2] at this
          exact this.resolve_right hk
        have h1 : x 1 = 0 := by
          have := hc (k + 1)
          rw [hx] at this
          have n2 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
          simp [n2, hk0] at this
          exact this.symm
        have h2 : x 2 = 0 := by
          have := hc (k + 2)
          rw [hx] at this
          have n2 : k + 2 ≠ k + 1 := by fin_cases k <;> decide
          simp [n2, hk0] at this
          exact this.symm
        ext i
        fin_cases i <;> assumption
      let L' : Space ≃L[ℝ] Space :=
        (LinearEquiv.ofInjectiveEndo (L : Space →ₗ[ℝ] Space) hLinj).toContinuousLinearEquiv
      have hL' : HasFDerivAt Φ (L' : Space →L[ℝ] Space) 0 := hL
      set P := hΦ.contDiffAt.toOpenPartialHomeomorph Φ hL' (by simp) with hP
      have hPc : (P : Space → Space) = Φ := rfl
      have h0P : (0 : Space) ∈ P.source :=
        hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source hL' (by simp)
      let R : Set Space := {x | fderiv ℝ Φ x ∈
        range ((↑) : (Space ≃L[ℝ] Space) → Space →L[ℝ] Space)}
      have hR : IsOpen R := (ContinuousLinearEquiv.isOpen (𝕜 := ℝ)).preimage
        (hΦ.continuous_fderiv (by simp))
      have h0R : (0 : Space) ∈ R := ⟨L', hL'.fderiv.symm⟩
      -- parameters near `u₀`
      have hcurve : Continuous fun δ : ℝ => δ • (EuclideanSpace.single 0 1 : Space) := by fun_prop
      obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1
        (hcurve.continuousAt.preimage_mem_nhds (x := (0 : ℝ))
          ((P.open_source.inter hR).mem_nhds (by simpa using And.intro h0P h0R)))
      set far : Set Ambient := (fun u => (Knot.stereoInv (γ u) : Ambient)) ''
        Icc (u₀ + min ε Real.pi) (u₀ + 2 * Real.pi - min ε Real.pi)
      have hfar : IsClosed far := (isCompact_Icc.image (continuous_curve hγ)).isClosed
      have hqfar : (Knot.stereoInv (γ u₀) : Ambient) ∉ far := by
        rintro ⟨u, hu, he⟩
        obtain ⟨m, hm⟩ := hinj u u₀ (Knot.stereoInv_injective (Subtype.ext he))
        have hπ := Real.pi_pos
        have hmin : 0 < min ε Real.pi := lt_min hε hπ
        have h1 : (0 : ℝ) < m := by
          by_contra h
          have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) Real.two_pi_pos.le
          linarith [hu.1]
        have h2 : (m : ℝ) < 1 := by
          by_contra h
          have := mul_le_mul_of_nonneg_right (not_lt.1 h) Real.two_pi_pos.le
          linarith [hu.2]
        norm_cast at h1 h2
        omega
      set W : Set Ambient := ({p : Ambient | p 3 ≠ 1} ∩
        Knot.stereoProj ⁻¹' (P.target ∩ P.symm ⁻¹' R)) \ far
      have hPt : IsOpen (P.target ∩ P.symm ⁻¹' R) :=
        P.continuousOn_symm.isOpen_inter_preimage P.open_target hR
      refine nonempty_localCoord_of_local (φ := fun x => (Knot.stereoInv (Φ x) : Ambient))
        (ψ := fun p => P.symm (Knot.stereoProj p)) (U := P.source ∩ R) (W := W)
        (P.open_source.inter hR) ⟨h0P, h0R⟩
        ((contDiffOn_stereoProj.continuousOn.isOpen_inter_preimage hop hPt).sdiff hfar)
        ⟨⟨hq3, ?_⟩, hqfar⟩ (contDiff_stereoInv.comp hΦ).contDiffOn ?_ ?_ ?_ ?_ ?_ ?_
      · rw [mem_preimage, Knot.stereoProj_stereoInv, show γ u₀ = P 0 by simp [hPc, Φ]]
        exact ⟨P.map_source h0P, by rw [mem_preimage, P.left_inv h0P]; exact h0R⟩
      · refine ContDiffOn.comp ?_ (contDiffOn_stereoProj.mono fun p hp => hp.1.1)
          fun p hp => hp.1.2
        intro y hy
        obtain ⟨L₁, hL₁⟩ := hy.2
        refine (P.contDiffAt_symm (f₀' := L₁) hy.1 ?_ hΦ.contDiffAt).contDiffWithinAt
        rw [hPc, hL₁]
        exact (hΦ.differentiable (by simp) _).hasFDerivAt
      · simp [Φ]
      · simp only [Knot.stereoProj_stereoInv, show γ u₀ = P 0 by simp [hPc, Φ], P.left_inv h0P]
      · intro x hx _
        simp only [Knot.stereoProj_stereoInv]
        exact P.left_inv hx.1
      · rintro x - v hv hk'
        rcases v with _ | v | v
        · exact absurd hv hnone
        · exact norm_stereoInv _
        · refine ⟨u₀ + x 0, ?_⟩
          simp [Φ, hk' 1 (by simp [axes]), hk' 2 (by simp [axes])]
      · intro v hv p hp hall
        rcases v with _ | v | v
        · exact absurd hv hnone
        · refine ⟨?_, fun k hk => by simp [axes] at hk⟩
          simp only [← hPc, P.right_inv hp.1.2.1]
          exact Knot.stereoInv_stereoProj hall hp.1.1
        · obtain ⟨u, rfl⟩ := hall
          set w := toIcoMod Real.two_pi_pos (u₀ - Real.pi) u with hw
          have hγw : γ w = γ u := by
            rw [hw, toIcoMod, hper.sub_zsmul_eq]
          have hwmem := toIcoMod_mem_Ico Real.two_pi_pos (u₀ - Real.pi) u
          rw [← hw] at hwmem
          have hδ : |w - u₀| < ε := by
            by_contra hge
            refine hp.2 ?_
            rcases le_or_gt 0 (w - u₀) with hpos | hneg
            · rw [abs_of_nonneg hpos, not_lt] at hge
              refine ⟨w, ⟨?_, ?_⟩, by simp only [hγw]⟩
              · linarith [min_le_left ε Real.pi]
              · linarith [min_le_right ε Real.pi, hwmem.2]
            · rw [abs_of_neg hneg, not_lt] at hge
              refine ⟨w + 2 * Real.pi, ⟨?_, ?_⟩, by simp only [hper w, hγw]⟩
              · linarith [hwmem.1, min_le_right ε Real.pi]
              · linarith [min_le_left ε Real.pi]
          have hmem := hεsub (mem_ball_zero_iff.2 (by rwa [Real.norm_eq_abs]) :
            w - u₀ ∈ Metric.ball (0 : ℝ) ε)
          have hΦe : P ((w - u₀) • (EuclideanSpace.single 0 1 : Space)) = γ u := by
            simp [hPc, Φ, hγw]
          simp only [Knot.stereoProj_stereoInv, ← hΦe, P.left_inv hmem.1]
          refine ⟨by rw [hPc], fun k hk => ?_⟩
          have : k ≠ 0 := by simpa [axes] using hk
          simp [this]
    · -- only free vertices
      have hfree : ∀ v ∈ B, ∃ w, v = some (Sum.inl w) := by
        intro v hv
        rcases v with _ | v | v
        · exact absurd hv hnone
        · exact ⟨v, rfl⟩
        · exact absurd (hB _ hv) hleg
      refine nonempty_localCoord_of_local
        (φ := fun x => (Knot.stereoInv (x + Knot.stereoProj q) : Ambient))
        (ψ := fun p => Knot.stereoProj p - Knot.stereoProj q) (U := univ) (W := {p | p 3 ≠ 1})
        isOpen_univ (mem_univ _) hop hq3
        (contDiff_stereoInv.comp (contDiff_id.add contDiff_const)).contDiffOn
        (contDiffOn_stereoProj.sub contDiffOn_const) ?_ (sub_self _) ?_ ?_ ?_
      · simp only [zero_add]
        exact Knot.stereoInv_stereoProj hq hq3
      · intro x _ _
        simp only [Knot.stereoProj_stereoInv, add_sub_cancel_right]
      · intro x _ v hv _
        obtain ⟨w, rfl⟩ := hfree v hv
        exact norm_stereoInv _
      · intro v hv p hp hall
        obtain ⟨w, rfl⟩ := hfree v hv
        refine ⟨?_, fun k hk => by simp [axes] at hk⟩
        simp only [sub_add_cancel]
        exact Knot.stereoInv_stereoProj hall hp

end Jacobi.Compactification
