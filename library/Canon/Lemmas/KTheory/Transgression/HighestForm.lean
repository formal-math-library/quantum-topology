/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ChernSimons.FormUnique
import Canon.Lemmas.ChernSimons.Universal.PrimitiveForm
import Canon.Lemmas.KTheory.Transgression.HighestLevel
import Canon.Lemmas.Lie.RepresentationMaps
import Canon.Lemmas.RootSystem.ComarkSum

/-!
# Invariant forms and the coroots of the highest roots

On each simple factor of a compact, simply connected group there is one invariant quadratic form up
to a factor.  So such a form is determined by its values on the coroots of the highest roots.

## Main results

* `Supplements.eq_zero_of_highestCoroots`: forms on the Lie algebra of the torus.
* `Supplements.form_eq_zero`: forms on the Lie algebra of the group.
-/

open LieStrata KTheory LieAlgebra LieAlgebra.IsKilling QuantumGroup Module LieGroup
  ChernSimons.FormUnique
open scoped Matrix.Norms.L2Operator Manifold ContDiff

noncomputable section

namespace Supplements

section Torus

/-- On the coroot of a root an invariant form is a multiple of the root. -/
theorem two_mul_apply_coroot {ι : Type*} [Fintype ι] [DecidableEq ι] (S : AlcoveSystem ι)
    {B : LinearMap.BilinForm ℝ (ι → ℝ)} (hB : ∀ A ∈ S.weyl, ∀ x y, B (A x) (A y) = B x y)
    {β : Dual ℝ (ι → ℝ)} (hβ : β ∈ S.roots) (y : ι → ℝ) :
    2 * B (S.coroot β) y = β y * B (S.coroot β) (S.coroot β) := by
  have h := hB _ (S.reflection_mem β hβ) (S.coroot β) y
  simp only [Module.reflection_apply, S.apply_coroot β hβ, map_sub, map_smul, smul_eq_mul,
    LinearMap.sub_apply, LinearMap.smul_apply] at h
  linarith

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {J : Type*} [Fintype J]
  [DecidableEq J]
  {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {S : Submonoid (Matrix n n ℂ)} {b : LieAlgebra.Basis (Σ j, I j) H}
  {τ : L →ₛₗ[starRingEnd ℂ] L}

/-- **An invariant form that vanishes on the coroots of the highest roots** is zero. -/
theorem eq_zero_of_highestCoroots (h : IsFactorFrame S φ C b τ)
    {B : LinearMap.BilinForm ℝ ((Σ j, I j) → ℝ)} (hs : ∀ x y, B x y = B y x)
    (hB : ∀ A ∈ h.toIsCompactFrame.torusNormalizer, ∀ x y, B (A x) (A y) = B x y)
    (h0 : ∀ j, B (∑ i, ((C j).comark i : ℝ) • Pi.single ⟨j, i⟩ 1)
      (∑ i, ((C j).comark i : ℝ) • Pi.single ⟨j, i⟩ 1) = 0) : B = 0 := by
  let T := h.toIsCompactFrame.alcoveSystem
  have hp : ∀ p, T.form (Pi.single p 1) (Pi.single p 1) ≠ 0 := fun p =>
    (T.form_pos _ (by simp)).ne'
  choose r hr using fun p : Σ j, I j => (⟨B (Pi.single p 1) (Pi.single p 1) /
      T.form (Pi.single p 1) (Pi.single p 1), fun y => by
    have h₁ := two_mul_apply_coroot T hB (T.simple_mem p) y
    have h₂ := two_mul_apply_coroot T T.form_apply (T.simple_mem p) y
    rw [T.coroot_simple] at h₁ h₂
    rw [div_mul_eq_mul_div, eq_div_iff (hp p)]
    linear_combination (T.form (Pi.single p 1) (Pi.single p 1) * h₁ -
      B (Pi.single p 1) (Pi.single p 1) * h₂) / 2⟩ :
    ∃ r, ∀ y, B (Pi.single p 1) y = r * T.form (Pi.single p 1) y)
  have hj : ∀ j i i', r ⟨j, i⟩ = r ⟨j, i'⟩ := fun j i i' => by
    have hS := (h.isIndecomposable j).2 (Finset.univ.filter fun l => r ⟨j, l⟩ = r ⟨j, i'⟩)
      ⟨i', by simp⟩ fun l hl m hm => ?_
    · have hi := Finset.mem_univ i
      rw [← hS] at hi
      exact (Finset.mem_filter.1 hi).2
    · by_contra hne
      refine hm (Finset.mem_filter.2 ⟨Finset.mem_univ m, (Finset.mem_filter.1 hl).2 ▸ ?_⟩)
      have h₁ := two_mul_apply_coroot T T.form_apply (T.simple_mem ⟨j, m⟩) (Pi.single ⟨j, l⟩ 1)
      have h₂ : T.simple ⟨j, m⟩ (Pi.single ⟨j, l⟩ 1) = (C j).cartan l m := by
        show rootForm b (Pi.single ⟨j, m⟩ 1) (Pi.single ⟨j, l⟩ 1) = _
        rw [rootForm_single, ← h.cartan_eq]
        simp [Pi.single_apply]
      have h₃ : T.form (Pi.single ⟨j, m⟩ 1) (Pi.single ⟨j, l⟩ 1) ≠ 0 := fun h₄ => by
        rw [T.coroot_simple, h₄, h₂, mul_zero] at h₁
        exact mul_ne_zero (Int.cast_ne_zero.2 hne) (hp _) h₁.symm
      refine mul_right_cancel₀ h₃ ?_
      rw [← hr, hs, hr, T.form_comm]
  have hz : ∀ p, r p = 0 := fun ⟨j, i⟩ => by
    set m : (Σ j, I j) → ℝ := ∑ i, ((C j).comark i : ℝ) • Pi.single ⟨j, i⟩ 1 with hm
    have h₁ : B m m = r ⟨j, i⟩ * T.form m m := by
      have h₂ : ∀ y, B m y = r ⟨j, i⟩ * T.form m y := fun y => by
        simp only [hm, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          hr, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hj j l i]; ring
      exact h₂ m
    refine (mul_eq_zero.1 (h₁.symm.trans (h0 j))).resolve_right (T.form_pos m fun h₂ => ?_).ne'
    have h₃ := congrFun h₂ ⟨j, i⟩
    have h₄ := (C j).comark_pos
      ⟨_, (h.isFiniteType j).isGreatest_highestRoot (h.isIndecomposable j)⟩ i
    rw [hm, Finset.sum_apply, Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm])
      (fun hl => absurd (Finset.mem_univ i) hl)] at h₃
    simp [h₄.ne'] at h₃
  refine LinearMap.pi_ext fun p c => LinearMap.ext fun y => ?_
  rw [show (Pi.single p c : (Σ j, I j) → ℝ) = c • Pi.single p 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply, hr, hz]
  simp

end Torus

section Group

variable {n : Type} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {J : Type*} [Fintype J]
  [DecidableEq J]
  {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {b : LieAlgebra.Basis (Σ j, I j) H} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompactSpace G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- A circle in a compact group of matrices is a smooth loop. -/
theorem exists_loop (s : Circle →* G) {X : Matrix n n ℂ}
    (hs : ∀ t : ℝ, toMatrix G (s (Circle.exp t)) = NormedSpace.exp ((t * Complex.I : ℂ) • X)) :
    ∃ σ : Loop 𝓘(ℝ, E) G, ∀ t : ℝ, s (Circle.exp (2 * Real.pi * t)) = σ t := by
  let r : G →* Matrix n n ℂ := (Matrix.unitaryGroup n ℂ).subtype.comp G.subtype
  have hr : Continuous r := continuous_subtype_val.comp continuous_subtype_val
  have h₁ : ∀ t : ℝ, r (s (Circle.exp (2 * Real.pi * t))) =
      NormedSpace.exp (t • ((2 * Real.pi * Complex.I : ℂ) • X)) := fun t => by
    refine (hs _).trans (congrArg NormedSpace.exp ?_)
    rw [← Complex.coe_smul, smul_smul]
    push_cast
    ring_nf
  exact ⟨{  toFun t := s (Circle.exp (2 * Real.pi * t))
            contMDiff t := contMDiffAt_of_rep_comp hr
              (Subtype.val_injective.comp Subtype.val_injective) (by
                simp only [h₁]
                exact (((NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt).comp t
                  (contDiffAt_id.smul contDiffAt_const)).contMDiffAt)
            map_add t t' := by rw [mul_add, Circle.exp_add, map_mul]
            map_one := by rw [mul_one, Circle.exp_two_pi, map_one] }, fun _ => rfl⟩

/-- An invariant quadratic form on the Lie algebra of a simply connected compact group is zero when
it vanishes on the velocities of the circles of the coroots of the highest roots. -/
theorem form_eq_zero (h : IsFactorFrame (matrixSubmonoid G) φ C b τ)
    {pol : InvariantQuadraticForm 𝓘(ℝ, E) G}
    (h0 : ∀ j, ∃ σ : Loop 𝓘(ℝ, E) G, (∀ t, toMatrix G (σ t) =
      torusPoint b φ (t • ∑ i, ((C j).comark i : ℝ) • Pi.single ⟨j, i⟩ 1)) ∧
        pol.1 ![σ.velocity, σ.velocity] = 0) : pol = 0 := by
  have hF := h.toIsCompactFrame
  let r : G →* Matrix n n ℂ := (Matrix.unitaryGroup n ℂ).subtype.comp G.subtype
  have hr : Continuous r := continuous_subtype_val.comp continuous_subtype_val
  have hri : Function.Injective r := Subtype.val_injective.comp Subtype.val_injective
  let D : E →L[ℝ] Matrix n n ℂ := repDeriv (E := E) r
  have hD : Function.Injective D := repDeriv_injective hr hri
  have hm : MonoidHom.mrange r = matrixSubmonoid G := Submonoid.ext fun M =>
    ⟨fun ⟨g, hg⟩ => hg ▸ toMatrix_mem_matrixSubmonoid g, fun hM => exists_toMatrix_eq hM⟩
  obtain ⟨P, hP⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hD)
  let T : ((Σ j, I j) → ℝ) →ₗ[ℝ] Matrix n n ℂ :=
    ⟨⟨torusDir b φ, IsCompactFrame.torusDir_map_add⟩, IsCompactFrame.torusDir_map_smul⟩
  let A : ((Σ j, I j) → ℝ) →ₗ[ℝ] E := P.comp T
  have hA : ∀ y, D (A y) = torusDir b φ y := fun y => by
    obtain ⟨v, hv⟩ : torusDir b φ y ∈ Set.range D := by
      rw [range_repDeriv (E := E) hr hri, hm]
      exact hF.torusDir_mem y
    show D (P (torusDir b φ y)) = _
    rw [← hv]
    exact congrArg D (LinearMap.congr_fun hP v)
  -- conjugation in the coordinates
  have hconj : ∀ (g : G) (v : E) (y : (Σ j, I j) → ℝ),
      toMatrix G g * D v * (toMatrix G g).adjugate = torusDir b φ y →
        adjoint 𝓘(ℝ, E) G g v = A y := fun g v y h₁ => by
    refine hD ((repDeriv_adjoint hr g v).trans ?_)
    rw [hA, ← h₁, hF.adjugate_toMatrix]
    rfl
  let B : LinearMap.BilinForm ℝ ((Σ j, I j) → ℝ) := LinearMap.mk₂ ℝ
    (fun x y => pol.trCLM (A x) (A y)) (by simp) (by simp) (by simp) (by simp)
  have hinv : ∀ (g : G) (v w : E), pol.trCLM (adjoint 𝓘(ℝ, E) G g v) (adjoint 𝓘(ℝ, E) G g w) =
      pol.trCLM v w := fun g v w => by
    refine (congrArg pol.1 ?_).trans (pol.2.2 g ![v, w])
    funext i
    fin_cases i <;> rfl
  have hB : B = 0 := by
    refine eq_zero_of_highestCoroots h (fun x y => ChernSimons.Universal.trCLM_comm pol _ _) ?_
      fun j => ?_
    · rintro A' ⟨M, hM, hMA⟩ x y
      obtain ⟨g, rfl⟩ := exists_toMatrix_eq hM
      have h₁ : ∀ x, A (A' x) = adjoint 𝓘(ℝ, E) G g (A x) := fun x =>
        (hconj g (A x) (A' x) (by rw [hA, hMA])).symm
      show pol.trCLM (A (A' x)) (A (A' y)) = pol.trCLM (A x) (A y)
      rw [h₁, h₁]
      exact hinv g _ _
    · set m : (Σ j, I j) → ℝ := ∑ i, ((C j).comark i : ℝ) • Pi.single ⟨j, i⟩ 1 with hm
      obtain ⟨σ, hσ, hv⟩ := h0 j
      have h₁ : ∀ t : ℝ, r (σ t) = NormedSpace.exp (t • torusDir b φ m) := fun t =>
        (hσ t).trans (congrArg NormedSpace.exp (IsCompactFrame.torusDir_map_smul t m))
      have h₂ : σ.velocity = A m := hD (by
        have h₃ := mfderiv_comp_apply_of_eq (g := r) (f := σ.toFun) (0 : ℝ)
          ((contMDiff_rep (E := E) hr).mdifferentiableAt (by simp))
          (σ.contMDiff.mdifferentiableAt (by simp)) σ.map_zero (1 : ℝ)
        have h₄ : HasDerivAt (r ∘ σ.toFun) (torusDir b φ m) 0 := by
          have h₅ : r ∘ σ.toFun = fun t => NormedSpace.exp (t • torusDir b φ m) := funext h₁
          rw [h₅]
          simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (torusDir b φ m) (0 : ℝ)
        rw [(hasMFDerivAt_repDeriv_one (E := E) hr).mfderiv] at h₃
        rw [hA]
        refine Eq.trans h₃.symm ?_
        rw [h₄.hasFDerivAt.hasMFDerivAt.mfderiv]
        exact one_smul ℝ _)
      rw [h₂] at hv
      exact hv
  refine eq_of_forall_loop fun σ => ?_
  have h₁ : D σ.velocity ∈ Gauge.lieAlgebra (matrixSubmonoid G) := by
    rw [← hm, ← range_repDeriv (E := E) hr hri]
    exact Set.mem_range_self _
  obtain ⟨x, hx, hx'⟩ := (hF.mem_lieAlgebra _).1 h₁
  obtain ⟨M, hM, y, hy⟩ := hF.exists_conj_torusDir_of_fixed hx
  obtain ⟨g, rfl⟩ := exists_toMatrix_eq hM
  rw [hx'] at hy
  refine (hinv g σ.velocity σ.velocity).symm.trans ?_
  have h₂ : adjoint 𝓘(ℝ, E) G g σ.velocity = A y := hconj g _ y hy
  rw [h₂]
  exact LinearMap.congr_fun₂ hB y y

end Group

end Supplements
