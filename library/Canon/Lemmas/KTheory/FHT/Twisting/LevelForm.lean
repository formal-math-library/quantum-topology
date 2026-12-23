/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveCells
import Canon.Lemmas.RootSystem.HighestLong
import Canon.Lemmas.RootSystem.LatticeMem

/-!
# The forms of the levels

One integer for each simple factor gives the integral form on the coordinates of the torus that
is this multiple of the basic form on the factor.  The highest root of a factor is long and its
square length is a multiple of that of every simple root, so the form takes an integral multiple
of the root at each simple coroot, and by the simple reflections at every coroot.

## Main results

* `QuantumGroup.CartanDatum.two_mul_d_dvd_rootNorm_highestRoot`: the divisibility.
* `LieStrata.AlcoveSystem.coroot_comp`: coroots are carried along by the group.
* `LieStrata.IsFactorFrame.exists_levelForm`: the form.
-/

noncomputable section

open Module LieAlgebra QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The square length of the highest root is a multiple of that of each simple root. -/
theorem two_mul_d_dvd_rootNorm_highestRoot (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (i : I) : 2 * (C.d i : ℤ) ∣ C.rootNorm C.highestRoot := by
  set S := {γ | γ ∈ C.roots ∧ C.rootNorm γ = 2 * C.d i}
  have hi : Pi.single i 1 ∈ S := ⟨C.single_mem_roots i, C.rootNorm_single i⟩
  have hstable : ∀ l, ∀ γ ∈ S, C.rootReflection l γ ∈ S := fun l γ hγ =>
    ⟨C.rootReflection_mem_roots l hγ.1, by rw [rootNorm_rootReflection, hγ.2]⟩
  obtain ⟨v, hv⟩ := hC.exists_isGreatest_of_stable hI (S := S) ⟨_, hi⟩ (fun _ h => h.1) hstable
  have hθ := hC.isGreatest_highestRoot hI
  set θ := C.highestRoot
  rw [← hv.1.2]
  rcases (hC.rootNorm_le_rootNorm_highestRoot C hI hv.1.1).eq_or_lt with h | h
  · exact h ▸ dvd_rfl
  -- a shorter dominant root has the pairing one with the coroot of the highest root
  have hdom : 0 ≤ C.toWeight v := fun l =>
    IsFiniteType.toWeight_nonneg_of_maximal hstable ⟨hv.1, fun _ hγ _ => hv.2 hγ⟩ l
  have h1 := C.form_nonneg (sub_nonneg.2 (hθ.2 hv.1.1)) hdom
  rw [form_sub_left] at h1
  have hpos := C.rootNorm_pos_of_mem_roots hv.1.1
  have hvv : C.form v (C.toWeight v) = C.rootNorm v := rfl
  obtain ⟨p, hp⟩ := C.rootNorm_dvd_two_mul_form hθ.1 (C.toWeight v)
  have hne : θ - v ≠ 0 := fun h0 => h.ne (congrArg C.rootNorm (sub_eq_zero.1 h0).symm)
  have h2 := hC _ hne
  rw [rootNorm_sub] at h2
  have hp1 : p = 1 := by
    have hN := hpos.trans h
    have hlt : C.rootNorm θ * p < C.rootNorm θ * 2 := by linarith
    have hgt : C.rootNorm θ * 0 < C.rootNorm θ * p := by linarith
    have := lt_of_mul_lt_mul_left hlt hN.le
    have := lt_of_mul_lt_mul_left hgt hN.le
    omega
  obtain ⟨q, hq⟩ := C.rootNorm_dvd_two_mul_form hv.1.1 (C.toWeight θ)
  rw [C.form_toWeight_comm v θ, hp, hp1, mul_one] at hq
  exact ⟨q, hq⟩

end QuantumGroup.CartanDatum

namespace LieStrata

namespace AlcoveSystem

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : AlcoveSystem ι)

/-- The coroot of a transformed root is the transformed coroot. -/
theorem coroot_comp {A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)} (hA : A ∈ S.weyl) {α : Dual ℝ (ι → ℝ)}
    (hα : α ∈ S.roots) : S.coroot (α.comp A.toLinearMap) = A.symm (S.coroot α) := by
  set β := α.comp A.toLinearMap with hβdef
  have hβ : β ∈ S.roots := S.root_comp_mem A hA α hα
  set γ := A.symm (S.coroot α)
  set δ := S.coroot β
  have hγ : ∀ x, S.form x γ = S.form γ γ / 2 * β x := fun x => by
    rw [← S.form_symm_apply hA x (S.coroot α), S.form_coroot α hα,
      ← S.form_apply A hA γ γ, A.apply_symm_apply]
    rfl
  have hδ : ∀ x, S.form x δ = S.form δ δ / 2 * β x := S.form_coroot β hβ
  have h2 : β γ = 2 := by
    show α (A (A.symm _)) = 2
    rw [A.apply_symm_apply, S.apply_coroot α hα]
  have hδ2 : β δ = 2 := S.apply_coroot β hβ
  by_contra hne
  have h1 : S.form γ δ = S.form δ δ := by rw [hδ, h2]; ring
  have h1' : S.form δ γ = S.form γ γ := by rw [hγ, hδ2]; ring
  have h3 := S.form_pos _ (sub_ne_zero.2 hne)
  simp only [map_sub, LinearMap.sub_apply] at h3
  rw [h1, h1'] at h3
  rw [S.form_comm δ γ, h1] at h1'
  linarith

end AlcoveSystem

/-- Roots are linear in their coefficients. -/
theorem rootForm_sub_smul_single {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L]
    [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H) (β : ι → ℤ) (m : ℤ)
    (i : ι) :
    rootForm b (β - m • Pi.single i 1) = rootForm b β - (m : ℝ) • rootForm b (Pi.single i 1) := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, rootForm_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, Int.cast_sub, Int.cast_mul]
  ring

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {G : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L}

/-- A symmetric form with an integral multiple of the root at each simple coroot has one at every
coroot. -/
theorem IsCompactFrame.exists_apply_corootOf_eq (hF : IsCompactFrame G φ b τ)
    {F : LinearMap.BilinForm ℝ (ι → ℝ)} (hsymm : ∀ x y, F x y = F y x) {q : ι → ℤ}
    (hq : ∀ i x, F x (Pi.single i 1) = q i * rootForm b (Pi.single i 1) x)
    {α : Dual ℝ (ι → ℝ)} (hα : α ∈ rootForms b) :
    ∃ m : ℤ, ∀ x, F x (corootOf b τ α) = m * α x := by
  obtain ⟨D, hD, -⟩ := b.exists_cartanDatum
  obtain ⟨β, hβ, rfl⟩ := (hF.mem_rootForms_iff hD).1 hα
  let S := hF.alcoveSystem
  refine D.roots_induction (P := fun β => ∃ m : ℤ,
    ∀ x, F x (corootOf b τ (rootForm b β)) = m * rootForm b β x)
    (fun i => ⟨q i, fun x => ?_⟩) (fun i β hβ h => ?_) hβ
  · show F x (S.coroot (S.simple i)) = _
    rw [S.coroot_simple, hq]
  obtain ⟨m, hm⟩ := h
  have hmem : rootForm b β ∈ S.roots := (hF.mem_rootForms_iff hD).2 ⟨β, hβ, rfl⟩
  set A := Module.reflection (S.apply_coroot _ (S.simple_mem i))
  have hA : A ∈ S.weyl := S.reflection_mem _ (S.simple_mem i)
  have hAx : ∀ x, A x = x - rootForm b (Pi.single i 1) x • Pi.single i 1 := fun x => by
    rw [Module.reflection_apply, S.coroot_simple]
    rfl
  have hcomp : rootForm b (D.rootReflection i β) = (rootForm b β).comp A.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hAx, map_sub, map_smul,
      CartanDatum.rootReflection, rootForm_sub_smul_single, LinearMap.sub_apply,
      LinearMap.smul_apply, rootForm_apply_toWeight hD β (Pi.single i 1)]
    simp [Pi.single_apply]
    ring
  have h2 : F (Pi.single i 1) (Pi.single i 1) = 2 * q i := by
    rw [hq]
    have := S.apply_coroot _ (S.simple_mem i)
    rw [S.coroot_simple] at this
    rw [show rootForm b (Pi.single i 1) (Pi.single i 1) = 2 from this]
    ring
  have hinv : ∀ x y, F (A x) (A y) = F x y := fun x y => by
    simp only [hAx, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hq, hsymm (Pi.single i 1) y, hq, h2]
    ring
  refine ⟨m, fun x => ?_⟩
  show F x (S.coroot _) = _
  rw [hcomp, S.coroot_comp hA hmem, ← hinv, A.apply_symm_apply]
  exact hm (A x)

namespace IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {B : LieAlgebra.Basis (Σ j, I j) H}

/-- **The form of a level**: it is symmetric, integral on the lattice, an integral multiple of
the root at each coroot, and `k j` times the basic form on the factor `j`. -/
theorem exists_levelForm (h : IsFactorFrame G φ C B τ) (k : J → ℤ) :
    ∃ F : LinearMap.BilinForm ℝ ((Σ j, I j) → ℝ),
      (∀ x y, F x y = F y x) ∧
      (∀ x y, IsIntegral x → IsIntegral y → ∃ z : ℤ, F x y = z) ∧
      (∀ α ∈ rootForms B, ∃ q : ℤ, ∀ x, F x (corootOf B τ α) = q * α x) ∧
      (∀ j i i', F (Pi.single ⟨j, i⟩ 1) (Pi.single ⟨j, i'⟩ 1) =
        k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot / (2 * (C j).d i')) ∧
      ∀ j j', j ≠ j' → ∀ i i', F (Pi.single ⟨j, i⟩ 1) (Pi.single ⟨j', i'⟩ 1) = 0 := by
  choose c hc using fun (p : Σ j, I j) =>
    CartanDatum.two_mul_d_dvd_rootNorm_highestRoot (h.isFiniteType p.1) (h.isIndecomposable p.1)
      p.2
  let q : (Σ j, I j) → ℤ := fun p => k p.1 * c p
  let F : LinearMap.BilinForm ℝ ((Σ j, I j) → ℝ) :=
    LinearMap.mk₂ ℝ (fun x y => ∑ p, y p * (q p * wallForm C ⟨p.1, some p.2⟩ x))
      (fun x x' y => by simp only [map_add, mul_add, Finset.sum_add_distrib])
      (fun r x y => by
        simp only [map_smul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring)
      (fun x y y' => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun r x y => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring)
  have hF : ∀ x p, F x (Pi.single p 1) = q p * wallForm C ⟨p.1, some p.2⟩ x := fun x p => by
    simp [F, Pi.single_apply]
  have hsame : ∀ j (i i' : I j), F (Pi.single ⟨j, i⟩ 1) (Pi.single ⟨j, i'⟩ 1) =
      k j * (C j).cartan i i' * (C j).rootNorm (C j).highestRoot / (2 * (C j).d i') := by
    intro j i i'
    have hd : (2 * ((C j).d i' : ℝ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 ((C j).d_pos i').ne')
    have hN : ((C j).rootNorm (C j).highestRoot : ℝ) = 2 * (C j).d i' * c ⟨j, i'⟩ := by
      exact_mod_cast hc ⟨j, i'⟩
    rw [hF, hN, eq_div_iff hd]
    simp [q, wallForm, Pi.single_apply]
    ring
  have hother : ∀ j j', j ≠ j' → ∀ i i',
      F (Pi.single ⟨j, i⟩ 1) (Pi.single ⟨j', i'⟩ 1) = 0 := by
    intro j j' hne i i'
    rw [hF]
    simp [wallForm, Ne.symm hne]
  have hsymm : ∀ x y, F x y = F y x := by
    suffices F = F.flip from fun x y => LinearMap.congr_fun₂ this x y
    refine (Pi.basisFun ℝ _).ext fun p => (Pi.basisFun ℝ _).ext fun p' => ?_
    simp only [Pi.basisFun_apply, LinearMap.BilinForm.flip_apply]
    obtain ⟨j, i⟩ := p
    obtain ⟨j', i'⟩ := p'
    by_cases hj : j = j'
    · subst hj
      have hd : ∀ l, (2 * ((C j).d l : ℝ)) ≠ 0 := fun l =>
        mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 ((C j).d_pos l).ne')
      have hs : ((C j).d i : ℝ) * (C j).cartan i i' = (C j).d i' * (C j).cartan i' i := by
        exact_mod_cast (C j).symm i i'
      rw [hsame, hsame, div_eq_div_iff (hd _) (hd _)]
      linear_combination (2 * (k j : ℝ) * (C j).rootNorm (C j).highestRoot) * hs
    · rw [hother _ _ hj, hother _ _ (Ne.symm hj)]
  refine ⟨F, hsymm, fun x y hx hy => ?_, fun α hα => ?_, hsame, hother⟩
  · choose a ha using hx
    choose e he using hy
    exact ⟨∑ p : Σ j, I j, e p * (q p * ∑ i', (C p.1).cartan i' p.2 * a ⟨p.1, i'⟩),
      by simp [F, wallForm, ha, he]⟩
  · exact h.toIsCompactFrame.exists_apply_corootOf_eq hsymm (q := q) (fun p x => by
      rw [hF, ← h.simple_eq p.1 p.2 x]
      rfl) hα

end IsFactorFrame

end LieStrata
