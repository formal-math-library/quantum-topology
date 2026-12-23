/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.WallAction
import Canon.Lemmas.Verlinde.AlcoveComplex.Antisymmetrization

/-!
# The Weyl groups of the factors as the group of the normaliser

In the frame of a decomposition into simple factors the automorphisms of the coordinates that
elements of the normaliser induce are exactly the transposes of the tuples of elements of the Weyl
groups of the factors acting on weights, and each belongs to one tuple.

## Main definitions

* `LieStrata.IsWeylTranspose`: the transpose of a tuple.

## Main results

* `LieStrata.isWeylTranspose_reflection`: a simple reflection.
* `LieStrata.IsFactorFrame.exists_isWeylTranspose`: each tuple has a transpose in the normaliser.
* `LieStrata.IsFactorFrame.exists_weylTuple_of_mem`: every element is a transpose.
-/

noncomputable section

open Module QuantumGroup Verlinde.AlcoveComplex KTheory
open scoped Matrix.Norms.L2Operator

namespace LieStrata

variable {J : Type*} {I : J → Type*} [Fintype J] [∀ j, Fintype (I j)]
  {C : ∀ j, CartanDatum (I j)}

/-- `A` on the coordinates is the transpose of the tuple `w` on the weights. -/
def IsWeylTranspose (w : ∀ j, (C j).weylGroup) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)) :
    Prop :=
  ∀ (y : ∀ j, I j → ℤ) x,
    weightForm (Sigma.uncurry (weylApply C w y)) x = weightForm (Sigma.uncurry y) (A x)

/-- The identity is the transpose of the identity. -/
theorem isWeylTranspose_one : IsWeylTranspose (C := C) 1 1 := fun _ _ => rfl

/-- Transposes compose in the opposite order. -/
theorem IsWeylTranspose.mul {v w : ∀ j, (C j).weylGroup}
    {A B : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)} (hv : IsWeylTranspose v A)
    (hw : IsWeylTranspose w B) : IsWeylTranspose (v * w) (B * A) := fun y x =>
  (hv (weylApply C w y) x).trans (hw y (A x))

/-- A weight is determined by its form. -/
theorem uncurry_injective_weightForm :
    Function.Injective fun y : ∀ j, I j → ℤ => weightForm (Sigma.uncurry y) := by
  classical
  intro y y' h
  funext j i
  have h1 := LinearMap.congr_fun h (Pi.single (⟨j, i⟩ : Σ j, I j) 1)
  have h2 : ∀ z : ∀ j, I j → ℤ,
      weightForm (Sigma.uncurry z) (Pi.single (⟨j, i⟩ : Σ j, I j) 1) = (z j i : ℝ) := fun z => by
    rw [weightForm_apply, Finset.sum_eq_single (⟨j, i⟩ : Σ j, I j) (fun q _ hq => by simp [hq])
      (by simp), Pi.single_eq_same, one_mul]
    rfl
  exact_mod_cast (h2 y).symm.trans (h1.trans (h2 y'))

/-- A transpose determines its tuple. -/
theorem IsWeylTranspose.unique {v w : ∀ j, (C j).weylGroup}
    {A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)} (hv : IsWeylTranspose v A)
    (hw : IsWeylTranspose w A) : v = w := by
  classical
  funext j
  refine Subtype.ext (LinearEquiv.ext fun u => ?_)
  have h : weylApply C v (Function.update 0 j u) = weylApply C w (Function.update 0 j u) :=
    uncurry_injective_weightForm (LinearMap.ext fun x => (hv _ x).trans (hw _ x).symm)
  simpa [weylApply] using congrFun h j

/-- A tuple has at most one transpose. -/
theorem IsWeylTranspose.eq {w : ∀ j, (C j).weylGroup}
    {A A' : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)} (h : IsWeylTranspose w A)
    (h' : IsWeylTranspose w A') : A = A' := by
  classical
  refine LinearEquiv.ext fun x => funext fun q => ?_
  let e : ∀ j, I j → ℤ := fun j i => (Pi.single q (1 : ℤ) : (Σ j, I j) → ℤ) ⟨j, i⟩
  have he : Sigma.uncurry e = (Pi.single q (1 : ℤ) : (Σ j, I j) → ℤ) := funext fun _ => rfl
  have hu : ∀ z : (Σ j, I j) → ℝ, weightForm (Sigma.uncurry e) z = z q := fun z => by
    rw [he, weightForm_apply, Finset.sum_eq_single q (fun p _ hp => by simp [hp]) (by simp),
      Pi.single_eq_same, Int.cast_one, mul_one]
  rw [← hu (A x), ← hu (A' x), ← h, ← h']

variable [DecidableEq J] [∀ j, DecidableEq (I j)]
  {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {B : LieAlgebra.Basis (Σ j, I j) H} {θ : L →ₛₗ[starRingEnd ℂ] L} {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {S : Submonoid (Matrix n n ℂ)}

/-- **A simple reflection of the coordinates is the transpose of that of the weights.** -/
theorem isWeylTranspose_reflection (hF : IsFactorFrame S φ C B θ) (j : J) (i : I j) :
    IsWeylTranspose (Pi.mulSingle j ⟨_, (C j).simpleReflectionEquiv_mem i⟩)
      (Module.reflection (hF.toIsCompactFrame.alcoveSystem.apply_coroot _
        (hF.toIsCompactFrame.alcoveSystem.simple_mem ⟨j, i⟩))) := by
  intro y x
  have hy : weylApply C (Pi.mulSingle j ⟨_, (C j).simpleReflectionEquiv_mem i⟩) y =
      Function.update y j ((C j).simpleReflection i (y j)) := by
    funext j'
    rcases eq_or_ne j' j with rfl | hne
    · simp [weylApply, CartanDatum.simpleReflectionEquiv_apply]
    · simp [weylApply, hne]
  rw [hy, Module.reflection_apply, hF.toIsCompactFrame.alcoveSystem.coroot_simple, hF.simple_eq,
    map_sub, map_smul, smul_eq_mul]
  simp only [weightForm_apply, Fintype.sum_sigma]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase (Finset.univ : Finset J) _ (Finset.mem_univ j),
    Finset.sum_congr rfl fun j' hj' => show ∑ i', x ⟨j', i'⟩ *
      (Sigma.uncurry (Function.update y j ((C j).simpleReflection i (y j))) ⟨j', i'⟩ : ℝ) =
        ∑ i', x ⟨j', i'⟩ * (Sigma.uncurry y ⟨j', i'⟩ : ℝ) by
      simp only [Sigma.uncurry, Function.update_of_ne (Finset.ne_of_mem_erase hj')]]
  have hsingle : (∑ j', ∑ i', (Pi.single (⟨j, i⟩ : Σ j, I j) (1 : ℝ) : (Σ j, I j) → ℝ) ⟨j', i'⟩ *
      (Sigma.uncurry y ⟨j', i'⟩ : ℝ)) = (y j i : ℝ) := by
    rw [← Fintype.sum_sigma (fun q : Σ j, I j =>
        (Pi.single (⟨j, i⟩ : Σ j, I j) (1 : ℝ) : (Σ j, I j) → ℝ) q * (Sigma.uncurry y q : ℝ)),
      Finset.sum_eq_single (⟨j, i⟩ : Σ j, I j) (fun q _ hq => by simp [hq]) (by simp)]
    simp [Sigma.uncurry]
  rw [hsingle, add_sub_right_comm]
  congr 1
  simp only [Sigma.uncurry, Function.update_self, CartanDatum.simpleReflection,
    CartanDatum.simpleRoot, wallForm, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.coe_proj, Function.eval, smul_eq_mul, Finset.sum_mul, Pi.sub_apply, Pi.smul_apply,
    Int.cast_sub, Int.cast_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i' _ => by ring

namespace IsFactorFrame

variable {G : Subgroup (Matrix.unitaryGroup n ℂ)} (hF : IsFactorFrame (matrixSubmonoid G) φ C B θ)

include hF

/-- **Every tuple of the Weyl groups has a transpose in the group of the normaliser.** -/
theorem exists_isWeylTranspose (w : ∀ j, (C j).weylGroup) :
    ∃ A ∈ hF.toIsCompactFrame.torusNormalizer, IsWeylTranspose w A := by
  refine weylTuple_induction (C := C)
    (p := fun w => ∃ A ∈ hF.toIsCompactFrame.torusNormalizer, IsWeylTranspose w A)
    ⟨1, one_mem _, isWeylTranspose_one⟩ (fun j i w hw => ?_) w
  obtain ⟨A, hA, hwA⟩ := hw
  exact ⟨A * _, mul_mem hA (hF.toIsCompactFrame.alcoveSystem.reflection_mem _
      (hF.toIsCompactFrame.alcoveSystem.simple_mem ⟨j, i⟩)),
    (isWeylTranspose_reflection hF j i).mul hwA⟩

/-- **Every element of the group of the normaliser is the transpose of a tuple.** -/
theorem exists_weylTuple_of_mem {A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hA : A ∈ hF.toIsCompactFrame.torusNormalizer) :
    ∃ w : ∀ j, (C j).weylGroup, IsWeylTranspose w A := by
  classical
  have : ∀ j, Finite (C j).weylGroup := fun j => (hF.isFiniteType j).finite_weylGroup
  set S := hF.toIsCompactFrame.alcoveSystem
  choose T hT hwT using hF.exists_isWeylTranspose
  obtain ⟨u, hu⟩ := S.exists_simple_eq fun _ => 1
  obtain ⟨w, hmax⟩ := Finite.exists_max fun w => S.form u (T w (A.symm u))
  have hdom : S.IsDominant (T w (A.symm u)) := fun p => not_lt.1 fun hneg => by
    obtain ⟨j, i⟩ := p
    have hmem := S.simple_mem ⟨j, i⟩
    set v := w * Pi.mulSingle j ⟨_, (C j).simpleReflectionEquiv_mem i⟩
    have hv : T v = Module.reflection (S.apply_coroot _ hmem) * T w :=
      (hwT v).eq ((hwT w).mul (isWeylTranspose_reflection hF j i))
    have hval : S.form u (T v (A.symm u)) = S.form u (T w (A.symm u)) -
        S.simple ⟨j, i⟩ (T w (A.symm u)) * S.form u (S.coroot (S.simple ⟨j, i⟩)) := by
      rw [hv, LinearEquiv.mul_apply, Module.reflection_apply, map_sub, map_smul, smul_eq_mul]
    have hpos : 0 < S.form u (S.coroot (S.simple ⟨j, i⟩)) := by
      rw [S.form_coroot _ hmem, hu, mul_one]
      exact half_pos (S.form_coroot_pos hmem)
    have := hmax v
    rw [hval] at this
    nlinarith
  -- a regular dominant point in one orbit is fixed, so the element is the identity
  have hB : T w * A⁻¹ ∈ S.weyl := S.weyl.mul_mem (hT w) (S.weyl.inv_mem hA)
  have hu' : ∀ p, 0 < S.simple p u := fun p => by rw [hu]; exact one_pos
  have hfix := (S.eq_and_mem_of_isDominant hB (x := u) (fun p => (hu' p).le) hdom).1
  have h1 := S.eq_one_of_apply_eq _ hB u (fun β hβ => S.apply_ne_zero_of_pos hu' hβ) hfix
  exact ⟨w, (mul_inv_eq_one.1 h1) ▸ hwT w⟩

end IsFactorFrame

end LieStrata
