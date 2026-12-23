/-
The class of a point of `M̄(0, 4)` on the spheres with more marked points.
-/
import Canon.Lemmas.FurtherTheory.CohFT.HomogeneousUnit

/-!
# The class of a point of `M̄(0, 4)` on the spheres with more marked points

A class `p` on the space of spheres with four marked points and two functionals `u` and `f` on an
algebra `A` give a multilinear map from `A ^ n` to the cohomology of `M̄(0, n)`: the sum over the
sets of four points of the pullback of `p`, with the values of `f` at these points and those of `u`
at the others as factors.  It is defined by forgetting one point at a time.

## Main definitions

* `FurtherTheory.CohFT.forgetAt`: forgetting a marked point.
* `FurtherTheory.CohFT.fourPointClass`: the multilinear map.

## Main results

* `pullback_relabel_fourPointClass`: the class is symmetric if `p` is.
* `fourPointClass_snoc_one`: a point that carries the unit may be forgotten.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset

noncomputable section

namespace FurtherTheory.CohFT

variable (M : ModuliIntersectionData.{1}) {g n : ℕ}

/-- Forgetting the point `j`. -/
def forgetAt (h : 2 < 2 * g + n) (j : Fin (n + 1)) : C(M.space g (n + 1), M.space g n) :=
  (M.forget h).comp (M.relabel (g := g) (Fin.cycleIcc j (Fin.last n))⁻¹).hom

variable {M}

/-- Forgetting the last point. -/
theorem forgetAt_last (h : 2 < 2 * g + n) : forgetAt M h (Fin.last n) = M.forget h := by
  rw [forgetAt, Fin.cycleIcc_eq, inv_one, M.relabel_one]
  rfl

/-- Forgetting a point of a relabelled curve. -/
theorem exists_forgetAt_comp_relabel (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ τ : Equiv.Perm (Fin n), (forgetAt M h (σ i)).comp (M.relabel (g := g) σ).hom =
      (M.relabel (g := g) τ).hom.comp (forgetAt M h i) ∧
      ∀ k, (σ i).succAbove (τ k) = σ (i.succAbove k) := by
  have hs : ∀ (j : Fin (n + 1)) k, Fin.cycleIcc j (Fin.last n) k.castSucc = j.succAbove k :=
    fun j k => by
      rw [← Fin.cycleIcc_comp_succAbove j _ (Fin.le_last j), Fin.succAbove_last]
      rfl
  obtain ⟨τ, hτ⟩ := exists_eq_extendPerm
    ((Fin.cycleIcc (σ i) (Fin.last n))⁻¹ * σ * Fin.cycleIcc i (Fin.last n)) (by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.cycleIcc_of_last (Fin.le_last i),
        Equiv.Perm.inv_eq_iff_eq, Fin.cycleIcc_of_last (Fin.le_last _)])
  refine ⟨τ, ?_, fun k => ?_⟩
  · rw [forgetAt, forgetAt, ContinuousMap.comp_assoc, relabel_hom_comp,
      ← ContinuousMap.comp_assoc _ (M.forget h), ← forget_comp_relabel_extendPerm hM,
      ContinuousMap.comp_assoc, relabel_hom_comp, ← hτ, mul_assoc _ _ (Fin.cycleIcc i _)⁻¹,
      mul_inv_cancel, mul_one]
  · rw [← hs, ← extendPerm_castSucc, ← hτ]
    simp [hs]

/-- Two points are forgotten in either order. -/
theorem forget_comp_forgetAt (hM : M.IsDeligneMumford) (h : 2 < 2 * g + n)
    (h' : 2 < 2 * g + (n + 1)) (i : Fin (n + 1)) :
    (M.forget h).comp (forgetAt M h' i.castSucc) = (forgetAt M h i).comp (M.forget h') := by
  rw [forgetAt, forgetAt, ContinuousMap.comp_assoc _ _ (M.forget h'),
    ← forget_comp_relabel_extendPerm hM, ← swap_mul_extendPerm_cycleIcc_inv, ← relabel_hom_comp]
  exact ContinuousMap.ext fun x => forget_forgetPenultimate hM h h' _

variable (M) {A : Type} [CommRing A] [Algebra ℂ A] (u f : A →ₗ[ℂ] ℂ)
  (p : ComplexCohomology (M.space 0 4))

/-- **The class of four points**: those that carry values of `f`. -/
def fourPointClass :
    ∀ n, MultilinearMap ℂ (fun _ : Fin n => A) (ComplexCohomology (M.space 0 n))
  | 0 | 1 | 2 | 3 => 0
  | 4 => ((MultilinearMap.mkPiAlgebra ℂ (Fin 4) ℂ).compLinearMap fun _ => f).smulRight p
  | n + 5 => ((n : ℂ) + 1)⁻¹ • ∑ j : Fin (n + 5), LinearMap.uncurryMid j
      (u.smulRight ((ComplexCohomology.pullback
        (forgetAt M (g := 0) (n := n + 4) (by omega) j)).toLinearMap.compMultilinearMap
          (fourPointClass (n + 4))))

variable {M}

/-- There is no class on the spheres with three marked points. -/
theorem fourPointClass_of_lt : ∀ {n : ℕ}, n < 4 → fourPointClass M u f p n = 0
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

/-- The class on the spheres with four marked points. -/
theorem fourPointClass_four (v : Fin 4 → A) :
    fourPointClass M u f p 4 v = (∏ i, f (v i)) • p := by
  simp [fourPointClass]

/-- The class is a sum over the first point to be forgotten. -/
theorem smul_fourPointClass {n : ℕ} (hn : 2 < 2 * 0 + n) (v : Fin (n + 1) → A) :
    ((n : ℂ) - 3) • fourPointClass M u f p (n + 1) v = ∑ j, u (v j) •
      ComplexCohomology.pullback (forgetAt M hn j) (fourPointClass M u f p n (j.removeNth v)) := by
  obtain rfl | ⟨k, rfl⟩ : n = 3 ∨ ∃ k, n = k + 4 :=
    (show 3 ≤ n by omega).eq_or_lt.imp Eq.symm fun h => ⟨n - 4, by omega⟩
  · simp [fourPointClass_of_lt]
  · have h : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    rw [show ((k + 4 : ℕ) : ℂ) - 3 = k + 1 by push_cast; ring]
    simp only [fourPointClass, _root_.smul_apply, _root_.sum_apply, smul_smul, mul_inv_cancel₀ h,
      one_smul]
    rfl

variable {u f p}

/-- **The class is symmetric.** -/
theorem pullback_relabel_fourPointClass (hM : M.IsDeligneMumford)
    (hp : ∀ σ : Equiv.Perm (Fin 4), ComplexCohomology.pullback (M.relabel (g := 0) σ).hom p = p)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin n → A) :
    ComplexCohomology.pullback (M.relabel (g := 0) σ).hom (fourPointClass M u f p n v) =
      fourPointClass M u f p n (v ∘ σ) := by
  induction n with
  | zero => simp [fourPointClass_of_lt]
  | succ n ih =>
    rcases lt_trichotomy n 3 with hn | rfl | hn
    · simp [fourPointClass_of_lt _ _ _ (show n + 1 < 4 by omega)]
    · rw [fourPointClass_four, fourPointClass_four, map_smul, hp]
      exact congrArg (· • p) (Equiv.prod_comp σ fun i => f (v i)).symm
    · have hn' : 2 < 2 * 0 + n := by omega
      have hc : (n : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn.ne')
      refine smul_right_injective _ hc ?_
      show ((n : ℂ) - 3) • _ = ((n : ℂ) - 3) • _
      rw [← map_smul, smul_fourPointClass _ _ _ hn', smul_fourPointClass _ _ _ hn', map_sum,
        ← Equiv.sum_comp σ]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨τ, hτ, hk⟩ := exists_forgetAt_comp_relabel hM hn' σ i
      rw [map_smul, singularCohomologyRingMap_map, hτ, ← singularCohomologyRingMap_map, ih]
      refine congrArg (fun w => _ • ComplexCohomology.pullback _ (fourPointClass M u f p n w)) ?_
      exact funext fun k => congrArg v (hk k)

/-- **A point that carries the unit may be forgotten.** -/
theorem fourPointClass_snoc_one (hM : M.IsDeligneMumford) (hu : u 1 = 1) (hf : f 1 = 0) {n : ℕ}
    (hn : 2 < 2 * 0 + n) (w : Fin n → A) :
    fourPointClass M u f p (n + 1) (Fin.snoc w 1) =
      ComplexCohomology.pullback (M.forget hn) (fourPointClass M u f p n w) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases (show 2 ≤ n by omega).eq_or_lt with rfl | hn'
    · rw [fourPointClass_four, fourPointClass_of_lt _ _ _ (by norm_num), Fin.prod_univ_castSucc,
        Fin.snoc_last, hf, mul_zero, zero_smul, _root_.zero_apply, map_zero]
    · have h' : 2 < 2 * 0 + n := by omega
      have hc : ((n + 1 : ℕ) : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega))
      refine smul_right_injective _ hc ?_
      show (((n + 1 : ℕ) : ℂ) - 3) • _ = (((n + 1 : ℕ) : ℂ) - 3) • _
      have e : ∀ i : Fin (n + 1), u (w i) • ComplexCohomology.pullback (forgetAt M hn i.castSucc)
          (fourPointClass M u f p (n + 1) (i.castSucc.removeNth (Fin.snoc (α := fun _ => A) w 1))) =
          ComplexCohomology.pullback (M.forget hn) (u (w i) • ComplexCohomology.pullback
            (forgetAt M h' i) (fourPointClass M u f p n (i.removeNth w))) := fun i => by
        rw [show i.castSucc.removeNth (Fin.snoc (α := fun _ => A) w 1) =
          Fin.snoc (i.removeNth w) 1 from funext fun k => by
            refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [Fin.removeNth], ih h', map_smul,
          singularCohomologyRingMap_map, singularCohomologyRingMap_map,
          forget_comp_forgetAt hM h' hn]
      rw [smul_fourPointClass _ _ _ hn, Fin.sum_univ_castSucc, forgetAt_last, Fin.snoc_last, hu,
        one_smul]
      simp only [Fin.snoc_castSucc, e]
      rw [← map_sum, ← smul_fourPointClass _ _ _ h', map_smul, Fin.removeNth_last, Fin.init_snoc,
        Nat.cast_succ]
      module

/-- The class vanishes if one vector is killed by both functionals. -/
theorem fourPointClass_eq_zero {n : ℕ} {v : Fin n → A} {i : Fin n} (hi : u (v i) = 0)
    (hi' : f (v i) = 0) : fourPointClass M u f p n v = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rcases lt_trichotomy n 3 with hn | rfl | hn
    · simp [fourPointClass_of_lt _ _ _ (show n + 1 < 4 by omega)]
    · rw [fourPointClass_four, prod_eq_zero (mem_univ i) hi', zero_smul]
    · have hn' : 2 < 2 * 0 + n := by omega
      have hc : (n : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn.ne')
      refine (smul_eq_zero.1 ?_).resolve_left hc
      rw [smul_fourPointClass _ _ _ hn']
      refine sum_eq_zero fun j _ => ?_
      rcases eq_or_ne i j with rfl | hj
      · rw [hi, zero_smul]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [ih (v := j.removeNth v) hi hi', map_zero, smul_zero]

/-- The class of more than four points vanishes if all vectors have augmentation zero. -/
theorem fourPointClass_eq_zero_of_lt {n : ℕ} (hn : 4 < n) {v : Fin n → A}
    (hv : ∀ i, u (v i) = 0) : fourPointClass M u f p n v = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hc : (k : ℂ) - 3 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (by omega))
  refine (smul_eq_zero.1 ?_).resolve_left hc
  rw [smul_fourPointClass _ _ _ (by omega)]
  exact sum_eq_zero fun j _ => by rw [hv, zero_smul]

end FurtherTheory.CohFT
