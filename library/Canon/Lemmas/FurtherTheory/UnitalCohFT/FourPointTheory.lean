/-
A homogeneous cohomological field theory with an Euler field.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.DualBasis
import Canon.Lemmas.FurtherTheory.UnitalCohFT.FourPointGluing
import Canon.Lemmas.FurtherTheory.UnitalCohFT.ThreefoldRing

/-!
# A theory with a class of four points

On the cohomology ring of projective three-space with its Poincaré pairing and Euler class `χ`, let
`F` be the theory with the values `∫ χ ^ g v₁ ⋯ vₙ`.  It remains a cohomological field theory when
the class of four points is added in genus zero, with the constant and the linear coefficient as the
two functionals: that class vanishes at the elements of degree at least two, so it has no products
across a node.

## Main definitions

* `FurtherTheory.CohFT.fourPointFamily`: the class that is added.
* `FurtherTheory.CohFT.fourPointTheory`: the theory.

## Main results

* `coeff_eulerClass`: the Euler class has degree at least two.
* `pullback_glueSep_fourPointFamily`: the class on a curve with a separating node.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset

noncomputable section

namespace FurtherTheory.CohFT

open LinearMap.BilinForm ProjectiveSpaceRing

variable {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
  {F : UnitalCohFT M (ProjectiveSpaceRing 3 0)}
  (hη : ∀ a b, F.pairing a b = integral 3 0 (a * b))

include hη in
/-- A bilinear map that kills the elements without constant and linear coefficients in either
argument has no contraction. -/
theorem sum_basis_dualBasis_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    (T : ProjectiveSpaceRing 3 0 →ₗ[ℂ] ProjectiveSpaceRing 3 0 →ₗ[ℂ] W)
    (h₁ : ∀ c, coeff 3 0 c = 0 → coeff 3 1 c = 0 → T c = 0)
    (h₂ : ∀ c, coeff 3 0 c = 0 → coeff 3 1 c = 0 → ∀ a, T a c = 0) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ (ProjectiveSpaceRing 3 0)) :
    ∑ i, T (b i) (F.pairing.dualBasis F.pairing_nondegenerate b i) = 0 := by
  have hc : ∀ k c, coeff 3 k c = F.pairing (root 3 0 ^ (3 - k)) c := fun k c => (hη _ _).symm
  have he : ∀ a c, T a c = F.pairing (root 3 0 ^ 3) a • T 1 c +
      F.pairing (root 3 0 ^ 2) a • T (root 3 0) c := fun a c => by
    rw [apply_truncation h₁, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, hc,
      hc]
  rw [sum_congr rfl fun i _ => he _ _, sum_add_distrib]
  simp only [← map_smul, ← map_sum, sum_apply_smul_dualBasis]
  rw [h₂ _ ?_ ?_, h₂ _ ?_ ?_, add_zero] <;> rw [coeff_root_pow (by norm_num)] <;> norm_num

include hη in
/-- The Euler class has no constant and no linear coefficient. -/
theorem coeff_eulerClass {r : ℕ} (b : Module.Basis (Fin r) ℂ (ProjectiveSpaceRing 3 0)) :
    coeff 3 0 (∑ i, b i * F.pairing.dualBasis F.pairing_nondegenerate b i) = 0 ∧
      coeff 3 1 (∑ i, b i * F.pairing.dualBasis F.pairing_nondegenerate b i) = 0 := by
  have h : ∀ k ≤ 1, ∀ a c, coeff 3 0 c = 0 → coeff 3 1 c = 0 → coeff 3 k (a * c) = 0 := by
    intro k hk a c h0 h1
    interval_cases k
    · rw [coeff_zero_mul, h0, mul_zero]
    · rw [coeff_one_mul (by norm_num), h0, h1, mul_zero, mul_zero, add_zero]
  have key : ∀ k ≤ 1,
      coeff 3 k (∑ i, b i * F.pairing.dualBasis F.pairing_nondegenerate b i) = 0 := fun k hk => by
    let T := (LinearMap.mul ℂ (ProjectiveSpaceRing 3 0)).compr₂ (coeff 3 k)
    have hT : ∀ a c, T a c = coeff 3 k (a * c) := fun a c => rfl
    have := sum_basis_dualBasis_eq_zero hη T
      (fun c h0 h1 => LinearMap.ext fun a => by
        rw [hT, mul_comm, h k hk a c h0 h1, LinearMap.zero_apply])
      (fun c h0 h1 a => by rw [hT, h k hk a c h0 h1]) b
    rw [map_sum]
    simpa only [hT] using this
  exact ⟨key 0 zero_le_one, key 1 le_rfl⟩

variable (p : ComplexCohomology (M.space 0 4))

/-- The class of four points on the spheres, and no class of positive genus. -/
def fourPointFamily : ∀ g n,
    MultilinearMap ℂ (fun _ : Fin n => ProjectiveSpaceRing 3 0) (ComplexCohomology (M.space g n))
  | 0, n => fourPointClass M (coeff 3 0) (coeff 3 1) p n
  | _ + 1, _ => 0

variable {p} (hp : ∀ σ : Equiv.Perm (Fin 4),
    ComplexCohomology.pullback (M.relabel (g := 0) σ).hom p = p)
  (hp0 : ∀ e : Fin 2 ⊕ Fin 2 ≃ Fin 4,
    ComplexCohomology.pullback (labelGlue M (Nat.add_zero 0) e) p = 0)
  {χ : ProjectiveSpaceRing 3 0} (hχ : coeff 3 0 χ = 0) (hχ' : coeff 3 1 χ = 0)

/-- The class vanishes at a vector without constant and linear coefficients. -/
theorem fourPointFamily_eq_zero (g : ℕ) {n : ℕ} {v : Fin n → ProjectiveSpaceRing 3 0} {i : Fin n}
    (h : coeff 3 0 (v i) = 0) (h' : coeff 3 1 (v i) = 0) : fourPointFamily p g n v = 0 := by
  cases g with
  | zero => exact fourPointClass_eq_zero h h'
  | succ g => rfl

include hχ hχ' in
/-- The class vanishes at a multiple of `χ`. -/
theorem fourPointFamily_snoc_eq_zero (g : ℕ) {n : ℕ} (v : Fin n → ProjectiveSpaceRing 3 0)
    (k : ℕ) (a : ProjectiveSpaceRing 3 0) :
    fourPointFamily p g (n + 1) (Fin.snoc v (χ ^ (k + 1) * a)) = 0 := by
  have h : χ ^ (k + 1) * a = χ * (χ ^ k * a) := by ring
  refine fourPointFamily_eq_zero g (i := Fin.last n) ?_ ?_ <;> rw [Fin.snoc_last, h]
  · rw [coeff_zero_mul, hχ, zero_mul]
  · rw [coeff_one_mul (by norm_num), hχ, hχ', zero_mul, zero_mul, add_zero]

include hM hp hp0 hχ hχ' in
/-- **The four points on a curve with a separating node.** -/
theorem pullback_glueSep_fourPointFamily {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (v : Fin n → ProjectiveSpaceRing 3 0) :
    ComplexCohomology.pullback (M.glueSep h h').hom (fourPointFamily p g n v) =
      ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (fourPointFamily p g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a)))
            (χ ^ g₂ * ∏ i, v (Fin.cast h' (Fin.natAdd n₁ i))))) +
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (fourPointFamily p g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
            (χ ^ g₁ * ∏ i, v (Fin.cast h' (Fin.castAdd n₂ i))))) := by
  have hz : ∀ {X Y Z : Type 1} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (a : C(Z, X)) (b : C(Z, Y)), (0 : ComplexCohomology Z) =
        ComplexCohomology.pullback a 0 + ComplexCohomology.pullback b 0 := fun a b => by simp
  rcases g₁ with - | g₁
  · rcases g₂ with - | g₂
    · obtain rfl : g = 0 := h.symm
      have := splits_of_two_le hM hp (u := coeff 3 0) (f := coeff 3 1) (coeff_one (by norm_num))
        coeff_zero_mul
        (coeff_one_mul (by norm_num)) hp0 (by omega) (by omega) (blockLabel h') (v ∘ blockLabel h')
      rw [Splits, labelGlue_blockLabel, Function.comp_assoc, Equiv.self_comp_symm,
        Function.comp_id] at this
      rw [pow_zero, one_mul, one_mul]
      exact this
    · obtain rfl : g = g₂ + 1 := by omega
      rw [fourPointFamily_snoc_eq_zero hχ hχ']
      exact (map_zero _).trans (hz _ _)
  · obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g₁ + g₂, by omega⟩
    rw [fourPointFamily_snoc_eq_zero hχ hχ']
    exact (map_zero _).trans (hz _ _)

include hη in
/-- The two ends of a node add up to nothing. -/
theorem sum_fourPointFamily_eq_zero {g n : ℕ} (v : Fin n → ProjectiveSpaceRing 3 0) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ (ProjectiveSpaceRing 3 0)) :
    ∑ i, fourPointFamily p g (n + 2) (Fin.snoc (Fin.snoc v (b i))
      (F.pairing.dualBasis F.pairing_nondegenerate b i)) = 0 := by
  have h₁ : ∀ c a, (Fin.snoc (Fin.snoc v c : Fin (n + 1) → ProjectiveSpaceRing 3 0) a :
      Fin (n + 2) → ProjectiveSpaceRing 3 0) (Fin.last n).castSucc = c := fun c a => by
    rw [Fin.snoc_castSucc, Fin.snoc_last]
  have h₂ : ∀ c a, (Fin.snoc (Fin.snoc v c : Fin (n + 1) → ProjectiveSpaceRing 3 0) a :
      Fin (n + 2) → ProjectiveSpaceRing 3 0) (Fin.last (n + 1)) = a := fun c a => Fin.snoc_last _ _
  refine sum_basis_dualBasis_eq_zero hη ((fourPointFamily p g (n + 2)).curryRight.curryRight v)
    (fun c hc hc' => LinearMap.ext fun a => ?_) (fun c hc hc' a => ?_) b
  · exact fourPointFamily_eq_zero g ((congrArg _ (h₁ c a)).trans hc)
      ((congrArg _ (h₁ c a)).trans hc')
  · exact fourPointFamily_eq_zero g ((congrArg _ (h₂ a c)).trans hc)
      ((congrArg _ (h₂ a c)).trans hc')

include hη in
/-- The classes of four points on the two sides of a node add up to nothing. -/
theorem sum_mul_fourPointFamily_eq_zero {g₁ n₁ g₂ n₂ : ℕ} (v : Fin n₁ → ProjectiveSpaceRing 3 0)
    (w : Fin n₂ → ProjectiveSpaceRing 3 0) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ (ProjectiveSpaceRing 3 0)) :
    ∑ i, ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          (fourPointFamily p g₁ (n₁ + 1) (Fin.snoc v (b i))) *
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          (fourPointFamily p g₂ (n₂ + 1)
            (Fin.snoc w (F.pairing.dualBasis F.pairing_nondegenerate b i))) = 0 := by
  have hz : ∀ {m g : ℕ} (w : Fin m → ProjectiveSpaceRing 3 0) {c}, coeff 3 0 c = 0 →
      coeff 3 1 c = 0 → (fourPointFamily p g (m + 1)).curryRight w c = 0 := fun w c hc hc' =>
    fourPointFamily_eq_zero _ ((congrArg _ (Fin.snoc_last _ _)).trans hc)
      ((congrArg _ (Fin.snoc_last _ _)).trans hc')
  exact sum_basis_dualBasis_eq_zero hη ((LinearMap.mul ℂ _).compl₁₂
    ((ComplexCohomology.pullback (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1),
      M.space g₁ (n₁ + 1)))).toLinearMap.comp ((fourPointFamily p g₁ (n₁ + 1)).curryRight v))
    ((ComplexCohomology.pullback (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1),
      M.space g₂ (n₂ + 1)))).toLinearMap.comp ((fourPointFamily p g₂ (n₂ + 1)).curryRight w)))
    (fun c hc hc' => LinearMap.ext fun a => by simp [hz _ hc hc'])
    (fun c hc hc' a => by simp [hz _ hc hc']) b

variable (h1 : F.unit = 1) (hF : ∀ {g n : ℕ}, 2 < 2 * g + n →
    ∀ v : Fin n → ProjectiveSpaceRing 3 0, F.omega g n v = integral 3 0 (χ ^ g * ∏ i, v i) • 1)

include hM hp hp0 hχ hχ' hη hF in
/-- The gluing law of a separating node. -/
theorem pullback_glueSep_add {g n g₁ n₁ g₂ n₂ : ℕ} (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) {r : ℕ}
    (b : Module.Basis (Fin r) ℂ (ProjectiveSpaceRing 3 0)) (v : Fin n → ProjectiveSpaceRing 3 0) :
    ComplexCohomology.pullback (M.glueSep h h').hom ((F.omega g n + fourPointFamily p g n) v) =
      ∑ i, ComplexCohomology.pullback
          (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
          ((F.omega g₁ (n₁ + 1) + fourPointFamily p g₁ (n₁ + 1))
            (Fin.snoc (fun a => v (Fin.cast h' (Fin.castAdd n₂ a))) (b i))) *
        ComplexCohomology.pullback
          (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
          ((F.omega g₂ (n₂ + 1) + fourPointFamily p g₂ (n₂ + 1))
            (Fin.snoc (fun a => v (Fin.cast h' (Fin.natAdd n₁ a)))
              (F.pairing.dualBasis F.pairing_nondegenerate b i))) := by
  have e : ∀ {g n : ℕ} (h : 2 < 2 * g + (n + 1)) (w : Fin n → ProjectiveSpaceRing 3 0) c,
      F.omega g (n + 1) (Fin.snoc w c) = F.pairing (χ ^ g * ∏ i, w i) c • 1 := fun h w c => by
    rw [hF h, hη, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]
  have e2 := congrArg ((ComplexCohomology.pullback (ContinuousMap.snd :
      C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))).toLinearMap.comp
        ((fourPointFamily p g₂ (n₂ + 1)).curryRight fun a => v (Fin.cast h' (Fin.natAdd n₁ a))))
    (sum_apply_smul_dualBasis F.pairing_nondegenerate b
      (χ ^ g₁ * ∏ i, v (Fin.cast h' (Fin.castAdd n₂ i))))
  have e3 := congrArg ((ComplexCohomology.pullback (ContinuousMap.fst :
      C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))).toLinearMap.comp
        ((fourPointFamily p g₁ (n₁ + 1)).curryRight fun a => v (Fin.cast h' (Fin.castAdd n₂ a))))
    (sum_dualBasis_apply_smul F.pairing_nondegenerate b
      (χ ^ g₂ * ∏ i, v (Fin.cast h' (Fin.natAdd n₁ i))))
  simp only [map_sum, map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    MultilinearMap.curryRight_apply] at e2 e3
  simp only [_root_.add_apply, map_add, add_mul, mul_add, sum_add_distrib]
  rw [F.omega_glueSep h h' h₁ h₂ b v,
    pullback_glueSep_fourPointFamily hM hp hp0 hχ hχ' h h' h₁ h₂, ← e2, ← e3,
    sum_mul_fourPointFamily_eq_zero hη, add_zero, ← add_assoc]
  simp only [e h₁, e h₂, map_smul, map_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    F.pairing_isSymm.eq]

/-- **The theory with a class of four points.** -/
def fourPointTheory : UnitalCohFT M (ProjectiveSpaceRing 3 0) :=
  { F with
    omega := fun g n => F.omega g n + fourPointFamily p g n
    omega_relabel := fun {g n} h σ v => by
      rw [_root_.add_apply, map_add, F.omega_relabel h, _root_.add_apply]
      refine congrArg _ ?_
      cases g with
      | zero => exact pullback_relabel_fourPointClass hM hp σ v
      | succ g => exact map_zero _
    omega_glueSep := fun h h' h₁ h₂ _ b v =>
      pullback_glueSep_add hM hη hp hp0 hχ hχ' hF h h' h₁ h₂ b v
    omega_glueNonsep := fun {g g' n} h h₁ {r} b v => by
      subst h
      simp only [_root_.add_apply, map_add, sum_add_distrib]
      rw [F.omega_glueNonsep rfl h₁ b v, sum_fourPointFamily_eq_zero hη]
      exact congrArg _ (map_zero _)
    omega_forget := fun {g n} h v => by
      rw [_root_.add_apply, _root_.add_apply, map_add, F.omega_forget h]
      refine congrArg _ ?_
      cases g with
      | zero =>
        rw [h1]
        exact fourPointClass_snoc_one hM (coeff_one (by norm_num)) (coeff_one (by norm_num)) h v
      | succ g => exact (map_zero _).symm
    omega_three := fun u w => by
      rw [_root_.add_apply, F.omega_three]
      exact add_zero _
    omega_unstable := fun {g n} h => by
      rw [F.omega_unstable h, zero_add]
      cases g with
      | zero => exact fourPointClass_of_lt _ _ _ (by omega)
      | succ g => rfl }

end FurtherTheory.CohFT
