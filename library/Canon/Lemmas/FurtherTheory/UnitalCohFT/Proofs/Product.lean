/-
A homogeneous semisimple theory is fixed by its product.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.EulerRecursion
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Proofs.Classification

/-!
# A homogeneous semisimple theory is fixed by its product

The recursion of the Euler field has one solution with constant term one, whether or not its
value has simple spectrum: where it has not, the next equation of the recursion decides.  So a
semisimple cohomological field theory with flat unit on the Deligne–Mumford spaces is fixed by its
pairing, its unit, its classes on the point `M(0, 3)`, that is its product, and the data of
homogeneity.  Its further classes in genus zero are not needed.

## Main results

* `FurtherTheory.CohFT.eq_of_recursion`: the recursion has one solution.
* `FurtherTheory.CohFT.omega_eq_of_omega_zero_three_eq`: the theory is fixed by its product.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.CohFT

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F F' : UnitalCohFT M V} {μ : Module.End ℂ V} {δ : ℂ} {r : V}

/-- The recursion at two idempotents. -/
theorem recursion_basis (f : Frame F) {S : ℕ → Module.End ℂ V}
    (hS : ∀ (k : ℕ) (v : V), (k : ℂ) • S k v + F.mul r (S (k + 1) v) - S (k + 1) (F.mul r v) -
      S k (μ v) + (δ / 2) • S k v = 0) (k : ℕ) (i l : Fin f.rank) :
    (k : ℂ) * f.coord (S k (f.basis i)) l +
        (f.coord r l - f.coord r i) * f.coord (S (k + 1) (f.basis i)) l =
      ∑ a, f.coord (μ (f.basis i) - (δ / 2) • f.basis i) a * f.coord (S k (f.basis a)) l := by
  have hvec : F.mul r (f.basis i) = f.coord r i • f.basis i :=
    f.coord.injective <| funext fun a => by
      rw [coord_mul, map_smul, Pi.mul_apply, Pi.smul_apply, f.coord_basis]
      split_ifs with h <;> simp [h]
  have h := congrFun (congrArg f.coord (hS k (f.basis i))) l
  rw [hvec] at h
  simp only [map_add, map_sub, map_smul, map_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, coord_mul, Pi.mul_apply] at h
  refine Eq.trans ?_ (f.map_eq_sum_coord
    ((LinearMap.proj l).comp (f.coord.toLinearMap.comp (S k))) _)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply, map_sub, map_smul,
    smul_eq_mul]
  linear_combination h

/-- **The recursion of the Euler field has one solution** with constant term one. -/
theorem eq_of_recursion (f : Frame F) {S S' : ℕ → Module.End ℂ V} (h0 : S 0 = 1) (h0' : S' 0 = 1)
    (hS : ∀ (k : ℕ) (v : V), (k : ℂ) • S k v + F.mul r (S (k + 1) v) - S (k + 1) (F.mul r v) -
      S k (μ v) + (δ / 2) • S k v = 0)
    (hS' : ∀ (k : ℕ) (v : V), (k : ℂ) • S' k v + F.mul r (S' (k + 1) v) - S' (k + 1) (F.mul r v) -
      S' k (μ v) + (δ / 2) • S' k v = 0) (k : ℕ) : S k = S' k := by
  induction k with
  | zero => rw [h0, h0']
  | succ k ih =>
    -- the difference commutes with the multiplication by `r`
    have hcomm : ∀ i l, (f.coord r l - f.coord r i) * (f.coord (S (k + 1) (f.basis i)) l -
        f.coord (S' (k + 1) (f.basis i)) l) = 0 := fun i l => by
      have h := recursion_basis f hS k i l
      rw [ih] at h
      linear_combination h - recursion_basis f hS' k i l
    refine f.basis.ext fun i => f.coord.injective (funext fun l => ?_)
    by_cases hrl : f.coord r l = f.coord r i
    swap
    · exact sub_eq_zero.1 ((mul_eq_zero.1 (hcomm i l)).resolve_left (sub_ne_zero.2 hrl))
    have hsum : ∑ a, f.coord (μ (f.basis i) - (δ / 2) • f.basis i) a *
        f.coord (S (k + 1) (f.basis a)) l = ∑ a, f.coord (μ (f.basis i) - (δ / 2) • f.basis i) a *
        f.coord (S' (k + 1) (f.basis a)) l := Finset.sum_congr rfl fun a _ => by
      have h := recursion_basis f hS 0 i a
      simp only [h0, Module.End.one_apply, f.coord_basis, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Nat.cast_zero, zero_add, ite_self] at h
      rw [← h, ← hrl]
      linear_combination -f.coord (S 1 (f.basis i)) a * hcomm a l
    have h1 := recursion_basis f hS (k + 1) i l
    rw [hsum, ← recursion_basis f hS' (k + 1) i l, hrl, sub_self, zero_mul, zero_mul, add_zero,
      add_zero] at h1
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)) h1

/-- An action for an equal pairing is an action, of a matrix with the same coefficients. -/
theorem exists_action_of_pairing_eq {η η' : LinearMap.BilinForm ℂ V} (e : η' = η)
    (hη : η.Nondegenerate) (hη' : η'.Nondegenerate) (one : V) {ω Θ Ω : M.ClassFamily V}
    {R : RMatrix η'} (hΘ : M.IsTranslation (R.translationCoeff one) ω Θ)
    (hΩ : M.IsRMatrixAction hη' R Θ Ω) :
    ∃ S : RMatrix η, S.invCoeff = R.invCoeff ∧ M.IsTranslation (S.translationCoeff one) ω Θ ∧
      M.IsRMatrixAction hη S Θ Ω := by
  subst e
  exact ⟨R, rfl, hΘ, hΩ⟩

/-- **A homogeneous semisimple theory is fixed by its product**: two theories on Deligne–Mumford
data with the same pairing, unit, classes on `M(0, 3)` and data of homogeneity, of which one is
semisimple, are equal. -/
theorem omega_eq_of_omega_zero_three_eq (hM : M.IsDeligneMumford) (hp : F'.pairing = F.pairing)
    (hu : F'.unit = F.unit) (hd : F.IsHomogeneous μ δ r) (hd' : F'.IsHomogeneous μ δ r)
    (hs : F.IsSemisimple) (h3 : F.omega 0 3 = F'.omega 0 3) (g n : ℕ) (h : 2 < 2 * g + n) :
    F.omega g n = F'.omega g n := by
  have H := intersectionFacts_of_isDeligneMumford hM
  have hfree := hasFreeClasses_of_gluingCalculus (fun _ => forgetFacts_of_isDeligneMumford)
    (fun _ => gluingBaseChange_of_isDeligneMumford) (fun _ => gluingCalculus_of_isDeligneMumford)
    M hM
  have hrec := (exists_rMatrix_of_gluingCalculus (fun _ => forgetFacts_of_isDeligneMumford)
    (fun _ => gluingBaseChange_of_isDeligneMumford)
    fun _ => gluingCalculus_of_isDeligneMumford).2 M hM V
  obtain ⟨f⟩ := exists_frame H.pathConnectedSpace_zero_three hs
  obtain ⟨R, Θ, hΘ, hΩ⟩ := hrec F hs
  obtain ⟨R', Θ', hΘ', hΩ'⟩ := hrec F' (isSemisimple_of_omega_zero_three_eq hs hp h3)
  have hmul : ∀ u w, F'.mul u w = F.mul u w := fun u w =>
    (LinearMap.BilinForm.toDual F.pairing F.pairing_nondegenerate).injective <|
      LinearMap.ext fun x => by
        rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def, F.pairing_mul_eq, ← hp,
          F'.pairing_mul_eq, threePoint_eq_of_omega_eq h3]
  have hS := invCoeff_recursion hΘ hΩ hM hfree f hd
  have hS' := invCoeff_recursion hΘ' hΩ' hM hfree (Frame.transfer f hp hu h3) hd'
  simp only [hmul] at hS'
  rw [hu] at hΘ'
  obtain ⟨R'', hR, hΘ', hΩ'⟩ := exists_action_of_pairing_eq hp F.pairing_nondegenerate
    F'.pairing_nondegenerate F.unit (FurtherNotions.GiventalAction.isTranslation_congr (fun g n hs' =>
      congrArg DFunLike.coe (degreeZero_omega_eq H hs hp hu h3 g n hs')) (fun _ _ _ => rfl) hΘ') hΩ'
  obtain rfl : R = R'' := rMatrix_ext_invCoeff fun k => by
    rw [hR]
    exact eq_of_recursion f (invCoeff_zero R) (invCoeff_zero R') hS hS' k
  exact DFunLike.coe_injective
    (H.action_unique hΩ hΩ' (fun _ _ => H.translation_unique hΘ hΘ') h)

end FurtherTheory.CohFT
