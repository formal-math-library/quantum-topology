/-
Eigenvectors of the elements of a line in the three-dimensional simple Lie algebra.
-/
import Canon.Lemmas.LinearAlgebra.CharpolyDual
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Scaling of eigenvectors

Let `Y`, `E`, `F` be endomorphisms of a vector space `V` with `[Y, E] = 2 E` and `[Y, F] = -2 F`,
and let the eigenvectors of `Y` with integral eigenvalues span `V`.  For `t ≠ 0` an operator that
is diagonal like `Y` conjugates `E + F` to a multiple of `E + t² F`.  So a linear form on `V` that
is an eigenvector of `E + t² F` for a simple eigenvalue comes from one for `E + F`.

## Main results

* `FurtherTheory.GinzburgKazhdan.apply_symm_eq_of_eigenforms`: the values of such linear forms on
  the vectors that represent them.
-/

open Module

namespace FurtherTheory.GinzburgKazhdan

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Two eigenvectors for a simple root of the characteristic polynomial are proportional. -/
theorem exists_smul_eq_of_rootMultiplicity_le_one {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {B : Module.End K W} {a : K} (h : B.charpoly.rootMultiplicity a ≤ 1)
    {q q' : W} (hq : B q = a • q) (hq' : B q' = a • q') (hq0 : q ≠ 0) : ∃ c : K, c • q = q' := by
  have h1 : finrank K (End.eigenspace B a) ≤ 1 := (LinearMap.finrank_eigenspace_le B a).trans h
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (h1.antisymm (Submodule.one_le_finrank_iff.2
    fun h ↦ hq0 ((Submodule.eq_bot_iff _).1 h q (End.mem_eigenspace_iff.2 hq))))
    (x := ⟨q, End.mem_eigenspace_iff.2 hq⟩) (fun h ↦ hq0 (congrArg Subtype.val h))
    ⟨q', End.mem_eigenspace_iff.2 hq'⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- There is an endomorphism with given eigenvalues on independent subspaces that span. -/
theorem exists_forall_mem_apply_eq_smul {ι : Type*} {A : ι → Submodule K V} (hA : iSupIndep A)
    (htop : ⨆ i, A i = ⊤) (a : ι → K) : ∃ D : V →ₗ[K] V, ∀ i, ∀ v ∈ A i, D v = a i • v := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap A)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hA htop)
  refine ⟨DirectSum.toModule K ι V (fun i ↦ a i • (A i).subtype) ∘ₗ e.symm, fun i v hv ↦ ?_⟩
  have h : e.symm v = DirectSum.lof K ι (fun i ↦ A i) i ⟨v, hv⟩ :=
    e.symm_apply_eq.2 (DirectSum.coeLinearMap_lof A i ⟨v, hv⟩).symm
  simp [h]

/-- Linear maps that agree on the eigenvectors with integral eigenvalues are equal if these span. -/
theorem ext_of_iSup_eigenspace_eq_top {W : Type*} [AddCommGroup W] [Module K W] {Y : Module.End K V}
    (htop : ⨆ n : ℤ, End.eigenspace Y (n : K) = ⊤) {g g' : V →ₗ[K] W}
    (h : ∀ n : ℤ, ∀ v, Y v = (n : K) • v → g v = g' v) : g = g' := by
  have hle : ⨆ n : ℤ, End.eigenspace Y (n : K) ≤ LinearMap.eqLocus g g' :=
    iSup_le fun n v hv ↦ h n v (End.mem_eigenspace_iff.1 hv)
  exact LinearMap.ext fun v ↦ hle (htop ▸ Submodule.mem_top)

/-- **Scaling of eigenvectors.**  The linear forms `q` and `q'` are eigenvectors of `E + F` and of
`E + t² F` with the value `1` at an eigenvector of `Y`, and `c` is a form on `V` for which `-Y` is
the adjoint of `Y`. -/
theorem apply_symm_eq_of_eigenforms [CharZero K] [FiniteDimensional K V] {E Y F : Module.End K V}
    (hE : ∀ v, Y (E v) = E (Y v) + (2 : K) • E v) (hF : ∀ v, Y (F v) = F (Y v) - (2 : K) • F v)
    (htop : ⨆ n : ℤ, End.eigenspace Y (n : K) = ⊤) {c : V ≃ₗ[K] Dual K V}
    (hc : ∀ u v, c (Y u) v = -c u (Y v)) {m : ℤ} {x : V} (hx : Y x = (m : K) • x)
    (hm : (E + F).charpoly.rootMultiplicity (m : K) ≤ 1) {q q' : Dual K V}
    (hq : ∀ u, q ((E + F) u) = m * q u) (hqx : q x = 1) {t r : K} (hr : r ^ 2 * t = 1)
    (hq' : ∀ u, q' ((E + t ^ 2 • F) u) = t * m * q' u) (hqx' : q' x = 1) :
    q' (c.symm q') = t ^ (-m) * q (c.symm q) := by
  have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hr
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at hr
  obtain ⟨D, hD⟩ := exists_forall_mem_apply_eq_smul
    ((End.eigenspaces_iSupIndep Y).comp (Int.cast_injective (α := K))) htop fun n : ℤ ↦ r ^ n
  replace hD {n : ℤ} {v : V} (hv : Y v = (n : K) • v) : D v = r ^ n • v :=
    hD n v (End.mem_eigenspace_iff.2 hv)
  have hr2 : r ^ (2 : ℤ) = t⁻¹ := by rw [zpow_ofNat]; exact eq_inv_of_mul_eq_one_left hr
  have hDE : ∀ v, D (E v) = t⁻¹ • E (D v) := LinearMap.congr_fun <|
    ext_of_iSup_eigenspace_eq_top htop (g := D ∘ₗ E) (g' := t⁻¹ • E ∘ₗ D) fun n v hv ↦ by
      have h : Y (E v) = ((n + 2 : ℤ) : K) • E v := by
        rw [hE, hv, map_smul, ← add_smul]; push_cast; rfl
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hD hv, hD h, map_smul, smul_smul]
      rw [zpow_add₀ hr0, hr2, mul_comm]
  have hDF : ∀ v, D (F v) = t • F (D v) := LinearMap.congr_fun <|
    ext_of_iSup_eigenspace_eq_top htop (g := D ∘ₗ F) (g' := t • F ∘ₗ D) fun n v hv ↦ by
      have h : Y (F v) = ((n - 2 : ℤ) : K) • F v := by
        rw [hF, hv, map_smul, ← sub_smul]; push_cast; rfl
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hD hv, hD h, map_smul, smul_smul]
      rw [zpow_sub₀ hr0, hr2, div_inv_eq_mul, mul_comm]
  have hDc (u v : V) : c (D u) (D v) = c u v := by
    refine LinearMap.congr_fun (LinearMap.congr_fun (ext_of_iSup_eigenspace_eq_top htop
      (g := D.dualMap ∘ₗ c.toLinearMap ∘ₗ D) (g' := c.toLinearMap) fun i u hu ↦
        ext_of_iSup_eigenspace_eq_top htop fun j v hv ↦ ?_) u) v
    have h := hc u v
    rw [hu, hv, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
    have h1 : ((i + j : ℤ) : K) * c u v = 0 := by push_cast; linear_combination h
    change c (D u) (D v) = c u v
    rw [hD hu, hD hv, map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← zpow_add₀ hr0,
      add_comm]
    rcases mul_eq_zero.1 h1 with h1 | h1
    · rw [Int.cast_eq_zero.1 h1, zpow_zero, one_smul]
    · rw [h1, smul_zero]
  -- the eigenvectors
  have hDq (u : V) : q' (D ((E + F) u)) = m * q' (D u) := by
    have h := hq' (D u)
    rw [LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul, smul_eq_mul] at h
    rw [LinearMap.add_apply, map_add, map_add, hDE, hDF, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    field_simp
    linear_combination h
  obtain ⟨κ, hκ⟩ := exists_smul_eq_of_rootMultiplicity_le_one (W := Dual K V)
    (B := (E + F).dualMap) (by rwa [LinearMap.charpoly_dualMap]) (q := q) (q' := q' ∘ₗ D)
    (LinearMap.ext hq) (LinearMap.ext hDq) fun h ↦ by simp [h] at hqx
  have hκx : κ = r ^ m := by
    have h := LinearMap.congr_fun hκ x
    rwa [LinearMap.smul_apply, hqx, smul_eq_mul, mul_one, LinearMap.comp_apply, hD hx, map_smul,
      hqx', smul_eq_mul, mul_one] at h
  have hsymm : κ • D (c.symm q) = c.symm q' := by
    refine (c.symm_apply_eq.2 (ext_of_iSup_eigenspace_eq_top htop fun n v hv ↦ ?_)).symm
    have h := LinearMap.congr_fun hκ (r ^ (-n) • v)
    have h1 : D (r ^ (-n) • v) = v := by
      rw [map_smul, hD hv, smul_smul, ← zpow_add₀ hr0, neg_add_cancel, zpow_zero, one_smul]
    rw [LinearMap.comp_apply, h1] at h
    nth_rw 2 [← h1]
    rw [← h, c.map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hDc, c.apply_symm_apply]
  rw [← hsymm, map_smul, smul_eq_mul, ← LinearMap.comp_apply, ← hκ, LinearMap.smul_apply,
    smul_eq_mul, ← mul_assoc, hκx, ← zpow_add₀ hr0, ← two_mul, zpow_mul, hr2, inv_zpow']

end FurtherTheory.GinzburgKazhdan
