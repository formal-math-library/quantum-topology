/-
Relations between the raising operators on the simple module of an arbitrary highest weight.
-/
import Canon.Lemmas.YangianWord.Transpose

/-!
# Relations between raising operators for every highest weight

The simple quotient of the free lowering module carries a bilinear form for which the raising
operators are the transposes of the lowering ones.  The form has no kernel, so that the relations
between the lowering operators hold, reversed, between the raising operators.  The module need not
be finite-dimensional.

## Main results

* `Published2.Links.Yangian.exists_form`: the form.
* `Published2.Links.Yangian.qraise_quadratic`, `Published2.Links.Yangian.qraise_serre`: the
  relations.
-/

open YangianWord

namespace Published2.Links.Yangian

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] (B : ι → ι → K) (δ : ι → ℕ → K)

/-- **A form on the simple module.**  It has no kernel on the right, and raising is the transpose of
lowering. -/
theorem exists_form : ∃ Φ : Irreducible B δ →ₗ[K] Module.Dual K (Irreducible B δ),
    (∀ v, (∀ u, Φ u v = 0) → v = 0) ∧
      ∀ j s, IsTranspose B δ Φ (qlower B δ j s) (qraise B δ j s) := by
  set φ := emptyComponent B δ
  set Ψ := lift (fun i r => (qraise B δ i r).dualMap) φ
  have hlower : ∀ a y, Ψ (lower a y) = (qraise B δ a.1 a.2).dualMap (Ψ y) :=
    lift_lower (fun i r => (qraise B δ i r).dualMap) φ
  have hraise : ∀ i r y, Ψ (raise B δ i r y) = (qlower B δ i r).dualMap (Ψ y) := by
    refine lift_raise (isTriangular_irreducible B δ).dualMap (fun i r => LinearMap.ext fun x => ?_)
      fun i r => LinearMap.ext fun x => ?_ <;> obtain ⟨y, rfl⟩ := mk_surjective B δ x
    · simpa [φ] using lowerPoly_apply_nil i (Polynomial.X ^ r) y
    · simp [φ, cartan_apply_nil]
  have hvalue : ∀ w y, Ψ (Finsupp.single w 1) (mk B δ y) = value B δ w y := fun w => by
    induction w with
    | nil => exact fun y => by simp [Ψ, φ]
    | cons a w ih =>
      intro y
      rw [← lower_single, hlower, LinearMap.dualMap_apply, qraise_mk, ih, value_cons]
  have hnil : ∀ y, Ψ y (mk B δ (Finsupp.single [] 1)) = y [] := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, Finsupp.add_apply]
    | single w c =>
      rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, hvalue]
      cases w <;> simp
  have hker : radical B δ ≤ LinearMap.ker Ψ := fun y hy => by
    refine LinearMap.mem_ker.2 (LinearMap.ext fun x => ?_)
    obtain ⟨z, rfl⟩ := mk_surjective B δ x
    rw [LinearMap.zero_apply]
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single w c =>
      rw [← Finsupp.smul_single_one, map_smul, map_smul]
      refine smul_eq_zero_of_right c ?_
      induction w generalizing y with
      | nil => exact (hnil y).trans ((mem_radical B δ).1 hy [])
      | cons a w ih =>
        rw [← lower_single, ← qlower_mk, ← LinearMap.dualMap_apply, ← hraise]
        exact ih _ (raise_mem_radical B δ a.1 a.2 hy)
  refine ⟨(radical B δ).liftQ Ψ hker, fun v hv => ?_, fun j s x => ?_⟩
  · obtain ⟨y, rfl⟩ := mk_surjective B δ v
    exact (mk_eq_zero B δ).2 ((mem_radical B δ).2 fun w => (hvalue w y).symm.trans (hv (mk B δ _)))
  · obtain ⟨y, rfl⟩ := mk_surjective B δ x
    exact hlower (j, s) y

variable {B δ} in
/-- An operator vanishes if its transpose does. -/
theorem eq_zero_of_isTranspose {Φ : Irreducible B δ →ₗ[K] Module.Dual K (Irreducible B δ)}
    (hΦ : ∀ v, (∀ u, Φ u v = 0) → v = 0) {Y : Module.End K (Irreducible B δ)}
    (h : IsTranspose B δ Φ 0 Y) : Y = 0 :=
  LinearMap.ext fun v => hΦ _ fun u => by simpa using (LinearMap.congr_fun (h u) v).symm

/-- **The quadratic relation of raising operators**, for every highest weight. -/
theorem qraise_quadratic (hB : ∀ i j, B i j = B j i) (i j : ι) (r s : ℕ) :
    qraise B δ i (r + 1) * qraise B δ j s - qraise B δ j s * qraise B δ i (r + 1)
        - (qraise B δ i r * qraise B δ j (s + 1) - qraise B δ j (s + 1) * qraise B δ i r)
      = B i j • (qraise B δ i r * qraise B δ j s + qraise B δ j s * qraise B δ i r) := by
  obtain ⟨Φ, hΦ, h⟩ := exists_form B δ
  have h1 := ((((h i (r + 1)).mul (h j s)).sub ((h j s).mul (h i (r + 1)))).sub
    (((h i r).mul (h j (s + 1))).sub ((h j (s + 1)).mul (h i r)))).sub
    ((((h i r).mul (h j s)).add ((h j s).mul (h i r))).smul (-B i j))
  rw [qlower_quadratic B δ hB, sub_self] at h1
  linear_combination (norm := module) -eq_zero_of_isTranspose hΦ h1

/-- **The Serre relation of raising operators**, for every highest weight. -/
theorem qraise_serre [CharZero K] (hB : ∀ i j, B i j = B j i) (i j : ι) (hd : B i i ≠ 0) {M : ℕ}
    (hM : 0 < M) (hij : ((M : K) - 1) * B i i + 2 * B i j = 0) (r : ℕ → ℕ) (t : ℕ) :
    serreSum (fun a => qraise B δ i (r a)) (qraise B δ j t) M (Finset.range M) = 0 := by
  obtain ⟨Φ, hΦ, h⟩ := exists_form B δ
  have h1 := IsTranspose.serreSum (fun a => h i (r a)) (h j t) M (Finset.range M)
  rw [qlower_serre B δ hB i j hd hM hij] at h1
  exact (smul_eq_zero.1 (eq_zero_of_isTranspose hΦ h1)).resolve_left (pow_ne_zero _ (by simp))

end Published2.Links.Yangian
