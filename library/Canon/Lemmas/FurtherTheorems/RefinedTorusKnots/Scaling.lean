/-
The automorphisms of the double affine Hecke algebra on its spherical algebra and on scalings.
-/
import Canon.Lemmas.DAHA.TypeA.SigmaWord
import Canon.Lemmas.DAHA.TypeA.TauKernel
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.Symmetrizer

/-!
# Words, scalings and the spherical algebra

The automorphism `σ³` carries a symmetric polynomial in the `X` to the same one in the `Y`, and the
words in `τ₊`, `τ₋` fix the unit of the spherical algebra.  So does the map that multiplies every
`Y_j` by a scalar.

## Main results

* `FurtherTheorems.RefinedTorusKnots.tauWord_yLaurent`: the images of `f(Y)`.
* `FurtherTheorems.RefinedTorusKnots.tauWord_unit`, `FurtherTheorems.RefinedTorusKnots.scaleHom_unit`: the
  unit of the spherical algebra is fixed.
* `FurtherTheorems.RefinedTorusKnots.forall_eq_smul_iff`: the map that multiplies the `Y_j`.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheorems.RefinedTorusKnots

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

/-- `f(Y)` is the image of `f(X)` under the inverse of `σ`, for symmetric `f`. -/
theorem yLaurent_eq_tauWord {f : Laurent K n} (hf : f ∈ symmetricLaurent K n) :
    (yLaurent f : ScaledAlgebra n (r ^ 2) 1 v) =
      tauWord n r v (sigmaWord * (sigmaWord * sigmaWord)) (ofLaurent f) := by
  rw [map_mul, AlgEquiv.mul_apply, tauWord_eq_scalarTauWord,
    scalarTauWord_sigma_sq_ofLaurent (by rw [mul_one, sq]) (mem_symmetricLaurent.1 hf),
    scalarTauWord_sigma_ofLaurent (by rw [mul_one, sq]), invertVars_invertVars]

/-- The image of `f(Y)` is that of `f(X)` under a word whose first column is the second one. -/
theorem tauWord_yLaurent {f : Laurent K n} (hf : f ∈ symmetricLaurent K n)
    {g w : FreeGroup (Fin 2)} (h0 : (modularImage w).1 0 0 = (modularImage g).1 0 1)
    (h1 : (modularImage w).1 1 0 = (modularImage g).1 1 1) :
    tauWord n r v g (yLaurent f) = tauWord n r v w (ofLaurent f) := by
  rw [yLaurent_eq_tauWord hf, ← AlgEquiv.mul_apply, ← map_mul, tauWord_eq_scalarTauWord]
  have hσ : (modularImage (sigmaWord * (sigmaWord * sigmaWord)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![0, -1; 1, 0] := by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [modularImage, sigmaWord, coe_upperLetter, coe_lowerLetter, Matrix.mul_apply,
        Matrix.adjugate_fin_two, Fin.sum_univ_two]
  refine scalarTauWord_ofLaurent_eq (by rw [mul_one, sq]) (mem_symmetricLaurent.1 hf) ?_ ?_
  · rw [h0, map_mul, Matrix.SpecialLinearGroup.coe_mul, hσ]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [h1, map_mul, Matrix.SpecialLinearGroup.coe_mul, hσ]
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### The unit of the spherical algebra -/

/-- Elements that commute with the `T_i` take the unit into the spherical algebra. -/
theorem mul_mem_sphericalAlgebra {H e : DAHA.TypeA.Algebra n (r ^ 2) v}
    (hH : H ∈ finiteHeckeCentralizer n r v) (he : e ∈ sphericalAlgebra n r v) :
    H * e ∈ sphericalAlgebra n r v := fun i => by
  have h := (mem_finiteHeckeCentralizer.1 hH i i.2).eq
  exact ⟨by rw [← mul_assoc, ← h, mul_assoc, (he i).1, mul_smul_comm],
    by rw [mul_assoc, (he i).2, mul_smul_comm]⟩

/-- The words keep the spherical algebra. -/
theorem tauWord_mem_sphericalAlgebra (g : FreeGroup (Fin 2)) {H : DAHA.TypeA.Algebra n (r ^ 2) v}
    (hH : H ∈ sphericalAlgebra n r v) : tauWord n r v g H ∈ sphericalAlgebra n r v := fun i => by
  have h := scalarTauWord_tUnit (n := n) (q := r ^ 2) (e := 1) (v := v) (c := r) g i
  rw [tauWord_eq_scalarTauWord]
  constructor
  · nth_rw 1 [← h]
    rw [← map_mul, (hH i).1, map_smul]
  · nth_rw 1 [← h]
    rw [← map_mul, (hH i).2, map_smul]

/-- The words fix the unit of the spherical algebra. -/
theorem tauWord_unit (g : FreeGroup (Fin 2)) {e : DAHA.TypeA.Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z) :
    tauWord n r v g e = e := by
  have h := congrArg (tauWord n r v g) (he.2 _ (tauWord_mem_sphericalAlgebra g⁻¹ he.1)).1
  rw [map_mul, ← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgEquiv.one_apply] at h
  exact ((he.2 _ (tauWord_mem_sphericalAlgebra g he.1)).2).symm.trans h

/-- For symmetric `f` the element `e f(Y) e` of the spherical algebra is `f(Y) e`. -/
theorem unit_mul_yLaurent_mul {f : Laurent K n} (hf : f ∈ symmetricLaurent K n)
    {e : DAHA.TypeA.Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z) :
    e * yLaurent f * e = yLaurent f * e := by
  rw [mul_assoc]
  refine (he.2 _ (mul_mem_sphericalAlgebra ?_ he.1)).1
  rw [yLaurent_eq_tauWord hf]
  exact tauWord_mem_finiteHeckeCentralizer _ (ofLaurent_mem_finiteHeckeCentralizer hf)

/-! ### The factor of the `Y_j` -/

/-- A scaling of `π` fixes the `T_i` and the `X_j` and multiplies the `Y_j`. -/
theorem scaleHom_units (c : Kˣ) (j : ℕ) :
    let A := ScaledAlgebra n (r ^ 2) 1 v
    let θ : Aˣ →* Aˣ := Units.map ((scaleHom 1 c : A →ₐ[K] A) : A →* A)
    θ (tUnit j) = tUnit j ∧ θ (x j) = x j ∧ θ (y j) = scalar A c * y j := by
  intro A θ
  obtain ⟨hx, -, ht⟩ := scaleHom_apply (n := n) (q := r ^ 2) (e := 1) (v := v) 1 c
  refine ⟨ht j, ?_, ?_⟩
  · rw [x, Words.map_lift, hx, scalar, map_one, one_mul]
    exact congrArg (fun g => Words.lift g xUnit j) (funext ht)
  · induction j with
    | zero => exact scaleHom_y_zero 1 c
    | succ j ih =>
      rw [y, map_mul, map_mul, map_inv, ht, ih, ← mul_assoc, ← (scalar_central c _).eq, mul_assoc,
        mul_assoc, mul_assoc]

/-- The scaling of the `Y_j` is determined by its values. -/
theorem forall_eq_smul_iff {c : Kˣ}
    {θ : ScaledAlgebra n (r ^ 2) 1 v →ₐ[K] ScaledAlgebra n (r ^ 2) 1 v} :
    (∀ j, θ (tUnit j).val = (tUnit j).val ∧ θ (x j).val = (x j).val ∧
      θ (y j).val = c.val • (y j).val) ↔ θ = scaleHom 1 c := by
  constructor
  · intro hθ
    set u := Units.map (θ : ScaledAlgebra n (r ^ 2) 1 v →* ScaledAlgebra n (r ^ 2) 1 v) with hu
    have ht : ∀ j, u (tUnit j) = tUnit j := fun j => Units.ext (hθ j).1
    have hy : u (y 0) = scalar _ c * y 0 := Units.ext ((hθ 0).2.2.trans (Algebra.smul_def _ _))
    obtain ⟨hx, hp, ht'⟩ := scaleHom_apply (n := n) (q := r ^ 2) (e := 1) (v := v) 1 c
    refine hom_ext_units ?_ ?_ fun i => (ht i).trans (ht' i).symm
    · rw [hx, scalar, map_one, one_mul]
      have h := (hθ 0).2.1
      rw [x, Words.lift_zero] at h
      exact Units.ext h
    · rw [y, map_mul, Words.map_down, ← mul_assoc,
        show u ∘ tUnit = tUnit from funext ht] at hy
      exact (mul_right_cancel hy).trans hp.symm
  · rintro rfl j
    obtain ⟨ht, hx, hy⟩ := scaleHom_units (n := n) (r := r) (v := v) c j
    exact ⟨congrArg Units.val ht, congrArg Units.val hx,
      (congrArg Units.val hy).trans (Algebra.smul_def _ _).symm⟩

/-- The scaling of the `Y_j` keeps the spherical algebra. -/
theorem scaleHom_mem_sphericalAlgebra (c : Kˣ) {H : DAHA.TypeA.Algebra n (r ^ 2) v}
    (hH : H ∈ sphericalAlgebra n r v) : scaleHom 1 c H ∈ sphericalAlgebra n r v := fun i => by
  have ht := ((forall_eq_smul_iff (n := n) (r := r) (v := v) (c := c)).2 rfl i).1
  constructor
  · nth_rw 1 [← ht]
    rw [← map_mul, (hH i).1, map_smul]
  · nth_rw 1 [← ht]
    rw [← map_mul, (hH i).2, map_smul]

/-- The scaling of the `Y_j` fixes the unit of the spherical algebra. -/
theorem scaleHom_unit {e : DAHA.TypeA.Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z)
    (c : Kˣ) : scaleHom 1 c e = e := by
  have hinv : (scaleHom 1 c).comp (scaleHom 1 c⁻¹) =
      AlgHom.id K (DAHA.TypeA.Algebra n (r ^ 2) v) := by
    obtain ⟨hx, hp, ht⟩ := scaleHom_apply (n := n) (q := r ^ 2) (e := 1) (v := v) 1 c
    obtain ⟨hx', hp', ht'⟩ := scaleHom_apply (n := n) (q := r ^ 2) (e := 1) (v := v) 1 c⁻¹
    refine hom_ext_units ?_ ?_ fun i => ?_ <;> rw [map_comp]
    · rw [hx', map_mul, map_scalar, hx, scalar, map_one, one_mul, one_mul]
      rfl
    · rw [hp', map_mul, map_scalar, hp, ← mul_assoc, ← scalar_mul, inv_mul_cancel, scalar, map_one,
        one_mul]
      rfl
    · rw [ht', ht]
      rfl
  have h := congrArg (scaleHom 1 c) (he.2 _ (scaleHom_mem_sphericalAlgebra c⁻¹ he.1)).1
  rw [map_mul, ← AlgHom.comp_apply, hinv] at h
  exact (he.2 _ (scaleHom_mem_sphericalAlgebra c he.1)).2.symm.trans h

/-- Scaling the variables multiplies each of them. -/
theorem degreeScaleHom_mon_eps (a : Kˣ) (j : Fin (n + 1)) :
    degreeScaleHom a (mon (eps j) : Laurent K n) = a.val • mon (eps j) := by
  simp [degreeScaleHom, mon, eps, AddMonoidAlgebra.smul_single]

/-- Scaling the variables multiplies a homogeneous polynomial by a scalar. -/
theorem degreeScaleHom_eq_smul {f : Laurent K n} {d : ℤ} (hd : f ∈ degreePart K n d) (a : Kˣ) :
    degreeScaleHom a f = (a ^ d).val • f := by
  induction hd using Submodule.span_induction with
  | mem f h =>
    obtain ⟨b, rfl, rfl⟩ := h
    simp [degreeScaleHom, mon, AddMonoidAlgebra.smul_single]
  | zero => simp
  | add f g _ _ hf hg => rw [map_add, hf, hg, smul_add]
  | smul c f _ hf => rw [map_smul, hf, smul_comm]

/-- The scalings on polynomials in the `X_j`. -/
theorem scaleHom_ofLaurent (a b : Kˣ) (f : Laurent K n) :
    scaleHom a b (ofLaurent f : DAHA.TypeA.Algebra n (r ^ 2) v) =
      ofLaurent (degreeScaleHom a f) := by
  have h : (scaleHom a b).comp (ofLaurent : Laurent K n →ₐ[K] DAHA.TypeA.Algebra n (r ^ 2) v) =
      ofLaurent.comp (degreeScaleHom a) := laurent_algHom_ext fun j => by
    obtain ⟨hx, -, ht⟩ := scaleHom_apply (n := n) (q := r ^ 2) (e := 1) (v := v) a b
    rw [AlgHom.comp_apply, AlgHom.comp_apply, degreeScaleHom_mon_eps, map_smul, ofLaurent,
      ofLaurent_mon_eps, Algebra.smul_def]
    have h' : Units.map ((scaleHom a b : ScaledAlgebra n (r ^ 2) 1 v →ₐ[K] _) :
        ScaledAlgebra n (r ^ 2) 1 v →* ScaledAlgebra n (r ^ 2) 1 v) (x j) = scalar _ a * x j := by
      rw [x, Words.map_lift, hx, ← Words.lift_central_mul (scalar_central a)]
      exact congrArg (fun t => Words.lift t _ j) (funext ht)
    exact congrArg Units.val h'
  exact AlgHom.congr_fun h f

/-- The scaling of the `Y_j` fixes polynomials in the `X_j`. -/
theorem scaleHom_one_ofLaurent (b : Kˣ) (f : Laurent K n) :
    scaleHom 1 b (ofLaurent f : DAHA.TypeA.Algebra n (r ^ 2) v) = ofLaurent f := by
  have h1 : degreeScaleHom (1 : Kˣ) = AlgHom.id K (Laurent K n) := laurent_algHom_ext fun j => by
    rw [degreeScaleHom_mon_eps, Units.val_one, one_smul, AlgHom.id_apply]
  rw [scaleHom_ofLaurent, h1, AlgHom.id_apply]

/-- The element of the unknot that a symmetric polynomial `f` gives takes `1` to `f`. -/
theorem polynomialRep_unknot_apply_one {f : Laurent K n} (hf : f ∈ symmetricLaurent K n)
    {e : DAHA.TypeA.Algebra n (r ^ 2) v}
    (he : e ∈ sphericalAlgebra n r v ∧ ∀ z ∈ sphericalAlgebra n r v, e * z = z ∧ z * e = z)
    (h1 : polynomialRep n (r ^ 2) v e 1 = 1) {g : FreeGroup (Fin 2)}
    (hg : (modularImage g).1 0 1 = 1 ∧ (modularImage g).1 1 1 = 0) (b : Kˣ) :
    polynomialRep n (r ^ 2) v (scaleHom 1 b (tauWord n r v g (e * yLaurent f * e))) 1 = f := by
  have hw : tauWord n r v g (yLaurent f) = ofLaurent f := by
    rw [tauWord_yLaurent hf (w := 1) (by simp [hg.1]) (by simp [hg.2]), map_one, AlgEquiv.one_apply]
  rw [unit_mul_yLaurent_mul hf he, map_mul, tauWord_unit _ he, hw, map_mul, scaleHom_one_ofLaurent,
    scaleHom_unit he, map_mul, Module.End.mul_apply, h1, polynomialRep_ofLaurent, mul_one]

end FurtherTheorems.RefinedTorusKnots

end
