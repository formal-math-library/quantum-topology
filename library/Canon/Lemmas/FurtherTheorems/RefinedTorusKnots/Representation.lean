/-
The representation of SL(2, ℤ) on the space of the torus.
-/
import Canon.Lemmas.FurtherTheorems.RefinedTorusKnots.ModularAction
import Mathlib.Algebra.Central.End
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# The representation of `SL(2, ℤ)` on the space of the torus

Conjugation by the matrices `S` and `T` of refined Chern–Simons theory is an action of `SL(2, ℤ)`.
So `S⁴`, `(S T)³` and the commutator of `S²` and `T` are scalars.  The last is `1`, and multiples of
`S` and `T` satisfy the relations of `SL(2, ℤ)`.

## Main results

* `FurtherTheorems.RefinedTorusKnots.exists_modular_hom`: the presentation of `SL(2, ℤ)`.
* `FurtherTheorems.RefinedTorusKnots.exists_representation`: projective representations lift.
* `FurtherTheorems.RefinedTorusKnots.exists_torus_representation`: the representation.
-/

noncomputable section

open DAHA.TypeA Matrix

namespace FurtherTheorems.RefinedTorusKnots

/-- The word in which the second letter is inverted. -/
def invertSecond : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  FreeGroup.lift ![FreeGroup.of 0, (FreeGroup.of 1)⁻¹]

/-- A word in two elements, with the second letter inverted. -/
theorem lift_invertSecond {G : Type*} [Group G] (a b : G) (w : FreeGroup (Fin 2)) :
    FreeGroup.lift ![a, b] (invertSecond w) = FreeGroup.lift ![a, b⁻¹] w := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift ![a, b]).comp invertSecond) _
    fun i => ?_) w
  fin_cases i <;> simp [invertSecond]

/-- The matrix of a word in `σ` and `τ₋`, and that of the same word in `σ` and `τ₊⁻¹`. -/
theorem lift_eq_conj_modularImage (w : FreeGroup (Fin 2)) :
    FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T⁻¹] w =
      ModularGroup.S * modularImage (FreeGroup.lift ![sigmaWord, FreeGroup.of 1] w) *
        ModularGroup.S⁻¹ := by
  refine DFunLike.congr_fun (FreeGroup.ext_hom _ ((MulAut.conj ModularGroup.S).toMonoidHom.comp
    (modularImage.comp (FreeGroup.lift ![sigmaWord, FreeGroup.of 1]))) fun i => ?_) w
  fin_cases i <;> simp [modularImage, sigmaWord] <;> ext a b <;>
    fin_cases a <;> fin_cases b <;>
    simp [coe_upperLetter, coe_lowerLetter, ModularGroup.coe_S, ModularGroup.coe_T,
      SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The upper triangular matrix `± U^k`. -/
theorem upperLetter_zpow_mul_eq_one {k j : ℤ}
    (h : upperLetter ^ k * (-1 : SpecialLinearGroup (Fin 2) ℤ) ^ j = 1) : k = 0 ∧ Even j := by
  have hk : ((upperLetter ^ k : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, k; 0, 1] := ModularGroup.coe_T_zpow k
  rcases Int.even_or_odd j with hj | hj
  · rw [hj.neg_one_zpow, mul_one] at h
    have h01 := congrFun (congrFun (congrArg Subtype.val h) 0) 1
    rw [hk] at h01
    exact ⟨by simpa using h01, hj⟩
  · rw [hj.neg_one_zpow] at h
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    rw [SpecialLinearGroup.coe_mul, hk] at h00
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- **The presentation of `SL(2, ℤ)`**: elements `s`, `t` of a group with `s⁴ = 1`, `(s t)³ = 1`
and `s² t = t s²` are the images of `S⁻¹` and `T` under a homomorphism. -/
theorem exists_modular_hom {G : Type*} [Group G] {s t : G} (h4 : s ^ 4 = 1)
    (h3 : (s * t) ^ 3 = 1) (hc : Commute (s ^ 2) t) :
    ∃ φ : SpecialLinearGroup (Fin 2) ℤ →* G, φ ModularGroup.S⁻¹ = s ∧ φ ModularGroup.T = t := by
  set F : FreeGroup (Fin 2) →* G := FreeGroup.lift ![t, t * s⁻¹ * t] with hF
  have hF0 : F (.of 0) = t := by simp [hF]
  have hF1 : F (.of 1) = t * s⁻¹ * t := by simp [hF]
  have hs : F (.of 0) * (F (.of 1))⁻¹ * F (.of 0) = s := by rw [hF0, hF1]; group
  have hb : F (.of 0) * (F (.of 1))⁻¹ * F (.of 0) =
      (F (.of 1))⁻¹ * F (.of 0) * (F (.of 1))⁻¹ := by
    have h1 : t * s * t = s⁻¹ * t⁻¹ * s⁻¹ := by
      calc t * s * t = s⁻¹ * (s * t * (s * t) * (s * t)) * (s * t)⁻¹ := by group
        _ = s⁻¹ * t⁻¹ * s⁻¹ := by rw [← pow_three', h3]; group
    have h2 : s * t⁻¹ * s = s⁻¹ * t⁻¹ * s⁻¹ := by
      calc s * t⁻¹ * s = s⁻¹ * (s ^ 2 * t⁻¹) * s := by group
        _ = s⁻¹ * t⁻¹ * s⁻¹ * s ^ 4 := by rw [hc.inv_right.eq]; group
        _ = _ := by rw [h4, mul_one]
    rw [hs, hF0, hF1]
    calc s = t⁻¹ * (t * s * t) * t⁻¹ := by group
      _ = t⁻¹ * (s * t⁻¹ * s) * t⁻¹ := by rw [h1, h2]
      _ = _ := by group
  set F' : FreeGroup (Fin 2) →* G × SpecialLinearGroup (Fin 2) ℤ := F.prod modularImage
  have hm : modularImage (.of 0) * (modularImage (.of 1))⁻¹ * modularImage (.of 0) =
      ModularGroup.S⁻¹ := by
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [modularImage, coe_upperLetter, coe_lowerLetter, Matrix.mul_apply, ModularGroup.coe_S,
        Matrix.adjugate_fin_two, Fin.sum_univ_two]
  have hb' : F' (.of 0) * (F' (.of 1))⁻¹ * F' (.of 0) =
      (F' (.of 1))⁻¹ * F' (.of 0) * (F' (.of 1))⁻¹ := by
    refine Prod.ext hb ?_
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [F', modularImage, coe_upperLetter, coe_lowerLetter, Matrix.mul_apply,
        Matrix.adjugate_fin_two, Fin.sum_univ_two]
  have hker : modularImage.ker ≤ F.ker := by
    intro w hw
    have hgen : F' w ∈ Subgroup.closure {F' (.of 0), F' (.of 1)} := by
      rw [← Set.image_pair, ← MonoidHom.map_closure]
      refine Subgroup.mem_map_of_mem F' ?_
      have h : Set.range (FreeGroup.of : Fin 2 → _) = {FreeGroup.of 0, FreeGroup.of 1} := by
        ext x
        simp [Fin.exists_fin_two, eq_comm]
      rw [← h, FreeGroup.closure_range_of]
      exact Subgroup.mem_top w
    have hz := mem_closure_of_column (π := MonoidHom.snd G _) hb' (by simp [F', modularImage])
      (by simp [F', modularImage]) hgen (by
        show (modularImage w).1 1 0 = 0
        rw [MonoidHom.mem_ker.1 hw]
        simp)
    obtain ⟨k, j, h⟩ : ∃ k j : ℤ, F' w = (t, upperLetter) ^ k * (s ^ 2, -1) ^ j := by
      have hS : F' (.of 0) * (F' (.of 1))⁻¹ * F' (.of 0) = (s, ModularGroup.S⁻¹) := Prod.ext hs hm
      have hS2 : (s, ModularGroup.S⁻¹) * (s, ModularGroup.S⁻¹) = (s ^ 2, -1) :=
        Prod.ext (pow_two s).symm (by
          ext i l
          fin_cases i <;> fin_cases l <;>
            simp [Matrix.mul_apply, ModularGroup.coe_S, Matrix.adjugate_fin_two, Fin.sum_univ_two])
      have h0 : F' (.of 0) = (t, upperLetter) := Prod.ext hF0 (by simp [F', modularImage])
      rw [hS, hS2, h0] at hz
      have hcomm : Commute (t, upperLetter) ((s ^ 2, -1) : G × SpecialLinearGroup (Fin 2) ℤ) :=
        Prod.ext hc.symm.eq (by simp)
      generalize F' w = y at hz
      induction hz using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]
      | one => exact ⟨0, 0, by simp⟩
      | mul x y _ _ hx hy =>
        obtain ⟨k, j, rfl⟩ := hx
        obtain ⟨k', j', rfl⟩ := hy
        refine ⟨k + k', j + j', ?_⟩
        rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc _ _ (_ ^ j'),
          ((hcomm.zpow_zpow k' j).eq).symm]
        simp only [mul_assoc]
      | inv x _ hx =>
        obtain ⟨k, j, rfl⟩ := hx
        exact ⟨-k, -j, by
          rw [_root_.mul_inv_rev, zpow_neg, zpow_neg, (hcomm.zpow_zpow k j).inv_inv.eq]⟩
    have h2 := congrArg Prod.snd h
    have h1 := congrArg Prod.fst h
    obtain ⟨rfl, i, rfl⟩ := upperLetter_zpow_mul_eq_one (h2.symm.trans (MonoidHom.mem_ker.1 hw))
    refine h1.trans ?_
    show t ^ (0 : ℤ) * (s ^ 2) ^ (i + i) = 1
    rw [zpow_zero, one_mul, zpow_add, ← (Commute.refl (s ^ 2)).mul_zpow, ← pow_add, h4, one_zpow]
  set φ := modularImage.liftOfSurjective modularImage_surjective ⟨F, hker⟩
  have hφ : ∀ w, φ (modularImage w) = F w :=
    modularImage.liftOfRightInverse_comp_apply _ _ ⟨F, hker⟩
  refine ⟨φ, ?_, ?_⟩
  · rw [← hm, ← hs, map_mul, map_mul, map_inv, hφ, hφ]
  · rw [← hF0, ← hφ]
    simp [modularImage]
    rfl

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An invertible map that commutes with all maps is a scalar. -/
theorem exists_eq_scalar {u : (Module.End K V)ˣ} (hu : conjEquiv (K := K) u = 1) :
    ∃ a : Kˣ, u = scalar (Module.End K V) a := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, Units.ext (Subsingleton.elim _ _)⟩
  have h : u.val ∈ Subalgebra.center K (Module.End K V) := Subalgebra.mem_center_iff.2 fun a => by
    have h := congrArg (· * u.val) (AlgEquiv.congr_fun hu a)
    simpa [conjEquiv_apply, mul_assoc] using h.symm
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at h
  obtain ⟨a, ha⟩ := h
  have h0 : a ≠ 0 := by
    rintro rfl
    exact u.ne_zero (ha.symm.trans (map_zero _))
  exact ⟨Units.mk0 a h0, Units.ext ha.symm⟩

/-- **Projective representations of `SL(2, ℤ)` lift** over an algebraically closed field: if
conjugation by `S` and `T` is an action, then multiples of `S` and `T` are a representation. -/
theorem exists_representation [IsAlgClosed K] {S T : (Module.End K V)ˣ}
    (h : ∀ w : FreeGroup (Fin 2), FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T] w = 1 →
      conjEquiv (K := K) (FreeGroup.lift ![S, T] w) = 1) :
    ∃ (ρ : Representation K (SpecialLinearGroup (Fin 2) ℤ) V) (c d : Kˣ),
      ρ ModularGroup.S⁻¹ = c.val • S.val ∧ ρ ModularGroup.T = d.val • T.val := by
  set z : Kˣ →* (Module.End K V)ˣ := Units.map (algebraMap K (Module.End K V)).toMonoidHom
  have hz : ∀ a g, Commute (z a) g := scalar_central
  have hw : ∀ w : FreeGroup (Fin 2), FreeGroup.lift ![ModularGroup.S⁻¹, ModularGroup.T] w = 1 →
      ∃ a, FreeGroup.lift ![S, T] w = z a := fun w hw => exists_eq_scalar (h w hw)
  obtain ⟨a, ha⟩ : ∃ a, S ^ 4 = z a := by
    have h1 := hw ((.of 0) ^ 4) (by
      ext i l
      fin_cases i <;> fin_cases l <;>
        simp [ModularGroup.coe_S, pow_succ, Matrix.adjugate_fin_two])
    rwa [map_pow, FreeGroup.lift_apply_of] at h1
  obtain ⟨b, hb⟩ : ∃ b, (S * T) ^ 3 = z b := by
    have h1 := hw ((.of 0 * .of 1) ^ 3) (by
      ext i l
      fin_cases i <;> fin_cases l <;>
        simp [ModularGroup.coe_S, ModularGroup.coe_T, pow_succ, Matrix.adjugate_fin_two])
    rwa [map_pow, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of] at h1
  obtain ⟨e, he⟩ : ∃ e, S ^ 2 * T * (S ^ 2)⁻¹ * T⁻¹ = z e := by
    have h1 := hw ((.of 0) ^ 2 * .of 1 * ((.of 0) ^ 2)⁻¹ * (.of 1)⁻¹) (by
      ext i l
      fin_cases i <;> fin_cases l <;>
        simp [ModularGroup.coe_S, ModularGroup.coe_T, pow_succ, Matrix.adjugate_fin_two])
    rwa [map_mul, map_mul, map_mul, map_inv, map_inv, map_pow, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of] at h1
  -- the third scalar is `1`
  have h1 : SemiconjBy (S ^ 2) T (z e * T) := by
    show S ^ 2 * T = z e * T * S ^ 2
    rw [← he]
    group
  have h2 : z e ^ 2 = 1 := by
    have h3 : SemiconjBy (S ^ 2 * S ^ 2) T (z e * (z e * T)) :=
      SemiconjBy.mul_left (SemiconjBy.mul_right (hz e (S ^ 2)).symm h1) h1
    rw [← pow_add, ha, SemiconjBy, (hz a _).eq] at h3
    have h4 := mul_right_cancel h3
    rwa [← mul_assoc, right_eq_mul, ← pow_two] at h4
  have h3 : z e ^ 3 = 1 := by
    have h4 : SemiconjBy (S ^ 2) (S * T) (z e * (S * T)) := by
      have h5 := SemiconjBy.mul_right ((Commute.refl S).pow_left 2) h1
      rwa [← mul_assoc, ← (hz e S).eq, mul_assoc] at h5
    have h5 := h4.pow_right 3
    rwa [(hz e (S * T)).mul_pow, hb, SemiconjBy, ← (hz b (S ^ 2)).eq, mul_assoc, right_eq_mul]
      at h5
  have he1 : z e = 1 := by
    rw [pow_succ, h2, one_mul] at h3
    exact h3
  rw [he1, one_mul] at h1
  have hroot : ∀ (a : Kˣ) {n : ℕ}, 0 < n → ∃ c : Kˣ, c ^ n = a := fun a n hn => by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) hn
    have h0 : c ≠ 0 := by
      rintro rfl
      exact a.ne_zero (hc.symm.trans (zero_pow hn.ne'))
    exact ⟨Units.mk0 c h0, Units.ext hc⟩
  obtain ⟨c, hc⟩ := hroot a⁻¹ (show 0 < 4 by omega)
  obtain ⟨d, hd⟩ := hroot (c ^ 3 * b)⁻¹ (show 0 < 3 by omega)
  obtain ⟨φ, hφ, hφ'⟩ := exists_modular_hom (s := z c * S) (t := z d * T)
    (by rw [(hz c S).mul_pow, ha, ← map_pow, ← map_mul, hc, inv_mul_cancel, map_one])
    (by
      have h4 : z c * S * (z d * T) = z (c * d) * (S * T) := by
        rw [mul_assoc, ← mul_assoc S, ← (hz d S).eq, map_mul]
        simp only [mul_assoc]
      rw [h4, (hz (c * d) _).mul_pow, hb, ← map_pow, ← map_mul, mul_pow, hd]
      simp)
    (by
      rw [(hz c S).mul_pow, ← map_pow]
      exact (hz _ _).mul_left ((hz _ _).symm.mul_right h1))
  exact ⟨(Units.coeHom _).comp φ, c, d, by simp [hφ, z, Algebra.smul_def],
    by simp [hφ', z, Algebra.smul_def]⟩

/-- **The representation of `SL(2, ℤ)` on the space of the torus**, by multiples of the matrices
`S` and `T`. -/
theorem exists_torus_representation {n k β : ℕ} {r v : ℂˣ} {B : Finset YoungDiagram}
    {P : B → Laurent ℂ n} {b : Module.Basis B ℂ (TorusSpace n r v)}
    (hL : IsRefinedLevel n k β r v) (hr : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    (hb : IsTorusBasis k r v B P b) :
    ∃ (ρ : Representation ℂ (SpecialLinearGroup (Fin 2) ℤ) (TorusSpace n r v)) (c d : ℂˣ),
      ρ ModularGroup.S⁻¹ = c.val • refinedS hL hb ∧ ρ ModularGroup.T = d.val • refinedT hL hb := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  obtain ⟨S, T, hS, hT, hact, -⟩ := exists_refined_operators hb hL hr
  rw [← hS, ← hT]
  refine exists_representation fun w hw => ?_
  have h1 := conjEquiv_word_eq_one hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE hact
    (h := invertSecond w) (by
      have h2 := lift_eq_conj_modularImage (invertSecond w)
      rw [lift_invertSecond, inv_inv, hw] at h2
      exact conj_eq_one_iff.1 h2.symm)
  rwa [lift_invertSecond, inv_inv] at h1

end FurtherTheorems.RefinedTorusKnots

end
