import Canon.BMW.MinusTrace
import Canon.Lemmas.BMW.BaseChange
import Canon.Lemmas.BMW.KauffmanTrace
import Canon.Lemmas.BMW.MinusTrace
import Canon.Lemmas.BMW.MinusTraceComm
import Canon.Lemmas.Links2.Proofs.BMW.Algebra
import Canon.Other.Proofs.DiagramAlgebra.BMWTrace
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Markov traces on the towers of Birman–Murakami–Wenzl algebras

`Canon.IsBMWMarkovTrace p` is about functionals on the algebras `Canon.BMWAlgebra p n`, with the
skein relation `g + g⁻¹ = z (1 + e)`.  The official Markov trace `BWMAlgebra.IsMarkovTrace r q` is
that of Tuba and Wenzl, on the algebras `D_n(r, q)` with the relation `g - g⁻¹ = (q - q⁻¹) (1 - e)`.
Over a field with a square root `j` of `-1` and a solution `q` of `z = j (q⁻¹ - q)` the first
algebra becomes the second when `g` is read as `-j g` and `e` as `-e`.

For every field `K`, all parameters in `K` with `z` and the loop value `δ` not zero, and every
extension field `L` with such `j` and `q`, a family of functionals on the algebras over `K` is a
Markov trace exactly if it extends to the Markov trace of Tuba and Wenzl over `L`.  An algebraically
closed field `L` has such `j` and `q`, so this covers all parameters with `z` and `δ` not zero.

## Main definitions

* `Published2.Links.BMW.IsChangeOfForm`: the relation between the parameters.
* `Published2.Links.BMW.toWenzl`: the map from `Canon.BMWAlgebra p n` to `D_n(r, q)`.

## Main statements

* `Published2.Links.BMW.isBMWMarkovTrace_iff`: the Markov traces agree.
* `Published2.Links.BMW.exists_isChangeOfForm`: the parameters exist over an algebraically closed
  field.
-/

namespace Published2.Links.BMW

open BWMAlgebra (loopValue)

/-- Equal parameters give the same algebra of Goodman and Hauschild. -/
def paramEquiv {R : Type*} [CommRing R] {lam lam' : Rˣ} {δ δ' z z' : R} (h₁ : lam = lam')
    (h₂ : δ = δ') (h₃ : z = z') (n : ℕ) :
    BWMAlgebra R lam δ z n ≃ₐ[R] BWMAlgebra R lam' δ' z' n := by
  subst h₁ h₂ h₃
  exact AlgEquiv.refl

/-- The isomorphism keeps the crossings. -/
@[simp]
theorem paramEquiv_g {R : Type*} [CommRing R] {lam lam' : Rˣ} {δ δ' z z' : R} (h₁ : lam = lam')
    (h₂ : δ = δ') (h₃ : z = z') {n : ℕ} (i : Fin (n - 1)) :
    paramEquiv h₁ h₂ h₃ n (BWMAlgebra.g lam δ z i : BWMAlgebra R lam δ z n) =
      (BWMAlgebra.g lam' δ' z' i : BWMAlgebra R lam' δ' z' n) := by
  subst h₁ h₂ h₃
  rfl

/-- The isomorphism keeps the cup-caps. -/
@[simp]
theorem paramEquiv_e {R : Type*} [CommRing R] {lam lam' : Rˣ} {δ δ' z z' : R} (h₁ : lam = lam')
    (h₂ : δ = δ') (h₃ : z = z') {n : ℕ} (i : Fin (n - 1)) :
    paramEquiv h₁ h₂ h₃ n (BWMAlgebra.e lam δ z i) = BWMAlgebra.e lam' δ' z' i := by
  subst h₁ h₂ h₃
  rfl

section Minus

variable {L : Type*} [Field L] {a z j r q : Lˣ}

/-- The parameters `r`, `q` of Tuba and Wenzl belong to the parameters `a`, `z` of Birman and Wenzl,
for a square root `j` of `-1`. -/
structure IsChangeOfForm (a z j r q : Lˣ) : Prop where
  mul_self : (j : L) * j = -1
  a_eq : a = j * r
  z_eq : (z : L) = j * ((q : L)⁻¹ - q)

/-- The algebra `D_n(r, q)` of Tuba and Wenzl. -/
abbrev WenzlAlgebra (r q : Lˣ) (n : ℕ) : Type _ :=
  BWMAlgebra L r (loopValue (r : L) q) ((q : L)⁻¹ - q) n

/-- Over an algebraically closed field there are parameters of Tuba and Wenzl for all parameters of
Birman and Wenzl. -/
theorem exists_isChangeOfForm [IsAlgClosed L] (a z : Lˣ) : ∃ j r q, IsChangeOfForm a z j r q := by
  obtain ⟨j, hj⟩ := IsAlgClosed.exists_eq_mul_self (-1 : L)
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at hj
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_root (Polynomial.C 1 * Polynomial.X ^ 2 +
    Polynomial.C (j⁻¹ * z) * Polynomial.X + Polynomial.C (-1) : Polynomial L) (by
      rw [Polynomial.degree_quadratic one_ne_zero]
      decide)
  have hq' : q * q + j⁻¹ * z * q = 1 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at hq
    linear_combination hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq'
  refine ⟨Units.mk0 j hj0, (Units.mk0 j hj0)⁻¹ * a, Units.mk0 q hq0, hj.symm, by simp, ?_⟩
  simp only [Units.val_mk0]
  field_simp at hq' ⊢
  linear_combination hq'

namespace IsChangeOfForm

section

variable (h : IsChangeOfForm a z j r q)
include h

/-- The inverse of the square root of `-1`. -/
theorem val_inv : (j : L)⁻¹ = -j := by
  rw [inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ (neg_ne_zero.2 j.ne_zero), mul_neg, h.mul_self,
    neg_neg]

/-- The parameter `a` as an element of the field. -/
theorem val_a : (a : L) = j * r := by
  rw [h.a_eq, Units.val_mul]

/-- The skein parameter of Tuba and Wenzl is not zero. -/
theorem sub_ne_zero : (q : L) - (q : L)⁻¹ ≠ 0 := fun h0 => by
  have := h.z_eq
  rw [← neg_sub, h0, neg_zero, mul_zero] at this
  exact z.ne_zero this

/-- The values of a closed loop differ by the sign. -/
theorem delta_eq : BMWAlgebraB.delta a z = -loopValue (r : L) q := by
  have ha : (a : L) + (a : L)⁻¹ = j * ((r : L) - (r : L)⁻¹) := by
    rw [h.a_eq, Units.val_mul, mul_inv, h.val_inv]
    ring
  rw [BMWAlgebraB.delta_eq_div, loopValue, h.z_eq, ha, mul_div_mul_left _ _ j.ne_zero,
    ← neg_sub (q : L), div_neg]
  ring

end

/-- The algebra `D_n(r, q)` is the algebra of Birman and Wenzl, by an isomorphism that sends `g i`
to `j g i` and `e i` to `-e i`. -/
noncomputable def equiv (h : IsChangeOfForm a z j r q) (n : ℕ) :
    WenzlAlgebra r q n ≃ₐ[L] BMWAlgebraB L a z n :=
  (paramEquiv (by rw [h.a_eq, inv_mul_cancel_left]) (by rw [h.delta_eq, neg_neg])
    (by rw [Units.val_mul, h.z_eq, ← mul_assoc, Units.inv_mul, one_mul]) n).trans
      (BWMAlgebra.plusFormEquiv a z j h.mul_self n)

variable (h : IsChangeOfForm a z j r q) {n : ℕ}

/-- The isomorphism sends `g i` to `j g i`. -/
@[simp]
theorem equiv_g (i : Fin (n - 1)) :
    h.equiv n (BWMAlgebra.g r (loopValue (r : L) q) ((q : L)⁻¹ - q) i : WenzlAlgebra r q n) =
      (j : L) • (BMWAlgebraB.g a z i : BMWAlgebraB L a z n) := by
  rw [equiv, AlgEquiv.trans_apply, paramEquiv_g]
  exact BWMAlgebra.toPlus_g a z j h.mul_self i

/-- The isomorphism sends `e i` to `-e i`. -/
@[simp]
theorem equiv_e (i : Fin (n - 1)) :
    h.equiv n (BWMAlgebra.e r (loopValue (r : L) q) ((q : L)⁻¹ - q) i) = -BMWAlgebraB.e a z i := by
  rw [equiv, AlgEquiv.trans_apply, paramEquiv_e]
  exact BWMAlgebra.toPlus_e a z j h.mul_self i

/-- The isomorphisms commute with the standard maps of the two towers. -/
theorem equiv_incl {m n : ℕ} (hmn : m ≤ n) (x : WenzlAlgebra r q m) :
    h.equiv n (BWMAlgebra.incl r (loopValue (r : L) q) ((q : L)⁻¹ - q) hmn x) =
      BMWAlgebraB.incl a z hmn (h.equiv m x) := by
  have key : (h.equiv n).toAlgHom.comp
      (BWMAlgebra.incl r (loopValue (r : L) q) ((q : L)⁻¹ - q) hmn) =
      (BMWAlgebraB.incl a z hmn).comp (h.equiv m).toAlgHom :=
    BWMAlgebra.algHom_ext (fun i => by simp [BMWAlgebraB.incl_g])
      fun i => by simp [BMWAlgebraB.incl_e]
  exact DFunLike.congr_fun key x

/-- A Markov family on the algebras of Birman and Wenzl gives the Markov trace of Tuba and Wenzl. -/
theorem isMarkovTrace (hδ : BMWAlgebraB.delta a z ≠ 0) {τ : ∀ n, BMWAlgebraB L a z n →ₗ[L] L}
    (hτ : BMWAlgebraB.IsMarkovFamily a z τ) :
    BWMAlgebra.IsMarkovTrace r q fun n => τ n ∘ₗ (h.equiv n).toLinearMap := by
  have hd : loopValue (r : L) q ≠ 0 := by
    rw [← neg_ne_zero, ← h.delta_eq]
    exact hδ
  have hincl : ∀ {m n : ℕ} (hmn : m ≤ n) (x : BMWAlgebraB L a z m),
      τ n (BMWAlgebraB.incl a z hmn x) = τ m x := fun {m n} hmn x => by
    induction n, hmn using Nat.le_induction with
    | base =>
      have : BMWAlgebraB.incl a z (le_refl m) = AlgHom.id L _ :=
        BMWAlgebraB.algHom_ext a z (fun i => BMWAlgebraB.incl_g a z _ i)
          fun i => BMWAlgebraB.incl_e a z _ i
      rw [this, AlgHom.id_apply]
    | succ n hmn ih => rw [← BMWAlgebraB.incl_incl a z hmn n.le_succ, hτ.tower, ih]
  have hone : ∀ n, τ n 1 = 1 := fun n => by
    have h0 : τ 0 1 = 1 := by rw [← hτ.tower 0 1, map_one, hτ.one]
    rw [← map_one (BMWAlgebraB.incl a z n.zero_le), hincl, h0]
  have hg : ∀ (n : ℕ) (x : BMWAlgebraB L a z (n + 1)), τ (n + 2) (BMWAlgebraB.incl a z
      (n + 1).le_succ x * h.equiv (n + 2) (BWMAlgebra.g (n := n + 2) r (loopValue (r : L) q)
        ((q : L)⁻¹ - q) (Fin.last n) : WenzlAlgebra r q (n + 2))) =
      (r : L) / loopValue (r : L) q * τ (n + 1) x := fun n x => by
    have := hτ.mul_g n x
    rw [h.delta_eq, smul_eq_mul, smul_eq_mul] at this
    rw [equiv_g, mul_smul_comm, map_smul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination (-(j : L)) * this - j * τ (n + 1) x * h.val_a - r * τ (n + 1) x * h.mul_self
  have he : ∀ (n : ℕ) (x : BMWAlgebraB L a z (n + 1)), τ (n + 2) (BMWAlgebraB.incl a z
      (n + 1).le_succ x * h.equiv (n + 2) (BWMAlgebra.e (n := n + 2) r (loopValue (r : L) q)
        ((q : L)⁻¹ - q) (Fin.last n))) = 1 / loopValue (r : L) q * τ (n + 1) x := fun n x => by
    have := hτ.mul_e n x
    rw [h.delta_eq, smul_eq_mul] at this
    rw [equiv_e, mul_neg, map_neg, div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination this
  refine ⟨fun n x y => ?_, fun n => ?_, fun n i => ?_, fun n i => ?_, fun n A B χ hχ => ?_⟩
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
    exact hτ.comm n _ _
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_one, hone]
  · have hi : i.val + 2 ≤ n := by omega
    have h1 := hg i.val 1
    rw [map_one, one_mul, hone, mul_one, ← hincl hi, ← h.equiv_incl hi, BWMAlgebra.incl_g] at h1
    exact h1
  · have hi : i.val + 2 ≤ n := by omega
    have h1 := he i.val 1
    rw [map_one, one_mul, hone, mul_one, ← hincl hi, ← h.equiv_incl hi, BWMAlgebra.incl_e] at h1
    exact h1
  · have key : ∀ c, (∀ x, τ (n + 2) (BMWAlgebraB.incl a z (n + 1).le_succ x *
        h.equiv (n + 2) χ) = c * τ (n + 1) x) →
        τ (n + 2) (BMWAlgebraB.incl a z (n + 1).le_succ (h.equiv (n + 1) A) * h.equiv (n + 2) χ *
          BMWAlgebraB.incl a z (n + 1).le_succ (h.equiv (n + 1) B)) =
        τ (n + 1) (h.equiv (n + 1) A * h.equiv (n + 1) B) * τ (n + 2) (h.equiv (n + 2) χ) := by
      intro c hc
      have h1 := hc 1
      rw [map_one, one_mul, hone, mul_one] at h1
      rw [hτ.comm, ← mul_assoc, ← map_mul, hc, h1, hτ.comm (n + 1), mul_comm]
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, equiv_incl]
    rcases hχ with rfl | rfl | rfl
    · exact key _ (hg n)
    · exact key _ (he n)
    · exact key 1 fun x => by rw [map_one, mul_one, one_mul, hincl]

/-- The Markov trace of Tuba and Wenzl gives a Markov family on the algebras of Birman and Wenzl. -/
theorem isMarkovFamily (hδ : BMWAlgebraB.delta a z ≠ 0) {T : ∀ n, WenzlAlgebra r q n →ₗ[L] L}
    (hT : BWMAlgebra.IsMarkovTrace r q T) :
    BMWAlgebraB.IsMarkovFamily a z fun n => T n ∘ₗ (h.equiv n).symm.toLinearMap := by
  have hd : loopValue (r : L) q ≠ 0 := by
    rw [← neg_ne_zero, ← h.delta_eq]
    exact hδ
  have hsymm : ∀ {m n : ℕ} (hmn : m ≤ n) (x : BMWAlgebraB L a z m),
      (h.equiv n).symm (BMWAlgebraB.incl a z hmn x) =
        BWMAlgebra.incl r (loopValue (r : L) q) ((q : L)⁻¹ - q) hmn ((h.equiv m).symm x) :=
    fun hmn x => by rw [AlgEquiv.symm_apply_eq, equiv_incl, AlgEquiv.apply_symm_apply]
  have htower : ∀ n (x : WenzlAlgebra r q n), T (n + 1) (BWMAlgebra.incl r (loopValue (r : L) q)
      ((q : L)⁻¹ - q) n.le_succ x) = T n x := fun n x => by
    cases n with
    | zero =>
      obtain ⟨c, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one r (loopValue (r : L) q)
        ((q : L)⁻¹ - q) zero_le_one x
      rw [AlgHom.commutes, hT.map_algebraMap, hT.map_algebraMap]
    | succ n => exact hT.map_incl n x
  have hg : ∀ (n : ℕ) (x : BMWAlgebraB L a z (n + 1)), BMWAlgebraB.delta a z *
      T (n + 2) ((h.equiv (n + 2)).symm (BMWAlgebraB.incl a z (n + 1).le_succ x *
        (BMWAlgebraB.g a z (Fin.last n) : (BMWAlgebraB L a z (n + 2))ˣ))) =
      a * T (n + 1) ((h.equiv (n + 1)).symm x) := fun n x => by
    have h1 := hT.map_incl_mul_g n ((h.equiv (n + 1)).symm x)
    have h2 : (h.equiv (n + 2)).symm (BMWAlgebraB.g a z (Fin.last n) :
        (BMWAlgebraB L a z (n + 2))ˣ) = -(j : L) • (BWMAlgebra.g (n := n + 2) r
          (loopValue (r : L) q) ((q : L)⁻¹ - q) (Fin.last n) : WenzlAlgebra r q (n + 2)) := by
      rw [AlgEquiv.symm_apply_eq, map_smul, equiv_g, smul_smul, neg_mul, h.mul_self, neg_neg,
        one_smul]
    rw [map_mul, hsymm, h2, mul_smul_comm, map_smul, h1, h.delta_eq, h.val_a, smul_eq_mul]
    field_simp
  have he : ∀ (n : ℕ) (x : BMWAlgebraB L a z (n + 1)), BMWAlgebraB.delta a z *
      T (n + 2) ((h.equiv (n + 2)).symm (BMWAlgebraB.incl a z (n + 1).le_succ x *
        BMWAlgebraB.e a z (Fin.last n : Fin (n + 2 - 1)))) =
      T (n + 1) ((h.equiv (n + 1)).symm x) := fun n x => by
    have h1 := hT.map_incl_mul_e n ((h.equiv (n + 1)).symm x)
    have h2 : (h.equiv (n + 2)).symm (BMWAlgebraB.e a z (Fin.last n : Fin (n + 2 - 1))) =
        -BWMAlgebra.e (n := n + 2) r (loopValue (r : L) q) ((q : L)⁻¹ - q) (Fin.last n) := by
      rw [AlgEquiv.symm_apply_eq, map_neg, equiv_e, neg_neg]
    rw [map_mul, hsymm, h2, mul_neg, map_neg, h1, h.delta_eq]
    field_simp
  refine ⟨?_, fun n x => ?_, fun n x y => ?_, fun n x => hg n x, fun n x => ?_, fun n x => he n x⟩
  · simp [hT.map_one]
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hsymm, htower]
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, hT.map_mul_comm]
  · have h1 : (((BMWAlgebraB.g a z (Fin.last n))⁻¹ : (BMWAlgebraB L a z (n + 2))ˣ) :
        BMWAlgebraB L a z (n + 2)) = (z : L) • (1 + BMWAlgebraB.e a z (Fin.last n)) -
          ((BMWAlgebraB.g a z (Fin.last n) : (BMWAlgebraB L a z (n + 2))ˣ) :
            BMWAlgebraB L a z (n + 2)) := by
      rw [← BMWAlgebraB.skein, add_sub_cancel_left]
    have h2 := hg n x
    have h3 := he n x
    have h4 := htower (n + 1) ((h.equiv (n + 1)).symm x)
    have h5 := BMWAlgebraB.mul_delta a z
    rw [← hsymm] at h4
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, smul_eq_mul]
    rw [h1, mul_sub, mul_smul_comm, mul_add, mul_one, map_sub, map_smul, map_add, map_sub,
      map_smul, map_add, h4]
    linear_combination -h2 + (z : L) * h3 + T (n + 1) ((h.equiv (n + 1)).symm x) * h5

end IsChangeOfForm

end Minus

section Extension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {a z : Kˣ}

/-- The functionals on the algebras of Birman and Wenzl over `K` that are given by functionals on
the algebras over an extension `L` of `K`. -/
noncomputable def restrict (τ : ∀ n, BMWAlgebraB L (Units.map (algebraMap K L : K →* L) a)
    (Units.map (algebraMap K L : K →* L) z) n →ₗ[L] L) (n : ℕ) : BMWAlgebraB K a z n →ₗ[K] L where
  toFun x := τ n (BMWAlgebraB.mapRingHom (algebraMap K L) a z n x)
  map_add' x y := by simp
  map_smul' c x := by
    rw [BMWAlgebraB.mapRingHom_smul, map_smul, smul_eq_mul, RingHom.id_apply, Algebra.smul_def]

/-- A Markov family over `L` restricts to a Markov family over `K` with values in `L`. -/
theorem isMarkovFamily_restrict {τ : ∀ n, BMWAlgebraB L (Units.map (algebraMap K L : K →* L) a)
    (Units.map (algebraMap K L : K →* L) z) n →ₗ[L] L} (h : BMWAlgebraB.IsMarkovFamily _ _ τ) :
    BMWAlgebraB.IsMarkovFamily a z (restrict τ) where
  one := by simpa [restrict] using h.one
  tower n x := by
    simpa [restrict, BMWAlgebraB.mapRingHom_incl] using h.tower n _
  comm n x y := by simpa [restrict] using h.comm n _ _
  mul_g n x := by
    have := h.mul_g n (BMWAlgebraB.mapRingHom (algebraMap K L) a z (n + 1) x)
    simpa [restrict, BMWAlgebraB.mapRingHom_incl, Algebra.smul_def, BMWAlgebraB.map_delta]
      using this
  mul_g_inv n x := by
    have := h.mul_g_inv n (BMWAlgebraB.mapRingHom (algebraMap K L) a z (n + 1) x)
    simpa [restrict, BMWAlgebraB.mapRingHom_incl, Algebra.smul_def, BMWAlgebraB.map_delta]
      using this
  mul_e n x := by
    have := h.mul_e n (BMWAlgebraB.mapRingHom (algebraMap K L) a z (n + 1) x)
    simpa [restrict, BMWAlgebraB.mapRingHom_incl, Algebra.smul_def, BMWAlgebraB.map_delta]
      using this

variable (p : Canon.BMWParameters K) (z : Kˣ) (hz : (z : K) = p.z)

/-- The functionals on the algebras of Birman and Wenzl that are given by functionals on the
algebras `Canon.BMWAlgebra p n`; on no strand the algebra is the ground field. -/
noncomputable def transfer (tr : ∀ n, Canon.BMWAlgebra p (n + 1) →ₗ[K] K) :
    ∀ n, BMWAlgebraB K p.a z n →ₗ[K] K :=
  BMWAlgebraB.unshift fun n => tr n ∘ₗ (algebraEquiv p z hz (n + 1)).symm.toLinearMap

/-- A Markov trace on the algebras `Canon.BMWAlgebra p n` is the same as a Markov family on the
algebras of Birman and Wenzl. -/
theorem isMarkovFamily_transfer_iff (tr : ∀ n, Canon.BMWAlgebra p (n + 1) →ₗ[K] K) :
    BMWAlgebraB.IsMarkovFamily p.a z (transfer p z hz tr) ↔ Canon.IsBMWMarkovTrace p tr := by
  have hincl : ∀ n (x : BMWAlgebraB K p.a z n), (algebraEquiv p z hz (n + 1)).symm
      (BMWAlgebraB.incl p.a z n.le_succ x) =
        Canon.BMWAlgebra.incl p n ((algebraEquiv p z hz n).symm x) := fun n x => by
    rw [AlgEquiv.symm_apply_eq, algebraEquiv_incl, AlgEquiv.apply_symm_apply]
  have hg : ∀ n, (algebraEquiv p z hz (n + 2)).symm (BMWAlgebraB.g p.a z (Fin.last n) :
      (BMWAlgebraB K p.a z (n + 2))ˣ) = (Canon.BMWAlgebra.g p (n := n + 1 + 1) ⟨n, by omega⟩ :
        Canon.BMWAlgebra p (n + 1 + 1)) := fun n => by
    rw [AlgEquiv.symm_apply_eq]
    exact (congrArg Units.val (algebraEquiv_g p z hz (n + 2) _)).symm
  have hg' : ∀ n, (algebraEquiv p z hz (n + 2)).symm (((BMWAlgebraB.g p.a z (Fin.last n))⁻¹ :
      (BMWAlgebraB K p.a z (n + 2))ˣ) : BMWAlgebraB K p.a z (n + 2)) =
      (((Canon.BMWAlgebra.g p (n := n + 1 + 1) ⟨n, by omega⟩)⁻¹ :
        (Canon.BMWAlgebra p (n + 1 + 1))ˣ) : Canon.BMWAlgebra p (n + 1 + 1)) := fun n => by
    rw [AlgEquiv.symm_apply_eq]
    exact (congrArg (fun u : (BMWAlgebraB K p.a z (n + 2))ˣ => ((u⁻¹ : (BMWAlgebraB K p.a z _)ˣ) :
      BMWAlgebraB K p.a z (n + 2))) (algebraEquiv_g p z hz (n + 2) _)).symm
  have he : ∀ n, (algebraEquiv p z hz (n + 2)).symm (BMWAlgebraB.e p.a z (Fin.last n :
      Fin (n + 2 - 1))) = Canon.BMWAlgebra.e p (n := n + 1 + 1) ⟨n, by omega⟩ := fun n => by
    rw [AlgEquiv.symm_apply_eq]
    exact (algebraEquiv_e p z hz (n + 2) _).symm
  have hd := delta_eq p z hz
  have hv : ∀ n (y : BMWAlgebraB K p.a z (n + 1)), transfer p z hz tr (n + 1) y =
      tr n ((algebraEquiv p z hz (n + 1)).symm y) := fun _ _ => rfl
  constructor
  · intro h
    refine ⟨?_, fun n x => ?_, fun n x y => ?_, fun n x => ?_, fun n x => ?_, fun n x => ?_⟩
    · simpa [hv] using h.one
    · simpa [hv, hincl] using h.tower (n + 1) (algebraEquiv p z hz (n + 1) x)
    · simpa [hv] using
        h.comm (n + 1) (algebraEquiv p z hz (n + 1) x) (algebraEquiv p z hz (n + 1) y)
    · simpa [hv, hincl, hg, hd] using h.mul_g n (algebraEquiv p z hz (n + 1) x)
    · simpa [hv, hincl, hg', hd] using h.mul_g_inv n (algebraEquiv p z hz (n + 1) x)
    · simpa [hv, hincl, he, hd] using h.mul_e n (algebraEquiv p z hz (n + 1) x)
  · intro h
    refine ⟨?_, fun n x => ?_, fun n x y => ?_, fun n x => ?_, fun n x => ?_, fun n x => ?_⟩
    · simpa [hv] using h.one
    · cases n with
      | zero => rfl
      | succ n => simpa [hv, hincl] using h.incl n ((algebraEquiv p z hz (n + 1)).symm x)
    · cases n with
      | zero =>
        change transfer p z hz tr 1 (BMWAlgebraB.incl p.a z (Nat.le_succ 0) (x * y)) =
          transfer p z hz tr 1 (BMWAlgebraB.incl p.a z (Nat.le_succ 0) (y * x))
        simp [hv, h.mul_comm 0 ((algebraEquiv p z hz 1).symm
          (BMWAlgebraB.incl p.a z (Nat.le_succ 0) x))]
      | succ n => simpa [hv] using h.mul_comm n ((algebraEquiv p z hz (n + 1)).symm x) _
    · simpa [hv, hincl, hg, hd] using h.mul_g n ((algebraEquiv p z hz (n + 1)).symm x)
    · simpa [hv, hincl, hg', hd] using h.mul_gInv n ((algebraEquiv p z hz (n + 1)).symm x)
    · simpa [hv, hincl, he, hd] using h.mul_e n ((algebraEquiv p z hz (n + 1)).symm x)

variable {j r q : Lˣ} (h : IsChangeOfForm (Units.map (algebraMap K L : K →* L) p.a)
  (Units.map (algebraMap K L : K →* L) z) j r q) {n : ℕ}

/-- The ring homomorphism from `Canon.BMWAlgebra p n` to the algebra `D_n(r, q)` over an extension
field that sends `g i` to `-j g i` and `e i` to `-e i`. -/
noncomputable def toWenzl (n : ℕ) : Canon.BMWAlgebra p n →+* WenzlAlgebra r q n :=
  (h.equiv n).symm.toRingEquiv.toRingHom.comp
    ((BMWAlgebraB.mapRingHom (algebraMap K L) p.a z n).comp
      (algebraEquiv p z hz n).toRingEquiv.toRingHom)

/-- The comparison map extends the inclusion of `K` in `L`. -/
theorem toWenzl_algebraMap (c : K) : toWenzl p z hz h n (algebraMap K _ c) =
    algebraMap L _ (algebraMap K L c) := by
  change (h.equiv n).symm (BMWAlgebraB.mapRingHom (algebraMap K L) p.a z n
    (algebraEquiv p z hz n (algebraMap K _ c))) = _
  rw [AlgEquiv.commutes, BMWAlgebraB.mapRingHom_algebraMap, AlgEquiv.commutes]

/-- The comparison map sends `g i` to `-j g i`. -/
theorem toWenzl_g (i : Fin (n - 1)) : toWenzl p z hz h n (Canon.BMWAlgebra.g p i) =
    -(j : L) • (BWMAlgebra.g r (loopValue (r : L) q) ((q : L)⁻¹ - q) i : WenzlAlgebra r q n) := by
  change (h.equiv n).symm (BMWAlgebraB.mapRingHom (algebraMap K L) p.a z n
    (algebraEquiv p z hz n (Canon.BMWAlgebra.g p i))) = _
  have hg : algebraEquiv p z hz n (Canon.BMWAlgebra.g p i) = BMWAlgebraB.g p.a z i :=
    congrArg Units.val (algebraEquiv_g p z hz n i)
  rw [hg, BMWAlgebraB.mapRingHom_g, AlgEquiv.symm_apply_eq, map_smul, IsChangeOfForm.equiv_g,
    smul_smul, neg_mul, h.mul_self, neg_neg, one_smul]

/-- The comparison map sends `e i` to `-e i`. -/
theorem toWenzl_e (i : Fin (n - 1)) : toWenzl p z hz h n (Canon.BMWAlgebra.e p i) =
    -BWMAlgebra.e r (loopValue (r : L) q) ((q : L)⁻¹ - q) i := by
  change (h.equiv n).symm (BMWAlgebraB.mapRingHom (algebraMap K L) p.a z n
    (algebraEquiv p z hz n (Canon.BMWAlgebra.e p i))) = _
  rw [algebraEquiv_e, BMWAlgebraB.mapRingHom_e, AlgEquiv.symm_apply_eq, map_neg,
    IsChangeOfForm.equiv_e, neg_neg]

/-- **The Markov traces agree.** For all parameters in a field `K` with `z` and `δ` not zero, a
family of functionals on the algebras `Canon.BMWAlgebra p (n + 1)` is a Markov trace exactly if it
is the restriction of the Markov trace of Tuba and Wenzl over an extension field in which there are
parameters `r`, `q`. -/
theorem isBMWMarkovTrace_iff (hδ : p.δ ≠ 0) (tr : ∀ n, Canon.BMWAlgebra p (n + 1) →ₗ[K] K) :
    Canon.IsBMWMarkovTrace p tr ↔ ∃! T, BWMAlgebra.IsMarkovTrace r q T ∧
      ∀ n x, T (n + 1) (toWenzl p z hz h (n + 1) x) = algebraMap K L (tr n x) := by
  have hK : BMWAlgebraB.delta p.a z ≠ 0 := by rwa [delta_eq p z hz]
  have hL : BMWAlgebraB.delta (Units.map (algebraMap K L : K →* L) p.a)
      (Units.map (algebraMap K L : K →* L) z) ≠ 0 := by
    rw [← BMWAlgebraB.map_delta]
    exact (map_ne_zero _).2 hK
  rw [← isMarkovFamily_transfer_iff p z hz]
  constructor
  · intro ht
    have ht' := ht.comp_linearMap (Algebra.linearMap K L) (map_one (algebraMap K L))
    obtain ⟨τ, hτ⟩ := ht'.exists_baseChange (S := L)
    refine ⟨_, ⟨h.isMarkovTrace hL hτ, fun n x => ?_⟩, fun T hT => hT.1.eq (h.isMarkovTrace hL hτ)⟩
    have e := DFunLike.congr_fun (congrFun ((isMarkovFamily_restrict hτ).ext_of_isUnit
      (IsUnit.mk0 _ hK) ht') (n + 1)) (algebraEquiv p z hz (n + 1) x)
    refine (congrArg (τ (n + 1)) ((h.equiv (n + 1)).apply_symm_apply _)).trans (e.trans ?_)
    exact congrArg (fun y => algebraMap K L (tr n y))
      ((algebraEquiv p z hz (n + 1)).symm_apply_apply x)
  · rintro ⟨T, ⟨hT, hc⟩, -⟩
    have hσ := isMarkovFamily_restrict (h.isMarkovFamily hL hT)
    have hv : ∀ n (x : BMWAlgebraB K p.a z n), restrict
        (fun n => T n ∘ₗ (h.equiv n).symm.toLinearMap) n x =
          algebraMap K L (transfer p z hz tr n x) := by
      have hs : ∀ n (x : BMWAlgebraB K p.a z (n + 1)), restrict
          (fun n => T n ∘ₗ (h.equiv n).symm.toLinearMap) (n + 1) x =
            algebraMap K L (transfer p z hz tr (n + 1) x) := fun n x => by
        refine Eq.trans ?_ (hc n ((algebraEquiv p z hz (n + 1)).symm x))
        exact congrArg (fun y => T (n + 1) ((h.equiv (n + 1)).symm
          (BMWAlgebraB.mapRingHom (algebraMap K L) p.a z (n + 1) y)))
            ((algebraEquiv p z hz (n + 1)).apply_symm_apply x).symm
      rintro (_ | n) x
      · rw [← hσ.tower 0 x, hs]
        rfl
      · exact hs n x
    have hinj := (algebraMap K L).injective
    refine ⟨hinj ?_, fun n x => hinj ?_, fun n x y => hinj ?_, fun n x => hinj ?_,
      fun n x => hinj ?_, fun n x => hinj ?_⟩
    · simpa [hv] using hσ.one
    · simpa [hv] using hσ.tower n x
    · simpa [hv] using hσ.comm n x y
    · simpa [hv, Algebra.smul_def] using hσ.mul_g n x
    · simpa [hv, Algebra.smul_def] using hσ.mul_g_inv n x
    · simpa [hv, Algebra.smul_def] using hσ.mul_e n x

end Extension

end Published2.Links.BMW
