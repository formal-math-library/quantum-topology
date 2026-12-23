import Canon.Lemmas.KashiwaraVergne.MapCoeff
import Canon.Lemmas.KashiwaraVergne.Homogeneous
import Canon.Lemmas.KashiwaraVergne.LieShuffle
import Canon.Lemmas.KashiwaraVergne.Subst

/-!
# Coefficientwise maps of noncommutative formal series: linear structure

An additive map `φ` between two fields acts on the series in finitely many noncommuting variables
coefficient by coefficient (`KV.Ass.mapCoeff φ`).  This file proves that this action is injective
when `φ` is, that it commutes with multiplication by the variables, with the homogeneous parts,
with sums of series, with the partial derivatives and with the substitution of sums of variables,
that it is multiplicative when `φ` is a ring homomorphism, and that it preserves the Lie series
and the series whose class in `tr` vanishes, the conditions that cut these out being linear with
integer coefficients.
-/

open GradedCompletion FreeAlgebra

open scoped TensorProduct

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [Field L] {X : Type*} [Finite X]

/-- A coefficientwise map is injective when the map of the coefficients is. -/
theorem Ass.mapCoeff_injective {φ : K →+ L} (hφ : Function.Injective φ) :
    Function.Injective (mapCoeff φ : Ass K X → Ass L X) := by
  intro f g h
  refine Ass.ext fun w => hφ ?_
  rw [← Ass.coeff_mapCoeff, ← Ass.coeff_mapCoeff, h]

/-- A coefficientwise map is undone by the coefficientwise map of a left inverse. -/
theorem Ass.mapCoeff_leftInverse {φ : K →+ L} {ψ : L →+ K} (h : ∀ a, ψ (φ a) = a)
    (f : Ass K X) : mapCoeff ψ (mapCoeff φ f) = f :=
  Ass.ext fun w => by rw [Ass.coeff_mapCoeff, Ass.coeff_mapCoeff, h]

/-- A coefficientwise map that preserves `1` fixes the generators. -/
theorem Ass.mapCoeff_gen {φ : K →+ L} (h1 : φ 1 = 1) (x : X) :
    mapCoeff φ (gen x : Ass K X) = gen x := by
  classical
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_mapCoeff, coeff_gen, coeff_gen]
  split_ifs
  · exact h1
  · exact map_zero φ

/-- A coefficientwise map that preserves `1` fixes the series `1`. -/
theorem Ass.mapCoeff_one {φ : K →+ L} (h1 : φ 1 = 1) : mapCoeff φ (1 : Ass K X) = 1 := by
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_mapCoeff, coeff_one, coeff_one]
  split_ifs
  · exact h1
  · exact map_zero φ

/-- A coefficientwise map commutes with the multiplication by a generator on the left. -/
theorem Ass.mapCoeff_gen_mul (φ : K →+ L) (x : X) (f : Ass K X) :
    mapCoeff φ (gen x * f) = gen x * mapCoeff φ f := by
  classical
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_mapCoeff, coeff_gen_mul, coeff_gen_mul]
  split_ifs
  · rw [Ass.coeff_mapCoeff]
  · exact map_zero φ

/-- A coefficientwise map commutes with the multiplication by a generator on the right. -/
theorem Ass.mapCoeff_mul_gen (φ : K →+ L) (f : Ass K X) (x : X) :
    mapCoeff φ (f * gen x) = mapCoeff φ f * gen x := by
  classical
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_mapCoeff, coeff_mul_gen, coeff_mul_gen]
  split_ifs
  · rw [Ass.coeff_mapCoeff]
  · exact map_zero φ

/-- The coefficientwise map of a ring homomorphism is multiplicative. -/
theorem Ass.mapCoeff_mul (ι : K →+* L) (f g : Ass K X) :
    mapCoeff ι.toAddMonoidHom (f * g) =
      mapCoeff ι.toAddMonoidHom f * mapCoeff ι.toAddMonoidHom g := by
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_mapCoeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Ass.coeff_mapCoeff, Ass.coeff_mapCoeff]
  exact map_mul ι _ _

/-- The coefficientwise map of a ring homomorphism `ι` sends `c • f` to `ι c • f`. -/
theorem Ass.mapCoeff_smul (ι : K →+* L) (c : K) (f : Ass K X) :
    mapCoeff ι.toAddMonoidHom (c • f) = ι c • mapCoeff ι.toAddMonoidHom f := by
  refine Ass.ext fun w => ?_
  have h1 : coeff w (c • f) = c * coeff w f := by rw [map_smul, smul_eq_mul]
  have h2 : coeff w (ι c • mapCoeff ι.toAddMonoidHom f) =
      ι c * coeff w (mapCoeff ι.toAddMonoidHom f) := by rw [map_smul, smul_eq_mul]
  rw [Ass.coeff_mapCoeff, h1, h2, Ass.coeff_mapCoeff]
  exact map_mul ι _ _

/-- The coefficientwise map of a ring homomorphism commutes with powers. -/
theorem Ass.mapCoeff_pow (ι : K →+* L) (f : Ass K X) (k : ℕ) :
    mapCoeff ι.toAddMonoidHom (f ^ k) = mapCoeff ι.toAddMonoidHom f ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Ass.mapCoeff_one (map_one ι)]
  | succ k ih => rw [pow_succ, pow_succ, Ass.mapCoeff_mul, ih]

/-- A coefficientwise map keeps starting degrees. -/
theorem Ass.mapCoeff_mem_degreeGE (φ : K →+ L) {f : Ass K X} {d : ℕ}
    (hf : f ∈ degreeGE (gradedPart K X) d) :
    mapCoeff φ f ∈ degreeGE (gradedPart L X) d := by
  rw [mem_degreeGE_iff_coeff] at hf ⊢
  intro w hw
  rw [Ass.coeff_mapCoeff, hf w hw, map_zero]

/-- A coefficientwise map sends homogeneous series of degree `d` to homogeneous series of degree
`d`. -/
theorem Ass.mapCoeff_mem_homPart (φ : K →+ L) {f : Ass K X} {d : ℕ} (hf : f ∈ homPart K X d) :
    mapCoeff φ f ∈ homPart L X d := by
  rw [Ass.mem_homPart_iff_coeff] at hf ⊢
  intro w hw
  rw [Ass.coeff_mapCoeff, hf w hw, map_zero]

/-- A coefficientwise map commutes with taking the part of degree `d`. -/
theorem Ass.mapCoeff_homComp (φ : K →+ L) (d : ℕ) (f : Ass K X) :
    mapCoeff φ (homComp d f) = homComp d (mapCoeff φ f) := by
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_mapCoeff, Ass.coeff_homComp, Ass.coeff_homComp]
  split_ifs
  · rw [Ass.coeff_mapCoeff]
  · exact map_zero φ

/-- A coefficientwise map commutes with the sum of a sequence of series. -/
theorem Ass.mapCoeff_sum (φ : K →+ L) (s : ℕ → Ass K X) :
    mapCoeff φ (Ass.sum s) = Ass.sum fun d => mapCoeff φ (s d) := by
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_mapCoeff, coeff_sum, coeff_sum, map_sum]
  exact Finset.sum_congr rfl fun d _ => (Ass.coeff_mapCoeff φ (s d) w).symm

/-- A coefficientwise map commutes with the partial derivatives. -/
theorem Ass.mapCoeff_partialDeriv [DecidableEq X] (φ : K →+ L) (k : X) (f : Ass K X) :
    mapCoeff φ (partialDeriv k f) = partialDeriv k (mapCoeff φ f) := by
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_mapCoeff, Ass.coeff_partialDeriv, Ass.coeff_partialDeriv, Ass.coeff_mapCoeff]

/-- A coefficientwise map commutes with the substitution of sums of variables for the
variables. -/
theorem Ass.mapCoeff_subst_strandSum {m n : ℕ} (φ : K →+ L) (s : Fin n → Option (Fin m))
    (f : Ass K (Fin m)) :
    mapCoeff φ (subst (strandSum K s) f) = subst (strandSum L s) (mapCoeff φ f) := by
  refine Ass.ext fun v => ?_
  rw [Ass.coeff_mapCoeff, Ass.coeff_subst_strandSum, Ass.coeff_subst_strandSum]
  split_ifs
  · rw [Ass.coeff_mapCoeff]
  · exact map_zero φ

/-- Additive maps of the coefficients preserve Lie series (the shuffle relations that cut out
the Lie series have integer coefficients). -/
theorem Ass.mapCoeff_mem_lie [CharZero K] [CharZero L] (φ : K →+ L) {f : Ass K X}
    (hf : f ∈ lie K X) : mapCoeff φ f ∈ lie L X := by
  rw [mem_lie_iff_sum_coeff_shuffles] at hf ⊢
  intro u v
  have h := congrArg φ (hf u v)
  rw [map_list_sum, List.map_map, map_add, apply_ite φ, apply_ite φ, map_zero] at h
  simp only [Ass.coeff_mapCoeff]
  exact h

/-- Additive maps of the coefficients preserve the span of `1` and the commutators. -/
theorem tr.mk_mapCoeff_eq_zero [CharZero K] [CharZero L] (φ : K →+ L) {f : Ass K X}
    (h : tr.mk f = 0) : tr.mk (mapCoeff φ f) = 0 := by
  rw [tr.mk_eq_zero_iff_sum_coeff_rotate] at h ⊢
  intro w hw
  have h1 := congrArg φ (h w hw)
  rw [map_sum, map_zero] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun i _ => Ass.coeff_mapCoeff φ f _

/-- An injective additive map of the coefficients reflects the span of `1` and the
commutators. -/
theorem tr.mk_eq_zero_of_mk_mapCoeff [CharZero K] [CharZero L] {φ : K →+ L}
    (hφ : Function.Injective φ) {f : Ass K X} (h : tr.mk (mapCoeff φ f) = 0) :
    tr.mk f = 0 := by
  rw [tr.mk_eq_zero_iff_sum_coeff_rotate] at h ⊢
  intro w hw
  apply hφ
  rw [map_sum, map_zero, ← h w hw]
  exact Finset.sum_congr rfl fun i _ => (Ass.coeff_mapCoeff φ f _).symm

/-- The span of `1` and the commutators is graded. -/
theorem tr.mk_homComp_eq_zero [CharZero K] {f : Ass K X} (h : tr.mk f = 0) (d : ℕ) :
    tr.mk (homComp d f) = 0 := by
  rw [tr.mk_eq_zero_iff_sum_coeff_rotate] at h ⊢
  intro w hw
  by_cases hd : w.length = d
  · rw [← h w hw]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Ass.coeff_homComp, if_pos (by rw [List.length_rotate, hd])]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [Ass.coeff_homComp, if_neg (by rw [List.length_rotate]; exact hd)]

/-- A homogeneous series of degree `d` whose class in `tr` is the class of a series starting in
degree `d + 1` has class zero. -/
theorem tr.mk_eq_zero_of_mem_homPart [CharZero K] {f g : Ass K X} {d : ℕ}
    (hf : f ∈ homPart K X d) (hg : g ∈ degreeGE (gradedPart K X) (d + 1))
    (h : tr.mk f = tr.mk g) : tr.mk f = 0 := by
  have h1 : tr.mk (f - g) = 0 := by rw [map_sub, h, sub_self]
  have h2 := tr.mk_homComp_eq_zero h1 d
  have h3 : homComp d g = 0 :=
    (Ass.homComp_mem_degreeGE_iff (degreeGE_antitone (Nat.le_succ d) hg)).mpr hg
  rwa [map_sub, Ass.homComp_of_mem_homPart hf, h3, sub_zero] at h2

end KV
