import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Module.Torsion.Free
import Canon.Lemmas.FormalHom.Basic
import Canon.Lemmas.PowerSeries.Extend

/-!
# Formal series of linear maps acting on formal series of vectors

A sequence `v : ℕ → V` stands for the formal series `∑ vₙ ℏⁿ` in `V[[ℏ]]`.  A series
`a : ℕ → (V →ₗ[k] W)` of linear maps acts on such sequences by the Cauchy product, and this
file shows that the maps `V[[ℏ]] → W[[ℏ]]` obtained in this way are exactly the additive,
`k`-homogeneous maps that commute with multiplication by `ℏ`; they commute with multiplication
by every power series of scalars.  A series of linear maps has a two-sided inverse exactly when
its constant term is bijective.

The type `FormalHom.Series V` is `V[[ℏ]]` as a module over the power series ring of `k`.  Its
linear maps are the series of linear maps, and its ring of endomorphisms is the ring of power
series over the endomorphism ring of `V`.

## Main definitions

* `FormalHom.applySeries a v`: the action of a series of linear maps on a sequence of vectors.
* `FormalHom.Series V`: the module `V[[ℏ]]` over the power series ring of `k`.
* `FormalHom.Series.ofHom a`: the linear map of a series of linear maps.
* `FormalHom.Series.endEquiv`: power series of endomorphisms are the endomorphisms of `V[[ℏ]]`.
-/

open Finset

namespace FormalHom

variable {k : Type*} [CommRing k]
variable {V W Z : Type*}
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable [AddCommGroup Z] [Module k Z]

/-- The action of a series `∑ aₙ ℏⁿ` of linear maps on a formal series `∑ vₙ ℏⁿ` of vectors:
the coefficient of `ℏⁿ` in the result is `∑_{i + j = n} aᵢ(vⱼ)`. -/
def applySeries (a : ℕ → (V →ₗ[k] W)) (v : ℕ → V) : ℕ → W :=
  fun n => ∑ p ∈ antidiagonal n, a p.1 (v p.2)

theorem applySeries_apply (a : ℕ → (V →ₗ[k] W)) (v : ℕ → V) (n : ℕ) :
    applySeries a v n = ∑ p ∈ antidiagonal n, a p.1 (v p.2) := rfl

/-- The constant term of the image is the image of the constant term under the constant term. -/
theorem applySeries_zero (a : ℕ → (V →ₗ[k] W)) (v : ℕ → V) :
    applySeries a v 0 = a 0 (v 0) := by
  simp [applySeries]

/-- A formal series of vectors of `V`, seen as a series of linear maps from `k` to `V`. -/
def ofSeq (v : ℕ → V) : ℕ → (k →ₗ[k] V) :=
  fun n => LinearMap.toSpanSingleton k V (v n)

/-- Acting on a formal series of vectors is composing with it. -/
theorem comp_ofSeq (a : ℕ → (V →ₗ[k] W)) (v : ℕ → V) :
    comp a (ofSeq v) = ofSeq (applySeries a v) := by
  funext n
  apply LinearMap.ext_ring
  simp [comp_apply, ofSeq, applySeries, LinearMap.sum_apply]

/-- The action of a composite of series is the composite of the actions. -/
theorem applySeries_comp (b : ℕ → (W →ₗ[k] Z)) (a : ℕ → (V →ₗ[k] W)) (v : ℕ → V) :
    applySeries (comp b a) v = applySeries b (applySeries a v) := by
  have h : ofSeq (k := k) (applySeries (comp b a) v) =
      ofSeq (applySeries b (applySeries a v)) := by
    rw [← comp_ofSeq, ← comp_ofSeq, ← comp_ofSeq, comp_assoc]
  funext n
  have h1 := congrArg (fun s : ℕ → (k →ₗ[k] Z) => s n 1) h
  simpa [ofSeq] using h1

/-- A constant series acts coefficient by coefficient. -/
theorem applySeries_const (f : V →ₗ[k] W) (v : ℕ → V) :
    applySeries (const f) v = fun n => f (v n) := by
  funext n
  rw [applySeries_apply, Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hi : i ≠ 0 := by
      rintro rfl
      simp only [mem_antidiagonal, zero_add] at hij
      exact hne (by rw [hij])
    simp [const_of_ne f hi]
  · intro h
    simp at h

/-- The identity series acts as the identity. -/
theorem applySeries_const_id (v : ℕ → V) :
    applySeries (const (LinearMap.id : V →ₗ[k] V)) v = v := by
  rw [applySeries_const]
  rfl

/-- The action of a series of linear maps is additive. -/
theorem applySeries_add (a : ℕ → (V →ₗ[k] W)) (v w : ℕ → V) :
    applySeries a (v + w) = applySeries a v + applySeries a w := by
  funext n
  simp [applySeries, Finset.sum_add_distrib]

/-- The action of a series of linear maps commutes with multiplication by a scalar of `k`. -/
theorem applySeries_smul (a : ℕ → (V →ₗ[k] W)) (c : k) (v : ℕ → V) :
    applySeries a (c • v) = c • applySeries a v := by
  funext n
  simp [applySeries, Finset.smul_sum]

/-- The action is additive in the series of linear maps. -/
theorem add_applySeries (a b : ℕ → (V →ₗ[k] W)) (v : ℕ → V) :
    applySeries (a + b) v = applySeries a v + applySeries b v := by
  funext n
  simp [applySeries, Finset.sum_add_distrib]

/-- The zero series acts by zero. -/
theorem zero_applySeries (v : ℕ → V) : applySeries (0 : ℕ → (V →ₗ[k] W)) v = 0 := by
  funext n
  simp [applySeries]

/-- The action is subtractive in the series of linear maps. -/
theorem sub_applySeries (a b : ℕ → (V →ₗ[k] W)) (v : ℕ → V) :
    applySeries (a - b) v = applySeries a v - applySeries b v := by
  funext n
  simp [applySeries, Finset.sum_sub_distrib]

/-- The action is homogeneous in the series of linear maps. -/
theorem smul_applySeries (c : k) (a : ℕ → (V →ₗ[k] W)) (v : ℕ → V) :
    applySeries (c • a) v = c • applySeries a v := by
  funext n
  simp [applySeries, Finset.smul_sum]

theorem ofSeries_sub (a b : PowerSeries (Module.End k V)) :
    ofSeries (a - b) = ofSeries a - ofSeries b := by
  funext n
  simp [ofSeries]

theorem ofSeries_smul (c : k) (a : PowerSeries (Module.End k V)) :
    ofSeries (c • a) = c • ofSeries a := by
  funext n
  simp [ofSeries]

/-- On a formal series reduced to its constant term `u`, a series of linear maps takes the
values of its coefficients at `u`. -/
theorem applySeries_single (a : ℕ → (V →ₗ[k] W)) (u : V) (n : ℕ) :
    applySeries a (Pi.single 0 u) n = a n u := by
  rw [applySeries_apply, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨i, j⟩ hij hne
    have hj : j ≠ 0 := by
      rintro rfl
      simp only [mem_antidiagonal, add_zero] at hij
      exact hne (by rw [hij])
    simp [Pi.single_eq_of_ne hj]
  · intro h
    simp at h

/-- A series of linear maps is determined by its action on formal series of vectors. -/
theorem applySeries_injective :
    Function.Injective (applySeries : (ℕ → (V →ₗ[k] W)) → (ℕ → V) → ℕ → W) := by
  intro a b h
  funext n
  ext u
  rw [← applySeries_single a u n, ← applySeries_single b u n, h]

/-- Multiplication by `ℏ` on formal series of vectors: the coefficients move up by one degree. -/
def shift (v : ℕ → V) : ℕ → V :=
  fun n => Nat.casesOn n 0 v

@[simp] theorem shift_zero (v : ℕ → V) : shift v 0 = 0 := rfl

@[simp] theorem shift_succ (v : ℕ → V) (n : ℕ) : shift v (n + 1) = v n := rfl

/-- The action of a series of linear maps commutes with multiplication by `ℏ`. -/
theorem applySeries_shift (a : ℕ → (V →ₗ[k] W)) (v : ℕ → V) :
    applySeries a (shift v) = shift (applySeries a v) := by
  funext n
  rcases n with _ | n
  · simp [applySeries_zero]
  · rw [applySeries_apply, Finset.Nat.sum_antidiagonal_succ']
    simp [applySeries_apply]

/-- A formal series of vectors is its constant term plus `ℏ` times the series of its higher
coefficients. -/
theorem eq_single_add_shift (v : ℕ → V) :
    v = Pi.single 0 (v 0) + shift (fun n => v (n + 1)) := by
  funext n
  rcases n with _ | n <;> simp

/-- An additive, `k`-homogeneous map from `V[[ℏ]]` to `W[[ℏ]]` that commutes with multiplication
by `ℏ` is the action of exactly one series of linear maps. -/
theorem existsUnique_applySeries (F : (ℕ → V) → (ℕ → W))
    (hadd : ∀ v w, F (v + w) = F v + F w) (hsmul : ∀ (c : k) (v : ℕ → V), F (c • v) = c • F v)
    (hshift : ∀ v, F (shift v) = shift (F v)) :
    ∃! a : ℕ → (V →ₗ[k] W), ∀ v, F v = applySeries a v := by
  let a : ℕ → (V →ₗ[k] W) := fun i =>
    { toFun := fun u => F (Pi.single 0 u) i
      map_add' := fun u u' => by rw [Pi.single_add, hadd]; rfl
      map_smul' := fun c u => by rw [Pi.single_smul, hsmul]; rfl }
  have key : ∀ (n : ℕ) (v : ℕ → V), F v n = applySeries a v n := by
    intro n
    induction n with
    | zero =>
      intro v
      have h := congrFun (congrArg F (eq_single_add_shift v)) 0
      rw [hadd, hshift] at h
      rw [h, applySeries_zero]
      simp [a]
    | succ n ih =>
      intro v
      have h := congrFun (congrArg F (eq_single_add_shift v)) (n + 1)
      rw [hadd, hshift] at h
      rw [h, applySeries_apply, Finset.Nat.sum_antidiagonal_succ', Pi.add_apply, shift_succ, ih]
      rfl
  refine ⟨a, fun v => funext fun n => key n v, fun b hb => ?_⟩
  apply applySeries_injective
  funext v
  rw [← hb v]
  exact funext fun n => key n v

/-- The series of scalar endomorphisms of `V` given by a power series with coefficients in `k`:
multiplication by that power series on `V[[ℏ]]`. -/
noncomputable def scalar (V : Type*) [AddCommGroup V] [Module k V] (c : PowerSeries k) :
    ℕ → (V →ₗ[k] V) :=
  fun n => PowerSeries.coeff n c • LinearMap.id

/-- Series of scalars commute with every series of linear maps. -/
theorem comp_scalar (a : ℕ → (V →ₗ[k] W)) (c : PowerSeries k) :
    comp a (scalar V c) = comp (scalar W c) a := by
  funext n
  rw [comp_apply, comp_apply, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun p _ => ?_
  ext u
  simp [scalar]

/-- The action of a series of linear maps commutes with multiplication by every power series of
scalars: it is linear over `k[[ℏ]]`. -/
theorem applySeries_scalar (a : ℕ → (V →ₗ[k] W)) (c : PowerSeries k) (v : ℕ → V) :
    applySeries a (applySeries (scalar V c) v) = applySeries (scalar W c) (applySeries a v) := by
  rw [← applySeries_comp, comp_scalar, applySeries_comp]

/-- Multiplication by the power series `X` is multiplication by `ℏ`. -/
theorem applySeries_scalar_X (v : ℕ → V) :
    applySeries (scalar V (PowerSeries.X : PowerSeries k)) v = shift v := by
  funext n
  rcases n with _ | n
  · simp [applySeries_zero, scalar]
  · rw [applySeries_apply, Finset.Nat.sum_antidiagonal_succ, Finset.sum_eq_single (0, n)]
    · simp [scalar, PowerSeries.coeff_X]
    · rintro ⟨i, j⟩ hij hne
      have hi : i ≠ 0 := by
        rintro rfl
        simp only [mem_antidiagonal, zero_add] at hij
        exact hne (by rw [hij])
      simp [scalar, PowerSeries.coeff_X, hi]
    · intro h
      simp at h

/-- Over a domain, when `V` has no torsion, multiplication of a nonzero formal series of vectors
of `V` by a nonzero power series of scalars is not zero: `V[[ℏ]]` has no torsion over `k[[ℏ]]`. -/
theorem applySeries_scalar_eq_zero_iff [IsDomain k] [Module.IsTorsionFree k V]
    (c : PowerSeries k) (v : ℕ → V) :
    applySeries (scalar V c) v = 0 ↔ c = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_contra hne
    rw [not_or] at hne
    obtain ⟨hc, hv⟩ := hne
    have hc' : ∃ m, PowerSeries.coeff m c ≠ 0 := by
      by_contra hall
      exact hc (PowerSeries.ext fun m => by simpa using not_exists.1 hall m)
    have hv' : ∃ n, v n ≠ 0 := by
      by_contra hall
      exact hv (funext fun n => by simpa using not_exists.1 hall n)
    classical
    let m := Nat.find hc'
    let n := Nat.find hv'
    have hm : PowerSeries.coeff m c ≠ 0 := Nat.find_spec hc'
    have hn : v n ≠ 0 := Nat.find_spec hv'
    have h1 := congrFun h (m + n)
    rw [applySeries_apply, Finset.sum_eq_single (m, n)] at h1
    · have h2 : PowerSeries.coeff m c • v n = 0 := by simpa [scalar] using h1
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact hm h3
      · exact hn h3
    · rintro ⟨i, j⟩ hij hne
      rw [mem_antidiagonal] at hij
      simp only at hij
      by_cases hi : i < m
      · have : PowerSeries.coeff i c = 0 := by
          by_contra h0
          exact Nat.find_min hc' hi h0
        simp [scalar, this]
      · have hj : j < n := by
          rcases Nat.lt_or_ge j n with hj | hj
          · exact hj
          · exfalso
            have : i = m ∧ j = n := by omega
            exact hne (by rw [this.1, this.2])
        have : v j = 0 := by
          by_contra h0
          exact Nat.find_min hv' hj h0
        simp [this]
    · intro hmem
      exact absurd (mem_antidiagonal.2 (rfl : (m, n).1 + (m, n).2 = m + n)) hmem
  · rintro (rfl | rfl)
    · funext n
      simp [applySeries, scalar]
    · funext n
      simp [applySeries]

/-- A series of linear maps with a two-sided inverse has a bijective constant term. -/
theorem bijective_of_inverse {f : ℕ → (V →ₗ[k] W)} {f' : ℕ → (W →ₗ[k] V)}
    (h₁ : comp f' f = const LinearMap.id) (h₂ : comp f f' = const LinearMap.id) :
    Function.Bijective (f 0) := by
  have e₁ : f' 0 ∘ₗ f 0 = LinearMap.id := by
    have h := congrFun h₁ 0
    simpa [comp_apply] using h
  have e₂ : f 0 ∘ₗ f' 0 = LinearMap.id := by
    have h := congrFun h₂ 0
    simpa [comp_apply] using h
  refine ⟨fun u u' huu' => ?_, fun w => ⟨f' 0 w, ?_⟩⟩
  · have h := congrArg (f' 0) huu'
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, e₁] at h
    exact h
  · rw [← LinearMap.comp_apply, e₂]
    rfl

/-- A series of linear maps whose constant term is bijective has a two-sided inverse. -/
theorem exists_inverse_of_bijective (f : ℕ → (V →ₗ[k] W)) (h : Function.Bijective (f 0)) :
    ∃ f' : ℕ → (W →ₗ[k] V),
      comp f' f = const LinearMap.id ∧ comp f f' = const LinearMap.id := by
  let e : V ≃ₗ[k] W := LinearEquiv.ofBijective (f 0) h
  have he₁ : e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id := by
    ext u
    simp
  have he₂ : e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id := by
    ext w
    simp
  let A : PowerSeries (Module.End k V) := PowerSeries.mk fun n => e.symm.toLinearMap ∘ₗ f n
  have hA : ofSeries A = comp (const e.symm.toLinearMap) f := by
    rw [const_comp]
    funext n
    simp [ofSeries, A]
  have hA0 : PowerSeries.constantCoeff A = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact he₁
  have hunit : IsUnit A := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hA0]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hunit
  have hBA : (↑u⁻¹ : PowerSeries (Module.End k V)) * A = 1 := by
    rw [← hu]
    exact u.inv_mul
  have hAB : A * (↑u⁻¹ : PowerSeries (Module.End k V)) = 1 := by
    rw [← hu]
    exact u.mul_inv
  have hf : f = comp (const e.toLinearMap) (ofSeries A) := by
    rw [hA, ← comp_assoc, const_comp_const, he₂, const_id_comp]
  refine ⟨comp (ofSeries (↑u⁻¹ : PowerSeries (Module.End k V))) (const e.symm.toLinearMap), ?_, ?_⟩
  · rw [comp_assoc, ← hA, ← ofSeries_mul, hBA, ofSeries_one]
  · rw [hf, comp_assoc, ← comp_assoc (ofSeries A), ← ofSeries_mul, hAB, ofSeries_one,
      const_id_comp, const_comp_const, he₂]

/-- The power series of scalars `1` is the identity series. -/
theorem scalar_one : scalar V (1 : PowerSeries k) = const LinearMap.id := by
  funext n
  rcases n with _ | n
  · simp [scalar]
  · simp [scalar, PowerSeries.coeff_one]

theorem scalar_zero : scalar V (0 : PowerSeries k) = 0 := by
  funext n
  simp [scalar]

theorem scalar_add (c d : PowerSeries k) : scalar V (c + d) = scalar V c + scalar V d := by
  funext n
  simp [scalar, add_smul]

/-- The product of power series of scalars is the composite of the series of scalar maps. -/
theorem scalar_mul (c d : PowerSeries k) : scalar V (c * d) = comp (scalar V c) (scalar V d) := by
  funext n
  ext u
  simp [scalar, comp_apply, PowerSeries.coeff_mul, Finset.sum_smul, LinearMap.sum_apply, mul_smul]

/-- A constant power series of scalars is the constant series of a scalar map. -/
theorem scalar_C (c : k) : scalar V (PowerSeries.C c) = const (c • LinearMap.id) := by
  funext n
  rcases n with _ | n
  · simp [scalar]
  · simp [scalar]

/-- The series of scalar maps of a power series is that power series with its coefficients
turned into scalar endomorphisms. -/
theorem ofSeries_map_algebraMap (c : PowerSeries k) :
    ofSeries (c.map (algebraMap k (Module.End k V))) = scalar V c := by
  funext n
  ext u
  simp [ofSeries, scalar, Module.algebraMap_end_apply]

/-- The power series with a given sequence of coefficients has that sequence of coefficients. -/
theorem ofSeries_mk (a : ℕ → (V →ₗ[k] V)) : ofSeries (PowerSeries.mk a) = a := by
  funext n
  rw [ofSeries_apply, PowerSeries.coeff_mk]

/-- A series of linear maps sends the zero series to zero. -/
theorem applySeries_zero_right (a : ℕ → (V →ₗ[k] W)) : applySeries a (0 : ℕ → V) = 0 := by
  funext n
  simp [applySeries]

/-- The module `V[[ℏ]]` of formal series `∑ vₙ ℏⁿ` with coefficients in a `k`-module `V`: a formal
series is the sequence of its coefficients.  Series are added coefficient by coefficient, and a
power series of scalars acts on them by the Cauchy product. -/
def Series (V : Type*) : Type _ :=
  ℕ → V

namespace Series

/-- The formal series with a given sequence of coefficients. -/
def mk (a : ℕ → V) : Series V :=
  a

/-- The sequence of coefficients of a formal series of vectors. -/
def coeff (v : Series V) : ℕ → V :=
  v

omit [AddCommGroup V] in
@[ext]
theorem ext {v w : Series V} (h : v.coeff = w.coeff) : v = w :=
  h

omit [AddCommGroup V] in
@[simp] theorem coeff_mk (a : ℕ → V) : (mk a).coeff = a := rfl

omit [AddCommGroup V] in
@[simp] theorem mk_coeff (v : Series V) : mk v.coeff = v := rfl

/-- Formal series of vectors are added coefficient by coefficient. -/
instance instAddCommGroup : AddCommGroup (Series V) :=
  Pi.addCommGroup

@[simp] theorem coeff_add (v w : Series V) : (v + w).coeff = v.coeff + w.coeff := rfl

@[simp] theorem coeff_zero : (0 : Series V).coeff = 0 := rfl

@[simp] theorem coeff_neg (v : Series V) : (-v).coeff = -v.coeff := rfl

@[simp] theorem coeff_sub (v w : Series V) : (v - w).coeff = v.coeff - w.coeff := rfl

/-- A power series of scalars acts on a formal series of vectors by the Cauchy product: the
coefficient of `ℏⁿ` in `c • v` is the sum of the `cᵢ • vⱼ` with `i + j = n`. -/
noncomputable instance instModule : Module (PowerSeries k) (Series V) where
  smul c v := fun n => ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 c • v p.2
  one_smul v := by
    change applySeries (scalar V (1 : PowerSeries k)) v.coeff = v.coeff
    rw [scalar_one, applySeries_const_id]
  mul_smul c d v := by
    change applySeries (scalar V (c * d)) v.coeff =
      applySeries (scalar V c) (applySeries (scalar V d) v.coeff)
    rw [scalar_mul, applySeries_comp]
  smul_zero c := applySeries_zero_right (scalar V c)
  smul_add c v w := applySeries_add (scalar V c) v.coeff w.coeff
  add_smul c d v := by
    change applySeries (scalar V (c + d)) v.coeff =
      applySeries (scalar V c) v.coeff + applySeries (scalar V d) v.coeff
    rw [scalar_add, add_applySeries]
  zero_smul v := by
    change applySeries (scalar V (0 : PowerSeries k)) v.coeff = 0
    rw [scalar_zero, zero_applySeries]

theorem coeff_smul (c : PowerSeries k) (v : Series V) :
    (c • v).coeff = applySeries (scalar V c) v.coeff :=
  rfl

/-- The coefficients of the product of a power series of scalars and a formal series of
vectors. -/
theorem coeff_smul_apply (c : PowerSeries k) (v : Series V) (n : ℕ) :
    (c • v).coeff n = ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 c • v.coeff p.2 := by
  rw [coeff_smul, applySeries_apply]
  simp [scalar]

/-- The variable `X` acts as multiplication by `ℏ`. -/
theorem coeff_X_smul (v : Series V) :
    ((PowerSeries.X : PowerSeries k) • v).coeff = shift v.coeff :=
  applySeries_scalar_X v.coeff

/-- A constant power series acts coefficient by coefficient. -/
theorem coeff_C_smul (c : k) (v : Series V) :
    ((PowerSeries.C c : PowerSeries k) • v).coeff = c • v.coeff := by
  rw [coeff_smul, scalar_C, applySeries_const]
  rfl

/-- The `k[[ℏ]]`-linear map from `V[[ℏ]]` to `W[[ℏ]]` given by a series of linear maps. -/
noncomputable def ofHom (a : ℕ → (V →ₗ[k] W)) : Series V →ₗ[PowerSeries k] Series W where
  toFun v := mk (applySeries a v.coeff)
  map_add' v w := Series.ext (applySeries_add a v.coeff w.coeff)
  map_smul' c v := Series.ext (applySeries_scalar a c v.coeff)

@[simp] theorem coeff_ofHom (a : ℕ → (V →ₗ[k] W)) (v : Series V) :
    (ofHom a v).coeff = applySeries a v.coeff :=
  rfl

theorem ofHom_comp (b : ℕ → (W →ₗ[k] Z)) (a : ℕ → (V →ₗ[k] W)) :
    ofHom (comp b a) = ofHom b ∘ₗ ofHom a :=
  LinearMap.ext fun v => Series.ext (applySeries_comp b a v.coeff)

theorem ofHom_const_id : ofHom (const (LinearMap.id : V →ₗ[k] V)) = LinearMap.id :=
  LinearMap.ext fun v => Series.ext (applySeries_const_id v.coeff)

theorem ofHom_add (a b : ℕ → (V →ₗ[k] W)) : ofHom (a + b) = ofHom a + ofHom b :=
  LinearMap.ext fun v => Series.ext (add_applySeries a b v.coeff)

theorem ofHom_zero : ofHom (0 : ℕ → (V →ₗ[k] W)) = 0 :=
  LinearMap.ext fun v => Series.ext (zero_applySeries v.coeff)

theorem ofHom_smul (c : k) (a : ℕ → (V →ₗ[k] W)) :
    ofHom (c • a) = (PowerSeries.C c : PowerSeries k) • ofHom a :=
  LinearMap.ext fun v => Series.ext (by
    rw [LinearMap.smul_apply, coeff_C_smul, coeff_ofHom, coeff_ofHom, smul_applySeries])

/-- A series of linear maps is determined by its `k[[ℏ]]`-linear map. -/
theorem ofHom_injective :
    Function.Injective (ofHom : (ℕ → (V →ₗ[k] W)) → Series V →ₗ[PowerSeries k] Series W) := by
  intro a b h
  apply applySeries_injective
  funext v
  exact congrArg coeff (LinearMap.congr_fun h (mk v))

/-- Every `k[[ℏ]]`-linear map from `V[[ℏ]]` to `W[[ℏ]]` is given by a series of linear maps. -/
theorem ofHom_surjective :
    Function.Surjective (ofHom : (ℕ → (V →ₗ[k] W)) → Series V →ₗ[PowerSeries k] Series W) := by
  intro F
  obtain ⟨a, ha, -⟩ := existsUnique_applySeries (k := k) (fun v => (F (mk v)).coeff)
    (fun v w => by
      have h : (mk (v + w) : Series V) = mk v + mk w := rfl
      rw [h, map_add, coeff_add])
    (fun c v => by
      have h : (mk (c • v) : Series V) = (PowerSeries.C c : PowerSeries k) • mk v :=
        Series.ext (coeff_C_smul c (mk v)).symm
      rw [h, map_smul, coeff_C_smul])
    (fun v => by
      have h : (mk (shift v) : Series V) = (PowerSeries.X : PowerSeries k) • mk v :=
        Series.ext (coeff_X_smul (mk v)).symm
      rw [h, map_smul, coeff_X_smul])
  exact ⟨a, LinearMap.ext fun v => Series.ext (ha v.coeff).symm⟩

/-- The ring of power series over the endomorphism ring of `V` is the ring of `k[[ℏ]]`-linear
endomorphisms of `V[[ℏ]]`. -/
noncomputable def endEquiv :
    PowerSeries (Module.End k V) ≃+* Module.End (PowerSeries k) (Series V) :=
  RingEquiv.ofBijective
    ({ toFun := fun a => ofHom (ofSeries a)
       map_one' := by rw [ofSeries_one, ofHom_const_id]; rfl
       map_mul' := fun a b => by rw [ofSeries_mul, ofHom_comp]; rfl
       map_zero' := by rw [ofSeries_zero, ofHom_zero]
       map_add' := fun a b => by rw [ofSeries_add, ofHom_add] } :
      PowerSeries (Module.End k V) →+* Module.End (PowerSeries k) (Series V))
    ⟨fun a b h => ofSeries_injective (ofHom_injective h), fun F => by
      obtain ⟨a, rfl⟩ := ofHom_surjective F
      exact ⟨PowerSeries.mk a, congrArg ofHom (ofSeries_mk a)⟩⟩

theorem endEquiv_apply (a : PowerSeries (Module.End k V)) :
    endEquiv a = ofHom (ofSeries a) :=
  rfl

/-- Multiplying a power series of endomorphisms by a scalar of `k` multiplies the
`k[[ℏ]]`-linear endomorphism of `V[[ℏ]]` by the constant power series. -/
theorem endEquiv_smul (c : k) (a : PowerSeries (Module.End k V)) :
    endEquiv (c • a) = (PowerSeries.C c : PowerSeries k) • endEquiv a := by
  rw [endEquiv_apply, endEquiv_apply, ofSeries_smul, ofHom_smul]

/-- A power series of scalars, its coefficients turned into scalar endomorphisms of `V`, is the
multiplication by that power series on `V[[ℏ]]`. -/
theorem endEquiv_map_algebraMap (c : PowerSeries k) :
    endEquiv (PowerSeries.map (algebraMap k (Module.End k V)) c) =
      algebraMap (PowerSeries k) (Module.End (PowerSeries k) (Series V)) c := by
  refine LinearMap.ext fun v => Series.ext ?_
  rw [endEquiv_apply, coeff_ofHom, ofSeries_map_algebraMap, Module.algebraMap_end_apply,
    coeff_smul]

/-- The coefficient of `ℏⁿ` of the power series of endomorphisms of a `k[[ℏ]]`-linear
endomorphism `F` of `V[[ℏ]]` sends a vector `u` to the coefficient of `ℏⁿ` of the image under
`F` of the constant series `u`. -/
theorem coeff_endEquiv_symm_apply (F : Module.End (PowerSeries k) (Series V)) (n : ℕ) (u : V) :
    PowerSeries.coeff n (endEquiv.symm F) u = (F (mk (Pi.single 0 u))).coeff n := by
  obtain ⟨a, rfl⟩ := (endEquiv (k := k) (V := V)).surjective F
  rw [RingEquiv.symm_apply_apply, endEquiv_apply, coeff_ofHom, coeff_mk, applySeries_single,
    ofSeries_apply]

end Series

end FormalHom

namespace PowerSeries

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The extension of an algebra homomorphism `θ : A → B⟦X⟧` over `k` sends a power series of
scalars to itself. -/
theorem extend_map_algebraMap (θ : A →ₐ[k] PowerSeries B) (r : PowerSeries k) :
    extend θ.toRingHom (map (algebraMap k A) r) = map (algebraMap k B) r := by
  ext1 n
  rw [coeff_extend, Finset.sum_eq_single (n, 0)]
  · simp [coeff_map, PowerSeries.algebraMap_apply]
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      rintro rfl
      simp only [mem_antidiagonal, add_zero] at hab
      exact hne (by rw [hab])
    simp [coeff_map, PowerSeries.algebraMap_apply, coeff_C, hb]
  · intro h
    simp at h

end PowerSeries
