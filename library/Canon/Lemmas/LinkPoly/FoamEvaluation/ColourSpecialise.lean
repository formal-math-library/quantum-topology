/-
The weights of coloured foams under a change of the coefficients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsSquare

/-!
# Colour weights at a change of coefficients

A homomorphism `g` from integral polynomials to a field that keeps the variables apart extends to
the rational functions with a denominator that it does not annihilate.  The weights of coloured
foams are signs times powers of differences of variables, so they are among these functions and
their values are not zero.  So a statement on colour matrices may be tested with coefficients
modulo a prime.

* `GlFoam.RatFunInt`: the rational functions with integer coefficients.
* `GlFoam.specialisable`, `GlFoam.specialValue`: the rational functions and their values.
* `GlFoam.IsSpecialUnit`: such a function with a value different from zero.
* `GlFoam.FoamBetween.isSpecialUnit_transferWeight`: weights are of this kind.
* `GlFoam.coefficientHom`: polynomials over other coefficients.
* `GlFoam.modPrimeHom`: reduction of the coefficients modulo a prime.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

/-- The rational functions with integer coefficients in one variable for each pigment. -/
abbrev RatFunInt (N : ℕ) : Type := FractionRing (MvPolynomial (Fin N) ℤ)

variable {N : ℕ} {L : Type*} [Field L] (g : MvPolynomial (Fin N) ℤ →+* L)

/-- The rational functions with a denominator that the homomorphism does not annihilate. -/
noncomputable def specialisable : Subring (RatFunInt N) where
  carrier := {x | ∃ a b, g b ≠ 0 ∧ x * (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) b =
      (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) a}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  mul_mem' := by
    rintro x y ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    exact ⟨a * a', b * b', by simp [hb, hb'], by rw [map_mul, map_mul, ← h, ← h']; ring⟩
  add_mem' := by
    rintro x y ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    exact ⟨a * b' + a' * b, b * b', by simp [hb, hb'],
      by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring⟩
  neg_mem' := by
    rintro x ⟨a, b, hb, h⟩
    exact ⟨-a, b, hb, by rw [map_neg, ← h]; ring⟩

open Classical in
/-- The value of a rational function at the homomorphism, and `0` where it has none. -/
noncomputable def specialValue (x : (RatFunInt N)) : L :=
  if h : ∃ a b, g b ≠ 0 ∧ x * (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) b =
      (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) a then g h.choose / g
      h.choose_spec.choose else 0

/-- A value can be read off any allowed fraction. -/
theorem specialValue_eq {x : (RatFunInt N)} {a b : MvPolynomial (Fin N) ℤ} (hb : g b ≠ 0)
    (h : x * (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) b =
        (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) a) : specialValue g x = g a / g b := by
  have hx : ∃ a b, g b ≠ 0 ∧ x * (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) b =
      (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) a := ⟨a, b, hb, h⟩
  rw [specialValue, dif_pos hx, div_eq_div_iff hx.choose_spec.choose_spec.1 hb, ← map_mul,
    ← map_mul]
  refine congrArg g (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N) ?_)
  have h' := hx.choose_spec.choose_spec.2
  rw [map_mul, map_mul]
  linear_combination (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) hx.choose_spec.choose * h
      - (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) b * h'

/-- A polynomial has a value. -/
theorem algebraMap_mem_specialisable (a : MvPolynomial (Fin N) ℤ) :
    (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) a ∈ specialisable g :=
  ⟨a, 1, by simp, by simp⟩

/-- The value of a polynomial. -/
theorem specialValue_algebraMap (a : MvPolynomial (Fin N) ℤ) : specialValue g
    ((algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) a) = g a := by
  rw [specialValue_eq g (a := a) (b := 1) (by simp) (by simp), map_one, div_one]

/-- The value as a homomorphism. -/
noncomputable def specialiseHom : specialisable g →+* L where
  toFun x := specialValue g x.1
  map_one' := by simpa using specialValue_algebraMap g 1
  map_zero' := by simpa using specialValue_algebraMap g 0
  map_mul' := by
    rintro ⟨x, a, b, hb, h⟩ ⟨y, a', b', hb', h'⟩
    show specialValue g (x * y) = _
    rw [specialValue_eq g hb h, specialValue_eq g hb' h', div_mul_div_comm, ← map_mul, ← map_mul]
    exact specialValue_eq g (by simp [hb, hb']) (by rw [map_mul, map_mul, ← h, ← h']; ring)
  map_add' := by
    rintro ⟨x, a, b, hb, h⟩ ⟨y, a', b', hb', h'⟩
    show specialValue g (x + y) = _
    rw [specialValue_eq g hb h, specialValue_eq g hb' h', div_add_div _ _ hb hb',
      mul_comm (g b) (g a'), ← map_mul, ← map_mul, ← map_mul, ← map_add]
    exact specialValue_eq g (by simp [hb, hb'])
      (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)

variable {g}

/-- Values multiply. -/
theorem specialValue_mul {x y : (RatFunInt N)} (hx : x ∈ specialisable g)
    (hy : y ∈ specialisable g) :
    specialValue g (x * y) = specialValue g x * specialValue g y :=
  (specialiseHom g).map_mul ⟨x, hx⟩ ⟨y, hy⟩

/-- Values of powers. -/
theorem specialValue_pow {x : (RatFunInt N)} (hx : x ∈ specialisable g) (n : ℕ) :
    specialValue g (x ^ n) = specialValue g x ^ n :=
  (specialiseHom g).map_pow ⟨x, hx⟩ n

variable (g)

/-- A rational function with a value different from zero. -/
def IsSpecialUnit (x : (RatFunInt N)) : Prop :=
  x ∈ specialisable g ∧ specialValue g x ≠ 0

variable {g}

namespace IsSpecialUnit

/-- A polynomial with non-zero image. -/
theorem of_polynomial {a : MvPolynomial (Fin N) ℤ} (h : g a ≠ 0) : IsSpecialUnit g
    ((algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) a) :=
  ⟨algebraMap_mem_specialisable g a, by rwa [specialValue_algebraMap]⟩

/-- The function one. -/
theorem one : IsSpecialUnit g (1 : (RatFunInt N)) := by
  simpa using of_polynomial (g := g) (a := 1) (by simp)

/-- Minus one. -/
theorem neg_one : IsSpecialUnit g (-1 : (RatFunInt N)) := by
  simpa using of_polynomial (g := g) (a := -1) (by simp)

/-- A product. -/
theorem mul {x y : (RatFunInt N)} (hx : IsSpecialUnit g x) (hy : IsSpecialUnit g y) :
    IsSpecialUnit g (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [specialValue_mul hx.1 hy.1]; exact mul_ne_zero hx.2 hy.2⟩

/-- An inverse. -/
theorem inv {x : (RatFunInt N)} (hx : IsSpecialUnit g x) : IsSpecialUnit g x⁻¹ := by
  obtain ⟨⟨a, b, hb, h⟩, hne⟩ := hx
  rw [specialValue_eq g hb h, div_ne_zero_iff] at hne
  have ha : (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) a ≠ 0 := fun e => hne.1 (by
    rw [(map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 e, map_zero])
  have h' : x⁻¹ * (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) a =
      (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) b := by
    rw [← h, inv_mul_cancel_left₀]
    rintro rfl
    exact ha (by simpa using h.symm)
  exact ⟨⟨b, a, hne.1, h'⟩,
    by rw [specialValue_eq g hne.1 h']; exact div_ne_zero hne.2 hne.1⟩

/-- A quotient. -/
theorem div {x y : (RatFunInt N)} (hx : IsSpecialUnit g x) (hy : IsSpecialUnit g y) :
    IsSpecialUnit g (x / y) :=
  div_eq_mul_inv x y ▸ hx.mul hy.inv

/-- A natural power. -/
theorem pow {x : (RatFunInt N)} (hx : IsSpecialUnit g x) : ∀ n : ℕ, IsSpecialUnit g (x ^ n)
  | 0 => by simpa using one
  | n + 1 => by simpa [pow_succ] using (pow hx n).mul hx

/-- An integral power. -/
theorem zpow {x : (RatFunInt N)} (hx : IsSpecialUnit g x) : ∀ n : ℤ, IsSpecialUnit g (x ^ n)
  | Int.ofNat n => by simpa using hx.pow n
  | Int.negSucc n => by simpa using (hx.pow (n + 1)).inv

/-- A finite product. -/
theorem prod {ι : Type*} (s : Finset ι) {u : ι → (RatFunInt N)}
    (h : ∀ i ∈ s, IsSpecialUnit g (u i)) :
    IsSpecialUnit g (∏ i ∈ s, u i) :=
  Finset.prod_induction u (IsSpecialUnit g) (fun _ _ => mul) one h

end IsSpecialUnit

variable (hg : Function.Injective fun i : Fin N => g (MvPolynomial.X i))
include hg

/-- A difference of two variables. -/
theorem isSpecialUnit_sub {i j : Fin N} (hij : i ≠ j) :
    IsSpecialUnit g
        ((algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N))
        (MvPolynomial.X i - MvPolynomial.X j)) :=
  IsSpecialUnit.of_polynomial (by rw [map_sub, sub_ne_zero]; exact fun e => hij (hg e))

/-- The weight of a colouring. -/
theorem Colouring.isSpecialUnit_colourWeight {α : Type} [DecidableEq α] {F : Foam α}
    (c : Colouring N F) : IsSpecialUnit g (c.colourWeight) := by
  refine ((IsSpecialUnit.neg_one).zpow _).div (IsSpecialUnit.prod _ fun p hp => ?_)
  exact (isSpecialUnit_sub hg (Finset.mem_filter.1 hp).2.ne).zpow _

/-- The square weight of a colouring. -/
theorem Colouring.isSpecialUnit_squareWeight {α : Type} [DecidableEq α] {F : Foam α}
    (c : Colouring N F) : IsSpecialUnit g c.squareWeight :=
  IsSpecialUnit.prod _ fun _ hp =>
    (isSpecialUnit_sub hg (Finset.mem_filter.1 hp).2.ne).zpow _

namespace FoamBetween

variable {Γ Γ' : PlaneWeb}

/-- A lower factor over a fillable colouring. -/
theorem isSpecialUnit_lowerWeight (F : FoamBetween PlaneWeb.empty Γ)
    (c : Colouring N F.toFoam) (hγ : IsFillable (F.topPigments c)) :
    IsSpecialUnit g (lowerWeight F c) := by
  rw [lowerWeight, dif_pos hγ]
  exact (Colouring.isSpecialUnit_colourWeight hg _).div
    (Colouring.isSpecialUnit_colourWeight hg _)

/-- An upper factor over a fillable colouring. -/
theorem isSpecialUnit_upperWeight (G : FoamBetween Γ PlaneWeb.empty)
    (c : Colouring N G.toFoam) (hγ : IsFillable (G.bottomPigments c)) :
    IsSpecialUnit g (upperWeight G c) := by
  rw [upperWeight, dif_pos hγ]
  exact Colouring.isSpecialUnit_colourWeight hg _

/-- The number of a fillable colouring of a web. -/
theorem isSpecialUnit_webSquare {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : IsFillable γ) : IsSpecialUnit g (webSquare γ) := by
  rw [webSquare, dif_pos hγ]
  exact ((isSpecialUnit_lowerWeight hg _ _ ((filling γ hγ).2.2.2.symm ▸ hγ)).pow 2).div
    (Colouring.isSpecialUnit_squareWeight hg _)

/-- **A transfer weight between fillable colourings.** -/
theorem isSpecialUnit_transferWeight (W : FoamBetween Γ Γ')
    (cW : Colouring N W.toFoam) (hb : IsFillable (W.bottomPigments cW))
    (ht : IsFillable (W.topPigments cW)) : IsSpecialUnit g (transferWeight W cW) := by
  rw [transferWeight, dif_pos ht]
  refine (isSpecialUnit_upperWeight hg _ _ ?_).div (isSpecialUnit_upperWeight hg _ _ ?_)
  · rw [bottomPigments_stack, (restrict_glueColouring W _ _ _ _).1]
    exact hb
  · rw [← topPigments_lowerColouring, (filling _ ht).2.2.2]
    exact ht

/-- Every transfer weight has a value. -/
theorem transferWeight_mem_specialisable (W : FoamBetween Γ Γ')
    (cW : Colouring N W.toFoam) : transferWeight W cW ∈ specialisable g := by
  by_cases ht : IsFillable (W.topPigments cW)
  · rw [transferWeight, dif_pos ht]
    by_cases hb : IsFillable (W.bottomPigments cW)
    · have := (isSpecialUnit_transferWeight hg W cW hb ht).1
      rwa [transferWeight, dif_pos ht] at this
    · rw [upperWeight, dif_neg, zero_div]
      · exact zero_mem _
      · rwa [bottomPigments_stack, (restrict_glueColouring W _ _ _ _).1]
  · rw [transferWeight, dif_neg ht]
    exact zero_mem _

/-- Every entry of a colour matrix has a value. -/
theorem colourMatrix_mem_specialisable (W : FoamBetween Γ Γ')
    (γ : Fin Γ.numEdges → Finset (Fin N)) (γ' : Fin Γ'.numEdges → Finset (Fin N)) :
    colourMatrix N W γ γ' ∈ specialisable g :=
  sum_mem fun c _ => mul_mem (algebraMap_mem_specialisable g _)
    (transferWeight_mem_specialisable hg W c)

end FoamBetween

omit hg

/-- A homomorphism of polynomials with coefficients in `k`, on integral polynomials. -/
noncomputable def coefficientHom {k : Type*} [CommRing k] (f : MvPolynomial (Fin N) k →+* L) :
    MvPolynomial (Fin N) ℤ →+* L :=
  f.comp (MvPolynomial.map (Int.castRingHom k))

/-- Its values at the variables. -/
@[simp]
theorem coefficientHom_X {k : Type*} [CommRing k] (f : MvPolynomial (Fin N) k →+* L) (i : Fin N) :
    coefficientHom f (MvPolynomial.X i) = f (MvPolynomial.X i) :=
  congrArg f (MvPolynomial.map_X _ i)

/-- An injective homomorphism keeps the variables apart. -/
theorem injective_coefficientHom_X {k : Type*} [CommRing k] [Nontrivial k]
    {f : MvPolynomial (Fin N) k →+* L} (hf : Function.Injective f) :
    Function.Injective fun i : Fin N => coefficientHom f (MvPolynomial.X i) := fun i j h => by
  simp only [coefficientHom_X] at h
  exact MvPolynomial.X_injective (hf h)

/-- With integral coefficients a rational function is its own value. -/
theorem specialValue_coefficientHom_algebraMap (x : RatFunInt N) :
    specialValue (coefficientHom (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N))) x = x := by
  obtain ⟨a, b, hb, h⟩ :=
    IsFractionRing.div_surjective (MvPolynomial (Fin N) ℤ) (K := RatFunInt N) x
  have e : ∀ p : MvPolynomial (Fin N) ℤ,
      coefficientHom (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) p =
        algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) p := fun p => by
    rw [coefficientHom, show Int.castRingHom ℤ = RingHom.id ℤ from RingHom.ext_int _ _]
    exact congrArg (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)) (MvPolynomial.map_id p)
  have hb' : algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hb)
  rw [← h, specialValue_eq _ (a := a) (b := b) (by rwa [e]) (div_mul_cancel₀ _ hb'), e, e]

/-- A root of a quotient of functions of this kind is one of them, if it has a value. -/
theorem IsSpecialUnit.of_sq {g : MvPolynomial (Fin N) ℤ →+* L} {x a b c : RatFunInt N}
    (hx : x ∈ specialisable g) (ha : IsSpecialUnit g a) (hb : IsSpecialUnit g b)
    (hc : IsSpecialUnit g c) (h : x ^ 2 * a = b * c) : IsSpecialUnit g x := by
  refine ⟨hx, fun h0 => (hb.mul hc).2 ?_⟩
  rw [← h, specialValue_mul (pow_mem hx 2) ha.1, specialValue_pow hx, h0]
  simp

/-- The values in an equation for the square of a function. -/
theorem specialValue_sq {g : MvPolynomial (Fin N) ℤ →+* L} {x a b c : RatFunInt N}
    (hx : x ∈ specialisable g) (ha : IsSpecialUnit g a) (hb : IsSpecialUnit g b)
    (hc : IsSpecialUnit g c) (h : x ^ 2 * a = b * c) :
    specialValue g x ^ 2 * specialValue g a = specialValue g b * specialValue g c := by
  rw [← specialValue_pow hx, ← specialValue_mul (pow_mem hx 2) ha.1, h,
    specialValue_mul hb.1 hc.1]

/-- Reduction of the coefficients modulo a prime, into rational functions. -/
noncomputable def modPrimeHom (N p : ℕ) [Fact p.Prime] :
    MvPolynomial (Fin N) ℤ →+* FractionRing (MvPolynomial (Fin N) (ZMod p)) :=
  coefficientHom
    (algebraMap (MvPolynomial (Fin N) (ZMod p)) (FractionRing (MvPolynomial (Fin N) (ZMod p))))

/-- The reduction keeps the variables apart. -/
theorem injective_modPrimeHom_X (N p : ℕ) [Fact p.Prime] :
    Function.Injective fun i : Fin N => modPrimeHom N p (MvPolynomial.X i) := fun i j h => by
  exact injective_coefficientHom_X (IsFractionRing.injective _ _) h

end GlFoam
