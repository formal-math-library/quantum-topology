import Canon.Lemmas.TensorCat.CStarModels
import Canon.Lemmas.TensorCat.SignedLine
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Spectral radii of `f† ∘ f` in some dagger categories

For a multiple of the identity of a non-zero object the spectral radius of `f† ∘ f` is the square of
the absolute value of the factor.

Let `B` be a `*`-algebra over `ℂ` and `φ` a homomorphism from `B` to the functions on a set, such
that every element whose function vanishes nowhere is invertible. In the category with one object
and `B` as its endomorphisms the spectral radius of `f† ∘ f` is the square of the supremum of
`|φ f|`. Such suprema satisfy the laws of a C*-norm, apart from finiteness, definiteness and
completeness, and there are algebras for which only one of these three laws fails.

## Main definitions

* `FurtherNotions.FunctionAlgebra.FinitelyValued`: the sequences with finitely many values.
* `FurtherNotions.FunctionAlgebra.Dual`: the dual numbers over `ℂ`, with conjugated coefficients.

## Main results

* `FurtherNotions.FunctionAlgebra.spectralRadius_rpow`: the formula for algebras with a homomorphism to
  functions.
* `FurtherNotions.FunctionAlgebra.cstarNorm_laws`: the laws of the supremum.
* `FurtherNotions.FunctionAlgebra.spectralRadius_rpow_signedLine`: the formula for the two lines with
  signed conjugation.
-/

universe v u

open CategoryTheory TensorCat Filter Topology
open scoped ENNReal NNReal

namespace FurtherNotions.FunctionAlgebra

/-- The spectral radius of `f† ∘ f` for a multiple `f` of the identity of a non-zero object. -/
theorem spectralRadius_smul_id {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] {X : C} (hX : 𝟙 X ≠ 0) (z : ℂ) :
    spectralRadius ℂ (End.of ((z • 𝟙 X) ≫ DaggerCategory.dagger (z • 𝟙 X))) = ‖z‖ₑ ^ 2 := by
  have : Nontrivial (End X) := ⟨⟨1, 0, hX⟩⟩
  have h : End.of ((z • 𝟙 X) ≫ DaggerCategory.dagger (z • 𝟙 X)) =
      algebraMap ℂ (End X) (starRingEnd ℂ z * z) := by
    rw [map_smulₛₗ, DaggerCategory.dagger_id, Linear.comp_smul, Category.comp_id, smul_smul]
    rfl
  unfold spectralRadius
  rw [h, spectrum.scalar_eq, iSup_singleton, ← enorm_eq_nnnorm, enorm_mul, RCLike.enorm_conj, sq]

variable {ι : Type*}

/-- The supremum of the absolute values of a function is subadditive. -/
theorem iSup_enorm_add_le (a b : ι → ℂ) :
    ⨆ i, ‖a i + b i‖ₑ ≤ (⨆ i, ‖a i‖ₑ) + ⨆ i, ‖b i‖ₑ :=
  iSup_le fun i => (enorm_add_le _ _).trans
    (add_le_add (le_iSup (fun i => ‖a i‖ₑ) i) (le_iSup (fun i => ‖b i‖ₑ) i))

/-- The supremum of the absolute values of a function is homogeneous. -/
theorem iSup_enorm_smul (z : ℂ) (a : ι → ℂ) : ⨆ i, ‖z * a i‖ₑ = ‖z‖ₑ * ⨆ i, ‖a i‖ₑ := by
  simp only [enorm_mul, ENNReal.mul_iSup]

/-- The supremum of the absolute values of a function is submultiplicative. -/
theorem iSup_enorm_mul_le (a b : ι → ℂ) :
    ⨆ i, ‖a i * b i‖ₑ ≤ (⨆ i, ‖a i‖ₑ) * ⨆ i, ‖b i‖ₑ :=
  iSup_le fun i => (enorm_mul _ _).trans_le
    (mul_le_mul' (le_iSup (fun i => ‖a i‖ₑ) i) (le_iSup (fun i => ‖b i‖ₑ) i))

variable {B : Type u} [Ring B] [Algebra ℂ B]

/-- If elements whose function vanishes nowhere are invertible, then the spectrum of an element is
the set of values of its function. -/
theorem spectrum_eq_range (φ : B →ₐ[ℂ] (ι → ℂ)) (hφ : ∀ b, (∀ i, φ b i ≠ 0) → IsUnit b) (b : B) :
    spectrum ℂ b = Set.range (φ b) := by
  ext z
  rw [spectrum.mem_iff]
  constructor
  · intro h
    by_contra hz
    refine h (hφ _ fun i hi => hz ⟨i, ?_⟩)
    rw [map_sub, AlgHom.commutes, Pi.sub_apply, sub_eq_zero] at hi
    exact hi.symm
  · rintro ⟨i, rfl⟩ h
    have h1 := (h.map φ).map (Pi.evalRingHom (fun _ : ι => ℂ) i)
    rw [map_sub, AlgHom.commutes] at h1
    exact h1.ne_zero (sub_self _)

/-- The endomorphisms of the object of `OneObject B` are the algebra `B`. -/
def endEquiv (X : OneObject B) : End X ≃ₐ[ℂ] B where
  toFun f := OneObject.toElem (X := X) (Y := X) f
  invFun b := OneObject.ofElem X X b
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' r := (Algebra.algebraMap_eq_smul_one r).symm

variable [StarRing B] [StarModule ℂ B]

/-- The spectral radius of `f† ∘ f` is the square of the supremum of the absolute values of the
function of `f`. -/
theorem spectralRadius_comp_dagger (φ : B →⋆ₐ[ℂ] (ι → ℂ))
    (hφ : ∀ b, (∀ i, φ b i ≠ 0) → IsUnit b) {X Y : OneObject B} (f : X ⟶ Y) :
    spectralRadius ℂ (End.of (f ≫ DaggerCategory.dagger f)) =
      (⨆ i, ‖φ (OneObject.toElem f) i‖ₑ) ^ 2 := by
  have h : spectrum ℂ (End.of (f ≫ DaggerCategory.dagger f)) =
      Set.range (φ (star (OneObject.toElem f) * OneObject.toElem f)) := by
    rw [← AlgEquiv.spectrum_eq (endEquiv X)]
    exact spectrum_eq_range φ.toAlgHom hφ _
  unfold spectralRadius
  rw [h, iSup_range, ENNReal.iSup_pow_of_ne_zero two_ne_zero]
  refine iSup_congr fun i => ?_
  rw [map_mul, map_star, ← enorm_eq_nnnorm]
  change ‖starRingEnd ℂ (φ (OneObject.toElem f) i) * φ (OneObject.toElem f) i‖ₑ = _
  rw [enorm_mul, RCLike.enorm_conj, sq]

/-- The square root of the spectral radius of `f† ∘ f` is the supremum of the absolute values of the
function of `f`. -/
theorem spectralRadius_rpow (φ : B →⋆ₐ[ℂ] (ι → ℂ)) (hφ : ∀ b, (∀ i, φ b i ≠ 0) → IsUnit b)
    {X Y : OneObject B} (f : X ⟶ Y) :
    spectralRadius ℂ (End.of (f ≫ DaggerCategory.dagger f)) ^ (1 / 2 : ℝ) =
      ⨆ i, ‖φ (OneObject.toElem f) i‖ₑ := by
  rw [spectralRadius_comp_dagger φ hφ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The supremum of the absolute values of the function of a morphism has the algebraic laws of a
C*-norm. -/
theorem cstarNorm_laws (φ : B →⋆ₐ[ℂ] (ι → ℂ)) (N : ∀ X Y : OneObject B, (X ⟶ Y) → ℝ≥0∞)
    (hN : ∀ (X Y : OneObject B) (f : X ⟶ Y), N X Y f = ⨆ i, ‖φ (OneObject.toElem f) i‖ₑ) :
    (∀ (X Y : OneObject B) (f g : X ⟶ Y), N X Y (f + g) ≤ N X Y f + N X Y g) ∧
      (∀ (X Y : OneObject B) (z : ℂ) (f : X ⟶ Y), N X Y (z • f) = ‖z‖ₑ * N X Y f) ∧
      (∀ (X Y Z : OneObject B) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g) ∧
      ∀ (X Y : OneObject B) (f : X ⟶ Y),
        N X X (f ≫ DaggerCategory.dagger f) = N X Y f ^ 2 := by
  refine ⟨fun X Y f g => ?_, fun X Y z f => ?_, fun X Y Z f g => ?_, fun X Y f => ?_⟩
  · rw [hN, hN, hN]
    refine le_of_eq_of_le (iSup_congr fun i => ?_) (iSup_enorm_add_le _ _)
    change ‖φ (OneObject.toElem f + OneObject.toElem g) i‖ₑ = _
    rw [map_add]
    rfl
  · rw [hN, hN, ← iSup_enorm_smul]
    refine iSup_congr fun i => ?_
    change ‖φ (z • OneObject.toElem f) i‖ₑ = _
    rw [map_smul]
    rfl
  · rw [hN, hN, hN, mul_comm]
    refine le_of_eq_of_le (iSup_congr fun i => ?_) (iSup_enorm_mul_le _ _)
    change ‖φ (OneObject.toElem g * OneObject.toElem f) i‖ₑ = _
    rw [map_mul]
    rfl
  · rw [hN, hN, ENNReal.iSup_pow_of_ne_zero two_ne_zero]
    refine iSup_congr fun i => ?_
    change ‖φ (star (OneObject.toElem f) * OneObject.toElem f) i‖ₑ = _
    rw [map_mul, map_star]
    change ‖starRingEnd ℂ (φ (OneObject.toElem f) i) * φ (OneObject.toElem f) i‖ₑ = _
    rw [enorm_mul, RCLike.enorm_conj, sq]

/-- A sequence of functions that is Cauchy for the supremum of the absolute values, bounded or not,
converges uniformly. -/
theorem exists_tendsto_iSup_enorm (u : ℕ → ι → ℂ)
    (hu : ∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, ⨆ i, ‖u p i - u q i‖ₑ < ε) :
    ∃ f : ι → ℂ, Tendsto (fun n => ⨆ i, ‖u n i - f i‖ₑ) atTop (𝓝 0) := by
  have hc : ∀ i, ∃ z, Tendsto (fun n => u n i) atTop (𝓝 z) := fun i =>
    cauchySeq_tendsto_of_complete <| EMetric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨n, hn⟩ := hu ε hε
      refine ⟨n, fun p hp q hq => lt_of_le_of_lt ?_ (hn p hp q hq)⟩
      rw [edist_eq_enorm_sub]
      exact le_iSup (fun i => ‖u p i - u q i‖ₑ) i
  choose f hf using hc
  refine ⟨f, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := hu ε hε
  refine ⟨n, fun p hp => iSup_le fun i => le_of_tendsto ((hf i).const_sub (u p i)).enorm ?_⟩
  exact eventually_atTop.2 ⟨n, fun q hq =>
    (le_iSup (fun i => ‖u p i - u q i‖ₑ) i).trans (hn p hp q hq).le⟩

/-! ### Sequences with finitely many values -/

/-- The sequences with finitely many values. -/
def FinitelyValued : StarSubalgebra ℂ (ℕ → ℂ) where
  carrier := {a | (Set.range a).Finite}
  mul_mem' {a b} ha hb := (ha.image2 (· * ·) hb).subset <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, ⟨i, rfl⟩, b i, ⟨i, rfl⟩, rfl⟩
  add_mem' {a b} ha hb := (ha.image2 (· + ·) hb).subset <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, ⟨i, rfl⟩, b i, ⟨i, rfl⟩, rfl⟩
  algebraMap_mem' r := (Set.finite_singleton r).subset <| by
    rintro _ ⟨i, rfl⟩
    rfl
  star_mem' {a} ha := (ha.image star).subset <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, ⟨i, rfl⟩, rfl⟩

/-- A sequence with finitely many values, all of them non-zero, has an inverse of this kind. -/
theorem FinitelyValued.isUnit (b : FinitelyValued) (hb : ∀ i, FinitelyValued.subtype b i ≠ 0) :
    IsUnit b := by
  have hfin : (Set.range (b : ℕ → ℂ)).Finite := b.2
  refine IsUnit.of_mul_eq_one ⟨fun i => (b.1 i)⁻¹, (hfin.image (·⁻¹)).subset ?_⟩ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨b.1 i, ⟨i, rfl⟩, rfl⟩
  · exact Subtype.ext (funext fun i => mul_inv_cancel₀ (hb i))

/-- A sequence with finitely many values is bounded. -/
theorem FinitelyValued.iSup_enorm_ne_top (b : FinitelyValued) : ⨆ i, ‖b.1 i‖ₑ ≠ ∞ := by
  have hfin : (Set.range b.1).Finite := b.2
  obtain ⟨r, hr⟩ := (hfin.image fun z : ℂ => ‖z‖₊).bddAbove
  refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := r)) (iSup_le fun i => ?_)
  exact ENNReal.coe_le_coe.2 (hr ⟨b.1 i, ⟨i, rfl⟩, rfl⟩)

/-- The supremum norm on the sequences with finitely many values is not complete: the sequences
`1, 1/2, …, 1/n, 0, 0, …` converge to a sequence with infinitely many values. -/
theorem FinitelyValued.not_complete : ∃ u : ℕ → FinitelyValued,
    (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, ⨆ i, ‖(u p - u q : FinitelyValued).1 i‖ₑ < ε) ∧
      ∀ f : FinitelyValued, ¬ Tendsto (fun n => ⨆ i, ‖(u n - f : FinitelyValued).1 i‖ₑ) atTop
        (𝓝 0) := by
  have hfin : ∀ n : ℕ, (Set.range fun i : ℕ => if i < n then ((i + 1 : ℕ) : ℂ)⁻¹ else 0).Finite :=
    fun n => (((Set.finite_lt_nat n).image fun i : ℕ => ((i + 1 : ℕ) : ℂ)⁻¹).insert 0).subset <| by
      rintro _ ⟨i, rfl⟩
      by_cases h : i < n
      · exact Or.inr ⟨i, h, (if_pos h).symm⟩
      · exact Or.inl (if_neg h)
  refine ⟨fun n => ⟨_, hfin n⟩, fun ε hε => ?_, fun f hf => ?_⟩
  · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    refine ⟨n, fun p hp q hq => (iSup_le fun i => ?_).trans_lt hn⟩
    change ‖(if i < p then ((i + 1 : ℕ) : ℂ)⁻¹ else 0) -
      (if i < q then ((i + 1 : ℕ) : ℂ)⁻¹ else 0)‖ₑ ≤ _
    have hi : n ≤ i → ‖((i + 1 : ℕ) : ℂ)⁻¹‖ₑ ≤ (n : ℝ≥0∞)⁻¹ := fun h => by
      rw [enorm_inv (Nat.cast_ne_zero.2 i.succ_ne_zero), ENNReal.inv_le_inv, enorm_eq_nnnorm,
        Complex.nnnorm_natCast]
      exact_mod_cast h.trans i.le_succ
    split_ifs with h1 h2 h2
    · simp
    · rw [sub_zero]
      exact hi (hq.trans (le_of_not_gt h2))
    · rw [zero_sub, enorm_neg]
      exact hi (hp.trans (le_of_not_gt h1))
    · simp
  · have key : ∀ i : ℕ, f.1 i = ((i + 1 : ℕ) : ℂ)⁻¹ := by
      intro i
      have h : ‖((i + 1 : ℕ) : ℂ)⁻¹ - f.1 i‖ₑ ≤ 0 := by
        refine ge_of_tendsto hf (eventually_atTop.2 ⟨i + 1, fun n hn => ?_⟩)
        refine le_of_eq_of_le ?_ (le_iSup _ i)
        change _ = ‖(if i < n then ((i + 1 : ℕ) : ℂ)⁻¹ else 0) - f.1 i‖ₑ
        rw [if_pos (Nat.lt_of_succ_le hn)]
      exact (sub_eq_zero.1 (enorm_eq_zero.1 (le_antisymm h zero_le))).symm
    refine Set.infinite_range_of_injective (f := f.1) (fun i j hij => ?_) f.2
    rw [key, key, inv_inj, Nat.cast_inj] at hij
    exact Nat.succ_injective hij

/-! ### Dual numbers -/

/-- The dual numbers `a + b ε` over `ℂ`, with `ε ^ 2 = 0`. -/
def Dual : Type := DualNumber ℂ

namespace Dual

noncomputable instance : CommRing Dual := inferInstanceAs (CommRing (DualNumber ℂ))

noncomputable instance : Algebra ℂ Dual := inferInstanceAs (Algebra ℂ (DualNumber ℂ))

/-- The first coefficient of a dual number. -/
def fst (x : Dual) : ℂ := TrivSqZeroExt.fst x

/-- The second coefficient of a dual number. -/
def snd (x : Dual) : ℂ := TrivSqZeroExt.snd x

/-- The dual number `a + b ε`. -/
def mk (a b : ℂ) : Dual := (a, b)

/-- The star conjugates the two coefficients. -/
noncomputable instance : StarRing Dual where
  star x := mk (starRingEnd ℂ x.fst) (starRingEnd ℂ x.snd)
  star_involutive x := TrivSqZeroExt.ext (Complex.conj_conj _) (Complex.conj_conj _)
  star_mul x y := by
    refine TrivSqZeroExt.ext ?_ ?_
    · change starRingEnd ℂ (x.fst * y.fst) = starRingEnd ℂ y.fst * starRingEnd ℂ x.fst
      rw [map_mul, mul_comm]
    · change starRingEnd ℂ (x.fst * y.snd + x.snd * y.fst) =
        starRingEnd ℂ y.fst * starRingEnd ℂ x.snd + starRingEnd ℂ y.snd * starRingEnd ℂ x.fst
      rw [map_add, map_mul, map_mul]
      ring
  star_add x y := TrivSqZeroExt.ext (map_add (starRingEnd ℂ) x.fst y.fst)
    (map_add (starRingEnd ℂ) x.snd y.snd)

instance : StarModule ℂ Dual :=
  ⟨fun r x => TrivSqZeroExt.ext (map_mul (starRingEnd ℂ) r x.fst)
    (map_mul (starRingEnd ℂ) r x.snd)⟩

/-- The first coefficient of a dual number, as a function on one point. -/
noncomputable def value : Dual →⋆ₐ[ℂ] (PUnit.{1} → ℂ) where
  toFun x _ := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- A dual number with non-zero first coefficient is invertible. -/
theorem isUnit (x : Dual) (hx : ∀ i, value x i ≠ 0) : IsUnit x :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (hx PUnit.unit).isUnit

end Dual

/-! ### The two lines with signed conjugation -/

/-- The square root of the spectral radius of `f† ∘ f` for a morphism of the two lines with signed
conjugation is the absolute value of `f`. -/
theorem spectralRadius_rpow_signedLine {X Y : SignedLine} (f : X ⟶ Y) :
    spectralRadius ℂ (End.of (f ≫ DaggerCategory.dagger f)) ^ (1 / 2 : ℝ) =
      ‖SignedLine.toComplex f‖ₑ := by
  let φ : End X →ₐ[ℂ] (PUnit.{1} → ℂ) :=
    { toFun := fun g _ => SignedLine.toComplex (a := X) (b := X) g
      map_one' := rfl
      map_mul' := fun g h => funext fun _ => mul_comm (SignedLine.toComplex (a := X) (b := X) h)
        (SignedLine.toComplex (a := X) (b := X) g)
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => funext fun _ => mul_one r }
  have hφ : ∀ g : End X, (∀ i, φ g i ≠ 0) → IsUnit g := fun g hg =>
    ⟨⟨g, SignedLine.ofComplex X X (φ g PUnit.unit)⁻¹, inv_mul_cancel₀ (hg PUnit.unit),
      mul_inv_cancel₀ (hg PUnit.unit)⟩, rfl⟩
  have hs : ∀ a : SignedLine, ‖SignedLine.sign a‖ₑ = 1 := fun a => by
    unfold SignedLine.sign
    split <;> simp
  have h : spectralRadius ℂ (End.of (f ≫ DaggerCategory.dagger f)) =
      ‖SignedLine.toComplex f‖ₑ ^ 2 := by
    unfold spectralRadius
    rw [spectrum_eq_range φ hφ, iSup_range, iSup_unique]
    change ‖SignedLine.toComplex (f ≫ DaggerCategory.dagger f)‖ₑ = _
    rw [SignedLine.comp_dagger_self, enorm_mul, enorm_mul, hs, hs, one_mul, one_mul,
      Complex.normSq_eq_conj_mul_self, enorm_mul, sq, RCLike.enorm_conj]
  rw [h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end FurtherNotions.FunctionAlgebra
