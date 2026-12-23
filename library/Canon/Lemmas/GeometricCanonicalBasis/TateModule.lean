import Canon.NumberTheory.GaloisRepresentation.Frobenius
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.NumberTheory.Padics.Complex

/-!
# Tate modules with coefficients in the algebraic closure of the `ℓ`-adic numbers

The Tate module of an `ℓ`-divisible group only depends on the elements killed by `ℓ`: a sequence of
`ℓ`-divisible groups that is exact on the elements killed by `ℓ` gives an exact sequence of Tate
modules. This stays true after an extension of scalars to the algebraic closure of `ℚ_ℓ`.

## Main definitions

* `ComparisonTheorems.GeometricCanonicalBasis.tateMap`: the map of Tate modules of a homomorphism.
* `ComparisonTheorems.GeometricCanonicalBasis.rationalTate`: Tate modules with coefficients in the
  algebraic closure of `ℚ_ℓ`, as a functor.

## Main results

* `ComparisonTheorems.GeometricCanonicalBasis.exact_tateMap`: exact sequences of Tate modules.
-/

universe w

open AddCommGroup CategoryTheory TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

variable (ℓ : ℕ) [Fact ℓ.Prime]

instance : Module.Flat ℤ_[ℓ] (PadicAlgCl ℓ) :=
  have : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  .trans ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The map of Tate modules of a homomorphism. -/
def tateMap (f : A →+ B) : tateModule A (ℓ : ℤ) →ₗ[ℤ_[ℓ]] tateModule B (ℓ : ℤ) where
  toFun x := ⟨fun n ↦ f (x.1 n), fun n ↦ by rw [← map_zsmul, x.2.1, map_zero],
    fun n ↦ by rw [← map_zsmul, x.2.2]⟩
  map_add' _ _ := Subtype.ext <| funext fun _ ↦ map_add f _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ ↦ map_nsmul f _ _

variable {ℓ} in
/-- A compatible family of elements killed by powers of `ℓ` lifts along a homomorphism if elements
killed by `ℓ` do. -/
theorem exists_tateMap_eq {f : A →+ B} (hA : ∀ a : A, ∃ a', ℓ • a' = a) {P : AddSubgroup B}
    (h : ∀ b ∈ P, ℓ • b = 0 → ∃ a, ℓ • a = 0 ∧ f a = b) (hP : ∀ a, f a ∈ P)
    {y : tateModule B (ℓ : ℤ)} (hy : ∀ n, y.1 n ∈ P) : ∃ x, tateMap ℓ f x = y := by
  have hstep (n : ℕ) (a : A) (ha : f a = y.1 n) : ∃ a', ℓ • a' = a ∧ f a' = y.1 (n + 1) := by
    obtain ⟨a', rfl⟩ := hA a
    obtain ⟨c, hc, hc'⟩ := h (y.1 (n + 1) - f a') (sub_mem (hy _) (hP _)) (by
      rw [smul_sub, ← map_nsmul, ha, ← y.2.2 n, natCast_zsmul, sub_self])
    exact ⟨a' + c, by rw [smul_add, hc, add_zero], by rw [map_add, hc', add_sub_cancel]⟩
  choose! s hs hs' using hstep
  let x (n : ℕ) : A := n.rec 0 s
  have hx (n : ℕ) : f (x n) = y.1 n := by
    induction n with
    | zero =>
      have := y.2.1 0
      rw [pow_zero, one_smul] at this
      exact (map_zero f).trans this.symm
    | succ n ih => exact hs' n _ ih
  have hx' (n : ℕ) : (ℓ : ℤ) • x (n + 1) = x n := by
    rw [natCast_zsmul]
    exact hs n _ (hx n)
  refine ⟨⟨x, fun n ↦ ?_, hx'⟩, Subtype.ext (funext hx)⟩
  induction n with
  | zero => exact smul_zero _
  | succ n ih => rw [pow_succ, mul_smul, hx', ih]

/-- An exact sequence of Tate modules. -/
theorem exact_tateMap {f : A →+ B} {g : B →+ C} (hA : ∀ a : A, ∃ a', ℓ • a' = a)
    (hgf : ∀ a, g (f a) = 0) (h : ∀ b, ℓ • b = 0 → g b = 0 → ∃ a, ℓ • a = 0 ∧ f a = b) :
    Function.Exact (tateMap ℓ f) (tateMap ℓ g) := by
  intro y
  refine ⟨fun hy ↦ ?_, ?_⟩
  · exact exists_tateMap_eq (P := g.ker) hA (fun b hb hb' ↦ h b hb' hb) hgf
      fun n ↦ congrFun (congrArg Subtype.val hy) n
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (funext fun n ↦ hgf _)

/-- Tate modules form a left exact functor. -/
theorem exact_tateMap_of_injective {f : A →+ B} {g : B →+ C} (hf : Function.Injective f)
    (h : Function.Exact f g) : Function.Exact (tateMap ℓ f) (tateMap ℓ g) := by
  refine fun y ↦ ⟨fun hy ↦ ?_, ?_⟩
  · choose x hx using fun n ↦ (h (y.1 n)).1 (congrFun (congrArg Subtype.val hy) n)
    refine ⟨⟨x, fun n ↦ hf ?_, fun n ↦ hf ?_⟩, Subtype.ext (funext hx)⟩
    · rw [map_zsmul, hx, y.2.1, map_zero]
    · rw [map_zsmul, hx, hx, y.2.2]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (funext fun n ↦ h.apply_apply_eq_zero _)

/-- The map of Tate modules of a homomorphism that is injective on the elements killed by `ℓ`. -/
theorem injective_tateMap {f : A →+ B} (h : ∀ a, ℓ • a = 0 → f a = 0 → a = 0) :
    Function.Injective (tateMap ℓ f) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext (funext fun n ↦ ?_)
  induction n with
  | zero => simpa using x.2.1 0
  | succ n ih =>
    exact h _ (by rw [← natCast_zsmul, x.2.2, ih]; rfl)
      (congrFun (congrArg Subtype.val hx) (n + 1))

/-- Tate modules with coefficients in the algebraic closure of `ℚ_ℓ`. -/
noncomputable def rationalTate : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj A := .of (tateModule A (ℓ : ℤ) ⊗[ℤ_[ℓ]] PadicAlgCl ℓ)
  map f := AddCommGrpCat.ofHom ((tateMap ℓ f.hom).rTensor (PadicAlgCl ℓ)).toAddMonoidHom
  map_id A := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    DFunLike.congr_fun (LinearMap.rTensor_id (PadicAlgCl ℓ) (tateModule A (ℓ : ℤ))) x
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    DFunLike.congr_fun (LinearMap.rTensor_comp (PadicAlgCl ℓ) (tateMap ℓ g.hom) (tateMap ℓ f.hom)) x

instance : (rationalTate.{w} ℓ).Additive where
  map_add {_ _ f g} := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    DFunLike.congr_fun (LinearMap.rTensor_add (PadicAlgCl ℓ) (tateMap ℓ f.hom) (tateMap ℓ g.hom)) x

section

variable {ℓ} {A B C : AddCommGrpCat.{w}}

/-- An exact sequence of Tate modules with coefficients. -/
theorem exists_rationalTate_map_eq {f : A ⟶ B} {g : B ⟶ C} (hA : ∀ a : A, ∃ a', ℓ • a' = a)
    (hfg : f ≫ g = 0) (h : ∀ b : B, ℓ • b = 0 → g b = 0 → ∃ a, ℓ • a = 0 ∧ f a = b)
    {y : (rationalTate ℓ).obj B} (hy : (rationalTate ℓ).map g y = 0) :
    ∃ x, (rationalTate ℓ).map f x = y :=
  (Module.Flat.rTensor_exact (PadicAlgCl ℓ) (exact_tateMap ℓ hA
    (fun a ↦ ConcreteCategory.congr_hom hfg a) h) y).1 hy

/-- Tate modules with coefficients form a left exact functor. -/
theorem exact_rationalTate_map_of_injective {f : A ⟶ B} {g : B ⟶ C} (hf : Function.Injective f)
    (h : Function.Exact f g) :
    Function.Exact ((rationalTate ℓ).map f) ((rationalTate ℓ).map g) :=
  Module.Flat.rTensor_exact (PadicAlgCl ℓ) (exact_tateMap_of_injective ℓ hf h)

/-- Tate modules with coefficients preserve injective maps. -/
theorem injective_rationalTate_map {f : A ⟶ B} (h : ∀ a : A, ℓ • a = 0 → f a = 0 → a = 0) :
    Function.Injective ((rationalTate ℓ).map f) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ (injective_tateMap ℓ h)

end

end ComparisonTheorems.GeometricCanonicalBasis
