import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartPrimitives
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ClassicalComparison.ChartPoint
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.LinearSectionsTower
import Mathlib.RingTheory.Flat.Basic

/-!
# Natural families over a chart are constant

Over a chart sheet `t` whose functions with equal images in the first order thickening are the
constants, as on the line, the punctured line and a curve with an étale coordinate, a family of
elements of `z.alg ⊗ T` natural in the point with a sheet `z` is `1 ⊗ u` for one `u`: at `t` it is
killed by the difference of the two maps to the first order thickening.  At a chart point this
difference is the derivation.

## Main results

* `LanglandsStatement.FormalLine.exists_eq_one_tmul`
* `LanglandsStatement.FormalLine.mem_range_of_thickening_eq`
* `LanglandsStatement.FormalLine.mem_range_of_derivation_taut`,
  `LanglandsStatement.FormalLine.mem_range_of_derivation_puncturedTaut`
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct Polynomial LaurentPolynomial

namespace LanglandsStatement.FormalLine

open DerivedGeometry.DeRhamLine

universe u v

variable {k : Type u} [Field k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- On the line the functions of derivative zero are constants. -/
theorem mem_range_of_derivation_taut [CharZero k] (D : Derivation k k[X] k[X])
    (hD : D Polynomial.X = 1) (a : k[X]) (ha : D a = 0) : a ∈ Set.range (algebraMap k k[X]) := by
  obtain ⟨P, c₀, hP⟩ := ProjectiveLine.exists_isPrimitive_polynomial D hD
  have h := hP.add_const a
  rw [ha, map_zero, zero_add] at h
  exact ⟨c₀ a, (Algebra.algebraMap_eq_smul_one _).trans h⟩

omit [Algebra ℚ k] in
/-- On the punctured line the functions of derivative zero are constants. -/
theorem mem_range_of_derivation_puncturedTaut [CharZero k]
    (D : Derivation k k[T;T⁻¹] k[T;T⁻¹]) (hD : D (LaurentPolynomial.T 1) = 1) (a : k[T;T⁻¹])
    (ha : D a = 0) : a ∈ Set.range (algebraMap k k[T;T⁻¹]) := by
  obtain ⟨P, res, c₀, hP, -⟩ := ProjectiveLine.exists_isPrimitive_laurent D hD
  have h := hP.add_const a
  rw [ha, map_zero, zero_add] at h
  exact ⟨c₀ a, (Algebra.algebraMap_eq_smul_one _).trans h⟩

variable {Q : ObjectProperty (LinePoint k)} {τ : LinePoint k} (hτ : LinePoint.IsChartPoint Q τ)
  (hker : ∀ D : Derivation k τ.alg τ.alg, D τ.pt = 1 → ∀ a, D a = 0 →
    a ∈ Set.range (algebraMap k τ.alg))

include hτ in
/-- The first coefficient of the chart map to a first order thickening is the derivation. -/
theorem coeff_one_hom {D : Derivation k τ.alg τ.alg} (hD : D τ.pt = 1)
    (f : τ ⟶ τ.thickening 2) (hf : f.toAlgHom τ.pt = (τ.thickening 2).pt) :
    ((Thickening.coeff k τ.alg 2 1).restrictScalars k) ∘ₗ f.toAlgHom.toLinearMap =
      ((Thickening.coeff k τ.alg 2 1).restrictScalars k) ∘ₗ
          (τ.toThickening 2).toAlgHom.toLinearMap + (D : τ.alg →ₗ[k] τ.alg) := by
  let e : (τ.thickening 2).alg := Thickening.eps k τ.alg 2
  let i := τ.toThickening 2
  have hε : f.toAlgHom τ.pt - i.toAlgHom τ.pt = e := by
    rw [hf, LinePoint.pt_thickening]
    exact add_sub_cancel_left _ _
  have he : e ^ 2 = 0 := Thickening.eps_pow
  refine LinearMap.ext fun b => ?_
  have h : f.toAlgHom b = i.toAlgHom b + e * i.toAlgHom (D b) := by
    rw [hτ.eq_taylor hD i f b, hε, taylor_apply _ he]
    simp [Finset.sum_range_succ, dividedPow]
  change Thickening.coeff k τ.alg 2 1 (f.toAlgHom b : Thickening k τ.alg 2) =
    Thickening.coeff k τ.alg 2 1 (i.toAlgHom b : Thickening k τ.alg 2) + D b
  rw [h]
  refine (map_add (Thickening.coeff k τ.alg 2 1) _ _).trans (congrArg (_ + ·) ?_)
  change Thickening.coeff k τ.alg 2 1
    (Thickening.eps k τ.alg 2 * algebraMap τ.alg (Thickening k τ.alg 2) (D b)) = D b
  rw [mul_comm, ← Algebra.smul_def, map_smul, ← pow_one (Thickening.eps k τ.alg 2),
    Thickening.coeff_eps_pow one_lt_two, if_pos rfl, smul_eq_mul, mul_one]

include hτ hker in
/-- Over a chart point with constant functions of derivative zero, the functions on which the map
to the first order thickening is the inclusion are constants. -/
theorem mem_range_of_thickening_eq {a : τ.alg} (f : τ ⟶ τ.thickening 2)
    (hf : f.toAlgHom τ.pt = (τ.thickening 2).pt)
    (ha : f.toAlgHom a = (τ.toThickening 2).toAlgHom a) :
    a ∈ Set.range (algebraMap k τ.alg) := by
  obtain ⟨D, hD⟩ := hτ.exists_derivation
  refine hker D hD a ?_
  have h := LinearMap.congr_fun (coeff_one_hom hτ hD f hf) a
  exact left_eq_add.1 ((congrArg (fun x : (τ.thickening 2).alg =>
    Thickening.coeff k τ.alg 2 1 x) ha).symm.trans h)

section Sheets

variable {k : Type u} [Field k] {Q : ObjectProperty (LinePoint k)}
  {J : Q.FullSubcategory ⥤ Type u} {t : SheetsOf J}
  {hQ : ∀ z, Q z → ∀ m, Q (LinePoint.thickening z m)} (ht : IsChartSheet t hQ)
  (hconst : ∀ p : t ⟶ thickPoint hQ t 2,
    ((sheetsIncl J).map p).toAlgHom (coord k ((sheetsIncl J).obj t).alg) =
        coord k (((sheetsIncl J).obj t).thickening 2).alg →
      ∀ a, ((sheetsIncl J).map p).toAlgHom a =
          (((sheetsIncl J).obj t).toThickening 2).toAlgHom a →
        a ∈ Set.range (algebraMap k ((sheetsIncl J).obj t).alg))

include ht hconst in
/-- **Natural families of elements over a chart sheet are constant**, as soon as the functions
with equal images in the first order thickening are. -/
theorem exists_eq_one_tmul {N : Type v} [AddCommGroup N] [Module k N]
    (x : ∀ z : SheetsOf J, ((sheetsIncl J).obj z).alg ⊗[k] N)
    (hx : ∀ {z w : SheetsOf J} (f : z ⟶ w),
      LinearMap.rTensor N ((sheetsIncl J).map f).toAlgHom.toLinearMap (x z) = x w) :
    ∃ n : N, ∀ z, x z = 1 ⊗ₜ n := by
  obtain ⟨p, hp⟩ := ht.exists_hom t 2
  let i := toThickPoint hQ t 2
  let L := ((sheetsIncl J).map p).toAlgHom.toLinearMap -
    ((sheetsIncl J).map i).toAlgHom.toLinearMap
  have hex : Function.Exact (Algebra.linearMap k ((sheetsIncl J).obj t).alg) L := fun a =>
    ⟨fun ha => hconst p hp a (sub_eq_zero.1 ha), by
      rintro ⟨c, rfl⟩
      exact sub_eq_zero.2 ((((sheetsIncl J).map p).toAlgHom.commutes c).trans
        (((sheetsIncl J).map i).toAlgHom.commutes c).symm)⟩
  have hL : LinearMap.rTensor N L (x t) = 0 := by
    rw [LinearMap.rTensor_sub, LinearMap.sub_apply, hx p, hx i, sub_self]
  obtain ⟨y, hy⟩ := (Module.Flat.rTensor_exact N hex (x t)).1 hL
  refine ⟨TensorProduct.lid k N y, fun z => ?_⟩
  obtain ⟨g, -⟩ := ht.exists_hom z 1
  let j := ((sheetsIncl J).map (toThickPoint hQ z 1)).toAlgHom
  have hj : Function.Injective j := fun a b h => by
    obtain ⟨r, ⟨hr, -⟩, -⟩ := Thickening.existsUnique_lift (m := 1)
      (AlgHom.id k ((sheetsIncl J).obj z).alg) (coord k ((sheetsIncl J).obj z).alg)
      (by rw [AlgHom.id_apply, sub_self, pow_one])
    exact (AlgHom.congr_fun hr a).symm.trans ((congrArg r h).trans (AlgHom.congr_fun hr b))
  refine Module.Flat.rTensor_preserves_injective_linearMap (M := N) j.toLinearMap hj ?_
  refine (hx (toThickPoint hQ z 1)).trans ((hx g).symm.trans ?_)
  rw [← hy, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one]
  clear hy hL
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' h h' => simp only [map_add, TensorProduct.tmul_add, h, h']
  | tmul a n =>
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    exact congrArg (· ⊗ₜ[k] n)
      ((((sheetsIncl J).map g).toAlgHom.commutes a).trans (Algebra.algebraMap_eq_smul_one a))

end Sheets

end LanglandsStatement.FormalLine

end
