/-
Maps of adic completions of algebras induced by linear maps.
-/
import Canon.Lemmas.Hopf.AdicAlgebra
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear maps between adic completions of algebras

Let `k` be a commutative ring, `I` an ideal of `k` and `A`, `B` two `k`-algebras. A `k`-linear
map `f : A → B` sends `Iⁿ A` into `Iⁿ B`, so it induces linear maps `A ⧸ Iⁿ A → B ⧸ Iⁿ B` and a
linear map of the `I`-adic completions, `AdicAlgebra.mapLinear I f`. It sends the image of `a`
to the image of `f a`, and for an algebra map it is the map of completions
`AdicAlgebra.map I f`. Such maps serve to write the sums `∑ S(x₁) α x₂` of an antipode when the
comultiplication has values in a completed tensor square.
-/

namespace AdicAlgebra

variable {k : Type*} [CommRing k] (I : Ideal k)

variable {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]

/-- A `k`-linear map sends `Iⁿ A` into `Iⁿ B`. -/
theorem linearMap_mem_powIdeal (f : A →ₗ[k] B) {n : ℕ} {x : A} (hx : x ∈ powIdeal I A n) :
    f x ∈ powIdeal I B n := by
  rw [← Submodule.restrictScalars_mem k, restrictScalars_powIdeal] at hx ⊢
  refine Submodule.smul_induction_on hx (fun r hr a _ => ?_) fun y z hy hz => ?_
  · rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · rw [map_add]
    exact Submodule.add_mem _ hy hz

/-- The linear map `A ⧸ Iⁿ A → B ⧸ Iⁿ B` induced by a `k`-linear map `f : A → B`. -/
def mapQuotientLinear (f : A →ₗ[k] B) (n : ℕ) :
    A ⧸ powIdeal I A n →ₗ[k] B ⧸ powIdeal I B n :=
  (((powIdeal I A n).restrictScalars k).liftQ
      ((Ideal.Quotient.mkₐ k (powIdeal I B n)).toLinearMap ∘ₗ f) fun a ha => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact linearMap_mem_powIdeal I f ha) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv k (powIdeal I A n)).symm.toLinearMap

/-- The induced linear map of quotients on the class of an element. -/
theorem mapQuotientLinear_mk (f : A →ₗ[k] B) (n : ℕ) (a : A) :
    mapQuotientLinear I f n (Ideal.Quotient.mk (powIdeal I A n) a) =
      Ideal.Quotient.mk (powIdeal I B n) (f a) :=
  rfl

/-- The linear map of `I`-adic completions induced by a `k`-linear map `f : A → B` between
algebras: it acts on each quotient `A ⧸ Iⁿ A → B ⧸ Iⁿ B` through `f`. -/
def mapLinear (f : A →ₗ[k] B) : completion I A →ₗ[k] completion I B where
  toFun x := ⟨fun n => mapQuotientLinear I f n (x.1 n), fun m n h => by
    obtain ⟨a, ha⟩ := exists_apply_eq_mk I A x n
    have hm : x.1 m = Ideal.Quotient.mk (powIdeal I A m) a := by
      rw [← completion_factor I A x h, ha, Ideal.Quotient.factor_mk]
    change Ideal.Quotient.factor (powIdeal_le I B h) (mapQuotientLinear I f n (x.1 n)) =
      mapQuotientLinear I f m (x.1 m)
    rw [ha, hm, mapQuotientLinear_mk, mapQuotientLinear_mk, Ideal.Quotient.factor_mk]⟩
  map_add' x y := completion_ext I B fun n => by
    change mapQuotientLinear I f n (x.1 n + y.1 n) = _
    rw [map_add]
    rfl
  map_smul' r x := completion_ext I B fun n => by
    change mapQuotientLinear I f n (r • x.1 n) = _
    rw [map_smul]
    rfl

/-- The component of index `n` of the induced linear map, in terms of a representative. -/
theorem mapLinear_apply_mk (f : A →ₗ[k] B) (x : completion I A) (n : ℕ) (a : A)
    (h : x.1 n = Ideal.Quotient.mk (powIdeal I A n) a) :
    (mapLinear I f x).1 n = Ideal.Quotient.mk (powIdeal I B n) (f a) := by
  change mapQuotientLinear I f n (x.1 n) = _
  rw [h, mapQuotientLinear_mk]

/-- The induced linear map of completions sends the image of `a` to the image of `f a`. -/
theorem mapLinear_of (f : A →ₗ[k] B) (a : A) : mapLinear I f (of I A a) = of I B (f a) :=
  completion_ext I B fun _ => rfl

/-- The induced linear map of completions sends `1` to the image of `f 1`. -/
theorem mapLinear_one (f : A →ₗ[k] B) : mapLinear I f 1 = of I B (f 1) := by
  rw [← mapLinear_of, map_one (of I A)]

/-- The induced linear map respects the filtration. -/
theorem mapLinear_apply_eq_zero (f : A →ₗ[k] B) (x : completion I A) (n : ℕ)
    (h : x.1 n = 0) : (mapLinear I f x).1 n = 0 := by
  rw [mapLinear_apply_mk I f x n 0 (by rw [h, map_zero]), map_zero, map_zero]

/-- The linear map of completions induced by an algebra map is the algebra map of completions
that it induces. -/
theorem mapLinear_toLinearMap (f : A →ₐ[k] B) (x : completion I A) :
    mapLinear I f.toLinearMap x = map I f x := by
  refine completion_ext I B fun n => ?_
  obtain ⟨a, ha⟩ := exists_apply_eq_mk I A x n
  rw [mapLinear_apply_mk I _ x n a ha, map_apply_mk I f x n a ha]
  rfl

/-- The linear map induced by a composite is the composite of the induced maps. -/
theorem mapLinear_comp (f : B →ₗ[k] C) (g : A →ₗ[k] B) (x : completion I A) :
    mapLinear I (f ∘ₗ g) x = mapLinear I f (mapLinear I g x) := by
  refine completion_ext I C fun n => ?_
  obtain ⟨a, ha⟩ := exists_apply_eq_mk I A x n
  rw [mapLinear_apply_mk I _ x n a ha,
    mapLinear_apply_mk I f _ n (g a) (mapLinear_apply_mk I g x n a ha)]
  rfl

end AdicAlgebra
