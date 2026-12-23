/-
The ribbon objects of graded vector spaces: which are modular and which are anomaly-free.
-/
import Canon.Lemmas.AbelianCocycle.Basic
import Canon.Lemmas.AbelianCocycle.PairingMatrix
import Canon.Lemmas.FurtherTheory.ModularObject.Bubbles
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The ribbon objects of graded vector spaces

Vector spaces graded by a finite abelian group `G`, with the braiding and the twist of an abelian
3-cocycle `c`, are a ribbon category with one simple object of dimension one for every degree.
With a normalisation `ν` of its trace it gives a ribbon object, on which everything is computed
below: a 2-cell on the identity is a function on `G`, the twist is `g ↦ c g g`, and a bubble is a
convolution.  The object is modular exactly when the form `c g h * c h g` is non-degenerate and
`ν ^ 2` is the order of `G`, and then anomaly-free exactly when `ν` is the Gauss sum `∑ c g g`.

* `FurtherTheory.ModularObject.exists_pointed`: this object and these values.
* `FurtherTheory.ModularObject.exists_pointed_isModular_iff`: when it is modular and anomaly-free.
-/

open CategoryTheory MonoidalCategory groupCohomology
open groupCohomology.mulAbelianCocycles₃

namespace FurtherTheory

namespace ModularObject

open BordismPresentation BordismPresentation.ModularObjectOfCategory
open BordismPresentation.RibbonWeights FinSemisimpleLinCat DeligneSymMonBicat
open TensorCat (VecG UnitFactor IsFusion IsMultifusion IsMultitensor IsLocallyFinite)

variable {G : Type} [CommGroup G] (ζ : mulAbelianCocycles₃ G ℂˣ)

/-- The class of the simple object of a degree. -/
noncomputable abbrev degreeClass : G ≃ TensorCat.SimpleClass (VecG ℂ (toCocycle ζ)) :=
  VecG.simpleClassEquiv ℂ (toCocycle ζ)

/-- The multiplicity of a degree in the product of two others. -/
theorem finrank_tensor_degreeClass [DecidableEq G] (g h l : G) :
    Module.finrank ℂ ((degreeClass ζ g).out ⊗ (degreeClass ζ h).out ⟶ (degreeClass ζ l).out) =
      if g * h = l then 1 else 0 := by
  obtain ⟨a⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ (toCocycle ζ) g
  obtain ⟨b⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ (toCocycle ζ) h
  obtain ⟨c⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ (toCocycle ζ) l
  obtain ⟨m⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ) (ω := toCocycle ζ) g h
  rw [(Linear.homCongr ℂ (tensorIso a b ≪≫ m) c).finrank_eq, VecG.finrank_single_hom_single]

/-- The morphisms from a simple object to the unit object. -/
theorem finrank_degreeClass_unit [DecidableEq G] (g : G) :
    Module.finrank ℂ ((degreeClass ζ g).out ⟶ 𝟙_ (VecG ℂ (toCocycle ζ))) =
      if g = 1 then 1 else 0 := by
  obtain ⟨a⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ (toCocycle ζ) g
  obtain ⟨b⟩ := VecG.nonempty_unit_iso_single (k := ℂ) (ω := toCocycle ζ)
  rw [(Linear.homCongr ℂ a b).finrank_eq, VecG.finrank_single_hom_single]

section Weights

variable [Fintype G] [Fintype (UnitFactor (VecG ℂ (toCocycle ζ)))] (ν : ℂ)

/-- Every simple object has the same weight. -/
theorem weight_degreeClass (g : G) :
    weight ℂ (VecG.twist ζ) (fun _ => ν) (degreeClass ζ g).out = ν⁻¹ := by
  have := (VecG.isPremodular_twist ζ).1
  rw [weight_eq_mul_ribbonScalarDim, VecG.ribbonScalarDim_twist_out, mul_one]

variable [Fintype (TensorCat.SimpleClass (VecG ℂ (toCocycle ζ)))]

/-- A bubble sum is a convolution over the degrees. -/
theorem bubbleSum_degreeClass (a b : TensorCat.SimpleClass (VecG ℂ (toCocycle ζ)) → ℂ) (l : G) :
    bubbleSum ℂ (VecG.twist ζ) (fun _ => ν) a b (degreeClass ζ l) =
      ν⁻¹ ^ 2 * ∑ g : G, a (degreeClass ζ g) * b (degreeClass ζ (g⁻¹ * l)) := by
  classical
  rw [bubbleSum, Finset.mul_sum, ← (degreeClass ζ).sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← (degreeClass ζ).sum_comp, Finset.sum_eq_single (g⁻¹ * l)]
  · rw [weight_degreeClass, weight_degreeClass, finrank_tensor_degreeClass,
      if_pos (mul_inv_cancel_left g l)]
    push_cast
    ring
  · intro h _ hh
    rw [finrank_tensor_degreeClass, if_neg fun e => hh (by rw [← e, inv_mul_cancel_left]),
      Nat.cast_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

end Weights

/-- The convolution of the twist scalars with their inverses vanishes where the form is not
trivial. -/
theorem sum_twist_mul_inv [Fintype G] (g : G) :
    ∑ x : G, (ζ.1.2 x x : ℂ) * (ζ.1.2 (x⁻¹ * g) (x⁻¹ * g) : ℂ)⁻¹ =
      (ζ.1.2 g g : ℂ)⁻¹ * ∑ x : G, ((ζ.1.2 g x * ζ.1.2 x g : ℂˣ) : ℂ) := by
  have hζ : IsAbelianMulCocycle₃ ζ.1.1 ζ.1.2 := ζ.2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := hζ.quad_mul x⁻¹ g
  have h2 := hζ.pairing_mul_right g x⁻¹ x
  rw [inv_mul_cancel, hζ.pairing_one_right] at h2
  rw [hζ.quad_inv] at h1
  rw [← Units.val_inv_eq_inv_val, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← Units.val_mul, h1]
  refine congrArg Units.val ?_
  have h3 : ζ.1.2 x⁻¹ g * ζ.1.2 g x⁻¹ = (ζ.1.2 g x * ζ.1.2 x g)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [mul_comm (ζ.1.2 x⁻¹ g), h2])
  rw [h3, mul_inv, mul_inv, inv_inv, mul_comm (ζ.1.2 g x * ζ.1.2 x g)]
  simp [mul_comm, mul_left_comm]

section Values

variable [Fintype G] [DecidableEq G] {ν : ℂ} (hν : ν ≠ 0)

include hν in
/-- The convolution of the twist scalars and their inverses is supported at the unit with value
`ν ^ 2` exactly when the form is non-degenerate and `ν ^ 2` is the order of the group. -/
theorem forall_sum_twist_mul_inv_iff :
    (∀ g : G, ν⁻¹ * ∑ x : G, (ζ.1.2 x x : ℂ) * (ζ.1.2 (x⁻¹ * g) (x⁻¹ * g) : ℂ)⁻¹ =
        if g = 1 then ν else 0) ↔
      (∀ g, (∀ x, ζ.1.2 g x * ζ.1.2 x g = 1) → g = 1) ∧ ν ^ 2 = (Fintype.card G : ℂ) := by
  have hζ : IsAbelianMulCocycle₃ ζ.1.1 ζ.1.2 := ζ.2
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have htriv : ∀ g : G, (∀ x, ζ.1.2 g x * ζ.1.2 x g = 1) →
      ∑ x : G, ((ζ.1.2 g x * ζ.1.2 x g : ℂˣ) : ℂ) = Fintype.card G := fun g hg => by
    simp [hg]
  have hone : ν⁻¹ * ((ζ.1.2 1 1 : ℂ)⁻¹ * ∑ x : G, ((ζ.1.2 1 x * ζ.1.2 x 1 : ℂˣ) : ℂ)) = ν ↔
      ν ^ 2 = (Fintype.card G : ℂ) := by
    rw [htriv 1 hζ.pairing_one_left, hζ.quad_one, Units.val_one, inv_one, one_mul,
      inv_mul_eq_iff_eq_mul₀ hν, sq, eq_comm]
  simp only [sum_twist_mul_inv]
  refine ⟨fun h => ⟨fun g hg => ?_, hone.1 ((h 1).trans (if_pos rfl))⟩, fun h g => ?_⟩
  · by_contra h1
    have h2 := (h g).trans (if_neg h1)
    rw [htriv g hg] at h2
    simp [hν] at h2
  · split_ifs with h1
    · subst h1
      exact hone.2 h.2
    · obtain ⟨x, hx⟩ : ∃ x, ζ.1.2 g x * ζ.1.2 x g ≠ 1 := by
        by_contra h2
        exact h1 (h.1 g (by simpa using h2))
      rw [PairingMatrix.sum_eq_zero_of_ne_one
        (fun x => ((ζ.1.2 g x * ζ.1.2 x g : ℂˣ) : ℂ)) (fun x y => by
          rw [← Units.val_mul, hζ.pairing_mul_right])
        (g := x) fun h2 => hx (Units.ext h2), mul_zero, mul_zero]

include hν in
/-- Vector spaces graded by `G`, with the braiding and the twist of an abelian 3-cocycle `ζ` and a
normalisation `ν` of the trace, are a ribbon object.  Its 2-cells on the identity are given by
functions on `G`, the scalars on the simple objects: `θ` by `g ↦ ζ g g`, a bubble by `ν⁻¹` times a
convolution, `μ†` followed by `μ` by `ν` at `1` and `0` elsewhere.  Its anomaly is the identity
exactly when `ν` is the Gauss sum `∑ ζ g g`. -/
theorem exists_pointed (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ (D : Bicategory.ModularObjectData V.toSymMonBicat) (scalar : (𝟙 D.obj ⟶ 𝟙 D.obj) → G → ℂ),
      D.IsRibbon ∧ Function.Injective scalar ∧ scalar (𝟙 _) = 1 ∧
      (∀ a b, scalar (a ≫ b) = scalar a * scalar b) ∧
      (∀ g, scalar D.twist.hom g = ζ.1.2 g g) ∧
      (∀ a b g, scalar (D.bubble a b) g = ν⁻¹ * ∑ x, scalar a x * scalar b (x⁻¹ * g)) ∧
      (∀ g, scalar (D.muDagger ≫ D.mu) g = if g = 1 then ν else 0) ∧
      (D.anomaly = 𝟙 _ ↔ ∑ x, (ζ.1.2 x x : ℂ) = ν) := by
  have := (VecG.isPremodular_twist ζ).1
  have := TensorCat.SimpleClass.finite_of_isFiniteAbelian ℂ (VecG ℂ (toCocycle ζ))
  let _ := Fintype.ofFinite (TensorCat.SimpleClass (VecG ℂ (toCocycle ζ)))
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := VecG ℂ (toCocycle ζ))
  have := IsLocallyFinite.hasKernels ℂ (VecG ℂ (toCocycle ζ))
  have := UnitFactor.finite (C := VecG ℂ (toCocycle ζ)) (TensorCat.exists_bicone_simple ℂ _)
  let _ := Fintype.ofFinite (UnitFactor (VecG ℂ (toCocycle ζ)))
  obtain ⟨D, scalar, hD, hinj, hone, hmul, htw, hb, hu, hano⟩ :=
    exists_ribbonObject V (VecG ℂ (toCocycle ζ)) (VecG.isRibbon_twist ζ) (fun _ => ν)
      fun i => by
        obtain ⟨g, rfl⟩ := (degreeClass ζ).surjective i
        rw [weight_degreeClass]
        exact inv_ne_zero hν
  have htw' : ∀ g, scalar D.twist.hom (degreeClass ζ g) = ζ.1.2 g g := fun g =>
    (congrFun htw _).trans (VecG.endScalar_twist_out ζ g)
  have hb' : ∀ a b g, scalar (D.bubble a b) (degreeClass ζ g) =
      ν⁻¹ * ∑ x, scalar a (degreeClass ζ x) * scalar b (degreeClass ζ (x⁻¹ * g)) := fun a b g => by
    have h := hb a b (degreeClass ζ g)
    rw [weight_degreeClass, bubbleSum_degreeClass, sq, mul_assoc, mul_comm] at h
    exact mul_left_cancel₀ (inv_ne_zero hν) h
  obtain ⟨a⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ (toCocycle ζ) 1
  obtain ⟨b⟩ := VecG.nonempty_unit_iso_single (k := ℂ) (ω := toCocycle ζ)
  refine ⟨D, fun a g => scalar a (degreeClass ζ g), hD,
    fun a b h => hinj ((degreeClass ζ).surjective.injective_comp_right h),
    funext fun g => congrFun hone _, fun a b => funext fun g => congrFun (hmul a b) _, htw', hb',
    fun g => ?_, (hano (degreeClass ζ 1) ⟨a ≪≫ b.symm⟩).trans ?_⟩
  · have h := hu (degreeClass ζ g)
    rw [weight_degreeClass, finrank_degreeClass_unit] at h
    refine mul_right_cancel₀ (inv_ne_zero hν) (h.trans ?_)
    split_ifs <;> simp [hν]
  · rw [hb', inv_mul_eq_iff_eq_mul₀ hν, mul_one]
    simp [htw', hone]

omit [DecidableEq G] in
/-- Convolution over a commutative group is commutative. -/
theorem sum_mul_inv_comm (f h : G → ℂ) (g : G) :
    ∑ x, f x * h (x⁻¹ * g) = ∑ x, h x * f (x⁻¹ * g) :=
  Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulRight g)) _ _ fun x => by
    simp [mul_comm (f x)]

include hν in
/-- The ribbon object of `exists_pointed` is modular exactly when the form `ζ g h * ζ h g` is
non-degenerate and `ν ^ 2` is the order of `G`, and then anomaly-free exactly when `ν` is the Gauss
sum `∑ ζ g g`.  One of the two Modularity relations is enough for it to be modular. -/
theorem exists_pointed_isModular_iff (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ (D : Bicategory.ModularObjectData V.toSymMonBicat) (scalar : (𝟙 D.obj ⟶ 𝟙 D.obj) → G → ℂ),
      D.IsRibbon ∧ Function.Injective scalar ∧ scalar (𝟙 _) = 1 ∧
      (∀ g, scalar D.twist.hom g = ζ.1.2 g g ∧ scalar D.twist.inv g = (ζ.1.2 g g : ℂ)⁻¹) ∧
      (∀ a b g, scalar (D.bubble a b) g = ν⁻¹ * ∑ x, scalar a x * scalar b (x⁻¹ * g)) ∧
      (∀ g, scalar (D.muDagger ≫ D.mu) g = if g = 1 then ν else 0) ∧
      (D.IsModular ↔
        (∀ g, (∀ x, ζ.1.2 g x * ζ.1.2 x g = 1) → g = 1) ∧ ν ^ 2 = (Fintype.card G : ℂ)) ∧
      (D.IsAnomalyFree ↔ D.IsModular ∧ ∑ x, (ζ.1.2 x x : ℂ) = ν) ∧
      (D.bubble D.twist.hom D.twist.inv = D.muDagger ≫ D.mu ↔ D.IsModular) := by
  obtain ⟨D, scalar, hD, hinj, hone, hmul, htw, hb, hu, hano⟩ := exists_pointed ζ hν V
  have hinv : ∀ g, scalar D.twist.inv g = (ζ.1.2 g g : ℂ)⁻¹ := fun g =>
    eq_inv_of_mul_eq_one_right (by
      rw [← htw, ← Pi.mul_apply, ← hmul, D.twist.hom_inv_id, hone, Pi.one_apply])
  have h1 : D.bubble D.twist.hom D.twist.inv = D.muDagger ≫ D.mu ↔
      ∀ g : G, ν⁻¹ * ∑ x : G, (ζ.1.2 x x : ℂ) * (ζ.1.2 (x⁻¹ * g) (x⁻¹ * g) : ℂ)⁻¹ =
        if g = 1 then ν else 0 := by
    rw [← hinj.eq_iff, funext_iff]
    simp only [hb, hu, htw, hinv]
  have h2 : D.bubble D.twist.inv D.twist.hom = D.bubble D.twist.hom D.twist.inv :=
    hinj (funext fun g => by rw [hb, hb, sum_mul_inv_comm])
  have h3 : D.bubble D.twist.hom D.twist.inv = D.muDagger ≫ D.mu ↔ D.IsModular :=
    ⟨fun h => ⟨hD, h, h2.trans h⟩, fun h => h.2.1⟩
  exact ⟨D, scalar, hD, hinj, hone, fun g => ⟨htw g, hinv g⟩, hb, hu,
    h3.symm.trans (h1.trans (forall_sum_twist_mul_inv_iff ζ hν)), and_congr_right fun _ => hano, h3⟩

end Values

end ModularObject

end FurtherTheory
