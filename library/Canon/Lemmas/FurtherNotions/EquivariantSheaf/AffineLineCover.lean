/-
The affine line, covered by the complements of points.
-/
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.TrivialAction
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.Valuation.Integral

/-!
# The affine line, covered by the complements of points

The functions on the complement of some points of the affine line are the rational functions
without poles elsewhere.  The complement of a point is finite over the line along functions with
poles in the point and at infinity.  So the line looks like a projective curve if the ratios of the
coordinates need not multiply.

## Main definitions and results

* `FurtherNotions.EquivariantSheaf.affineLineCover`: the line with its cover.
* `FurtherNotions.EquivariantSheaf.not_finite_of_inftyValuation_le_one`: it is not finite over functions
  without a pole at infinity.
* `FurtherNotions.EquivariantSheaf.exists_wrongRatio`: functions that are inverse to each other in pairs
  and otherwise have the properties of ratios of coordinates.
-/

open AlgebraicGeometry FurtherTheory.EquivariantSheaf Polynomial

noncomputable section

namespace FurtherNotions.EquivariantSheaf

/-- The rational functions without poles outside the zeros of a polynomial. -/
def regularFunctions (g : ℂ[X]) : Subalgebra ℂ (RatFunc ℂ) where
  carrier := {f | ∃ (n : ℕ) (p : ℂ[X]), algebraMap ℂ[X] (RatFunc ℂ) g ^ n * f = algebraMap _ _ p}
  mul_mem' := by
    rintro f f' ⟨n, p, h⟩ ⟨m, q, h'⟩
    exact ⟨n + m, p * q, by rw [map_mul, ← h, ← h']; ring⟩
  add_mem' := by
    rintro f f' ⟨n, p, h⟩ ⟨m, q, h'⟩
    exact ⟨n + m, g ^ m * p + g ^ n * q, by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h, ← h']; ring⟩
  algebraMap_mem' c := ⟨0, C c, by rw [pow_zero, one_mul]; rfl⟩

theorem algebraMap_mem_regularFunctions (g p : ℂ[X]) :
    algebraMap ℂ[X] (RatFunc ℂ) p ∈ regularFunctions g :=
  ⟨0, p, by rw [pow_zero, one_mul]⟩

theorem regularFunctions_mono {g h : ℂ[X]} (hgh : g ∣ h) :
    regularFunctions g ≤ regularFunctions h := by
  obtain ⟨k, rfl⟩ := hgh
  rintro f ⟨n, p, hp⟩
  exact ⟨n, k ^ n * p, by rw [map_mul, map_mul, map_pow, ← hp]; ring⟩

theorem inv_mem_regularFunctions {g : ℂ[X]} (hg : g ≠ 0) :
    (algebraMap ℂ[X] (RatFunc ℂ) g)⁻¹ ∈ regularFunctions g :=
  ⟨1, 1, by rw [pow_one, map_one, mul_inv_cancel₀ (by simpa using hg)]⟩

variable {ι : Type} (a : ι → ℂ)

/-- The polynomial that vanishes in some of the points. -/
def pointsPolynomial (S : Finset ι) : ℂ[X] := ∏ i ∈ S, (X - C (a i))

theorem pointsPolynomial_ne_zero (S : Finset ι) : pointsPolynomial a S ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => X_sub_C_ne_zero (a i)

theorem monotone_regularFunctions : Monotone fun S : {s : Finset ι // s.Nonempty} =>
    regularFunctions (pointsPolynomial a S.1) := fun _ _ h =>
  regularFunctions_mono (Finset.prod_dvd_prod_of_subset _ _ _ h)

/-- **The affine line, covered by the complements of points.** -/
def affineLineCover : GradedRingDiagram {s : Finset ι // s.Nonempty} :=
  subalgebraCover (fun S => regularFunctions (pointsPolynomial a S.1)) (monotone_regularFunctions a)

/-- Removing more points inverts a function. -/
theorem isLocalizationAway_regularFunctions {g h k : ℂ[X]} (m : ℕ) (hk : k ≠ 0) (hgh : g ∣ h)
    (hkh : k ∣ h ^ m) (hh : h ∣ g * k) :
    letI := (Subalgebra.inclusion (regularFunctions_mono hgh)).toRingHom.toAlgebra
    IsLocalization.Away (⟨algebraMap ℂ[X] (RatFunc ℂ) k, algebraMap_mem_regularFunctions g k⟩ :
      regularFunctions g) (regularFunctions h) := by
  have hk' : algebraMap ℂ[X] (RatFunc ℂ) k ≠ 0 := by simpa using hk
  obtain ⟨q, hq⟩ := hkh
  refine isLocalizationAway_inclusion (regularFunctions_mono hgh) _
    ⟨(algebraMap ℂ[X] (RatFunc ℂ) k)⁻¹, ⟨m, q, ?_⟩, mul_inv_cancel₀ hk'⟩ fun x hx => ?_
  · rw [← map_pow, hq, map_mul]
    field_simp
  · obtain ⟨n, p, hp⟩ := regularFunctions_mono hh hx
    exact ⟨n, n, p, by rw [← hp, map_mul, mul_pow, mul_assoc]⟩

theorem isLocalizationAway_regularFunctions_of_associated {g h k : ℂ[X]} (m : ℕ) (hk : k ≠ 0)
    (hgh : g ∣ h) (hkh : k ∣ h ^ m) (hh : h ∣ g * k) {f : regularFunctions g}
    (u : (regularFunctions g)ˣ) (hf : algebraMap ℂ[X] (RatFunc ℂ) k * u.1 = f) :
    letI := (Subalgebra.inclusion (regularFunctions_mono hgh)).toRingHom.toAlgebra
    IsLocalization.Away f (regularFunctions h) := by
  let _ := (Subalgebra.inclusion (regularFunctions_mono hgh)).toRingHom.toAlgebra
  have h1 := isLocalizationAway_regularFunctions m hk hgh hkh hh
  exact .of_associated (r := ⟨_, algebraMap_mem_regularFunctions g k⟩) ⟨u, Subtype.ext hf⟩

theorem smooth_regularFunctions {g : ℂ[X]} (hg : g ≠ 0) :
    Algebra.Smooth ℂ (regularFunctions g) := by
  have h1 : regularFunctions 1 = (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)).range := by
    refine le_antisymm ?_ ?_
    · rintro f ⟨n, p, hp⟩
      exact ⟨p, by simpa using hp.symm⟩
    · rintro _ ⟨p, rfl⟩
      exact algebraMap_mem_regularFunctions 1 p
  have h2 : Algebra.Smooth ℂ (regularFunctions 1) := by
    have := smooth_polynomial
    rw [h1]
    exact .of_equiv (AlgEquiv.ofInjective _ (RatFunc.algebraMap_injective ℂ))
  let _ := (Subalgebra.inclusion (regularFunctions_mono (one_dvd g))).toRingHom.toAlgebra
  have h3 := isLocalizationAway_regularFunctions 1 hg (one_dvd g) (pow_one g).symm.dvd
    (one_mul g).symm.dvd
  have h4 : Algebra.Smooth (regularFunctions 1) (regularFunctions g) := .of_isLocalization_Away
    (⟨algebraMap ℂ[X] (RatFunc ℂ) g, algebraMap_mem_regularFunctions 1 g⟩ : regularFunctions 1)
  have h5 : IsScalarTower ℂ (regularFunctions 1) (regularFunctions g) :=
    .of_algebraMap_eq fun _ => rfl
  exact .comp ℂ (regularFunctions 1) (regularFunctions g)

/-- The polynomials of two sets of points generate that of their union. -/
theorem pointsPolynomial_dvd_mul {U V W : {s : Finset ι // s.Nonempty}} (h : IsLUB {U, V} W) :
    pointsPolynomial a W.1 ∣ pointsPolynomial a U.1 * pointsPolynomial a V.1 := by
  classical
  have h1 : W = ⟨U.1 ∪ V.1, U.2.mono Finset.subset_union_left⟩ := h.unique ⟨by
    rintro _ (rfl | rfl)
    exacts [Finset.subset_union_left, Finset.subset_union_right], fun T hT =>
      Finset.union_subset (hT (Set.mem_insert U {V})) (hT (Set.mem_insert_of_mem U rfl))⟩
  rw [h1]
  exact ⟨pointsPolynomial a (U.1 ∩ V.1), (Finset.prod_union_inter ..).symm⟩

theorem exists_function_affineLineCover {U V : {s : Finset ι // s.Nonempty}} (_ : U ≤ V) :
    ∃ g : (affineLineCover a).ring U, ∀ {W T : {s : Finset ι // s.Nonempty}} (hW : U ≤ W)
      (hT : W ≤ T), IsLUB {V, W} T →
        letI := ((affineLineCover a).res hT).toRingHom.toAlgebra
        IsLocalization.Away ((affineLineCover a).res hW g) ((affineLineCover a).ring T) :=
  ⟨⟨algebraMap ℂ[X] (RatFunc ℂ) (pointsPolynomial a V.1), algebraMap_mem_regularFunctions _ _⟩,
    fun _ hT hlub => isLocalizationAway_regularFunctions 1 (pointsPolynomial_ne_zero a V.1)
      (Finset.prod_dvd_prod_of_subset _ _ _ hT)
      ((Finset.prod_dvd_prod_of_subset _ _ _ (hlub.1 (Set.mem_insert _ _))).trans
        (pow_one _).symm.dvd)
      ((pointsPolynomial_dvd_mul a hlub).trans (mul_comm _ _).dvd)⟩

theorem separated_affineLineCover {U V W : {s : Finset ι // s.Nonempty}} (hU : U ≤ W) (hV : V ≤ W)
    (h : IsLUB {U, V} W) :
    ((affineLineCover a).res hU).range ⊔ ((affineLineCover a).res hV).range = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨n, p, hp⟩ := regularFunctions_mono (pointsPolynomial_dvd_mul a h) x.2
  let u := algebraMap ℂ[X] (RatFunc ℂ) (pointsPolynomial a U.1)
  let v := algebraMap ℂ[X] (RatFunc ℂ) (pointsPolynomial a V.1)
  have hu : u ≠ 0 := by simpa [u] using pointsPolynomial_ne_zero a U.1
  have hv : v ≠ 0 := by simpa [v] using pointsPolynomial_ne_zero a V.1
  let y : (affineLineCover a).ring U :=
    ⟨u⁻¹ ^ n, pow_mem (inv_mem_regularFunctions (pointsPolynomial_ne_zero a U.1)) n⟩
  let z : (affineLineCover a).ring V :=
    ⟨v⁻¹ ^ n * algebraMap ℂ[X] (RatFunc ℂ) p,
      mul_mem (pow_mem (inv_mem_regularFunctions (pointsPolynomial_ne_zero a V.1)) n)
        (algebraMap_mem_regularFunctions _ p)⟩
  have h1 : x = (affineLineCover a).res hU y * (affineLineCover a).res hV z := by
    refine Subtype.ext (show x.1 = u⁻¹ ^ n * (v⁻¹ ^ n * algebraMap ℂ[X] (RatFunc ℂ) p) from ?_)
    rw [← hp, map_mul, mul_pow]
    show x.1 = u⁻¹ ^ n * (v⁻¹ ^ n * (u ^ n * v ^ n * x.1))
    rw [inv_pow, inv_pow]
    field_simp
  rw [h1]
  exact mul_mem (le_sup_left (α := Subalgebra ℂ ((affineLineCover a).ring W)) ⟨y, rfl⟩)
    (le_sup_right (α := Subalgebra ℂ ((affineLineCover a).ring W)) ⟨z, rfl⟩)

section WrongRatios

variable (b : Fin 3 → ℂ)

/-- The coordinate with the origin in a point. -/
def pointCoordinate (i : Fin 3) : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) (X - C (b i))

theorem pointCoordinate_ne_zero (i : Fin 3) : pointCoordinate b i ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).2 (X_sub_C_ne_zero (b i))

/-- The order of the zero of a ratio. -/
def zeroOrder (i j : Fin 3) : ℕ := if j = i + 1 then 2 else 1

/-- Functions with one zero on the complement of a point, which are inverse to each other in pairs
but are no ratios of coordinates. -/
def wrongRatio (i j : Fin 3) : RatFunc ℂ :=
  if j = i then 1 else pointCoordinate b j ^ zeroOrder i j * (pointCoordinate b i)⁻¹ ^ zeroOrder j i

theorem wrongRatio_self (i : Fin 3) : wrongRatio b i i = 1 := if_pos rfl

theorem wrongRatio_mul_wrongRatio (i j : Fin 3) : wrongRatio b i j * wrongRatio b j i = 1 := by
  by_cases h : j = i
  · subst h
    rw [wrongRatio_self, one_mul]
  · have hi := pointCoordinate_ne_zero b i
    have hj := pointCoordinate_ne_zero b j
    rw [wrongRatio, if_neg h, wrongRatio, if_neg (Ne.symm h), inv_pow, inv_pow]
    field_simp

/-- The coordinate with the origin in a point is invertible on its complement. -/
def pointUnit (i : Fin 3) : (regularFunctions (pointsPolynomial b {i}))ˣ where
  val := ⟨pointCoordinate b i, algebraMap_mem_regularFunctions _ _⟩
  inv := ⟨(pointCoordinate b i)⁻¹, by
    have h := inv_mem_regularFunctions (pointsPolynomial_ne_zero b {i})
    rwa [pointsPolynomial, Finset.prod_singleton] at h ⊢⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (pointCoordinate_ne_zero b i))
  inv_val := Subtype.ext (inv_mul_cancel₀ (pointCoordinate_ne_zero b i))

theorem wrongRatio_mem (i j : Fin 3) :
    wrongRatio b i j ∈ regularFunctions (pointsPolynomial b {i}) := by
  unfold wrongRatio
  split_ifs
  · exact one_mem _
  · exact mul_mem (pow_mem (algebraMap_mem_regularFunctions _ _) _)
      (pow_mem (pointUnit b i).inv.2 _)

/-- The intersection of some charts is cut out by the wrong ratios. -/
theorem isLocalizationAway_wrongRatio {i : Fin 3} {S : Finset (Fin 3)} (hi : i ∈ S)
    (h : pointsPolynomial b {i} ∣ pointsPolynomial b S) :
    letI := (Subalgebra.inclusion (regularFunctions_mono h)).toRingHom.toAlgebra
    IsLocalization.Away (∏ j ∈ S, (⟨wrongRatio b i j, wrongRatio_mem b i j⟩ :
      regularFunctions (pointsPolynomial b {i}))) (regularFunctions (pointsPolynomial b S)) := by
  refine isLocalizationAway_regularFunctions_of_associated
    (k := ∏ j ∈ S.erase i, (X - C (b j)) ^ zeroOrder i j) 2
    (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (X_sub_C_ne_zero (b j))) h ?_ ?_
    (∏ j ∈ S.erase i, (pointUnit b i)⁻¹ ^ zeroOrder j i) ?_
  · rw [pointsPolynomial, ← Finset.mul_prod_erase S _ hi, mul_pow, ← Finset.prod_pow]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => pow_dvd_pow _ ?_).mul_left _
    unfold zeroOrder
    split_ifs <;> decide
  · rw [pointsPolynomial, pointsPolynomial, ← Finset.mul_prod_erase S _ hi, Finset.prod_singleton]
    refine mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun j _ => dvd_pow_self _ ?_)
    unfold zeroOrder
    split_ifs <;> decide
  · have h1 : ((∏ j ∈ S.erase i, (pointUnit b i)⁻¹ ^ zeroOrder j i :
        (regularFunctions (pointsPolynomial b {i}))ˣ).1 : RatFunc ℂ) =
        ∏ j ∈ S.erase i, (pointCoordinate b i)⁻¹ ^ zeroOrder j i := by
      simp only [Units.coe_prod, SubmonoidClass.coe_finsetProd]
      rfl
    have h2 : ((∏ j ∈ S, (⟨wrongRatio b i j, wrongRatio_mem b i j⟩ :
        regularFunctions (pointsPolynomial b {i})) : regularFunctions _) : RatFunc ℂ) =
        ∏ j ∈ S, wrongRatio b i j := SubmonoidClass.coe_finsetProd _ _
    rw [h1, h2, ← Finset.mul_prod_erase S _ hi, wrongRatio_self, one_mul, map_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [wrongRatio, if_neg (Finset.ne_of_mem_erase hj), map_pow]
    rfl

/-- A root of a monic quadratic polynomial is integral. -/
theorem isIntegral_of_quadratic {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {x : B}
    (u v : A) (h : x ^ 2 + algebraMap A B u * x + algebraMap A B v = 0) : IsIntegral A x :=
  ⟨X ^ 2 + C u * X + C v, by monicity!, by simpa using h⟩

/-- The functions on a chart are finite over the wrong ratios, which have poles in its ends. -/
theorem finite_adjoin_wrongRatio (hb : Function.Injective b) (i : Fin 3) :
    Module.Finite (Algebra.adjoin ℂ (Set.range fun j => (⟨wrongRatio b i j, wrongRatio_mem b i j⟩ :
      regularFunctions (pointsPolynomial b {i})))) (regularFunctions (pointsPolynomial b {i})) := by
  let F := regularFunctions (pointsPolynomial b {i})
  let r : Fin 3 → F := fun j => ⟨wrongRatio b i j, wrongRatio_mem b i j⟩
  let B := Algebra.adjoin ℂ (Set.range r)
  let f : B := ⟨r (i + 1), Algebra.subset_adjoin ⟨i + 1, rfl⟩⟩
  have hi : ∀ i : Fin 3, i + 1 ≠ i ∧ i ≠ i + 1 + 1 := by decide
  let e : ℂ := b i - b (i + 1)
  have he : e ≠ 0 := sub_ne_zero.2 (hb.ne (hi i).1.symm)
  let y := pointCoordinate b i
  have hy : y ≠ 0 := pointCoordinate_ne_zero b i
  let c : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) e
  have hc : c ≠ 0 := (_root_.map_ne_zero _).2 he
  have hf : y * wrongRatio b i (i + 1) = (y + c) ^ 2 := by
    have h1 : y + c = pointCoordinate b (i + 1) := by
      have h2 : c = algebraMap ℂ[X] (RatFunc ℂ) (C e) := rfl
      show algebraMap ℂ[X] (RatFunc ℂ) (X - C (b i)) + c = algebraMap ℂ[X] (RatFunc ℂ) _
      rw [h2, ← map_add]
      congr 1
      simp [e]
    rw [h1, wrongRatio, if_neg (hi i).1, zeroOrder, if_pos rfl, zeroOrder, if_neg (hi i).2, pow_one,
      mul_left_comm, mul_inv_cancel₀ hy, mul_one]
  have h1 : IsIntegral B (pointUnit b i).1 := isIntegral_of_quadratic (algebraMap ℂ B (2 * e) - f)
    (algebraMap ℂ B (e ^ 2)) (Subtype.ext (by
      show y ^ 2 + (algebraMap ℂ (RatFunc ℂ) (2 * e) - wrongRatio b i (i + 1)) * y +
        algebraMap ℂ (RatFunc ℂ) (e ^ 2) = 0
      rw [map_mul, map_pow, map_ofNat]
      linear_combination -hf))
  have h2 : IsIntegral B (pointUnit b i).2 := isIntegral_of_quadratic
    (algebraMap ℂ B (e ^ 2)⁻¹ * (algebraMap ℂ B (2 * e) - f)) (algebraMap ℂ B (e ^ 2)⁻¹)
      (Subtype.ext (by
        show y⁻¹ ^ 2 + algebraMap ℂ (RatFunc ℂ) (e ^ 2)⁻¹ *
          (algebraMap ℂ (RatFunc ℂ) (2 * e) - wrongRatio b i (i + 1)) * y⁻¹ +
            algebraMap ℂ (RatFunc ℂ) (e ^ 2)⁻¹ = 0
        rw [map_inv₀, map_mul, map_pow, map_ofNat]
        show y⁻¹ ^ 2 + (c ^ 2)⁻¹ * (2 * c - wrongRatio b i (i + 1)) * y⁻¹ + (c ^ 2)⁻¹ = 0
        field_simp
        linear_combination -hf))
  have h3 : Algebra.FiniteType ℂ F :=
    have := smooth_regularFunctions (pointsPolynomial_ne_zero b {i})
    inferInstance
  have h4 : Algebra.FiniteType B F := .of_restrictScalars_finiteType ℂ B F
  have h5 : Algebra.IsIntegral B F := ⟨fun x => by
    obtain ⟨n, p, hp⟩ := x.2
    let z : F := (pointUnit b i).1 + algebraMap ℂ F (b i)
    have hz : IsIntegral B z := h1.add (isIntegral_algebraMap (x := algebraMap ℂ B (b i)))
    have hpz : aeval z p ∈ (integralClosure B F).restrictScalars ℂ :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 hz) (aeval_mem_adjoin_singleton ℂ z)
    have hx : x = aeval z p * (pointUnit b i).2 ^ n := by
      have hz' : (z : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) X := by
        show algebraMap ℂ[X] (RatFunc ℂ) (X - C (b i)) + algebraMap ℂ[X] (RatFunc ℂ) (C (b i)) = _
        rw [← map_add, sub_add_cancel]
      refine Subtype.ext (show x.1 = (aeval z p : F).1 * y⁻¹ ^ n from ?_)
      rw [aeval_subalgebra_coe, hz', aeval_algebraMap_apply, aeval_X_left_apply, ← hp,
        pointsPolynomial, Finset.prod_singleton]
      show x.1 = y ^ n * x.1 * y⁻¹ ^ n
      rw [inv_pow]
      field_simp
    rw [hx]
    exact IsIntegral.mul hpz (h2.pow n)⟩
  exact Algebra.IsIntegral.finite

/-- **Wrong ratios on the affine line**: on each chart, the complement of a point, they have the
loci where they do not vanish and the finiteness of ratios of coordinates, and they are inverse to
each other in pairs. -/
theorem exists_wrongRatio (hb : Function.Injective b) :
    ∃ r : ∀ i : Fin 3, Fin 3 → (affineLineCover b).ring ⟨{i}, Finset.singleton_nonempty i⟩,
      (∀ i, r i i = 1) ∧
      (∀ (i j : Fin 3) (S : {s : Finset (Fin 3) // s.Nonempty}) (hi : ⟨{i}, _⟩ ≤ S)
        (hj : ⟨{j}, _⟩ ≤ S),
        (affineLineCover b).res hi (r i j) * (affineLineCover b).res hj (r j i) = 1) ∧
      (∀ (i : Fin 3) (S : {s : Finset (Fin 3) // s.Nonempty}) (hi : ⟨{i}, _⟩ ≤ S),
        letI := ((affineLineCover b).res hi).toRingHom.toAlgebra
        IsLocalization.Away (∏ j ∈ S.1, r i j) ((affineLineCover b).ring S)) ∧
      ∀ i, Module.Finite (Algebra.adjoin ℂ (Set.range (r i)))
        ((affineLineCover b).ring ⟨{i}, Finset.singleton_nonempty i⟩) :=
  ⟨fun i j => ⟨wrongRatio b i j, wrongRatio_mem b i j⟩, fun i => Subtype.ext (wrongRatio_self b i),
    fun i j _ _ _ => Subtype.ext (wrongRatio_mul_wrongRatio b i j),
    fun _ _ hi => isLocalizationAway_wrongRatio b (Finset.singleton_subset_iff.1 hi)
      (Finset.prod_dvd_prod_of_subset _ _ _ hi),
    finite_adjoin_wrongRatio b hb⟩

end WrongRatios

open scoped Classical in
/-- The line is not finite over functions without a pole at infinity. -/
theorem not_finite_of_inftyValuation_le_one {F : Subalgebra ℂ (RatFunc ℂ)} (hF : RatFunc.X ∈ F)
    {s : Set F} (hs : ∀ f ∈ s, RatFunc.inftyValuation ℂ (f : RatFunc ℂ) ≤ 1) :
    ¬Module.Finite (Algebra.adjoin ℂ s) F := fun _ => by
  let v := RatFunc.inftyValuation ℂ
  have h1 : ∀ f ∈ Algebra.adjoin ℂ s, (f : RatFunc ℂ) ∈ v.integer := fun f hf => by
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap c =>
      show v (RatFunc.C c) ≤ 1
      by_cases hc : c = 0
      · rw [hc, map_zero, map_zero]
        exact zero_le_one
      · exact (RatFunc.inftyValuation.C ℂ hc).le
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have h2 : IsIntegral (Algebra.adjoin ℂ s) (⟨RatFunc.X, hF⟩ : F) := IsIntegral.of_finite _ _
  have h3 : IsIntegral v.integer (RatFunc.X : RatFunc ℂ) := h2.map_of_comp_eq
    ((F.val.toRingHom.comp (algebraMap (Algebra.adjoin ℂ s) F)).codRestrict v.integer
      fun f => h1 f f.2) F.val.toRingHom rfl
  have h4 : v RatFunc.X ≤ 1 := (Valuation.integer.integers v).mem_of_integral h3
  rw [RatFunc.inftyValuation.X] at h4
  exact absurd h4 (by decide)

end FurtherNotions.EquivariantSheaf
