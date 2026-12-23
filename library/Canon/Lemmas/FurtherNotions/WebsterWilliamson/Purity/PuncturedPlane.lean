import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.ConstantCone
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClassHomotopy
import Canon.Lemmas.StatementNotions.WebsterWilliamson.TorusPower

/-!
# The plane without the origin

The plane without the origin has the cohomology of the circle, and the map `z ↦ z ^ 2` multiplies
its classes of degree `d` by `2 ^ d`.

## Main definitions and results

* `FurtherNotions.WebsterWilliamson.squareMap`, `FurtherNotions.WebsterWilliamson.origin`: the map
  `z ↦ z ^ 2` of the plane and the origin.
* `FurtherNotions.WebsterWilliamson.isUnitCone_puncturedPlane`
* `FurtherNotions.WebsterWilliamson.pullClass_complMap_origin`
-/

universe w

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal
open StatementNotions.WebsterWilliamson WebsterWilliamson.FrobeniusSheaf
open scoped unitInterval

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- The units of adjunctions with isomorphic left adjoints agree up to an isomorphism. -/
theorem exists_unit_comp_iso {C D : Type*} [Category* C] [Category* D] {L L' : C ⥤ D}
    {G G' : D ⥤ C} (adj : L ⊣ G) (adj' : L' ⊣ G') (e : L ≅ L') (E : C) :
    ∃ i : G.obj (L.obj E) ≅ G'.obj (L'.obj E), adj.unit.app E ≫ i.hom = adj'.unit.app E := by
  refine ⟨(conjugateIsoEquiv adj adj' e.symm).app (L.obj E) ≪≫ G'.mapIso (e.app E), ?_⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (unit_conjugateEquiv adj adj' e.inv E)).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) ((G'.map_comp _ _).symm.trans ((congrArg G'.map
    (e.inv_hom_id_app E)).trans (G'.map_id _)))).trans (Category.comp_id _)

/-- The map `z ↦ z ^ 2` of the plane. -/
def squareMap : TopCat.of ℂ ⟶ TopCat.of ℂ := TopCat.ofHom ⟨fun z ↦ z ^ 2, continuous_pow 2⟩

/-- The origin of the plane. -/
def origin : InvariantClosed squareMap :=
  ⟨⟨{0}, isClosed_singleton⟩, Set.ext fun _ ↦ pow_eq_zero_iff two_ne_zero⟩

/-- The plane without the origin. -/
abbrev PuncturedPlane : TopCat.{0} := (Opens.toTopCat (TopCat.of ℂ)).obj origin.1.compl

/-- The points of the plane without the origin are not zero. -/
theorem coe_ne_zero (z : PuncturedPlane) : (z.1 : ℂ) ≠ 0 := z.2

instance : T2Space PuncturedPlane := inferInstanceAs (T2Space (origin.1.compl : Set ℂ))

instance : Nonempty PuncturedPlane := ⟨⟨1, one_ne_zero⟩⟩

/-- The map of the plane without the origin to the circle. -/
def toCircle : PuncturedPlane ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun z ↦ ⟨(‖(z.1 : ℂ)‖ : ℂ)⁻¹ * z.1, mem_sphere_zero_iff_norm.2 (by
    simp [coe_ne_zero z])⟩, by
      refine Continuous.subtype_mk (Continuous.mul (Continuous.inv₀ (by fun_prop) fun z ↦ ?_)
        (by fun_prop)) _
      simpa using coe_ne_zero z⟩

variable {k : Type} [Field k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- The inverse image of complexes of sheaves from the circle to the plane without the origin is
fully faithful. -/
theorem isIso_unit_toCircle : IsIso (directImageAdjunction k toCircle).unit := by
  let c (p : PuncturedPlane × I) : ℝ := 1 - p.2 + p.2 * ‖(p.1.1 : ℂ)‖⁻¹
  have hc (p) : 0 < c p := by
    have h := norm_pos_iff.2 (coe_ne_zero p.1)
    obtain h₀ | h₀ := p.2.2.1.eq_or_lt
    · simp [c, ← h₀]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 p.2.2.2) (by positivity)
  have hc' : Continuous c := by
    have : Continuous fun p : PuncturedPlane × I ↦ ‖(p.1.1 : ℂ)‖⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p ↦ norm_ne_zero_iff.2 (coe_ne_zero p.1)
    fun_prop
  let s : TopCat.of Circle ⟶ PuncturedPlane :=
    TopCat.ofHom ⟨fun z ↦ ⟨z, z.coe_ne_zero⟩, by fun_prop⟩
  let h : TopCat.of (PuncturedPlane × I) ⟶ PuncturedPlane :=
    TopCat.ofHom ⟨fun p ↦ ⟨(c p : ℂ) * p.1.1, mul_ne_zero (Complex.ofReal_ne_zero.2 (hc p).ne')
      (coe_ne_zero p.1)⟩, by fun_prop⟩
  refine isIso_unit_of_fibreHomotopy (s := s) ?_ h ?_ ?_ ?_
  · ext z
    change ((‖(z : ℂ)‖ : ℂ)⁻¹ * z : ℂ) = z
    rw [z.norm_coe, Complex.ofReal_one, inv_one, one_mul]
  · ext z
    refine Subtype.ext ?_
    change ((1 - (0 : ℝ) + (0 : ℝ) * ‖(z.1 : ℂ)‖⁻¹ : ℝ) * z.1 : ℂ) = z.1
    simp
  · ext z
    refine Subtype.ext ?_
    change ((1 - (1 : ℝ) + (1 : ℝ) * ‖(z.1 : ℂ)‖⁻¹ : ℝ) * z.1 : ℂ) = (‖(z.1 : ℂ)‖ : ℂ)⁻¹ * z.1
    simp
  · ext p
    change ((‖(c p * p.1.1 : ℂ)‖ : ℂ)⁻¹ * (c p * p.1.1) : ℂ) = (‖(p.1.1 : ℂ)‖ : ℂ)⁻¹ * p.1.1
    have h₁ := Complex.ofReal_ne_zero.2 (hc p).ne'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc p).le, Complex.ofReal_mul, mul_inv,
      mul_mul_mul_comm, inv_mul_cancel₀ h₁, one_mul]

/-- The reduced cohomology of the plane without the origin. -/
theorem isUnitCone_puncturedPlane (E : DPlus k (TopCat.of PUnit.{1})) :
    IsUnitCone (toPoint PuncturedPlane) E (E⟦(-1 : ℤ)⟧) := by
  let q := toPoint (TopCat.of Circle)
  obtain ⟨i, hi⟩ := exists_unit_comp_iso ((directImageAdjunction k q).comp
    (directImageAdjunction k toCircle)) (directImageAdjunction k (toPoint PuncturedPlane))
      (inverseImagePlusCompIso toCircle q) E
  rw [Adjunction.comp_unit_app, Category.assoc] at hi
  have := isIso_unit_toCircle (k := k)
  exact IsConeOf.of_iso (isUnitCone_circle E) (Iso.refl _) ((directImagePlus k q).mapIso
    ((asIso (directImageAdjunction k toCircle).unit).app _) ≪≫ i)
      (hi.trans (Category.id_comp _).symm) (Iso.refl _)

attribute [local instance] sheafLinear

/-- The classes of degree zero of the plane without the origin are the scalars. -/
theorem exists_smul_oneClass_puncturedPlane (b : CohomologyClass k PuncturedPlane 0) :
    ∃ r : k, r • oneClass k _ = b := by
  obtain ⟨a, rfl⟩ := pullClass_surjective isIso_unit_toCircle 0 b
  obtain ⟨r, rfl⟩ := exists_smul_oneClass_circle a
  exact ⟨r, by rw [pullClass_smul, pullClass_one]⟩

/-- The map `z ↦ z ^ 2` multiplies the classes of degree `d` of the plane without the origin by
`2 ^ d`. -/
theorem pullClass_complMap_origin (d : ℤ) (a : CohomologyClass k PuncturedPlane d) :
    pullClass (complMap origin) a = (2 : k) ^ d • a := by
  obtain hd | hd := lt_or_ge d 0
  · rw [cohomologyClass_eq_zero_of_neg hd a, pullClass_zero, smul_zero]
  lift d to ℕ using hd
  let e : TopCat.of Circle ⟶ TopCat.of (Fin 1 → Circle) := TopCat.ofHom ⟨fun z _ ↦ z, by fun_prop⟩
  have : IsIso e := ⟨TopCat.ofHom ⟨fun z ↦ z 0, by fun_prop⟩, rfl, by
    ext z i
    fin_cases i
    rfl⟩
  obtain ⟨b, rfl⟩ := pullClass_surjective isIso_unit_toCircle d a
  obtain ⟨b, rfl⟩ := pullClass_surjective (isIso_unit_of_isIso e) d b
  have h : (complMap origin ≫ toCircle) ≫ e = (toCircle ≫ e) ≫ powMap 2 (Fin 1 → Circle) := by
    ext z i
    change ((‖(z.1 ^ 2 : ℂ)‖ : ℂ)⁻¹ * z.1 ^ 2 : ℂ) = ((‖(z.1 : ℂ)‖ : ℂ)⁻¹ * z.1) ^ 2
    rw [norm_pow, Complex.ofReal_pow, mul_pow, inv_pow]
  rw [← pullClass_comp toCircle e, ← pullClass_comp, ← Category.assoc, h, pullClass_comp,
    pullClass_powMap_torus, pullClass_smul, zpow_natCast, Nat.cast_two]

end FurtherNotions.WebsterWilliamson
