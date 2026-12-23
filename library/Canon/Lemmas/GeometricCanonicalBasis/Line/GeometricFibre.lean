import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.Line.ConstantUnit
import Canon.Lemmas.GeometricCanonicalBasis.Line.PointHoms
import Canon.Lemmas.GeometricCanonicalBasis.Line.SingleTarget
import Canon.Lemmas.GeometricCanonicalBasis.PerversePoint

/-!
# The lemma on lines over a geometric point

Let `f : X ⟶ Spec κ` be a morphism to a geometric point and let `η : K ⟶ f^* M` be a morphism of
constructible complexes such that no nonzero morphism `g` from `M` to a shift of the constant sheaf
satisfies `η ≫ f^* g = 0`. For example, `η` is the unit of an adjunction between `f^*` and a left
adjoint functor. We show that `M` and the cone of `η` lie in smaller degrees than expected, if the
constant sheaf on `X` is the direct image of the constant sheaf at a point `ξ` and `K` lies in
smaller degrees at `ξ`.

## Main results

* `isLE_of_generic`: the degrees of `M`.
* `isLE_cone_of_generic`: the degrees of the cone of `η` at `ξ`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime]

section Constant

variable (ℓ) (X : Scheme.{u}) (n : ℤ)

open Plus.TStructure in
/-- The constant sheaf shifted to degree `n` has no cohomology above `n`. -/
theorem isLE_constant_shift : ((AdicComplex.constant ℓ X)⟦-n⟧).IsLE n :=
  have : (AdicComplex.constant ℓ X).IsLE 0 :=
    inferInstanceAs (((Plus.singleFunctor _ 0).obj _).IsLE 0)
  t.isLE_shift _ 0 _ _

open Plus.TStructure in
/-- The constant sheaf shifted to degree `n` has no cohomology below `n`. -/
theorem isGE_constant_shift : ((AdicComplex.constant ℓ X)⟦-n⟧).IsGE n :=
  have : (AdicComplex.constant ℓ X).IsGE 0 :=
    inferInstanceAs (((Plus.singleFunctor _ 0).obj _).IsGE 0)
  t.isGE_shift _ 0 _ _

/-- The shifted constant sheaf has cohomology in one degree. -/
noncomputable def homologyConstantShiftIso :
    (Plus.homologyFunctor _ n).obj ((AdicComplex.constant ℓ X)⟦-n⟧) ≅ SheafOfModules.unit _ :=
  homologyShiftIso _ _ n 0 (neg_add_cancel n) ≪≫ homologySingleIso _ 0

end Constant

variable {W X Y Z : Scheme.{u}}

/-- The cohomology of the inverse image of a complex at a geometric point. -/
noncomputable def homologyPullbackIso (f : X ⟶ W) (ξ : Y ⟶ X) (ρ : Z ⟶ Y) (a : ℤ) :
    AdicComplex.pullback ℓ f ⋙ AdicComplex.pullback ℓ ξ ⋙ AdicComplex.pullback ℓ ρ ⋙
      Plus.homologyFunctor _ a ≅
    Plus.homologyFunctor _ a ⋙ AdicSheaf.pullback ℓ f ⋙ AdicSheaf.pullback ℓ ξ ⋙
      AdicSheaf.pullback ℓ ρ :=
  Functor.isoWhiskerLeft (AdicComplex.pullback ℓ f ⋙ AdicComplex.pullback ℓ ξ)
      (AdicComplex.pullbackHomologyIso ℓ ρ a) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (AdicComplex.pullback ℓ f)
      (AdicComplex.pullbackHomologyIso ℓ ξ a)) (AdicSheaf.pullback ℓ ρ) ≪≫
    Functor.isoWhiskerRight (AdicComplex.pullbackHomologyIso ℓ f a)
      (AdicSheaf.pullback ℓ ξ ⋙ AdicSheaf.pullback ℓ ρ)

variable {ξ : Y ⟶ X}
  (hξ : ∀ U : X.ProEt, Function.Bijective
    (adicFunctionsComp.{u + 1} ℓ (proEtBaseChangeFst ξ U).base.hom))

include hξ

/-- A morphism from a complex in degrees at most `a + 1` to a shift of the constant sheaf in degree
`a` vanishes if it vanishes on cohomology at a geometric point `ρ` over `ξ` and the complex lies in
degrees at most `a` at `ξ`. -/
theorem eq_zero_of_generic (ρ : Z ⟶ Y) [Surjective ρ] {K L : AdicComplex ℓ X} (a : ℤ)
    [K.IsLE (a + 1)] [((AdicComplex.pullback ℓ ξ).obj K).IsLE a] [L.IsGE a] [L.IsLE a]
    (e : (Plus.homologyFunctor _ a).obj L ≅ SheafOfModules.unit _) {φ : K ⟶ L}
    (hφ : (Plus.homologyFunctor _ a).map
      ((AdicComplex.pullback ℓ ρ).map ((AdicComplex.pullback ℓ ξ).map φ)) = 0) : φ = 0 := by
  have := isIso_unit_app_of_bijective e hξ
  refine eq_zero_of_map_eq_zero (AdicSheaf.pullbackPushforwardAdjunction ℓ ξ)
    (AdicComplex.pullbackHomologyIso ℓ ξ) a ?_
  have := isGE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ ξ) L a
  let e' : (Plus.homologyFunctor _ a).obj ((AdicComplex.pullback ℓ ξ).obj L) ≅
      SheafOfModules.unit _ := (AdicComplex.pullbackHomologyIso ℓ ξ a).app L ≪≫
    (AdicSheaf.pullback ℓ ξ).mapIso e ≪≫ AdicSheaf.pullbackUnitIso ℓ ξ
  have := mono_unit_app_of_surjective ρ e'
  exact plus_eq_zero_of_homologyMap_eq_zero a _ (homologyMap_eq_zero_of_map_eq_zero
    (AdicSheaf.pullbackPushforwardAdjunction ℓ ρ) (AdicComplex.pullbackHomologyIso ℓ ρ) hφ)

section

variable {f : X ⟶ W} {K : AdicComplex ℓ X} {M : AdicComplex ℓ W}
  {η : K ⟶ (AdicComplex.pullback ℓ f).obj M}
  (hη : ∀ (n : ℤ) (g : M ⟶ (AdicComplex.constant ℓ _)⟦n⟧),
    η ≫ (AdicComplex.pullback ℓ f).map g = 0 → g = 0)

include hη

/-- A morphism to a shifted constant sheaf is zero if its composite with `η` vanishes on the top
cohomology at the point. -/
theorem eq_zero_of_comp_pullback_map_generic (ρ : Z ⟶ Y) [Surjective ρ] (a : ℤ) [K.IsLE (a + 1)]
    [((AdicComplex.pullback ℓ ξ).obj K).IsLE a] {g : M ⟶ (AdicComplex.constant ℓ _)⟦-a⟧}
    (hg : (Plus.homologyFunctor _ a).map ((AdicComplex.pullback ℓ ρ).map
      ((AdicComplex.pullback ℓ ξ).map (η ≫ (AdicComplex.pullback ℓ f).map g))) = 0) : g = 0 := by
  have := isLE_constant_shift ℓ W a
  have := isGE_constant_shift ℓ W a
  have := isLE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ f)
    ((AdicComplex.constant ℓ W)⟦-a⟧) a
  have := isGE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ f)
    ((AdicComplex.constant ℓ W)⟦-a⟧) a
  exact hη _ g (eq_zero_of_generic hξ ρ a
    ((AdicComplex.pullbackHomologyIso ℓ f a).app _ ≪≫ (AdicSheaf.pullback ℓ f).mapIso
      (homologyConstantShiftIso ℓ W a) ≪≫ AdicSheaf.pullbackUnitIso ℓ f) hg)

end

section

variable {κ : Type u} [Field κ] [IsAlgClosed κ] {f : X ⟶ Spec (.of κ)} {K : AdicComplex ℓ X}
  {M : AdicComplex ℓ (Spec (.of κ))} {η : K ⟶ (AdicComplex.pullback ℓ f).obj M}
  (hη : ∀ (n : ℤ) (g : M ⟶ (AdicComplex.constant ℓ _)⟦n⟧),
    η ≫ (AdicComplex.pullback ℓ f).map g = 0 → g = 0) (hM : M.IsConstructible) (a : ℤ)
  [K.IsLE (a + 1)] [((AdicComplex.pullback ℓ ξ).obj K).IsLE a]

include hη hM

open Plus.TStructure in
/-- The complex `M` lies in degrees at most `a`. -/
theorem isLE_of_generic : M.IsLE a := by
  have step (b : ℤ) (hb : a ≤ b) (h : M.IsLE (b + 1)) : M.IsLE b := by
    refine (plus_isLE_iff _ _).2 fun i hi ↦ ?_
    obtain hi | rfl := (show b + 1 ≤ i by lia).lt_or_eq
    · exact (plus_isLE_iff _ _).1 h i hi
    by_contra h'
    obtain ⟨φ, hφ⟩ := exists_ne_zero_of_isLisse (isLisse_of_isConstructible (hM.2 (b + 1))) h'
    have := isLE_constant_shift ℓ (Spec (.of κ)) (b + 1)
    have := isGE_constant_shift ℓ (Spec (.of κ)) (b + 1)
    let e := homologyConstantShiftIso ℓ (Spec (.of κ)) (b + 1)
    obtain ⟨g, hg⟩ := exists_homologyMap_eq (b + 1) (φ ≫ e.inv)
    have : K.IsLE ((b + 1) + 1) := t.isLE_of_le K (a + 1) (b + 1 + 1)
    have h₁ : ((AdicComplex.pullback ℓ ξ).obj K).IsLE (b + 1) := t.isLE_of_le _ a (b + 1)
    have h₂ : ((AdicComplex.pullback ℓ (𝟙 Y)).obj ((AdicComplex.pullback ℓ ξ).obj K)).IsLE a :=
      isLE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ (𝟙 Y)) _ a
    have h₃ := eq_zero_of_comp_pullback_map_generic hξ hη (𝟙 Y) (b + 1) (g := g)
      (((plus_isLE_iff _ a).1 h₂ (b + 1) (by lia)).eq_of_src _ _)
    rw [h₃, Functor.map_zero] at hg
    exact hφ ((cancel_mono e.inv).1 (hg.symm.trans zero_comp.symm))
  obtain ⟨N, hN⟩ := hM.1
  obtain h | h := le_total N a
  · exact t.isLE_of_le M N a
  · obtain ⟨k, rfl⟩ := Int.le.dest h
    clear h
    induction k with
    | zero => simpa using hN
    | succ k ih => exact ih (step (a + k) (by lia) (by simpa [add_assoc] using hN))

open Plus.TStructure in
/-- The cone of `η` lies in degrees less than `a` at a geometric point over `ξ`. -/
theorem isLE_cone_of_generic {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (ρ : Spec (.of Ω) ⟶ Y)
    [Surjective ρ] {C : AdicComplex ℓ X} {c : (AdicComplex.pullback ℓ f).obj M ⟶ C}
    {δ : C ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk η c δ ∈ distTriang _)
    (hC : ((Plus.homologyFunctor _ a).obj
      ((AdicComplex.pullback ℓ ρ).obj ((AdicComplex.pullback ℓ ξ).obj C))).IsLisse) :
    ((AdicComplex.pullback ℓ ρ).obj ((AdicComplex.pullback ℓ ξ).obj C)).IsLE (a - 1) := by
  have := isLE_of_generic hξ hη hM a
  let Φ := AdicComplex.pullback ℓ ξ ⋙ AdicComplex.pullback ℓ ρ
  let H := Plus.homologyFunctor (AdicSheaf ℓ (Spec (.of Ω))) a
  have hΦ (A : AdicComplex ℓ X) (h : ((AdicComplex.pullback ℓ ξ).obj A).IsLE a) :
      (Φ.obj A).IsLE a := isLE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ ρ) _ a
  have hT' := Φ.map_distinguished _ hT
  have h₁ : (Φ.obj K).IsLE a := hΦ K ‹_›
  have h₂ : (Φ.obj ((AdicComplex.pullback ℓ f).obj M)).IsLE a := by
    have := isLE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ f) M a
    exact hΦ _ (isLE_obj_of_homologyIso (AdicComplex.pullbackHomologyIso ℓ ξ) _ a)
  have h₃ : (Φ.obj C).IsLE a := by
    have : ((Φ.obj K)⟦(1 : ℤ)⟧).IsLE (a - 1) := t.isLE_shift (Φ.obj K) a 1 (a - 1)
    exact t.isLE₂ _ (rot_of_distTriang _ hT') a h₂ (t.isLE_of_le ((Φ.obj K)⟦(1 : ℤ)⟧) (a - 1) a)
  have h₄ : Epi (H.map (Φ.map c)) :=
    ((Plus.homologyFunctor _ 0).homologySequence_epi_shift_map_mor₂_iff _ hT' a (a + 1) rfl).2
      (((plus_isLE_iff _ a).1 h₁ (a + 1) (by lia)).eq_of_tgt _ _)
  refine (plus_isLE_iff _ _).2 fun i hi ↦ ?_
  obtain hi | rfl := (show a ≤ i by lia).lt_or_eq
  · exact (plus_isLE_iff _ _).1 h₃ i hi
  by_contra h₅
  obtain ⟨φ, hφ⟩ := exists_ne_zero_of_isLisse hC h₅
  obtain ⟨I, hI, ⟨v⟩⟩ := exists_iso_free_of_isLisse (isLisse_of_isConstructible (hM.2 a))
  let G := AdicSheaf.pullback ℓ f ⋙ AdicSheaf.pullback ℓ ξ ⋙ AdicSheaf.pullback ℓ ρ
  let w : G.obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
    (AdicSheaf.pullback ℓ ξ ⋙ AdicSheaf.pullback ℓ ρ).mapIso (AdicSheaf.pullbackUnitIso ℓ f) ≪≫
      (AdicSheaf.pullback ℓ ρ).mapIso (AdicSheaf.pullbackUnitIso ℓ ξ) ≪≫
        AdicSheaf.pullbackUnitIso ℓ ρ
  let j := homologyPullbackIso (ℓ := ℓ) f ξ ρ a
  let μ : H.obj (Φ.obj ((AdicComplex.pullback ℓ f).obj M)) ⟶ SheafOfModules.unit _ :=
    H.map (Φ.map c) ≫ φ
  obtain ⟨ν, hν⟩ := exists_map_eq_of_iso_free w v (j.inv.app M ≫ μ ≫ w.inv)
  have := isLE_constant_shift ℓ (Spec (.of κ)) a
  have := isGE_constant_shift ℓ (Spec (.of κ)) a
  let e := homologyConstantShiftIso ℓ (Spec (.of κ)) a
  obtain ⟨g, hg⟩ := exists_homologyMap_eq a (ν ≫ e.inv)
  have h₆ : H.map (Φ.map ((AdicComplex.pullback ℓ f).map g)) ≫ j.hom.app _ =
      μ ≫ w.inv ≫ G.map e.inv := by
    refine (j.hom.naturality g).trans ?_
    change _ ≫ G.map _ = _
    rw [hg, G.map_comp, hν]
    simp
  have h₇ : H.map (Φ.map η) ≫ H.map (Φ.map c) = 0 := by
    have : η ≫ c = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [← Functor.map_comp, ← Functor.map_comp, this, Functor.map_zero, Functor.map_zero]
  have h₈ : g = 0 := by
    refine eq_zero_of_comp_pullback_map_generic hξ hη ρ a ?_
    change H.map (Φ.map _) = 0
    rw [Functor.map_comp, Functor.map_comp, ← cancel_mono (j.hom.app _), Category.assoc]
    refine (congrArg _ h₆).trans ?_
    rw [zero_comp, Category.assoc, reassoc_of% h₇, zero_comp]
  rw [h₈, Functor.map_zero] at hg
  rw [(cancel_mono e.inv).1 (hg.symm.trans zero_comp.symm), Functor.map_zero] at hν
  have h₉ : μ = 0 := (cancel_mono w.inv).1 ((cancel_epi (j.inv.app M)).1 (by simpa using hν.symm))
  exact hφ ((cancel_epi _).1 (h₉.trans comp_zero.symm))

end

end ComparisonTheorems.GeometricCanonicalBasis
