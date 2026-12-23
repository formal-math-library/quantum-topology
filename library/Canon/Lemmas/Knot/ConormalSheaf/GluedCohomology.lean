import Canon.Lemmas.Algebra.Homology.DerivedCategory.TopTriangle
import Canon.Lemmas.Knot.ConormalSheaf.Glued
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus
import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# The cohomology of glued complexes

We consider complexes that are glued from an open class `U` and a closed class `K`, with a fibre
functor that sees `U` and does not see `K`. Those without fibre have cohomology in `K`, and those
without maps to the former have cohomology in `U`.

## Main definitions

* `Knot.ConormalSheaf.extensionClass U K`: the extensions of an object of `K` by one of `U`.

## Main results

* `Knot.ConormalSheaf.IsGlued.hom_eq_zero_of_homology`
* `Knot.ConormalSheaf.IsGlued.homology_of_hom_eq_zero`
* `Knot.ConormalSheaf.IsGlued.isZero_mapDerivedCategory_iff`
-/

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory

universe w w' v v' u u'

namespace Knot.ConormalSheaf

variable {A : Type u} [Category.{v} A] [Abelian A] {U K : ObjectProperty A}

section Extensions

variable (U K) in
/-- The extensions of an object of `K` by one of `U`. -/
def extensionClass : ObjectProperty A := fun M =>
  ∃ S : ShortComplex A, S.ShortExact ∧ U S.X₁ ∧ K S.X₃ ∧ Nonempty (S.X₂ ≅ M)

instance : (extensionClass U K).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨S, hS, hU, hK, ⟨a⟩⟩ => ⟨S, hS, hU, hK, ⟨a ≪≫ e⟩⟩

/-- The objects of `U` are extensions by zero. -/
theorem le_extensionClass_left [K.ContainsZero] : U ≤ extensionClass U K := fun X hX => by
  obtain ⟨Z, hZ, hK⟩ := K.exists_prop_of_containsZero
  exact ⟨.mk (𝟙 X) (0 : X ⟶ Z) comp_zero, .mk' ((ShortComplex.exact_iff_epi _ rfl).2
    (inferInstanceAs (Epi (𝟙 X)))) (inferInstanceAs (Mono (𝟙 X))) (hZ.epi _), hX, hK, ⟨Iso.refl _⟩⟩

/-- The objects of `K` are extensions of themselves by zero. -/
theorem le_extensionClass_right [U.ContainsZero] : K ≤ extensionClass U K := fun Y hY => by
  obtain ⟨Z, hZ, hU⟩ := U.exists_prop_of_containsZero
  exact ⟨.mk (0 : Z ⟶ Y) (𝟙 Y) zero_comp, .mk' ((ShortComplex.exact_iff_mono _ rfl).2
    (inferInstanceAs (Mono (𝟙 Y)))) (hZ.mono _) (inferInstanceAs (Epi (𝟙 Y))), hU, hY,
    ⟨Iso.refl _⟩⟩

instance [U.ContainsZero] [K.ContainsZero] : (extensionClass U K).ContainsZero where
  exists_zero :=
    have ⟨Z, hZ, hU⟩ := U.exists_prop_of_containsZero
    ⟨Z, hZ, le_extensionClass_left Z hU⟩

end Extensions

namespace IsGlued

variable [HasDerivedCategory.{w} A] {C : Type u'} [Category.{v'} C] {s : A ⥤ C}
  {P : ObjectProperty (DerivedCategory A)} (h : IsGlued U K s P)

include h

/-- There are no maps from complexes with cohomology in `U` to those with cohomology in `K`. -/
theorem hom_eq_zero_of_homology {F G : DerivedCategory A} (hF : P F) (hG : P G)
    (hU : ∀ i, U ((homologyFunctor A i).obj F)) (hK : ∀ i, K ((homologyFunctor A i).obj G))
    (f : F ⟶ G) : f = 0 := by
  refine prop_of_single (Q := ObjectProperty.leftOrthogonal (· = G)) ((h.prop_iff F).1 hF).1
    (fun i => ?_) f rfl
  rintro _ g rfl
  refine prop_of_single (Q := ObjectProperty.rightOrthogonal (· = (singleFunctor A i).obj _))
    ((h.prop_iff _).1 hG).1 (fun j => ?_) g rfl
  rintro _ g rfl
  exact single_hom_eq_zero_of_forall (h.hom_eq_zero (hU i) (hK j)) g

/-- There are no maps from complexes in degrees at most zero with cohomology in `K` to the objects
of `U` in degrees at least zero. -/
theorem hom_shift_eq_zero {F : DerivedCategory A} (hF : P F)
    (hK : ∀ i, K ((homologyFunctor A i).obj F)) [F.IsLE 0] {X : A} (hX : U X) {i : ℤ} (hi : i ≤ 0)
    (f : F ⟶ ((singleFunctor A 0).obj X)⟦i⟧) : f = 0 := by
  refine prop_of_single (Q := ObjectProperty.leftOrthogonal (· = _)) ((h.prop_iff F).1 hF).1
    (fun j => ?_) f rfl
  rintro _ g rfl
  obtain hj | hj := lt_or_ge 0 j
  · exact ((singleFunctor A j).map_isZero (isZero_of_isLE F 0 j hj)).eq_of_src _ _
  have : TStructure.t.IsGE (((singleFunctor A 0).obj X)⟦i⟧) (-i) :=
    TStructure.t.isGE_shift _ 0 i (-i) (by lia)
  obtain hj | rfl := hj.lt_or_eq
  · exact TStructure.t.zero g j (-i) (by lia)
  obtain hi | rfl := hi.lt_or_eq
  · exact TStructure.t.zero g 0 (-i) (by lia)
  let e := (shiftFunctorZero (DerivedCategory A) ℤ).app ((singleFunctor A 0).obj X)
  obtain ⟨φ, hφ⟩ := (singleFunctor A 0).map_surjective (g ≫ e.hom)
  rw [← cancel_mono e.hom, ← hφ, h.hom_eq_zero' hX (hK 0) φ, Functor.map_zero, zero_comp]

/-- The glued complexes without fibre are those with cohomology in `K`. -/
theorem isZero_mapDerivedCategory_iff [Abelian C] [HasDerivedCategory.{w'} C] [s.Additive]
    [PreservesFiniteLimits s] [PreservesFiniteColimits s] [K.IsClosedUnderIsomorphisms]
    {F : DerivedCategory A} (hF : P F) :
    IsZero (s.mapDerivedCategory.obj F) ↔ ∀ i, K ((homologyFunctor A i).obj F) := by
  refine (isZero_iff_homology _).trans (forall_congr' fun i => ?_)
  refine ((s.mapDerivedHomologyIso i).app F).isZero_iff.trans ⟨fun h₀ => ?_, h.isZero_obj⟩
  obtain ⟨S, hS, hU, hK, ⟨a⟩⟩ := ((h.prop_iff F).1 hF).2 i
  have := hS.mono_f
  have : IsIso S.g := hS.isIso_g_iff.2
    (h.isZero_of_obj hU (IsZero.of_mono (s.map (S.f ≫ a.hom)) h₀))
  exact K.prop_of_iso ((asIso S.g).symm ≪≫ a) hK

variable [U.ContainsZero] [K.ContainsZero]

/-- A complex whose cohomology is zero or that of a glued complex is glued. -/
theorem prop_of_homology {F X : DerivedCategory A} (hF : P F)
    (hX : ∀ i, IsZero ((homologyFunctor A i).obj X) ∨
      Nonempty ((homologyFunctor A i).obj X ≅ (homologyFunctor A i).obj F)) : P X := by
  obtain ⟨⟨a, b, hab⟩, hS⟩ := (h.prop_iff F).1 hF
  refine (h.prop_iff X).2 ⟨⟨a, b, fun i hi => (hX i).elim id fun ⟨e⟩ => (hab i hi).of_iso e⟩,
    fun i => ?_⟩
  obtain hz | ⟨⟨e⟩⟩ := hX i
  · exact (extensionClass U K).prop_of_isZero hz
  · exact (extensionClass U K).prop_of_iso e.symm (hS i)

/-- An extension of an object of `K` by one of `U`, in one degree, is glued. -/
theorem prop_single {M : A} (hM : extensionClass U K M) (n : ℤ) :
    P ((singleFunctor A n).obj M) :=
  (h.prop_iff _).2 ⟨⟨n, n, fun i hi => isZero_homology_single M (by lia)⟩, homology_single hM n⟩

/-- If a glued complex has no maps to complexes with cohomology in `K`, its cohomology is in
`U`. -/
theorem homology_of_hom_eq_zero [U.IsClosedUnderIsomorphisms] [K.IsClosedUnderIsomorphisms]
    {F : DerivedCategory A} (hF : P F)
    (h₀ : ∀ G, P G → (∀ i, K ((homologyFunctor A i).obj G)) → ∀ f : F ⟶ G, f = 0) (i : ℤ) :
    U ((homologyFunctor A i).obj F) := by
  obtain ⟨a, b, hab⟩ := ((h.prop_iff F).1 hF).1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b < a + n := ⟨(b + 1 - a).toNat, by lia⟩
  induction n generalizing b F with
  | zero => exact U.prop_of_isZero (hab i (by lia))
  | succ n ih =>
    have : F.IsLE b := (isLE_iff _ _).2 fun i hi => hab i (.inr hi)
    obtain ⟨X, f, g, d, hT, hX, hf, hg⟩ := exists_triangle_top F b
    have hz (i : ℤ) (hi : b ≤ i) : IsZero ((homologyFunctor A i).obj X) :=
      isZero_of_isLE X (b - 1) i (by lia)
    let e (i : ℤ) (hi : i < b) : (homologyFunctor A i).obj X ≅ (homologyFunctor A i).obj F :=
      have := hf i hi
      asIso ((homologyFunctor A i).map f)
    -- the top cohomology maps to its quotient in `K`
    have hb : U ((homologyFunctor A b).obj F) := by
      obtain ⟨S, hS, hU, hK, ⟨a⟩⟩ := ((h.prop_iff F).1 hF).2 b
      have := hS.epi_g
      have hS₀ : a.inv ≫ S.g = 0 := eq_zero_of_comp_single hg
        (h₀ _ (h.prop_single (le_extensionClass_right _ hK) b) (homology_single hK b) _)
      have : IsIso S.f := hS.isIso_f_iff.2 (IsZero.of_epi_eq_zero (a.inv ≫ S.g) hS₀)
      exact U.prop_of_iso (asIso S.f ≪≫ a) hU
    obtain rfl | hi := eq_or_ne i b
    · exact hb
    obtain hi | hi := lt_or_gt_of_ne hi
    · refine U.prop_of_iso (e i hi) (ih (b := b - 1) (h.prop_of_homology hF fun j => ?_)
        (fun G hG hK φ => ?_) (fun j hj => ?_) (by lia))
      · exact (lt_or_ge j b).elim (fun hj => .inr ⟨e j hj⟩) fun hj => .inl (hz j hj)
      · let a := ((singleFunctors A).shiftIso (-1) (b + 1) b (by lia)).app
          ((homologyFunctor A b).obj F)
        obtain ⟨ψ, rfl⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) φ
          ((cancel_epi a.inv).1 ((h.hom_eq_zero_of_homology
            (h.prop_single (le_extensionClass_left _ hb) (b + 1)) hG
            (homology_single hb (b + 1)) hK _).trans comp_zero.symm))
        exact (congrArg (f ≫ ·) (h₀ G hG hK ψ)).trans comp_zero
      · exact (lt_or_ge j b).elim (fun hj' => (hab j (by lia)).of_iso (e j hj')) (hz j)
    · exact U.prop_of_isZero (hab i (.inr hi))

end IsGlued

end Knot.ConormalSheaf
