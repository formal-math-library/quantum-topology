/-
Satellites of two-term complexes of colours.
-/
import Canon.FoamCategories.Kirby.BandSum.Complexes
import Canon.FoamCategories.Kirby.BandSum.ComplexColour
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Additive
import Canon.Lemmas.KhovanovStudies.TermwiseOneVariable
import Canon.Lemmas.StatementNotions.KirbyComplexColours.Termwise
import Mathlib.Algebra.Homology.Double

/-!
# Satellites of two-term complexes of colours

Khovanov's complex for the colour of two strands joins `c²` to the empty configuration by the
annulus between the two circles.  A functor applied term by term sends such a complex to the
complex of the two values joined by the value of the map.  For the satellite functor of a tangle
with one closed component this is the complex of satellites of the two-strand colour.

## Main results

* `KhovanovStudies.TwoTerm.nonempty_iso_double`: the value at a two-term complex.
* `KhovanovStudies.TwoTerm.exists_satellite_cap`: the satellites of `c² ⟶ c⁰`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits FoamCat

namespace KhovanovStudies.TwoTerm

variable {k : Type} [CommRing k]

/-- A two-term complex is bounded. -/
theorem isBounded_double {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] {A B : V}
    (f : A ⟶ B) :
    (HomologicalComplex.double f
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl) : CochainComplex V ℤ).IsBounded :=
  (Set.toFinite ({0, 1} : Set ℤ)).subset fun p hp => by
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact hp (HomologicalComplex.isZero_double_X _ _ p h.1 h.2)

/-- An additive functor sends a two-term complex to a two-term complex. -/
theorem nonempty_iso_map_double {V W : Type*} [Category V] [Preadditive V] [HasZeroObject V]
    [Category W] [Preadditive W] [HasZeroObject W] (G : V ⥤ W) [G.Additive] {A B : V}
    (f : A ⟶ B) :
    Nonempty ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double f (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) ≅
      HomologicalComplex.double (G.map f) (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) := by
  let hr : (ComplexShape.up ℤ).Rel 0 1 := rfl
  have h01 : (0 : ℤ) ≠ 1 := by decide
  let D := HomologicalComplex.double f hr
  let D' := HomologicalComplex.double (G.map f) hr
  let φ : ∀ p, G.obj (D.X p) ≅ D'.X p := fun p =>
    if h0 : p = 0 then
      G.mapIso (eqToIso (congrArg D.X h0) ≪≫ HomologicalComplex.doubleXIso₀ f hr) ≪≫
        (HomologicalComplex.doubleXIso₀ (G.map f) hr).symm ≪≫
          eqToIso (congrArg D'.X h0.symm)
    else if h1 : p = 1 then
      G.mapIso (eqToIso (congrArg D.X h1) ≪≫ HomologicalComplex.doubleXIso₁ f hr h01) ≪≫
        (HomologicalComplex.doubleXIso₁ (G.map f) hr h01).symm ≪≫
          eqToIso (congrArg D'.X h1.symm)
    else (G.map_isZero (HomologicalComplex.isZero_double_X f hr p h0 h1)).iso
      (HomologicalComplex.isZero_double_X (G.map f) hr p h0 h1)
  refine ⟨HomologicalComplex.Hom.isoOfComponents φ fun p q hpq => ?_⟩
  obtain rfl : p + 1 = q := hpq
  by_cases h0 : p = 0
  · subst h0
    simp [φ, D, D', HomologicalComplex.double_d _ hr h01]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← G.map_comp_assoc (HomologicalComplex.doubleXIso₁ f hr h01).inv, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  · simp [HomologicalComplex.double_d_eq_zero₀ _ hr p (p + 1) h0]
    exact zero_comp.symm

/-- With one variable a functor of tuples is a functor of the single entry. -/
theorem eq_only_comp {E : Type*} [Category E] (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ E) :
    Φ = Termwise.only ⋙ Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDottedTL k)) ⋙ Φ := by
  have h : 𝟭 (Fin 1 → ShiftedDottedTL k) =
      Termwise.only ⋙ Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDottedTL k)) := by
    have key : ∀ (A : Fin 1 → ShiftedDottedTL k) (j : Fin 1), A j = A 0 := fun A j =>
      congrArg A (Subsingleton.elim j 0)
    refine CategoryTheory.Functor.ext (fun A => funext (key A)) fun A B g => funext fun j => ?_
    obtain rfl := Subsingleton.elim j 0
    simp
    change g 0 = eqToHom rfl ≫ g 0 ≫ eqToHom rfl
    simp
  conv_lhs => rw [← Functor.id_comp Φ, h]
  rfl

/-- Additivity in the only entry is additivity of the functor of that entry. -/
theorem additive_only {E : Type*} [Category E] [Preadditive E]
    {Φ : (Fin 1 → ShiftedDottedTL k) ⥤ E} (hΦ : AdditiveInEach Φ) :
    (Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDottedTL k)) ⋙ Φ).Additive where
  map_add {A B} g h := by
    have key : ∀ x : A ⟶ B, (fun _ : Fin 1 => x) = Function.update (fun _ : Fin 1 => g) 0 x :=
      fun x => funext fun j => by rw [Subsingleton.elim j 0, Function.update_self]
    change Φ.map (fun _ => g + h) = Φ.map (fun _ => g) + Φ.map (fun _ => h)
    rw [key (g + h), hΦ, ← key g, ← key h]

/-- **The value at a two-term complex of colours.**  A functor applied term by term sends the
complex of two tensor powers joined by `f` to the complex of their values joined by the value of
`f`. -/
theorem nonempty_iso_double {E : Type*} [Category.{0} E] [Preadditive E]
    {Φ : (Fin 1 → ShiftedDottedTL k) ⥤ E} (hΦ : AdditiveInEach Φ)
    {Θ : (Fin 1 → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ E)}
    (hΘ : IsTermwiseExtension Φ Θ) {A B : ShiftedDottedTL k} (f : A ⟶ B) {X : ComplexColour k}
    (hX : X.complex = HomologicalComplex.double ((Mat_.embedding _).map f)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) :
    Nonempty ((Θ.obj fun _ => X).obj ≅ (HomotopyCategory.quotient (Mat_ E) (ComplexShape.up ℤ)).obj
      (HomologicalComplex.double
        ((Mat_.embedding E).map (Φ.map (X := fun _ => A) (Y := fun _ => B) fun _ => f))
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl))) := by
  let F := Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDottedTL k)) ⋙ Φ
  have : F.Additive := additive_only hΦ
  have : F.mapMat_.Additive := ⟨Mat_.hom_ext _ _ fun _ _ => F.map_add⟩
  obtain ⟨e⟩ := Termwise.nonempty_iso_mapHomotopyCategory F (Θ := Θ) (eq_only_comp Φ ▸ hΘ)
  obtain ⟨d⟩ := nonempty_iso_map_double F.mapMat_ ((Mat_.embedding _).map f)
  exact ⟨e.app (fun _ => X) ≪≫ (HomotopyCategory.quotient _ _).mapIso
    (eqToIso (congrArg (F.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj hX) ≪≫ d)⟩

/-- **The satellites of Khovanov's complex of two strands.**  For a framed tangle with one closed
component, the complex `c² ⟶ c⁰` of the annulus joining the two circles is a complex of colours,
and a termwise extension of the satellite functor gives, as a complex of satellites, the cable by
two strands in degree zero and the tangle without the component in degree one, joined by the value
of that annulus. -/
theorem exists_satellite_cap {u v : List Bool} (T : FramedTangle 1 u v)
    (Φ : (Fin 1 → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
    (hΦ : IsSatelliteFunctor T Φ) :
    ∃ (X : ComplexColour k)
      (Θ : (Fin 1 → ComplexColour k) ⥤ SatelliteComplex k (u.length + v.length)),
      IsTermwiseExtension Φ Θ ∧
      X.complex = HomologicalComplex.double
        ((Mat_.embedding _).map (ShiftedDottedTL.gen (k := k) (n := 2) (m := 0) (t := 0) (s := 0)
          .cap 0 0 rfl rfl rfl))
        (show (ComplexShape.up ℤ).Rel 0 1 from rfl) ∧
      Nonempty ((Θ.obj fun _ => X).obj ≅ (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double
          ((Mat_.embedding _).map (Φ.map (X := fun _ => ShiftedDottedTL.obj k 0 2)
            (Y := fun _ => ShiftedDottedTL.obj k 0 0)
            fun _ => ShiftedDottedTL.gen (k := k) .cap 0 0 rfl rfl rfl))
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl))) := by
  have hA : AdditiveInEach Φ := additiveInEach_of_lines fun i Y => (hΦ.1 i Y).1
  exact ⟨⟨⟨_⟩, isBounded_double _⟩, KirbyComplexes.totalFunctor hA,
    KirbyComplexes.isTermwiseExtension_totalFunctor hA, rfl,
    nonempty_iso_double hA (KirbyComplexes.isTermwiseExtension_totalFunctor hA) _ rfl⟩

end KhovanovStudies.TwoTerm

end
