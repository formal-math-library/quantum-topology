/-
Braided functors that carry Hopf algebras to each other.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.Transfer

/-!
# Functors that carry Hopf algebras

A braided functor carries one Hopf algebra to another along an isomorphism if the structure
morphisms correspond in the squares `Sq`.

## Main definitions

* `StatementNotions.CarriesHopf F e`, `CarriesBP F e H K`: the functor `F` carries one Hopf algebra to
  the other.

## Main results

* `StatementNotions.CarriesHopf.comp`, `StatementNotions.CarriesBP.comp`: composites.
-/

universe v u v' u' v'' u''

open CategoryTheory MonoidalCategory BPHopfObj.Transfer
open scoped MonObj ComonObj HopfObj

noncomputable section

namespace StatementNotions

section Squares

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {E : Type u''}
  [Category.{v''} E] {F : C ⥤ D} {G : D ⥤ E} {A B : C} {A' B' : D} {A'' B'' : E}
  {a : F.obj A ≅ A'} {b : F.obj B ≅ B'} {a' : G.obj A' ≅ A''} {b' : G.obj B' ≅ B''}

/-- Composite functors carry along composite identifications. -/
theorem sq_comp {f : A ⟶ B} {g : A' ⟶ B'} {h : A'' ⟶ B''} (hf : Sq F a b f g)
    (hg : Sq G a' b' g h) : Sq (F ⋙ G) (G.mapIso a ≪≫ a') (G.mapIso b ≪≫ b') f h := by
  rw [Sq] at hf hg ⊢
  simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← hg, ← G.map_comp_assoc, hf, G.map_comp_assoc]

/-- The second of two functors carries the image to the image under the composite. -/
theorem sq_of_comp {c : (F ⋙ G).obj A ≅ A''} {d : (F ⋙ G).obj B ≅ B''} {f : A ⟶ B} {g : A' ⟶ B'}
    {h : A'' ⟶ B''} (hf : Sq F a b f g) (hh : Sq (F ⋙ G) c d f h) :
    Sq G (G.mapIso a.symm ≪≫ c) (G.mapIso b.symm ≪≫ d) g h := by
  rw [Sq] at hf hh ⊢
  have e : g = a.inv ≫ F.map f ≫ b.hom := by rw [hf, Iso.inv_hom_id_assoc]
  rw [e]
  simp only [Functor.comp_map] at hh
  simp [← hh]

end Squares

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E] [BraidedCategory E]
  (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]

section Identifications

variable {A B : C} {A' B' : D} {A'' B'' : E} (a : F.obj A ≅ A') (b : F.obj B ≅ B')
  (a' : G.obj A' ≅ A'') (b' : G.obj B' ≅ B'')

/-- The identification of the unit for a composite functor. -/
theorem unitIso_comp : unitIso (F ⋙ G) = G.mapIso (unitIso F) ≪≫ unitIso G := by
  ext
  simp [unitIso]

/-- The identification of a tensor product for a composite functor. -/
theorem tensorIso'_comp : tensorIso' (F ⋙ G) (G.mapIso a ≪≫ a') (G.mapIso b ≪≫ b') =
    G.mapIso (tensorIso' F a b) ≪≫ tensorIso' G a' b' := by
  ext
  simp only [tensorIso', Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Functor.Monoidal.μIso_inv,
    Functor.mapIso_hom, Functor.OplaxMonoidal.comp_δ, Category.assoc, Functor.map_comp]
  rw [← tensorHom_comp_tensorHom, Functor.OplaxMonoidal.δ_natural_assoc]

end Identifications

variable {X : C} {Y : D} {Z : E} (e : F.obj X ≅ Y) (e' : G.obj Y ≅ Z)

/-- The functor `F` carries the Hopf algebra `X` to the Hopf algebra `Y` along `e`. -/
structure CarriesHopf [HopfObj X] [HopfObj Y] : Prop where
  mul : Sq F (tensorIso' F e e) e μ[X] μ[Y]
  one : Sq F (unitIso F) e η[X] η[Y]
  comul : Sq F e (tensorIso' F e e) Δ[X] Δ[Y]
  counit : Sq F e (unitIso F) ε[X] ε[Y]
  antipode : Sq F e e 𝒮[X] 𝒮[Y]

/-- The functor `F` carries the BP Hopf algebra `H` to the BP Hopf algebra `K`. -/
structure CarriesBP (H : BPHopfObj X) (K : BPHopfObj Y) : Prop where
  hopf : letI := H.hopf; letI := K.hopf; CarriesHopf F e
  ribbon : Sq F e e H.ribbon.hom K.ribbon.hom
  integral : Sq F e (unitIso F) H.integral K.integral
  cointegral : Sq F (unitIso F) e H.cointegral K.cointegral
  copairing : Sq F (unitIso F) (tensorIso' F e e) H.copairing K.copairing

variable {F} in
/-- A square out of the unit object. -/
theorem sq_unitIso_iff {B : C} {B' : D} {b : F.obj B ≅ B'} {f : 𝟙_ C ⟶ B} {g : 𝟙_ D ⟶ B'} :
    Sq F (unitIso F) b f g ↔ Functor.LaxMonoidal.ε F ≫ F.map f ≫ b.hom = g := by
  rw [Sq, ← cancel_epi (Functor.LaxMonoidal.ε F)]
  simp [unitIso]

variable {F e} in
/-- A square out of a tensor square. -/
theorem sq_tensorIso'_iff {B : C} {B' : D} {b : F.obj B ≅ B'} {f : X ⊗ X ⟶ B} {g : Y ⊗ Y ⟶ B'} :
    Sq F (tensorIso' F e e) b f g ↔
      Functor.LaxMonoidal.μ F X X ≫ F.map f ≫ b.hom = (e.hom ⊗ₘ e.hom) ≫ g := by
  rw [Sq, ← cancel_epi (Functor.LaxMonoidal.μ F X X)]
  simp [tensorIso']

/-- The notion `BPHopfObj.IsMappedTo` in terms of squares. -/
theorem isMappedTo_iff {H : BPHopfObj X} {K : BPHopfObj Y} :
    H.IsMappedTo F K ↔ ∃ e : F.obj X ≅ Y, CarriesBP F e H K :=
  letI := H.hopf
  letI := K.hopf
  exists_congr fun _ => ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ =>
      ⟨⟨sq_tensorIso'_iff.2 h₁, sq_unitIso_iff.2 h₂, h₃, h₄, h₅⟩, h₆, h₇, sq_unitIso_iff.2 h₈,
        sq_unitIso_iff.2 h₉⟩,
    fun ⟨⟨h₁, h₂, h₃, h₄, h₅⟩, h₆, h₇, h₈, h₉⟩ =>
      ⟨sq_tensorIso'_iff.1 h₁, sq_unitIso_iff.1 h₂, h₃, h₄, h₅, h₆, h₇, sq_unitIso_iff.1 h₈,
        sq_unitIso_iff.1 h₉⟩⟩

section Composite

/-- The identification of the unit for the second of two functors. -/
theorem unitIso_of_comp : unitIso G = G.mapIso (unitIso F).symm ≪≫ unitIso (F ⋙ G) := by
  rw [unitIso_comp]
  ext
  simp

variable {F G e e'} {d : (F ⋙ G).obj X ≅ Z}

/-- The identification of a tensor square for the second of two functors. -/
theorem tensorIso'_of_comp : tensorIso' G (G.mapIso e.symm ≪≫ d) (G.mapIso e.symm ≪≫ d) =
    G.mapIso (tensorIso' F e e).symm ≪≫ tensorIso' (F ⋙ G) d d := by
  have h := tensorIso'_comp F G e e (G.mapIso e.symm ≪≫ d) (G.mapIso e.symm ≪≫ d)
  have hd : G.mapIso e ≪≫ G.mapIso e.symm ≪≫ d = d := by
    ext
    simp
  rw [hd] at h
  rw [h]
  ext
  simp

/-- The composite of functors that carry Hopf algebras. -/
theorem CarriesHopf.comp [HopfObj X] [HopfObj Y] [HopfObj Z] (h : CarriesHopf F e)
    (h' : CarriesHopf G e') : CarriesHopf (F ⋙ G) (G.mapIso e ≪≫ e') where
  mul := by rw [tensorIso'_comp]; exact sq_comp h.mul h'.mul
  one := by rw [unitIso_comp]; exact sq_comp h.one h'.one
  comul := by rw [tensorIso'_comp]; exact sq_comp h.comul h'.comul
  counit := by rw [unitIso_comp]; exact sq_comp h.counit h'.counit
  antipode := sq_comp h.antipode h'.antipode

/-- The second of two functors carries the image of a Hopf algebra under the first. -/
theorem CarriesHopf.of_comp [HopfObj X] [HopfObj Y] [HopfObj Z] (h : CarriesHopf F e)
    (h' : CarriesHopf (F ⋙ G) d) : CarriesHopf G (G.mapIso e.symm ≪≫ d) where
  mul := by rw [tensorIso'_of_comp]; exact sq_of_comp h.mul h'.mul
  one := by rw [unitIso_of_comp F G]; exact sq_of_comp h.one h'.one
  comul := by rw [tensorIso'_of_comp]; exact sq_of_comp h.comul h'.comul
  counit := by rw [unitIso_of_comp F G]; exact sq_of_comp h.counit h'.counit
  antipode := sq_of_comp h.antipode h'.antipode

/-- The composite of functors that carry BP Hopf algebras. -/
theorem CarriesBP.comp {A : BPHopfObj X} {B : BPHopfObj Y} {K : BPHopfObj Z}
    (h : CarriesBP F e A B) (h' : CarriesBP G e' B K) :
    CarriesBP (F ⋙ G) (G.mapIso e ≪≫ e') A K where
  hopf := letI := A.hopf; letI := B.hopf; letI := K.hopf; h.hopf.comp h'.hopf
  ribbon := sq_comp h.ribbon h'.ribbon
  integral := by rw [unitIso_comp]; exact sq_comp h.integral h'.integral
  cointegral := by rw [unitIso_comp]; exact sq_comp h.cointegral h'.cointegral
  copairing := by rw [unitIso_comp, tensorIso'_comp]; exact sq_comp h.copairing h'.copairing

/-- The second of two functors carries the image of a BP Hopf algebra under the first. -/
theorem CarriesBP.of_comp {A : BPHopfObj X} {B : BPHopfObj Y} {K : BPHopfObj Z}
    (h : CarriesBP F e A B) (h' : CarriesBP (F ⋙ G) d A K) :
    CarriesBP G (G.mapIso e.symm ≪≫ d) B K where
  hopf := letI := A.hopf; letI := B.hopf; letI := K.hopf; h.hopf.of_comp h'.hopf
  ribbon := sq_of_comp h.ribbon h'.ribbon
  integral := by rw [unitIso_of_comp F G]; exact sq_of_comp h.integral h'.integral
  cointegral := by rw [unitIso_of_comp F G]; exact sq_of_comp h.cointegral h'.cointegral
  copairing := by
    rw [unitIso_of_comp F G, tensorIso'_of_comp]
    exact sq_of_comp h.copairing h'.copairing

end Composite

end StatementNotions
