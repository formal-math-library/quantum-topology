/-
Functors linear in each variable, on the annular Bar-Natan category and on its generators.
-/
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Additive
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Functors of objects of the annular Bar-Natan category

A functor of tuples is linear in each variable exactly when it is the restriction of such a functor
of tuples of formal sums.  So a satellite functor is linear in each variable, and one that is linear
has its extension to the annular Bar-Natan category.

## Main results

* `FoamCat.linear_iff_exists_matExtension`: the extension to formal sums.
* `FoamCat.linear_iff_exists_annular`: the same for complexes of tangles.
* `FoamCat.IsSatelliteFunctor.linear`: satellite functors are linear in each variable.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits

namespace FoamCat

variable {r : ℕ} {k : Type} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]

/-- The scaling of one entry of a tuple. -/
def scaleEntry (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] (i : Fin r) (c : k) :
    𝟭 (Fin r → C) ⟶ 𝟭 (Fin r → C) where
  app A := fun j => if j = i then c • 𝟙 (A j) else 𝟙 (A j)
  naturality A B f := funext fun j => by
    change f j ≫ ite _ _ _ = ite _ _ _ ≫ f j
    split_ifs <;> simp

/-- The scaled entry. -/
theorem scaleEntry_app_self (i : Fin r) (c : k) (A : Fin r → C) :
    (scaleEntry C i c).app A i = c • 𝟙 (A i) :=
  if_pos rfl

/-- The other entries. -/
theorem scaleEntry_app_of_ne {i j : Fin r} (h : j ≠ i) (c : k) (A : Fin r → C) :
    (scaleEntry C i c).app A j = 𝟙 (A j) :=
  if_neg h

/-- Scalars commute with all morphisms. -/
theorem smul_id_comp {X Y : E} (c : k) (g : X ⟶ Y) : (c • 𝟙 X) ≫ g = g ≫ (c • 𝟙 Y) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- Linearity of the functors of one variable: scaling the entry scales the value. -/
theorem linear_lines_iff {F : (Fin r → C) ⥤ E} (i : Fin r) :
    (∀ Y, (Prod.sectR Y C ⋙ colourInsert i ⋙ F).Linear k) ↔
      ∀ A (c : k), F.map ((scaleEntry C i c).app A) = c • 𝟙 (F.obj A) := by
  have key : ∀ (Y : {j : Fin r // j ≠ i} → C) (a : C) (c : k),
      (Prod.sectR Y C ⋙ colourInsert i).map (c • 𝟙 a) = (scaleEntry C i c).app _ := by
    intro Y a c
    funext j
    rcases eq_or_ne j i with rfl | hj
    · refine Eq.trans ?_ (scaleEntry_app_self j c _).symm
      refine (NatIso.naturality_2 (colourInsertSelfIso j Y) (c • 𝟙 a)).symm.trans ?_
      simp
      rfl
    · refine Eq.trans ?_ (scaleEntry_app_of_ne hj c _).symm
      refine (NatIso.naturality_2 (colourInsertOtherIso i Y j hj) (c • 𝟙 a)).symm.trans ?_
      simp
      rfl
  refine ⟨fun h A c => ?_, fun h Y => (Functor.linear_iff k _).2 fun a c => ?_⟩
  · have := (Functor.linear_iff k _).1 (h fun j => A j) (A i) c
    have nat := (scaleEntry C i c).naturality (colourInsertRestrictIso i A).hom
    rw [← cancel_epi (F.map (colourInsertRestrictIso i A).hom), ← F.map_comp]
    refine (congrArg F.map nat).trans ((F.map_comp _ _).trans ?_)
    refine (congrArg (· ≫ F.map (colourInsertRestrictIso i A).hom)
      ((congrArg F.map (key (fun j => A j) (A i) c)).symm.trans this)).trans ?_
    exact smul_id_comp c _
  · exact (congrArg F.map (key Y a c)).trans (h _ c)

/-- **A functor of tuples is linear in each variable exactly when it is the restriction of a functor
of tuples of formal sums that is.** -/
theorem linear_iff_exists_matExtension {F : (Fin r → C) ⥤ E} [HasFiniteBiproducts E] :
    (∀ i Y, (Prod.sectR Y C ⋙ colourInsert i ⋙ F).Additive ∧
      (Prod.sectR Y C ⋙ colourInsert i ⋙ F).Linear k) ↔
    ∃ G : (Fin r → Mat_ C) ⥤ E,
      (∀ i Y, (Prod.sectR Y (Mat_ C) ⋙ colourInsert i ⋙ G).Additive ∧
        (Prod.sectR Y (Mat_ C) ⋙ colourInsert i ⋙ G).Linear k) ∧
      Nonempty ((Functor.pi fun _ : Fin r => Mat_.embedding C) ⋙ G ≅ F) := by
  let K := Functor.pi fun _ : Fin r => Mat_.embedding C
  have hK : ∀ (i : Fin r) (c : k) (A : Fin r → C),
      K.map ((scaleEntry C i c).app A) = (scaleEntry (Mat_ C) i c).app (K.obj A) := by
    refine fun i c A => funext fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · exact (congrArg (Mat_.embedding C).map (scaleEntry_app_self j c A)).trans
        ((congrArg (c • ·) ((Mat_.embedding C).map_id (A j))).trans
          (scaleEntry_app_self j c (K.obj A)).symm)
    · exact (congrArg (Mat_.embedding C).map (scaleEntry_app_of_ne hj c A)).trans
        (((Mat_.embedding C).map_id (A j)).trans (scaleEntry_app_of_ne hj c (K.obj A)).symm)
  have hscale : ∀ {G : (Fin r → Mat_ C) ⥤ E} (e : K ⋙ G ≅ F) (i : Fin r) (c : k) (A : Fin r → C),
      G.map ((scaleEntry (Mat_ C) i c).app (K.obj A)) = c • 𝟙 (G.obj (K.obj A)) ↔
        F.map ((scaleEntry C i c).app A) = c • 𝟙 (F.obj A) := by
    intro G e i c A
    rw [← hK, ← cancel_mono (e.hom.app A), ← cancel_epi (e.hom.app A)]
    have h1 := e.hom.naturality ((scaleEntry C i c).app A)
    have h2 := smul_id_comp c (e.hom.app A)
    exact ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩
  constructor
  · intro hF
    have hA := additiveInEach_of_lines fun i Y => (hF i Y).1
    obtain ⟨G, hG, ⟨e⟩⟩ := hA.exists_matExtension
    refine ⟨G, fun i Y => ⟨hG.lines i Y, (linear_lines_iff i).2 (fun M c => ?_) Y⟩, ⟨e⟩⟩
    refine NatTrans.congr_app ((hG.whiskerLeft_mat_bijective hG).1
      (a₁ := Functor.whiskerRight (scaleEntry (Mat_ C) i c) G) (a₂ := c • 𝟙 G) ?_) M
    ext A
    exact (hscale e i c A).2 ((linear_lines_iff i).1 (fun Y => (hF i Y).2) A c)
  · rintro ⟨G, hG, ⟨e⟩⟩ i Y
    refine ⟨AdditiveInEach.lines (fun A B f i g h => ?_) i Y, (linear_lines_iff i).2
      (fun A c => (hscale e i c A).1 ((linear_lines_iff i).1 (fun Y => (hG i Y).2) _ c)) Y⟩
    have hadd := additiveInEach_of_lines fun i Y => (hG i Y).1
    have key : ∀ x : A i ⟶ B i, F.map (Function.update f i x) = e.inv.app A ≫
        G.map (Function.update (K.map f) i ((Mat_.embedding C).map x)) ≫ e.hom.app B := by
      intro x
      refine (NatIso.naturality_1 e (Function.update f i x)).symm.trans ?_
      refine congrArg (fun y => e.inv.app A ≫ G.map y ≫ e.hom.app B) (funext fun j => ?_)
      rcases eq_or_ne j i with rfl | hj
      · exact (congrArg (Mat_.embedding C).map (Function.update_self j x f)).trans
          (Function.update_self j _ (K.map f)).symm
      · exact (congrArg (Mat_.embedding C).map (Function.update_of_ne hj x f)).trans
          (Function.update_of_ne hj _ (K.map f)).symm
    rw [key, key, key, Functor.map_add]
    refine (congrArg (fun y => e.inv.app A ≫ y ≫ e.hom.app B) (hadd (K.map f) i _ _)).trans ?_
    rw [Preadditive.add_comp, Preadditive.comp_add]

/-- A homotopy category of complexes over an additive category has finite biproducts. -/
theorem hasFiniteBiproducts_homotopyCategory (C : Type*) [Category C] [Preadditive C]
    [HasFiniteProducts C] {ι : Type} (c : ComplexShape ι) :
    HasFiniteBiproducts (HomotopyCategory C c) :=
  have : HasFiniteProducts (HomologicalComplex C c) := ⟨fun _ => inferInstance⟩
  have : HasFiniteProducts (HomotopyCategory C c) :=
    Functor.hasFiniteProducts_of_additive_of_essSurj (HomotopyCategory.quotient C c)
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Linearity in each variable is an extension to the annular Bar-Natan category that is linear in
each variable. -/
theorem linear_iff_exists_annular {n : ℕ}
    {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k n} :
    (∀ i Y, (Prod.sectR Y (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Additive ∧
      (Prod.sectR Y (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Linear k) ↔
    ∃ Kh : (Fin r → AnnularBarNatan k) ⥤ TangleHomotopyCategory k n,
      (∀ i Y, (Prod.sectR Y (AnnularBarNatan k) ⋙ colourInsert i ⋙ Kh).Additive ∧
        (Prod.sectR Y (AnnularBarNatan k) ⋙ colourInsert i ⋙ Kh).Linear k) ∧
      Nonempty ((Functor.pi fun _ => Mat_.embedding (ShiftedDottedTL k)) ⋙ Kh ≅ Φ) :=
  have := hasFiniteBiproducts_homotopyCategory (Mat_ (BarNatan.ShiftedDotted k n))
    (ComplexShape.up ℤ)
  linear_iff_exists_matExtension

/-- A satellite functor is linear in each variable. -/
theorem IsSatelliteFunctor.linear {u v : List Bool} {T : FramedTangle r u v}
    {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    (hΦ : IsSatelliteFunctor T Φ) (i : Fin r) (Y : {j : Fin r // j ≠ i} → ShiftedDottedTL k) :
    (Prod.sectR Y (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Additive ∧
      (Prod.sectR Y (ShiftedDottedTL k) ⋙ colourInsert i ⋙ Φ).Linear k :=
  hΦ.1 i Y

end FoamCat
