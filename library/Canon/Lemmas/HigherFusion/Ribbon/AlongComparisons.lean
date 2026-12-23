import Canon.HigherFusion.Ribbon.BraidedTruncation
import Canon.Lemmas.HigherFusion.Ribbon.ComparisonLaws
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Comparisons of the two products read along a functor

A functor from the truncation of a triple simplicial space to a braided monoidal category may
carry comparisons of the products there: naturally in a point over a triangle, an isomorphism
from the tensor product of the images of the first two edges to the image of the third.  When the
functor is fully faithful and braided monoidal, such comparisons give those of
`HigherFusion.BraidedTruncationComparisons`.

## Main definitions and results

* `HigherFusion.ProductAlong`, `HigherFusion.UnitAlong`: comparisons read along a functor.
* `HigherFusion.AlongComparisons`: the comparisons with their equations.
* `HigherFusion.AlongComparisons.nonempty_comparisons`: they come from the source.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

variable {E : Type w} [Category.{v} E] [MonoidalCategory E]

section Images

variable {D : Type*} [Category D] [MonoidalCategory D] (G : D ⥤ E) [G.Monoidal] [G.Faithful]

/-- An associativity read off its image. -/
theorem associator_of_map {a b c ab bc x : D} {u : b ⊗ c ⟶ bc} {z : a ⊗ bc ⟶ x} {v : a ⊗ b ⟶ ab}
    {y : ab ⊗ c ⟶ x} {u' : G.obj b ⊗ G.obj c ⟶ G.obj bc} {z' : G.obj a ⊗ G.obj bc ⟶ G.obj x}
    {v' : G.obj a ⊗ G.obj b ⟶ G.obj ab} {y' : G.obj ab ⊗ G.obj c ⟶ G.obj x}
    (hu : μ G b c ≫ G.map u = u') (hz : μ G a bc ≫ G.map z = z')
    (hv : μ G a b ≫ G.map v = v') (hy : μ G ab c ≫ G.map y = y')
    (h : (α_ (G.obj a) (G.obj b) (G.obj c)).hom ≫ (G.obj a ◁ u') ≫ z' = (v' ▷ G.obj c) ≫ y') :
    (α_ a b c).hom ≫ (a ◁ u) ≫ z = (v ▷ c) ≫ y := by
  subst hu hz hv hy
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    μ_natural_right_assoc, ← G.map_comp] at h
  apply G.map_injective
  rw [← cancel_epi (μ G _ _), ← cancel_epi (μ G _ _ ▷ _), ← h]
  simp only [G.map_comp, Functor.Monoidal.map_associator, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]

/-- A left unit law read off its image. -/
theorem leftUnitor_of_map {d w : D} {e : 𝟙_ D ⟶ d} {t : d ⊗ w ⟶ w} {e' : 𝟙_ E ⟶ G.obj d}
    {t' : G.obj d ⊗ G.obj w ⟶ G.obj w} (he : ε G ≫ G.map e = e') (ht : μ G d w ≫ G.map t = t')
    (h : (λ_ (G.obj w)).hom = (e' ⊗ₘ 𝟙 (G.obj w)) ≫ t') :
    (λ_ w).hom = (e ⊗ₘ 𝟙 w) ≫ t := by
  subst he ht
  rw [tensorHom_id, comp_whiskerRight, Category.assoc, μ_natural_left_assoc, left_unitality G w,
    cancel_epi, cancel_epi] at h
  exact G.map_injective (h.trans (by rw [G.map_comp, tensorHom_id]))

/-- A right unit law read off its image. -/
theorem rightUnitor_of_map {d w : D} {e : 𝟙_ D ⟶ d} {t : w ⊗ d ⟶ w} {e' : 𝟙_ E ⟶ G.obj d}
    {t' : G.obj w ⊗ G.obj d ⟶ G.obj w} (he : ε G ≫ G.map e = e') (ht : μ G w d ≫ G.map t = t')
    (h : (ρ_ (G.obj w)).hom = (𝟙 (G.obj w) ⊗ₘ e') ≫ t') :
    (ρ_ w).hom = (𝟙 w ⊗ₘ e) ≫ t := by
  subst he ht
  rw [id_tensorHom, whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, right_unitality G w,
    cancel_epi, cancel_epi] at h
  exact G.map_injective (h.trans (by rw [G.map_comp, id_tensorHom]))

end Images

section OneDirection

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)}

/-- A comparison, along a functor, of the tensor product with the composite edge. -/
abbrev ProductAlong (G : hoCat (X _⦋1⦌) ⥤ E) : Type (max u v) :=
  (hoCat.map (X.δ 2)).prod' (hoCat.map (X.δ 0)) ⋙ G.prod G ⋙ tensor E ≅ hoCat.map (X.δ 1) ⋙ G

/-- A comparison, along a functor, of the unit with the degenerate edges. -/
abbrev UnitAlong (G : hoCat (X _⦋1⦌) ⥤ E) : Type (max u v) :=
  (Functor.const (hoCat (X _⦋0⦌))).obj (𝟙_ E) ≅ hoCat.map (X.σ (0 : Fin 1)) ⋙ G

variable {G : hoCat (X _⦋1⦌) ⥤ E} (τ : ProductAlong G)

/-- The component at `t`, between the images of the three edges named `a`, `b` and `c`. -/
def ProductAlong.at (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) : G.obj a ⊗ G.obj b ⟶ G.obj c :=
  (G.map (eqToHom ha) ⊗ₘ G.map (eqToHom hb)) ≫ τ.hom.app t ≫ G.map (eqToHom hc)

/-- At a point over `⦋3⦌` the associator of the images is the composite of the comparisons
along the four faces. -/
def ProductAlong.AssociatorAt (t : hoCat (X _⦋3⦌)) : Prop :=
  let face : Fin 4 → hoCat (X _⦋2⦌) := fun i => (hoCat.map (X.δ i)).obj t
  (α_ (G.obj ((hoCat.map (X.δ 2)).obj (face 3))) (G.obj ((hoCat.map (X.δ 0)).obj (face 3)))
        (G.obj ((hoCat.map (X.δ 0)).obj (face 1)))).hom ≫
      (G.obj ((hoCat.map (X.δ 2)).obj (face 3)) ◁
        (τ.at (face 0) (a := (hoCat.map (X.δ 0)).obj (face 3))
          (b := (hoCat.map (X.δ 0)).obj (face 1)) (c := (hoCat.map (X.δ 0)).obj (face 2))
          (hoCatObj_map_map (by decide) t) (hoCatObj_map_map (by decide) t)
          (hoCatObj_map_map (by decide) t))) ≫
      τ.at (face 2) (a := (hoCat.map (X.δ 2)).obj (face 3))
        (hoCatObj_map_map (by decide) t) rfl rfl =
    (τ.at (face 3) rfl rfl rfl ▷ G.obj ((hoCat.map (X.δ 0)).obj (face 1))) ≫
      τ.at (face 1) (a := (hoCat.map (X.δ 1)).obj (face 3))
        (c := (hoCat.map (X.δ 1)).obj (face 2))
        (hoCatObj_map_map (by decide) t) rfl (hoCatObj_map_map (by decide) t)

/-- The associator of the images is the composite of the comparisons along four faces. -/
def ProductAlong.IsAssociator : Prop :=
  ∀ t : hoCat (X _⦋3⦌), τ.AssociatorAt t

/-- At an edge the left unitor of the image is the comparison at a degenerate point. -/
def ProductAlong.LeftUnitorAt (ε : UnitAlong G) (w : hoCat (X _⦋1⦌)) : Prop :=
  (λ_ (G.obj w)).hom = (ε.hom.app ((hoCat.map (X.δ 1)).obj w) ⊗ₘ 𝟙 (G.obj w)) ≫
    τ.at ((hoCat.map (X.σ (0 : Fin 2))).obj w) (hoCatObj_map_map (by decide) w)
      (hoCatObj_map_id (by decide) w).symm (hoCatObj_map_id (by decide) w)

/-- The left unitor of an image is the comparison at a degenerate point. -/
def ProductAlong.IsLeftUnitor (ε : UnitAlong G) : Prop :=
  ∀ w : hoCat (X _⦋1⦌), τ.LeftUnitorAt ε w

/-- At an edge the right unitor of the image is the comparison at the other degenerate point. -/
def ProductAlong.RightUnitorAt (ε : UnitAlong G) (w : hoCat (X _⦋1⦌)) : Prop :=
  (ρ_ (G.obj w)).hom = (𝟙 (G.obj w) ⊗ₘ ε.hom.app ((hoCat.map (X.δ 0)).obj w)) ≫
    τ.at ((hoCat.map (X.σ (1 : Fin 2))).obj w) (hoCatObj_map_id (by decide) w).symm
      (hoCatObj_map_map (by decide) w) (hoCatObj_map_id (by decide) w)

/-- The right unitor of an image is the comparison at the other degenerate point. -/
def ProductAlong.IsRightUnitor (ε : UnitAlong G) : Prop :=
  ∀ w : hoCat (X _⦋1⦌), τ.RightUnitorAt ε w

variable [MonoidalCategory (hoCat (X _⦋1⦌))] [G.Monoidal] [G.Full] [G.Faithful]

/-- The comparison of a fully faithful monoidal functor's source. -/
def ProductAlong.lift : EdgeProduct X :=
  NatIso.ofComponents (fun t => G.preimageIso ((Functor.Monoidal.μIso G _ _).symm ≪≫ τ.app t))
    fun {t t'} f => G.map_injective (by
      have hn := τ.hom.naturality f
      simp only [Functor.comp_map, Functor.prod'_map, Functor.prod_map,
        tensor_map] at hn ⊢
      rw [G.map_comp, G.map_comp]
      erw [G.map_preimage, G.map_preimage]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, Iso.app_hom,
        Category.assoc]
      erw [← hn, Functor.OplaxMonoidal.δ_natural_assoc])

/-- The lifted comparison is sent to the comparison along the functor. -/
theorem ProductAlong.map_lift_at (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) :
    μ G a b ≫ G.map (τ.lift.at t ha hb hc).hom = τ.at t ha hb hc := by
  subst ha hb hc
  simp only [EdgeProduct.at, ProductAlong.at, eqToIso_refl, Iso.trans_hom,
    MonoidalCategory.tensorIso_hom, Iso.refl_hom, id_tensorHom_id, Category.id_comp,
    Category.comp_id, eqToHom_refl, CategoryTheory.Functor.map_id, ProductAlong.lift,
    NatIso.ofComponents_hom_app, Iso.app_hom]
  erw [G.map_preimage]
  simp

/-- The lifted comparison of units. -/
def UnitAlong.lift (ε : UnitAlong G) : EdgeUnit X :=
  NatIso.ofComponents (fun t => G.preimageIso ((Functor.Monoidal.εIso G).symm ≪≫ ε.app t))
    fun {t t'} f => G.map_injective (by
      have hn := ε.hom.naturality f
      rw [G.map_comp, G.map_comp]
      erw [G.map_preimage, G.map_preimage]
      simp only [Functor.const_obj_map,
        Iso.trans_hom, Iso.app_hom, Category.assoc] at hn ⊢
      erw [← hn]
      simp)

/-- The lifted comparison of units is sent to the comparison along the functor. -/
theorem UnitAlong.map_lift (ε : UnitAlong G) (t : hoCat (X _⦋0⦌)) :
    Functor.LaxMonoidal.ε G ≫ G.map (ε.lift.hom.app t) = ε.hom.app t := by
  simp only [UnitAlong.lift, NatIso.ofComponents_hom_app]
  erw [G.map_preimage]
  simp

/-- Associators transfer. -/
theorem ProductAlong.isAssociator_lift (h : τ.IsAssociator) : τ.lift.IsAssociator := fun t =>
  associator_of_map G (τ.map_lift_at _ _ _ _) (τ.map_lift_at _ _ _ _) (τ.map_lift_at _ _ _ _)
    (τ.map_lift_at _ _ _ _) (h t)

/-- Left unitors transfer. -/
theorem ProductAlong.isLeftUnitor_lift (ε : UnitAlong G) (h : τ.IsLeftUnitor ε) :
    τ.lift.IsLeftUnitor ε.lift := fun w =>
  leftUnitor_of_map G (ε.map_lift _) (τ.map_lift_at _ _ _ _) (h w)

/-- Right unitors transfer. -/
theorem ProductAlong.isRightUnitor_lift (ε : UnitAlong G) (h : τ.IsRightUnitor ε) :
    τ.lift.IsRightUnitor ε.lift := fun w =>
  rightUnitor_of_map G (ε.map_lift _) (τ.map_lift_at _ _ _ _) (h w)

end OneDirection

variable [BraidedCategory E]

/-- The interchange of the two products, along a functor, at a square. -/
def InterchangeAlongAt {Y : NUpleSimplicialSpace.{u} (2 + 1)} {G : BraidedTruncation Y ⥤ E}
    (τ : ProductAlong (X := firstDirection Y ⦋1⦌) G)
    (υ : ProductAlong (X := secondDirection Y ⦋1⦌) G)
    (t : hoCat ((firstDirection Y ⦋2⦌).obj (op ⦋2⦌))) : Prop :=
  let row : Fin 3 → hoCat ((firstDirection Y ⦋1⦌).obj (op ⦋2⦌)) := fun i =>
    (hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t
  let column : Fin 3 → hoCat ((secondDirection Y ⦋1⦌).obj (op ⦋2⦌)) := fun i =>
    (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t
  let edge : Fin 3 → Fin 3 → BraidedTruncation Y := fun i j =>
    (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj (row j)
  (τ.at (row 2) (a := edge 2 2) (b := edge 0 2) (c := edge 1 2) rfl rfl rfl ⊗ₘ
        τ.at (row 0) (a := edge 2 0) (b := edge 0 0) (c := edge 1 0) rfl rfl rfl) ≫
      υ.at (column 1) (a := edge 1 2) (b := edge 1 0)
        (c := (hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).obj (column 1))
        (hoCatObj_map_comm Y _ _ t).symm (hoCatObj_map_comm Y _ _ t).symm rfl =
    tensorμ (G.obj (edge 2 2)) (G.obj (edge 0 2)) (G.obj (edge 2 0)) (G.obj (edge 0 0)) ≫
      (υ.at (column 2) (a := edge 2 2) (b := edge 2 0) (c := edge 2 1)
          (hoCatObj_map_comm Y _ _ t).symm (hoCatObj_map_comm Y _ _ t).symm
          (hoCatObj_map_comm Y _ _ t) ⊗ₘ
        υ.at (column 0) (a := edge 0 2) (b := edge 0 0) (c := edge 0 1)
          (hoCatObj_map_comm Y _ _ t).symm (hoCatObj_map_comm Y _ _ t).symm
          (hoCatObj_map_comm Y _ _ t)) ≫
      τ.at (row 1) (a := edge 2 1) (b := edge 0 1) rfl rfl
        (hoCatObj_map_comm Y _ _ t).symm

/-- The interchange of the two products, along a functor. -/
def IsInterchangeAlong {Y : NUpleSimplicialSpace.{u} (2 + 1)} {G : BraidedTruncation Y ⥤ E}
    (τ : ProductAlong (X := firstDirection Y ⦋1⦌) G)
    (υ : ProductAlong (X := secondDirection Y ⦋1⦌) G) : Prop :=
  ∀ t, InterchangeAlongAt τ υ t

/-- The comparisons of the two products of `Y`, read along a functor, with their equations. -/
structure AlongComparisons {Y : NUpleSimplicialSpace.{u} (2 + 1)}
    (G : BraidedTruncation Y ⥤ E) where
  /-- The first product. -/
  tensorIso : ProductAlong (X := firstDirection Y ⦋1⦌) G
  /-- The unit of the first product. -/
  unitIso : UnitAlong (X := firstDirection Y ⦋1⦌) G
  /-- The second product. -/
  stackIso : ProductAlong (X := secondDirection Y ⦋1⦌) G
  /-- The unit of the second product. -/
  stackUnitIso : UnitAlong (X := secondDirection Y ⦋1⦌) G
  /-- The associator. -/
  associator_eq : tensorIso.IsAssociator
  /-- The left unitor. -/
  leftUnitor_eq : tensorIso.IsLeftUnitor unitIso
  /-- The left unitor of the second product. -/
  stackLeftUnitor_eq : stackIso.IsLeftUnitor stackUnitIso
  /-- The right unitor of the second product. -/
  stackRightUnitor_eq : stackIso.IsRightUnitor stackUnitIso
  /-- The interchange. -/
  interchange_eq : IsInterchangeAlong tensorIso stackIso

/-- An interchange of a braided functor's source, read off its image. -/
theorem interchange_of_map {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    (G : D ⥤ E) [G.Braided] [G.Faithful] {a b c d ab cd ac bd x : D} {t₁ : a ⊗ b ⟶ ab}
    {t₂ : c ⊗ d ⟶ cd} {u : ab ⊗ cd ⟶ x} {u₁ : a ⊗ c ⟶ ac} {u₂ : b ⊗ d ⟶ bd} {t : ac ⊗ bd ⟶ x}
    {t₁' : G.obj a ⊗ G.obj b ⟶ G.obj ab} {t₂' : G.obj c ⊗ G.obj d ⟶ G.obj cd}
    {u' : G.obj ab ⊗ G.obj cd ⟶ G.obj x} {u₁' : G.obj a ⊗ G.obj c ⟶ G.obj ac}
    {u₂' : G.obj b ⊗ G.obj d ⟶ G.obj bd} {t' : G.obj ac ⊗ G.obj bd ⟶ G.obj x}
    (e₁ : μ G a b ≫ G.map t₁ = t₁') (e₂ : μ G c d ≫ G.map t₂ = t₂')
    (e : μ G ab cd ≫ G.map u = u') (f₁ : μ G a c ≫ G.map u₁ = u₁')
    (f₂ : μ G b d ≫ G.map u₂ = u₂') (f : μ G ac bd ≫ G.map t = t')
    (h : (t₁' ⊗ₘ t₂') ≫ u' = tensorμ (G.obj a) (G.obj b) (G.obj c) (G.obj d) ≫
      (u₁' ⊗ₘ u₂') ≫ t') :
    (t₁ ⊗ₘ t₂) ≫ u = tensorμ a b c d ≫ (u₁ ⊗ₘ u₂) ≫ t := by
  subst e₁ e₂ e f₁ f₂ f
  simp only [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc] at h
  rw [reassoc_of% (tensorμ_comp_μ_tensorHom_μ_comp_μ G a b c d), ← G.map_comp, ← G.map_comp,
    ← G.map_comp, cancel_epi, cancel_epi] at h
  exact G.map_injective h

/-- **Comparisons along a fully faithful braided functor come from the source**, when the second
product is associative. -/
theorem AlongComparisons.nonempty_comparisons {Y : NUpleSimplicialSpace.{u} (2 + 1)}
    [MonoidalCategory (BraidedTruncation Y)] [BraidedCategory (BraidedTruncation Y)]
    {G : BraidedTruncation Y ⥤ E} [G.Braided] [G.Full] [G.Faithful] (A : AlongComparisons G)
    (hs : ProductAlong.IsAssociator (X := secondDirection Y ⦋1⦌) A.stackIso) :
    Nonempty (BraidedTruncationComparisons Y) := by
  let : MonoidalCategory (hoCat ((secondDirection Y ⦋1⦌) _⦋1⦌)) :=
    (inferInstance : MonoidalCategory (BraidedTruncation Y))
  let G' : hoCat ((secondDirection Y ⦋1⦌) _⦋1⦌) ⥤ E := G
  let : G'.Monoidal := (inferInstance : G.Monoidal)
  have : G'.Full := (inferInstance : G.Full)
  have : G'.Faithful := (inferInstance : G.Faithful)
  let υ : ProductAlong G' := A.stackIso
  let ε' : UnitAlong G' := A.stackUnitIso
  have hα := A.tensorIso.isAssociator_lift A.associator_eq
  have hl := A.tensorIso.isLeftUnitor_lift _ A.leftUnitor_eq
  have hsl := υ.isLeftUnitor_lift ε' A.stackLeftUnitor_eq
  have hi : IsInterchange Y A.tensorIso.lift υ.lift := fun t =>
    interchange_of_map G (A.tensorIso.map_lift_at _ _ _ _)
      (A.tensorIso.map_lift_at _ _ _ _) (υ.map_lift_at _ _ _ _)
      (υ.map_lift_at _ _ _ _) (υ.map_lift_at _ _ _ _)
      (A.tensorIso.map_lift_at _ _ _ _) (A.interchange_eq t)
  refine ⟨{
    tensorIso := A.tensorIso.lift
    unitIso := A.unitIso.lift
    stackIso := υ.lift
    stackUnitIso := ε'.lift
    associator_eq := hα
    interchange_eq := hi
    leftUnitor_eq := hl
    rightUnitor_eq := EdgeProduct.isRightUnitor_of_associator _ _ hα hl
    stackAssociator_eq := υ.isAssociator_lift hs
    stackLeftUnitor_eq := hsl
    stackRightUnitor_eq := υ.isRightUnitor_lift ε' A.stackRightUnitor_eq
    unit_eq := EdgeUnit.app_eq_of_interchange _ _ _ _ hl hsl hi }⟩

end HigherFusion

end
