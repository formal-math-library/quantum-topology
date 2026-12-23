import Canon.Lemmas.FurtherTheory.ProductTensor.DiscreteFamily
import Canon.Lemmas.InfinityCat.ColimitFamilyUnique
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance

/-!
# Functors on infinity-categories that split into pieces

An infinity-category `X` with retractions onto pieces `Y j`, each joined to the identity by a
transformation, splits functors out of `X` that are the sums of their restrictions to the pieces.
If `X` and `T` split, restriction along `P : X ⟶ T` is an equivalence on such functors as soon as
it is one on each piece.

## Main definitions

* `FurtherTheory.Splitting`: the retractions.
* `FurtherTheory.Splitting.IsAdditive`: the functors that are sums.

## Main results

* `FurtherTheory.Splitting.restrictsToEquivalence`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open InfinityCat InfinityCat.DiscreteDiagram FurtherTheory.DiscreteDiagram
open CobordismGeneral.Localisation
open SSet hiding fullSubcomplex

noncomputable section

namespace FurtherTheory

variable {J : Type u} {X Z T D E : SSet.{u}}

/-- Composition of a family of maps with a cylinder, as a cylinder of maps. -/
def precylinder (h : X ⊗ Δ[1] ⟶ Z) (V : D ⟶ (ihom Z).obj E) : D ⊗ Δ[1] ⟶ (ihom X).obj E :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ h) (snd _ _ ≫ fst _ _) ≫ uncurry V)

/-- The start of the cylinder of maps is composition with the start of the cylinder. -/
theorem ι₀_precylinder (h : X ⊗ Δ[1] ⟶ Z) (V : D ⟶ (ihom Z).obj E) :
    ι₀ ≫ precylinder h V = V ≫ (pre (ι₀ ≫ h)).app E := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, precylinder, uncurry_curry, uncurry_natural_left, uncurry_pre]
  rfl

/-- The end of the cylinder of maps is composition with the end of the cylinder. -/
theorem ι₁_precylinder (h : X ⊗ Δ[1] ⟶ Z) (V : D ⟶ (ihom Z).obj E) :
    ι₁ ≫ precylinder h V = V ≫ (pre (ι₁ ≫ h)).app E := by
  refine uncurry_injective ?_
  rw [uncurry_natural_left, precylinder, uncurry_curry, uncurry_natural_left, uncurry_pre]
  rfl

/-- The cylinder of maps at a parameter, evaluated at a vertex. -/
theorem precylinder_evalAt (h : X ⊗ Δ[1] ⟶ Z) (V : D ⟶ (ihom Z).obj E) (d : D _⦋0⦌) (x : X _⦋0⦌) :
    lift (SSet.const d) (𝟙 Δ[1]) ≫ precylinder h V ≫ SSet.evalAt E x =
      lift (SSet.const x) (𝟙 Δ[1]) ≫ h ≫ homOfVertex (V.app _ d) := by
  rw [comp_evalAt, precylinder, uncurry_curry, homOfVertex_app_eq]
  rfl

/-- A *splitting* of `X` into pieces `Y j`: projections to the pieces and inclusions of the
pieces, with a transformation from each projection followed by the inclusion to the identity. -/
structure Splitting (X : SSet.{u}) (Y : J → SSet.{u}) where
  /-- The projection to a piece. -/
  proj (j : J) : X ⟶ Y j
  /-- The inclusion of a piece. -/
  incl (j : J) : Y j ⟶ X
  /-- The transformation to the identity. -/
  cyl (j : J) : X ⊗ Δ[1] ⟶ X
  /-- The transformation starts at the projection followed by the inclusion. -/
  ι₀_cyl (j : J) : ι₀ ≫ cyl j = proj j ≫ incl j
  /-- The transformation ends at the identity. -/
  ι₁_cyl (j : J) : ι₁ ≫ cyl j = 𝟙 X

namespace Splitting

variable {Y S : J → SSet.{u}}

/-- The cocone of the pieces of an object. -/
def cocone (s : Splitting X Y) (x : X _⦋0⦌) : sset J ⊗ Δ[1] ⟶ X :=
  mapFamily fun j => lift (SSet.const x) (𝟙 Δ[1]) ≫ s.cyl j

/-- The vertex of the cocone of the pieces is the object. -/
theorem ι₁_cocone (s : Splitting X Y) (x : X _⦋0⦌) : ι₁ ≫ s.cocone x = SSet.const x := by
  ext d j
  exact congrArg (fun φ : X ⟶ X => φ.app d ((SSet.const x : Δ[0] ⟶ X).app d
    ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : sset J ⟶ Δ[0]).app d j))) (s.ι₁_cyl j)

/-- A map out of `X` is *additive* for a splitting if it carries the cocones of pieces to
coproducts. -/
def IsAdditive (s : Splitting X Y) (F : X ⟶ E) : Prop :=
  ∀ x : X _⦋0⦌, IsColimitCocone (s.cocone x ≫ F) (F.app _ x)

/-- The transformations of a splitting end at the identity. -/
theorem ι₁_cylinder (s : Splitting X Y) (V : D ⟶ (ihom X).obj E) :
    ι₁ ≫ cylinder (fun j => precylinder (s.cyl j) V) = snd (sset J) D ≫ V := by
  simp only [DiscreteDiagram.ι₁_cylinder, ι₁_precylinder, s.ι₁_cyl, pre_id]
  exact (mapFamily_const _).trans (congrArg (_ ≫ ·) (Category.comp_id V))

variable [Quasicategory E]

/-- Additive maps are the coproducts of their restrictions to the pieces. -/
theorem isColimitCocone_cylinder (s : Splitting X Y) {V : D ⟶ (ihom X).obj E}
    (hV : ∀ d : D _⦋0⦌, s.IsAdditive (homOfVertex (V.app _ d))) (d : D _⦋0⦌) :
    IsColimitCocone (lift (𝟙 (sset J)) (SSet.const d) ▷ Δ[1] ≫
      cylinder fun j => precylinder (s.cyl j) V) (V.app _ d) := by
  refine isColimitCocone_of_evalAt ?_ fun x => ?_
  · rw [ι₁_comp_assoc, s.ι₁_cylinder, lift_snd_assoc, const_comp]
  · have e := (homOfVertex_app_app V d x).symm
    rw [whiskerRight_cylinder, mapFamily_comp]
    simp only [Category.assoc, precylinder_evalAt]
    rw [NatTrans.comp_app_apply] at e
    rw [e]
    exact hV d x

omit [Quasicategory E] in
/-- Restriction along a map, between full parts that it respects. -/
theorem exists_restriction {A A' : SSet.{u}} (f : A ⟶ A') {U : Set (((ihom A').obj E) _⦋0⦌)}
    {B : Set (((ihom A).obj E) _⦋0⦌)} (h : ∀ v ∈ U, ((pre f).app E).app _ v ∈ B) :
    ∃ R : (fullSubcomplex _ U : SSet.{u}) ⟶ fullSubcomplex _ B,
      R ≫ (fullSubcomplex _ B).ι = (fullSubcomplex _ U).ι ≫ (pre f).app E :=
  ⟨Subcomplex.lift _ (range_le_fullSubcomplex _ fun v =>
    h _ ((vertex_mem_fullSubcomplex_iff _).1 v.2)), Subcomplex.lift_ι _ _⟩

/-- **Additive maps on infinity-categories that split.**  Restriction along a map compatible with
two splittings is an equivalence between classes of additive maps if it is one on each piece. -/
theorem restrictsToEquivalence (hE : HasColimitsOfShape (sset J) E) {s : Splitting X Y}
    {t : Splitting T S} {P : X ⟶ T} {Q : ∀ j, Y j ⟶ S j} {U : Set (((ihom T).obj E) _⦋0⦌)}
    {B : Set (((ihom X).obj E) _⦋0⦌)} {U' : ∀ j, Set (((ihom (S j)).obj E) _⦋0⦌)}
    {B' : ∀ j, Set (((ihom (Y j)).obj E) _⦋0⦌)}
    (hQ : ∀ j, RestrictsToEquivalence (Q j) (U' j) (B' j))
    (hproj : ∀ j, P ≫ t.proj j = s.proj j ≫ Q j)
    (hincl : ∀ j, NatEquiv (s.incl j ≫ P) (Q j ≫ t.incl j))
    (hP : ∀ v ∈ U, ((pre P).app E).app _ v ∈ B)
    (hs : ∀ j, ∀ v ∈ B, ((pre (s.incl j)).app E).app _ v ∈ B' j)
    (ht : ∀ j, ∀ v ∈ U, ((pre (t.incl j)).app E).app _ v ∈ U' j)
    (ht' : ∀ j, ∀ v ∈ U' j, ((pre (t.proj j)).app E).app _ v ∈ U)
    (hU : ∀ (h : sset J ⊗ Δ[1] ⟶ (ihom T).obj E) (x : ((ihom T).obj E) _⦋0⦌),
      IsColimitCocone h x → (∀ j, (ι₀ ≫ h).app _ j ∈ U) → x ∈ U)
    (hB : ∀ v ∈ B, s.IsAdditive (homOfVertex v)) (hU' : ∀ v ∈ U, t.IsAdditive (homOfVertex v)) :
    RestrictsToEquivalence P U B := by
  obtain ⟨R, hR⟩ := exists_restriction P hP
  refine ⟨R, hR, ?_⟩
  choose κ hκ using fun j => exists_restriction (s.incl j) (hs j)
  choose m hm using fun j => exists_restriction (t.incl j) (ht j)
  choose q hq using fun j => exists_restriction (t.proj j) (ht' j)
  choose r hr hr' using hQ
  choose hU₁ hB₁ k hrk hkr using hr'
  -- the pieces of the inverse
  let Φ : ∀ j, (fullSubcomplex _ B : SSet.{u}) ⟶ fullSubcomplex _ U := fun j => κ j ≫ k j ≫ q j
  have hpre : ∀ {A A' A'' : SSet.{u}} (f : A ⟶ A') (g : A' ⟶ A''),
      (pre (f ≫ g)).app E = (pre g).app E ≫ (pre f).app E := fun f g => by
    rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  have h₁ : ∀ j, AreNaturallyEquivalent ((Φ j ≫ (fullSubcomplex _ U).ι) ≫ (pre P).app E)
      (ι₀ ≫ precylinder (s.cyl j) (fullSubcomplex _ B).ι) := fun j => by
    have e := ((hkr j).comp_left (κ j)).comp_right
      ((fullSubcomplex _ (B' j)).ι ≫ (pre (s.proj j)).app E)
    rw [ι₀_precylinder, s.ι₀_cyl, hpre, ← reassoc_of% hκ j]
    simp only [Φ, Category.assoc, hq, ← hpre, hproj]
    simp only [Category.assoc, Category.id_comp, reassoc_of% hr j, ← hpre] at e
    exact e
  have h₂ : ∀ j, AreNaturallyEquivalent (R ≫ Φ j ≫ (fullSubcomplex _ U).ι)
      (ι₀ ≫ precylinder (t.cyl j) (fullSubcomplex _ U).ι) := fun j => by
    have e : AreNaturallyEquivalent (R ≫ κ j) (m j ≫ r j) := by
      refine areNaturallyEquivalent_of_comp_ι (areNaturallyEquivalent_iff_natEquiv.2 ?_)
      have e := natEquiv_comp_left (fullSubcomplex _ U).ι (natEquiv_pre_app (E := E) (hincl j))
      rw [hpre, hpre] at e
      rw [Category.assoc, hκ, reassoc_of% hR, Category.assoc, hr, reassoc_of% hm j]
      exact e
    have e' := ((hrk j).symm.comp_left (m j)).comp_right (q j ≫ (fullSubcomplex _ U).ι)
    have e := e.comp_right (k j ≫ q j ≫ (fullSubcomplex _ U).ι)
    rw [ι₀_precylinder, t.ι₀_cyl, hpre, ← reassoc_of% hm j, ← hq]
    simp only [Φ, Category.assoc, Category.comp_id] at e e' ⊢
    exact e.trans e'
  -- their sum
  obtain ⟨G, a, G₀, G₁, hG⟩ := exists_colimitFamily
    (mapFamily fun j => Φ j ≫ (fullSubcomplex _ U).ι) fun b => by
      obtain ⟨h, x, h₀, hx, -⟩ := exists_isColimitCocone_evalAt
        (lift (𝟙 _) (SSet.const b) ≫ mapFamily fun j => Φ j ≫ (fullSubcomplex _ U).ι) fun _ => hE _
      exact ⟨h, x, h₀, hx⟩
  have ha : ∀ b, a.app _ b ∈ U := fun b => hU _ _ (hG b) fun j => by
    rw [ι₀_comp_assoc, G₀]
    exact (vertex_mem_fullSubcomplex_iff _).1 ((Φ j).app _ ((SSet.const b).app _ j)).2
  let L : (fullSubcomplex _ B : SSet.{u}) ⟶ fullSubcomplex _ U :=
    Subcomplex.lift a (range_le_fullSubcomplex a ha)
  have hL : L ≫ (fullSubcomplex _ U).ι = a := Subcomplex.lift_ι _ _
  refine ⟨inferInstance, inferInstance, L, areNaturallyEquivalent_of_comp_ι ?_,
    areNaturallyEquivalent_of_comp_ι ?_⟩
  · rw [Category.id_comp, Category.assoc, hL]
    obtain ⟨W, W₀, W₁, hW⟩ := areNaturallyEquivalent_mapFamily fun j => (h₂ j).symm
    refine areNaturallyEquivalent_of_colimitFamilies (t.ι₁_cylinder _)
      (t.isColimitCocone_cylinder fun v => hU' _ ((vertex_mem_fullSubcomplex_iff _).1 v.2))
      (G' := (sset J ◁ R) ▷ Δ[1] ≫ G) ?_ (fun v => ?_) W (W₀.trans (ι₀_cylinder _).symm) ?_ hW
    · rw [ι₁_comp_assoc, G₁, whiskerLeft_snd_assoc]
    · rw [← comp_whiskerRight_assoc, CartesianMonoidalCategory.lift_whiskerLeft, const_comp,
        NatTrans.comp_app_apply]
      exact hG (R.app _ v)
    · rw [W₁, ι₀_comp_assoc, G₀, whiskerLeft_mapFamily]
  · rw [Category.id_comp, Category.assoc, hR, reassoc_of% hL]
    obtain ⟨W, W₀, W₁, hW⟩ := areNaturallyEquivalent_mapFamily h₁
    refine areNaturallyEquivalent_of_colimitFamilies (G := G ≫ (pre P).app E)
      ?_ (fun v => ?_) (s.ι₁_cylinder _)
      (s.isColimitCocone_cylinder fun v => hB _ ((vertex_mem_fullSubcomplex_iff _).1 v.2)) W ?_
      (W₁.trans (ι₀_cylinder _).symm) hW
    · rw [← Category.assoc, G₁, Category.assoc]
    · rw [← Category.assoc, NatTrans.comp_app_apply]
      exact isColimitCocone_comp_pre hE P (hG v)
    · rw [W₀, ← Category.assoc, G₀, mapFamily_comp]

end Splitting

end FurtherTheory
