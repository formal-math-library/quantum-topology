/-
An endomorphism of the unit whose cells are marks is transparent.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.Collapse
import Canon.Lemmas.TopologicalTheories.Fusion.FixedPoints.ImageSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CrossSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Flux.Transparent
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkCommutes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitBraided

/-!
# Marks and transparent endomorphisms

Let `K` be a central homomorphism whose image of the unit is the unit with its half-braiding. If the
cell at `K b` of an endomorphism `f` of the unit is the mark of `K b`, then the double braiding of
`f` with `b` is trivial.

## Main result

* `FurtherProofs.EmergentFermions.isTransparentAt_of_isMarkOf`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open SymBicatGeneral (isEquivalence_pseudofunctor_map)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type*} [Bicategory B] {a b : B} {g : a ⟶ a} {g' : b ⟶ b} {x : a ⟶ a} {x' : b ⟶ b}
  {q : a ⟶ b}

/-- Let a square from `g` to itself be trivial along all trivialisations of its end. Then so is one
that corresponds to it along an equivalence. -/
theorem squareComm_idNat_of_isEquivalence (hq : Bicategory.IsEquivalence q) {G : g ≫ x ≅ x ≫ g}
    {G' : g' ≫ x' ≅ x' ≫ g'} {τ : g ≫ q ≅ q ≫ g'} (φ : q ≫ x' ≅ x ≫ q)
    (hφ : SquareComm (pasteNat τ G') (pasteNat G τ) φ.hom φ.hom)
    (h : ∀ e : x ≅ 𝟙 a, SquareComm G (idNat g) e.hom e.hom) (e' : x' ≅ 𝟙 b) :
    SquareComm G' (idNat g') e'.hom e'.hom := by
  obtain ⟨r, ⟨η⟩, ⟨ε⟩⟩ := hq
  let i : x ≫ q ≅ 𝟙 a ≫ q := φ.symm ≪≫ whiskerLeftIso q e' ≪≫ ρ_ q ≪≫ (λ_ q).symm
  obtain ⟨e, he⟩ := (whiskerRightIsoEquiv η ε _ _).surjective i
  have he' : e.hom ▷ q = i.hom := congrArg Iso.hom he
  have h₁ := (h e).whiskerRight τ
  rw [he'] at h₁
  refine SquareComm.of_whiskerLeft τ ε ?_
  have h₂ := hφ.comp (h₁.comp ((SquareComm.leftUnitor_hom τ).comp
    ((SquareComm.rightUnitor_hom τ).inv (ρ_ _) (ρ_ _))))
  simpa [i] using h₂

/-- The cube of the cells over a commuting square of 1-morphisms, read along two of its sides. -/
theorem squareComm_of_legsComm_sqVPaste {a' b' : B} {p : a ⟶ b} {p' : a' ⟶ b'} {x : a ⟶ a'}
    {y : b ⟶ b'} {f : b ⟶ b} {f' : b' ⟶ b'} {t : a ⟶ a} {t' : a' ⟶ a'} {P : p ≫ y ≅ x ≫ p'}
    {F : f ≫ y ≅ y ≫ f'} {T : t ≫ x ≅ x ≫ t'} (σ : p ≫ f ≅ t ≫ p) (σ' : p' ≫ f' ≅ t' ≫ p')
    (h : LegsComm (sqVPaste P F) (sqVPaste T P) σ.hom σ'.hom) :
    SquareComm (pasteNat σ.symm F) (pasteNat T σ'.symm) P.hom P.hom := by
  have h₁ := SquareComm.of_legsComm h
  rw [sqVPaste_symm, sqVPaste_symm] at h₁
  exact SquareComm.inv P.symm P.symm (SquareComm.transpose σ P P σ' T F
    (SquareComm.transpose P.symm F.symm T.symm P.symm σ σ' h₁))

end Plain

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}

/-- Let `t` and `f` be endomorphisms of half-braided objects that correspond along a 1-morphism `p`
of the centre. Then their squares with a half-braided object correspond. -/
theorem squareComm_pasteNat_squares {X Y : HalfBraided MD} {x : D} (h : TwoHalfBraiding MD x)
    {p : X ⟶ Y} {f : Y ⟶ Y} {t : X ⟶ X} (e : p ≫ f ≅ t ≫ p) :
    let e' : TwoHalfBraiding.Hom.hom t ≫ TwoHalfBraiding.Hom.hom p ≅
        TwoHalfBraiding.Hom.hom p ≫ TwoHalfBraiding.Hom.hom f :=
      ⟨e.inv.1, e.hom.1, congrArg Subtype.val e.inv_hom_id, congrArg Subtype.val e.hom_inv_id⟩
    let φ := pasteNat (TwoHalfBraiding.Hom.cell p x) (h.squares (TwoHalfBraiding.Hom.hom p))
    SquareComm
      (pasteNat ((tensorRightBy MD.toTensorAssociator x).mapSquare e')
        (pasteNat (TwoHalfBraiding.Hom.cell f x) (h.squares (TwoHalfBraiding.Hom.hom f))))
      (pasteNat (pasteNat (TwoHalfBraiding.Hom.cell t x) (h.squares (TwoHalfBraiding.Hom.hom t)))
        ((tensorRightBy MD.toTensorAssociator x).mapSquare e')) φ.hom φ.hom := by
  intro e' φ
  have h₁ := ((legsComm_sqVPaste_compCell (TwoHalfBraiding.Hom.cell p)
    (TwoHalfBraiding.Hom.cell f) x).comp (show LegsComm _ _ _ _ from e.hom.2 x)).comp
      (LegsComm.inv (rightComp _ _ x).symm (leftComp x _ _).symm
        (legsComm_sqVPaste_compCell (TwoHalfBraiding.Hom.cell t) (TwoHalfBraiding.Hom.cell p) x))
  have h₂ := squareComm_of_legsComm_sqVPaste
    ((tensorRightBy MD.toTensorAssociator x).mapSquare e').symm
    ((tensorLeftBy MD.toTensorAssociator x).mapSquare e').symm h₁
  exact SquareComm.pasteNat_cube h₂ (h.braid.naturality_squareComm e')

section Mark

variable {U : CentreUnit MD} {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} {x : D}

/-- Automorphisms of the identity of `x ⊗ I` pass the endomorphisms of the unit `I`. -/
theorem squareComm_idNat_unit (s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit)
    (α : 𝟙 (MD.tensorObj x MD.tensorUnit.unit) ⟶ 𝟙 (MD.tensorObj x MD.tensorUnit.unit)) :
    SquareComm (idNat (MD.tensorHom (𝟙 x) s)) (idNat (MD.tensorHom (𝟙 x) s)) α α := by
  let i := MD.tensorIdIso x MD.tensorUnit.unit
  obtain ⟨η, hη⟩ := exists_rightMap₂_unit (i.hom ≫ α ≫ i.inv)
  have h₁ : SquareComm (idNat (𝟙 x)) (idNat (𝟙 x)) η η := by
    simp [SquareComm, idNat, unitors_equal, unitors_inv_equal]
  have h₂ := (MD.tensorIdIso_squareComm.inv i i).comp
    ((MD.tensorNat_squareComm h₁ (SquareComm.refl (idNat s))).comp MD.tensorIdIso_squareComm)
  have h₃ : i.inv ≫ MD.tensor.map₂ (η ×ₘ 𝟙 (𝟙 MD.tensorUnit.unit)) ≫ i.hom = α := by
    refine (congrArg (i.inv ≫ · ≫ i.hom) hη).trans ?_
    simp
  exact h₃ ▸ h₂

/-- A mark followed by the square of the half-braiding is trivial along every trivialisation. -/
theorem IsMarkOf.squareComm_idNat {h : BraidFamily MD.toTensorAssociator x}
    {n : FamilySquares MD.toTensorAssociator h} {κ : CellAt U.braiding.app U.braiding.app s x}
    (hκ : IsMarkOf n κ) (hh : Bicategory.IsEquivalence (h MD.tensorUnit.unit))
    (e : U.braiding.app x ≫ h MD.tensorUnit.unit ≅ 𝟙 _) :
    SquareComm (pasteNat κ (n s)) (idNat (MD.tensorHom s (𝟙 x))) e.hom e.hom := by
  obtain ⟨i, hi⟩ := hκ
  refine squareComm_idNat_of_isEquivalence hh (α_ _ _ _).symm
    (SquareComm.associator_inv (n s) κ (n s)) (fun e' => ?_) e
  simpa using hi.comp (squareComm_idNat_unit s (i.inv ≫ e'.hom))

end Mark

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}

/-- The image of the square of the double braiding at `f ⊗ 1` is trivial if the cell over `K f`
followed by the square of the half-braiding at `K f` is. -/
theorem squareComm_mapSquare_doubleBraiding {c b : Z} (f : c ⟶ c)
    (h : ∀ e : (K.halfBraiding c).app (K.obj b) ≫ (K.halfBraiding b).app (K.obj c) ≅ 𝟙 _,
      SquareComm (pasteNat (K.cell f (K.obj b)) ((K.halfBraiding b).squares (K.map f))) (idNat _)
        e.hom e.hom) (e : K.map ((doubleBraiding Br.braiding).app (c, b)) ≅ 𝟙 _) :
    SquareComm (K.mapSquare ((doubleBraiding Br.braiding).naturality (f ×ₘ 𝟙 b))) (idNat _)
      e.hom e.hom := by
  let X₁ := crossSquare (K.halfBraiding c).squares (K.cell f) (K.map (𝟙 b))
  let X₂ := crossSquare (K.halfBraiding b).squares (K.cell (𝟙 b)) (K.map f)
  let T := tensorComparisonNat K.χ.hom f (𝟙 b)
  let T' := tensorComparisonNat K.χ.hom (𝟙 b) f
  let β₁ := Br.braiding.bNat f (𝟙 b)
  let β₂ := Br.braiding.bNat (𝟙 b) f
  have u₁ : SquareComm (pasteNat X₁ T') (pasteNat T (K.mapSquare β₁)) (K.u c b).hom
    (K.u c b).hom := K.u_naturality f (𝟙 b)
  have u₂ : SquareComm (pasteNat X₂ T) (pasteNat T' (K.mapSquare β₂)) (K.u b c).hom
    (K.u b c).hom := K.u_naturality (𝟙 b) f
  let Φ := α_ _ _ _ ≪≫ whiskerLeftIso _ (K.u b c) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (K.u c b) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (K.mapComp _ _).symm
  have hΦ : SquareComm (pasteNat (pasteNat X₁ X₂) T)
      (pasteNat T (K.mapSquare (pasteNat β₁ β₂))) Φ.hom Φ.hom :=
    (SquareComm.associator_hom X₁ X₂ T).comp <| (u₂.whiskerLeft X₁).comp <|
      (SquareComm.associator_inv X₁ T' _).comp <| (u₁.whiskerRight _).comp <|
      (SquareComm.associator_hom T _ _).comp <|
      (squareComm_mapSquare_pasteNat K.toPseudofunctor β₁ β₂).whiskerLeft T
  refine squareComm_idNat_of_isEquivalence (isEquivalence_χ K c b) Φ.symm
    (hΦ.inv Φ Φ) (fun e' => ?_) e
  let i := MD.tensorHomIso (Iso.refl (K.map f)) (K.mapId b)
  have h₁ := crossSquare_naturality (h := K.halfBraiding c) (h' := K.halfBraiding c)
    (CellCompatible.id (K.cell f)) (K.mapId b).hom
  have h₂ := crossSquare_naturality (h := K.halfBraiding b) (h' := K.halfBraiding b)
    (K.cell_id b) (𝟙 (K.map f))
  rw [crossSquare_id] at h₁
  rw [crossSquare_idCell] at h₂
  exact SquareComm.of_legsComm_iso i.symm i.symm (LegsComm.inv i i (h₁.pasteNat h₂))
    (LegsComm.inv i i (LegsComm.idNat i.hom)) (h e')

/-- **An endomorphism of the unit whose cells are marks is transparent.** -/
theorem isTransparentAt_of_isMarkOf {U : CentreUnit MD}
    (hK : ∀ {a b : Z} {f g : a ⟶ b}, Function.Injective fun η : f ⟶ g => K.map₂ η)
    {f : MZ.tensorUnit.unit ⟶ MZ.tensorUnit.unit} {b : Z}
    (hb : Nonempty ((doubleBraiding Br.braiding).app (MZ.tensorUnit.unit, b) ≅ 𝟙 _))
    {p : unitBraided U ⟶ (toHalfBraided K).obj MZ.tensorUnit.unit}
    (hp : Bicategory.IsEquivalence p) {t : unitBraided U ⟶ unitBraided U}
    (e : p ≫ (toHalfBraided K).map f ≅ t ≫ p)
    (h : IsMarkOf (K.halfBraiding b).squares (TwoHalfBraiding.Hom.cell t (K.obj b))) :
    IsTransparentAt Br f b := by
  obtain ⟨η⟩ := hb
  let φ := pasteNat (TwoHalfBraiding.Hom.cell p (K.obj b))
    ((K.halfBraiding b).squares (TwoHalfBraiding.Hom.hom p))
  have h₁ := squareComm_mapSquare_doubleBraiding f (fun i =>
    squareComm_idNat_of_isEquivalence ?_ φ (squareComm_pasteNat_squares (K.halfBraiding b) e)
      (h.squareComm_idNat ?_) i) (K.map₂Iso η ≪≫ K.mapId _)
  · refine ⟨η, (collapse_hom_eq_id_iff _ η η).1 (hK ?_)⟩
    show K.map₂ _ = K.map₂ _
    rw [map₂_collapse, K.map₂_id, collapse_hom_eq_id_iff]
    have h₂ := congrArg (· ≫ (λ_ _).hom) h₁
    simpa [idNat] using h₂.symm
  · exact isEquivalence_pseudofunctor_map (tensorRightBy MD.toTensorAssociator (K.obj b))
      (isEquivalence_pseudofunctor_map (HalfBraided.forget MD) hp)
  · obtain ⟨E, hE⟩ := (K.halfBraiding b).isEquivalence MD.tensorUnit.unit
    exact show Bicategory.IsEquivalence ((K.halfBraiding b).braid.app _) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩

end FurtherProofs.EmergentFermions

end
