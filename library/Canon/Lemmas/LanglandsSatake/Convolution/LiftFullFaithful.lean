import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.DModuleOpenImmersion
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLocalNatural
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLocalZero
import Canon.Lemmas.LanglandsSatake.Convolution.LocalFullFaithful
import Canon.Lemmas.LanglandsSatake.Convolution.OpenExtensionRestrict
import Canon.Lemmas.LanglandsSatake.FibreDescentDirectImage
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection

/-!
# The lift to graphs is fully faithful

Over every open `V` of a chart the slice is the product of `V` with the jets, a connected smooth
affine family, and closed in the graphs over `V`. So there the lift is an inverse image along a
product projection followed by a direct image along a closed immersion, and maps into an extension
from `V` are the maps of their lifts over `V`; the charts and the open off the bounded loops cover
the lattices.

## Main results

* `LanglandsSatake.exists_productChart`: the product charts.
* `LanglandsSatake.exists_opens_bijective_graphLift_map`: full faithfulness over small opens.
* `LanglandsSatake.bijective_graphLift_map_comp_unit`: the same for maps into extensions.
* `LanglandsSatake.bijective_graphLift_map`: full faithfulness.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)
open scoped TensorProduct

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

/-- A map is determined on the opens inside the image by its restriction along an open
immersion. -/
theorem app_eq_of_restrictDModules_map_eq {k : Type u} [Field k]
    {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) [IsOpenImmersion j.left]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)} {a b : A ⟶ B}
    (h : (restrictDModules j).map a = (restrictDModules j).map b) {O : Y.left.Opens}
    (hO : O ≤ j.left.opensRange) (s : A.val.obj (op O)) :
    a.val.app (op O) s = b.val.app (op O) s := by
  obtain ⟨O', rfl⟩ : ∃ O', j.left ''ᵁ O' = O :=
    ⟨j.left ⁻¹ᵁ O, by rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.2 hO]⟩
  exact congr(($h).val.app (op O') s)

/-- The restriction to a smaller open of a morphism into an open is a base change. -/
theorem isPullback_morphismRestrict_homOfLE {X Y : Scheme.{u}} {U V : Y.Opens} (hV : V ≤ U)
    (f : X ⟶ Y) (a : X ⟶ U.toScheme) (ha : a ≫ U.ι = f) :
    IsPullback (f ∣_ V) (f ⁻¹ᵁ V).ι (Y.homOfLE hV) a := by
  refine IsPullback.of_bot (h₃₁ := f) (v₂₁ := 𝟙 X) (v₂₂ := U.ι) ?_ ?_
    (IsPullback.of_vert_isIso_mono ⟨ha.trans (Category.id_comp f).symm⟩)
  · rw [Category.comp_id, Scheme.homOfLE_ι]
    exact isPullback_morphismRestrict f V
  · rw [← cancel_mono U.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, ha,
      morphismRestrict_ι]

/-- A closed subscheme of an open meets a smaller open in a closed subscheme of it. -/
theorem isClosedImmersion_morphismRestrict_comp_ι {X Y : Scheme.{u}} {U V : Y.Opens} (hV : V ≤ U)
    (i : X ⟶ U.toScheme) [IsClosedImmersion i] : IsClosedImmersion ((i ≫ U.ι) ∣_ V) := by
  rw [morphismRestrict_comp]
  have : IsIso (U.ι ∣_ V) := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (eq_top_iff.2 fun y _ => ⟨⟨⟨y.1, hV y.2⟩, y.2⟩,
      Subtype.ext (morphismRestrict_base_coe U.ι V _)⟩)
  have : IsClosedImmersion (i ∣_ (U.ι ⁻¹ᵁ V)) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (isPullback_morphismRestrict i (U.ι ⁻¹ᵁ V)).flip ‹_›
  exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ _).2 this

/-- If on a subcategory `L` restricted along `j'` is the restriction along an open immersion with
image `W` followed by `G₁ ⋙ G₂`, it inverts the unit of the extension from `W` and is bijective on
maps into extensions where `G₁` and `G₂` are. -/
theorem isIso_map_unit_and_bijective_map_of_natIso {k : Type u} [Field k]
    {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) [IsOpenImmersion j.left]
    {W : Y.left.Opens} (hW : j.left.opensRange = W) {V' Y' : Over (Spec (CommRingCat.of k))}
    (j' : V' ⟶ Y') [IsOpenImmersion j'.left] {C₂ : Type*} [Category C₂]
    {Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    {L : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y')}
    {T : SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤ C₂}
    {G₁ : SheafOfModules.{u} (differentialOperatorSheaf V) ⥤ C₂}
    {G₂ : C₂ ⥤ SheafOfModules.{u} (differentialOperatorSheaf V')}
    (α : Q.ι ⋙ L ⋙ restrictDModules j' ≅ Q.ι ⋙ T ⋙ G₂) (e : T ≅ restrictDModules j ⋙ G₁)
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hA : Q A) (hB : Q B)
    (hEB : Q ((extendFromOpen W (differentialOperatorSheaf Y)).obj B))
    (h₁ : Function.Bijective fun g : (restrictDModules j).obj A ⟶ (restrictDModules j).obj
      ((extendFromOpen W (differentialOperatorSheaf Y)).obj B) => G₁.map g)
    (h₂ : Function.Bijective fun g : G₁.obj ((restrictDModules j).obj A) ⟶ G₁.obj
      ((restrictDModules j).obj ((extendFromOpen W (differentialOperatorSheaf Y)).obj B)) =>
        G₂.map g) :
    IsIso ((restrictDModules j').map
        (L.map ((extendFromOpenUnit W (differentialOperatorSheaf Y)).app B))) ∧
      Function.Bijective fun h : A ⟶ (extendFromOpen W (differentialOperatorSheaf Y)).obj B =>
        (restrictDModules j').map (L.map h) := by
  subst hW
  let S := restrictDModules j
  let F := extendFromOpen j.left.opensRange (differentialOperatorSheaf Y)
  let η := extendFromOpenUnit j.left.opensRange (differentialOperatorSheaf Y)
  let β : Q.ι ⋙ L ⋙ restrictDModules j' ≅ Q.ι ⋙ S ⋙ G₁ ⋙ G₂ :=
    α ≪≫ Functor.isoWhiskerLeft Q.ι (Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _)
  have hconj : ∀ {X X' : SheafOfModules.{u} (differentialOperatorSheaf Y)} (hX : Q X) (hX' : Q X')
      (h : X ⟶ X'), (restrictDModules j').map (L.map h) =
      ((β.app ⟨X, hX⟩).homCongr (β.app ⟨X', hX'⟩)).symm (G₂.map (G₁.map (S.map h))) :=
    fun {X X'} hX hX' h =>
      ((Iso.eq_comp_inv (β.app ⟨X', hX'⟩)).2
        (β.hom.naturality (X := ⟨X, hX⟩) (Y := ⟨X', hX'⟩) (ObjectProperty.homMk h))).trans
        (Category.assoc _ _ _)
  refine ⟨?_, ?_⟩
  · have := isIso_restrictDModules_map_extendFromOpenUnit j B
    exact (NatIso.isIso_map_iff β (X := ⟨B, hB⟩) (Y := ⟨F.obj B, hEB⟩)
      (ObjectProperty.homMk (η.app B))).2
        (inferInstanceAs (IsIso (G₂.map (G₁.map (S.map (η.app B))))))
  · rw [show (fun h : A ⟶ F.obj B => (restrictDModules j').map (L.map h)) = _ from
      funext fun h => hconj hA hEB h]
    exact (Equiv.bijective _).comp ((h₂.comp h₁).comp (bijective_restrictDModules_map j A B))

/-- If `L` followed by the restriction to an open is bijective on maps, so is `L` followed by the
unit of the extension from the open. -/
private theorem bijective_map_comp_extendFromOpenUnit {k : Type u} [Field k]
    {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) [IsOpenImmersion j.left]
    {W : Y.left.Opens} (hW : j.left.opensRange = W) {C : Type*} [Category C]
    (L : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y)) {A E : C}
    (hbij : Function.Bijective fun h : A ⟶ E => (restrictDModules j).map (L.map h)) :
    Function.Bijective fun h : A ⟶ E =>
      L.map h ≫ (extendFromOpenUnit W (differentialOperatorSheaf Y)).app (L.obj E) := by
  subst hW
  have := isIso_restrictDModules_map_extendFromOpenUnit j (L.obj E)
  refine (Function.Bijective.of_comp_iff'
    (bijective_restrictDModules_map j (L.obj A) (L.obj E)) _).1 ?_
  rw [show (fun x => (restrictDModules j).map x) ∘ (fun h : A ⟶ E => L.map h ≫
      (extendFromOpenUnit j.left.opensRange (differentialOperatorSheaf _)).app (L.obj E)) =
    (fun x => x ≫ (restrictDModules j).map
      ((extendFromOpenUnit j.left.opensRange (differentialOperatorSheaf _)).app (L.obj E))) ∘
        fun h : A ⟶ E => (restrictDModules j).map (L.map h) from
    funext fun h => Functor.map_comp _ _ _]
  exact (asIso ((restrictDModules j).map ((extendFromOpenUnit j.left.opensRange
    (differentialOperatorSheaf _)).app (L.obj E)))).homToEquiv.bijective.comp hbij

/-- A functor that kills over `W` what vanishes there, and is fully faithful over small opens
covering the rest, is fully faithful on the modules vanishing on `W`. -/
theorem bijective_map_of_zero_or_local {k : Type u} [Field k]
    {X : Over (Spec (CommRingCat.of k))} {D : Type (u + 1)} [Category.{u} D]
    (L : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤ D)
    (Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X)))
    {B : X.left.Opens → Type (u + 1)} [∀ V, Category.{u} (B V)]
    [∀ V, HasZeroMorphisms (B V)] (res : ∀ V, D ⥤ B V)
    {W : X.left.Opens} (hQ : ∀ {F}, Q F → IsZeroOn F W)
    (hLzero : ∀ V ≤ W, ∀ F, IsZero ((res V).obj (L.obj F)))
    {ι : Type u} (U : ι → X.left.Opens) (hcov : ⨆ o : Option ι, o.elim W U = ⊤)
    (hmono : ∀ ⦃V V' : X.left.Opens⦄, V ≤ V' → ∀ ⦃A C : D⦄ (a b : A ⟶ C),
      (res V').map a = (res V').map b → (res V).map a = (res V).map b)
    (hjoint : ∀ ⦃F F'⦄, Q F → Q F' → ∀ a b : L.obj F ⟶ L.obj F',
      (∀ o : Option ι, (res (o.elim W U)).map a = (res (o.elim W U)).map b) → a = b)
    (hU : ∀ g, ∀ V ≤ U g, ∀ {F F' : SheafOfModules.{u} (differentialOperatorSheaf X)},
      Q F → Q F' →
      IsIso ((res V).map (L.map ((extendFromOpenUnit V (differentialOperatorSheaf X)).app F'))) ∧
        Function.Bijective fun h : F ⟶ (extendFromOpen V (differentialOperatorSheaf X)).obj F' =>
          (res V).map (L.map h))
    {A C : SheafOfModules.{u} (differentialOperatorSheaf X)} (hA : Q A) (hC : Q C) :
    Function.Bijective fun f : A ⟶ C => L.map f := by
  have hzero : ∀ {V}, V ≤ W → ∀ {F : SheafOfModules.{u} (differentialOperatorSheaf X)}, Q F →
      IsZero ((extendFromOpen V (differentialOperatorSheaf X)).obj F) := fun {V} hV {F} hF =>
    (IsZero.iff_id_eq_zero _).2 <| SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun O =>
      ModuleCat.hom_ext <| LinearMap.ext fun s => by
        have := hQ hF (V ⊓ O.unop) (inf_le_left.trans hV)
        exact Subsingleton.elim (α := dSections F (V ⊓ O.unop)) _ _
  have hsmall : ∀ {V} {F F' : SheafOfModules.{u} (differentialOperatorSheaf X)},
      V ≤ W ∨ (∃ g, V ≤ U g) → Q F → Q F' →
      IsIso ((res V).map (L.map ((extendFromOpenUnit V (differentialOperatorSheaf X)).app F'))) ∧
        Function.Bijective fun h : F ⟶ (extendFromOpen V (differentialOperatorSheaf X)).obj F' =>
          (res V).map (L.map h) := by
    rintro V F F' (hV | ⟨g, hV⟩) hF hF'
    · exact ⟨⟨0, (hLzero V hV _).eq_of_src _ _, (hLzero V hV _).eq_of_src _ _⟩,
        fun _ _ _ => (hzero hV hF').eq_of_tgt _ _,
        fun x => ⟨0, (hLzero V hV _).eq_of_tgt _ _⟩⟩
    · exact hU g V hV hF hF'
  have hmem : ∀ o : Option ι, o.elim W U ≤ W ∨ ∃ g, o.elim W U ≤ U g := fun o => match o with
    | none => Or.inl le_rfl
    | some g => Or.inr ⟨g, le_rfl⟩
  refine bijective_map_of_local L Q (B := B) res hcov hmono hjoint
    (fun o F hF => (hsmall (hmem o) hF hF).1) (fun o F F' hF hF' => (hsmall (hmem o) hF hF').2)
    (fun o o' F F' hF hF' => (hsmall ?_ hF hF').2.1) hA hC
  rcases hmem o with h | ⟨g, h⟩
  · exact Or.inl (inf_le_left.trans h)
  · exact Or.inr ⟨g, inf_le_left.trans h⟩

/-- Maps equal on restriction to an open round each point are equal. -/
theorem eq_of_forall_exists_restrictDModules_map_eq {k : Type u} [Field k]
    {Y : Over (Spec (CommRingCat.of k))}
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)} (a b : A ⟶ B)
    (e : ∀ y, ∃ (V : Over (Spec (CommRingCat.of k))) (j : V ⟶ Y) (_ : IsOpenImmersion j.left),
      y ∈ j.left.opensRange ∧ (restrictDModules j).map a = (restrictDModules j).map b) : a = b := by
  refine SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun O => ModuleCat.hom_ext <|
    LinearMap.ext fun s => dSections_ext_nhds (M := B) fun x hx => ?_
  obtain ⟨V, j, _, hxj, h⟩ := e x
  refine ⟨O.unop ⊓ j.left.opensRange, inf_le_left, ⟨hx, hxj⟩, ?_⟩
  refine (PresheafOfModules.naturality_apply a.val (homOfLE inf_le_left).op s).symm.trans ?_
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply b.val (homOfLE inf_le_left).op s)
  exact app_eq_of_restrictDModules_map_eq j h inf_le_right _

/-- Maps equal on restriction to an open are equal on restriction to a smaller one. -/
theorem restrictDModules_map_eq_of_le {k : Type u} [Field k]
    {V V' Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) [IsOpenImmersion j.left]
    (j' : V' ⟶ Y) [IsOpenImmersion j'.left] (h : j.left.opensRange ≤ j'.left.opensRange)
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y)} (a b : A ⟶ B)
    (e : (restrictDModules j').map a = (restrictDModules j').map b) :
    (restrictDModules j).map a = (restrictDModules j).map b :=
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun _ => ModuleCat.hom_ext <|
    LinearMap.ext fun s => app_eq_of_restrictDModules_map_eq j' e
      ((j.left.image_le_opensRange _).trans h) s

/-- A module vanishing on an open restricts to zero on any smaller one. -/
theorem isZero_restrictDModules_obj {k : Type u} [Field k]
    {V Y : Over (Spec (CommRingCat.of k))} (j : V ⟶ Y) [IsOpenImmersion j.left]
    {F : SheafOfModules.{u} (differentialOperatorSheaf Y)} {W : Y.left.Opens}
    (hF : IsZeroOn F W) (h : j.left.opensRange ≤ W) : IsZero ((restrictDModules j).obj F) :=
  (IsZero.iff_id_eq_zero _).2 <| SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun O =>
    ModuleCat.hom_ext <| LinearMap.ext fun s => by
      have := hF (j.left ''ᵁ O.unop) ((j.left.image_le_opensRange _).trans h)
      exact Subsingleton.elim (α := dSections F (j.left ''ᵁ O.unop)) _ _

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H Λ)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG P in
/-- **Over each open of a chart the slice is the product of the open with the jets.** -/
theorem exists_productChart {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ U : (ambientVariety ρ (M + N)).obj.left.Opens, ρ.loopClosedPoint (M + N) g ∈ U ∧
      ∀ V ≤ U, ∃ (Y : SmoothVariety k)
        (i : Y ⟶ restrictOpen (graphVariety ρ M (M + N))
          ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V))
        (p : Y ⟶ restrictOpen (ambientVariety ρ (M + N)) V)
        (r : Y.obj.left ⟶ Spec (CommRingCat.of (JetAlgebra k H (2 * M)))),
        IsClosedImmersion (toSchemeHom i) ∧
        p.hom ≫ (openInclusion (ambientVariety ρ (M + N)) V).hom =
          (i ≫ openInclusion (graphVariety ρ M (M + N))
            ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).hom ≫ graphLattice ρ M (M + N) ∧
        IsPullback p.hom.left r (restrictOpen (ambientVariety ρ (M + N)) V).obj.hom
          (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * M))))) ∧
        (∀ z : (restrictOpen (graphVariety ρ M (M + N))
            ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).obj.left,
          ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V).ι z ∈ loopGraphLocus ρ M N →
            z ∈ Set.range (toSchemeHom i)) ∧
        ∀ x, (i ≫ openInclusion (graphVariety ρ M (M + N))
              ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).hom.left x ∉ loopGraphLocus ρ M N →
          ((i ≫ openInclusion (graphVariety ρ M (M + N))
              ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).hom ≫ graphLattice ρ M (M + N)).left x ∉
            closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) := by
  obtain ⟨R, _, _, _, _, D, u, _, i, hu, -, hgu, hic, -, hi, hpq, hrange, hover⟩ :=
    exists_sliceChart hG P ρ M N hg
  refine ⟨u.opensRange, hgu, fun V hV => ?_⟩
  let S := R ⊗[k] JetAlgebra k H (2 * M)
  let Z := graphVariety ρ M (M + N)
  let q : Z ⟶ ambientVariety ρ (M + N) := ObjectProperty.homMk (graphLattice ρ M (M + N))
  let U' : Z.obj.left.Opens := (graphLattice ρ M (M + N)).left ⁻¹ᵁ u.opensRange
  let V' : Z.obj.left.Opens := (graphLattice ρ M (M + N)).left ⁻¹ᵁ V
  let f : parameterVariety k S ⟶ Z := i ≫ openInclusion Z U'
  let O := toSchemeHom f ⁻¹ᵁ V'
  let iV : restrictOpen (parameterVariety k S) O ⟶ restrictOpen Z V' := restrictHom f V' O le_rfl
  let p : restrictOpen (parameterVariety k S) O ⟶ restrictOpen (ambientVariety ρ (M + N)) V :=
    restrictHom (f ≫ q) V O le_rfl
  let a : Spec (CommRingCat.of S) ⟶ u.opensRange :=
    Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u.isoOpensRange.hom
  let r : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (JetAlgebra k H (2 * M))) :=
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : JetAlgebra k H (2 * M) →ₐ[k] S).toRingHom)
  have ha : a ≫ u.opensRange.ι = toSchemeHom (f ≫ q) :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Scheme.Hom.isoOpensRange_hom_ι u))).trans
      (hpq.symm.trans (congrArg (· ≫ (graphLattice ρ M (M + N)).left) hi.symm))
  have hUpb : IsPullback a r (u.opensRange.ι ≫ (ρ.latticeAmbient (M + N) k).hom)
      (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * M))))) := by
    refine (isPullback_SpecMap_of_isPushout _ _ _ _
        (CommRingCat.isPushout_tensorProduct k R (JetAlgebra k H (2 * M)))).of_iso (Iso.refl _)
      u.isoOpensRange (Iso.refl _) (Iso.refl _) (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
      ((Category.comp_id _).trans (Category.id_comp _).symm)
    rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι, hu]
    exact Category.comp_id _
  have hVU : IsPullback (toSchemeHom p) O.ι ((ρ.latticeAmbient (M + N) k).left.homOfLE hV) a := by
    rw [show toSchemeHom p = toSchemeHom (f ≫ q) ∣_ V from
      Scheme.Hom.resLE_eq_morphismRestrict _]
    exact isPullback_morphismRestrict_homOfLE hV (toSchemeHom (f ≫ q)) a ha
  refine ⟨_, iV, p, O.ι ≫ r, ?_, ?_, ?_, fun z hz => ?_, fun x hx h => ?_⟩
  · change IsClosedImmersion ((toSchemeHom f).resLE V' (toSchemeHom f ⁻¹ᵁ V') le_rfl)
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact @isClosedImmersion_morphismRestrict_comp_ι _ _ U' V' (fun y hy => hV hy)
      (toSchemeHom i) hic
  · exact congrArg InducedCategory.Hom.hom
      ((restrictHom_comp (f ≫ q) V O le_rfl).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ q) (restrictHom_comp f V' O le_rfl).symm)))
  · have h := hVU.paste_vert hUpb
    exact (congrArg (fun φ => IsPullback (toSchemeHom p) (O.ι ≫ r) φ
      (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * M))))))
        (Scheme.homOfLE_ι_assoc _ hV _)).mp h
  · obtain ⟨x, hx⟩ := hrange ⟨z.1, hV z.2⟩ hz
    have hxO : x ∈ O := by
      change U'.ι (toSchemeHom i x) ∈ V'
      rw [hx]
      exact z.2
    refine ⟨⟨x, hxO⟩, V'.ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun φ : O.toScheme ⟶ Z.obj.left => φ ⟨x, hxO⟩)
      (Scheme.Hom.resLE_comp_ι (toSchemeHom f) (U := V') (le_refl O))).trans (congrArg U'.ι hx)
  · have hval : (iV ≫ openInclusion Z V').hom.left x = U'.ι (toSchemeHom i x.1) :=
      congrArg (fun φ : O.toScheme ⟶ Z.obj.left => φ x)
        (Scheme.Hom.resLE_comp_ι (toSchemeHom f) (U := V') (le_refl O))
    change (graphLattice ρ M (M + N)).left ((iV ≫ openInclusion Z V').hom.left x) ∈ _ at h
    rw [hval] at h hx
    exact hx (hover x.1 h)

include hG P in
/-- **Over small opens the lift is fully faithful**: round the point of a bounded loop there is
an open such that, over every open `V` inside it, the lift inverts the unit of the extension from
`V` and maps into it are the maps of the lifts. -/
theorem exists_opens_bijective_graphLift_map
    (hZ : smoothSeparated k (graphAmbient ρ M (M + N))) {g : LoopGroup k H k}
    (hg : ρ.IsBounded N g) :
    ∃ U : (ρ.latticeAmbient (M + N) k).left.Opens, ρ.loopClosedPoint (M + N) g ∈ U ∧
      ∀ V ≤ U, ∀ {A B : SheafOfModules.{u} (differentialOperatorSheaf
          (ρ.latticeAmbient (M + N) k))},
        (IsHolonomicDModule A ∧ IsZeroOn A
          ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
            isClosed_closure.isOpen_compl⟩) →
        (IsHolonomicDModule B ∧ IsZeroOn B
          ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
            isClosed_closure.isOpen_compl⟩) →
        IsIso ((restrictDModules (Y := graphAmbient ρ M (M + N)) (openInclusion
            ⟨graphAmbient ρ M (M + N), hZ⟩ ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).hom).map
          ((graphLift ρ M (M + N)).map
            ((extendFromOpenUnit V (differentialOperatorSheaf _)).app B))) ∧
        Function.Bijective fun h : A ⟶ (extendFromOpen V (differentialOperatorSheaf _)).obj B =>
          (restrictDModules (Y := graphAmbient ρ M (M + N)) (openInclusion
            ⟨graphAmbient ρ M (M + N), hZ⟩ ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).hom).map
            ((graphLift ρ M (M + N)).map h) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨U, hgU, hchart⟩ := exists_productChart hG P ρ (M := M) hg
  refine ⟨U, hgU, fun V hV A B hA hB => ?_⟩
  obtain ⟨Y, i, p, r, hic, hp, hpb, hrange, hover⟩ := hchart V hV
  have := Y.property.1
  have := (restrictOpen (ambientVariety ρ (M + N)) V).property.1
  have := (restrictOpen ⟨graphAmbient ρ M (M + N), hZ⟩
    ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).property.1
  have : IsClosedImmersion i.hom.left := hic
  let W : (ρ.latticeAmbient (M + N) k).left.Opens :=
    ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  have : QuasiCompact V.ι :=
    have : IsLocallyNoetherian (ρ.latticeAmbient (M + N) k).left :=
      LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient (M + N) k).hom
    inferInstance
  have hEB : IsHolonomicDModule ((extendFromOpen V (differentialOperatorSheaf _)).obj B) ∧
      IsZeroOn ((extendFromOpen V (differentialOperatorSheaf _)).obj B) W :=
    ⟨isHolonomicDModule_extendFromOpen V hB.1, fun O hO => hB.2 _ (inf_le_right.trans hO)⟩
  -- the slice is smooth over `V`, with fibres the jets
  let d := jetsDimension k H (2 * M)
  let J := JetAlgebra k H (2 * M)
  have hjets : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k J))) :=
    smoothOfRelativeDimension_jets hG (2 * M)
  have := smoothOfRelativeDimension_isStableUnderBaseChange.{u} (n := d)
  have hpd : SmoothOfRelativeDimension d p.hom.left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hpb.flip hjets
  have : Algebra.Smooth k J :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})
      (φ := CommRingCat.ofHom (algebraMap k J))).1 (SmoothOfRelativeDimension.smooth d _))
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have : IsDomain J := JetAlgebra.isDomain_of_smooth k H (2 * M)
  let ε : J →ₐ[k] k := ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * M)
  have hd : SmoothOfRelativeDimension d
      ((i ≫ openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).hom ≫
        graphLattice ρ M (M + N)).left := by
    refine (congrArg (fun φ => SmoothOfRelativeDimension d φ.left) hp).mp ?_
    exact smoothOfRelativeDimension_comp (n := d) (m := 0) (hf := hpd)
      (hg := inferInstanceAs (SmoothOfRelativeDimension 0 V.ι)) p.hom.left V.ι
  -- the local form
  let i' : Y ⟶ restrictOpen ⟨graphAmbient ρ M (M + N), hZ⟩
    ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V) := i
  have : IsClosedImmersion (toSchemeHom i') := hic
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * M))
      ((i' ≫ openInclusion ⟨graphAmbient ρ M (M + N), hZ⟩
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).hom ≫
        graphLattice ρ M (M + N)).left := hd
  obtain ⟨α⟩ := nonempty_restrict_graphLift_natIso hG P ρ (Q := fun F => IsHolonomicDModule F ∧
    IsZeroOn F W) (fun _ h => h) hZ
    ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V :
      (⟨graphAmbient ρ M (M + N), hZ⟩ : SmoothVariety k).obj.left.Opens) i'
    hrange hover
  exact isIso_map_unit_and_bijective_map_of_natIso (Y := ρ.latticeAmbient (M + N) k)
    (openInclusion (ambientVariety ρ (M + N)) V).hom V.opensRange_ι
    _ (L := graphLift ρ M (M + N)) (G₁ := (transferBimodule p.hom).sheafTensorOnSheaves)
    (G₂ := pushforwardDModule i'.hom) α
    (transferPullbackCongr hp.symm ≪≫ (transferPullbackCompIso p.hom
      (openInclusion (ambientVariety ρ (M + N)) V).hom).symm ≪≫
      Functor.isoWhiskerRight (sheafTensorTransferIso _) _)
    hA hB hEB
    (bijective_map_transferPullback p.hom d ε r hpb _
      (isQuasicoherentDModule_restrictDModules _ hEB.1.1.1))
    (bijective_map_pushforwardDModule i'.hom _ _)

include hG P in
/-- **Maps into an extension from a small open are the maps of the lifts into its extension.** -/
theorem bijective_graphLift_map_comp_unit {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ U : (ρ.latticeAmbient (M + N) k).left.Opens, ρ.loopClosedPoint (M + N) g ∈ U ∧
      ∀ V ≤ U, ∀ {A B : SheafOfModules.{u} (differentialOperatorSheaf
          (ρ.latticeAmbient (M + N) k))},
        (IsHolonomicDModule A ∧ IsZeroOn A
          ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
            isClosed_closure.isOpen_compl⟩) →
        (IsHolonomicDModule B ∧ IsZeroOn B
          ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
            isClosed_closure.isOpen_compl⟩) →
        Function.Bijective fun h : A ⟶ (extendFromOpen V (differentialOperatorSheaf _)).obj B =>
          (graphLift ρ M (M + N)).map h ≫
            (extendFromOpenUnit ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)
              (differentialOperatorSheaf _)).app _ := by
  obtain ⟨U, hgU, hloc⟩ := exists_opens_bijective_graphLift_map hG P ρ
    (graphVariety ρ M (M + N)).property hg
  refine ⟨U, hgU, fun V hV A B hA hB => ?_⟩
  exact bijective_map_comp_extendFromOpenUnit _ (Scheme.Opens.opensRange_ι _)
    (graphLift ρ M (M + N)) (hloc V hV hA hB).2

include hG P in
/-- **The lift to graphs is fully faithful on the holonomic modules of level `N`.** -/
theorem bijective_graphLift_map
    {A B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (hA : IsHolonomicDModule A ∧ IsZeroOn A
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩)
    (hB : IsHolonomicDModule B ∧ IsZeroOn B
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩) :
    Function.Bijective fun f : A ⟶ B => (graphLift ρ M (M + N)).map f := by
  let W : (ρ.latticeAmbient (M + N) k).left.Opens :=
    ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  have hloc := fun g : {g : LoopGroup k H k // ρ.IsBounded N g} =>
    exists_opens_bijective_graphLift_map hG P ρ (graphVariety ρ M (M + N)).property g.2
  choose U hgU hU using hloc
  have hcov : ⨆ o : Option {g : LoopGroup k H k // ρ.IsBounded N g}, o.elim W U = ⊤ :=
    eq_top_iff.2 fun x _ => by
      by_cases hx : x ∈ W
      · exact Opens.mem_iSup.2 ⟨none, hx⟩
      · exact (Opens.mem_iSup.1 (closure_boundedPoints_subset hG P ρ (S := ⨆ g, U g)
          (fun g hg => Opens.mem_iSup.2 ⟨⟨g, hg⟩, hgU ⟨g, hg⟩⟩) (not_not.1 hx))).elim
            fun g hg => Opens.mem_iSup.2 ⟨some g, hg⟩
  have hr := fun V : (ρ.latticeAmbient (M + N) k).left.Opens =>
    Scheme.Opens.opensRange_ι ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)
  refine bijective_map_of_zero_or_local (graphLift ρ M (M + N))
    (fun F => IsHolonomicDModule F ∧ IsZeroOn F W)
    (B := fun V => SheafOfModules.{u} (differentialOperatorSheaf
      (restrictOpen ⟨graphAmbient ρ M (M + N), (graphVariety ρ M (M + N)).property⟩
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).obj))
    (fun V => restrictDModules (Y := graphAmbient ρ M (M + N)) (openInclusion
      ⟨graphAmbient ρ M (M + N), (graphVariety ρ M (M + N)).property⟩
        ((graphLattice ρ M (M + N)).left ⁻¹ᵁ V)).hom)
    (fun h => h.2) (fun V hV F => isZero_restrictDModules_obj _
      (isZeroOn_graphLift_compl (M := M) (N := N) ρ F) ((hr V).le.trans fun _ hx => hV hx))
    U hcov
    (fun V V' h A C a b e => restrictDModules_map_eq_of_le _ _
      ((hr V).le.trans ((fun _ hx => h hx : _ ≤ _).trans (hr V').ge)) a b e)
    (fun F F' _ _ a b e => ?_) hU hA hB
  refine eq_of_forall_exists_restrictDModules_map_eq a b fun y => ?_
  obtain ⟨o, ho⟩ := Opens.mem_iSup.1
    (hcov.ge (Set.mem_univ ((graphLattice ρ M (M + N)).left y)))
  exact ⟨_, _, _, (hr _).ge ho, e o⟩

end LanglandsSatake

end
