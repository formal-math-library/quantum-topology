import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FamilyOperations
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CocontinuousPrecomposition
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonAction
import Canon.Lemmas.InfinityCat.Operators.DualPairAdjunction
import Canon.Lemmas.InfinityCat.Proofs.EquivalenceOnFreeObjects
import Canon.Lemmas.InfinityCat.Proofs.FullFunctorColimits
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SectionKan.PointSections
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful

/-!
# Restriction of functors is fully faithful out of free functors

Let `P : D ⟶ T` be a map of quasicategories and `F ⊣ G` an adjunction between `D'` and `D`, such
that functors on `D'` in a given class are determined by their restriction along `σ : B ⟶ D'`
and the composite `σ ≫ F ≫ P` has a right adjoint `K`.  The functors `G ≫ z` are then free on
their restrictions to `B`, and so are the functors `K ≫ σ ≫ z` out of `T`; restriction along `P`
matches the two when the map between them, given at each object of `D` by a zigzag through `D'`
and the counit, is invertible.  For a bar construction, `P` an exterior product and `D'` the bar
construction of the regular module, this recognises relative tensor products.

See more: Ben-Zvi–Francis–Nadler, proof of Theorem 4.7.

## Main results

* `InfinityCat.isHomotopyEquivalence_mapSpaceMap_precomp`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

variable {B D' D T E : SSet.QCat.{u}}

/-- An edge between vertices of the maps is a homotopy between their maps, with the values of
the edge as components. -/
theorem exists_homotopy_of_funEdge {X : SSet.{u}} {g g' : (funQCat X E).obj _⦋0⦌}
    (w : Edge g g') :
    ∃ h : X ⊗ Δ[1] ⟶ E.obj, ι₀ ≫ h = (homVertexEquiv X E.obj).symm g ∧
      ι₁ ≫ h = (homVertexEquiv X E.obj).symm g' ∧
      ∀ v, yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h) = (evalVertex E.obj v).app _ w.edge := by
  let W : Δ[1] ⟶ (ihom X).obj E.obj := SSet.yonedaEquiv.symm w.edge
  refine ⟨X ◁ W ≫ (ihom.ev X).app E.obj, ?_, ?_, fun v => ?_⟩
  · refine Eq.trans ?_ (homVertexEquiv_symm_eq_lift_ev (T := E.obj) g).symm
    refine (lift_whiskerLeft_assoc _ _ _ _).trans ?_
    rw [SSet.const_comp]
    exact congrArg (fun a => lift (𝟙 X) (SSet.const a) ≫ _)
      ((yonedaEquiv_symm_app_zero _).trans w.src_eq)
  · refine Eq.trans ?_ (homVertexEquiv_symm_eq_lift_ev (T := E.obj) g').symm
    refine (lift_whiskerLeft_assoc _ _ _ _).trans ?_
    rw [SSet.const_comp]
    exact congrArg (fun a => lift (𝟙 X) (SSet.const a) ≫ _)
      ((yonedaEquiv_symm_app_one _).trans w.tgt_eq)
  · refine (congrArg SSet.yonedaEquiv ?_).trans ((SSet.yonedaEquiv_comp W
      (evalVertex E.obj v)).trans
      (congrArg ((evalVertex E.obj v).app _) (Equiv.apply_symm_apply _ _)))
    rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc,
      Category.id_comp]

/-- The value at `d` of a transformation of restrictions, at the map of `g`, is the value of `g`
at the component at `d`. -/
theorem evalVertex_app_precompTransformation {X Y : SSet.{u}} (h : X ⊗ Δ[1] ⟶ Y) (g : Y ⟶ E.obj)
    {w : ((ihom Y).obj E.obj) _⦋0⦌} (hw : w = homVertexEquiv Y E.obj g) (d : X _⦋0⦌) :
    (evalVertex E.obj d).app _
        (SSet.yonedaEquiv (lift (SSet.const w) (𝟙 Δ[1]) ≫ precompTransformation E.obj h)) =
      g.app _ (SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ h)) := by
  subst hw
  exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    ((Category.assoc _ _ _).trans
      (Monadicity.lift_const_precompTransformation_evalVertex h g d))).trans
        ((congrArg SSet.yonedaEquiv (Category.assoc _ h g).symm).trans
          (SSet.yonedaEquiv_comp _ g)))

/-- A transformation between functors that invert an edge `c : v ⟶ v'` has an invertible value at
`v` when it has one at `v'`. -/
theorem isIso_evalVertex_of_edge {X : SSet.QCat.{u}} {g g' : (funQCat X.obj E).obj _⦋0⦌}
    (w : Edge g g') {v v' : X.obj _⦋0⦌} (c : Edge v v')
    (hg : IsInvertibleEdge (c.map ((homVertexEquiv X.obj E.obj).symm g)))
    (hg' : IsInvertibleEdge (c.map ((homVertexEquiv X.obj E.obj).symm g')))
    (hw : IsIso (HomotopyCategory.homMk (w.map (evalVertex E.obj v')).toTruncated)) :
    IsIso (HomotopyCategory.homMk (w.map (evalVertex E.obj v)).toTruncated) := by
  have := E.property
  obtain ⟨h, h₀, h₁, hval⟩ := exists_homotopy_of_funEdge w
  let e (x : X.obj _⦋0⦌) := TwoCells.componentEdge
    (f := (ObjectProperty.homMk ((homVertexEquiv X.obj E.obj).symm g) : X ⟶ E))
    (g := ObjectProperty.homMk ((homVertexEquiv X.obj E.obj).symm g')) h h₀ h₁ x
  have he (x : X.obj _⦋0⦌) : (e x).edge = (w.map (evalVertex E.obj x)).edge := hval x
  have h' : IsIso (HomotopyCategory.homMk (e v').toTruncated) := by
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_of_edge_eq (he v').symm
        ((isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 hw))))
  refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
    (isInvertibleEdge_of_edge_eq (he v)
      ((isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 ?_))))
  have hc := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hg)
  have hc' := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hg')
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (HomotopyCategory.homMk (e v).toTruncated) _ hc'
    (Eq.mp (congrArg IsIso (HoCat.component_natural
      (f := (ObjectProperty.homMk ((homVertexEquiv X.obj E.obj).symm g) : X ⟶ E))
      (g := ObjectProperty.homMk ((homVertexEquiv X.obj E.obj).symm g')) h h₀ h₁ c))
      (@IsIso.comp_isIso _ _ _ _ _ _ _ hc h'))

/-- Restriction along a composite is the composite of restrictions. -/
theorem funQCatPre_comp {X Y Z : SSet.QCat.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) :
    funQCatPre E (a ≫ b) = funQCatPre E b ≫ funQCatPre E a :=
  ObjectProperty.hom_ext _ (congrArg (fun t => t.app E.obj) (MonoidalClosed.pre_map a.hom b.hom))

/-- **Full faithfulness out of free objects of functor categories.**  Let `F ⊣ G` between `D'`
and `D`, restricting to sets of functors into `E`, let restriction along `σ : B ⟶ D'` be fully
faithful on these, and let `P : D ⟶ T` have the right adjoint `K` of `σ ≫ F ≫ P`.  If every
object `v` of a set `S`, to which every object of `D` has an edge inverted by the functors in the
set, has edges `x ⟶ σ b` and `x ⟶ G v` inverted by the functors in the set, and the transpose of
the map `F (σ b) ⟶ v` they give is invertible, then restriction along `P` is fully faithful out of
the composites of `K` with restricted functors, and carries them to functors of the form `G ≫ z`
up to equivalence. -/
theorem isHomotopyEquivalence_mapSpaceMap_precomp {σ : B ⟶ D'} {F : D' ⟶ D} {G : D ⟶ D'}
    (adj : Adjunction F G) {P : D ⟶ T} {K : T ⟶ B} (adjK : Adjunction (σ ≫ F ≫ P) K)
    {SB : Set ((funQCat B.obj E).obj _⦋0⦌)} {SD' : Set ((funQCat D'.obj E).obj _⦋0⦌)}
    {SD : Set ((funQCat D.obj E).obj _⦋0⦌)} {ST : Set ((funQCat T.obj E).obj _⦋0⦌)}
    (hσ : ∀ g ∈ SD', (funQCatPre E σ).hom.app _ g ∈ SB)
    (hF : ∀ g ∈ SD, (funQCatPre E F).hom.app _ g ∈ SD')
    (hG : ∀ g ∈ SD', (funQCatPre E G).hom.app _ g ∈ SD)
    (hP : ∀ g ∈ ST, (funQCatPre E P).hom.app _ g ∈ SD)
    (hK : ∀ g ∈ SB, (funQCatPre E K).hom.app _ g ∈ ST)
    (hff : IsFullyFaithful (fullQCatMap (funQCatPre E σ) hσ).hom)
    {S : Set (D.obj _⦋0⦌)} (hS : ∀ v, ∃ v' ∈ S, ∃ c : Edge v v', ∀ g ∈ SD,
      IsInvertibleEdge (c.map ((homVertexEquiv D.obj E.obj).symm g)))
    (hzig : ∀ v ∈ S, ∃ (b : B.obj _⦋0⦌) (x : D'.obj _⦋0⦌) (e₀ : Edge x (σ.hom.app _ b))
      (e₁ : Edge x (G.hom.app _ v)) (θ : Edge ((σ ≫ F ≫ P).hom.app _ b) (P.hom.app _ v)),
      (∀ g ∈ SD', IsInvertibleEdge (e₀.map ((homVertexEquiv D'.obj E.obj).symm g)) ∧
        IsInvertibleEdge (e₁.map ((homVertexEquiv D'.obj E.obj).symm g))) ∧
      HomotopyCategory.homMk (e₁.map (F.hom ≫ P.hom)).toTruncated ≫
          HomotopyCategory.homMk ((TwoCells.componentEdge (f := G ≫ F) (g := 𝟙 D) adj.counit
            adj.ι₀_counit adj.ι₁_counit v).map P.hom).toTruncated =
        HomotopyCategory.homMk (e₀.map (F.hom ≫ P.hom)).toTruncated ≫
          HomotopyCategory.homMk θ.toTruncated ∧
      IsIso (HoCat.component (f := 𝟙 B) (g := (σ ≫ F ≫ P) ≫ K) adjK.unit adjK.ι₀_unit
          adjK.ι₁_unit b ≫ HomotopyCategory.homMk (θ.map K.hom).toTruncated))
    (z : (fullQCat (funQCat D'.obj E) SD').obj _⦋0⦌) :
    (∃ t : Edge ((fullQCatMap (funQCatPre E G) hG).hom.app _ z)
        ((fullQCatMap (funQCatPre E P) hP).hom.app _ ((fullQCatMap (funQCatPre E K) hK).hom.app _
          ((fullQCatMap (funQCatPre E σ) hσ).hom.app _ z))), IsInvertibleEdge t) ∧
    ∀ y, InfinityFoundations.IsHomotopyEquivalence
      (mapSpaceMap (fullQCatMap (funQCatPre E P) hP).hom
        ((fullQCatMap (funQCatPre E K) hK).hom.app _
          ((fullQCatMap (funQCatPre E σ) hσ).hom.app _ z)) y) := by
  have hcomp : funQCatPre E (σ ≫ F ≫ P) =
      (funQCatPre E P ≫ funQCatPre E F) ≫ funQCatPre E σ :=
    (funQCatPre_comp σ (F ≫ P)).trans (congrArg (· ≫ funQCatPre E σ) (funQCatPre_comp F P))
  have hPn : ∀ g ∈ ST, (funQCatPre E (σ ≫ F ≫ P)).hom.app _ g ∈ SB := fun g hg => by
    have := hσ _ (hF _ (hP g hg))
    exact (congrArg (fun k : funQCat T.obj E ⟶ funQCat B.obj E => k.hom.app _ g ∈ SB) hcomp).mpr
      this
  let R := fullQCatMap (funQCatPre E P) hP
  let q := fullQCatMap (funQCatPre E F) hF
  let fG := fullQCatMap (funQCatPre E G) hG
  let e := fullQCatMap (funQCatPre E σ) hσ
  let fK := fullQCatMap (funQCatPre E K) hK
  let z₀ := e.hom.app _ z
  let a := fK.hom.app _ z₀
  let aG : Adjunction fG q := (adj.precompFunctors E).restrict hG hF
  let aK : Adjunction fK (fullQCatMap (funQCatPre E (σ ≫ F ≫ P)) hPn) :=
    (adjK.precompFunctors E).restrict hK hPn
  have := (fullQCat (funQCat D'.obj E) SD').property
  have := (fullQCat (funQCat D.obj E) SD).property
  have := (fullQCat (funQCat B.obj E) SB).property
  have := (fullQCat (funQCat T.obj E) ST).property
  have := E.property
  have hsq : (R ≫ q) ≫ e = fullQCatMap (funQCatPre E (σ ≫ F ≫ P)) hPn := by
    refine ObjectProperty.hom_ext _ ((cancel_mono (fullSubcomplex _ SB).ι).1 ?_)
    change (((fullQCatMap (funQCatPre E P) hP).hom ≫ (fullQCatMap (funQCatPre E F) hF).hom) ≫
      (fullQCatMap (funQCatPre E σ) hσ).hom) ≫ (fullSubcomplex _ SB).ι =
        (fullQCatMap (funQCatPre E (σ ≫ F ≫ P)) hPn).hom ≫ (fullSubcomplex _ SB).ι
    refine Eq.trans ?_ ((fullQCatMap_ι _ hPn).trans (congrArg (_ ≫ ·) (congrArg
      (fun k : funQCat T.obj E ⟶ funQCat B.obj E => k.hom) hcomp))).symm
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fullQCatMap_ι _ hσ)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (fullQCatMap_ι _ hF)))).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (fullQCatMap_ι _ hP))))).trans ?_
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  obtain ⟨-, -, hu⟩ := aG.isUnitTransformation
  obtain ⟨η, hη, hηu⟩ := hu z
  obtain ⟨-, -, hu'⟩ := aK.isUnitTransformation
  obtain ⟨η₀, hη₀, hη₀u⟩ := hu' z₀
  have hend : (fullQCatMap (funQCatPre E (σ ≫ F ≫ P)) hPn).hom.app _ a =
      e.hom.app _ ((R ≫ q).hom.app _ a) := (congrArg (fun k => k.hom.app _ a) hsq).symm
  let u₀ : Edge z₀ (e.hom.app _ ((R ≫ q).hom.app _ a)) := η₀.ofEq rfl hend
  obtain ⟨η', hη'⟩ :=
    exists_edge_homMk_map_eq e.hom (isFullyFaithful_iff.1 hff z ((R ≫ q).hom.app _ a)) u₀
  have hη'u : IsUniversalArrow (d := a) (R.hom ≫ q.hom) η' := by
    refine IsUniversalArrow.of_map_fullyFaithful hff ?_
    have hu₀ : IsUniversalArrow (c := z₀) (d := a) ((R.hom ≫ q.hom) ≫ e.hom) u₀ :=
      hη₀u.of_eq (congrArg (fun k => k.hom) hsq) rfl rfl
    have : IsIso (HomotopyCategory.homMk (Edge.id a).toTruncated) := by
      exact (HomotopyCategory.homMk_id _).symm ▸ inferInstanceAs (IsIso (𝟙 _))
    refine hu₀.of_homMk_eq (Edge.id a) ?_
    rw [Edge.map_id]
    exact ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans
      hη'.symm
  -- the transpose
  let adjH := aG.homotopyCategoryAdjunction
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq ((HoCat.functor fG).map
      (HomotopyCategory.homMk η'.toTruncated) ≫ adjH.counit.app
        (HomotopyCategory.mk (R.hom.app _ a)))
  suffices hinvt : IsInvertibleEdge t by
    refine ⟨⟨t, hinvt⟩, fun y => isHomotopyEquivalence_mapSpaceMap_of_universalArrows (q := q.hom)
      hηu hη'u (t := t) hinvt ?_ y⟩
    have h₀ : HomotopyCategory.homMk η.toTruncated = adjH.unit.app (HomotopyCategory.mk z) :=
      congrArg (fun e => HomotopyCategory.homMk e) (Truncated.Edge.ext hη)
    rw [h₀]
    refine (congrArg (_ ≫ ·) (congrArg (HoCat.functor q).map ht)).trans ?_
    refine (adjH.homEquiv_unit _ _ _).symm.trans ?_
    exact (congrArg (adjH.homEquiv _ _) (adjH.homEquiv_counit _ _ _).symm).trans
      ((adjH.homEquiv _ _).apply_symm_apply _)
  suffices hkey : ∀ v ∈ S, IsIso (HomotopyCategory.homMk
      (t.map ((fullSubcomplex _ SD).ι ≫ evalVertex E.obj v)).toTruncated) by
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' t.edge) rfl
      (isInvertibleEdge_fullSubcomplex_of_evalAt t.edge fun v => ?_)
    obtain ⟨v', hv', c, hc⟩ := hS v
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).2
      (isIso_evalVertex_of_edge (X := D) (t.map (fullSubcomplex _ SD).ι) c
        (hc _ ((vertex_mem_fullSubcomplex_iff _).1 (Subtype.prop _)))
        (hc _ ((vertex_mem_fullSubcomplex_iff _).1 (Subtype.prop _))) (hkey v' hv'))
  · intro v hv
    obtain ⟨b, x, e₀, e₁, θ, hinv, hθ, hiso⟩ := hzig v hv
    let Z : D'.obj ⟶ E.obj := (homVertexEquiv D'.obj E.obj).symm z.1
    let Z₀ : B.obj ⟶ E.obj := σ.hom ≫ Z
    let Φ : D.obj ⟶ E.obj := P.hom ≫ K.hom ≫ Z₀
    have hz₀ : z₀.1 = homVertexEquiv B.obj E.obj Z₀ :=
      congrArg ((funQCatPre E σ).hom.app _) ((homVertexEquiv D'.obj E.obj).apply_symm_apply
        z.1).symm
    have hRa : (R.hom.app _ a).1 = homVertexEquiv D.obj E.obj Φ :=
      congrArg (fun w => (funQCatPre E P).hom.app _ ((funQCatPre E K).hom.app _ w)) hz₀
    obtain ⟨h, h₀, h₁, hval⟩ := exists_homotopy_of_funEdge (X := D'.obj) (E := E)
      (η'.map (fullSubcomplex _ SD').ι)
    replace h₁ : ι₁ ≫ h = F.hom ≫ Φ := h₁.trans ((Equiv.symm_apply_eq _).2
      (congrArg ((funQCatPre E F).hom.app _) hRa))
    let c (w : D'.obj _⦋0⦌) : Edge (Z.app _ w) ((F.hom ≫ Φ).app _ w) :=
      TwoCells.componentEdge (f := (ObjectProperty.homMk Z : D' ⟶ E))
        (g := ObjectProperty.homMk (F.hom ≫ Φ)) h h₀ h₁ w
    let κ := TwoCells.componentEdge (f := G ≫ F) (g := 𝟙 D) adj.counit adj.ι₀_counit
      adj.ι₁_counit v
    let ν := TwoCells.componentEdge (f := 𝟙 B) (g := (σ ≫ F ≫ P) ≫ K) adjK.unit adjK.ι₀_unit
      adjK.ι₁_unit b
    let evb : (fullSubcomplex _ SB : SSet.{u}) ⟶ E.obj :=
      (fullSubcomplex _ SB).ι ≫ evalVertex E.obj b
    let evv : (fullSubcomplex _ SD : SSet.{u}) ⟶ E.obj :=
      (fullSubcomplex _ SD).ι ≫ evalVertex E.obj v
    have hν : HomotopyCategory.homMk (c (σ.hom.app _ b)).toTruncated =
        HomotopyCategory.homMk (ν.map Z₀).toTruncated := by
      refine Operators.homMk_eq_of_edge_eq (e := (η'.map e.hom).map evb) (f := u₀.map evb) ?_ ?_
        (congrArg (mapHomotopyCategory ((truncation 2).map evb)).map hη')
      · refine Eq.trans ?_ (hval _).symm
        exact congrArg (fun k : (ihom D'.obj).obj E.obj ⟶ E.obj => k.app _ η'.edge.1)
          (SectionKan.pre_evalVertex σ.hom b)
      · have hu : η₀.edge.1 = SSet.yonedaEquiv (lift (SSet.const z₀.1) (𝟙 Δ[1]) ≫
            precompTransformation E.obj adjK.unit) := by
          rw [hη₀]
          rfl
        exact ((congrArg ((evalVertex E.obj b).app _) hu).trans
          (evalVertex_app_precompTransformation adjK.unit Z₀ hz₀ b))
    have : IsIso (HomotopyCategory.homMk (c (G.hom.app _ v)).toTruncated ≫
        HomotopyCategory.homMk (κ.map Φ).toTruncated) := by
      have nat : ∀ {w w' : D'.obj _⦋0⦌} (d : Edge w w'),
          HomotopyCategory.homMk (d.map Z).toTruncated ≫
              HomotopyCategory.homMk (c w').toTruncated =
            HomotopyCategory.homMk (c w).toTruncated ≫
              HomotopyCategory.homMk (d.map (F.hom ≫ Φ)).toTruncated := fun d =>
        HoCat.component_natural (f := (ObjectProperty.homMk Z : D' ⟶ E))
          (g := ObjectProperty.homMk (F.hom ≫ Φ)) h h₀ h₁ d
      let Ψ := mapHomotopyCategory ((truncation 2).map (K.hom ≫ Z₀))
      have hθ' : HomotopyCategory.homMk (e₁.map (F.hom ≫ Φ)).toTruncated ≫
          HomotopyCategory.homMk (κ.map Φ).toTruncated =
        HomotopyCategory.homMk (e₀.map (F.hom ≫ Φ)).toTruncated ≫
          HomotopyCategory.homMk ((θ.map K.hom).map Z₀).toTruncated :=
        (Ψ.map_comp _ _).symm.trans ((congrArg Ψ.map hθ).trans (Ψ.map_comp _ _))
      have hKν : IsIso (HomotopyCategory.homMk (ν.map Z₀).toTruncated ≫
          HomotopyCategory.homMk ((θ.map K.hom).map Z₀).toTruncated) := by
        have := Functor.map_isIso (mapHomotopyCategory ((truncation 2).map Z₀))
          (HomotopyCategory.homMk ν.toTruncated ≫ HomotopyCategory.homMk (θ.map K.hom).toTruncated)
        rw [Functor.map_comp] at this
        exact this
      have h₁i := (SSet.isInvertibleEdge_iff_isIso_homMk _).1
        ((isInvertibleEdge_iff_edge _).1 (hinv z.1 ((vertex_mem_fullSubcomplex_iff _).1 z.2)).2)
      have h₀i := (SSet.isInvertibleEdge_iff_isIso_homMk _).1
        ((isInvertibleEdge_iff_edge _).1 (hinv z.1 ((vertex_mem_fullSubcomplex_iff _).1 z.2)).1)
      refine @IsIso.of_isIso_comp_left _ _ _ _ _ (HomotopyCategory.homMk (e₁.map Z).toTruncated) _
        h₁i ?_
      refine Eq.mpr (congrArg IsIso ?_) (@IsIso.comp_isIso _ _ _ _ _
        (HomotopyCategory.homMk (e₀.map Z).toTruncated) _ h₀i hKν)
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (nat e₁)).trans
        (Category.assoc _ _ _))).trans ?_
      refine (congrArg (_ ≫ ·) hθ').trans ((Category.assoc _ _ _).symm.trans ?_)
      exact ((congrArg (· ≫ _) (nat e₀).symm).trans (Category.assoc _ _ _)).trans
        (congrArg (fun k => _ ≫ k ≫ _) hν)
    let εt := TwoCells.componentEdge (f := q ≫ fG) (g := 𝟙 (fullQCat (funQCat D.obj E) SD))
      aG.counit aG.ι₀_counit aG.ι₁_counit (R.hom.app _ a)
    have hfac : HomotopyCategory.homMk (t.map evv).toTruncated =
        HomotopyCategory.homMk ((η'.map fG.hom).map evv).toTruncated ≫
          HomotopyCategory.homMk (εt.map evv).toTruncated :=
      (congrArg (mapHomotopyCategory ((truncation 2).map evv)).map ht).trans
        (Functor.map_comp _ _ _)
    have hfin : IsIso (HomotopyCategory.homMk ((η'.map fG.hom).map evv).toTruncated ≫
        HomotopyCategory.homMk (εt.map evv).toTruncated) := by
      refine Operators.isIso_comp_congr ?_ ?_ this
      · refine (hval _).trans ?_
        exact (congrArg (fun k : (ihom D'.obj).obj E.obj ⟶ E.obj => k.app _ η'.edge.1)
          (SectionKan.pre_evalVertex G.hom v)).symm
      · exact (evalVertex_app_precompTransformation adj.counit Φ hRa v).symm
    exact hfac ▸ hfin

end InfinityCat
