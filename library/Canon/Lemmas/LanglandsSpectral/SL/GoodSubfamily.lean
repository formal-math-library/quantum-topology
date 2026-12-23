import Canon.Lemmas.InfinityCat.AlgebraConservative
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.Operators.Pointwise
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap
import Canon.Lemmas.InfinityCat.RelativeAdjoint.LeftAdjunctionOver
import Canon.Lemmas.InfinityCat.UniversalArrowFullyFaithful
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.LanglandsSpectral.SL.SymMonFibreAdjoint
import Canon.Lemmas.LanglandsSpectral.SL.TupleUniversal

/-!
# Left adjoints relative to pointed finite sets on tuples in a class

Let `f` be a symmetric monoidal functor whose functor of underlying infinity-categories has a left
adjoint, and `G` a class of objects on which that left adjoint is monoidal.  On the full
subfamily of the tuples in `G` the left adjoints of the fibres form a left adjoint of `f` relative
to pointed finite sets, which keeps coCartesian edges (Lurie, *Higher algebra*, Proposition
7.3.2.6 and Example 7.3.2.8).

## Main results

* `LanglandsSpectral.isVerticallyUniversal_fibreClass`,
  `LanglandsSpectral.isUniversalArrow_of_isVerticallyUniversal`: the arrows of a fibre.
* `LanglandsSpectral.exists_adjunction_classSubfamily`: the adjunction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace LanglandsSpectral

variable {C D : SymmetricMonoidalInfinityCategory.{u}}

/-- Classes in a fibre, in the homotopy category of the total space. -/
noncomputable abbrev fibreToTotal (C : SymmetricMonoidalInfinityCategory.{u}) (n : ℕ) :
    ((truncation 2).obj (fibre C.proj (NFin.pt n) : SSet.{u})).HomotopyCategory ⥤
      ((truncation 2).obj C.total).HomotopyCategory :=
  mapHomotopyCategory ((truncation 2).map (fibre C.proj (NFin.pt n)).ι)

/-- A class in a fibre is determined by its class in the total space. -/
theorem fibreToTotal_injective {n : ℕ} {v w : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    {φ ψ : HomotopyCategory.mk (V := (truncation 2).obj (fibre C.proj (NFin.pt n) : SSet.{u})) v ⟶
      HomotopyCategory.mk w}
    (h : (fibreToTotal C n).map φ = (fibreToTotal C n).map ψ) : φ = ψ := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq ψ
  exact homMk_fibre_eq h

/-- A class in a fibre lies over the identity. -/
theorem map_fibreToTotal {n : ℕ} {v w : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    (φ : HomotopyCategory.mk (V := (truncation 2).obj (fibre C.proj (NFin.pt n) : SSet.{u})) v ⟶
      HomotopyCategory.mk w) :
    (homotopyIndex C.proj).map ((fibreToTotal C n).map φ) =
      eqToHom (((mem_fibre_iff C v.1).1 v.2).trans ((mem_fibre_iff C w.1).1 w.2).symm) := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  exact map_edgeClass_fibre e

/-- A class over the identity is that of a class of the fibre. -/
theorem exists_fibreToTotal_eq {n : ℕ} {v w : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    (g : fibreObj C v ⟶ fibreObj C w)
    (hg : (homotopyIndex C.proj).map g =
      eqToHom (((mem_fibre_iff C v.1).1 v.2).trans ((mem_fibre_iff C w.1).1 w.2).symm)) :
    ∃ φ, (fibreToTotal C n).map (X := HomotopyCategory.mk v) (Y := HomotopyCategory.mk w) φ
      = g := by
  obtain ⟨e, he⟩ := exists_fibre_edge g hg
  exact ⟨HomotopyCategory.homMk e.toTruncated, he⟩

variable {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)

/-- The functor between fibres commutes with the comparisons with the total spaces. -/
theorem fibreToTotal_map_fibreMap {n : ℕ} {v w : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    (φ : HomotopyCategory.mk (V := (truncation 2).obj (fibre C.proj (NFin.pt n) : SSet.{u})) v ⟶
      HomotopyCategory.mk w) :
    (fibreToTotal D n).map
        ((mapHomotopyCategory ((truncation 2).map (fibreMap f hf.1 (NFin.pt n)))).map φ) =
      (ofSymMon hf).functor.map ((fibreToTotal C n).map φ) := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  rfl

variable {hf} {n : ℕ} {y : (fibre D.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
  {x : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
  {a : Edge y ((fibreMap f hf.1 (NFin.pt n)).app _ x)}

variable (a) in
/-- The class of an arrow followed by the value of a class of the fibre. -/
theorem fibreToTotal_comp_map {w : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    (φ : HomotopyCategory.mk (V := (truncation 2).obj (fibre C.proj (NFin.pt n) : SSet.{u})) x ⟶
      HomotopyCategory.mk w) :
    (fibreToTotal D n).map (HomotopyCategory.homMk a.toTruncated ≫
        (mapHomotopyCategory ((truncation 2).map (fibreMap f hf.1 (NFin.pt n)))).map φ) =
      fibreClass D a ≫ (ofSymMon hf).functor.map ((fibreToTotal C n).map φ) :=
  ((fibreToTotal D n).map_comp _ _).trans (congrArg (_ ≫ ·) (fibreToTotal_map_fibreMap hf φ))

/-- **A universal arrow of a fibre is vertically universal.** -/
theorem isVerticallyUniversal_fibreClass
    (ha : IsUniversalArrow (fibreMap f hf.1 (NFin.pt n)) a) :
    IsVerticallyUniversal (ofSymMon hf) (x := fibreObj C x) (fibreClass D a) := by
  intro x'' g hx hg
  obtain ⟨v, rfl⟩ := exists_fibreObj_eq C x'' (hx.symm.trans ((mem_fibre_iff C x.1).1 x.2))
  obtain ⟨γ, hγ⟩ := exists_fibreToTotal_eq (C := D) (v := y)
    (w := (fibreMap f hf.1 (NFin.pt n)).app _ v) g (hg.trans (by
      refine (congrArg (· ≫ _) (map_edgeClass_fibre a)).trans ?_
      exact eqToHom_trans _ _))
  obtain ⟨κ, hκ⟩ := (ha.bijective_homMk v).2 γ
  refine ⟨(fibreToTotal C n).map κ, ⟨map_fibreToTotal κ, ?_⟩, fun h ⟨hh, hh'⟩ => ?_⟩
  · exact ((fibreToTotal_comp_map a κ).symm.trans (congrArg _ hκ)).trans hγ
  · obtain ⟨κ', rfl⟩ := exists_fibreToTotal_eq h hh
    refine congrArg _ ((ha.bijective_homMk v).1 (fibreToTotal_injective ?_))
    exact ((fibreToTotal_comp_map a κ').trans (hh'.trans hγ.symm)).trans (congrArg _ hκ).symm

/-- **A vertically universal arrow of a fibre is universal**, when some arrow out of its source
is. -/
theorem isUniversalArrow_of_isVerticallyUniversal
    (ha : IsVerticallyUniversal (ofSymMon hf) (x := fibreObj C x) (fibreClass D a))
    {x₁ : (fibre C.proj (NFin.pt n) : SSet.{u}) _⦋0⦌}
    {a₁ : Edge y ((fibreMap f hf.1 (NFin.pt n)).app _ x₁)}
    (ha₁ : IsUniversalArrow (fibreMap f hf.1 (NFin.pt n)) a₁) :
    IsUniversalArrow (fibreMap f hf.1 (NFin.pt n)) a := by
  obtain ⟨γ, hγ⟩ := (ha₁.bijective_homMk x).2 (HomotopyCategory.homMk a.toTruncated)
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq γ
  have hx : (homotopyIndex C.proj).obj (fibreObj C x) =
      (homotopyIndex C.proj).obj (fibreObj C x₁) :=
    ((mem_fibre_iff C x.1).1 x.2).trans ((mem_fibre_iff C x₁.1).1 x₁.2).symm
  obtain ⟨d, ⟨hd, hd'⟩, -⟩ := ha (fibreObj C x₁) (fibreClass D a₁) hx (by
    refine (map_edgeClass_fibre a₁).trans (Eq.symm ?_)
    refine (congrArg (· ≫ _) (map_edgeClass_fibre a)).trans ?_
    exact eqToHom_trans _ _)
  obtain ⟨δ, rfl⟩ := exists_fibreToTotal_eq d hd
  let A := HomotopyCategory.homMk a.toTruncated
  let A₁ := HomotopyCategory.homMk a₁.toTruncated
  let F := mapHomotopyCategory ((truncation 2).map (fibreMap f hf.1 (NFin.pt n)))
  have hδ : A ≫ F.map δ = A₁ := fibreToTotal_injective ((fibreToTotal_comp_map a δ).trans hd')
  have hγ' : A₁ ≫ F.map (X := HomotopyCategory.mk x₁) (Y := HomotopyCategory.mk x)
      (HomotopyCategory.homMk g.toTruncated) = A := hγ
  have h₁ : HomotopyCategory.homMk g.toTruncated ≫ δ = 𝟙 _ :=
    (ha₁.bijective_homMk x₁).1 ((congrArg (A₁ ≫ ·) (F.map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map δ) hγ').trans (hδ.trans
        ((Category.comp_id A₁).symm.trans (congrArg (A₁ ≫ ·)
          (F.map_id (HomotopyCategory.mk x₁)).symm))))))
  have h₂ : δ ≫ HomotopyCategory.homMk g.toTruncated = 𝟙 _ := fibreToTotal_injective (by
    obtain ⟨_, -, huniq⟩ := ha (fibreObj C x) (fibreClass D a) rfl (by simp)
    refine (huniq _ ⟨map_fibreToTotal (v := x) (w := x) _, ?_⟩).trans
      (huniq _ ⟨map_fibreToTotal (v := x) (w := x) _, ?_⟩).symm
    · refine (fibreToTotal_comp_map (w := x) a _).symm.trans
        (show (fibreToTotal D n).map _ = (fibreToTotal D n).map A from congrArg _ ?_)
      exact (congrArg (A ≫ ·) (F.map_comp _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map _) hδ).trans hγ'))
    · refine (fibreToTotal_comp_map (w := x) a _).symm.trans
        (show (fibreToTotal D n).map _ = (fibreToTotal D n).map A from congrArg _ ?_)
      exact (congrArg (A ≫ ·) (F.map_id (HomotopyCategory.mk x))).trans (Category.comp_id A))
  have : IsIso (HomotopyCategory.homMk g.toTruncated) := ⟨δ, h₁, h₂⟩
  exact ha₁.of_homMk_eq g hγ

variable (G : Colour (homotopyIndex D.proj) → Prop)

/-- The vertices whose universal operations have their targets in a class. -/
def classVertices : Set (D.total _⦋0⦌) :=
  {v | HasTargetsIn (P' := homotopyIndex D.proj) G (HomotopyCategory.mk v)}

/-- They are closed under the ends of coCartesian edges. -/
theorem isPushforwardClosed_classVertices : IsPushforwardClosed D.proj (classVertices G) :=
  fun e he h => HasTargetsIn.comp h
    (isUniversalArrow_edgeClass D (e := Edge.mk' e) he)

/-- An edge of a fibre between vertices in a class is one of the fibre of the subfamily. -/
theorem exists_edge_classSubfamily {P : Set (D.total _⦋0⦌)} {n : ℕ}
    {v w : (fibre ((InfinityCat.fullSubcomplex D.total P).ι ≫ D.proj) (NFin.pt n) :
      SSet.{u}) _⦋0⦌}
    (e : Edge ((fibreMap (p := (InfinityCat.fullSubcomplex D.total P).ι ≫ D.proj) (q := D.proj)
        (InfinityCat.fullSubcomplex D.total P).ι rfl (NFin.pt n)).app _ v)
      ((fibreMap (p := (InfinityCat.fullSubcomplex D.total P).ι ≫ D.proj) (q := D.proj)
        (InfinityCat.fullSubcomplex D.total P).ι rfl (NFin.pt n)).app _ w)) :
    ∃ a : Edge v w, a.map (fibreMap (p := (InfinityCat.fullSubcomplex D.total P).ι ≫ D.proj)
      (q := D.proj) (InfinityCat.fullSubcomplex D.total P).ι rfl (NFin.pt n)) = e :=
  ⟨Edge.mk ⟨⟨e.edge.1, mem_fullSubcomplex_of_edge (e.map (fibre D.proj (NFin.pt n)).ι)
      ((vertex_mem_fullSubcomplex_iff _).1 v.1.2) ((vertex_mem_fullSubcomplex_iff _).1 w.1.2)⟩,
    mem_fibre_of_app_eq (SimplexCategory.σ 0) (app_fibre_edge (projNerve D) (NFin.pt n) e.edge)⟩
    (Subtype.ext (Subtype.ext (congrArg Subtype.val e.src_eq :)))
    (Subtype.ext (Subtype.ext (congrArg Subtype.val e.tgt_eq :))), Edge.ext rfl⟩

variable {G} {L : underlyingQCat D ⟶ underlyingQCat C}
  (adj : InfinityCat.Adjunction L (underlyingFunctor hf))
  (hG : IsMonoidalClass (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
    (ofSymMon hf) G)
include hG

/-- The values of the functor are in the subfamily. -/
theorem app_mem_classVertices (v : C.total _⦋0⦌) : f.app _ v ∈ classVertices G :=
  hasTargetsIn_obj hG (HomotopyCategory.mk v)

include adj in
/-- Every tuple in the class has an arrow of its fibre universal to the functor which stays so
under transport. -/
theorem exists_universal_classSubfamily
    {U : C.total ⟶ (InfinityCat.fullSubcomplex D.total (classVertices G) : SSet.{u})}
    (hU : U ≫ (InfinityCat.fullSubcomplex D.total (classVertices G)).ι = f)
    (hp' : U ≫ (InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj = C.proj)
    (s : NFin.{u} _⦋0⦌)
    (y : (fibre ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj) s :
      SSet.{u}) _⦋0⦌) :
    ∃ (x : (fibre C.proj s : SSet.{u}) _⦋0⦌) (a : Edge y ((fibreMap U hp' s).app _ x)),
      IsUniversalArrow (fibreMap U hp' s) a ∧
      ∀ (s' : NFin.{u} _⦋0⦌)
        (y' : (fibre ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj) s' :
          SSet.{u}) _⦋0⦌)
        (x' : (fibre C.proj s' : SSet.{u}) _⦋0⦌) (a' : Edge y' ((fibreMap U hp' s').app _ x'))
        (e : Edge y.1 y'.1) (g : Edge x.1 x'.1),
        IsCoCartesianEdge ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj)
            e.edge →
        IsCoCartesianEdge C.proj g.edge →
        HomotopyCategory.homMk e.toTruncated ≫
            HomotopyCategory.homMk (a'.map (fibre
              ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj)
                s').ι).toTruncated =
          HomotopyCategory.homMk (a.map (fibre
              ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj)
                s).ι).toTruncated ≫
            HomotopyCategory.homMk (g.map U).toTruncated →
        IsUniversalArrow (fibreMap U hp' s') a' := by
  subst hU
  let P := classVertices G
  let T := InfinityCat.fullSubcomplex D.total P
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  have hclosed := isPushforwardClosed_classVertices G
  have hT := isCoCartesianFibration_fullSubfamily hD hclosed
  have : InnerFibration (T.ι ≫ D.proj) := hT.1
  have : Quasicategory (T : SSet.{u}) := quasicategory_of_innerFibration (T.ι ≫ D.proj)
  let j : ∀ s, (fibre (T.ι ≫ D.proj) s : SSet.{u}) ⟶ (fibre D.proj s : SSet.{u}) := fun s =>
    fibreMap (p := T.ι ≫ D.proj) (q := D.proj) T.ι rfl s
  have hj : ∀ m : ℕ, InfinityCat.IsFullyFaithful (j (NFin.pt m)) := fun m => by
    obtain ⟨θ, hθ, hθ'⟩ := exists_isIso_fibre_fullSubfamily D.proj P (NFin.pt m)
    exact isFullyFaithful_of_lifting (F := j (NFin.pt m)) θ
      ((cancel_mono (fibre D.proj (NFin.pt m)).ι).1 ((Category.assoc _ _ _).trans hθ'))
      fun _ _ => inferInstance
  -- universality can be tested in the fibres of the whole family
  have hback : ∀ {m : ℕ} {v : (fibre (T.ι ≫ D.proj) (NFin.pt m) : SSet.{u}) _⦋0⦌}
      {w : (fibre C.proj (NFin.pt m) : SSet.{u}) _⦋0⦌}
      (b : Edge v ((fibreMap U hp' (NFin.pt m)).app _ w)),
      IsUniversalArrow (c := (j (NFin.pt m)).app _ v) (d := w)
        (fibreMap (U ≫ T.ι) hf.1 (NFin.pt m)) (b.map (j (NFin.pt m))) →
        IsUniversalArrow (fibreMap U hp' (NFin.pt m)) b := fun {m v w} b hb =>
    IsUniversalArrow.of_map_fullyFaithful (H := j (NFin.pt m)) (hj m) hb
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective s
  change (fibre (T.ι ≫ D.proj) (NFin.pt n) : SSet.{u}) _⦋0⦌ at y
  obtain ⟨Ln, ⟨An⟩⟩ := exists_fibre_leftAdjoint hf adj n
  obtain ⟨a₀, -, ha₀⟩ := An.isUnitTransformation.2.2 ((j (NFin.pt n)).app _ y)
  let x := Ln.hom.app _ ((j (NFin.pt n)).app _ y)
  obtain ⟨a, ha⟩ := exists_edge_classSubfamily (w := (fibreMap U hp' (NFin.pt n)).app _ x) a₀
  refine ⟨x, a, hback a (ha.symm ▸ ha₀), ?_⟩
  intro s' y' x' a' e g he hg hsq
  obtain ⟨⟨m⟩, rfl⟩ := nerveEquiv.symm.surjective s'
  change (fibre (T.ι ≫ D.proj) (NFin.pt m) : SSet.{u}) _⦋0⦌ at y'
  refine hback a' ?_
  let yD := (j (NFin.pt n)).app _ y
  let yD' := (j (NFin.pt m)).app _ y'
  have hmap := congrArg (mapHomotopyCategory ((truncation 2).map T.ι)).map hsq
  have hsq' : edgeClass D (e.map T.ι) ≫ fibreClass D (a'.map (j (NFin.pt m))) =
      fibreClass D a₀ ≫ (ofSymMon hf).functor.map (edgeClass C g) := by
    rw [← ha]
    exact ((Functor.map_comp _ _ _).symm.trans hmap).trans (Functor.map_comp _ _ _)
  have hv := IsVerticallyUniversal.transport hG ((mem_fibre_iff D yD.1).1 yD.2)
    ((mem_fibre_iff C x.1).1 x.2) ((mem_fibre_iff D yD'.1).1 yD'.2)
    ((mem_fibre_iff C x'.1).1 x'.2) ((vertex_mem_fullSubcomplex_iff _).1 y.1.2)
    (map_edgeClass_fibre a₀) (isVerticallyUniversal_fibreClass (hf := hf) ha₀)
    (map_edgeClass_fibre (a'.map (j (NFin.pt m))))
    (isUniversalArrow_edgeClass D (e := e.map T.ι)
      (isCoCartesianEdge_of_fullSubfamily hD hclosed he))
    (isUniversalArrow_edgeClass C (e := g) hg) hsq'
  obtain ⟨Lm, ⟨Am⟩⟩ := exists_fibre_leftAdjoint hf adj m
  obtain ⟨a₁, -, ha₁⟩ := Am.isUnitTransformation.2.2 yD'
  exact isUniversalArrow_of_isVerticallyUniversal (hf := hf) hv ha₁

omit hG in
/-- The tuples in the class form an infinity-category. -/
theorem quasicategory_classSubfamily :
    Quasicategory (InfinityCat.fullSubcomplex D.total (classVertices G) : SSet.{u}) :=
  have : InnerFibration ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj) :=
    (isCoCartesianFibration_fullSubfamily D.isSymmetricMonoidal.isCoCartesianFibration
      (isPushforwardClosed_classVertices G)).1
  quasicategory_of_innerFibration
    ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj)

/-- The tuples in the class, as an infinity-category. -/
noncomputable abbrev classQCat (G : Colour (homotopyIndex D.proj) → Prop) : SSet.QCat.{u} :=
  ⟨(InfinityCat.fullSubcomplex D.total (classVertices G) : SSet.{u}),
    quasicategory_classSubfamily⟩

include adj in
/-- **The left adjoint relative to pointed finite sets on the tuples in the class.**  It keeps
coCartesian edges, and its units are universal in the fibres. -/
theorem exists_adjunction_classSubfamily :
    ∃ (U : (⟨C.total, inferInstance⟩ : SSet.QCat.{u}) ⟶ classQCat G)
      (hp' : U.hom ≫ (InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj = C.proj)
      (F : classQCat G ⟶ ⟨C.total, inferInstance⟩) (adj' : InfinityCat.Adjunction F U),
      U.hom ≫ (InfinityCat.fullSubcomplex D.total (classVertices G)).ι = f ∧
      adj'.IsOver ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj) C.proj ∧
      (∀ e, IsCoCartesianEdge ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫
        D.proj) e →
        IsCoCartesianEdge C.proj (F.hom.app _ e)) ∧
      ∀ (s : NFin.{u} _⦋0⦌)
        (y : (fibre ((InfinityCat.fullSubcomplex D.total (classVertices G)).ι ≫ D.proj) s :
          SSet.{u}) _⦋0⦌),
        ∃ (x : (fibre C.proj s : SSet.{u}) _⦋0⦌) (a : Edge y ((fibreMap U.hom hp' s).app _ x)),
          SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const y.1) (𝟙 Δ[1]) ≫
              adj'.unit) = a.edge.1 ∧
          F.hom.app _ y.1 = x.1 ∧ IsUniversalArrow (fibreMap U.hom hp' s) a := by
  let T := InfinityCat.fullSubcomplex D.total (classVertices G)
  have hD := D.isSymmetricMonoidal.isCoCartesianFibration
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have hT := isCoCartesianFibration_fullSubfamily hD (isPushforwardClosed_classVertices G)
  let U : (⟨C.total, inferInstance⟩ : SSet.QCat.{u}) ⟶ classQCat G :=
    ObjectProperty.homMk (Subcomplex.lift f
      (range_le_fullSubcomplex f (app_mem_classVertices hG)))
  have hp' : U.hom ≫ T.ι ≫ D.proj = C.proj := hf.1
  have : InnerFibration (T.ι ≫ D.proj) := hT.1
  have : InnerFibration C.proj := hC.1
  have : InnerFibration (U.hom ≫ T.ι ≫ D.proj) := hp'.symm ▸ hC.1
  obtain ⟨F, adj', hover, hcoc, hunit⟩ := exists_adjunction_isOver_of_universalArrows
    (r := T.ι ≫ D.proj) (ρ := 𝟙 NFin.{u}) (p := C.proj) U
    ((congrArg (U.hom ≫ ·) (Category.comp_id _)).trans hp') (by rwa [Category.comp_id]) hC
    (fun e he => by
      rw [Category.comp_id]
      exact isCoCartesianEdge_fullSubcomplex_ι_comp D.proj _ _ (hf.2 e he))
    (fun s y => by
      change (fibre (T.ι ≫ D.proj) s : SSet.{u}) _⦋0⦌ at y
      obtain ⟨x, a, ha, hat⟩ := exists_universal_classSubfamily adj hG (U := U.hom) rfl hp' s y
      refine ⟨x, a, ?_, ha, hat⟩
      exact (eq_σ_of_mem_fibre a.edge.2).trans
        (congrArg (NFin.σ 0) ((vertex_mem_fibre_iff _ _ _).1 y.2).symm))
  refine ⟨U, hp', F, adj', rfl, ?_, fun e he => hcoc e he, fun s y => ?_⟩
  · simpa only [hp'] using hover
  · obtain ⟨x, a, hx, ha, hau⟩ := hunit s y
    exact ⟨x, a, ha, hx, hau⟩

end LanglandsSpectral
