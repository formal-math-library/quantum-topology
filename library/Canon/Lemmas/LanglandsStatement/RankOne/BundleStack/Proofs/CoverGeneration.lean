import Canon.DerivedGeometry.SchemeStack.Proofs.PointsClauses
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TwoOpens
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.InfinityCat.Slice
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemeStackAtlas
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.CoverDiagram

/-!
# Two charts and their overlap generate the points of a scheme

Maps from a scheme to a derived stack are those out of a diagram of points that come from two open
charts covering the scheme and meet in their overlap.

## Main results

* `LanglandsStatement.isLocalAlong_diagramPointsMap`
* `LanglandsStatement.isLocalAlong_coverPoints`: the charts of a curve.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open DerivedGeometry.Prestack LanglandsSpectral ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)
open SSet hiding fullSubcomplex

noncomputable section

namespace LanglandsStatement

/-- An initial object of a full subcategory is initial in the full part of the nerve. -/
theorem isStronglyInitial_fullSubcomplex_nerve {J : Type (u + 1)} [Category.{u} J]
    (P : ObjectProperty J) {v : J} (hv : P v) (h : IsInitial (⟨v, hv⟩ : P.FullSubcategory)) :
    IsStronglyInitial (X := (InfinityCat.fullSubcomplex (nerve J) (nerveVertices P) : SSet.{u + 1}))
      ((nerveToFull P).app _ (nerveEquiv.symm ⟨v, hv⟩)) := by
  have : IsIso (nerveToFull P) :=
    ⟨fullToNerve P, nerveToFull_fullToNerve P, fullToNerve_nerveToFull P⟩
  exact (InfinityCat.isStronglyInitial_app_iff_of_isIso _ _).2
    fun n σ hσ => nerve_boundary_extension_of_isInitial h n σ hσ

/-- A map lands in what a factor of it does. -/
theorem range_comp_left_subset {S : Scheme.{u}} {A B C : Over S} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range (f ≫ g).left ⊆ Set.range g.left := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f.left x, (Scheme.Hom.comp_apply f.left g.left x).symm⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section Diagram

variable {J : Type (u + 1)} [Category.{u} J]
  (D : J ⥤ ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements)

omit [CharZero k] in
/-- The points of a diagram land in what those before them do. -/
theorem range_obj_subset {v w : J} (f : v ⟶ w) :
    Set.range (D.obj w).2.left ⊆ Set.range (D.obj v).2.left :=
  (congrArg (fun g => Set.range g.left) (D.map f).2).symm.trans_subset
    (range_comp_left_subset _ _)

variable [Quiver.IsThin J]

/-- The vertices after one of them. -/
abbrev After (v : J) : ObjectProperty J := fun w => Nonempty (v ⟶ w)

/-- A vertex of a full part of a thin category with an arrow to every other is initial. -/
def isInitialOfArrows {P : ObjectProperty J} {v : J} (hv : P v) (h : P ≤ After v) :
    IsInitial (⟨v, hv⟩ : P.FullSubcategory) :=
  IsInitial.ofUniqueHom (fun w => ObjectProperty.homMk (h _ w.property).some)
    fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Two open charts and their overlap generate the points of a scheme** for maps into derived
stacks. -/
theorem isLocalAlong_diagramPointsMap [IsSeparated X.hom] {a b m : J} (ha : Nonempty (a ⟶ m))
    (hb : Nonempty (b ⟶ m)) (hcov : ∀ w, Nonempty (a ⟶ w) ∨ Nonempty (b ⟶ w))
    (hm : ∀ w, Nonempty (a ⟶ w) → Nonempty (b ⟶ w) → Nonempty (m ⟶ w))
    (ha' : IsOpenImmersion (D.obj a).2.left) (hb' : IsOpenImmersion (D.obj b).2.left)
    (hm' : IsOpenImmersion (D.obj m).2.left)
    (hX : Set.range (D.obj a).2.left ∪ Set.range (D.obj b).2.left = Set.univ)
    (hab : Set.range (D.obj m).2.left = Set.range (D.obj a).2.left ∩ Set.range (D.obj b).2.left)
    {V : Over (animatedAlgebras k : SSet.{u + 1})} (hV : IsDerivedStack V) :
    IsLocalAlong (diagramPointsMap D) V := by
  obtain ⟨F, θ, hθ, -, hcl⟩ := exists_schemeStacks_points k
  obtain ⟨s, c, hs, hc, hst⟩ := exists_pointFunction_schemeOnClassicalPoints (θ.app X) (hcl X)
  let σ : nerve J ⟶ (F.obj X).obj.left := nerveMap D ≫ (θ.app X).left
  have hσ : ∀ v, σ.app (op ⦋0⦌) (nerveEquiv.symm v) =
      (θ.app X).left.app (op ⦋0⦌) (nerveEquiv.symm (D.obj v)) := fun v =>
    congrArg ((θ.app X).left.app (op ⦋0⦌)) (nerveMap_app_mk₀ _ _)
  have hmem : ∀ v w : J, Nonempty (v ⟶ w) →
      σ.app (op ⦋0⦌) (nerveEquiv.symm w) ∈ pointLocus s (Set.range (D.obj v).2.left) := by
    rintro v w ⟨f⟩
    rw [hσ]
    exact (congrArg (fun f => Set.range f.left) (hst (D.obj w))).trans_subset
      ((range_comp_left_subset _ _).trans (range_obj_subset D f))
  have hQ : ∀ v : J, ∀ z ∈ nerveVertices (After v),
      σ.app _ z ∈ pointLocus s (Set.range (D.obj v).2.left) := fun v z hz => by
    obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective z
    exact hmem v w hz
  have himage : ∀ (v : J) (_ : IsOpenImmersion (D.obj v).2.left) (Q : Set X.left)
      (_ : Set.range (D.obj v).2.left = Q)
      (h : σ.app (op ⦋0⦌) (nerveEquiv.symm v) ∈ (InfinityCat.fullSubcomplex (F.obj X).obj.left
        (pointLocus s Q)).obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (F.obj X).obj.left
        (pointLocus s Q) : SSet.{u + 1})) ⟨σ.app (op ⦋0⦌) (nerveEquiv.symm v), h⟩ := by
    rintro v hv _ rfl h
    obtain ⟨h', hi⟩ := isStronglyInitial_image_of_isOpenImmersion (hθ X) c hs hc hst (D.obj v).2
    exact Eq.mp (congrArg IsStronglyInitial (Subtype.ext (hσ v).symm)) hi
  have hcover : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) (F.obj X).proj x) →
      x ∈ pointLocus s (Set.range (D.obj a).2.left) ∨
        x ∈ pointLocus s (Set.range (D.obj b).2.left) := by
    intro x hx
    have : Nontrivial (pointRing (animatedAlgebras.piZero k) (F.obj X).proj x) := hx.nontrivial
    obtain ⟨q⟩ : Nonempty (PrimeSpectrum
      (pointRing (animatedAlgebras.piZero k) (F.obj X).proj x)) := inferInstance
    have h : (s x).left q ∈ Set.range (D.obj a).2.left ∪ Set.range (D.obj b).2.left := by
      rw [hX]
      trivial
    refine h.imp ?_ ?_ <;>
    · rintro h _ ⟨q', rfl⟩
      rwa [primeSpectrum_eq_of_isField hx q' q]
  have himage₂ : ∀ (Q : Set ((F.obj X).obj.left _⦋0⦌))
      (_ : Q = pointLocus s (Set.range (D.obj a).2.left ∩ Set.range (D.obj b).2.left))
      (h : σ.app (op ⦋0⦌) (nerveEquiv.symm m) ∈
        (InfinityCat.fullSubcomplex (F.obj X).obj.left Q).obj (op ⦋0⦌)),
      IsStronglyInitial (X := (InfinityCat.fullSubcomplex (F.obj X).obj.left Q : SSet.{u + 1}))
        ⟨σ.app (op ⦋0⦌) (nerveEquiv.symm m), h⟩ := by
    rintro _ rfl h
    exact himage m hm' _ hab h
  have hi := fun v : J => isStronglyInitial_fullSubcomplex_nerve (After v) ⟨𝟙 v⟩
    (isInitialOfArrows _ le_rfl)
  have hi₂ := isStronglyInitial_fullSubcomplex_nerve (After a ⊓ After b) ⟨ha, hb⟩
    (isInitialOfArrows _ fun w hw => hm w hw.1 hw.2)
  have key := isLocalAlong_of_two_opens hV (F.obj X).property σ
    (isZariskiOpen_pointLocus hs (D.obj a).2.left.opensRange)
    (isZariskiOpen_pointLocus hs (D.obj b).2.left.opensRange) hcover
    (Q₁ := nerveVertices (After a)) (Q₂ := nerveVertices (After b))
    (fun {v w} e hv => ⟨hv.some ≫ nerve.homEquiv e⟩)
    (fun {v w} e hv => ⟨hv.some ≫ nerve.homEquiv e⟩)
    (fun z => hcov (nerveEquiv z)) (hQ a) (hQ b) (hi a) (himage a ha' _ rfl _) (hi b)
    (himage b hb' _ rfl _) hi₂
    (himage₂ _ (Set.ext fun x => (Set.subset_inter_iff (r := Set.range (s x).left)).symm) _)
  have hlocal : ∀ (t : nerve J ⟶ animatedAlgebras k) (h : σ ≫ (F.obj X).obj.hom = t),
      IsLocalAlong (Over.homMk σ h : Over.mk t ⟶ (F.obj X).obj) V := by
    rintro _ rfl
    exact key
  exact ((hθ X).2.2 V hV.1 hV).of_comp_right (hlocal _ (Over.w (diagramPointsMap D ≫ θ.app X)))

end Diagram

variable [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- **The charts of a curve generate its points** for maps into derived stacks. -/
theorem isLocalAlong_coverPoints {V : Over (animatedAlgebras k : SSet.{u + 1})}
    (hV : IsDerivedStack V) : IsLocalAlong (diagramPointsMap (coverPoints C)) V := by
  have h₀ : IsOpenImmersion C.ι₀.left := inferInstanceAs (IsOpenImmersion
    C.isAffineOpen₀.fromSpec)
  have h₁ : IsOpenImmersion C.ι₁.left := inferInstanceAs (IsOpenImmersion
    C.isAffineOpen₁.fromSpec)
  have h : IsPullback (algHomEquivSpec C.toTwoChartCurve.i₀).left
    (algHomEquivSpec C.toTwoChartCurve.i₁).left C.ι₀.left C.ι₁.left :=
    C.isPullback_ι.map (Over.forget _)
  have : IsOpenImmersion (algHomEquivSpec C.toTwoChartCurve.i₀).left :=
    MorphismProperty.of_isPullback h.flip h₁
  refine isLocalAlong_diagramPointsMap (coverPoints C) (a := .first) (b := .second) (m := .overlap)
    ⟨CoverVertex.fromFirst⟩ ⟨CoverVertex.fromSecond⟩ CoverVertex.nonempty_hom_or
    CoverVertex.nonempty_hom_overlap h₀ h₁ (inferInstanceAs (IsOpenImmersion
      ((algHomEquivSpec C.toTwoChartCurve.i₀).left ≫ C.ι₀.left))) C.range_ι_union ?_ hV
  refine Eq.trans ?_ (IsOpenImmersion.range_pullback_to_base_of_left C.ι₀.left C.ι₁.left)
  change Set.range ((algHomEquivSpec C.toTwoChartCurve.i₀).left ≫ C.ι₀.left) = _
  rw [← h.isoPullback_hom_fst, Category.assoc, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact Function.Surjective.range_comp h.isoPullback.hom.surjective _

end LanglandsStatement

end
