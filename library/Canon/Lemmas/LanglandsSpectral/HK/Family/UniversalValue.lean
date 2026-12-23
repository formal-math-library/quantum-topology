import Canon.Lemmas.LanglandsSpectral.HK.Family.PartTransportComposite
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsPullback
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalOver

/-!
# Universal values along transports

The value of a section on a map of parts, read through a transport, is an arrow in the homotopy
category of the coCartesian sections on the space of the first part.  It is universal over a map
of pointed sets when the arrows out of its source to pullbacks along the transport factor
uniquely through it.  Universal values compose along composable maps of parts.

## Main definitions and results

* `LanglandsSpectral.PartTransport.valueHom`: the arrow.
* `LanglandsSpectral.IsUniversalValue`: universality, for some transport.
* `LanglandsSpectral.IsUniversalValue.comp`: **universal values compose**.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (p : E ⟶ B ⊗ NFin.{w})

/-- The homotopy category of the coCartesian sections on the space of a part, with all tuples. -/
abbrev PartSections (x : SubOperation π σ) : Type w :=
  SectionsHo p (partSpace.base ω β x)

/-- The pointed set of a tuple of sections. -/
abbrev PartSections.index (x : SubOperation π σ) : PartSections ω β p x ⥤ FinPtd.{w} :=
  sectionsIndex p (partSpace.base ω β x)

/-- The start of the map of an edge is the value of the map at the first end. -/
theorem δ_one_yonedaEquiv {T : SSet.{w}} (g : (Δ[1] : SSet.{w}) ⟶ T) :
    T.δ 1 (SSet.yonedaEquiv g) =
      SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ g) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const]

/-- The end of the map of an edge is the value of the map at the second end. -/
theorem δ_zero_yonedaEquiv {T : SSet.{w}} (g : (Δ[1] : SSet.{w}) ⟶ T) :
    T.δ 0 (SSet.yonedaEquiv g) =
      SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ g) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const]

/-- A triangle whose last edge is the image of an edge under a map exhibits the class of its long
edge as the composite of the class of its first edge with the image of a class. -/
theorem homMk_heq_comp_map {X Y : SSet.{w}} (r : Y ⟶ X) {x w : X _⦋0⦌} {y z : Y _⦋0⦌}
    (e : Edge x (r.app _ y)) (e' : Edge y z) (e'' : Edge x w) (hw : w = r.app _ z) (t : X _⦋2⦌)
    (h₂ : X.δ 2 t = e.edge) (h₀ : X.δ 0 t = r.app _ e'.edge) (h₁ : X.δ 1 t = e''.edge) :
    HomotopyCategory.homMk e''.toTruncated ≍ HomotopyCategory.homMk e.toTruncated ≫
      (mapHomotopyCategory ((truncation 2).map r)).map (HomotopyCategory.homMk e'.toTruncated) := by
  subst hw
  exact heq_of_eq (HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := e) (e₁₂ := e'.map r) (e₀₂ := e'') t h₂ h₀ h₁).toTruncated).symm

/-- An edge that is the image of another under a map has as class the image of its class. -/
theorem homMk_heq_of_edge_eq {X Y : SSet.{w}} (r : Y ⟶ X) {y z : Y _⦋0⦌} {x w : X _⦋0⦌}
    (e' : Edge y z) (e : Edge x w) (h : r.app _ e'.edge = e.edge) :
    HomotopyCategory.homMk e.toTruncated ≍
      (mapHomotopyCategory ((truncation 2).map r)).map
        (HomotopyCategory.homMk e'.toTruncated) := by
  obtain rfl : r.app _ y = x :=
    (e'.map r).src_eq.symm.trans ((congrArg (X.δ 1) h).trans e.src_eq)
  obtain rfl : r.app _ z = w :=
    (e'.map r).tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e.tgt_eq)
  obtain rfl : e'.map r = e := SSet.Edge.ext h
  rfl

/-- Universality only depends on the functor and the arrow. -/
theorem isUniversalOver_congr {C C' D : Type*} [Category* C] [Category* C'] [Category* D]
    {P : C ⥤ D} {P' : C' ⥤ D} {R R' : C' ⥤ C} {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c} {x x' : C}
    {y : C'} {θ : x ⟶ R.obj y} {θ' : x' ⟶ R'.obj y} (hR : R' = R) (hx : x = x') (h : θ ≍ θ') :
    IsUniversalOver P P' R φ ψ θ ↔ IsUniversalOver P P' R' φ ψ θ' := by
  subst hR hx h
  exact Iff.rfl

variable {ω β p} {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

/-- The value at a part in the homotopy category. -/
abbrev valueObj (x : SubOperation π σ) : PartSections ω β p x :=
  HomotopyCategory.mk (SSet.yonedaEquiv (partValue x hs))

namespace PartTransport

variable {x y z : SubOperation π σ} {f : x ⟶ y} {g : y ⟶ z} (h : PartTransport ω β f)

variable (p) in
/-- Pullback of sections along the map of a transport. -/
abbrev restrict :
    sectionsOn p (partSpace.base ω β y) ⟶ sectionsOn p (partSpace.base ω β x) :=
  sectionsPullback p h.target h.target_base

variable (p) in
/-- Pullback along a transport on homotopy categories. -/
abbrev pullFunctor : PartSections ω β p y ⥤ PartSections ω β p x :=
  sectionsFunctor p h.target h.target_base

variable (p) in
/-- Pullbacks along composite transports compose. -/
theorem restrict_comp (h' : PartTransport ω β g) (h'' : PartTransport ω β (f ≫ g))
    (ht : h''.target = h.target ≫ h'.target) : h'.restrict p ≫ h.restrict p = h''.restrict p := by
  rw [restrict, restrict, sectionsPullback_comp]
  congr 1
  exact ht.symm

/-- The arrow of a transport ends at the pullback of the value at the second part. -/
theorem edgeValue_restrict : SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ h.edgeValue hs =
    partValue y hs ≫ h.restrict p := by
  exact (h.edgeValue_target hs).trans
    (congrArg (partValue y hs ≫ ·) (coCartesianSectionsRestrict_eqToHom p _ h.target_base))

/-- The edge of sections of a transport. -/
def valueEdge : Edge (SSet.yonedaEquiv (partValue x hs))
    ((h.restrict p).app _ (SSet.yonedaEquiv (partValue y hs))) :=
  Edge.mk (SSet.yonedaEquiv (h.edgeValue hs))
    ((δ_one_yonedaEquiv _).trans (congrArg SSet.yonedaEquiv (h.edgeValue_source hs)))
    (((δ_zero_yonedaEquiv _).trans (congrArg SSet.yonedaEquiv (h.edgeValue_restrict hs))).trans
      (SSet.yonedaEquiv_comp _ _))

/-- The arrow of sections of a transport, from the value at the first part to the pullback of the
value at the second. -/
def valueHom : valueObj hs x ⟶ (h.pullFunctor p).obj (valueObj hs y) :=
  HomotopyCategory.homMk (h.valueEdge hs).toTruncated

/-- The arrow of sections lies over the map of positions. -/
theorem isHomLift_valueHom :
    (PartSections.index ω β p x).IsHomLift ((SubOperation.toFinPtd σ).map f) (h.valueHom hs) := by
  refine isHomLift_homMk _ (h.valueEdge hs) _ ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  refine (congrArg SSet.yonedaEquiv
    (partsValue_proj (partEdge f) h.path h.path_toOperation _ h.path_base hs)).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  rw [Equiv.apply_symm_apply]
  refine ComposableArrows.ext₁ rfl rfl ?_
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end PartTransport

/-- The value of a section on a map of parts is *universal over* `ψ` when, for some transport,
the arrows out of the first value to pullbacks over the map of positions followed by `ψ` factor
uniquely through it over `ψ`. -/
def IsUniversalValue {x y : SubOperation π σ} (f : x ⟶ y) {c : FinPtd.{w}}
    (ψ : (SubOperation.toFinPtd σ).obj y ⟶ c) : Prop :=
  ∃ h : PartTransport ω β f,
    IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p y) (h.pullFunctor p)
      ((SubOperation.toFinPtd σ).map f) ψ (h.valueHom hs)

/-- **Universal values compose.** -/
theorem IsUniversalValue.comp (hW : leftFibrations (lift ω β)) {x y z : SubOperation π σ}
    {f : x ⟶ y} {g : y ⟶ z} {c : FinPtd.{w}} {χ : (SubOperation.toFinPtd σ).obj z ⟶ c}
    (hf : IsUniversalValue hs f ((SubOperation.toFinPtd σ).map g ≫ χ))
    (hg : IsUniversalValue hs g χ) : IsUniversalValue hs (f ≫ g) χ := by
  obtain ⟨h, hh⟩ := hf
  obtain ⟨h', hh'⟩ := hg
  obtain ⟨h'', hc⟩ := PartTransport.exists_isComposite hW h h'
  obtain ⟨v, v₂, v₀, v₁⟩ := hc.exists_triangle hs
  have ht := hc.1
  have hfun : h'.pullFunctor p ⋙ h.pullFunctor p = h''.pullFunctor p := by
    rw [PartTransport.pullFunctor, PartTransport.pullFunctor, sectionsFunctor_comp]
    congr 1
    exact ht.symm
  have ez : (h.restrict p).app _ ((h'.restrict p).app _ (SSet.yonedaEquiv (partValue z hs))) =
      (h''.restrict p).app _ (SSet.yonedaEquiv (partValue z hs)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (PartTransport.restrict_comp p h h' h'' ht) _) _
  have hu := IsUniversalOver.comp hh hh' (h'.isHomLift_valueHom hs) (sectionsFunctor_index p _ _)
  refine ⟨h'', ?_⟩
  rw [Functor.map_comp]
  have key : ∀ {R : PartSections ω β p z ⥤ PartSections ω β p x}
      (θ : valueObj hs x ⟶ R.obj (valueObj hs z))
      (_ : h'.pullFunctor p ⋙ h.pullFunctor p = R)
      (_ : θ ≍ h.valueHom hs ≫ (h.pullFunctor p).map (h'.valueHom hs)),
      IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω β p z) R
        ((SubOperation.toFinPtd σ).map f ≫ (SubOperation.toFinPtd σ).map g) χ θ := by
    rintro _ θ rfl hθ
    rw [eq_of_heq hθ]
    exact hu
  refine key (h''.valueHom hs) hfun (homMk_heq_comp_map (h.restrict p) (h.valueEdge hs)
    (h'.valueEdge hs) (h''.valueEdge hs) ez.symm (SSet.yonedaEquiv v) ?_ ?_ ?_)
  · exact (stdSimplex.yonedaEquiv_δ_comp v 2).symm.trans (congrArg SSet.yonedaEquiv v₂)
  · refine (stdSimplex.yonedaEquiv_δ_comp v 0).symm.trans
      ((congrArg SSet.yonedaEquiv (v₀.trans (congrArg (h'.edgeValue hs ≫ ·)
        (coCartesianSectionsRestrict_eqToHom p _ h.target_base)))).trans ?_)
    exact SSet.yonedaEquiv_comp _ _
  · exact (stdSimplex.yonedaEquiv_δ_comp v 1).symm.trans (congrArg SSet.yonedaEquiv v₁)

end LanglandsSpectral
