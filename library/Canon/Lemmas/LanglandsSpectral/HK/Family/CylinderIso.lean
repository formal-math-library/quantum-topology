import Canon.Lemmas.LanglandsSpectral.HK.Family.TransportIndependence
import Mathlib.CategoryTheory.Whiskering

/-!
# Transports along one map of parts give isomorphic pullbacks

The pullbacks to the two ends of a cylinder are both inverse to pullback along its projection, so
they are isomorphic.  Hence a cylinder between two transports gives an isomorphism of their
pullback functors, over pointed sets, that carries the arrow of sections of the first to that of
the second.  The arrow of a composite transport is the composite of the arrows.

## Main results

* `LanglandsSpectral.factorsIso`
* `LanglandsSpectral.PartTransport.IsCylinder.pullIso`, with `IsCylinder.valueHom_pullIso`.
* `LanglandsSpectral.PartTransport.IsComposite.valueHom_comp`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

section General

variable {A C D T S : Type*} [Category* A] [Category* C] [Category* D] [Category* T] [Category* S]
  (F : C ⥤ D) [F.IsEquivalence] {G G' : D ⥤ T}

/-- Functors that agree after an equivalence are isomorphic. -/
def isoOfCompEq (h : F ⋙ G = F ⋙ G') : G ≅ G' :=
  ((Functor.whiskeringLeft C D T).obj F).preimageIso (eqToIso h)

/-- The isomorphism is the identity after the equivalence. -/
theorem isoOfCompEq_app (h : F ⋙ G = F ⋙ G') (X : C) :
    (isoOfCompEq F h).hom.app (F.obj X) = eqToHom (Functor.congr_obj h X) :=
  (congrArg (fun t : _ ⟶ _ => NatTrans.app t X)
    (((Functor.whiskeringLeft C D T).obj F).map_preimage (eqToIso h).hom)).trans (eqToHom_app h X)

/-- It lies over identities when both functors lie over one. -/
theorem map_isoOfCompEq (h : F ⋙ G = F ⋙ G') (P : T ⥤ S) (hP : G ⋙ P = G' ⋙ P) (Z : D) :
    P.map ((isoOfCompEq F h).hom.app Z) = eqToHom (Functor.congr_obj hP Z) := by
  obtain ⟨X, ⟨i⟩⟩ : ∃ X, Nonempty (F.obj X ≅ Z) := ⟨_, ⟨F.objObjPreimageIso Z⟩⟩
  rw [← cancel_epi (P.map (G.map i.hom)), ← P.map_comp, (isoOfCompEq F h).hom.naturality,
    P.map_comp, isoOfCompEq_app, eqToHom_map]
  change eqToHom _ ≫ (G' ⋙ P).map i.hom = (G ⋙ P).map i.hom ≫ eqToHom _
  rw [Functor.congr_hom hP i.hom]
  simp

variable {U U' : A ⥤ T} (R : A ⥤ D)

/-- The isomorphism of two functors that factor through functors which agree after an
equivalence. -/
def factorsIso (h : F ⋙ G = F ⋙ G') (hU : R ⋙ G = U) (hU' : R ⋙ G' = U') : U ≅ U' :=
  eqToIso hU.symm ≪≫ Functor.isoWhiskerLeft R (isoOfCompEq F h) ≪≫ eqToIso hU'

/-- It lies over identities when both functors lie over one. -/
theorem map_factorsIso (h : F ⋙ G = F ⋙ G') (hU : R ⋙ G = U) (hU' : R ⋙ G' = U') (P : T ⥤ S)
    (hP : G ⋙ P = G' ⋙ P) (τ : U ≅ U') (hτ : τ = factorsIso F R h hU hU') (Z : A) :
    ∃ e : P.obj (U.obj Z) = P.obj (U'.obj Z), P.map (τ.hom.app Z) = eqToHom e := by
  subst hU hU' hτ
  exact ⟨Functor.congr_obj hP _, by simp [factorsIso, map_isoOfCompEq F h P hP]⟩

/-- It carries an arrow that comes from the equivalence along the first functor to the one along
the second. -/
theorem comp_factorsIso (h : F ⋙ G = F ⋙ G') (hU : R ⋙ G = U) (hU' : R ⋙ G' = U') (τ : U ≅ U')
    (hτ : τ = factorsIso F R h hU hU') {X : C} {Y : A} {x : T} (Θ : F.obj X ⟶ R.obj Y)
    {u : x ⟶ U.obj Y} {v : x ⟶ U'.obj Y} (hx : G.obj (F.obj X) = x) (hu : u ≍ G.map Θ)
    (hv : v ≍ G'.map Θ) : u ≫ τ.hom.app Y = v := by
  subst hU hU' hx hτ
  have hnat := (isoOfCompEq F h).hom.naturality Θ
  rw [isoOfCompEq_app] at hnat
  obtain rfl : u = G.map Θ := eq_of_heq hu
  obtain rfl : v = eqToHom (Functor.congr_obj h X) ≫ G'.map Θ :=
    eq_of_heq (hv.trans (eqToHom_comp_heq _ _).symm)
  simpa [factorsIso] using hnat

end General

/-- The image of a vertex under two maps, in homotopy categories. -/
theorem mapHomotopyCategory_obj_obj_mk {X Y Z : SSet.{w}} (r : X ⟶ Y) (r' : Y ⟶ Z) {v : X _⦋0⦌}
    {z : Z _⦋0⦌} (h : r'.app _ (r.app _ v) = z) :
    (mapHomotopyCategory ((truncation 2).map r')).obj
        ((mapHomotopyCategory ((truncation 2).map r)).obj (HomotopyCategory.mk v)) =
      HomotopyCategory.mk z := by
  subst h
  rfl

variable {B E : SSet.{w}} [Quasicategory (B ⊗ NFin.{w})] {p : E ⟶ B ⊗ NFin.{w}}
  (hp : IsCoCartesianFibration p)

variable (p) in
/-- Pullback on homotopy categories only depends on the map. -/
theorem sectionsFunctor_congr {K K' : SSet.{w}} {a : K ⟶ B} {a' : K' ⟶ B} {f f' : K' ⟶ K}
    (h : f = f') (hf : f ≫ a = a') (hf' : f' ≫ a = a') :
    sectionsFunctor p f hf = sectionsFunctor p f' hf' := by
  subst h
  rfl

variable (p) in
/-- The two pullbacks to the ends of a cylinder agree after pullback along the projection. -/
theorem sectionsFunctor_fst_ends {K : SSet.{w}} (a : K ⟶ B) :
    sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _) ⋙
        sectionsFunctor p ι₀ (ι₀_fst_assoc (X := K) a) =
      sectionsFunctor p (fst K Δ[1]) rfl ⋙ sectionsFunctor p ι₁ (ι₁_fst_assoc (X := K) a) :=
  (sectionsFunctor_comp p _ _ _ _).trans
    ((sectionsFunctor_congr p ((ι₀_fst K).trans (ι₁_fst K).symm) _ _).trans
      (sectionsFunctor_comp p _ _ _ _).symm)

include hp in
/-- Pullback along the projection of a cylinder is an equivalence. -/
theorem isEquivalence_sectionsFunctor_fst {K : SSet.{w}} (a : K ⟶ B) :
    (sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _)).IsEquivalence := by
  have := isEquivalence_sectionsFunctor_ι₀ p hp a
  have : (sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _) ⋙
      sectionsFunctor p ι₀ (ι₀_fst_assoc (X := K) a)).IsEquivalence := by
    have h : sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _) ⋙
        sectionsFunctor p ι₀ (ι₀_fst_assoc (X := K) a) = 𝟭 (SectionsHo p a) := by
      rw [sectionsFunctor_comp]
      simp only [ι₀_fst]
      exact (congrArg (fun r => mapHomotopyCategory ((truncation 2).map r))
        (sectionsPullback_id p)).trans (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))
    exact h ▸ inferInstance
  exact Functor.isEquivalence_of_comp_right _ (sectionsFunctor p ι₀ (ι₀_fst_assoc (X := K) a))

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {x y z : SubOperation π σ} {f : x ⟶ y} {g : y ⟶ z}

namespace PartTransport

variable {h h' : PartTransport ω β f} {r : partSpace ω x ⊗ (Δ[1] : SSet.{w}) ⟶ partSpace ω y}

variable (p) in
/-- Pullback along the first transport is pullback to the start of a cylinder from it. -/
theorem IsCylinder.pullFunctor_left (hc : IsCylinder h h' r) :
    sectionsFunctor p r hc.2.2.1 ⋙ sectionsFunctor p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _) =
      h.pullFunctor p :=
  (sectionsFunctor_comp p _ _ _ _).trans (sectionsFunctor_congr p hc.1 _ _)

variable (p) in
/-- Pullback along the second transport is pullback to the end of a cylinder to it. -/
theorem IsCylinder.pullFunctor_right (hc : IsCylinder h h' r) :
    sectionsFunctor p r hc.2.2.1 ⋙ sectionsFunctor p ι₁ (ι₁_fst_assoc (X := partSpace ω x) _) =
      h'.pullFunctor p :=
  (sectionsFunctor_comp p _ _ _ _).trans (sectionsFunctor_congr p hc.2.1 _ _)

/-- The isomorphism of pullback functors given by a cylinder. -/
def IsCylinder.pullIso (hc : IsCylinder h h' r) : h.pullFunctor p ≅ h'.pullFunctor p :=
  have := isEquivalence_sectionsFunctor_fst hp (partSpace.base ω β x)
  factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl) (sectionsFunctor p r hc.2.2.1)
    (sectionsFunctor_fst_ends p _) (hc.pullFunctor_left p) (hc.pullFunctor_right p)

/-- The isomorphism, unfolded. -/
theorem IsCylinder.pullIso_def (hc : IsCylinder h h' r)
    [(sectionsFunctor p (fst (partSpace ω x) Δ[1])
      (rfl : fst _ _ ≫ partSpace.base ω β x = _)).IsEquivalence] :
    hc.pullIso hp = factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl)
      (sectionsFunctor p r hc.2.2.1) (sectionsFunctor_fst_ends p _) (hc.pullFunctor_left p)
      (hc.pullFunctor_right p) :=
  rfl

/-- An isomorphism of pullback functors that comes from a cylinder lies over identities of
pointed sets. -/
theorem IsCylinder.index_map_of_eq (hc : IsCylinder h h' r) (Z : PartSections ω β p y)
    (τ : h.pullFunctor p ≅ h'.pullFunctor p)
    [(sectionsFunctor p (fst (partSpace ω x) Δ[1])
      (rfl : fst _ _ ≫ partSpace.base ω β x = _)).IsEquivalence]
    (hτ : τ = factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl)
      (sectionsFunctor p r hc.2.2.1) (sectionsFunctor_fst_ends p _) (hc.pullFunctor_left p)
      (hc.pullFunctor_right p)) :
    ∃ e, (PartSections.index ω β p x).map (τ.hom.app Z) = eqToHom e :=
  map_factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl) (sectionsFunctor p r hc.2.2.1)
    (sectionsFunctor_fst_ends p _) (hc.pullFunctor_left p) (hc.pullFunctor_right p)
    (PartSections.index ω β p x)
    ((sectionsFunctor_index p _ _).trans (sectionsFunctor_index p _ _).symm) τ hτ Z

/-- It lies over identities of pointed sets. -/
theorem IsCylinder.index_map_pullIso (hc : IsCylinder h h' r) (Z : PartSections ω β p y) :
    ∃ e, (PartSections.index ω β p x).map ((hc.pullIso hp).hom.app Z) = eqToHom e :=
  have := isEquivalence_sectionsFunctor_fst hp (partSpace.base ω β x)
  hc.index_map_of_eq Z (hc.pullIso hp) (hc.pullIso_def hp)

variable {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)

/-- An isomorphism of pullback functors that comes from a cylinder carries the arrow of sections
of the first transport to that of the second. -/
theorem IsCylinder.valueHom_comp_of_eq (hc : IsCylinder h h' r)
    (τ : h.pullFunctor p ≅ h'.pullFunctor p)
    [(sectionsFunctor p (fst (partSpace ω x) Δ[1])
      (rfl : fst _ _ ≫ partSpace.base ω β x = _)).IsEquivalence]
    (hτ : τ = factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl)
      (sectionsFunctor p r hc.2.2.1) (sectionsFunctor_fst_ends p _) (hc.pullFunctor_left p)
      (hc.pullFunctor_right p)) :
    h.valueHom hs ≫ τ.hom.app (valueObj hs y) = h'.valueHom hs := by
  obtain ⟨e, e₀, e₁⟩ := hc.exists_valueEdge hs
  let Θ : (sectionsFunctor p (fst (partSpace ω x) Δ[1])
      (rfl : fst _ _ ≫ partSpace.base ω β x = _)).obj (valueObj hs x) ⟶
        (sectionsFunctor p r hc.2.2.1).obj (valueObj hs y) :=
    HomotopyCategory.homMk e.toTruncated
  have hX : (sectionsFunctor p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _)).obj
      ((sectionsFunctor p (fst (partSpace ω x) Δ[1])
        (rfl : fst _ _ ≫ partSpace.base ω β x = _)).obj (valueObj hs x)) = valueObj hs x :=
    mapHomotopyCategory_obj_obj_mk (sectionsPullback p (fst (partSpace ω x) Δ[1]) rfl)
      (sectionsPullback p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _))
      ((e.map _).src_eq.symm.trans ((congrArg _ e₀).trans (h.valueEdge hs).src_eq))
  exact comp_factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl)
    (sectionsFunctor p r hc.2.2.1) (sectionsFunctor_fst_ends p _) (hc.pullFunctor_left p)
    (hc.pullFunctor_right p) τ hτ Θ hX
    (homMk_heq_of_edge_eq (sectionsPullback p ι₀ _) e (h.valueEdge hs) e₀)
    (homMk_heq_of_edge_eq (sectionsPullback p ι₁ _) e (h'.valueEdge hs) e₁)

/-- **A cylinder carries the arrow of sections of the first transport to that of the second.** -/
theorem IsCylinder.valueHom_pullIso (hc : IsCylinder h h' r) :
    h.valueHom hs ≫ (hc.pullIso hp).hom.app (valueObj hs y) = h'.valueHom hs :=
  have := isEquivalence_sectionsFunctor_fst hp (partSpace.base ω β x)
  hc.valueHom_comp_of_eq hs (hc.pullIso hp) (hc.pullIso_def hp)

/-- **The arrow of sections of a composite** is the composite of the arrows. -/
theorem IsComposite.valueHom_comp {h : PartTransport ω β f} {h' : PartTransport ω β g}
    {h'' : PartTransport ω β (f ≫ g)} (hc : IsComposite h h' h'') :
    h''.valueHom hs ≍ h.valueHom hs ≫ (h.pullFunctor p).map (h'.valueHom hs) := by
  obtain ⟨v, v₂, v₀, v₁⟩ := hc.exists_triangle hs
  have ht := hc.1
  have ez : (h.restrict p).app _ ((h'.restrict p).app _ (SSet.yonedaEquiv (partValue z hs))) =
      (h''.restrict p).app _ (SSet.yonedaEquiv (partValue z hs)) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (PartTransport.restrict_comp p h h' h'' ht) _) _
  refine homMk_heq_comp_map (h.restrict p) (h.valueEdge hs)
    (h'.valueEdge hs) (h''.valueEdge hs) ez.symm (SSet.yonedaEquiv v) ?_ ?_ ?_
  · exact (stdSimplex.yonedaEquiv_δ_comp v 2).symm.trans (congrArg SSet.yonedaEquiv v₂)
  · refine (stdSimplex.yonedaEquiv_δ_comp v 0).symm.trans
      ((congrArg SSet.yonedaEquiv (v₀.trans (congrArg (h'.edgeValue hs ≫ ·)
        (coCartesianSectionsRestrict_eqToHom p _ h.target_base)))).trans ?_)
    exact SSet.yonedaEquiv_comp _ _
  · exact (stdSimplex.yonedaEquiv_δ_comp v 1).symm.trans (congrArg SSet.yonedaEquiv v₁)

end PartTransport

end LanglandsSpectral
