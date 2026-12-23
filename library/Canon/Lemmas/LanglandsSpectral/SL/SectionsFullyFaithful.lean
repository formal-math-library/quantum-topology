import Canon.Lemmas.InfinityCat.CoCartesianSectionsFullyFaithful
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.MarkedDescent.Equivalence
import Canon.Lemmas.LanglandsSpectral.SL.RoundTripsOverVertex
import Canon.Lemmas.LanglandsSpectral.SL.SectionsOfFamilies
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# A cone of sections is fully faithful when restriction to the mapping simplex is

Let the values of a diagram `D` represent the coCartesian sections over the values of `P`, and
let a map `h` from the mapping simplex of `P` to `Y` be given by a cocone.  If restriction of
sections along `h` is a homotopy equivalence for every left fibration, the morphisms of
coCartesian sections over `Y` are the classes of vertical transformations between their sections
of the family of restrictions of `D` (Lurie, *Higher topos theory*, Proposition 3.3.3.1).

## Main results

* `LanglandsSpectral.homMk_eq_of_cls_sectionArrow_eq`: faithfulness.
* `LanglandsSpectral.exists_cls_eq_cls_sectionArrow`: fullness.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.Monadicity LanglandsStatement SSet
open InfinityCat.MapEdge (cls)

noncomputable section

namespace LanglandsSpectral

variable {C : Type u} [SmallCategory C]

/-- Maps to the opposite of a nerve are determined by their values on edges. -/
theorem opNerve_hom_ext {Z : SSet.{u}} {f g : Z ⟶ (nerve C).op}
    (h : ∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) : f = g := by
  refine opEquivalence.fullyFaithfulFunctor.map_injective
    ((cancel_mono (opFunctorCompOpFunctorIso.hom.app (nerve C))).1
      (nerve_hom_ext_of_edges fun z => ?_))
  obtain ⟨z, rfl⟩ := opObjEquiv.symm.surjective z
  exact congrArg (fun x => (opFunctorCompOpFunctorIso.hom.app (nerve C)).app _
    (opObjEquiv.symm x)) (h z)

/-- Every edge of the standard triangle lies in a face. -/
theorem exists_δ_two_edge (f : (Δ[2] : SSet.{u}) _⦋1⦌) :
    ∃ (i : Fin 3) (g : (Δ[1] : SSet.{u}) _⦋1⦌), (stdSimplex.δ i).app _ g = f := by
  obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective f
  have key : ∀ x y : Fin 3, x ≤ y → ∃ (i : Fin 3) (a b : Fin 2),
      a ≤ b ∧ i.succAbove a = x ∧ i.succAbove b = y := by decide
  obtain ⟨i, a, b, hab, ha, hb⟩ := key _ _ (φ.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide))
  refine ⟨i, stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨![a, b], Fin.monotone_iff_le_succ.2 fun j => by fin_cases j; exact hab⟩),
    congrArg stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun j => ?_)))⟩
  fin_cases j
  · exact ha
  · exact hb

/-- A map of a triangle over the base whose sides are vertical is vertical. -/
theorem comp_proj_eq_fst {N : SSet.{u}} {p : N ⟶ (nerve C).op}
    (σ : (nerve C).op ⊗ (Δ[2] : SSet.{u}) ⟶ N)
    (hσ : ∀ i : Fin 3, ((nerve C).op ◁ stdSimplex.δ i ≫ σ) ≫ p = fst _ _) :
    σ ≫ p = fst _ _ := by
  refine opNerve_hom_ext fun z => ?_
  obtain ⟨i, g, hg⟩ := exists_δ_two_edge z.2
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hσ i) (op ⦋1⦌))
    ((z.1, g) : (nerve C).op _⦋1⦌ × (Δ[1] : SSet.{u}) _⦋1⦌)
  exact ((congrArg (fun w => (σ ≫ p).app (op ⦋1⦌)
    ((z.1, w) : (nerve C).op _⦋1⦌ × (Δ[2] : SSet.{u}) _⦋1⦌)) hg).symm.trans h :)

variable {P : Cᵒᵖ ⥤ SSet.{u}} {D : C ⥤ SSet.{u}} {M B Y N T : SSet.{u}}
  {ev : ∀ J : C, P.obj (op J) ⊗ D.obj J ⟶ M}
  (hev : ∀ {I J : C} (f : I ⟶ J), P.map f.op ▷ D.obj I ≫ ev I = P.obj (op J) ◁ D.map f ≫ ev J)
  {q : M ⟶ B} {G : Y ⊗ N ⟶ B} {t₀ : N _⦋0⦌} {leg : ∀ J : C, P.obj (op J) ⟶ Y}
  (hevq : ∀ J : C, ev J ≫ q = fst _ _ ≫ leg J ≫ sectionsAt.base G t₀)
  {h : firstVertexSimplex P ⟶ Y}
  (hh : ∀ (k : SimplexCategory) (e : (nerve C).op.obj (op k))
    (x : (P.obj (op (lastOf e))).obj (op k)),
    h.app (op k) (cellEquiv P k ⟨e, x⟩) = (leg (lastOf e)).app (op k) x)

include hh in
/-- The maps of the mapping simplex of a simplex of the base go to `Y` by the leg at its first
object. -/
theorem cellInclusion_comp (hleg : ∀ {I J : C} (f : I ⟶ J), P.map f.op ≫ leg I = leg J)
    {k : SimplexCategory} (a : ((nerve C).op ⊗ T).obj (op k)) :
    cellInclusion a.1 ≫ h = fst _ _ ≫ leg (lastOf a.1) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨y, f⟩ => ?_
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective f
  obtain ⟨m⟩ := m
  obtain ⟨ψ, rfl⟩ : ∃ ψ : m ⟶ k, g = SimplexCategory.rev.map ψ :=
    ⟨SimplexCategory.rev.map g, (SimplexCategory.rev_map_rev_map g).symm⟩
  change h.app (op m) ((cellInclusion a.1).app (op m)
      (y, stdSimplex.objEquiv.symm (SimplexCategory.rev.map ψ))) =
    (leg (lastOf a.1)).app (op m) y
  rw [cellInclusion_app_rev]
  refine (hh m _ _).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (hleg (baseTransition ψ (opObjEquiv.symm a))) (op m)) y

include hevq hh in
/-- The reading of a map over the base lies over the base of the restricted sections. -/
theorem reading_comp_base (g : (nerve C).op ⊗ T ⟶ restrictionFamily D)
    (hg : g ≫ restrictionFamily.proj D = fst _ _) :
    reading hev g hg ≫ q = fst _ _ ≫ sectionsAt.base (h ▷ N ≫ G) t₀ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => ?_
  obtain ⟨k⟩ := n
  obtain ⟨⟨e, x⟩, rfl⟩ := (cellEquiv P k).surjective z
  change q.app (op k) ((readingHom hev (familyOfHom g hg)).app (op k) (cellEquiv P k ⟨e, x⟩, t)) =
    (sectionsAt.base G t₀).app (op k) (h.app (op k) (cellEquiv P k ⟨e, x⟩))
  rw [readingHom_app]
  refine Eq.trans ?_ (congrArg ((sectionsAt.base G t₀).app (op k)) (hh k e x)).symm
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (hevq (lastOf e)) (op k))
    ((x, familyValue (familyOfHom g hg) ((e, t) : ((nerve C).op ⊗ T).obj (op k))) :
      (P.obj (op (lastOf e))).obj (op k) × (D.obj (lastOf e)).obj (op k))

/-- Restriction of the sections to the mapping simplex. -/
abbrev restrictToCells (q : M ⟶ B) (G : Y ⊗ N ⟶ B) (t₀ : N _⦋0⦌)
    (h : firstVertexSimplex P ⟶ Y) :
    (sectionsAt q G t₀ : SSet.{u}) ⟶ sectionsAt q (h ▷ N ≫ G) t₀ :=
  fibreMap (coCartesianSectionsRestrict q G h) (coCartesianSectionsRestrict_proj q G h) t₀

variable {α : (Functor.const C).obj (sectionsAt q G t₀ : SSet.{u}) ⟶ D}
  (hγ : ∀ J : C, P.obj (op J) ◁ α.app J ≫ ev J =
    leg J ▷ (sectionsAt q G t₀ : SSet.{u}) ≫ sectionsAt.family q G t₀)

/-- The section of the family that a map to the sections gives. -/
abbrev familySection (α : (Functor.const C).obj (sectionsAt q G t₀ : SSet.{u}) ⟶ D)
    (τ : T ⟶ (sectionsAt q G t₀ : SSet.{u})) : (nerve C).op ⊗ T ⟶ restrictionFamily D :=
  lift (snd _ _ ≫ τ) (fst _ _) ≫ restrictionFamilyCone α

/-- The section of the family of a map to the sections is vertical. -/
theorem familySection_proj (τ : T ⟶ (sectionsAt q G t₀ : SSet.{u})) :
    familySection α τ ≫ restrictionFamily.proj D = fst _ _ :=
  rfl

include hγ hh in
/-- The reading of the section of a map to the sections is its restriction. -/
theorem reading_familySection (τ : T ⟶ (sectionsAt q G t₀ : SSet.{u})) :
    reading hev (familySection α τ) (familySection_proj τ) =
      firstVertexSimplex P ◁ (τ ≫ restrictToCells q G t₀ h) ≫
        sectionsAt.family q (h ▷ N ≫ G) t₀ := by
  rw [reading_cone hev α τ _ leg _ hγ h hh, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_fibreMap_restrict_family, ← Category.assoc, ← Category.assoc]
  rfl

variable (hinj : ∀ (J : C) (k : SimplexCategory) (x y : (D.obj J).obj (op k)),
    P.obj (op J) ◁ SSet.yonedaEquiv.symm x ≫ ev J =
      P.obj (op J) ◁ SSet.yonedaEquiv.symm y ≫ ev J → x = y)

include hγ hh hinj in
/-- A vertical map that reads as the restriction of a map to the sections is its section. -/
theorem eq_familySection_of_reading (g : (nerve C).op ⊗ T ⟶ restrictionFamily D)
    (hg : g ≫ restrictionFamily.proj D = fst _ _) (τ : T ⟶ (sectionsAt q G t₀ : SSet.{u}))
    (hr : reading hev g hg = firstVertexSimplex P ◁ (τ ≫ restrictToCells q G t₀ h) ≫
      sectionsAt.family q (h ▷ N ≫ G) t₀) : g = familySection α τ :=
  reading_injective hev hinj hg (familySection_proj τ)
    (hr.trans (reading_familySection hev hh hγ τ).symm)

include hevq hh in
/-- A vertical map whose restrictions to the vertices read as sections reads as a map to the
sections. -/
theorem exists_reading_lift (g : (nerve C).op ⊗ T ⟶ restrictionFamily D)
    (hg : g ≫ restrictionFamily.proj D = fst _ _)
    (hv : ∀ y : T _⦋0⦌, ∃ x : (sectionsAt q (h ▷ N ≫ G) t₀ : SSet.{u}) _⦋0⦌,
      lift (𝟙 _) (SSet.const y) ≫ reading hev g hg = sectionsAt.value q (h ▷ N ≫ G) t₀ x) :
    ∃ φ : T ⟶ (sectionsAt q (h ▷ N ≫ G) t₀ : SSet.{u}),
      firstVertexSimplex P ◁ φ ≫ sectionsAt.family q (h ▷ N ≫ G) t₀ = reading hev g hg :=
  sectionsAt.exists_lift _ (reading_comp_base hev hevq hh g hg) fun y e => by
    obtain ⟨x, hx⟩ := hv y
    rw [hx]
    exact sectionsAt.isCoCartesianEdge_value x e

variable (hleg : ∀ {I J : C} (f : I ⟶ J), P.map f.op ≫ leg I = leg J)
  (hsurj : ∀ (J : C) (k : SimplexCategory) (l : P.obj (op J) ⊗ SSet.stdSimplex.obj k ⟶ M),
    l ≫ q = fst _ _ ≫ leg J ≫ sectionsAt.base G t₀ →
    (∀ (y : (SSet.stdSimplex.{u}.obj k) _⦋0⦌) (e : (P.obj (op J)) _⦋1⦌),
      IsCoCartesianEdge q ((lift (𝟙 _) (SSet.const y) ≫ l).app _ e)) →
    ∃ x : (D.obj J).obj (op k), P.obj (op J) ◁ SSet.yonedaEquiv.symm x ≫ ev J = l)

/-- A map of two variables with coCartesian values, restricted along maps of both, has
coCartesian values. -/
theorem isCoCartesianEdge_lift_whiskerLeft {A Δ Z S : SSet.{u}} (i : A ⊗ Δ ⟶ Z) (t : Δ ⟶ T)
    (φ : T ⟶ S) (F : Z ⊗ S ⟶ M)
    (hF : ∀ (v : S _⦋0⦌) (e : Z _⦋1⦌),
      IsCoCartesianEdge q ((lift (𝟙 Z) (SSet.const v) ≫ F).app _ e))
    (y : Δ _⦋0⦌) (e : A _⦋1⦌) :
    IsCoCartesianEdge q
      ((lift (𝟙 A) (SSet.const y) ≫ lift i (snd _ _ ≫ t) ≫ Z ◁ φ ≫ F).app _ e) := by
  have h₃ : lift (𝟙 A) (SSet.const y) ≫ lift i (snd _ _ ≫ t) ≫ Z ◁ φ ≫ F =
      (lift (𝟙 A) (SSet.const y) ≫ i) ≫
        lift (𝟙 Z) (SSet.const (φ.app _ (t.app _ y))) ≫ F := by
    simp only [← Category.assoc]
    refine congrArg (· ≫ F) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    simp only [Category.assoc, whiskerLeft_snd, lift_snd, lift_snd_assoc, comp_const, const_comp]
    rfl
  rw [h₃]
  exact hF _ _

include hleg hh in
/-- Restrictions of a map to the sections to the simplices of the base lie over the legs. -/
theorem cellInclusion_family_comp
    (φ : T ⟶ (sectionsAt q (h ▷ N ≫ G) t₀ : SSet.{u})) {k : SimplexCategory}
    (a : ((nerve C).op ⊗ T).obj (op k)) :
    (lift (cellInclusion a.1) (snd _ _ ≫ SSet.yonedaEquiv.symm a.2) ≫
        firstVertexSimplex P ◁ φ ≫ sectionsAt.family q (h ▷ N ≫ G) t₀) ≫ q =
      fst _ _ ≫ leg (lastOf a.1) ≫ sectionsAt.base G t₀ := by
  have e : sectionsAt.base (h ▷ N ≫ G) t₀ = h ≫ sectionsAt.base G t₀ := by
    rw [sectionsAt.base, sectionsAt.base, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const]))
  rw [Category.assoc, Category.assoc, sectionsAt.family_comp (q := q) (G := h ▷ N ≫ G) (t := t₀),
    whiskerLeft_fst_assoc, lift_fst_assoc, e, reassoc_of% cellInclusion_comp hh hleg a]

include hev hinj hleg hh hsurj in
/-- A map to the sections over the mapping simplex is the reading of a vertical map. -/
theorem exists_reading_eq_sections (φ : T ⟶ (sectionsAt q (h ▷ N ≫ G) t₀ : SSet.{u})) :
    ∃ (g : (nerve C).op ⊗ T ⟶ restrictionFamily D)
      (hg : g ≫ restrictionFamily.proj D = fst _ _),
      reading hev g hg =
        firstVertexSimplex P ◁ φ ≫ sectionsAt.family q (h ▷ N ≫ G) t₀ := by
  refine exists_reading_eq hev hinj _ fun k a => ?_
  obtain ⟨x, hx⟩ := hsurj (lastOf a.1) k
    (lift (cellInclusion a.1) (snd _ _ ≫ SSet.yonedaEquiv.symm a.2) ≫
      firstVertexSimplex P ◁ φ ≫ sectionsAt.family q (h ▷ N ≫ G) t₀)
    (cellInclusion_family_comp hh hleg φ a)
    (isCoCartesianEdge_lift_whiskerLeft _ _ φ _ fun v e => sectionsAt.isCoCartesianEdge_value v e)
  exact ⟨x, hx.symm⟩

variable [Quasicategory (sectionsAt q G t₀ : SSet.{u})] [Quasicategory (restrictionFamily D)]
  (hq : IsCoCartesianFibration q)
  (hloc : ∀ {X : SSet.{u}} (p : X ⟶ Y), SSet.leftFibrations p →
    InfinityFoundations.IsHomotopyEquivalence (mapOver.restrict h p))
  {a b : (sectionsAt q G t₀ : SSet.{u}) _⦋0⦌}

omit [Quasicategory (sectionsAt q G t₀ : SSet.{u})] [Quasicategory (restrictionFamily D)] in
/-- The transformation of an edge of sections is the section of the family of its map. -/
theorem sectionArrow_eq_familySection (θ : Edge a b) :
    sectionArrow (restrictionFamilyCone α) θ = familySection α (SSet.yonedaEquiv.symm θ.edge) :=
  rfl

omit [Quasicategory (sectionsAt q G t₀ : SSet.{u})] [Quasicategory (restrictionFamily D)] in
/-- The constant transformation of a section is the section of the family of a constant map. -/
theorem fst_comp_eq_familySection (b : (sectionsAt q G t₀ : SSet.{u}) _⦋0⦌) :
    fst _ _ ≫ lift (SSet.const b) (𝟙 (nerve C).op) ≫ restrictionFamilyCone α =
      familySection α (SSet.const b : T ⟶ _) := by
  rw [familySection, ← Category.assoc]
  exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp))

/-- The classes of two edges agree when a triangle joins them with a degenerate edge. -/
theorem homMk_eq_of_triangle {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌} (e e' : Edge x y)
    (s : Δ[2] ⟶ X) (h₂ : stdSimplex.δ 2 ≫ s = SSet.yonedaEquiv.symm e.edge)
    (h₀ : stdSimplex.δ 0 ≫ s = SSet.const y)
    (h₁ : stdSimplex.δ 1 ≫ s = SSet.yonedaEquiv.symm e'.edge) :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  have face : ∀ (i : Fin 3) (d : Δ[1] ⟶ X), stdSimplex.δ i ≫ s = d →
      X.δ i (SSet.yonedaEquiv s) = SSet.yonedaEquiv d := fun i d hd => by
    rw [← yonedaEquiv_δ_comp i s, hd]
  let c : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk (SSet.yonedaEquiv s)
    ((face 2 _ h₂).trans (Equiv.apply_symm_apply _ _))
    ((face 0 _ h₀).trans (SSet.const_app_edge y (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))))
    ((face 1 _ h₁).trans (Equiv.apply_symm_apply _ _))
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) y).symm)).trans
      ((TwoCells.nonempty_compStruct_iff e (Edge.id y) e').1 ⟨c⟩)

include hev hevq hh hγ hq hloc in
/-- **The cone of sections is faithful.** -/
theorem homMk_eq_of_cls_sectionArrow_eq (θ θ' : Edge a b)
    (e : cls (sectionArrow (restrictionFamilyCone α) θ) (ι₀_sectionArrow _ θ)
        (ι₁_sectionArrow _ θ) =
      cls (sectionArrow (restrictionFamilyCone α) θ') (ι₀_sectionArrow _ θ')
        (ι₁_sectionArrow _ θ')) :
    Truncated.HomotopyCategory.homMk θ.toTruncated =
      Truncated.HomotopyCategory.homMk θ'.toTruncated := by
  have := MarkedPair.quasicategory_sectionsAt (g := h ▷ N ≫ G) (t := t₀) hq.1
  have e' : cls (sectionArrow (restrictionFamilyCone α) θ) (ι₀_sectionArrow _ θ)
        (ι₁_sectionArrow _ θ) ≫
      cls (f := lift (SSet.const b) (𝟙 (nerve C).op) ≫ restrictionFamilyCone α)
        (fst _ Δ[1] ≫ lift (SSet.const b) (𝟙 (nerve C).op) ≫ restrictionFamilyCone α)
        (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) =
      cls (sectionArrow (restrictionFamilyCone α) θ') (ι₀_sectionArrow _ θ')
        (ι₁_sectionArrow _ θ') := by
    rw [MapEdge.cls_fst, Category.comp_id, e]
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 e'
  rw [sectionArrow_eq_familySection] at h₂ h₁
  rw [fst_comp_eq_familySection] at h₀
  have hσ : σ ≫ restrictionFamily.proj D = fst _ _ := comp_proj_eq_fst σ fun i => by
    fin_cases i
    · exact (congrArg (· ≫ restrictionFamily.proj D) h₀).trans (familySection_proj _)
    · exact (congrArg (· ≫ restrictionFamily.proj D) h₁).trans (familySection_proj _)
    · exact (congrArg (· ≫ restrictionFamily.proj D) h₂).trans (familySection_proj _)
  have face : ∀ (i : Fin 3) (τ : Δ[1] ⟶ (sectionsAt q G t₀ : SSet.{u})),
      (nerve C).op ◁ stdSimplex.δ i ≫ σ = familySection α τ →
      firstVertexSimplex P ◁ stdSimplex.δ i ≫ reading hev σ hσ =
        firstVertexSimplex P ◁ (τ ≫ restrictToCells q G t₀ h) ≫
          sectionsAt.family q (h ▷ N ≫ G) t₀ := fun i τ hi => by
    rw [← reading_familySection hev hh hγ τ, ← reading_comp hev (stdSimplex.δ i) σ hσ
      ((congrArg (· ≫ restrictionFamily.proj D) hi).trans (familySection_proj _))]
    simp only [hi]
  obtain ⟨φ, hφ⟩ := exists_reading_lift hev hevq hh σ hσ fun y => by
    obtain ⟨i, y', τ, hτ, rfl⟩ : ∃ (i : Fin 3) (y' : (Δ[1] : SSet.{u}) _⦋0⦌)
        (τ : Δ[1] ⟶ (sectionsAt q G t₀ : SSet.{u})),
        (nerve C).op ◁ stdSimplex.δ i ≫ σ = familySection α τ ∧
          (stdSimplex.δ i).app _ y' = y := by
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      fin_cases j
      · exact ⟨2, stdSimplex.obj₀Equiv.symm 0, _, h₂,
          stdSimplex.obj₀Equiv.injective rfl⟩
      · exact ⟨2, stdSimplex.obj₀Equiv.symm 1, _, h₂,
          stdSimplex.obj₀Equiv.injective rfl⟩
      · exact ⟨0, stdSimplex.obj₀Equiv.symm 1, _, h₀,
          stdSimplex.obj₀Equiv.injective rfl⟩
    refine ⟨(restrictToCells q G t₀ h).app _ (τ.app _ y'), ?_⟩
    rw [← SSet.const_comp, ← lift_whiskerLeft, Category.assoc, face i τ hτ, ← Category.assoc,
      lift_whiskerLeft, const_comp]
    rfl
  have hφi : ∀ (i : Fin 3) (τ : Δ[1] ⟶ (sectionsAt q G t₀ : SSet.{u})),
      (nerve C).op ◁ stdSimplex.δ i ≫ σ = familySection α τ →
      stdSimplex.δ i ≫ φ = τ ≫ restrictToCells q G t₀ h := fun i τ hi => sectionsAt.hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, face i τ hi])
  have key := homMk_eq_of_triangle (θ.map (restrictToCells q G t₀ h))
    (θ'.map (restrictToCells q G t₀ h)) φ
    ((hφi 2 _ h₂).trans (yonedaEquiv_symm_comp θ.edge _))
    ((hφi 0 _ h₀).trans (const_comp b _))
    ((hφi 1 _ h₁).trans (yonedaEquiv_symm_comp θ'.edge _))
  exact (MappingClass.bijective_map_of_isHomotopyEquivalence (restrictToCells q G t₀ h)
    (isFullyFaithful_iff.1 (isFullyFaithful_fibreMap_coCartesianSectionsRestrict hq hloc G t₀) a
      b)).1
    ((Truncated.mapHomotopyCategory_homMk _ _).trans
      (key.trans (Truncated.mapHomotopyCategory_homMk _ _).symm))

include hev hevq hh hγ hinj hq hloc hleg hsurj in
/-- **The cone of sections is full**: every vertical transformation of sections has the class of
the transformation of an edge. -/
theorem exists_cls_eq_cls_sectionArrow (c : (nerve C).op ⊗ Δ[1] ⟶ restrictionFamily D)
    (c₀ : ι₀ ≫ c = lift (SSet.const a) (𝟙 _) ≫ restrictionFamilyCone α)
    (c₁ : ι₁ ≫ c = lift (SSet.const b) (𝟙 _) ≫ restrictionFamilyCone α)
    (hc : c ≫ restrictionFamily.proj D = fst _ _) :
    ∃ θ : Edge a b, cls (sectionArrow (restrictionFamilyCone α) θ) (ι₀_sectionArrow _ θ)
      (ι₁_sectionArrow _ θ) = cls c c₀ c₁ := by
  have := MarkedPair.quasicategory_sectionsAt (g := h ▷ N ≫ G) (t := t₀) hq.1
  let R := restrictToCells q G t₀ h
  have hend : ∀ (i : Fin 2) (x : (sectionsAt q G t₀ : SSet.{u}) _⦋0⦌),
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ c =
        lift (SSet.const x) (𝟙 _) ≫ restrictionFamilyCone α →
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ reading hev c hc =
        sectionsAt.value q (h ▷ N ≫ G) t₀ (R.app _ x) := fun i x hx => by
    let v : Δ[0] ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
    have hvc : (nerve C).op ◁ v ≫ c = familySection α (SSet.const x) := by
      rw [← fst_comp_eq_familySection, ← hx, ← Category.assoc]
      refine congrArg (· ≫ c) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp [v, comp_const]
    have e : lift (𝟙 (firstVertexSimplex P)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ firstVertexSimplex P ◁ v := by
      rw [lift_whiskerLeft, const_comp]
      rfl
    have h₁ : firstVertexSimplex P ◁ v ≫ reading hev c hc =
        firstVertexSimplex P ◁ ((SSet.const x : Δ[0] ⟶ _) ≫ R) ≫
          sectionsAt.family q (h ▷ N ≫ G) t₀ := by
      rw [← reading_familySection hev hh hγ (SSet.const x : Δ[0] ⟶ _), ← reading_comp hev v c hc
        (by rw [hvc]; exact familySection_proj _)]
      simp only [hvc]
    rw [e, Category.assoc, h₁, const_comp, sectionsAt.whiskerLeft_const_eq_value,
      lift_fst_assoc, Category.id_comp]
  obtain ⟨φ, hφ⟩ := exists_reading_lift hev hevq hh c hc fun y => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    match i with
    | 0 => exact ⟨_, hend 0 a c₀⟩
    | 1 => exact ⟨_, hend 1 b c₁⟩
  have hφv : ∀ (i : Fin 2) (x : (sectionsAt q G t₀ : SSet.{u}) _⦋0⦌),
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ c =
        lift (SSet.const x) (𝟙 _) ≫ restrictionFamilyCone α →
      φ.app _ (stdSimplex.obj₀Equiv.symm i) = R.app _ x := fun i x hx => by
    have e : (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ φ =
        SSet.const (R.app _ x) := sectionsAt.hom_ext (by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ,
        sectionsAt.whiskerLeft_const_eq_value, ← hend i x hx, ← Category.assoc]
      refine congrArg (· ≫ reading hev c hc) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp [comp_const])
    rw [const_comp] at e
    simpa only [yonedaEquiv_const] using congrArg SSet.yonedaEquiv e
  let d : Edge (R.app _ a) (R.app _ b) := Edge.mk (SSet.yonedaEquiv φ)
    (by rw [← yonedaEquiv_symm_app_vertex_zero, Equiv.symm_apply_apply]; exact hφv 0 a c₀)
    (by rw [← yonedaEquiv_symm_app_vertex_one, Equiv.symm_apply_apply]; exact hφv 1 b c₁)
  obtain ⟨m, hm⟩ := (MappingClass.bijective_map_of_isHomotopyEquivalence R
    (isFullyFaithful_iff.1 (isFullyFaithful_fibreMap_coCartesianSectionsRestrict hq hloc G t₀) a
      b)).2
    (Truncated.HomotopyCategory.homMk d.toTruncated)
  obtain ⟨θ, rfl⟩ := TwoCells.exists_homMk_eq m
  replace hm := (Truncated.mapHomotopyCategory_homMk _ _).symm.trans hm
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (θ.map R) (Edge.id _) d).2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
      (V := (truncation 2).obj (sectionsAt q (h ▷ N ≫ G) t₀ : SSet.{u})) (R.app _ b))).trans
      ((Category.comp_id _).trans hm))
  refine ⟨θ, ?_⟩
  obtain ⟨σ, hσ, hσs⟩ := exists_reading_eq_sections hev hh hinj hleg hsurj
    (SSet.yonedaEquiv.symm s.simplex)
  have hface : ∀ (i : Fin 3) (g : (nerve C).op ⊗ Δ[1] ⟶ restrictionFamily D)
      (hg : g ≫ restrictionFamily.proj D = fst _ _) (d' : Δ[1] ⟶ _),
      stdSimplex.δ i ≫ SSet.yonedaEquiv.symm s.simplex = d' →
      reading hev g hg = firstVertexSimplex P ◁ d' ≫ sectionsAt.family q (h ▷ N ≫ G) t₀ →
      (nerve C).op ◁ stdSimplex.δ i ≫ σ = g := fun i g hg d' hd hr => by
    refine reading_injective hev hinj
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hσ).trans (whiskerLeft_fst _ _))) hg ?_
    rw [reading_comp hev _ σ hσ, hσs, hr, ← hd, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  have hδ : ∀ (i : Fin 3) (x : (sectionsAt q (h ▷ N ≫ G) t₀ : SSet.{u}) _⦋1⦌),
      (sectionsAt q (h ▷ N ≫ G) t₀ : SSet.{u}).δ i s.simplex = x →
      stdSimplex.δ i ≫ SSet.yonedaEquiv.symm s.simplex = SSet.yonedaEquiv.symm x :=
    fun i x hx => by
      refine SSet.yonedaEquiv.injective ?_
      rw [yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hx]
  have hconst : fst (nerve C).op Δ[1] ≫ lift (SSet.const b) (𝟙 _) ≫ restrictionFamilyCone α =
      familySection α (SSet.const b : Δ[1] ⟶ _) := fst_comp_eq_familySection b
  refine ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    (MapEdge.cls_fst (lift (SSet.const b) (𝟙 (nerve C).op) ≫ restrictionFamilyCone α)
      (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)).symm)).trans
    ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, ?_, ?_, ?_⟩)
  · refine (hface 2 _ (familySection_proj _) _ (hδ 2 _ s.d₂) ?_).trans
      (sectionArrow_eq_familySection θ).symm
    rw [reading_familySection hev hh hγ, yonedaEquiv_symm_comp]
    rfl
  · refine (hface 0 _ (familySection_proj _) _ (hδ 0 _ s.d₀) ?_).trans hconst.symm
    rw [reading_familySection hev hh hγ, const_comp]
    refine congrArg (fun r => firstVertexSimplex P ◁ r ≫ _) (SSet.yonedaEquiv.injective ?_)
    rw [Equiv.apply_symm_apply]
    exact SSet.const_app_edge (R.app _ b) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  · refine hface 1 c hc _ (hδ 1 _ s.d₁) ?_
    rw [show SSet.yonedaEquiv.symm d.edge = φ from Equiv.symm_apply_apply _ φ, hφ]

end LanglandsSpectral

end
