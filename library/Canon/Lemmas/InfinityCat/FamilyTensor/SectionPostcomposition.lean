import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Postcomposition of coCartesian sections with maps over the parameters

Let `q : X ⟶ S × N(Fin_*)`, let `f : P ⟶ S` and let `v` be a vertex of `N(Fin_*)`.  The objects
of the family over `v` form a simplicial set over `P`, and a coCartesian section over a map
`h : K ⟶ P` at `v` is a map from `K` to it over `h` with coCartesian edges.  So a map over `P`
that preserves coCartesian edges acts on these sections, and a transformation over the constant
one acts by a transformation, invertible if all its components are.

## Main definitions and results

* `InfinityCat.familyOver q f v`, with `proj` and `toTotal`.
* `InfinityCat.familyOver.exists_map`: maps act on sections.
* `InfinityCat.familyOver.exists_transformation`: transformations act on sections.
* `InfinityCat.familyOver.isInvertibleTransformation_of_forall`: invertibility is pointwise.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {X S P K L : SSet.{u}}

/-- The objects of a family over a vertex of pointed finite sets, over the parameters `P`. -/
abbrev familyOver (q : X ⟶ S ⊗ NFin.{u}) (f : P ⟶ S) (v : NFin.{u} _⦋0⦌) : SSet.{u} :=
  pullback q (CartesianMonoidalCategory.lift f (SSet.const v))

/-- The inclusion at the start of the interval, reassociated. -/
theorem whiskerLeft_ι₀_associator_inv_whiskerRight_assoc {K A B T : SSet.{u}} (g : K ⊗ A ⟶ B)
    (k : B ⊗ Δ[1] ⟶ T) :
    K ◁ (ι₀ : A ⟶ A ⊗ Δ[1]) ≫ (α_ K A Δ[1]).inv ≫ g ▷ Δ[1] ≫ k = g ≫ ι₀ ≫ k := by
  simp only [← Category.assoc]
  congr 1

/-- The inclusion at the end of the interval, reassociated. -/
theorem whiskerLeft_ι₁_associator_inv_whiskerRight_assoc {K A B T : SSet.{u}} (g : K ⊗ A ⟶ B)
    (k : B ⊗ Δ[1] ⟶ T) :
    K ◁ (ι₁ : A ⟶ A ⊗ Δ[1]) ≫ (α_ K A Δ[1]).inv ≫ g ▷ Δ[1] ≫ k = g ≫ ι₁ ≫ k := by
  simp only [← Category.assoc]
  congr 1

namespace familyOver

variable {q : X ⟶ S ⊗ NFin.{u}} {f : P ⟶ S} {v w : NFin.{u} _⦋0⦌}

variable (q f v) in
/-- The parameter of an object. -/
def proj : familyOver q f v ⟶ P :=
  pullback.snd _ _

variable (q f v) in
/-- The object in the total space of the family. -/
def toTotal : familyOver q f v ⟶ X :=
  pullback.fst _ _

/-- The square of the objects over a vertex is a pullback. -/
theorem isPullback :
    IsPullback (toTotal q f v) (proj q f v) q (CartesianMonoidalCategory.lift f (SSet.const v)) :=
  IsPullback.of_hasPullback _ _

/-- An object lies over its parameter and the vertex. -/
@[reassoc]
theorem toTotal_comp :
    toTotal q f v ≫ q = proj q f v ≫ CartesianMonoidalCategory.lift f (SSet.const v) :=
  pullback.condition

/-- Families of objects are determined by their parameters and their values. -/
theorem hom_ext {g g' : L ⟶ familyOver q f v} (h₁ : g ≫ proj q f v = g' ≫ proj q f v)
    (h₂ : g ≫ toTotal q f v = g' ≫ toTotal q f v) : g = g' :=
  pullback.hom_ext h₂ h₁

/-- The coCartesian sections at `v` over `h` lie over this map. -/
theorem base_eq (h : K ⟶ P) (v : NFin.{u} _⦋0⦌) :
    sectionsAt.base (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v =
      h ≫ CartesianMonoidalCategory.lift f (SSet.const v) := by
  ext <;> rfl

variable (q f v) in
/-- The family of the coCartesian sections over `h`, in the objects over `v`. -/
def sectionFamily (h : K ⟶ P) :
    K ⊗ (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⟶ familyOver q f v :=
  pullback.lift (sectionsAt.family q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v) (fst _ _ ≫ h)
    (by rw [sectionsAt.family_comp, base_eq, Category.assoc])

/-- The family lies over `h`. -/
@[reassoc]
theorem sectionFamily_proj (h : K ⟶ P) : sectionFamily q f v h ≫ proj q f v = fst _ _ ≫ h :=
  pullback.lift_snd _ _ _

/-- The values of the family. -/
@[reassoc]
theorem sectionFamily_toTotal (h : K ⟶ P) :
    sectionFamily q f v h ≫ toTotal q f v =
      sectionsAt.family q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v :=
  pullback.lift_fst _ _ _

/-- Maps to the sections are determined by their families. -/
theorem sectionFamily_hom_ext {h : K ⟶ P}
    {φ ψ : L ⟶ (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u})}
    (e : K ◁ φ ≫ sectionFamily q f v h = K ◁ ψ ≫ sectionFamily q f v h) : φ = ψ := by
  refine sectionsAt.hom_ext ?_
  rw [← sectionFamily_toTotal, ← Category.assoc, e, Category.assoc]

variable (q f v) in
/-- The section that a vertex is. -/
abbrev sectionMap (h : K ⟶ P)
    (a : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) _⦋0⦌) :
    K ⟶ familyOver q f v :=
  CartesianMonoidalCategory.lift (𝟙 K) (SSet.const a) ≫ sectionFamily q f v h

/-- A section lies over `h`. -/
theorem sectionMap_proj (h : K ⟶ P)
    (a : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) _⦋0⦌) :
    sectionMap q f v h a ≫ proj q f v = h := by
  rw [Category.assoc, sectionFamily_proj, lift_fst_assoc, Category.id_comp]

section Fibration

variable (hq : IsCoCartesianFibration q)

include hq

/-- The objects over a vertex form a coCartesian fibration over the parameters. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj q f v) :=
  hq.of_isPullback isPullback

variable [Quasicategory S] [Quasicategory P]

/-- The coCartesian edges are those of the family. -/
theorem isCoCartesianEdge_iff {e : (familyOver q f v) _⦋1⦌} :
    IsCoCartesianEdge (proj q f v) e ↔ IsCoCartesianEdge q ((toTotal q f v).app _ e) := by
  have := quasicategory_tensor_NFin S
  exact ⟨fun he => hq.isCoCartesianEdge_app_of_isPullback isPullback he,
    fun he => IsCoCartesianEdge.of_isPullback isPullback he⟩

/-- A section sends edges to coCartesian edges. -/
theorem isCoCartesianEdge_sectionMap (h : K ⟶ P)
    (a : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) _⦋0⦌) (e : K _⦋1⦌) :
    IsCoCartesianEdge (proj q f v) ((sectionMap q f v h a).app _ e) := by
  rw [isCoCartesianEdge_iff hq, ← NatTrans.comp_app_apply, Category.assoc, sectionFamily_toTotal]
  exact sectionsAt.isCoCartesianEdge_value a e

/-- A map of two variables over `h` with coCartesian edges along `K` gives a map to the
sections. -/
theorem exists_lift (h : K ⟶ P) (l : K ⊗ L ⟶ familyOver q f v)
    (hl : l ≫ proj q f v = fst _ _ ≫ h)
    (hle : ∀ (y : L _⦋0⦌) (e : K _⦋1⦌), IsCoCartesianEdge (proj q f v)
      ((CartesianMonoidalCategory.lift (𝟙 K) (SSet.const y) ≫ l).app _ e)) :
    ∃ φ : L ⟶ (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}),
      K ◁ φ ≫ sectionFamily q f v h = l := by
  obtain ⟨φ, hφ⟩ := sectionsAt.exists_lift (q := q) (G := h ▷ NFin.{u} ≫ f ▷ NFin.{u}) (t := v)
    (l ≫ toTotal q f v)
    (by rw [Category.assoc, toTotal_comp, reassoc_of% hl, base_eq])
    (fun y e => by
      rw [← Category.assoc, NatTrans.comp_app_apply]
      exact (isCoCartesianEdge_iff hq).1 (hle y e))
  refine ⟨φ, hom_ext ?_ ?_⟩
  · rw [Category.assoc, sectionFamily_proj, whiskerLeft_fst_assoc, hl]
  · rw [Category.assoc, sectionFamily_toTotal, hφ]

/-- A map over the parameters that preserves coCartesian edges acts on the sections. -/
theorem exists_map (Ψ : familyOver q f v ⟶ familyOver q f w)
    (hΨ : Ψ ≫ proj q f w = proj q f v)
    (hc : ∀ e, IsCoCartesianEdge (proj q f v) e → IsCoCartesianEdge (proj q f w) (Ψ.app _ e))
    (h : K ⟶ P) :
    ∃ φ : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⟶
        (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w : SSet.{u}),
      K ◁ φ ≫ sectionFamily q f w h = sectionFamily q f v h ≫ Ψ := by
  refine exists_lift hq h _ (by rw [Category.assoc, hΨ, sectionFamily_proj]) fun y e => ?_
  rw [← Category.assoc, NatTrans.comp_app_apply]
  exact hc _ (isCoCartesianEdge_sectionMap hq h y e)

/-- A transformation over the parameters between maps that act on the sections acts on them. -/
theorem exists_transformation {Ψ₀ Ψ₁ : familyOver q f v ⟶ familyOver q f w}
    (Ξ : familyOver q f v ⊗ Δ[1] ⟶ familyOver q f w)
    (h₀ : ι₀ ≫ Ξ = Ψ₀) (h₁ : ι₁ ≫ Ξ = Ψ₁) (hΞ : Ξ ≫ proj q f w = fst _ _ ≫ proj q f v)
    (h : K ⟶ P)
    {φ₀ φ₁ : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w : SSet.{u})}
    (hφ₀ : K ◁ φ₀ ≫ sectionFamily q f w h = sectionFamily q f v h ≫ Ψ₀)
    (hφ₁ : K ◁ φ₁ ≫ sectionFamily q f w h = sectionFamily q f v h ≫ Ψ₁) :
    ∃ H : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⊗ Δ[1] ⟶
        (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w : SSet.{u}),
      ι₀ ≫ H = φ₀ ∧ ι₁ ≫ H = φ₁ ∧
      K ◁ H ≫ sectionFamily q f w h =
        (α_ K _ Δ[1]).inv ≫ sectionFamily q f v h ▷ Δ[1] ≫ Ξ := by
  let A : SSet.{u} := (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u})
  let l : K ⊗ (A ⊗ Δ[1]) ⟶ familyOver q f w :=
    (α_ K A Δ[1]).inv ≫ sectionFamily q f v h ▷ Δ[1] ≫ Ξ
  have e₀ : K ◁ (ι₀ : A ⟶ A ⊗ Δ[1]) ≫ l = sectionFamily q f v h ≫ Ψ₀ := by
    rw [whiskerLeft_ι₀_associator_inv_whiskerRight_assoc, h₀]
  have e₁ : K ◁ (ι₁ : A ⟶ A ⊗ Δ[1]) ≫ l = sectionFamily q f v h ≫ Ψ₁ := by
    rw [whiskerLeft_ι₁_associator_inv_whiskerRight_assoc, h₁]
  have hs : ∀ (z : A _⦋0⦌) (ι : A ⟶ A ⊗ Δ[1]),
      CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (ι.app _ z)) ≫ l =
        CartesianMonoidalCategory.lift (𝟙 K) (SSet.const z) ≫ K ◁ ι ≫ l := fun z ι => by
    rw [lift_whiskerLeft_assoc, const_comp]
  obtain ⟨H, hH⟩ := exists_lift hq h l
    (by
      simp only [l, Category.assoc, hΞ, whiskerRight_fst_assoc, sectionFamily_proj]
      rfl)
    (fun ⟨z, i⟩ e => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
      match i with
      | 0 =>
        rw [show ((z, stdSimplex.obj₀Equiv.symm 0) : (A ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = ι₀.app _ z
            from rfl, hs, e₀, ← hφ₀, lift_whiskerLeft_assoc, const_comp]
        exact isCoCartesianEdge_sectionMap hq h _ e
      | 1 =>
        rw [show ((z, stdSimplex.obj₀Equiv.symm 1) : (A ⊗ Δ[1] : SSet.{u}) _⦋0⦌) = ι₁.app _ z
            from rfl, hs, e₁, ← hφ₁, lift_whiskerLeft_assoc, const_comp]
        exact isCoCartesianEdge_sectionMap hq h _ e)
  refine ⟨H, sectionFamily_hom_ext ?_, sectionFamily_hom_ext ?_, hH⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hH, e₀, hφ₀]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hH, e₁, hφ₁]

/-- A morphism of sections is invertible if all its values are. -/
theorem isInvertibleEdge_of_forall (h : K ⟶ P)
    (e : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) _⦋1⦌)
    (he : ∀ x : K _⦋0⦌, X.IsInvertibleEdge
      ((sectionsAt.family q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v).app _ (K.σ 0 x, e))) :
    InfinityCat.IsInvertibleEdge (Edge.mk' e) := by
  have := quasicategory_tensor_NFin S
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let G := h ▷ NFin.{u} ≫ f ▷ NFin.{u}
  refine Straightening.isInvertibleEdge_fibre
    (hq.isCoCartesianFibration_familiesProj (g := G)) e ?_
  have hd : ((coCartesianSections q G).ι ≫ snd _ _).app _ (Edge.mk' e.1).edge = NFin.{u}.σ 0 v := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibre_ι_comp (coCartesianSectionsProj q G) v) (op ⦋1⦌)) e).trans ?_
    exact const_app_one v e
  refine isCoCartesianEdge_of_isInvertibleEdge (hq.isCoCartesianFibration_familiesProj).1 _
    (isInvertibleEdge_coCartesianFamilies_of_forall (Edge.mk' e.1) hd fun x => ?_)
  refine (congrArg X.IsInvertibleEdge ?_).mpr (he x)
  rw [NatTrans.comp_app_apply]
  exact congrArg ((MonoidalClosed.uncurry ((coCartesianSections q G).ι ≫ fst _ _)).app _)
    (Prod.ext (const_app_one x e.1) rfl)

/-- A transformation of the sections given by a transformation with invertible components is
invertible. -/
theorem isInvertibleTransformation_of_forall (h : K ⟶ P)
    {H : (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u}) ⊗ Δ[1] ⟶
      (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) w : SSet.{u})}
    {Ξ : familyOver q f v ⊗ Δ[1] ⟶ familyOver q f w}
    (hH : K ◁ H ≫ sectionFamily q f w h =
      (α_ K _ Δ[1]).inv ≫ sectionFamily q f v h ▷ Δ[1] ≫ Ξ)
    (hΞ : IsInvertibleTransformation Ξ) : IsInvertibleTransformation H := fun z => by
  refine isInvertibleEdge_of_forall hq h _ fun x => ?_
  have : Quasicategory (familyOver q f w) :=
    have := (isCoCartesianFibration_proj (v := w) (f := f) hq).1
    quasicategory_of_innerFibration (proj q f w)
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (hH =≫ toTotal q f w) (op ⦋1⦌))
      ((K.σ 0 x, SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]))) :
        (K ⊗ (_ ⊗ Δ[1]) : SSet.{u}) _⦋1⦌)
  rw [Category.assoc, sectionFamily_toTotal] at e
  rw [SSet.yonedaEquiv_comp]
  refine (congrArg X.IsInvertibleEdge e).mpr ?_
  have hk := (isInvertibleEdge_iff_edge _).1
    (hΞ ((sectionFamily q f v h).app _ (x, z)))
  obtain ⟨I⟩ := hk
  refine ⟨(I.map (toTotal q f w)).ofEq (congrArg (fun t => (toTotal q f w).app _ t) ?_)⟩
  rw [Edge.mk'_edge, SSet.yonedaEquiv_comp]
  refine congrArg (Ξ.app _) (Prod.ext ?_ rfl)
  refine (const_app_one _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).trans ((σ_naturality_apply (sectionFamily q f v h) 0
    ((x, z) : (K ⊗ (sectionsAt q (h ▷ NFin.{u} ≫ f ▷ NFin.{u}) v : SSet.{u})) _⦋0⦌)).symm.trans ?_)
  exact congrArg ((sectionFamily q f v h).app _) (Prod.ext rfl
    (const_app_one z (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)

end Fibration

end familyOver

end InfinityCat
