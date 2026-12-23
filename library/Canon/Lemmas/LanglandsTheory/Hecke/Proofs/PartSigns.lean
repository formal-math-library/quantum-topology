import Canon.Lemmas.LanglandsTheory.Hecke.CentrePoints
import Canon.Lemmas.LanglandsTheory.Hecke.FibreSpaces
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.SignPush
import Canon.Lemmas.LanglandsSpectral.HK.Family.TransportIndependence

/-!
# Universal values keep signs

In a family of sheaves over the dg points of spaces over operations let monoids of central
elements move the objects over the operations of parts, compatibly with transport.  Let the value
of a section on a map of parts be universal.  If an element of square one is negated by its loops
at one leaf of the first part and is carried to identities at the others, its loops negate the
values at the second part.

## Main definitions and results

* `LanglandsTheory.Hecke.partPoint`: the points over a part among all points over the parts.
* `LanglandsTheory.Hecke.fibreModules`: the modules of a section on the fibre of a part.
* `LanglandsTheory.Hecke.pulledSheaf`: the value at a part of one position, pulled back.
* `LanglandsTheory.Hecke.isNegationEdge_of_isUniversalValue`: **universal values keep signs**.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral
open DerivedGeometry.Prestack (qcohMonoidal)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Hecke

section Universality

variable {C C' C'' D : Type*} [Category* C] [Category* C'] [Category* C''] [Category* D]
  {P : C ⥤ D} {Q : C' ⥤ D} {Q' : C'' ⥤ D}

/-- Universality passes along a functor over the base that is bijective on arrows and onto
objects. -/
theorem isUniversalOver_of_surjective (F : C' ⥤ C'') [F.Full] [F.Faithful]
    (hobj : Function.Surjective F.obj) (hF : F ⋙ Q' = Q) {R : C'' ⥤ C} {a b c : D} {φ : a ⟶ b}
    {ψ : b ⟶ c} {x : C} {y : C'} {θ : x ⟶ R.obj (F.obj y)}
    (h : IsUniversalOver P Q (F ⋙ R) φ ψ θ) : IsUniversalOver P Q' R φ ψ θ := by
  subst hF
  intro V g hg
  obtain ⟨V, rfl⟩ := hobj V
  have hlift : ∀ f : y ⟶ V, (F ⋙ Q').IsHomLift ψ f ↔ Q'.IsHomLift ψ (F.map f) := fun f =>
    ⟨fun h => IsHomLift.of_fac Q' _ _ (IsHomLift.domain_eq (F ⋙ Q') ψ f)
        (IsHomLift.codomain_eq (F ⋙ Q') ψ f) (IsHomLift.fac (F ⋙ Q') ψ f),
      fun h => IsHomLift.of_fac (F ⋙ Q') _ _ (IsHomLift.domain_eq Q' ψ (F.map f))
        (IsHomLift.codomain_eq Q' ψ (F.map f)) (IsHomLift.fac Q' ψ (F.map f))⟩
  obtain ⟨f, ⟨hf, e⟩, huniq⟩ := h g hg
  refine ⟨F.map f, ⟨(hlift f).1 hf, e⟩, fun f' hf' => ?_⟩
  obtain ⟨f', rfl⟩ := F.map_surjective f'
  exact congrArg F.map (huniq f' ⟨(hlift f').2 hf'.1, hf'.2⟩)

/-- An identification of bases after an arrow may be moved before it. -/
theorem isUniversalOver_eqToHom {R : C' ⥤ C} {a b c : D} (e : b = c) {φ : a ⟶ b} {x : C} {y : C'}
    {θ : x ⟶ R.obj y} (hθ : P.IsHomLift φ θ)
    (h : IsUniversalOver P Q R φ (eqToHom e) θ) :
    P.IsHomLift (φ ≫ eqToHom e) θ ∧ IsUniversalOver P Q R (φ ≫ eqToHom e) (𝟙 c) θ := by
  subst e
  simp only [eqToHom_refl, Category.comp_id] at h ⊢
  exact ⟨hθ, h⟩

/-- A universal arrow read between equal objects is universal. -/
theorem isUniversalArrow_comp_eqToHom {E : Type*} [Category* E] {P₀ : E ⥤ FinPtd.{w}} {a b b' : E}
    {f : a ⟶ b} (h : b = b') (hf : IsUniversalArrow P₀ f) :
    IsUniversalArrow P₀ (f ≫ eqToHom h) := by
  subst h
  simpa using hf

end Universality

section Points

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The points over a part, among the points over all parts. -/
def partPoint (x : SubOperation π σ) : partSpace ω x ⟶ partPoints ω σ :=
  pullback.lift (SSet.const (nerveEquiv.symm x)) (pullback.snd _ _) (by
    rw [← pullback.condition]
    exact (const_nerveMap_toOperation x).trans (SSet.comp_const _ _).symm)

/-- The family of the pullback of the value at a part is the section at the points over it. -/
theorem homVertexEquiv_symm_pullback_partValue {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s) {K : SSet.{w}} {a : K ⟶ B} (x : SubOperation π σ)
    (f : K ⟶ partSpace ω x) (hf : f ≫ partSpace.base ω β x = a) :
    (homVertexEquiv K E).symm
        ((sectionsPullback p f hf).app _ (SSet.yonedaEquiv (partValue x hs))).1.1 =
      f ≫ partPoint x ≫ s := by
  have hω' : (f ▷ (Δ[0] : SSet.{w}) ≫ fst _ _ ≫ pullback.snd _ _) ≫ ω =
      snd _ _ ≫ partVertex x ≫ nerveMap (SubOperation.toOperation σ) := by
    rw [Category.assoc, partVertex_toOperation, whiskerRight_snd_assoc]
  have hβ' : (f ▷ (Δ[0] : SSet.{w}) ≫ fst _ _ ≫ pullback.snd _ _) ≫ β = fst _ _ ≫ a := by
    rw [← hf]
    simp only [Category.assoc, whiskerRight_fst_assoc]
  have hv : SSet.yonedaEquiv (partsValue (partVertex x) _ hω' a hβ' hs) =
      (sectionsPullback p f hf).app _ (SSet.yonedaEquiv (partValue x hs)) :=
    (congrArg SSet.yonedaEquiv (partsValue_comp p (partVertex x) _ (partVertex_toOperation x)
      (Category.assoc _ _ _) hs f hf rfl hω' hβ')).trans (SSet.yonedaEquiv_comp _ _)
  rw [← hv]
  refine (congrArg (homVertexEquiv K E).symm
    (SSet.yonedaEquiv_comp (partsValue (partVertex x) _ hω' a hβ' hs)
      ((coCartesianSections p _).ι ≫ fst _ _)).symm).trans ?_
  have key : ∀ g : (Δ[0] : SSet.{w}) ⟶ (ihom K).obj E,
      (homVertexEquiv K E).symm (SSet.yonedaEquiv g) =
        CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
          MonoidalClosed.uncurry g := by
    intro g
    refine (Equiv.symm_apply_eq _).2 ?_
    rw [homVertexEquiv_eq_yonedaEquiv]
    refine congrArg SSet.yonedaEquiv ?_
    rw [← MonoidalClosed.curry_uncurry g, MonoidalClosed.uncurry_curry]
    refine congrArg MonoidalClosed.curry ?_
    have e : fst K (Δ[0] : SSet.{w}) ≫ CartesianMonoidalCategory.lift (𝟙 K)
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [← Category.assoc, e, Category.id_comp]
  rw [key, uncurry_partsValue]
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ s) (pullback.hom_ext ?_ ?_))).trans (Category.assoc f _ _)
  · simp only [Category.assoc, partPoint, pullback.lift_fst, lift_snd_assoc]
    rw [SSet.const_comp]
    exact (congrArg SSet.const (InfinityCat.const_app_zero _ _)).trans (SSet.comp_const _ _).symm
  · simp only [Category.assoc, partPoint, pullback.lift_snd, whiskerRight_fst_assoc,
      lift_fst_assoc, Category.id_comp]

end Points

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  {n : ℕ} {σ : ComposableArrows O n}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)

/-- The operation of a part. -/
abbrev partOperation (x : SubOperation π σ) : Operation π :=
  (SubOperation.toOperation σ).obj x

/-- The fibre over the operation of a part. -/
abbrev partFibre (x : SubOperation π σ) : ClassicalPrestack k :=
  operationFibre p hlift hfac (partOperation x)

/-- The modules of a section at the dg points of the fibre of a part. -/
abbrev fibreModules (x : SubOperation π σ) :
    (Prestack.dgPoints (partFibre hlift hfac x).deRham : SSet.{u + 1}) ⟶ moduleFamily k :=
  (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom ≫ partPoint x ≫ s

/-- The value at a part of one position, pulled back to sheaves on a prestack. -/
def pulledSheaf {Z : Prestack k} (x : SubOperation π σ) (hx : x.leaves.card = 1)
    (f : (Prestack.dgPoints Z : SSet.{u + 1}) ⟶ partSpace (pullback.fst a (toAnimated k) ≫ ω) x)
    (hf : f ≫ partSpace.base _ (pullback.snd a (toAnimated k)) x = Prestack.dgPoints.algebra Z) :
    (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(sectionsPullback (moduleFamilyProj k) f hf).app _ (SSet.yonedaEquiv (partValue x hs)), by
    refine (vertex_mem_fibre_iff (Prestack.qcohProj Z) _ _).2 ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionsPullback_proj (moduleFamilyProj k) f hf) (op ⦋0⦌))
        (SSet.yonedaEquiv (partValue x hs))).trans ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv (partsValue_proj (partVertex x) _
      (partVertex_toOperation x) _ (Category.assoc _ _ _) hs)).trans ?_
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    exact ComposableArrows.ext₀ (congrArg FinPtd.of hx)⟩

/-- Its modules are the section at the points over the part. -/
theorem sectionMap_pulledSheaf {Z : Prestack k} (x : SubOperation π σ) (hx : x.leaves.card = 1)
    (f : (Prestack.dgPoints Z : SSet.{u + 1}) ⟶ partSpace (pullback.fst a (toAnimated k) ≫ ω) x)
    (hf : f ≫ partSpace.base _ (pullback.snd a (toAnimated k)) x = Prestack.dgPoints.algebra Z) :
    Prestack.sectionMap Z (pulledSheaf hs x hx f hf) = f ≫ partPoint x ≫ s :=
  homVertexEquiv_symm_pullback_partValue hs x f hf

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {M : Type (u + 1)} [Monoid M] {m : M}

/-- The map of de Rham prestacks of the transport along a map of parts. -/
abbrev partMap {x y : SubOperation π σ} (f : x ⟶ y) :
    (partFibre hlift hfac x).deRham ⟶ (partFibre hlift hfac y).deRham :=
  ClassicalPrestack.deRhamMap
    (operationTransport p hlift hfac ((SubOperation.toOperation σ).map f))

/-- Pullback of sections to the fibre of a part. -/
abbrev toFibre (x : SubOperation π σ) :
    PartSections (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
        (moduleFamilyProj k) x ⥤
      SectionsHo (moduleFamilyProj k) (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham) :=
  sectionsFunctor (moduleFamilyProj k) (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom
    (fibreSpaceIso_hom_base hlift hfac hc hW (partOperation x))

omit [Quasicategory (DGAlgebra k)] [CharZero k] in
/-- An arrow of sections over a map of pointed sets keeps it in a fibre. -/
theorem isHomLift_toFibre_map {x : SubOperation π σ}
    {s t : PartSections (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
        (moduleFamilyProj k) x}
    {R S : FinPtd.{u + 1}} (φ : R ⟶ S) (θ : s ⟶ t)
    (hθ : (PartSections.index _ _ _ x).IsHomLift φ θ) :
    (sectionsIndex (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham)).IsHomLift φ
        ((toFibre hlift hfac hc hW x).map θ) := by
  have : (toFibre hlift hfac hc hW x ⋙ sectionsIndex _ _).IsHomLift φ θ := by
    rw [sectionsFunctor_index]
    exact hθ
  exact isHomLift_map_of_comp (toFibre hlift hfac hc hW x) (sectionsIndex _ _) φ θ

omit [Quasicategory (DGAlgebra k)] [CharZero k] in
/-- Pullback along a transport, read on the fibres, is pullback along transport of objects. -/
theorem toFibre_pullFunctor {x q : SubOperation π σ} {r : x ⟶ q}
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) r)
    (hT : (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom ≫ T.target =
      Prestack.dgPointsMap (partMap hlift hfac r) ≫
        (fibreSpaceIso hlift hfac hc hW (partOperation q)).hom) :
    T.pullFunctor (moduleFamilyProj k) ⋙ toFibre hlift hfac hc hW x =
      toFibre hlift hfac hc hW q ⋙ sectionsFunctor (moduleFamilyProj k)
        (Prestack.dgPointsMap (partMap hlift hfac r)) (Prestack.dgPointsMap_algebra _) := by
  rw [sectionsFunctor_comp, sectionsFunctor_comp]
  congr 1

variable (hW' : leftFibrations (CartesianMonoidalCategory.lift
  (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))

omit [CharZero k] in
include hm hW' in
/-- A universal value at a part of one position gives a universal arrow on the fibres. -/
theorem exists_fibre_universalArrow {x y : SubOperation π σ} (f : x ⟶ y)
    (hy : y.leaves.card = 1)
    (hu : IsUniversalValue hs f (eqToHom (congrArg FinPtd.of.{u + 1} hy))) :
    ∃ θ : (toFibre hlift hfac hc hW x).obj (valueObj hs x) ⟶
        (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap (partMap hlift hfac f))
          (Prestack.dgPointsMap_algebra _)).obj
            ((toFibre hlift hfac hc hW y).obj (valueObj hs y)),
      (sectionsIndex (moduleFamilyProj k)
          (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham)).IsHomLift
          ((SubOperation.toFinPtd σ).map f ≫ eqToHom (congrArg FinPtd.of.{u + 1} hy)) θ ∧
        IsUniversalOver
          (sectionsIndex (moduleFamilyProj k)
            (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham))
          (sectionsIndex (moduleFamilyProj k)
            (Prestack.dgPoints.algebra (partFibre hlift hfac y).deRham))
          (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap (partMap hlift hfac f))
            (Prestack.dgPointsMap_algebra _))
          ((SubOperation.toFinPtd σ).map f ≫ eqToHom (congrArg FinPtd.of.{u + 1} hy))
          (𝟙 (FinPtd.of.{u + 1} 1)) θ := by
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin (DGAlgebra k)
  have := isEquivalence_sectionsFunctor_of_iso (moduleFamilyProj k)
    (fibreSpaceIso hlift hfac hc hW (partOperation x))
    (fibreSpaceIso_hom_base hlift @hfac hc hW (partOperation x))
  have := isEquivalence_sectionsFunctor_of_iso (moduleFamilyProj k)
    (fibreSpaceIso hlift hfac hc hW (partOperation y))
    (fibreSpaceIso_hom_base hlift @hfac hc hW (partOperation y))
  obtain ⟨T, hT⟩ := exists_partTransport_transport hlift @hfac hc hW f
  have h₁ := (IsUniversalOver.map_iff (E := toFibre hlift hfac hc hW x)
    (sectionsFunctor_index _ _ _)).2 (hu.forall_transport hs hm.1 hW' T)
  have hR := toFibre_pullFunctor hlift @hfac hc hW T hT
  let e := congrArg (fun R : PartSections _ _ (moduleFamilyProj k) y ⥤ _ =>
    R.obj (valueObj hs y)) hR
  have h₂ := (isUniversalOver_congr (θ' := (toFibre hlift hfac hc hW x).map (T.valueHom hs) ≫
    eqToHom e) hR.symm rfl (CategoryTheory.comp_eqToHom_heq _ _).symm).1 h₁
  have h₃ := isUniversalOver_of_surjective (toFibre hlift hfac hc hW y)
    (surjective_sectionsFunctor_of_iso (moduleFamilyProj k) _ _) (sectionsFunctor_index _ _ _) h₂
  have := isHomLift_toFibre_map hlift @hfac hc hW _ _ (T.isHomLift_valueHom hs)
  exact ⟨_, isUniversalOver_eqToHom (congrArg FinPtd.of.{u + 1} hy)
    ((IsHomLift.eqToHom_comp_lift_iff _ _ _ e).2 this) h₃⟩

omit [Quasicategory (DGAlgebra k)] [CharZero k] in
/-- A transport to a leaf, read on the fibre, lies over the algebras. -/
theorem fibreSpace_target_base {x q : SubOperation π σ} {r : x ⟶ q}
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) r) :
    ((fibreSpaceIso hlift hfac hc hW (partOperation x)).hom ≫ T.target) ≫
        partSpace.base _ (pullback.snd a (toAnimated k)) q =
      Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham := by
  rw [Category.assoc, T.target_base]
  exact fibreSpaceIso_hom_base hlift @hfac hc hW (partOperation x)

/-- The value at a leaf, pulled back to the fibre of the part along a transport. -/
def leafSheaf {x q : SubOperation π σ} {r : x ⟶ q}
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) r)
    (hq : q.leaves.card = 1) :
    (Prestack.QCoh (partFibre hlift hfac x).deRham : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(sectionsPullback (moduleFamilyProj k) (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom
      (fibreSpaceIso_hom_base hlift hfac hc hW (partOperation x))).app _
    ((sectionsPullback (moduleFamilyProj k) T.target T.target_base).app _
      (SSet.yonedaEquiv (partValue q hs))),
    Eq.mpr (congrArg (· ∈ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionsPullback_comp (moduleFamilyProj k) T.target T.target_base
        (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom
        (fibreSpaceIso_hom_base hlift hfac hc hW (partOperation x))) _) _))
      (pulledSheaf hs q hq _ (fibreSpace_target_base hlift hfac hc hW T)).2⟩

omit [Quasicategory (DGAlgebra k)] in
/-- Its modules are those of the leaf at the images of the points. -/
theorem sectionMap_leafSheaf {x q : SubOperation π σ} {r : x ⟶ q}
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) r)
    (hT : (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom ≫ T.target =
      Prestack.dgPointsMap (partMap hlift hfac r) ≫
        (fibreSpaceIso hlift hfac hc hW (partOperation q)).hom)
    (hq : q.leaves.card = 1) :
    Prestack.sectionMap _ (leafSheaf hlift hfac hc hW hs T hq) =
      Prestack.dgPointsMap (partMap hlift hfac r) ≫
        fibreModules hlift hfac hc hW q (s := s) := by
  have e : leafSheaf hlift hfac hc hW hs T hq =
      pulledSheaf hs q hq _ (fibreSpace_target_base hlift @hfac hc hW T) :=
    Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionsPullback_comp (moduleFamilyProj k) T.target T.target_base
        (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom
        (fibreSpaceIso_hom_base hlift @hfac hc hW (partOperation x))) _) _)
  rw [e, sectionMap_pulledSheaf, ← Category.assoc, hT]
  exact Category.assoc _ _ _

/-- The object of the pulled-back value at a leaf. -/
theorem hoObj_leafSheaf {x q : SubOperation π σ} {r : x ⟶ q}
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) r)
    (hq : q.leaves.card = 1) :
    ((sheafToColours hm _).obj (SSet.hoObj (leafSheaf hlift hfac hc hW hs T hq))).1 =
      (toFibre hlift hfac hc hW x).obj
        ((T.pullFunctor (moduleFamilyProj k)).obj (valueObj hs q)) :=
  underlyingToColours_obj_val (qcohMonoidal hm _) (leafSheaf hlift hfac hc hW hs T hq)

include hm in
/-- The leaves of a part as a tuple of sheaves on its fibre. -/
theorem exists_fibre_tuple {x : SubOperation π σ} (z : Fin x.leaves.card → SubOperation π σ)
    (g : ∀ i, x ⟶ z i) (hlevel : ∀ i, x.level = (z i).level) (hz : ∀ i, (z i).leaves.card = 1)
    (hg : ∀ i, (SubOperation.toFinPtd σ).map (g i) ≫ eqToHom (congrArg FinPtd.of.{u + 1} (hz i)) =
      FinPtd.rho.{u + 1} x.leaves.card i) :
    ∃ (zs : Fin x.leaves.card →
        (Prestack.QCoh (partFibre hlift hfac x).deRham : SSet.{u + 1}) _⦋0⦌)
      (π' : ∀ i, (toFibre hlift hfac hc hW x).obj (valueObj hs x) ⟶
        ((sheafToColours hm _).obj (SSet.hoObj (zs i))).1),
      IsOperatorTuple (sectionsIndex (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham)) π' ∧
      (∀ i, Prestack.sectionMap _ (zs i) = Prestack.dgPointsMap (partMap hlift hfac (g i)) ≫
        fibreModules hlift hfac hc hW (z i) (s := s)) ∧
      ∀ i, ((sheafToColours hm _).obj (SSet.hoObj (zs i))).1 =
        (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap (partMap hlift hfac (g i)))
          (Prestack.dgPointsMap_algebra _)).obj
            ((toFibre hlift hfac hc hW (z i)).obj (valueObj hs (z i))) := by
  choose T hT using fun i => exists_partTransport_transport hlift @hfac hc hW (g i)
  let π' := fun i => (toFibre hlift hfac hc hW x).map ((T i).valueHom hs) ≫
    eqToHom (hoObj_leafSheaf hlift @hfac hc hW hs hm (T i) (hz i)).symm
  refine ⟨fun i => leafSheaf hlift hfac hc hW hs (T i) (hz i), π', fun i => ?_,
    fun i => sectionMap_leafSheaf hlift @hfac hc hW hs (T i) (hT i) (hz i),
    fun i => (hoObj_leafSheaf hlift @hfac hc hW hs hm (T i) (hz i)).trans
      (congrArg (fun R : PartSections _ _ (moduleFamilyProj k) (z i) ⥤ _ =>
        R.obj (valueObj hs (z i))) (toFibre_pullFunctor hlift @hfac hc hW (T i) (hT i)))⟩
  have hu := isUniversalArrow_comp_eqToHom
    (hoObj_leafSheaf hlift @hfac hc hW hs hm (T i) (hz i)).symm
    ((sectionsOperatorMap hm (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom
      (fibreSpaceIso_hom_base hlift @hfac hc hW (partOperation x))).preservesUniversal _
    ((T i).isUniversalArrow_valueHom_of_level_eq hm hs (hlevel i)))
  refine hu.isStronglyCocartesian ?_
  rw [← hg i]
  exact (IsHomLift.eqToHom_comp_lift_iff _ _ _ _).2 ((IsHomLift.lift_comp_eqToHom_iff _ _ _ _).2
    (isHomLift_toFibre_map hlift @hfac hc hW _ _ ((T i).isHomLift_valueHom hs)))

include hm hs hW' in
/-- **Universal values keep signs**: a universal value at a part of one position is negated by the
loops of an element of square one that negates one leaf and is trivial on the others. -/
theorem isNegationEdge_of_isUniversalValue (hm2 : m * m = 1) {x y : SubOperation π σ} (f : x ⟶ y)
    (hy : y.leaves.card = 1)
    (hu : IsUniversalValue hs f (eqToHom (congrArg FinPtd.of.{u + 1} hy)))
    (hall : ∀ i : Fin x.leaves.card, ((SubOperation.toFinPtd σ).map f ≫
      eqToHom (congrArg FinPtd.of.{u + 1} hy)) i = some (0 : Fin 1))
    (φ : M →* (partFibre hlift hfac x).baseCenter) (φ' : M →* (partFibre hlift hfac y).baseCenter)
    (hf : ∀ m a, (operationTransport p hlift hfac ((SubOperation.toOperation σ).map f)).map
      ((φ m).1.app a) = (φ' m).1.app
        ((operationTransport p hlift hfac ((SubOperation.toOperation σ).map f)).obj a))
    (z : Fin x.leaves.card → SubOperation π σ) (g : ∀ i, x ⟶ z i)
    (hlevel : ∀ i, x.level = (z i).level) (hz : ∀ i, (z i).leaves.card = 1)
    (hg : ∀ i, (SubOperation.toFinPtd σ).map (g i) ≫ eqToHom (congrArg FinPtd.of.{u + 1} (hz i)) =
      FinPtd.rho.{u + 1} x.leaves.card i)
    (j : Fin x.leaves.card) (φj : M →* (partFibre hlift hfac (z j)).baseCenter)
    (hfj : ∀ m a, (operationTransport p hlift hfac ((SubOperation.toOperation σ).map (g j))).map
      ((φ m).1.app a) = (φj m).1.app
        ((operationTransport p hlift hfac ((SubOperation.toOperation σ).map (g j))).obj a))
    (hj : ∀ v, Prestack.IsNegationEdge
      ((Prestack.dgPoints.algebra (partFibre hlift hfac (z j)).deRham).app _ v)
      ((fibreModules hlift hfac hc hW (z j) (s := s)).app _ v)
      ((fibreModules hlift hfac hc hW (z j) (s := s)).app _
        (pointLoop (partFibre hlift hfac (z j)).deRham (centrePoints φj) m v)))
    (hne : ∀ i, i ≠ j → ∀ m a,
      (operationTransport p hlift hfac ((SubOperation.toOperation σ).map (g i))).map
        ((φ m).1.app a) = 𝟙 _)
    (v : (Prestack.dgPoints (partFibre hlift hfac y).deRham : SSet.{u + 1}) _⦋0⦌) :
    Prestack.IsNegationEdge ((Prestack.dgPoints.algebra (partFibre hlift hfac y).deRham).app _ v)
      ((fibreModules hlift hfac hc hW y (s := s)).app _ v)
      ((fibreModules hlift hfac hc hW y (s := s)).app _
        (pointLoop (partFibre hlift hfac y).deRham (centrePoints φ') m v)) := by
  obtain ⟨θ, hθ, hθu⟩ := exists_fibre_universalArrow hlift @hfac hc hW hs hm hW' f hy hu
  obtain ⟨zs, π', hπ, hzs, hzo⟩ := exists_fibre_tuple hlift @hfac hc hW hs hm z g hlevel hz hg
  let F := pulledSheaf hs y hy (fibreSpaceIso hlift hfac hc hW (partOperation y)).hom
    (fibreSpaceIso_hom_base hlift @hfac hc hW (partOperation y))
  have hx : (sectionsIndex (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham)).obj
        ((toFibre hlift hfac hc hW x).obj (valueObj hs x)) = FinPtd.of x.leaves.card :=
    @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ hθ
  have key := isNegationEdge_of_isUniversalOver hm (partMap hlift hfac f) (centrePoints φ)
    (lift_basePoint_centrePoints φ) (centrePoints_algebra φ) (centrePoints φ')
    (lift_basePoint_centrePoints φ') (centrePoints_algebra φ') (centrePoints_natural φ φ' _ hf)
    hm2 zs hπ hx hall F θ hθ hθu j (fun v => ?_) (fun i hi => ?_) v
  · rw [sectionMap_pulledSheaf] at key
    exact key
  · have hl : (Prestack.dgPointsMap (partMap hlift hfac (g j))).app _
        (pointLoop _ (centrePoints φ) m v) =
        pointLoop _ (centrePoints φj) m
          ((Prestack.dgPointsMap (partMap hlift hfac (g j))).app _ v) := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (centrePoints_natural φ φj _ hfj) (op ⦋1⦌)) _).symm.trans ?_
      exact congrArg (fun q => (centrePoints φj).app _ (q, (MonoidAction.elementEdge m).edge))
        (SSet.σ_naturality_apply (Prestack.dgPointsMap (partMap hlift hfac (g j))) 0 v)
    rw [hzs j]
    change Prestack.IsNegationEdge _ _ ((fibreModules hlift hfac hc hW (z j) (s := s)).app _
      ((Prestack.dgPointsMap (partMap hlift hfac (g j))).app _ (pointLoop _ (centrePoints φ) m v)))
    rw [hl]
    have ha := ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra (partMap hlift hfac (g j))) (op ⦋0⦌)) v
    exact ha ▸ hj _
  · have hfix : centrePoints φ ≫ Prestack.dgPointsMap (partMap hlift hfac (g i)) =
        fst _ _ ≫ Prestack.dgPointsMap (partMap hlift hfac (g i)) := by
      rw [← centrePoints_natural φ 1 _ (fun m a => hne i hi m a), centrePoints_one,
        whiskerRight_fst]
    rw [hzo i]
    exact sectionsCentre_app_eq_id _ _ _ _ _ _ _ _ hfix m _

end LanglandsTheory.Hecke

end
