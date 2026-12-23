import Canon.Lemmas.InfinityCat.CoCartesianTargets
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.NaturalOver
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.PairSquare
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootFamily
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SectionEdges

/-!
# Classes of a section at the parts, pulled back to a prestack

A morphism of a prestack in groupoids to the objects over the operation of a part pulls the value
of a section there back to a class of sheaves.  Morphisms related naturally over an identity give
one class; where the move of a level is coCartesian, the class at the end is the product of those
at the inputs, for morphisms related over the maps of parts.

## Main results

* `LanglandsTheory.HeckeAction.sheaf_ext`, `sectionMap_underlyingPullback`;
* `LanglandsTheory.HeckeAction.partClass_congr`, `partClass_eq_mul`, `partClass_eq_of_card_eq_one`,
  `partClass_eq_of_restrict`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral
open LanglandsTheory.Hecke (pulledSheaf leafPart leafHom card_leaves_eq_one partFibre partOperation
  partPoint sectionMap_pulledSheaf fibreSpaceIso fibreSpaceIso_hom_base NatOver)

noncomputable section

namespace LanglandsTheory.HeckeAction

section Sheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Y' : Prestack k}

/-- **A sheaf is determined by its family of modules.** -/
theorem sheaf_ext {x y : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : Prestack.sectionMap Y x = Prestack.sectionMap Y y) : x = y := by
  refine Subtype.ext (Subtype.ext (Prod.ext ((homVertexEquiv _ _).symm.injective h) ?_))
  exact ((vertex_mem_fibre_iff (Prestack.qcohProj Y) _ _).1 x.2).trans
    ((vertex_mem_fibre_iff (Prestack.qcohProj Y) _ _).1 y.2).symm

/-- The family of modules of a pullback. -/
theorem sectionMap_underlyingPullback (f : Y ⟶ Y')
    (x : (Prestack.QCoh Y' : SSet.{u + 1}) _⦋0⦌) :
    Prestack.sectionMap Y ((Prestack.underlyingPullback f).app _ x) =
      Prestack.dgPointsMap f ≫ Prestack.sectionMap Y' x := by
  refine (Equiv.symm_apply_eq _).2 ?_
  refine Eq.trans ?_ (pre_app_homVertexEquiv (Prestack.dgPointsMap f) _)
  exact congrArg (((MonoidalClosed.pre (Prestack.dgPointsMap f)).app (moduleFamily k)).app _)
    ((homVertexEquiv _ _).apply_symm_apply _).symm

/-- A tensor product of one sheaf has its class. -/
theorem sheafClass_eq_of_isTensorOf {m : ℕ} (hm : m = 1)
    {x : Fin m → (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} {t : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : IsTensorOf (Prestack.qcohProj Y) (fun i => (x i).1) t.1) (i : Fin m) :
    Prestack.sheafClass t = Prestack.sheafClass (x i) := by
  subst hm
  obtain ⟨w, hr, e, hc, he⟩ := h
  obtain ⟨r, hrc, hre⟩ := hr i
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  refine Prestack.sheafClass_eq_iff.2
    ((Prestack.isSymmetricMonoidal_qcoh Y).isCoCartesianFibration.nonempty_iso_of_isCoCartesianEdge
      hc hrc ?_ (r.src_eq.trans e.src_eq.symm) e.tgt_eq r.tgt_eq)
  refine hre.trans (Eq.trans ?_ he.symm)
  refine ComposableArrows.ext₁ rfl rfl ((funext fun j => ?_ : (_ : FinPtd.of.{u + 1} 1 ⟶ _) = _))
  change Fin 1 at j
  fin_cases i
  fin_cases j
  rfl

end Sheaves

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) {Z : ClassicalPrestack k}

section Part

variable {n : ℕ} {σ : ComposableArrows O n}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)

/-- The points of the space of a part of a morphism to the objects over its operation. -/
abbrev partMapOf (x : SubOperation π σ)
    (Ψ : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac x).toBasedCategory) :
    (Prestack.dgPoints Z.deRham : SSet.{u + 1}) ⟶
      partSpace (pullback.fst a (toAnimated k) ≫ ω) x :=
  Prestack.dgPointsMap (ClassicalPrestack.deRhamMap Ψ) ≫
    (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom

omit [CharZero k] in
/-- It lies over the algebras. -/
theorem partMapOf_base (x : SubOperation π σ)
    (Ψ : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac x).toBasedCategory) :
    partMapOf hc hW x Ψ ≫ partSpace.base _ (pullback.snd a (toAnimated k)) x =
      Prestack.dgPoints.algebra Z.deRham :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibreSpaceIso_hom_base hlift hfac hc hW _)).trans
    (Prestack.dgPointsMap_algebra _))

/-- The value at the part on all objects over its operation. -/
abbrev fibreSheaf (x : SubOperation π σ) (hx : x.leaves.card = 1) :
    (Prestack.QCoh (partFibre hlift hfac x).deRham : SSet.{u + 1}) _⦋0⦌ :=
  pulledSheaf hs x hx (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom
    (fibreSpaceIso_hom_base hlift hfac hc hW _)

/-- The class of the value at the part pulled back along a morphism. -/
abbrev partClass (x : SubOperation π σ) (hx : x.leaves.card = 1)
    (Ψ : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac x).toBasedCategory) :
    Prestack.SheafClasses Z.deRham :=
  Prestack.pullbackClass (ClassicalPrestack.deRhamMap Ψ)
    (Prestack.sheafClass (fibreSheaf hc hW hs x hx))

/-- A sheaf with the modules of the value pulled back has this class. -/
theorem sheafClass_eq_partClass (x : SubOperation π σ) (hx : x.leaves.card = 1)
    (Ψ : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac x).toBasedCategory)
    {y : (Prestack.QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : Prestack.sectionMap _ y = partMapOf hc hW x Ψ ≫ partPoint x ≫ s) :
    Prestack.sheafClass y = partClass hc hW hs x hx Ψ := by
  refine (congrArg Prestack.sheafClass (sheaf_ext ?_)).trans
    (Prestack.pullbackClass_sheafClass _ _).symm
  refine hy.trans ((sectionMap_underlyingPullback _ _).trans ?_).symm
  exact (congrArg (_ ≫ ·) (sectionMap_pulledSheaf hs x hx _ _)).trans (Category.assoc _ _ _).symm

/-- **Morphisms related naturally over an identity give one class.** -/
theorem partClass_congr (x : SubOperation π σ) (hx : x.leaves.card = 1)
    {Ψ Ψ' : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac x).toBasedCategory}
    (h : NatOver (𝟙 (partOperation x)) Ψ Ψ') :
    partClass hc hW hs x hx Ψ = partClass hc hW hs x hx Ψ' :=
  h.pullbackClass_eq _

/-- The value carried along a transport of parts. -/
theorem partClass_transport {x y : SubOperation π σ} (hy : y.leaves.card = 1) {g : x ⟶ y}
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) g)
    (hT : (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom ≫ T.target =
      Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
          (operationTransport p hlift hfac ((SubOperation.toOperation σ).map g))) ≫
        (fibreSpaceIso hlift hfac hc hW _).hom)
    {Ψ : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac x).toBasedCategory}
    {Ψ' : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac y).toBasedCategory}
    (h : NatOver ((SubOperation.toOperation σ).map g) Ψ Ψ') :
    Prestack.sheafClass (pulledSheaf hs y hy (partMapOf hc hW x Ψ ≫ T.target)
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) T.target_base).trans (partMapOf_base hc hW x Ψ)))) =
      partClass hc hW hs y hy Ψ' := by
  have key : ∀ (f : (Prestack.dgPoints Z.deRham : SSet.{u + 1}) ⟶
      partSpace (pullback.fst a (toAnimated k) ≫ ω) y) (Φ : Z.toBasedCategory ⥤ᵇ
        (partFibre hlift hfac y).toBasedCategory) (hf : f ≫ partSpace.base _
          (pullback.snd a (toAnimated k)) y = Prestack.dgPoints.algebra Z.deRham),
      f = partMapOf hc hW y Φ →
        Prestack.sheafClass (pulledSheaf hs y hy f hf) = partClass hc hW hs y hy Φ := by
    rintro f Φ hf rfl
    exact sheafClass_eq_partClass hc hW hs y hy Φ (sectionMap_pulledSheaf hs y hy _ _)
  refine (key _ (Ψ.comp (operationTransport p hlift hfac ((SubOperation.toOperation σ).map g)))
    _ ?_).trans (partClass_congr hc hW hs y hy ?_)
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hT)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
    exact ((congrArg Prestack.dgPointsMap (Hecke.deRhamMap_comp Ψ _)).trans
      (Prestack.dgPointsMap_comp _ _)).symm
  · exact (NatOver.transport Ψ _).factor h (Category.comp_id _)

end Part

section Output

variable {σ : ComposableArrows O 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)
  {r : Fin (π.obj (σ.obj 1)).card}
  {Ψ : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac (startPart (π := π) r)).toBasedCategory}
  {Ψe : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac (endPart (π := π) r)).toBasedCategory}
  {Ψl : ∀ i, Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac (leafPart (π := π) r i)).toBasedCategory}
  (he : NatOver ((SubOperation.toOperation σ).map (pushHom r)) Ψ Ψe)
  (hl : ∀ i, NatOver ((SubOperation.toOperation σ).map (leafHom r i)) Ψ (Ψl i))
  (hκ : ∀ v, IsCoCartesianEdge (moduleFamilyProj k) (s.app _
    (moveEdge le_rfl (Fin.zero_le 1) le_rfl r _
      (app_snd_partSpace (startPart r) ((partMapOf hc hW (startPart r) Ψ).app (op ⦋0⦌) v))).edge))

include he hl hκ in
/-- **For two inputs the class at the end is the product of those at the inputs.** -/
theorem partClass_eq_mul (h2 : (startPart (π := π) r).leaves.card = 2) :
    partClass hc hW hs (endPart r) (card_leaves_eq_one _ rfl) Ψe =
      partClass hc hW hs (leafPart r (Fin.cast h2.symm 0)) (card_leaves_eq_one _ rfl)
          (Ψl (Fin.cast h2.symm 0)) *
        partClass hc hW hs (leafPart r (Fin.cast h2.symm 1)) (card_leaves_eq_one _ rfl)
          (Ψl (Fin.cast h2.symm 1)) := by
  obtain ⟨T, hT⟩ := Hecke.exists_partTransport_transport hlift hfac hc hW (pushHom r) (σ := σ)
  choose L hL using fun i =>
    Hecke.exists_partTransport_transport hlift hfac hc hW (leafHom r i) (σ := σ)
  rw [← partClass_transport hc hW hs _ T hT he, ← partClass_transport hc hW hs _ _ (hL _) (hl _),
    ← partClass_transport hc hW hs _ _ (hL _) (hl _)]
  exact sheafClass_pulledSheaf_eq_mul hs T L _ (partMapOf_base hc hW _ Ψ) h2 hκ

include he hl hκ in
/-- **For one input it is that at the input.** -/
theorem partClass_eq_of_card_eq_one (h1 : (startPart (π := π) r).leaves.card = 1) :
    partClass hc hW hs (endPart r) (card_leaves_eq_one _ rfl) Ψe =
      partClass hc hW hs (leafPart r (Fin.cast h1.symm 0)) (card_leaves_eq_one _ rfl)
          (Ψl (Fin.cast h1.symm 0)) := by
  obtain ⟨T, hT⟩ := Hecke.exists_partTransport_transport hlift hfac hc hW (pushHom r) (σ := σ)
  choose L hL using fun i =>
    Hecke.exists_partTransport_transport hlift hfac hc hW (leafHom r i) (σ := σ)
  rw [← partClass_transport hc hW hs _ T hT he, ← partClass_transport hc hW hs _ _ (hL _) (hl _)]
  exact sheafClass_eq_of_isTensorOf h1
    (isTensorOf_pulledSheaf hs T L _ (partMapOf_base hc hW _ Ψ) hκ) _

end Output

section Restrict

variable (F : nerve O ⟶ correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) = 𝟙 _)
  {n m : ℕ} {σ : ComposableArrows O n} {τ : ComposableArrows O m} {θ : Fin (m + 1) →o Fin (n + 1)}

omit [CharZero k] in
/-- A section at the points over a part is that of the restricted chain at the restricted part. -/
theorem partPoint_sectionAt (h : σ.whiskerLeft θ.monotone.functor = τ) {x : SubOperation π τ}
    {x' : SubOperation π σ} (h₁ : x'.first = θ x.first) (h₂ : x'.level = θ x.level)
    (h₃ : x'.last = θ x.last) (hr : x'.root ≍ x.root) {K : SSet.{u + 1}}
    (f : K ⟶ partSpace (pullback.fst a (toAnimated k) ≫ ω) x)
    (f' : K ⟶ partSpace (pullback.fst a (toAnimated k) ≫ ω) x')
    (hf : f' ≫ pullback.snd _ _ = f ≫ pullback.snd _ _) :
    f' ≫ partPoint x' ≫ sectionAt F hF σ = f ≫ partPoint x ≫ sectionAt F hF τ := by
  subst h
  obtain rfl := eq_restrict_obj x x' h₁ h₂ h₃ hr
  rw [← sectionAt_restrict F hF σ θ, ← Category.assoc, ← Category.assoc f, ← Category.assoc _ _ (sectionAt F hF σ)]
  refine congrArg (· ≫ sectionAt F hF σ) (pullback.hom_ext ?_ ?_)
  · simp only [Category.assoc, partPoint, partPoints.restrict, pullback.lift_fst,
      pullback.lift_fst_assoc]
    rfl
  · simp only [Category.assoc, partPoint, partPoints.restrict, pullback.lift_snd]
    exact hf

/-- **Classes do not depend on the chain around a part.** -/
theorem partClass_eq_of_restrict (h : σ.whiskerLeft θ.monotone.functor = τ) {x : SubOperation π τ}
    {x' : SubOperation π σ} (h₁ : x'.first = θ x.first) (h₂ : x'.level = θ x.level)
    (h₃ : x'.last = θ x.last) (hr : x'.root ≍ x.root) (hx : x.leaves.card = 1)
    (hx' : x'.leaves.card = 1)
    {Ψ : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac x).toBasedCategory}
    {Ψ' : Z.toBasedCategory ⥤ᵇ (partFibre hlift hfac x').toBasedCategory}
    (hΨ : partMapOf hc hW x' Ψ' ≫ pullback.snd _ _ = partMapOf hc hW x Ψ ≫ pullback.snd _ _) :
    partClass hc hW (isCorrespondenceSection_sectionAt F hF σ) x' hx' Ψ' =
      partClass hc hW (isCorrespondenceSection_sectionAt F hF τ) x hx Ψ := by
  rw [← sheafClass_eq_partClass hc hW (isCorrespondenceSection_sectionAt F hF τ) x hx Ψ
    (y := pulledSheaf (isCorrespondenceSection_sectionAt F hF τ) x hx (partMapOf hc hW x Ψ)
      (partMapOf_base hc hW x Ψ))
    (sectionMap_pulledSheaf (isCorrespondenceSection_sectionAt F hF τ) x hx _ _)]
  refine (sheafClass_eq_partClass hc hW _ x' hx' Ψ' ?_).symm
  exact (sectionMap_pulledSheaf (isCorrespondenceSection_sectionAt F hF τ) x hx _ _).trans
    (partPoint_sectionAt F hF h h₁ h₂ h₃ hr _ _ hΨ).symm

end Restrict

end LanglandsTheory.HeckeAction

end
