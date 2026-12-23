import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothSectionCover
import Canon.Lemmas.LanglandsTheory.Tori.PositionUnique
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Canon.Lemmas.SatakeTheory.PointWindow.FibrePoints
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionMaps
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# The functions of the positions for a torus

For a torus the affine Grassmannian is discrete: over a reduced algebra the parameters where a chain
of one modification has a given relative position are an open and closed part.  Its function, zero
there and one elsewhere, is natural in the chain.

## Main results

* `LanglandsStatement.exists_isPositionFunction`: the function exists;
* `LanglandsStatement.IsPositionFunction.map_eq`: it is natural.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat LanglandsStatement FactorisationOperation HopfAlgebra LanglandsTheory
open LanglandsTheory.ChainMoves LanglandsTheory.UnitLocus
open scoped MonObj TensorProduct

/-- Points of two schemes over one point have a common point of a scheme over both. -/
theorem CommAlgCat.exists_common_map {k : Type u} [CommRing k] {R A B : CommAlgCat.{u} k}
    (f : R ⟶ A) (g : R ⟶ B) {q : PrimeSpectrum A} {q' : PrimeSpectrum B}
    (h : PrimeSpectrum.comap f.hom.toRingHom q = PrimeSpectrum.comap g.hom.toRingHom q') :
    ∃ (T : CommAlgCat.{u} k) (α : A ⟶ T) (β : B ⟶ T), Nontrivial T ∧ f ≫ α = g ≫ β := by
  let _ : Algebra R A := f.hom.toRingHom.toAlgebra
  let _ : Algebra R B := g.hom.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algHom f.hom
  have : IsScalarTower k R B := IsScalarTower.of_algHom g.hom
  let p := q.asIdeal.under R
  have : q'.asIdeal.LiesOver p := ⟨congrArg PrimeSpectrum.asIdeal h⟩
  have := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain (R ⧸ p)
    (A ⧸ q.asIdeal) (B ⧸ q'.asIdeal) (FaithfulSMul.algebraMap_injective _ _)
    (FaithfulSMul.algebraMap_injective _ _)
  exact ⟨CommAlgCat.of k ((A ⧸ q.asIdeal) ⊗[R ⧸ p] (B ⧸ q'.asIdeal)),
    CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft.comp (Ideal.Quotient.mkₐ k q.asIdeal)),
    CommAlgCat.ofHom ((Algebra.TensorProduct.includeRight.restrictScalars k).comp
      (Ideal.Quotient.mkₐ k q'.asIdeal)), this, CommAlgCat.hom_ext (AlgHom.ext fun r =>
        Algebra.TensorProduct.tmul_one_eq_one_tmul (Ideal.Quotient.mk p r))⟩

namespace LanglandsStatement

section Operations

/-- A colour of Hecke kind with one label has the identity as its only operation to itself. -/
instance subsingleton_end_single : Subsingleton
    (FactorisationOperad.single (heckeColour.{u} 0) ⟶ FactorisationOperad.single (heckeColour 0)) :=
  ⟨fun f g => by
    have key (f : FactorisationOperad.single (heckeColour.{u} 0) ⟶
        FactorisationOperad.single (heckeColour 0)) (a) : f.index a = some (0 : Fin 1) := by
      obtain ⟨b, h, -⟩ := f.exists_eq_label (0 : Fin 1) rfl (0 : Fin 1)
      rwa [Subsingleton.elim (α := Fin 1) a b]
    refine FactorisationOperad.Hom.ext_of (funext fun a => (key f a).trans (key g a).symm)
      (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun b j a a' => ?_
    obtain rfl := Subsingleton.elim (α := Fin 1) a a'
    exact iff_of_false (f.before_irrefl b j a) (g.before_irrefl b j a)⟩

/-- So has its identity. -/
instance subsingleton_end_identity :
    Subsingleton (identity (heckeColour.{u} 0) ⟶ identity (heckeColour 0)) :=
  ⟨fun _ _ => Operation.Hom.ext (subsingleton_end_single.elim _ _)
    (subsingleton_end_single.elim _ _)⟩

/-- Maps between operations equal to it are equalities. -/
theorem eq_eqToHom_of_eq_identity {ρ τ : FactorisationOperation.{u + 1}}
    (hρ : ρ = identity (heckeColour 0)) (hτ : τ = identity (heckeColour 0)) (f : ρ ⟶ τ) :
    f = eqToHom (hρ.trans hτ.symm) := by
  subst hρ hτ
  exact Subsingleton.elim _ _

end Operations

section Frames

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Bundles on discs have sections over a smooth covering of the parameters. -/
theorem exists_smooth_section (C : ChainPoint.{u, w} X (hopfGroup k H)) {n : ChainNode C.operation}
    (hn : n.punctured = ∅) (p : PrimeSpectrum C.algebra) :
    ∃ (W : CommAlgCat.{u} k) (φ : C.algebra ⟶ W), φ.hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap φ.hom.toRingHom) ∧
      ∀ {B : ChainPoint.{u, w} X (hopfGroup k H)} (f : ChainPoint.Hom C B)
        {m : ChainNode B.operation} (_ : n ≤ m.lift f.operation) (_ : m.punctured = ∅)
        (θ : W ⟶ B.algebra), φ ≫ θ = f.map →
          ∃ s : Disc B m ⟶ (B.torsor m).tot, s ≫ (B.torsor m).proj = 𝟙 _ := by
  obtain ⟨W, φ, hφ, hW, hsec⟩ := exists_section_after_smooth_cover (n.disc C.points)
    (punctured_disc_eq_empty hn) (C.torsor n)
  refine ⟨W, φ, hφ, hW p, fun {B} f {m} h hm θ hθ => ?_⟩
  obtain ⟨s, hs⟩ := hsec _ (nodeDiscHom f h) (punctured_disc_eq_empty hm) θ hθ
  exact ⟨(nodePush f h).isPullback.lift s (𝟙 _) (hs.trans (Category.id_comp _).symm),
    (nodePush f h).isPullback.lift_snd _ _ _⟩

variable [ConnectedSpace (PrimeSpectrum H)]

/-- **Smooth locally a chain of one modification is that of a point of the Grassmannian** whose last
bundle has a section. -/
theorem exists_smooth_framedPoint (hH : IsReductive k H)
    (C : ChainPoint.{u, u + 1} X (hopfGroup k H))
    (hC : C.operation = identity (heckeColour 0)) (p : PrimeSpectrum C.algebra) :
    ∃ (A : RootedGrassmannianPoint k H X 0) (f : ChainPoint.Hom C A.point.chain),
      f.map.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap f.map.hom.toRingHom) ∧
      ∃ t, t ≫ (A.point.chain.torsor A.lastNode).proj = 𝟙 _ := by
  have h : (colour C.operation).isHecke = true := hC ▸ rfl
  obtain ⟨W₀, φ₀, hφ₀, ⟨p₀, rfl⟩, hs₀⟩ :=
    exists_smooth_section C (n := (ChainPoint.startNode h).around Set.univ) rfl p
  let C₀ := LanglandsSpectral.ChainPoint.push C (𝟙 _) φ₀
  let f₀ : ChainPoint.Hom C C₀ := LanglandsSpectral.ChainPoint.toPush C (𝟙 _) φ₀
  obtain ⟨W₁, φ₁, hφ₁, ⟨p₁, rfl⟩, hs₁⟩ :=
    exists_smooth_section C₀ (n := (ChainPoint.endNode h).around Set.univ) rfl p₀
  let C₁ := LanglandsSpectral.ChainPoint.push C₀ (𝟙 _) φ₁
  let f₁ : ChainPoint.Hom C₀ C₁ := LanglandsSpectral.ChainPoint.toPush C₀ (𝟙 _) φ₁
  obtain ⟨g, hg, hfree⟩ := SatakeTheory.OneLabel.exists_free_runDet hH C₁ p₁
  let φ₂ : C₁.algebra ⟶ CommAlgCat.of k (Localization.Away g) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k C₁.algebra (Localization.Away g))
  let C₂ := LanglandsSpectral.ChainPoint.push C₁ (𝟙 _) φ₂
  let f₂ : ChainPoint.Hom C₁ C₂ := LanglandsSpectral.ChainPoint.toPush C₁ (𝟙 _) φ₂
  let F := ChainPoint.Hom.comp f₁ f₂
  have hF : F.operation = eqToHom rfl := Category.id_comp _
  have hF₀ : (ChainPoint.Hom.comp f₀ F).operation = eqToHom rfl :=
    (Category.id_comp _).trans (Category.id_comp _)
  obtain ⟨s, hs⟩ := hs₀ (ChainPoint.Hom.comp f₀ F) (le_lift_eqToHom rfl hF₀ h h).1 rfl
    (φ₁ ≫ φ₂) rfl
  obtain ⟨t, ht⟩ := hs₁ F (le_lift_eqToHom rfl hF h h).2.1 rfl φ₂ rfl
  have hg' : IsUnit (φ₂.hom g) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g
  have hφ₂ : φ₂.hom.toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away g)
  have hfr := hfree C₂ f₂ hg'
  refine ⟨⟨UnitSection.freeRooted C₂ (fun E => (hfr E).some.toLinearMap)
      (fun E => (hfr E).some.bijective) fun _ _ _ => Grassmannian.not_isSplit_identity hC,
        hC, s, hs⟩, ChainPoint.Hom.comp f₀ F, ?_, ?_, t, ht⟩
  · exact hφ₀.comp (hφ₁.comp hφ₂)
  · obtain ⟨r, hr⟩ : p₁ ∈ Set.range (PrimeSpectrum.comap φ₂.hom.toRingHom) := by
      rw [show φ₂.hom.toRingHom = algebraMap C₁.algebra (Localization.Away g) from rfl,
        PrimeSpectrum.localization_away_comap_range _ g]
      exact hg
    exact ⟨r, by rw [← hr]; rfl⟩

/-- Points of the Grassmannian have images over every map of algebras. -/
theorem exists_pointHom (hH : IsReductive k H) (A : RootedGrassmannianPoint k H X 0)
    {S : CommAlgCat.{u} k} (φ : A.point.chain.algebra ⟶ S) :
    ∃ (B : RootedGrassmannianPoint k H X 0) (f : A ⟶ B) (e : S ≅ B.point.chain.algebra),
      f.hom.chain.map = φ ≫ e.hom := by
  obtain ⟨B, f, hf⟩ := (grassmannianGerbe k H X 0).exists_lift
    ⟨A, Grassmannian.hasBaseChanges_point hH A⟩ φ
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ (grassmannianGerbe k H X 0).p _ _ _ _ φ f hf
  refine ⟨B.obj, f.hom, Iso.refl _, ?_⟩
  exact (@IsHomLift.fac' _ _ _ _ (grassmannianGerbe k H X 0).p _ _ _ _ φ f hf).trans
    (Category.id_comp _)

end Frames

section Shape

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {l l' : Λ →+ ℤ}

/-- **The shape of a position passes along morphisms of chains**, whatever the trivialisations. -/
theorem hasPositionShape_of_chainHom [IsProper X.hom] {A B : RootedGrassmannianPoint k H X 0}
    (f : ChainPoint.Hom A.point.chain B.point.chain) (h : HasPositionShape A P l) :
    HasPositionShape B P l := by
  obtain ⟨s, hs, a, ϖ, v, hϖ, hv, hb⟩ := h
  obtain ⟨e₀, e₁, e₂⟩ := lift_nodes_of_eqToHom (A.operation_eq.trans B.operation_eq.symm)
    (eq_eqToHom_of_eq_identity A.operation_eq B.operation_eq f.operation) A.isHecke B.isHecke
  let d₀ := nodeDiscHom f e₀.ge
  let d₁ := nodeDiscHom f e₁.ge
  let d : A.offDisc ⟶ B.offDisc := nodeDiscHom f e₂.ge
  let T := ChainPoint.pushTorsor f (L := Set.univ) (L' := Set.univ)
    (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
    (start_le_lift A.isHecke B.isHecke A.not_precedes f.operation)
  let r := T.isPullback.lift (functionsTestHom X d₀ ≫ A.frame) (𝟙 _) (by
    rw [Category.assoc, A.frame_proj, Category.comp_id, Category.id_comp]
    exact ChainPoint.functionsTestHom_congr rfl)
  have hr : r ≫ (B.point.chain.torsor _).proj = 𝟙 _ := T.isPullback.lift_snd _ _ _
  obtain ⟨t, ht, hm⟩ := LoopFamilies.exists_isMove_push f e₀ e₁ e₂ d₀ (Category.id_comp f.map) d
    (Category.id_comp f.map) (hsB := hr) (h₀ := B.startNode_le_offNode)
    (h₁ := (ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ) e₀.ge
    (T.isPullback.lift_fst _ _ _) hb
  obtain ⟨g, hg⟩ := SatakeTheory.Tori.exists_act_eq _ hr B.frame_proj
  have hm' := isMove_of_eq hg (hm.act_left g) B.frame_proj
  refine ⟨t, ht, g⁻¹ * (functionsTestHom X d₁ ≫ a),
    (PuncturedDiscData.isSubtuple d).discMap.hom ϖ,
    Units.map (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom.toMonoidHom v,
    fun i => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hpi⟩ := d.exists_eq i.1 i.2
    rw [← (PuncturedDiscData.isSubtuple d).map_pointDiscIdeal
      (i := ⟨p, hp⟩) (j := i) hpi, hϖ, Ideal.map_span, Set.image_singleton]
  · refine (congrArg (fun w => (PuncturedDiscData.functionsFunctor.map d).hom w) hv).trans ?_
    exact congrArg (fun g => g.hom ϖ)
      (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple d).discMap
        (PuncturedDiscData.puncturedAt_le d))
  · have hj : functionsTestHom X d ≫ functionsTestHom X A.offHom =
        functionsTestHom X B.offHom ≫ functionsTestHom X d₁ := by
      refine (ChainPoint.functionsTestHom_comp A.offHom d (A.offHom ≫ d) rfl).trans
        (ChainPoint.functionsTestHom_comp d₁ B.offHom (A.offHom ≫ d) ?_).symm
      change (𝟙 _ ≫ f.map) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ f.map
      simp
    rw [← cocharacterPoint_comp]
    rw [MonObj.comp_mul, ← Category.assoc, hj, Category.assoc, discMap_start] at hm'
    rw [MonObj.comp_mul, GrpObj.comp_inv, mul_assoc]
    exact hm'

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom]

/-- **For a torus the position is read at the primes of the parameters.** -/
theorem position_eq_of_comap_eq (hH : IsReductive k H) (hT : Function.Injective P.torus)
    {C : ChainPoint.{u, u + 1} X (hopfGroup k H)} (hC : C.operation = identity (heckeColour 0))
    {A B : RootedGrassmannianPoint k H X 0} (f : ChainPoint.Hom C A.point.chain)
    (g : ChainPoint.Hom C B.point.chain) {q : PrimeSpectrum A.point.chain.algebra}
    {q' : PrimeSpectrum B.point.chain.algebra}
    (h : PrimeSpectrum.comap f.map.hom.toRingHom q = PrimeSpectrum.comap g.map.hom.toRingHom q')
    (hA : HasPositionShape A P l) (hB : HasPositionShape B P l') : l = l' := by
  obtain ⟨T, α, β, _, hT'⟩ := CommAlgCat.exists_common_map f.map g.map h
  obtain ⟨D, φ, e, hφ⟩ := exists_pointHom hH A α
  have := (CommAlgCat.algEquivOfIso e).symm.surjective.nontrivial
  obtain ⟨χ, -, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor g
    (ChainPoint.Hom.comp f φ.hom.chain)
    (eqToHom (B.operation_eq.trans D.operation_eq.symm)) (β ≫ e.hom)
    ((eq_eqToHom_of_eq_identity hC D.operation_eq _).trans
      (eq_eqToHom_of_eq_identity hC D.operation_eq _).symm)
    (by rw [← Category.assoc, ← hT', Category.assoc, ← hφ]; rfl)
  exact positionShape_unique hT (hasPositionShape_of_chainHom φ.hom.chain hA)
    (hasPositionShape_of_chainHom χ hB)

open scoped Classical in
variable (P l) in
/-- The function is an idempotent that is zero where the position of the chain is `l` and one where
it is another one. -/
def IsPositionFunction (C : ChainPoint.{u, u + 1} X (hopfGroup k H)) (e : C.algebra) : Prop :=
  IsIdempotentElem e ∧ ∀ (A : RootedGrassmannianPoint k H X 0)
    (f : ChainPoint.Hom C A.point.chain) (l' : Λ →+ ℤ), HasPositionShape A P l' →
      f.map.hom e = if l' = l then 0 else 1

/-- Over a reduced algebra a chain has a position near every prime, smooth locally. -/
theorem exists_smooth_hasPositionShape (hH : IsReductive k H) (hT : Function.Injective P.torus)
    (C : ChainPoint.{u, u + 1} X (hopfGroup k H)) [_root_.IsReduced C.algebra]
    (hC : C.operation = identity (heckeColour 0)) (p : PrimeSpectrum C.algebra) :
    ∃ (A : RootedGrassmannianPoint k H X 0) (f : ChainPoint.Hom C A.point.chain) (l : Λ →+ ℤ),
      f.map.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap f.map.hom.toRingHom) ∧
        HasPositionShape A P l := by
  obtain ⟨A, f, hs, ⟨q, rfl⟩, t, ht⟩ := exists_smooth_framedPoint hH C hC p
  let _ : Algebra C.algebra A.point.chain.algebra := f.map.hom.toRingHom.toAlgebra
  have : Algebra.Smooth C.algebra A.point.chain.algebra := RingHom.smooth_algebraMap.1 hs
  have : _root_.IsReduced A.point.chain.algebra :=
    SatakeTheory.isReduced_of_smooth C.algebra A.point.chain.algebra
  obtain ⟨b, hb, -⟩ := existsUnique_isMove A.startNode_le_offNode
    ((ChainPoint.endNode A.isHecke).around_le_offPoints _) A.frame_proj ht
  obtain ⟨g, hg, l, hl⟩ := exists_positionShape_of_isMove hT ht hb q.asIdeal
  let θ : A.point.chain.algebra ⟶ CommAlgCat.of k (Localization.Away g) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k A.point.chain.algebra (Localization.Away g))
  obtain ⟨B, φ, e, hφ⟩ := exists_pointHom hH A θ
  have he : e.hom.hom.toRingHom.Smooth := ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
    (.of_bijective (ConcreteCategory.bijective_of_isIso e.hom))).2
  have hθ : θ.hom.toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away g)
  obtain ⟨r, hr⟩ : q ∈ Set.range (PrimeSpectrum.comap θ.hom.toRingHom) := by
    rw [show θ.hom.toRingHom = algebraMap A.point.chain.algebra (Localization.Away g) from rfl,
      PrimeSpectrum.localization_away_comap_range _ g]
    exact hg
  refine ⟨B, ChainPoint.Hom.comp f φ.hom.chain, l, ?_,
    ⟨PrimeSpectrum.comap e.inv.hom.toRingHom r, ?_⟩, hl B φ ?_⟩
  · change (f.map ≫ φ.hom.chain.map).hom.toRingHom.Smooth
    rw [hφ]
    exact hs.comp (hθ.comp he)
  · change PrimeSpectrum.comap (f.map ≫ φ.hom.chain.map).hom.toRingHom _ = _
    have h : (f.map ≫ φ.hom.chain.map) ≫ e.inv = f.map ≫ θ := by simp [hφ]
    rw [← hr]
    exact congrArg (fun m => PrimeSpectrum.comap m.hom.toRingHom r) h
  · rw [hφ]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map e.hom.hom

variable (P l) in
/-- **For a torus the parameters where a chain over a reduced algebra has a given position are a
clopen part**, with its function. -/
theorem exists_isPositionFunction (hH : IsReductive k H) (hT : Function.Injective P.torus)
    (C : ChainPoint.{u, u + 1} X (hopfGroup k H)) [_root_.IsReduced C.algebra]
    (hC : C.operation = identity (heckeColour 0)) : ∃ e, IsPositionFunction P l C e := by
  choose A f pos hs hp hpos using exists_smooth_hasPositionShape hH hT C hC
  have key {B : RootedGrassmannianPoint k H X 0} (g : ChainPoint.Hom C B.point.chain)
      (q : PrimeSpectrum B.point.chain.algebra) {l' : Λ →+ ℤ} (hB : HasPositionShape B P l') :
      pos (PrimeSpectrum.comap g.map.hom.toRingHom q) = l' :=
    have ⟨_, h⟩ := hp (PrimeSpectrum.comap g.map.hom.toRingHom q)
    position_eq_of_comap_eq hH hT hC _ g h (hpos _) hB
  have hloc : IsLocallyConstant pos := (IsLocallyConstant.iff_exists_open _).2 fun p => by
    refine ⟨_, ?_, hp p, ?_⟩
    · algebraize [(f p).map.hom.toRingHom]
      have : Algebra.Smooth C.algebra (A p).point.chain.algebra :=
        RingHom.smooth_algebraMap.1 (hs p)
      exact (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
        (R := C.algebra) (S := (A p).point.chain.algebra)).isOpen_range
    · rintro _ ⟨q, rfl⟩
      exact key (f p) q (hpos p)
  obtain ⟨e, he, h⟩ := PrimeSpectrum.isClopen_iff.1 (hloc.isClopen_fiber l).compl
  refine ⟨e, he, fun B g l' hB => PrimeSpectrum.basicOpen_injOn_isIdempotentElem
    (he.map g.map.hom) ?_ (TopologicalSpace.Opens.ext (Set.ext fun q => ?_))⟩
  · split_ifs
    exacts [.zero, .one]
  · have hq : PrimeSpectrum.comap g.map.hom.toRingHom q ∈ PrimeSpectrum.basicOpen e ↔ l' ≠ l := by
      rw [← key g q hB]
      exact (Set.ext_iff.1 h _).symm
    refine hq.trans ?_
    split_ifs with hl
    · simp [hl]
    · simp [hl]

/-- **The function is natural.** -/
theorem IsPositionFunction.map_eq (hH : IsReductive k H) (hT : Function.Injective P.torus)
    {C C' : ChainPoint.{u, u + 1} X (hopfGroup k H)} [_root_.IsReduced C'.algebra]
    (hC' : C'.operation = identity (heckeColour 0)) {e : C.algebra} {e' : C'.algebra}
    (he : IsPositionFunction P l C e) (he' : IsPositionFunction P l C' e')
    (f : ChainPoint.Hom C C') : f.map.hom e = e' := by
  refine PrimeSpectrum.basicOpen_injOn_isIdempotentElem (he.1.map f.map.hom) he'.1
    (TopologicalSpace.Opens.ext (Set.ext fun p => ?_))
  obtain ⟨A, g, l', -, ⟨q, rfl⟩, hA⟩ := exists_smooth_hasPositionShape hH hT C' hC' p
  have h : g.map.hom (f.map.hom e) = g.map.hom e' :=
    (he.2 A (ChainPoint.Hom.comp f g) l' hA).trans (he'.2 A g l' hA).symm
  exact (congrArg (fun r => q ∈ PrimeSpectrum.basicOpen r) h).to_iff

end Shape

end LanglandsStatement
