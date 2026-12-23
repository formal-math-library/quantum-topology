import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps
import Canon.Lemmas.LanglandsTheory.UnitLocus.Connected
import Canon.Lemmas.LanglandsTheory.UnitSection.Locus
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting

/-!
# The unit section reaches the unit locus étale locally

A point with trivial modification has the chain of the unit point of its tuple.  Its root is free
Zariski locally and then differs from the unit root by a unit, which has a square root étale
locally: there the point receives a morphism from the unit point.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.UnitLocus.IsTrivialModification.of_hom`: trivial modification passes to base
  changes.
* `LanglandsTheory.UnitSection.exists_smooth_reach_unitSection`: the unit section reaches the unit
  locus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation HopfAlgebra DerivedGeometry
open scoped TensorProduct

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Proper

variable [IsProper X.hom] {n : ℕ}

/-- There is a run of steps over a point of the Grassmannian. -/
theorem nonempty_rootSet (A : RootedGrassmannianPoint k H X n) :
    Nonempty (RootSet A.point.chain.operation) := by
  rw [A.operation_eq]
  exact ⟨{ carrier := Set.univ
           subset_heckeInputs := fun a _ =>
            ⟨rfl, congrArg some (Subsingleton.elim (α := Fin 1) a 0)⟩
           nonempty := ⟨(0 : Fin 1), trivial⟩
           mem_of_between := fun _ _ _ _ => trivial }⟩

/-- Scaling by a unit keeps a map bijective. -/
theorem bijective_unit_smul {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Bijective f) {c : R}
    (hc : IsUnit c) : Function.Bijective (c • f : M →ₗ[R] N) :=
  hc.smul_bijective.comp hf

/-- The chain with the squares of its roots scaled by a unit, over an operation without split
runs. -/
abbrev scaledRooted (P : RootedChainPoint.{u, u + 1} k H X) {c : P.chain.algebra} (hc : IsUnit c)
    (hns : ∀ D₁ D₂ D₃ : RootSet P.chain.operation, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    RootedChainPoint.{u, u + 1} k H X where
  chain := P.chain
  root := P.root
  invertible := P.invertible
  square D := c • P.square D
  square_bijective D := bijective_unit_smul (P.square_bijective D) hc
  mul h := P.mul h
  mul_bijective h := P.mul_bijective h
  square_mul h := (hns _ _ _ h).elim
  mul_mul h _ _ _ := (hns _ _ _ h).elim
  mul_swap h _ := (hns _ _ _ h).elim

/-- The point with the squares of its roots scaled by a unit. -/
abbrev scaledPoint (B : RootedGrassmannianPoint k H X n) {c : B.point.chain.algebra}
    (hc : IsUnit c) :
    RootedGrassmannianPoint k H X n where
  point := scaledRooted B.point hc fun _ _ _ => TrivialGroupChain.not_isSplit B
  operation_eq := B.operation_eq
  frame := B.frame
  frame_proj := B.frame_proj

/-- Pushed squares scale with the map of algebras. -/
theorem isRunPushed_smul {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} {g : ChainPoint.Hom A B}
    {D : RootSet A.operation} {E : RootSet B.operation} {h : RootSet.IsComap g.operation D E}
    (hpush : ∃ p : A.RunDet D →ₛₗ[g.map.hom.toRingHom] B.RunDet E,
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed g h a b ↔ b = p a)
    {ω : A.RunDet D} {ω' : B.RunDet E} (hω : ChainPoint.IsRunPushed g h ω ω') (c : A.algebra)
    {c' : B.algebra} (hc : g.map.hom c = c') :
    ChainPoint.IsRunPushed g h (c • ω) (c' • ω') := by
  obtain ⟨p, -, hp⟩ := hpush
  refine (hp _ _).2 ?_
  rw [(hp _ _).1 hω, ← hc]
  exact (p.map_smulₛₗ c _).symm

/-- A map of chains with maps of roots up to the square of a scalar is one from the scaled
chain. -/
def scaledHom {P Q : RootedChainPoint.{u, u + 1} k H X}
    (hns : ∀ D₁ D₂ D₃ : RootSet P.chain.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    {c : P.chain.algebra} (hc : IsUnit c)
    (g : ChainPoint.Hom (scaledRooted P hc hns).chain Q.chain) {d : Q.chain.algebra}
    (hdu : IsUnit d)
    (r : ∀ {D : RootSet (scaledRooted P hc hns).chain.operation} {E : RootSet Q.chain.operation},
      RootSet.IsComap g.operation D E →
        ((scaledRooted P hc hns).root D →ₛₗ[g.map.hom.toRingHom] Q.root E))
    (hr : ∀ {D : RootSet (scaledRooted P hc hns).chain.operation} {E : RootSet Q.chain.operation}
      (h : RootSet.IsComap g.operation D E),
      Submodule.span Q.chain.algebra (Set.range (r h)) = ⊤)
    (hsq : ∀ {D : RootSet (scaledRooted P hc hns).chain.operation} {E : RootSet Q.chain.operation}
      (h : RootSet.IsComap g.operation D E) (x y : (scaledRooted P hc hns).root D),
      ChainPoint.IsRunPushed g h ((scaledRooted P hc hns).square D (x ⊗ₜ y))
        ((d * d) • Q.square E (r h x ⊗ₜ r h y))) :
    RootedChainPoint.Hom (scaledRooted P hc hns) Q where
  chain := g
  root h := d • r h
  span_root h := span_range_smul (hr h) hdu
  root_square h := isRootSquare_smul g h _ _ (r h) (hsq h)
  root_mul _ _ _ h := (hns _ _ _ h).elim

/-- A morphism of points along which a unit becomes a square follows from the point scaled by that
unit. -/
theorem exists_hom_scaledPoint {B C : RootedGrassmannianPoint k H X n} (φ : B ⟶ C)
    (hpush : ∀ (g : ChainPoint.Hom B.point.chain C.point.chain)
      {D : RootSet B.point.chain.operation} {E : RootSet C.point.chain.operation}
      (h : RootSet.IsComap g.operation D E),
      ∃ p : B.point.chain.RunDet D →ₛₗ[g.map.hom.toRingHom] C.point.chain.RunDet E,
        Submodule.span C.point.chain.algebra (Set.range p) = ⊤ ∧
          ∀ a b, ChainPoint.IsRunPushed g h a b ↔ b = p a)
    {c : B.point.chain.algebra} (hc : IsUnit c) {d : C.point.chain.algebra}
    (hd : φ.hom.chain.map.hom c = d * d) : Nonempty (scaledPoint B hc ⟶ C) := by
  obtain ⟨⟨g, r, hr, hsq, hmul⟩, ho, hf⟩ := φ
  exact ⟨⟨scaledHom (fun _ _ _ => TrivialGroupChain.not_isSplit B) hc g
    (isUnit_of_mul_isUnit_left (hd ▸ hc.map g.map.hom)) r hr
    (fun h x y => isRunPushed_smul (hpush g h) (hsq h x y) c hd), ho, hf⟩⟩

/-- A map of chains with maps of roots squaring to a scaled chain is one to it. -/
def homToScaled {P Q : RootedChainPoint.{u, u + 1} k H X}
    (hP : ∀ D₁ D₂ D₃ : RootSet P.chain.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    (hns : ∀ D₁ D₂ D₃ : RootSet Q.chain.operation, ¬ RootSet.IsSplit D₁ D₂ D₃)
    {c : Q.chain.algebra} (hc : IsUnit c)
    (g : ChainPoint.Hom P.chain (scaledRooted Q hc hns).chain)
    (r : ∀ {D : RootSet P.chain.operation} {E : RootSet (scaledRooted Q hc hns).chain.operation},
      RootSet.IsComap g.operation D E →
        (P.root D →ₛₗ[g.map.hom.toRingHom] (scaledRooted Q hc hns).root E))
    (hr : ∀ {D : RootSet P.chain.operation} {E : RootSet (scaledRooted Q hc hns).chain.operation}
      (h : RootSet.IsComap g.operation D E),
      Submodule.span (scaledRooted Q hc hns).chain.algebra (Set.range (r h)) = ⊤)
    (hsq : ∀ {D : RootSet P.chain.operation} {E : RootSet (scaledRooted Q hc hns).chain.operation}
      (h : RootSet.IsComap g.operation D E),
      ChainPoint.IsRootSquare g h (P.isRoot D) ((scaledRooted Q hc hns).isRoot E) (r h)) :
    RootedChainPoint.Hom P (scaledRooted Q hc hns) where
  chain := g
  root h := r h
  span_root h := hr h
  root_square h := hsq h
  root_mul _ _ _ h := (hP _ _ _ h).elim

/-- A map of chains of two points with free roots keeping the trivialisations is a morphism of
points up to a unit in the squares. -/
theorem exists_hom_scaledPoint_of_chainHom {U B : RootedGrassmannianPoint k H X n}
    (f : ChainPoint.Hom U.point.chain B.point.chain)
    (ho : f.operation = eqToHom (U.operation_eq.trans B.operation_eq.symm))
    (hf : B.frame ≫ (ChainPoint.pushTorsor f (L := Set.univ) (L' := Set.univ)
          (n := ChainPoint.startNode U.isHecke) (n' := ChainPoint.startNode B.isHecke)
          (start_le_lift U.isHecke B.isHecke U.not_precedes f.operation)).hom =
        functionsTestHom X (ChainPoint.pushDiscHom f (L := Set.univ) (L' := Set.univ)
          (Set.subset_univ _)) ≫ U.frame)
    {D₀ : RootSet U.point.chain.operation} {D : RootSet B.point.chain.operation}
    (h₀ : RootSet.IsComap f.operation D₀ D)
    (hpush : ∃ p : U.point.chain.RunDet D₀ →ₛₗ[f.map.hom.toRingHom] B.point.chain.RunDet D,
      Submodule.span B.point.chain.algebra (Set.range p) = ⊤ ∧
        ∀ a b, ChainPoint.IsRunPushed f h₀ a b ↔ b = p a)
    (e₀ : U.point.root D₀ ≃ₗ[U.point.chain.algebra] U.point.chain.algebra)
    (e : B.point.root D ≃ₗ[B.point.chain.algebra] B.point.chain.algebra) :
    ∃ (c : B.point.chain.algebra) (hc : IsUnit c), Nonempty (U ⟶ scaledPoint B hc) := by
  obtain ⟨c, r, hc, hr, hr'⟩ := exists_scaled_rootMap (A := U.point) (B := B.point) f h₀ e₀ e hpush
  have key : ∀ {E : RootSet U.point.chain.operation} {E' : RootSet B.point.chain.operation}
      (h : RootSet.IsComap f.operation E E'),
      ∃ r : U.point.root E →ₛₗ[f.map.hom.toRingHom] B.point.root E',
        Submodule.span B.point.chain.algebra (Set.range r) = ⊤ ∧
          ∀ x y, ChainPoint.IsRunPushed f h (U.point.square E (x ⊗ₜ y))
            (c • B.point.square E' (r x ⊗ₜ r y)) :=
    fun {E E'} h => by
    obtain rfl : E' = D := (TrivialGroupChain.subsingleton_rootSet B).elim _ _
    obtain rfl : E = D₀ := (TrivialGroupChain.subsingleton_rootSet U).elim _ _
    exact ⟨r, hr, hr'⟩
  choose s hs hs' using @key
  exact ⟨c, hc, ⟨⟨homToScaled (fun _ _ _ => TrivialGroupChain.not_isSplit U)
    (fun _ _ _ => TrivialGroupChain.not_isSplit B) hc f s hs hs', ho, hf⟩⟩⟩

end Proper

section Curve

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {n : ℕ}

/-- **Trivial modification passes along morphisms of points.** -/
theorem UnitLocus.IsTrivialModification.of_hom {A B : RootedGrassmannianPoint k H X n}
    (hA : UnitLocus.IsTrivialModification A) (φ : A ⟶ B) :
    UnitLocus.IsTrivialModification B := by
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_sectionExtends A.point.chain
    (UnitLocus.startNode_le_offPoints A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) rfl rfl rfl A.frame A.frame_proj
  obtain ⟨hl₀, hl₁, hlm, hsub⟩ :=
    UnitLocus.le_lift_eqToHom _ φ.operation_eq A.isHecke B.isHecke
  obtain ⟨hi₀, hi₁, him, hisub⟩ :=
    UnitLocus.le_lift_eqToHom _ (RootedGrassmannianPoint.Hom.id A).operation_eq A.isHecke A.isHecke
  have hzero := (hT A.point.chain (RootedGrassmannianPoint.Hom.id A).hom.chain
    (UnitLocus.startNode_le_offPoints A)
    ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) hi₀ hi₁ him rfl rfl rfl hisub
    A.frame A.frame_proj (RootedGrassmannianPoint.Hom.id A).frame_eq).1 hA
  exact (hT B.point.chain φ.hom.chain (UnitLocus.startNode_le_offPoints B)
    ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ) hl₀ hl₁ hlm rfl rfl rfl hsub
    B.frame B.frame_proj φ.frame_eq).2 fun r hr => by
      rw [show r = 0 from hzero r hr, map_zero]

end Curve

namespace UnitSection

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (hH : IsReductive k H) [IsSmoothProjectiveCurve X.hom] {n : ℕ}

/-- **A point with trivial modification and free roots receives, up to a unit in the squares, a
morphism from the unit point of its tuple.** -/
theorem exists_hom_scaledPoint_of_isTrivialModification (B : RootedGrassmannianPoint k H X n)
    (hB : UnitLocus.IsTrivialModification B) (D : RootSet B.point.chain.operation)
    (e : B.point.root D ≃ₗ[B.point.chain.algebra] B.point.chain.algebra) :
    ∃ (x : Fin (n + 1) → (testScheme B.point.chain.algebra ⟶ X)) (c : B.point.chain.algebra)
      (hc : IsUnit c), Nonempty (unitPoint hH x ⟶ scaledPoint B hc) := by
  let U := unitPoint hH fun i : Fin (n + 1) =>
    B.point.chain.points (labelMap (eqToHom B.operation_eq) i)
  have hp : ∀ j, B.point.chain.points j = testHom (𝟙 _) ≫ U.point.chain.points
      (labelMap (eqToHom (U.operation_eq.trans B.operation_eq.symm)) j) := fun j => by
    rw [PuncturedDiscData.testHom_id, Category.id_comp]
    refine congrArg B.point.chain.points ?_
    refine (labelMap_id j).symm.trans (Eq.trans ?_ (labelMap_comp _ j))
    exact congrArg (labelMap · j) ((eqToHom_refl _ rfl).symm.trans (eqToHom_trans _ _).symm)
  obtain ⟨f, ho, hg, hf⟩ := UnitLocus.exists_chainHom_of_isTrivialModification (A := U) (B := B)
    (𝟙 B.point.chain.algebra) hp (isTrivialModification_unitPoint hH _) hB
  obtain ⟨c, hc, hu⟩ := exists_hom_scaledPoint_of_chainHom (U := U) (B := B) f ho hf
    (RootSet.isComap_comap f.operation D) (exists_runPushMap hH f _) (LinearEquiv.refl _ _) e
  exact ⟨_, c, hc, hu⟩

include hH in
/-- **The unit section reaches the unit locus smooth locally**: at every prime of its algebra a
point with trivial modification is, after a smooth map of algebras, the target of a morphism from
a unit point. -/
theorem exists_smooth_reach_unitSection (A : (grassmannianGerbe k H X n).obj)
    (hA : A ∈ UnitLocus.unitLocus k H X n)
    (q : PrimeSpectrum ((grassmannianGerbe k H X n).p.obj A)) :
    ∃ (e : (pointsStack X (ULift.{u} (Fin (n + 1)))).obj) (b : (grassmannianGerbe k H X n).obj)
      (m : A ⟶ b), Nonempty ((unitSection hH).obj e ⟶ b) ∧
      ((grassmannianGerbe k H X n).p.map m).hom.toRingHom.Smooth ∧
      q ∈ Set.range (PrimeSpectrum.comap
        ((grassmannianGerbe k H X n).p.map m).hom.toRingHom) := by
  obtain ⟨D⟩ := nonempty_rootSet A.obj
  let R := A.obj.point.chain.algebra
  have := A.obj.point.invertible D
  let q₀ : PrimeSpectrum R := q
  obtain ⟨y, ψ, hψ⟩ := exists_dual_apply_notMem (M := A.obj.point.root D) q₀
  let f₁ : R ⟶ CommAlgCat.of k (Localization.Away (ψ y)) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (ψ y)))
  obtain ⟨A₁, μ₁, e₁, hμ₁⟩ := ClassicalPrestack.exists_lift_iso (grassmannianGerbe k H X n) A f₁
  let g₁ := μ₁.hom.hom.chain.map
  have hg₁ : g₁ = f₁ ≫ e₁.hom := hμ₁
  have hh : IsUnit (g₁.hom (ψ y)) := by
    rw [hg₁]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ψ y)) (ψ y)).map
      e₁.hom.hom.toRingHom
  obtain ⟨D₁⟩ := nonempty_rootSet A₁.obj
  have hD₁ : RootSet.IsComap μ₁.hom.hom.chain.operation D D₁ := by
    have := TrivialGroupChain.subsingleton_rootSet A.obj
    exact Subsingleton.elim (RootSet.comap _ D₁) D ▸ RootSet.isComap_comap _ _
  let r₁ := μ₁.hom.hom.root hD₁
  let δ : A₁.obj.point.root D₁ := r₁ y
  have hδ : Submodule.span A₁.obj.point.chain.algebra {δ} = ⊤ :=
    span_singleton_eq_top (σ := g₁.hom.toRingHom) r₁.toAddMonoidHom r₁.map_smulₛₗ
      (μ₁.hom.hom.span_root hD₁) y ψ hh
  have := A₁.obj.point.invertible D₁
  let e : A₁.obj.point.root D₁ ≃ₗ[A₁.obj.point.chain.algebra] A₁.obj.point.chain.algebra :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ δ)
      (Module.Invertible.bijective_of_surjective fun z =>
        Submodule.mem_span_singleton.1 (hδ ▸ Submodule.mem_top (x := z)))).symm
  obtain ⟨x, c, hc, ⟨u⟩⟩ := exists_hom_scaledPoint_of_isTrivialModification hH A₁.obj
    (hA.of_hom μ₁.hom) D₁ e
  obtain ⟨T, f₂, hf₂, hf₂s, t, ht⟩ := exists_etale_sqrt
    (isUnit_iff_ne_zero.2 (two_ne_zero (α := k)))
    A₁.obj.point.chain.algebra hc
  obtain ⟨A₂, μ₂, e₂, hμ₂⟩ := ClassicalPrestack.exists_lift_iso (grassmannianGerbe k H X n) A₁ f₂
  let g₂ := μ₂.hom.hom.chain.map
  have hg₂ : g₂ = f₂ ≫ e₂.hom := hμ₂
  have hd : g₂.hom c = e₂.hom.hom t * e₂.hom.hom t := by
    rw [hg₂, ← map_mul]
    exact (congrArg e₂.hom.hom ht).symm
  obtain ⟨v⟩ := exists_hom_scaledPoint μ₂.hom (fun g _ _ h => exists_runPushMap hH g h) hc hd
  have hiso : ∀ {R S : CommAlgCat.{u} k} (i : R ≅ S), i.hom.hom.toRingHom.Etale ∧
      Function.Surjective (PrimeSpectrum.comap i.hom.hom.toRingHom) := fun i =>
    let r := (CommAlgCat.algEquivOfIso i).toRingEquiv
    ⟨RingHom.Etale.respectsIso.1 _ r (RingHom.etale_algebraMap.2 inferInstance),
      fun p => ⟨PrimeSpectrum.comap r.symm.toRingHom p, by
        rw [← PrimeSpectrum.comap_comp_apply]
        exact congrFun (congrArg PrimeSpectrum.comap (RingHom.ext (g := RingHom.id _) fun x =>
          r.symm_apply_apply x)) p⟩⟩
  obtain ⟨q₁', hq₁'⟩ : q₀ ∈ Set.range
      (PrimeSpectrum.comap (algebraMap R (Localization.Away (ψ y)))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ (ψ y)]
    exact hψ
  obtain ⟨q₁, hq₁⟩ := (hiso e₁).2 q₁'
  obtain ⟨q₂', hq₂'⟩ := hf₂s q₁
  obtain ⟨q₂, hq₂⟩ := (hiso e₂).2 q₂'
  refine ⟨⟨A₁.obj.point.chain.algebra, fun i => x i.down⟩, A₂, μ₁ ≫ μ₂,
    ⟨ObjectProperty.homMk (u ≫ v)⟩, ?_, q₂, ?_⟩
  · change (g₁ ≫ g₂).hom.toRingHom.Smooth
    rw [hg₁, hg₂]
    exact ((RingHom.etale_iff_formallyUnramified_and_smooth _).1
      (RingHom.Etale.stableUnderComposition _ _
        (RingHom.Etale.stableUnderComposition _ _
          (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (ψ y))) (hiso e₁).1)
        (RingHom.Etale.stableUnderComposition _ _ hf₂ (hiso e₂).1))).2
  · change PrimeSpectrum.comap (g₁ ≫ g₂).hom.toRingHom q₂ = q₀
    rw [hg₁, hg₂, ← hq₁', ← hq₁, ← hq₂', ← hq₂]
    rfl

end UnitSection

end LanglandsTheory

end
