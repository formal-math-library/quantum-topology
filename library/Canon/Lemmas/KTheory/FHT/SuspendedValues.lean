/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellValues
import Canon.Lemmas.KTheory.FHT.Degree
import Canon.Lemmas.KTheory.FHT.PushforwardRestrict

/-!
# Classes on a product as suspended classes

The sections over `X × ℝ^d` are functions on `ℝ^d` with values in the sections over `X`, so
classes of the former are classes of the suspended sections.  In this form pull-back along a map
of twistings is that of the twisted groups in degree `-d`, and the image of scalar classes under
a map that on an open cell is a field of lines times functions, and vanishes off it, is the
extension by zero of the classes of the lines.

## Main definitions

* `KTheory.CompactOperatorBundle.suspendedK`: the classes on `X × ℝ^d` as suspended classes.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.pullK_twistedKDegreeEquiv`: pull-backs of the
  classes in degree `-d`.
* `KTheory.CompactOperatorBundle.exists_cellK_eq_suspendedK_eq_pushK`: a field of lines times
  functions on a cell.
-/

open Topology
open scoped ZeroAtInfty OnePoint
open ZeroAtInftyContinuousMap (mapValues compNonUnitalAlgHom)

noncomputable section

namespace KTheory.CompactOperatorBundle

section Values

variable {G X H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (S : SubMulAction G X) (hS : ∀ x, x ∈ S) (d : ℕ)

include hS in
omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- A part that is the whole base is included properly. -/
theorem isProperMap_val_of_forall_mem : IsProperMap (Subtype.val : S → X) :=
  (show IsClosed (S : Set X) by
    rw [Set.eq_univ_of_forall hS]
    exact isClosed_univ).isClosedEmbedding_subtypeVal.isProperMap

/-- The function on `ℝ^d` with values in the sections on `X` of a section on `X × ℝ^d`. -/
def suspendedValues :
    (τ.prodSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))).sectionAlgebra →ₙₐ[ℂ]
      C₀(EuclideanSpace ℝ (Fin d), (τ.restrict S).Sections) :=
  let e : EuclideanSpace ℝ (Fin d) ≃ₜ WithTrivialAction G (EuclideanSpace ℝ (Fin d)) :=
    Homeomorph.refl (EuclideanSpace ℝ (Fin d))
  let hp := isProperMap_val_of_forall_mem S hS
  let F : (τ.prodSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))).Sections →ₙₐ[ℂ]
      C₀(EuclideanSpace ℝ (Fin d), (τ.restrict S).Sections) :=
    (mapValues _ ((τ.isBundleMap_restrict S).pullback hp)
      ((τ.isBundleMap_restrict S).continuous_pullback hp)).comp
      ((compNonUnitalAlgHom (R := ℂ) e.toCocompactMap).comp (τ.curry _))
  { toFun := fun a => F a
    map_smul' := fun c a => _root_.map_smul F c a
    map_zero' := _root_.map_zero F
    map_add' := fun a b => _root_.map_add F a b
    map_mul' := fun a b => _root_.map_mul F a b }

/-- The values of the function of a section. -/
theorem suspendedValues_apply
    (a : (τ.prodSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))).sectionAlgebra)
    (y : EuclideanSpace ℝ (Fin d)) (q : τ.frames S) :
    τ.suspendedValues S hS d a y q = a.1 (q.1, WithTrivialAction.mk y) := rfl

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The functions commute with the translations. -/
theorem suspendedValues_translate (g : G)
    (a : (τ.prodSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))).sectionAlgebra) :
    τ.suspendedValues S hS d ((τ.prodSpace _).translate g a) =
      ((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin d))).toFun g
        (τ.suspendedValues S hS d a) :=
  ZeroAtInftyContinuousMap.ext fun _ => Sections.ext fun _ => rfl

/-- The functions of the sections with a unit adjoined. -/
def suspendedUnitValues :
    Unitization ℂ (τ.prodSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))).sectionAlgebra
      →ₐ[ℂ] Unitization ℂ C₀(EuclideanSpace ℝ (Fin d), (τ.restrict S).Sections) :=
  Unitization.lift ((Unitization.inrNonUnitalAlgHom ℂ _).comp (τ.suspendedValues S hS d))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The scalar part is kept. -/
theorem fst_suspendedUnitValues (r) : (τ.suspendedUnitValues S hS d r).fst = r.fst := by
  simp [suspendedUnitValues, Unitization.algebraMap_eq_inl]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The part without unit is the function. -/
theorem snd_suspendedUnitValues (r) :
    (τ.suspendedUnitValues S hS d r).snd = τ.suspendedValues S hS d r.snd := by
  simp [suspendedUnitValues, Unitization.algebraMap_eq_inl]

/-- The functions with a unit adjoined commute with the actions. -/
theorem suspendedUnitValues_action (g : G) (r) :
    τ.suspendedUnitValues S hS d
        ((τ.prodSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))).action g r) =
      ((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin d))).unitAction g
        (τ.suspendedUnitValues S hS d r) := by
  refine Unitization.ext ?_ ?_
  · simp [fst_suspendedUnitValues, action, AlgAction.unitAction_apply,
      Unitization.algebraMap_eq_inl]
  · simp [snd_suspendedUnitValues, action, AlgAction.unitAction_apply,
      Unitization.algebraMap_eq_inl, suspendedValues_translate]

/-- **The classes on `X × ℝ^d` as suspended classes.** -/
def suspendedK :
    equivariantK0 (τ.prodSpace (WithTrivialAction G (EuclideanSpace ℝ (Fin d)))).action →+
      equivariantK0
        ((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin d))).unitAction :=
  equivariantK0.map (τ.suspendedUnitValues S hS d) (τ.suspendedUnitValues_action S hS d)

end Values

section Pull

/-- A change of group and a map are one map along the homomorphism. -/
theorem coe_k0Map_k0Restrict {G K B C : Type*} [Group G] [TopologicalSpace G]
    [Group K] [TopologicalSpace K] [NonUnitalNormedRing B] [NormedSpace ℂ B]
    [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [NonUnitalNormedRing C] [NormedSpace ℂ C]
    [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] {β : AlgAction G B} {γ : AlgAction K C}
    {ψ : K →* G} (hψ : Continuous ψ) {g : B →ₙₐ[ℂ] C} (hg : (β.comap ψ hψ).IsEquivariant γ g)
    (hu : ∀ k r, AlgAction.unitMap g (β.unitAction (ψ k) r) =
      γ.unitAction k (AlgAction.unitMap g r)) (z : β.k0) :
    (AlgAction.k0Map g hg (β.k0Restrict ψ hψ z)).1 = KTheory.restrictMap hu hψ z.1 := by
  show AlgAction.unitK0Map g hg (β.unitK0Restrict ψ hψ z.1) = _
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (AlgAction.unitK0Map g hg).comp (β.unitK0Restrict ψ hψ))
    (ψ := KTheory.restrictMap hu hψ) fun P => ?_) z.1
  simp only [AddMonoidHom.comp_apply, AlgAction.unitK0Restrict, AlgAction.unitK0Map_of,
    equivariantK0.lift_of, restrictMap_of]
  rfl

section Degree

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- **A class in degree `-d` on the whole base** is the suspended class of the class on the
product. -/
theorem coe_suspendedK0EquivRestrict_twistedKDegreeEquiv {S : SubMulAction G X}
    (huniv : (S : Set X) = Set.univ) (hS : ∀ x, x ∈ S) (d : ℕ) (x : τ.TwistedKDegree d) :
    (τ.suspendedK0EquivRestrict huniv (EuclideanSpace ℝ (Fin d))
        (τ.twistedKDegreeEquiv d x)).1 =
      τ.suspendedK S hS d ((τ.isBundleMap_suspension d).push
        (Homeomorph.refl (Suspended G X d)).isOpenEmbedding x.val) := by
  delta suspendedK0EquivRestrict IsBundleMap.suspendedK0EquivOfHomeomorph twistedKDegreeEquiv
    k0EquivProd suspendedK IsBundleMap.push
  dsimp only [AddEquiv.trans_apply, AlgAction.k0Equiv, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  show equivariantK0.map _ _ (equivariantK0.map _ _ (equivariantK0.map _ _
    (equivariantK0.map _ _ x.val))) = equivariantK0.map _ _ (equivariantK0.map _ _ x.val)
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.map _ _).comp ((equivariantK0.map _ _).comp
      ((equivariantK0.map _ _).comp (equivariantK0.map _ _))))
    (ψ := (equivariantK0.map _ _).comp (equivariantK0.map _ _)) fun P => ?_) x.val
  simp only [AddMonoidHom.comp_apply]
  erw [equivariantK0.map_of, equivariantK0.map_of]
  congr 1
  simp only [EquivariantIdempotent.map]
  congr 1
  refine Matrix.ext fun i j => Unitization.ext ?_ ?_
  · simp [suspendedUnitValues, sectionUnitMap, Unitization.algebraMap_eq_inl]
    exact AlgAction.fst_unitMap _ _
  · simp [suspendedUnitValues, sectionUnitMap, Unitization.algebraMap_eq_inl]
    erw [AlgAction.snd_unitMap]
    rfl

end Degree

variable {G K X X' H P P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction K P']
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle K X' H P'} {ψ : K →* G}
  {f : X' → X} {F : P' → P} {d : ℕ}
  {Fd : P' × WithTrivialAction K (EuclideanSpace ℝ (Fin d)) →
    τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X)}

omit [T2Space X] in
/-- A pull-back is one map along the homomorphism. -/
theorem IsBundleMapAlong.coe_pullK (hb : IsBundleMapAlong ψ τ' τ f F) (hψ : Continuous ψ)
    {S : SubMulAction G X} {S' : SubMulAction K X'} (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S)) (j : ℕ)
    (hu : ∀ k r, AlgAction.unitMap (mapValues (EuclideanSpace ℝ (Fin j))
          ((hb.restrictParts h).pullback hp) ((hb.restrictParts h).continuous_pullback hp))
        (((τ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).unitAction
          (ψ k) r) =
      ((τ'.restrict S').sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).unitAction k
        (AlgAction.unitMap (mapValues (EuclideanSpace ℝ (Fin j))
          ((hb.restrictParts h).pullback hp) ((hb.restrictParts h).continuous_pullback hp)) r))
    (y : τ.PartK S j) :
    (hb.pullK hψ h hp j y).1 = KTheory.restrictMap hu hψ y.1 :=
  (congrArg Subtype.val (hb.pullK_apply hψ h hp j y)).trans
    (coe_k0Map_k0Restrict hψ _ hu y)

-- The groups of the sections and of the algebras of sections agree only by unfolding.
set_option maxHeartbeats 1600000 in
/-- **Pull-back of classes in degree `-d`** is pull-back of the classes on the products. -/
theorem IsBundleMapAlong.pullK_twistedKDegreeEquiv (hb : IsBundleMapAlong ψ τ' τ f F)
    (hψ : Continuous ψ) {S : SubMulAction G X} (huniv : (S : Set X) = Set.univ)
    {S' : SubMulAction K X'} (hS' : ∀ x, x ∈ S') (h : Set.MapsTo f S' S)
    (hp : IsProperMap (h.restrict f S' S))
    (hd : IsBundleMapAlong ψ (τ'.prodSpace (WithTrivialAction K (EuclideanSpace ℝ (Fin d))))
      (τ.suspension d) (fun q => (f q.1, WithTrivialAction.mk q.2.out)) Fd)
    (hFd : ∀ q, (Fd q).1.2 = F q.1)
    (hpd : IsProperMap fun q : X' × WithTrivialAction K (EuclideanSpace ℝ (Fin d)) =>
      (f q.1, (WithTrivialAction.mk q.2.out : WithTrivialAction G (EuclideanSpace ℝ (Fin d)))))
    (x : τ.TwistedKDegree d) :
    (hb.pullK hψ h hp d (τ.suspendedK0EquivRestrict huniv _ (τ.twistedKDegreeEquiv d x))).1 =
      τ'.suspendedK S' hS' d (hd.pullClass hpd hψ x.val) := by
  have hS : ∀ x, x ∈ S := fun x => huniv.ge (Set.mem_univ x)
  have hu := (((hb.restrictParts h).isEquivariant_pullback hψ hp).mapValues
    ((hb.restrictParts h).continuous_pullback hp) (X := EuclideanSpace ℝ (Fin d))).unitMap
  refine (hb.coe_pullK hψ h hp d hu _).trans ?_
  have hS : ∀ x, x ∈ S := fun x => huniv.ge (Set.mem_univ x)
  refine (congrArg (KTheory.restrictMap hu hψ)
    (τ.coe_suspendedK0EquivRestrict_twistedKDegreeEquiv huniv hS d x)).trans ?_
  delta suspendedK IsBundleMap.push pullClass
  refine (congrArg (KTheory.restrictMap hu hψ) (k0_map_map _ _ _ _
    (fun g r => ?_) x.val)).trans ?_
  · rw [AlgHom.comp_apply, AlgHom.comp_apply,
      sectionUnitMap_action _ ((τ.isBundleMap_suspension d).extendSection_translate _),
      τ.suspendedUnitValues_action S hS d]
  refine (restrictMap_map hψ _ _ hu (fun k r => ?_) x.val).trans ?_
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
      sectionUnitMap_action _ ((τ.isBundleMap_suspension d).extendSection_translate _),
      τ.suspendedUnitValues_action S hS d]
    exact hu k _
  refine Eq.trans ?_ (map_restrictMap hψ _ _ _ (fun k r => ?_) x.val).symm
  · refine restrictMap_congr hψ (AlgHom.ext fun r => Unitization.ext ?_
      (ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun q => ?_)) _ _ _
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, τ'.fst_suspendedUnitValues,
        fst_sectionUnitMap]
      erw [AlgAction.fst_unitMap]
      rw [τ.fst_suspendedUnitValues, fst_sectionUnitMap]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
        τ'.snd_suspendedUnitValues]
      erw [AlgAction.snd_unitMap]
      rw [τ.snd_suspendedUnitValues]
      rw [snd_sectionUnitMap, snd_sectionUnitMap]
      show Function.extend
        (fun p : τ.PullbackFrames
            (EquivariantMap.fst : EquivariantMap G (Suspended G X d) X) =>
          ((p.1.2, p.1.1.2) : P × WithTrivialAction G (EuclideanSpace ℝ (Fin d))))
        r.snd.1 0 (F q.1, WithTrivialAction.mk y) =
        r.snd.1 (Fd (q.1, WithTrivialAction.mk y))
      rw [show (F q.1, (WithTrivialAction.mk y : WithTrivialAction G (EuclideanSpace ℝ (Fin d)))) =
        ((Fd (q.1, WithTrivialAction.mk y)).1.2, (Fd (q.1, WithTrivialAction.mk y)).1.1.2) from
          Prod.ext (hFd (q.1, WithTrivialAction.mk y)).symm
            (congrArg Prod.snd (hd.proj_map (q.1, WithTrivialAction.mk y))).symm]
      exact ((τ.isBundleMap_suspension d).injective
        (Homeomorph.refl (Suspended G X d)).injective).extend_apply _ _ _
  · rw [AlgHom.comp_apply, AlgHom.comp_apply,
      sectionUnitMap_action_along _ (hd.pullSections_translate hpd),
      τ'.suspendedUnitValues_action S' hS' d]

end Pull

section Lift

variable (G : Type*) {Y Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Q] [MulAction G Q]
  (σ : CompactOperatorBundle G (WithTrivialAction G Y) ℂ Q)
  (S : SubMulAction G (WithTrivialAction G Y)) (hS : ∀ y, y ∈ S) (j : ℕ)

/-- An equivariant map to the functions on the compactification factors through the suspended
sections with a unit adjoined. -/
theorem exists_cellValues_lift {R : Type*} [Semiring R] [Algebra ℂ R] {υ : G →* (R →ₐ[ℂ] R)}
    (f : R →ₐ[ℂ] C(OnePoint (WithTrivialAction G (Y × EuclideanSpace ℝ (Fin j))), ℂ))
    (hf : ∀ g r, f (υ g r) =
      onePointAction _ (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g (f r)) :
    ∃ (l : R →ₐ[ℂ] Unitization ℂ C₀(EuclideanSpace ℝ (Fin j), (σ.restrict S).Sections))
      (_ : ∀ g r, l (υ g r) =
        ((σ.restrict S).sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).unitAction g (l r)),
      ∀ r, cellValues G σ S hS j (l r) = f r := by
  let e := AlgEquiv.ofBijective (cellValues G σ S hS j) (bijective_cellValues G σ S hS j)
  have he : ∀ r, cellValues G σ S hS j (e.symm (f r)) = f r := fun r => e.apply_symm_apply _
  refine ⟨e.symm.toAlgHom.comp f, fun g r => (bijective_cellValues G σ S hS j).1 ?_, he⟩
  show cellValues G σ S hS j (e.symm (f (υ g r))) =
    cellValues G σ S hS j (_ : Unitization ℂ _)
  rw [he, cellValues_action, hf]
  exact congrArg _ (he r).symm

end Lift

section Line

variable {K X Y H P Q : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [TopologicalSpace X] [T2Space X] [MulAction K X] [ContinuousSMul K X]
  [TopologicalSpace Y] [T2Space Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction K P] [TopologicalSpace Q]
  [MulAction K Q] {τ : CompactOperatorBundle K X H P}
  {σ : CompactOperatorBundle K (WithTrivialAction K Y) H Q} {E : Q → H →L[ℂ] H}
  {c : WithTrivialAction K Y → X} {Fc : Q → P} {d : ℕ}

-- The groups of the sections and of the algebras of sections agree only by unfolding.
set_option maxHeartbeats 1600000 in
/-- **A field of lines times functions on a cell is the extension by zero of the classes of the
lines.** -/
theorem exists_cellK_eq_suspendedK_eq_pushK (hE : σ.IsInvariantProjection E)
    (hc : IsBundleMap σ τ c Fc) {T : SubMulAction K X} (hT : ∀ x, x ∈ T)
    {S : SubMulAction K (WithTrivialAction K Y)} (hS : ∀ y, y ∈ S) (h : Set.MapsTo c S T)
    (ho : IsOpenEmbedding (h.restrict c S T))
    (φ : (trivialTwisting K (WithTrivialAction K (Y × EuclideanSpace ℝ (Fin d))) ℂ).sectionAlgebra
      →ₙₐ[ℂ] (τ.prodSpace (WithTrivialAction K (EuclideanSpace ℝ (Fin d)))).sectionAlgebra)
    (hφ : ∀ k b, φ ((trivialTwisting K _ ℂ).translate k b) = (τ.prodSpace _).translate k (φ b))
    (hin : ∀ b r (y : EuclideanSpace ℝ (Fin d)), (φ b).1 (Fc r, WithTrivialAction.mk y) =
      scalarOf (b.1 (unitFrame K (WithTrivialAction.mk ((σ.proj r).out, y)))) • E r)
    (hout : ∀ b p (y : EuclideanSpace ℝ (Fin d)), τ.proj p ∉ Set.range c →
      (φ b).1 (p, WithTrivialAction.mk y) = 0)
    {w : equivariantK0
      (trivialTwisting K (WithTrivialAction K (Y × EuclideanSpace ℝ (Fin d))) ℂ).action}
    (hw : (trivialTwisting K (WithTrivialAction K (Y × EuclideanSpace ℝ (Fin d))) ℂ).augmentation
      w = 0) :
    ∃ w' : (trivialTwisting K (WithTrivialAction K Y) ℂ).PartK S d,
      cellK K _ S hS d w' = equivariantK0.map (scalarValues K _) scalarValues_action w ∧
      τ.suspendedK T hT d (equivariantK0.map (sectionUnitMap φ) (sectionUnitMap_action φ hφ) w) =
        (hc.pushK h ho d (hE.lineK (trivialTwisting K (WithTrivialAction K Y) ℂ) S d w')).1 := by
  obtain ⟨l, hl, hlv⟩ := exists_cellValues_lift K (trivialTwisting K (WithTrivialAction K Y) ℂ)
    S hS d (scalarValues K (WithTrivialAction K (Y × EuclideanSpace ℝ (Fin d))))
    scalarValues_action
  have hfst : ∀ a, (l a).fst = a.fst := fun a => by
    rw [← cellValues_infty K _ S hS d (l a), hlv]
    exact scalarValues_infty a
  have hmem : equivariantK0.map l hl w ∈
      (((trivialTwisting K (WithTrivialAction K Y) ℂ).restrict S).sectionsAction.zeroAtInfty
        (EuclideanSpace ℝ (Fin d))).k0 := by
    show AlgAction.augmentation _ _ = 0
    exact (k0_map_map_eq _ _ _ _ (Unitization.fstHom ℂ _)
      (trivialTwisting K _ ℂ).fstHom_action hfst w).trans hw
  refine ⟨⟨_, hmem⟩, k0_map_map_eq _ hl _ _ _ scalarValues_action hlv w, ?_⟩
  have hval : ∀ a (y : EuclideanSpace ℝ (Fin d)) (x : WithTrivialAction K Y),
      ((trivialTwisting K (WithTrivialAction K Y) ℂ).restrict S).lineValue ((l a).snd y)
          ⟨x, hS x⟩ =
        scalarOf (a.snd.1 (unitFrame K (WithTrivialAction.mk (x.out, y)))) := fun a y x => by
    have h1 := DFunLike.congr_fun (hlv a)
      ((WithTrivialAction.mk (x.out, y) : WithTrivialAction K _) : OnePoint _)
    rw [cellValues_coe, hfst] at h1
    refine add_left_cancel (a := a.fst) (h1.trans ?_)
    show (trivialTwisting K _ ℂ).valueAt _ a = _
    simp only [valueAt_apply]
    rfl
  delta suspendedK IsBundleMap.pushK IsInvariantProjection.lineK
  show equivariantK0.map _ _ (equivariantK0.map _ _ w) =
    equivariantK0.map _ _ (equivariantK0.map _ _ (equivariantK0.map l hl w))
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.map _ _).comp (equivariantK0.map _ _))
    (ψ := (equivariantK0.map _ _).comp ((equivariantK0.map _ _).comp (equivariantK0.map l hl)))
    fun P => ?_) w
  simp only [AddMonoidHom.comp_apply]
  erw [equivariantK0.map_of, equivariantK0.map_of]
  congr 1
  simp only [EquivariantIdempotent.map]
  congr 1
  refine Matrix.ext fun i k => ?_
  simp only [Matrix.map_apply]
  generalize P.matrix i k = r
  refine Unitization.ext ?_ (ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun p => ?_)
  · rw [fst_suspendedUnitValues, fst_sectionUnitMap]
    erw [AlgAction.fst_unitMap, AlgAction.fst_unitMap]
    exact (hfst r).symm
  · rw [snd_suspendedUnitValues, snd_sectionUnitMap]
    erw [AlgAction.snd_unitMap, AlgAction.snd_unitMap]
    show (φ r.snd).1 (p.1, WithTrivialAction.mk y) =
      (hc.restrictParts h).extend ho ((hE.restrict S).lineHom _ ((l r).snd y)) p
    by_cases hp : (τ.restrict T).proj p ∈ Set.range (h.restrict c S T)
    · obtain ⟨q, rfl⟩ := (hc.restrictParts h).exists_map_eq hp
      rw [(hc.restrictParts h).extend_apply_map, IsInvariantProjection.lineHom_apply]
      refine (hin r.snd q.1 y).trans (congrArg (fun z : ℂ => z • E q.1) ?_)
      exact (hval r y (σ.proj q.1)).symm
    · rw [(hc.restrictParts h).extend_apply_of_not_mem ho _ hp]
      refine hout r.snd p.1 y ?_
      rintro ⟨x, hx⟩
      exact hp ⟨⟨x, hS x⟩, Subtype.ext hx⟩

end Line

end KTheory.CompactOperatorBundle

end
