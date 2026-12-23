import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.BundleTorsors
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FibreSections

/-!
# Families on two charts are the torsors along the diagram of bundles

Over every algebra the families of torsors on two charts and the maps over the identity are the
sections of torsors along the tensor products of the algebra with the diagram of bundles: maps are
determined by and glue from those of torsors at the charts, and every section comes from a family.

## Main definitions

* `LanglandsSpectral.PoleChart.spanBundleIso`: the torsors at the charts are those of the family.

## Main results

* `LanglandsSpectral.PoleChart.exists_map_bundleTorsors`: maps of torsors come from families.
* `LanglandsSpectral.PoleChart.exists_bundleTorsors_iso`: every diagram comes from a family.
* `LanglandsSpectral.PoleChart.isEquivalence_curried_bundleTorsors`: the equivalence.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
open HopfAlgebra (AffineTorsor)
open LanglandsStatement (eqToHom_tensor_right)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped TensorProduct

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} (P : PoleChart X)

/-- The diagram of torsors of a family. -/
abbrev bundleDiagramTorsors (a : ChartFamily H P.C) :
    IsBundleVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H :=
  (Functor.curry.obj (bundleTorsors H P)).obj a

/-- The map from the chart of a chart to it is the identity. -/
theorem spanCounit_app_spanVertices (z : WalkingCospan) :
    IsIso (spanCounit.{u}.app (spanVertices.obj z)) := by
  rw [← spanVertices_map_spanUnit]
  infer_instance

/-- The torsors at the charts of the charts map isomorphically to those of the diagram. -/
theorem isIso_toPushDiagram_app (a : ChartFamily H P.C) (z : WalkingCospan) :
    IsIso ((LocallyTrivialTorsor.toPushDiagram (chartTorsors H P) (chartValues H P)).app
      (a, spanVertices.obj z)) := by
  have := spanCounit_app_spanVertices.{u} z
  let c := spanCounit.{u}.app (spanVertices.obj z)
  let q := P.bundleDiagram ⋙ ReductionPoint.forget X
  have e : IsIso ((tensor (CommAlgCat.{u} k)).map
      ((𝟙 a.base, q.map c) : (a.base, q.obj _) ⟶ (a.base, q.obj (spanVertices.obj z)))) :=
    ((tensor (CommAlgCat.{u} k)).mapIso
      (Iso.prod (Iso.refl a.base) (asIso (q.map c)))).isIso_hom
  have : IsIso ((chartValues H P).app (a, spanVertices.obj z)) := by
    change IsIso ((spanAlgebras (H := H) P).inv.app (a, toSpan.obj (spanVertices.obj z)) ≫
      (tensor (CommAlgCat.{u} k)).map _)
    exact IsIso.comp_isIso' inferInstance e
  have : IsIso ((LocallyTrivialTorsor.toPushDiagram (chartTorsors H P) (chartValues H P)).app
      (a, spanVertices.obj z)).base := this
  exact LocallyTrivialTorsor.isIso_of_isIso_base _

variable (H) in
/-- The torsors of the diagram at the charts are those of the family, as a transformation. -/
def toSpanBundle :
    Functor.uncurry.obj (spanTorsors H P.C) ⟶
      (𝟭 (ChartFamily H P.C)).prod spanVertices ⋙ bundleTorsors H P :=
  Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 (ChartFamily H P.C))) spanUnit.inv)
      (Functor.uncurry.obj (spanTorsors H P.C)) ≫
    Functor.whiskerLeft ((𝟭 (ChartFamily H P.C)).prod spanVertices)
      (LocallyTrivialTorsor.toPushDiagram (chartTorsors H P) (chartValues H P))

variable (H) in
/-- **The torsors of the diagram at the charts are those of the family.** -/
def spanBundleIso :
    Functor.uncurry.obj (spanTorsors H P.C) ≅
      (𝟭 (ChartFamily H P.C)).prod spanVertices ⋙ bundleTorsors H P :=
  have : ∀ x, IsIso ((toSpanBundle H P).app x) := fun x ↦ by
    have := isIso_toPushDiagram_app P x.1 x.2
    have e : IsIso ((Functor.uncurry.obj (spanTorsors H P.C)).map
        ((𝟙 x.1, spanUnit.inv.app x.2) : x ⟶ (x.1, toSpan.obj (spanVertices.obj x.2)))) :=
      ((Functor.uncurry.obj (spanTorsors H P.C)).mapIso
        (Iso.prod (Iso.refl x.1) (spanUnit.symm.app x.2))).isIso_hom
    exact IsIso.comp_isIso' e this
  have := NatIso.isIso_of_isIso_app (toSpanBundle H P)
  asIso (toSpanBundle H P)

/-- The identification at the charts lies over the identity. -/
theorem spanBundleIso_base (x : ChartFamily H P.C × WalkingCospan) :
    ((spanBundleIso H P).hom.app x).base =
      (spanAlgebras (H := H) P).inv.app x := by
  obtain ⟨a, z⟩ := x
  have hc : spanCounit.{u}.app (spanVertices.obj z) = spanVertices.map (spanUnit.hom.app z) :=
    (spanVertices_map_spanUnit z).symm
  change ((Functor.uncurry.obj (spanTorsors H P.C)).map
      ((𝟙 a, spanUnit.inv.app z) : (a, z) ⟶ (a, toSpan.obj (spanVertices.obj z)))).base ≫
    (spanAlgebras (H := H) P).inv.app (a, toSpan.obj (spanVertices.obj z)) ≫
      (tensor (CommAlgCat.{u} k)).map
        ((𝟙 a.base, (P.bundleDiagram ⋙ ReductionPoint.forget X).map
          (spanCounit.app (spanVertices.obj z))) :
          (a.base, _) ⟶ (a.base, _)) = _
  rw [hc]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _)
    ((spanAlgebras (H := H) P).inv.naturality
      ((𝟙 a, spanUnit.inv.app z) : (a, z) ⟶ (a, toSpan.obj (spanVertices.obj z))))).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans ?_ (Category.id_comp _)
  refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
  change (((ChartFamily.algebra H P.C).prod
      (spanVertices ⋙ P.bundleDiagram ⋙ ReductionPoint.forget X)) ⋙ tensor _).map
        ((𝟙 a, spanUnit.inv.app z) : (a, z) ⟶ (a, toSpan.obj (spanVertices.obj z))) ≫
      (((ChartFamily.algebra H P.C).prod
        (spanVertices ⋙ P.bundleDiagram ⋙ ReductionPoint.forget X)) ⋙ tensor _).map
          ((𝟙 a, spanUnit.hom.app z) : (a, toSpan.obj (spanVertices.obj z)) ⟶ (a, z)) = _
  rw [← Functor.map_comp]
  refine Eq.trans (congrArg _ ?_) (CategoryTheory.Functor.map_id _ (a, z))
  exact Prod.ext (Category.id_comp _) (spanUnit.inv_hom_id_app z)

/-- Maps of families are determined by their maps of torsors along the diagram. -/
theorem ext_of_bundleTorsors {a b : ChartFamily H P.C} {f g : a ⟶ b} (hb : f.base = g.base)
    (h : (Functor.curry.obj (bundleTorsors H P)).map f =
      (Functor.curry.obj (bundleTorsors H P)).map g) : f = g := by
  have key : ∀ z, ((spanTorsors H P.C).map f).app z = ((spanTorsors H P.C).map g).app z := by
    intro z
    have e := fun f : a ⟶ b ↦ (spanBundleIso H P).hom.naturality
      ((f, 𝟙 z) : (a, z) ⟶ (b, z))
    have hfg : ((𝟭 (ChartFamily H P.C)).prod spanVertices ⋙ bundleTorsors H P).map
        ((f, 𝟙 z) : (a, z) ⟶ (b, z)) =
      ((𝟭 (ChartFamily H P.C)).prod spanVertices ⋙ bundleTorsors H P).map
        ((g, 𝟙 z) : (a, z) ⟶ (b, z)) := by
      change (bundleTorsors H P).map
          ((f, spanVertices.map (𝟙 z)) : (a, spanVertices.obj z) ⟶ (b, spanVertices.obj z)) =
        (bundleTorsors H P).map (g, spanVertices.map (𝟙 z))
      rw [CategoryTheory.Functor.map_id]
      exact congr_app h (spanVertices.obj z)
    have := (e f).trans ((congrArg (_ ≫ ·) hfg).trans (e g).symm)
    rw [cancel_mono] at this
    simpa using this
  refine ChartFamily.hom_ext_of_agrees ⟨congrArg CommAlgCat.Hom.hom hb, ?_, ?_, ?_⟩
  · exact congrArg (fun m : torsorOver a.family.P₀ ⟶ torsorOver b.family.P₀ ↦ m.map.toAlgHom)
      (key .left)
  · exact congrArg (fun m : torsorOver a.family.P₁ ⟶ torsorOver b.family.P₁ ↦ m.map.toAlgHom)
      (key .right)
  · exact congrArg (fun m : torsorOver a.family.P ⟶ torsorOver b.family.P ↦ m.map.toAlgHom)
      (key .one)

/-- Compatible maps of the torsors at the charts over `χ` are those of a map of families. -/
theorem exists_map_spanTorsors {a b : ChartFamily H P.C} (χ : a.base ⟶ b.base)
    (θ : (spanTorsors H P.C).obj a ⟶ (spanTorsors H P.C).obj b)
    (hl : (θ.app .left).base =
      CommAlgCat.ofHom (Algebra.TensorProduct.map χ.hom (AlgHom.id k P.C.A₀)))
    (hr : (θ.app .right).base =
      CommAlgCat.ofHom (Algebra.TensorProduct.map χ.hom (AlgHom.id k P.C.A₁)))
    (ho : (θ.app .one).base =
      CommAlgCat.ofHom (Algebra.TensorProduct.map χ.hom (AlgHom.id k P.C.A))) :
    ∃ f : a ⟶ b, f.base = χ ∧ ∀ z, ((spanTorsors H P.C).map f).app z = θ.app z := by
  let φ : TwoChartTorsor.Hom χ.hom a.family b.family :=
    { map₀ := (θ.app .left).map.toAlgHom
      map₁ := (θ.app .right).map.toAlgHom
      map := (θ.app .one).map.toAlgHom
      map_algebraMap₀ := fun y ↦ ((θ.app .left).map.map_algebraMap y).trans
        (congrArg _ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hl) y))
      map_algebraMap₁ := fun y ↦ ((θ.app .right).map.map_algebraMap y).trans
        (congrArg _ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hr) y))
      map_algebraMap := fun y ↦ ((θ.app .one).map.map_algebraMap y).trans
        (congrArg _ (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom ho) y))
      isEquivariant₀ := (θ.app .left).map.isEquivariant
      isEquivariant₁ := (θ.app .right).map.isEquivariant
      isEquivariant := (θ.app .one).map.isEquivariant
      comm₀ := congrArg (fun m ↦ (LocallyTrivialTorsor.Hom.map m).toAlgHom)
        (θ.naturality WalkingCospan.Hom.inl)
      comm₁ := congrArg (fun m ↦ (LocallyTrivialTorsor.Hom.map m).toAlgHom)
        (θ.naturality WalkingCospan.Hom.inr) }
  refine ⟨⟨χ, φ⟩, rfl, fun z ↦ ?_⟩
  rcases z with _ | (_ | _)
  · exact LocallyTrivialTorsor.Hom.ext ho.symm rfl
  · exact LocallyTrivialTorsor.Hom.ext hl.symm rfl
  · exact LocallyTrivialTorsor.Hom.ext hr.symm rfl

/-- **Maps of torsors along the diagram come from maps of families.** -/
theorem exists_map_bundleTorsors {a b : ChartFamily H P.C} (χ : a.base ⟶ b.base)
    (θ : bundleDiagramTorsors P a ⟶ bundleDiagramTorsors P b)
    (hθ : ∀ v, (θ.app v).base = (tensor (CommAlgCat.{u} k)).map
      ((χ, 𝟙 ((P.bundleDiagram ⋙ ReductionPoint.forget X).obj v)) :
        (a.base, _) ⟶ (b.base, _))) :
    ∃ f : a ⟶ b, f.base = χ ∧ (Functor.curry.obj (bundleTorsors H P)).map f = θ := by
  let e := Functor.curry.mapIso (spanBundleIso H P)
  let θ' : (Functor.curry.obj (Functor.uncurry.obj (spanTorsors H P.C))).obj a ⟶
      (Functor.curry.obj (Functor.uncurry.obj (spanTorsors H P.C))).obj b :=
    (e.app a).hom ≫ Functor.whiskerLeft spanVertices θ ≫ (e.app b).inv
  have hbase : ∀ z, (θ'.app z).base ≫ (spanAlgebras (H := H) P).inv.app (b, z) =
      (spanAlgebras (H := H) P).inv.app (a, z) ≫ (θ.app (spanVertices.obj z)).base := by
    intro z
    have h : θ'.app z ≫ (spanBundleIso H P).hom.app (b, z) =
        (spanBundleIso H P).hom.app (a, z) ≫ θ.app (spanVertices.obj z) := by
      change ((spanBundleIso H P).hom.app (a, z) ≫ θ.app (spanVertices.obj z) ≫
        (spanBundleIso H P).inv.app (b, z)) ≫ (spanBundleIso H P).hom.app (b, z) = _
      simp
    rw [← spanBundleIso_base, ← spanBundleIso_base]
    exact congrArg LocallyTrivialTorsor.Hom.base h
  let l := θ'.app .left
  let r := θ'.app .right
  let o := θ'.app .one
  have hl : l.base = CommAlgCat.ofHom (Algebra.TensorProduct.map χ.hom (AlgHom.id k P.C.A₀)) := by
    have h := hbase .left
    rw [hθ] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  have hr : r.base = CommAlgCat.ofHom (Algebra.TensorProduct.map χ.hom (AlgHom.id k P.C.A₁)) := by
    have h := hbase .right
    rw [hθ] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  have ho : o.base = CommAlgCat.ofHom (Algebra.TensorProduct.map χ.hom (AlgHom.id k P.C.A)) := by
    have h := hbase .one
    rw [hθ] at h
    exact (Category.comp_id _).symm.trans (h.trans (Category.id_comp _))
  obtain ⟨f, hf, hfθ⟩ := exists_map_spanTorsors P χ
    { app := θ'.app
      naturality := fun _ _ g ↦ by simpa using θ'.naturality g } hl hr ho
  subst hf
  refine ⟨f, rfl, LocallyTrivialTorsor.natTrans_ext_of_counit spanCounit (fun v ↦ ?_) fun z ↦ ?_⟩
  · rw [hθ]
    exact congrArg (tensor (CommAlgCat.{u} k)).map
      (Prod.ext rfl ((P.bundleDiagram ⋙ ReductionPoint.forget X).map_id v))
  have key : ((Functor.curry.obj (Functor.uncurry.obj (spanTorsors H P.C))).map f).app z =
      θ'.app z := by
    exact ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ z)).trans
      (Category.comp_id _)).trans (hfθ z)
  have n := congr_app (e.hom.naturality f) z
  have t : θ'.app z ≫ (spanBundleIso H P).hom.app (b, z) =
      (spanBundleIso H P).hom.app (a, z) ≫ θ.app (spanVertices.obj z) := by
    change ((spanBundleIso H P).hom.app (a, z) ≫ θ.app (spanVertices.obj z) ≫
      (spanBundleIso H P).inv.app (b, z)) ≫ (spanBundleIso H P).hom.app (b, z) = _
    simp
  refine (cancel_epi ((spanBundleIso H P).hom.app (a, z))).1 ?_
  rw [← t, ← key]
  refine Eq.trans ?_ n.symm
  refine congrArg ((spanBundleIso H P).hom.app (a, z) ≫ ·) (congrArg (bundleTorsors H P).map ?_)
  exact Prod.ext rfl (spanVertices.map_id z).symm

/-- A diagram of torsors over the tensor products is that of a family. -/
theorem exists_bundleTorsors_iso (B : CommAlgCat.{u} k)
    (S : IsBundleVertex.{u}.FullSubcategory ⥤ LocallyTrivialTorsor k H)
    (hS : S ⋙ LocallyTrivialTorsor.forget k H =
      valuesAt (P.bundleDiagram ⋙ ReductionPoint.forget X) B) :
    ∃ (T : TwoChartTorsor H P.C B) (η : bundleDiagramTorsors P ⟨B, T⟩ ≅ S),
      ∀ v, (η.hom.app v).base = eqToHom (Functor.congr_obj hS v).symm := by
  let S' := LocallyTrivialTorsor.pushDiagram S (eqToHom hS)
  let left := spanVertices.{u}.obj .left
  let right := spanVertices.{u}.obj .right
  let one := spanVertices.{u}.obj .one
  let T : TwoChartTorsor H P.C B :=
    { P₀ := (S'.obj left).torsor
      P₁ := (S'.obj right).torsor
      P := (S'.obj one).torsor
      ι₀ :=
        ⟨(S'.map (spanVertices.map WalkingCospan.Hom.inl)).map.toAlgHom,
          (S'.map (spanVertices.map WalkingCospan.Hom.inl)).map.isEquivariant,
          (S'.map (spanVertices.map WalkingCospan.Hom.inl)).map.map_algebraMap⟩
      ι₁ :=
        ⟨(S'.map (spanVertices.map WalkingCospan.Hom.inr)).map.toAlgHom,
          (S'.map (spanVertices.map WalkingCospan.Hom.inr)).map.isEquivariant,
          (S'.map (spanVertices.map WalkingCospan.Hom.inr)).map.map_algebraMap⟩ }
  let a : ChartFamily H P.C := ⟨B, T⟩
  let G := bundleDiagramTorsors P a
  let τ : (Functor.curry.obj (Functor.uncurry.obj (spanTorsors H P.C))).obj a ⟶
      spanVertices ⋙ S' :=
    { app := fun
        | .left => 𝟙 (S'.obj left)
        | .right => 𝟙 (S'.obj right)
        | .one => 𝟙 (S'.obj one)
      naturality := by
        rintro z z' (_ | (_ | _))
        · simp
        all_goals
          refine LocallyTrivialTorsor.Hom.ext ?_ ?_
          · exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)
          · exact AlgHom.ext fun _ ↦ rfl }
  let θ₀ : spanVertices ⋙ G ⟶ spanVertices ⋙ S' :=
    ((Functor.curry.mapIso (spanBundleIso H P)).app a).inv ≫ τ
  have hθ₀ : ∀ z, (θ₀.app z).base = 𝟙 _ := by
    intro z
    have h := congrArg LocallyTrivialTorsor.Hom.base
      ((spanBundleIso H P).hom_inv_id_app (a, z))
    have hb : ((spanBundleIso H P).hom.app (a, z)).base ≫
        ((spanBundleIso H P).inv.app (a, z)).base = 𝟙 _ := h
    rw [spanBundleIso_base] at hb
    change ((spanBundleIso H P).inv.app (a, z)).base ≫ (τ.app z).base = _
    rcases z with _ | (_ | _) <;>
      exact (Category.comp_id _).trans ((Category.id_comp _).symm.trans hb)
  obtain ⟨θ, hθ, -⟩ := LocallyTrivialTorsor.exists_natTrans_of_counit (G := G) (G' := S')
    spanCounit spanUnit spanVertices_map_spanUnit
    (𝟙 (valuesAt (P.bundleDiagram ⋙ ReductionPoint.forget X) B)) θ₀ hθ₀
  have : ∀ v, IsIso (θ.app v) := fun v ↦ by
    have : IsIso (θ.app v).base := by
      rw [hθ v]
      exact inferInstanceAs (IsIso (𝟙 _))
    exact LocallyTrivialTorsor.isIso_of_isIso_base _
  have : ∀ v, IsIso ((LocallyTrivialTorsor.toPushDiagram S (eqToHom hS)).app v) := fun v ↦ by
    have : IsIso ((LocallyTrivialTorsor.toPushDiagram S (eqToHom hS)).app v).base := by
      change IsIso ((eqToHom hS).app v)
      infer_instance
    exact LocallyTrivialTorsor.isIso_of_isIso_base _
  have := NatIso.isIso_of_isIso_app θ
  have := NatIso.isIso_of_isIso_app (LocallyTrivialTorsor.toPushDiagram S (eqToHom hS))
  refine ⟨T, asIso θ ≪≫ (asIso (LocallyTrivialTorsor.toPushDiagram S (eqToHom hS))).symm,
    fun v ↦ ?_⟩
  let u := LocallyTrivialTorsor.toPushDiagram S (eqToHom hS)
  have h : ((asIso u).inv.app v).base ≫ (eqToHom hS).app v = 𝟙 _ :=
    congrArg LocallyTrivialTorsor.Hom.base ((asIso u).inv_hom_id_app v)
  rw [eqToHom_app] at h
  change (θ.app v).base ≫ ((asIso u).inv.app v).base = _
  rw [hθ v]
  refine (Category.id_comp _).trans ?_
  exact ((comp_eqToHom_iff _ _ _).1 h).trans (Category.id_comp _)

open TorsorValues in
/-- **Families on two charts are the sections of torsors along the diagram of bundles.** -/
theorem isEquivalence_curried_bundleTorsors (R : CommAlgCat.{u} k) :
    (curried (torsorsAt_forget (ChartFamily.algebra H P.C)
      (P.bundleDiagram ⋙ ReductionPoint.forget X) (bundleTorsors_forget (H := H) P) R
      (Functor.Fiber.fiberInclusion (p := ChartFamily.algebra H P.C) (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const)).IsEquivalence := by
  refine TorsorValues.isEquivalence_curried _ (fun {c c'} g g' h ↦ ?_) (fun {c c'} θ hθ ↦ ?_)
    fun S hS ↦ ?_
  · refine Functor.Fiber.hom_ext (ext_of_bundleTorsors P ?_
      (NatTrans.ext (funext fun v ↦ h v)))
    have e : ∀ g : c ⟶ c', (g.1).base = eqToHom (c.2.trans c'.2.symm) := fun g ↦ by
      have := g.2
      exact (IsHomLift.fac' (ChartFamily.algebra H P.C) (𝟙 R) g.1).trans (by simp)
    exact (e g).trans (e g').symm
  · have hid : ∀ (c : (ChartFamily.algebra H P.C).Fiber R) {v w} (f : v ⟶ w),
        ((slices (torsorsAt Functor.Fiber.fiberInclusion (bundleTorsors H P))).obj c).map f =
          (bundleDiagramTorsors P c.1).map f := fun _ _ _ _ ↦ rfl
    let θ' : bundleDiagramTorsors P c.1 ⟶ bundleDiagramTorsors P c'.1 :=
      { app := θ.app
        naturality := fun v w f ↦ θ.naturality f }
    obtain ⟨f, hf, hfθ⟩ := exists_map_bundleTorsors P (eqToHom (c.2.trans c'.2.symm)) θ'
      fun v ↦ ((hθ v).trans (eqToHom_tensor_right (c.2.trans c'.2.symm) _ _)).trans rfl
    have hlift : Functor.IsHomLift (ChartFamily.algebra H P.C) (𝟙 R) f := by
      refine IsHomLift.of_fac' _ _ _ c.2 c'.2 ?_
      exact hf.trans (by simp; rfl)
    exact ⟨⟨f, hlift⟩, NatTrans.ext (funext fun v ↦ congr_app hfθ v)⟩
  · obtain ⟨T, η, hη⟩ := exists_bundleTorsors_iso P R S hS
    refine ⟨Functor.Fiber.mk (p := ChartFamily.algebra H P.C) (a := ⟨R, T⟩) rfl,
      NatIso.ofComponents (fun v ↦ η.app v) (fun f ↦ η.hom.naturality f), fun v ↦ hη v⟩

end LanglandsSpectral.PoleChart

end
