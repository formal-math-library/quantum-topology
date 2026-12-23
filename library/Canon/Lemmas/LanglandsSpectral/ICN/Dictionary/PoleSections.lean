import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.BundleSections
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ConnectionDiagrams

/-!
# Families with connections are the sections of torsors along the diagrams

Along vertices that contain those of the diagram of bundles and on which connections are
determined, the families on two charts with connections over an algebra are the sections of
torsors along the tensor products of the algebra with the diagram.  This gives the families with
connections with poles and those with polar parts.

## Main definitions

* `LanglandsSpectral.PoleChart.bundlePart`: the inclusion of the bundle vertices.

## Main results

* `LanglandsSpectral.PoleChart.exists_connectionTorsors_bundleIso`: the torsors on the bundle
  vertices are those of the family.
* `LanglandsSpectral.PoleChart.isEquivalence_curried_connectionTorsors`,
  `isEquivalence_curried_polarTorsors`: the equivalences.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
open LanglandsSpectral.LocallyTrivialTorsor (pushLift pushHom hom_ext_of_comp)
open LanglandsStatement (eqToHom_tensor_right)

namespace LanglandsSpectral.PoleChart

/-- Every unprimed vertex is reached from its chart. -/
theorem nonempty_chart_hom {v : PoleVertex.{u}} (hv : isPrimed v = false) :
    Nonempty ((spanVertices.obj (vertexChart v)).obj ⟶ v) := by
  cases v <;> first
    | (cases hv; done)
    | exact ⟨PoleArrow.id _⟩
    | exact ⟨PoleArrow.chart₀_dual₀⟩
    | exact ⟨PoleArrow.chart₁_dual₁⟩
    | exact ⟨PoleArrow.overlap_dual⟩
    | exact ⟨PoleArrow.chart₀_polar⟩

/-- A bundle vertex is unprimed. -/
theorem isPrimed_bundleVertex (v : IsBundleVertex.{u}.FullSubcategory) :
    isPrimed v.obj = false := by
  obtain ⟨_, rfl | rfl | rfl | rfl⟩ := v <;> rfl

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X}

/-- On the bundle vertices the inclusions are those of the torsors of families. -/
theorem vertexValue_eq_chartValues (a : ChartFamily H P.C)
    (v : IsBundleVertex.{u}.FullSubcategory) :
    P.vertexValue a v.obj = (chartValues H P).app (a, v) := by
  have key : ∀ g : spanVertices.obj (toSpan.obj v) ⟶ v, (chartValues H P).app (a, v) =
      (spanAlgebras (H := H) P).inv.app (a, toSpan.obj v) ≫
        (tensor (CommAlgCat.{u} k)).map
          ((𝟙 a.base, (P.bundleDiagram ⋙ ReductionPoint.forget X).map g) :
            (a.base, _) ⟶ (a.base, _)) := fun g ↦ by
    rw [show g = spanCounit.app v from InducedCategory.hom_ext (Subsingleton.elim _ _)]
    rfl
  obtain ⟨g⟩ := nonempty_spanVertices_hom v
  rw [key g]
  obtain ⟨_, rfl | rfl | rfl | rfl⟩ := v <;>
    obtain ⟨g⟩ := g <;> change PoleArrow _ _ at g <;> cases g <;>
      exact CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)

/-- The map of the torsor of a chart to the torsor of the family at a bundle vertex. -/
def toBundle (a : ChartFamily H P.C) (v : IsBundleVertex.{u}.FullSubcategory) :
    (vertexTorsors H P).obj (a, v.obj) ⟶ (bundleTorsors H P).obj (a, v) :=
  (LocallyTrivialTorsor.toPushDiagram (chartTorsors H P) (chartValues H P)).app (a, v)

/-- It is natural. -/
theorem toBundle_naturality {a b : ChartFamily H P.C} (φ : a ⟶ b)
    {v w : IsBundleVertex.{u}.FullSubcategory} (g : v ⟶ w) :
    toBundle a v ≫ (bundleTorsors H P).map ((φ, g) : (a, v) ⟶ (b, w)) =
      chartArrow IsBundleVertex.{u}.ι φ g ≫ toBundle b w := by
  refine ((LocallyTrivialTorsor.toPushDiagram (chartTorsors H P) (chartValues H P)).naturality
    ((φ, g) : (a, v) ⟶ (b, w))).symm.trans (congrArg (· ≫ toBundle b w) ?_)
  exact congrArg (fun m ↦ (Functor.uncurry.obj (spanTorsors H P.C)).map
    ((φ, m) : (a, toSpan.obj v) ⟶ (b, toSpan.obj w))) (Subsingleton.elim _ _)

/-- **The torsors at the bundle vertices are those of the family.** -/
theorem exists_connectionTorsors_bundleIso :
    ∃ θ : connectionTorsors H P IsBundleVertex.{u}.ι ≅
        (ConnectionFamily.forget H P _).prod (𝟭 _) ⋙ bundleTorsors H P,
      (∀ z, (θ.hom.app z).base = 𝟙 ((connectionAlgebras H P IsBundleVertex.{u}.ι).obj z)) ∧
        ∀ x v, toDiagram x v ≫ θ.hom.app (x, v) = toBundle x.family v := by
  obtain ⟨θ, hθ, hθu⟩ := LocallyTrivialTorsor.LegSystem.exists_natIso
    (hid := connectionLegs_id (P := P) (H := H) (ι := IsBundleVertex.{u}.ι))
    (hcomp := connectionLegs_comp)
    (S := (ConnectionFamily.forget H P _).prod (𝟭 _) ⋙ bundleTorsors H P)
    (Iso.refl (connectionAlgebras H P IsBundleVertex.{u}.ι))
    (fun z ↦ toBundle z.1.family z.2)
    (fun z ↦ (Category.comp_id _).trans (vertexValue_eq_chartValues z.1.family z.2)) (by
      rintro ⟨x, v⟩ ⟨y, w⟩ ⟨f, g⟩
      refine (toBundle_naturality f.map g).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (chartArrow IsBundleVertex.{u}.ι f.map g ≫ ·) ?_
      refine Eq.trans ?_ (congrArg (· ≫ pushLift _ _ _) (show
        pushHom ((vertexTorsors H P).obj (y.family, w.obj)) (P.vertexValue y.family w.obj) =
          vertexLeg y w (isPrimed v.obj) by rw [isPrimed_bundleVertex v]; rfl))
      exact (LocallyTrivialTorsor.pushHom_pushLift _ _ _).symm)
  exact ⟨θ, hθ, fun x v ↦ hθu (x, v)⟩

section

variable {J J' : Type (u + 1)} [Category.{u} J] [Category.{u} J'] {ι : J ⥤ PoleVertex.{u}}

/-- A map of the diagrams of two families with connection, restricted. -/
def restrictDiagramMap (G : J' ⥤ J) {x y : ConnectionFamily H P ι}
    (θ : connectionDiagram x ⟶ connectionDiagram y) :
    connectionDiagram ((ConnectionFamily.restrict H P ι G).obj x) ⟶
      connectionDiagram ((ConnectionFamily.restrict H P ι G).obj y) :=
  Functor.whiskerLeft G θ

end

variable {W : ObjectProperty PoleVertex.{u}} (hW : IsBundleVertex.{u} ≤ W)

/-- The inclusion of the bundle vertices. -/
abbrev bundlePart : IsBundleVertex.{u}.FullSubcategory ⥤ W.FullSubcategory :=
  ObjectProperty.ιOfLE hW

/-- Forgetting the connection away from the bundle vertices. -/
def bundleFamily : ConnectionFamily H P W.ι ⥤ ConnectionFamily H P IsBundleVertex.{u}.ι :=
  ConnectionFamily.restrict H P W.ι (bundlePart hW)

include hW in
/-- Maps of families with connections are determined by their torsors. -/
theorem ext_of_connectionTorsors {x y : ConnectionFamily H P W.ι} {f g : x ⟶ y}
    (hb : f.map.base = g.map.base)
    (h : (Functor.curry.obj (connectionTorsors H P W.ι)).map f =
      (Functor.curry.obj (connectionTorsors H P W.ι)).map g) : f = g := by
  obtain ⟨θ, -, -⟩ := exists_connectionTorsors_bundleIso (H := H) (P := P)
  refine ConnectionFamily.hom_ext (ext_of_bundleTorsors P hb (NatTrans.ext (funext fun v ↦ ?_)))
  let R := bundleFamily (H := H) (P := P) hW
  have n := fun f : x ⟶ y ↦ θ.hom.naturality ((R.map f, 𝟙 v) : (R.obj x, v) ⟶ (R.obj y, v))
  have e : (connectionTorsors H P IsBundleVertex.{u}.ι).map
      ((R.map f, 𝟙 v) : (R.obj x, v) ⟶ (R.obj y, v)) =
      (connectionTorsors H P IsBundleVertex.{u}.ι).map
        ((R.map g, 𝟙 v) : (R.obj x, v) ⟶ (R.obj y, v)) :=
    congr_app h ((bundlePart hW).obj v)
  exact (cancel_epi (θ.hom.app (R.obj x, v))).1 ((n f).symm.trans
    ((congrArg (· ≫ θ.hom.app (R.obj y, v)) e).trans (n g)))

include hW in
/-- **Maps of torsors along the vertices come from maps of families with connections.** -/
theorem exists_map_connectionTorsors_of_le (hι : IsCovered W.ι) {x y : ConnectionFamily H P W.ι}
    (χ : x.family.base ⟶ y.family.base) (θ : connectionDiagram x ⟶ connectionDiagram y)
    (hθ : ∀ j, (θ.app j).base = (tensor (CommAlgCat.{u} k)).map
      ((χ, 𝟙 ((W.ι ⋙ P.poleDiagram ⋙ ReductionPoint.forget X).obj j)) :
        (x.family.base, _) ⟶ (y.family.base, _))) :
    ∃ f : x ⟶ y, f.map.base = χ ∧ (Functor.curry.obj (connectionTorsors H P W.ι)).map f = θ := by
  obtain ⟨η, hη, hηu⟩ := exists_connectionTorsors_bundleIso (H := H) (P := P)
  let R := bundleFamily (H := H) (P := P) hW
  let ηx := (Functor.curry.mapIso η).app (R.obj x)
  let ηy := (Functor.curry.mapIso η).app (R.obj y)
  let θB : connectionDiagram (R.obj x) ⟶ connectionDiagram (R.obj y) :=
    restrictDiagramMap (bundlePart hW) θ
  let θ' : bundleDiagramTorsors P x.family ⟶ bundleDiagramTorsors P y.family :=
    ηx.inv ≫ θB ≫ ηy.hom
  have hηi : ∀ v, (ηx.inv.app v).base =
      𝟙 ((connectionAlgebras H P IsBundleVertex.{u}.ι).obj (R.obj x, v)) := fun v ↦ by
    have h := congrArg LocallyTrivialTorsor.Hom.base (η.inv_hom_id_app (R.obj x, v))
    exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (hη (R.obj x, v)).symm).trans h)
  obtain ⟨φ, hφ, hφθ⟩ := exists_map_bundleTorsors P χ θ' fun v ↦ by
    have e : (θB.app v).base = _ := hθ ((bundlePart hW).obj v)
    change (ηx.inv.app v).base ≫ (θB.app v).base ≫ (ηy.hom.app v).base = _
    refine (congrArg₂ (fun m n ↦ m ≫ (θB.app v).base ≫ n) (hηi v)
      (hη (R.obj y, v))).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).trans e
  have hb : ∀ j, (θ.app j).base = (vertexAlgebras H P).map
      ((φ, W.ι.map (𝟙 j)) : (x.family, W.ι.obj j) ⟶ (y.family, W.ι.obj j)) := fun j ↦ by
    rw [hθ]
    exact congrArg (tensor (CommAlgCat.{u} k)).map (Prod.ext hφ.symm
      ((P.poleDiagram ⋙ ReductionPoint.forget X).map_id _).symm)
  have hbundle : ∀ v, toDiagram x ((bundlePart hW).obj v) ≫ θ.app ((bundlePart hW).obj v) =
      chartArrow W.ι φ (𝟙 ((bundlePart hW).obj v)) ≫ toDiagram y ((bundlePart hW).obj v) :=
    fun v ↦ by
    have e : toBundle x.family v ≫ θ'.app v = chartArrow IsBundleVertex.{u}.ι φ (𝟙 v) ≫
        toBundle y.family v := by
      rw [← hφθ]
      exact toBundle_naturality φ (𝟙 v)
    refine (cancel_mono (ηy.hom.app v)).1 ?_
    change (toDiagram (R.obj x) v ≫ θB.app v) ≫ ηy.hom.app v = _
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ ((congrArg (chartArrow W.ι φ (𝟙 ((bundlePart hW).obj v)) ≫ ·)
      (hηu (R.obj y) v).symm).trans (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ e
    refine Eq.trans ?_ (congrArg (· ≫ θ'.app v) (hηu (R.obj x) v))
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    exact (Iso.hom_inv_id_app_assoc ηx v _).symm
  obtain ⟨f, hf, hfθ⟩ := exists_map_connectionTorsors (x := x) (y := y) hι φ θ hb fun j hj ↦ by
    obtain ⟨g₀⟩ := nonempty_chart_hom hj
    let v := spanVertices.obj (vertexChart (W.ι.obj j))
    let g : (bundlePart hW).obj v ⟶ j := ObjectProperty.homMk g₀
    have hc : vertexChart ((bundlePart hW).obj v).obj = vertexChart (W.ι.obj j) := by
      change vertexChart (spanVertices.obj (vertexChart j.obj)).obj = vertexChart j.obj
      rcases vertexChart j.obj with _ | (_ | _) <;> rfl
    have := isIso_chartArrow (P := P) (a := x.family) (ι := W.ι) g hc
    refine (cancel_epi (chartArrow W.ι (𝟙 x.family) g)).1 ?_
    have l := toDiagram_map (𝟙 x) g
    have r := toDiagram_map (𝟙 y) g
    rw [show isPrimed (W.ι.obj ((bundlePart hW).obj v)) = false from isPrimed_bundleVertex v]
      at l r
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ.app j) l.symm).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (θ.naturality g)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hbundle v)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) r).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact (chartArrow_comp φ (𝟙 _) _ g).trans ((by
      rw [Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id] :
      chartArrow W.ι (φ ≫ 𝟙 _) (𝟙 _ ≫ g) = chartArrow W.ι (𝟙 _ ≫ φ) (g ≫ 𝟙 j)).trans
        (chartArrow_comp (𝟙 _) φ g _).symm)
  exact ⟨f, hf ▸ hφ, hfθ⟩

/-- The map of algebras at a vertex of an isomorphism over a family. -/
abbrev appAt {S : W.FullSubcategory ⥤ LocallyTrivialTorsor k H} {a : ChartFamily H P.C}
    (e : W.ι ⋙ (Functor.curry.obj (vertexAlgebras H P)).obj a ≅
      S ⋙ LocallyTrivialTorsor.forget k H) (j : W.FullSubcategory) :
    (vertexAlgebras H P).obj (a, W.ι.obj j) ⟶ (S.obj j).base :=
  e.hom.app j

include hW in
/-- Maps on the bundle vertices extend to the first copies of all the vertices. -/
theorem exists_unprimed_legs {S : W.FullSubcategory ⥤ LocallyTrivialTorsor k H}
    {a : ChartFamily H P.C}
    (e : W.ι ⋙ (Functor.curry.obj (vertexAlgebras H P)).obj a ≅
      S ⋙ LocallyTrivialTorsor.forget k H)
    (ub : ∀ v : IsBundleVertex.{u}.FullSubcategory,
      (vertexTorsors H P).obj (a, W.ι.obj ((bundlePart hW).obj v)) ⟶ S.obj ((bundlePart hW).obj v))
    (hub : ∀ v, P.vertexValue a (W.ι.obj ((bundlePart hW).obj v)) ≫
      appAt e ((bundlePart hW).obj v) = (ub v).base)
    (hubn : ∀ {v w} (g : v ⟶ w), ub v ≫ S.map ((bundlePart hW).map g) =
      chartArrow W.ι (𝟙 a) ((bundlePart hW).map g) ≫ ub w) :
    ∃ u : ∀ j : W.FullSubcategory, isPrimed (W.ι.obj j) = false →
        ((vertexTorsors H P).obj (a, W.ι.obj j) ⟶ S.obj j),
      (∀ j hj, P.vertexValue a (W.ι.obj j) ≫ appAt e j = (u j hj).base) ∧
        ∀ {j j' : W.FullSubcategory} (g : j ⟶ j') hj hj',
          u j hj ≫ S.map g = chartArrow W.ι (𝟙 a) g ≫ u j' hj' := by
  have hv : ∀ j : W.FullSubcategory, isPrimed j.obj = false →
      Nonempty ((bundlePart hW).obj (spanVertices.obj (vertexChart j.obj)) ⟶ j) := fun j hj ↦
    ⟨ObjectProperty.homMk (nonempty_chart_hom hj).some⟩
  have hc : ∀ j : W.FullSubcategory,
      vertexChart ((bundlePart hW).obj (spanVertices.obj (vertexChart j.obj))).obj =
        vertexChart j.obj :=
    fun j ↦ by
    change vertexChart (spanVertices.obj (vertexChart j.obj)).obj = vertexChart j.obj
    rcases vertexChart j.obj with _ | (_ | _) <;> rfl
  let src := fun j hj ↦ (hv j hj).some
  let u : ∀ j : W.FullSubcategory, isPrimed (W.ι.obj j) = false →
      ((vertexTorsors H P).obj (a, W.ι.obj j) ⟶ S.obj j) := fun j hj ↦
    have := isIso_chartArrow (P := P) (a := a) (ι := W.ι) (src j hj) (hc j)
    CategoryTheory.inv (chartArrow W.ι (𝟙 a) (src j hj)) ≫ ub _ ≫ S.map (src j hj)
  have hu : ∀ j hj, chartArrow W.ι (𝟙 a) (src j hj) ≫ u j hj = ub _ ≫ S.map (src j hj) :=
    fun j hj ↦ by
    have := isIso_chartArrow (P := P) (a := a) (ι := W.ι) (src j hj) (hc j)
    exact IsIso.hom_inv_id_assoc _ _
  have hu' : ∀ j hj, P.vertexValue a (W.ι.obj j) ≫ e.hom.app j = (u j hj).base := fun j hj ↦ by
    have := isIso_chartArrow (P := P) (a := a) (ι := W.ι) (src j hj) (hc j)
    have : IsIso (chartArrow W.ι (𝟙 a) (src j hj)).base :=
      ((LocallyTrivialTorsor.forget k H).mapIso
        (asIso (chartArrow W.ι (𝟙 a) (src j hj)))).isIso_hom
    refine (cancel_epi (chartArrow W.ι (𝟙 a) (src j hj)).base).1
      (Eq.trans ?_ (congrArg LocallyTrivialTorsor.Hom.base (hu j hj)).symm)
    change _ = (ub _).base ≫ (S.map (src j hj)).base
    refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ appAt e j)
      (P.vertexValue_naturality (𝟙 a) (W.ι.map (src j hj))
        (isPrimed_bundleVertex _)).symm).trans (Category.assoc _ _ _))).trans ?_
    refine (congrArg (_ ≫ ·) (e.hom.naturality (src j hj))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hub _))
  have hnat : ∀ {j j' : W.FullSubcategory} (g : j ⟶ j') hj hj',
      u j hj ≫ S.map g = chartArrow W.ι (𝟙 a) g ≫ u j' hj' := fun {j j'} g hj hj' ↦ by
    have := isIso_chartArrow (P := P) (a := a) (ι := W.ι) (src j hj) (hc j)
    refine (cancel_epi (chartArrow W.ι (𝟙 a) (src j hj))).1 ?_
    let g' := spanVertices.map (vertexSpan.map g.hom)
    have hg : (src j hj) ≫ g = (bundlePart hW).map g' ≫ (src j' hj') :=
      InducedCategory.hom_ext (Subsingleton.elim _ _)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.map g) (hu j hj)).trans ?_)
    rw [Category.assoc, ← S.map_comp, hg]
    refine ((congrArg (ub _ ≫ ·) (S.map_comp ((bundlePart hW).map g') (src j' hj'))).trans
      (Category.assoc _ _ _).symm).trans ?_
    refine ((congrArg (· ≫ S.map (src j' hj')) (hubn g')).trans (Category.assoc _ _ _)).trans ?_
    refine (congrArg (chartArrow W.ι (𝟙 a) ((bundlePart hW).map g') ≫ ·) (hu j' hj').symm).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ u j' hj') ?_)).trans
      (Category.assoc _ _ _)
    exact (chartArrow_comp (ι := W.ι) (𝟙 a) (𝟙 a) ((bundlePart hW).map g') (src j' hj')).trans
      ((congrArg (chartArrow W.ι _) hg.symm).trans
        (chartArrow_comp (ι := W.ι) (𝟙 a) (𝟙 a) (src j hj) g).symm)
  exact ⟨u, hu', hnat⟩

include hW in
/-- **A diagram of torsors over the tensor products is that of a family with connection.** -/
theorem exists_connectionTorsors_iso_of_le (hι : IsCovered W.ι) (R : CommAlgCat.{u} k)
    (S : W.FullSubcategory ⥤ LocallyTrivialTorsor k H)
    (hS : S ⋙ LocallyTrivialTorsor.forget k H =
      valuesAt (W.ι ⋙ P.poleDiagram ⋙ ReductionPoint.forget X) R) :
    ∃ (x : ConnectionFamily H P W.ι) (_ : x.family.base = R) (η : connectionDiagram x ≅ S),
      ∀ j, ∃ h, (η.hom.app j).base = eqToHom h := by
  let B := bundlePart hW
  obtain ⟨T, η, hη⟩ := exists_bundleTorsors_iso P R (B ⋙ S)
    (congrArg (B ⋙ ·) hS)
  let a : ChartFamily H P.C := ⟨R, T⟩
  have hS' : W.ι ⋙ (Functor.curry.obj (vertexAlgebras H P)).obj a =
      S ⋙ LocallyTrivialTorsor.forget k H := hS.symm
  let e := eqToIso hS'
  have he : ∀ j, e.hom.app j = eqToHom (Functor.congr_obj hS j).symm := fun j ↦
    eqToHom_app hS' j
  let ub : ∀ v : IsBundleVertex.{u}.FullSubcategory,
      (vertexTorsors H P).obj (a, W.ι.obj (B.obj v)) ⟶ S.obj (B.obj v) :=
    fun v ↦ toBundle a v ≫ η.hom.app v
  have hub : ∀ v, P.vertexValue a (W.ι.obj (B.obj v)) ≫ appAt e (B.obj v) = (ub v).base :=
    fun v ↦ (congrArg₂ (· ≫ ·) (vertexValue_eq_chartValues a v) (he (B.obj v))).trans
      (congrArg ((chartValues H P).app (a, v) ≫ ·) (hη v).symm)
  have hubn : ∀ {v w} (g : v ⟶ w), ub v ≫ S.map (B.map g) =
      chartArrow W.ι (𝟙 a) (B.map g) ≫ ub w := fun {v w} g ↦ by
    refine (Category.assoc _ _ _).trans ((congrArg (toBundle a v ≫ ·)
      (η.hom.naturality g).symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ η.hom.app w) ?_).trans
      (Category.assoc _ _ _))
    exact toBundle_naturality (𝟙 a) g
  obtain ⟨u, hu', hnat⟩ := exists_unprimed_legs hW e ub hub hubn
  obtain ⟨A, θ, hθ, -⟩ := exists_connectionTorsors_iso e hι u hu' hnat
  exact ⟨⟨a, A⟩, rfl, θ, fun j ↦ ⟨_, (hθ j).trans (he j)⟩⟩

include hW in
open TorsorValues in
/-- **Families with connections over an algebra are the sections of torsors along the vertices.** -/
theorem isEquivalence_curried_connectionTorsors (hι : IsCovered W.ι) (R : CommAlgCat.{u} k) :
    (curried (torsorsAt_forget (ConnectionFamily.forget H P W.ι ⋙ ChartFamily.algebra H P.C)
      (W.ι ⋙ P.poleDiagram ⋙ ReductionPoint.forget X) (connectionTorsors_forget (P := P)) R
      (Functor.Fiber.fiberInclusion
        (p := ConnectionFamily.forget H P W.ι ⋙ ChartFamily.algebra H P.C) (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const)).IsEquivalence := by
  refine TorsorValues.isEquivalence_curried _ (fun {c c'} g g' h ↦ ?_) (fun {c c'} θ hθ ↦ ?_)
    fun S hS ↦ ?_
  · refine Functor.Fiber.hom_ext (ext_of_connectionTorsors hW ?_
      (NatTrans.ext (funext fun v ↦ h v)))
    have e : ∀ g : c ⟶ c', (g.1).map.base = eqToHom (c.2.trans c'.2.symm) := fun g ↦ by
      have := g.2
      exact (IsHomLift.fac' (ConnectionFamily.forget H P W.ι ⋙ ChartFamily.algebra H P.C)
        (𝟙 R) g.1).trans (by simp)
    exact (e g).trans (e g').symm
  · let θ' : connectionDiagram c.1 ⟶ connectionDiagram c'.1 :=
      { app := θ.app
        naturality := fun v w f ↦ θ.naturality f }
    obtain ⟨f, hf, hfθ⟩ := exists_map_connectionTorsors_of_le hW hι
      (eqToHom (c.2.trans c'.2.symm)) θ'
      fun v ↦ ((hθ v).trans (eqToHom_tensor_right (c.2.trans c'.2.symm) _ _)).trans rfl
    have hlift : Functor.IsHomLift (ConnectionFamily.forget H P W.ι ⋙ ChartFamily.algebra H P.C)
        (𝟙 R) f := by
      refine IsHomLift.of_fac' _ _ _ c.2 c'.2 ?_
      exact hf.trans (by simp; rfl)
    exact ⟨⟨f, hlift⟩, NatTrans.ext (funext fun v ↦ congr_app hfθ v)⟩
  · obtain ⟨x, hx, η, hη⟩ := exists_connectionTorsors_iso_of_le hW hι R S hS
    refine ⟨Functor.Fiber.mk (p := ConnectionFamily.forget H P W.ι ⋙ ChartFamily.algebra H P.C)
      (a := x) hx, NatIso.ofComponents (fun v ↦ η.app v) (fun f ↦ η.hom.naturality f),
      fun v ↦ (hη v).choose_spec⟩

/-- The polar vertices are covered. -/
theorem isCovered_polar : IsCovered IsPolarVertex.{u}.ι where
  exists_target := by
    rintro ⟨v, rfl | rfl | rfl | rfl | rfl⟩ hq <;> try (cases hq; done)
    refine ⟨⟨.polar, by simp [IsPolarVertex]⟩, ObjectProperty.homMk PoleArrow.chart₀'_polar,
      id, rfl, ?_⟩
    rintro ⟨w, rfl | rfl | rfl | rfl | rfl⟩ ht _ <;> first
      | exact absurd trivial ht
      | exact ⟨ObjectProperty.homMk (PoleArrow.id _)⟩
  exists_source := by
    rintro ⟨v, rfl | rfl | rfl | rfl | rfl⟩ ht <;> try exact absurd trivial ht
    refine ⟨⟨.chart₀', by simp [IsPolarVertex]⟩, ObjectProperty.homMk PoleArrow.chart₀'_polar,
      rfl, rfl, ?_⟩
    rintro ⟨w, rfl | rfl | rfl | rfl | rfl⟩ hq _ <;> first
      | (cases hq; done)
      | exact ⟨ObjectProperty.homMk (PoleArrow.id _)⟩

/-- The first dual numbers reached from a second copy of a chart. -/
def primedTarget : PoleVertex.{u} → PoleVertex.{u}
  | .chart₁' => .dual₁
  | .overlap' => .dual
  | _ => .dual₀

/-- The second copy of the chart that reaches a vertex last. -/
def primedSource : PoleVertex.{u} → PoleVertex.{u}
  | .dual₁ => .chart₁'
  | .dual => .overlap'
  | _ => .chart₀'

/-- All the vertices are covered. -/
theorem isCovered_top : IsCovered (⊤ : ObjectProperty PoleVertex.{u}).ι where
  exists_target := by
    rintro ⟨v, hv⟩ hq
    refine ⟨⟨primedTarget v, trivial⟩, ObjectProperty.homMk ?_, ?_, ?_, ?_⟩ <;>
      cases v <;> first
        | (cases hq; done)
        | exact PoleArrow.chart₀'_dual₀
        | exact PoleArrow.chart₁'_dual₁
        | exact PoleArrow.overlap'_dual
        | exact id
        | rfl
        | (rintro ⟨w, hw⟩ ht ⟨g⟩
           change PoleArrow _ w at g
           cases g <;> first
             | exact absurd trivial ht
             | exact ⟨ObjectProperty.homMk (PoleArrow.id _)⟩
             | exact ⟨ObjectProperty.homMk PoleArrow.dual₀_dual⟩
             | exact ⟨ObjectProperty.homMk PoleArrow.dual₀_polar⟩
             | exact ⟨ObjectProperty.homMk PoleArrow.dual₁_dual⟩)
  exists_source := by
    rintro ⟨v, hv⟩ ht
    refine ⟨⟨primedSource v, trivial⟩, ObjectProperty.homMk ?_, ?_, ?_, ?_⟩ <;>
      cases v <;> first
        | exact absurd trivial ht
        | exact PoleArrow.chart₀'_dual₀
        | exact PoleArrow.chart₁'_dual₁
        | exact PoleArrow.overlap'_dual
        | exact PoleArrow.chart₀'_polar
        | rfl
        | (rintro ⟨w, hw⟩ hq ⟨g⟩
           change PoleArrow w _ at g
           cases g <;> first
             | (cases hq; done)
             | exact ⟨ObjectProperty.homMk (PoleArrow.id _)⟩
             | exact ⟨ObjectProperty.homMk PoleArrow.chart₀'_overlap'⟩
             | exact ⟨ObjectProperty.homMk PoleArrow.chart₁'_overlap'⟩)

variable (P) in
open TorsorValues in
/-- **Families with polar parts are the sections of torsors along the diagram with a polar
part.** -/
theorem isEquivalence_curried_polarTorsors (R : CommAlgCat.{u} k) :
    (curried (torsorsAt_forget
      (ConnectionFamily.forget H P IsPolarVertex.{u}.ι ⋙ ChartFamily.algebra H P.C)
      (P.polarDiagram ⋙ ReductionPoint.forget X) (polarTorsors_forget H P) R
      (Functor.Fiber.fiberInclusion
        (p := ConnectionFamily.forget H P IsPolarVertex.{u}.ι ⋙ ChartFamily.algebra H P.C)
        (S := R))
      Functor.Fiber.fiberInclusion_comp_eq_const)).IsEquivalence :=
  isEquivalence_curried_connectionTorsors isBundleVertex_le isCovered_polar R

end LanglandsSpectral.PoleChart

end
