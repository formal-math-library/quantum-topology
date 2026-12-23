import Canon.Lemmas.DerivedGeometry.MappingPrestack.CoverModels
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.LanglandsSpectral.SL.KoszulTowerMaps
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConeSpaceTower
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.NilpotentParts
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SliceComparisons

/-!
# The Koszul tower is cofinal in the nilpotence sieve of one cycle

Let `f` be a cycle of degree zero of a semifree algebra `R` and `v : K ⟶ DGAlgebra k` a left
fibration with a strongly initial vertex over `R`. A map of the cone `R ⟶ R[eₙ]` of the Koszul
algebras of the powers of `f` to `K` over the algebras sends the stages into the sieve `D` of the
vertices at which `f` is nilpotent, and after base change to every slice of the algebras the map
of the tower to `D` is a weak homotopy equivalence.

## Main results

* `LanglandsSpectral.mem_of_sieveTower`: the stages lie in the sieve.
* `LanglandsSpectral.isWeakEquivalence_baseChange_sieveTower`: the equivalence on slices.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  SimplicialCategory CoherentNerve CoherentNerve.Collage InfinityCat DerivedGeometry
open CommDGAlgCat (zeroCycles zeroCyclesMap zeroBoundaries toZeroHomology)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] uliftCategory

variable {k : Type u} [CommRing k]

section edges

variable {B : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))

/-- A degenerate edge keeps every element. -/
theorem isNilpotent_edgeMap_degenerate {a b : B _⦋0⦌} (e : SSet.Edge a b)
    (h : e.edge = (SSet.Edge.id b).edge) (r : pointRing π (𝟙 _) a) :
    IsNilpotent ((edgeMap π e).hom r) ↔ IsNilpotent r := by
  obtain rfl : a = b := e.src_eq.symm.trans ((congrArg _ h).trans (SSet.Edge.id b).src_eq)
  obtain rfl := SSet.Edge.ext h
  have e₁ : edgeMap π (SSet.Edge.id a) = 𝟙 _ :=
    (congrArg nerve.homEquiv (SSet.Edge.map_id _ _)).trans (nerve.homEquiv_id _)
  rw [e₁]
  exact Iff.rfl

end edges

/-- The cone space of a tower that is isomorphic to one with a trivial fibration of its colimit
to `r`. -/
theorem isWeakEquivalence_coneMap_toPoint_of_iso {M : TowerShape.{u}ᵒᵖ ⥤ SSet.{u}}
    {G : ℕ ⥤ SSet.{u}} (e : values M ≅ G) {c r : Cocone G} (hc : IsColimit c)
    (hr : (MorphismProperty.monomorphisms SSet.{u}).rlp (hc.desc r))
    (α : M ⟶ toPoint.{u}.op ⋙ (Functor.const PointShape.{u}ᵒᵖ).obj r.pt)
    (hα : ∀ a, α.app a = e.hom.app (TowerShape.number a.unop) ≫
      r.ι.app (TowerShape.number a.unop)) :
    HigherCat.IsWeakEquivalence (coneMap toPoint α) := by
  let hc' : IsColimit ((Cocone.precompose e.hom).obj c) :=
    (IsColimit.precomposeHomEquiv e c).symm hc
  refine isWeakEquivalence_coneMap_toPoint (r := (Cocone.precompose e.hom).obj r) hc' ?_ α hα
  have h : hc'.desc ((Cocone.precompose e.hom).obj r) = hc.desc r :=
    hc'.hom_ext fun n => (hc'.fac _ n).trans
      (((Category.assoc _ _ _).trans (congrArg (e.hom.app n ≫ ·) (hc.fac _ n))).symm)
  exact h.symm ▸ hr

section base

variable {B S : SSet.{u}} {v : B ⟶ S} {s : S _⦋0⦌}

/-- The edge to `s` of a vertex of the base change to the slice over `s`. -/
def sliceEdge (z : (SSet.baseChange.complex (SSet.overVertex.forget s) v : SSet.{u}) _⦋0⦌) :
    SSet.Edge (v.app _ z.1.1) s :=
  SSet.Edge.mk z.1.2.1
    (Eq.trans (congrArg (fun φ => S.map φ z.1.2.1) (congrArg Quiver.Hom.op (by
      ext i : 3
      fin_cases i
      rfl : SimplexCategory.δ 1 = SSet.overVertex.initialFace ⦋0⦌))) z.2.symm)
    (Eq.trans (congrArg (fun φ => S.map φ z.1.2.1) (congrArg Quiver.Hom.op (by
      ext i : 3
      fin_cases i
      rfl : SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)))) z.1.2.2)

/-- Full simplicial subsets on vertices invariant along edges are unions of components. -/
theorem isComponentwise_fullSubcomplex {X : SSet.{u}} {Q : Set (X _⦋0⦌)}
    (hQ : ∀ E : X _⦋1⦌, X.δ 1 E ∈ Q ↔ X.δ 0 E ∈ Q) :
    (fullSubcomplex X Q).IsComponentwise := by
  intro d σ θ h w
  have hθ : X.map θ σ ∈ Q := (X.map_id_apply _ (X.map θ σ)) ▸ h (𝟙 _)
  obtain ⟨i, hi⟩ : ∃ i, θ = (SimplexCategory.const ⦋0⦌ d.unop i).op :=
    ⟨θ.unop.toOrderHom 0, Quiver.Hom.unop_inj (SimplexCategory.eq_const_of_zero θ.unop)⟩
  obtain ⟨j, hj⟩ : ∃ j, w = SimplexCategory.const ⦋0⦌ d.unop j :=
    ⟨w.toOrderHom 0, SimplexCategory.eq_const_of_zero w⟩
  subst hi hj
  have key : ∀ {a b : Fin (d.unop.len + 1)}, a ≤ b →
      (X.map (SimplexCategory.const ⦋0⦌ d.unop a).op σ ∈ Q ↔
        X.map (SimplexCategory.const ⦋0⦌ d.unop b).op σ ∈ Q) := fun {a b} hab => by
    have e := hQ (X.map (SimplexCategory.mkOfLe a b hab).op σ)
    simp only [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp] at e
    rwa [show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.mkOfLe a b hab =
        SimplexCategory.const ⦋0⦌ d.unop a by ext l : 3; fin_cases l; rfl,
      show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.mkOfLe a b hab =
        SimplexCategory.const ⦋0⦌ d.unop b by ext l : 3; fin_cases l; rfl] at e
  rcases le_total i j with hij | hij
  · exact (key hij).1 hθ
  · exact (key hij).2 hθ

/-- Base changes compose. -/
theorem baseChange_map_comp {A A' B W : SSet.{u}} (ω : W ⟶ S) {π : A ⟶ S} {π' : A' ⟶ S}
    {π'' : B ⟶ S} (i : A ⟶ A') (j : A' ⟶ B) (h : i ≫ π' = π) (h' : j ≫ π'' = π')
    (h'' : (i ≫ j) ≫ π'' = π) :
    SSet.baseChange.map ω i h ≫ SSet.baseChange.map ω j h' =
      SSet.baseChange.map ω (i ≫ j) h'' := by
  subst h h'
  ext d z
  all_goals rfl

/-- Being an equivalence after base change does not depend on the spelling of the base. -/
theorem isWeakEquivalence_baseChange_map_congr {A B W : SSet.{u}} {ω : W ⟶ S} {q : B ⟶ S}
    {π π' : A ⟶ S} {i : A ⟶ B} (h : i ≫ q = π) (h' : i ≫ q = π')
    (hi : HigherCat.IsWeakEquivalence (SSet.baseChange.map ω i h)) :
    HigherCat.IsWeakEquivalence (SSet.baseChange.map ω i h') := by
  subst h h'
  exact hi

end base

variable [Algebra ℚ k] (R : (semifreeAlgebras k).Obj) (f : zeroCycles R.1)
  {K : SSet.{u + 1}} (v : K ⟶ DGAlgebra k) (x : K _⦋0⦌)

/-- The vertices of the base change to the slice over `s` at which `f` is nilpotent. -/
def sliceNilpotent (s : (DGAlgebra k) _⦋0⦌) :
    Set ((SSet.baseChange.complex (SSet.overVertex.forget s) v : SSet.{u + 1}) _⦋0⦌) :=
  {z | ∀ (e : SSet.Edge x z.1.1) (e' : SSet.Edge (dgVertex R) (v.app _ z.1.1)),
    e'.edge = v.app _ e.edge → IsNilpotent ((edgeMap (dgAlgebraPiZero k) (sliceEdge z)).hom
      ((edgeMap (dgAlgebraPiZero k) e').hom (cycleClassAt R f)))}

variable {v x} in
/-- Membership of a vertex of the base change. -/
theorem mem_sliceNilpotent {s : (DGAlgebra k) _⦋0⦌}
    {z : (SSet.baseChange.complex (SSet.overVertex.forget s) v : SSet.{u + 1}) _⦋0⦌}
    (h : z ∈ sliceNilpotent R f v x s) (e : SSet.Edge x z.1.1)
    (e' : SSet.Edge (dgVertex R) (v.app _ z.1.1)) (he : e'.edge = v.app _ e.edge) :
    IsNilpotent ((edgeMap (dgAlgebraPiZero k) (sliceEdge z)).hom
      ((edgeMap (dgAlgebraPiZero k) e').hom (cycleClassAt R f))) :=
  h e e' he

variable {v x} (hx : IsStronglyInitial x) (hvx : v.app _ x = dgVertex R)

omit [Algebra ℚ k] in
include hx hvx in
/-- Every vertex is under the initial one by an edge, with an image under `R`. -/
theorem exists_edge_image (y : K _⦋0⦌) : ∃ (e : SSet.Edge x y)
    (e' : SSet.Edge (dgVertex R) (v.app _ y)), e'.edge = v.app _ e.edge := by
  obtain ⟨e⟩ := hx.nonempty_edge y
  exact ⟨e, (e.map v).ofEq hvx rfl, rfl⟩

include hx in
/-- The maps of algebras of edges out of the initial vertex are natural. -/
theorem edgeMap_image_comp {y z : K _⦋0⦌} (b : SSet.Edge y z) (e : SSet.Edge x y)
    (e₁ : SSet.Edge x z) (e' : SSet.Edge (dgVertex R) (v.app _ y))
    (e₁' : SSet.Edge (dgVertex R) (v.app _ z)) (he : e'.edge = v.app _ e.edge)
    (he₁ : e₁'.edge = v.app _ e₁.edge) :
    edgeMap (dgAlgebraPiZero k) e' ≫ edgeMap (dgAlgebraPiZero k) (b.map v) =
      edgeMap (dgAlgebraPiZero k) e₁' := by
  obtain ⟨t⟩ := hx.nonempty_compStruct e b e₁
  have t' : SSet.Edge.CompStruct e' (b.map v) e₁' := (t.map v).ofEq he.symm rfl he₁.symm
  exact nerve.homEquiv_comp (t'.map (𝟙 _ ≫ dgAlgebraPiZero k))

include hx hvx in
/-- Nilpotence is invariant along edges of the base change. -/
theorem isComponentwise_sliceNilpotent (s : (DGAlgebra k) _⦋0⦌) :
    (fullSubcomplex _ (sliceNilpotent R f v x s)).IsComponentwise := by
  refine isComponentwise_fullSubcomplex fun E => ?_
  let BC : SSet.{u + 1} := (SSet.baseChange.complex (SSet.overVertex.forget s) v : SSet.{u + 1})
  let b : SSet.Edge (BC.δ 1 E).1.1 (BC.δ 0 E).1.1 := SSet.Edge.mk E.1.1 rfl rfl
  let τ : (DGAlgebra k) _⦋2⦌ := E.1.2.1
  have hface : ∀ i : Fin 2,
      (DGAlgebra k).δ i.castSucc τ = (BC.δ i E).1.2.1 := fun i =>
    congrArg (fun φ => (DGAlgebra k).map φ τ) (congrArg Quiver.Hom.op (by
      ext l : 3
      fin_cases i <;> fin_cases l <;> rfl :
        SimplexCategory.δ i.castSucc = SSet.overVertex.extendLast (SimplexCategory.δ i)))
  have hb : (DGAlgebra k).δ 2 τ = v.app _ E.1.1 :=
    (congrArg (fun φ => (DGAlgebra k).map φ τ) (congrArg Quiver.Hom.op (by
      ext l : 3
      fin_cases l <;> rfl :
        SimplexCategory.δ 2 = SSet.overVertex.initialFace ⦋1⦌))).trans E.2.symm
  have t : SSet.Edge.CompStruct (b.map v) (sliceEdge (BC.δ 0 E)) (sliceEdge (BC.δ 1 E)) :=
    SSet.Edge.CompStruct.mk τ hb (hface 0) (hface 1)
  have ht : edgeMap (dgAlgebraPiZero k) (b.map v) ≫
      edgeMap (dgAlgebraPiZero k) (sliceEdge (BC.δ 0 E)) =
        edgeMap (dgAlgebraPiZero k) (sliceEdge (BC.δ 1 E)) :=
    nerve.homEquiv_comp (t.map (𝟙 _ ≫ dgAlgebraPiZero k))
  have key : ∀ (e : SSet.Edge x (BC.δ 1 E).1.1)
      (e' : SSet.Edge (dgVertex R) (v.app _ (BC.δ 1 E).1.1)), e'.edge = v.app _ e.edge →
      ∀ (e₁ : SSet.Edge x (BC.δ 0 E).1.1)
      (e₁' : SSet.Edge (dgVertex R) (v.app _ (BC.δ 0 E).1.1)), e₁'.edge = v.app _ e₁.edge →
      (edgeMap (dgAlgebraPiZero k) (sliceEdge (BC.δ 1 E))).hom
          ((edgeMap (dgAlgebraPiZero k) e').hom (cycleClassAt R f)) =
        (edgeMap (dgAlgebraPiZero k) (sliceEdge (BC.δ 0 E))).hom
          ((edgeMap (dgAlgebraPiZero k) e₁').hom (cycleClassAt R f)) := fun e e' he e₁ e₁' he₁ => by
    rw [← ht, ← edgeMap_image_comp R hx b e e₁ e' e₁' he he₁]
    rfl
  refine ⟨fun h e₁ e₁' he₁ => ?_, fun h e e' he => ?_⟩
  · obtain ⟨e, e', he⟩ := exists_edge_image R hx hvx (BC.δ 1 E).1.1
    rw [← key e e' he e₁ e₁' he₁]
    exact mem_sliceNilpotent R f (z := BC.δ 1 E) h e e' he
  · obtain ⟨e₁, e₁', he₁⟩ := exists_edge_image R hx hvx (BC.δ 0 E).1.1
    rw [key e e' he e₁ e₁' he₁]
    exact mem_sliceNilpotent R f (z := BC.δ 0 E) h e₁ e₁' he₁

omit [Algebra ℚ k] in
/-- The image of an element is nilpotent along an isomorphism exactly when the element is. -/
theorem isNilpotent_hom_iff {A B : CommAlgCat.{u} k} (F : A ⟶ B) [IsIso F] (a : A) :
    IsNilpotent (F.hom a) ↔ IsNilpotent a :=
  ⟨fun h => by
    have h' := h.map (inv F).hom
    rwa [show (inv F).hom (F.hom a) = a from
      congrArg (fun g : A ⟶ A => g.hom a) (IsIso.hom_inv_id F)] at h',
    fun h => h.map F.hom⟩

/-- The map of algebras of the edge of a morphism of semifree algebras. -/
theorem edgeMap_ofNerve {X Y : (semifreeAlgebras k).Obj} (φ : X ⟶ Y) :
    edgeMap (dgAlgebraPiZero k) ((nerve.edgeMk φ).map (ofNerve _) :
        SSet.Edge (dgVertex X) (dgVertex Y)) =
      eqToHom (pointRing_dgVertex X) ≫ (semifreeZeroHomology k).map φ ≫
        eqToHom (pointRing_dgVertex Y).symm := by
  have h : ((((nerve.edgeMk φ).map (ofNerve _) : SSet.Edge (dgVertex X) (dgVertex Y))).map
      (𝟙 (DGAlgebra k) ≫ dgAlgebraPiZero k)).edge =
        ComposableArrows.mk₁ ((semifreeZeroHomology k).map φ) :=
    (toNerveApp_ofOrderFunctor isConstantOnEdges_semifreeZeroHomology 1
      (ComposableArrows.mk₁ φ)).trans (nerveMap_app_mk₁ _ _)
  obtain ⟨_, _, h'⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 ((nerve.mk₁_homEquiv_apply _).trans
    ((ComposableArrows.mk₁_hom _).trans h))
  exact h'

/-- A morphism makes the cycle nilpotent on classes exactly when its vertex of the mapping space
lies in the components where it does. -/
theorem isNilpotent_edgeMap_iff_mem {X : (semifreeAlgebras k).Obj} (φ : R ⟶ X) :
    IsNilpotent ((edgeMap (dgAlgebraPiZero k) ((nerve.edgeMk φ).map (ofNerve _) :
        SSet.Edge (dgVertex R) (dgVertex X))).hom (cycleClassAt R f)) ↔
      homEquiv' R X φ ∈ (nilpotentMaps R.1 X.1 f).obj (op ⦋0⦌) := by
  let ψ : (sHom R X) _⦋0⦌ := homEquiv' R X φ
  have hφ : (semifreeZeroHomology k).map φ =
      CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap (ψ.1.app (op ⦋0⦌) (𝟙 _))) := by
    rw [← semifreeZeroHomology_map_vertex, Equiv.symm_apply_apply]
  have hE : (constantsClass R ≫ eqToHom (pointRing_dgVertex R).symm) ≫
      edgeMap (dgAlgebraPiZero k) ((nerve.edgeMk φ).map (ofNerve _) :
        SSet.Edge (dgVertex R) (dgVertex X)) =
      (constantsClass R ≫ (semifreeZeroHomology k).map φ) ≫
        eqToHom (pointRing_dgVertex X).symm := by
    rw [edgeMap_ofNerve, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Category.assoc]
  have hval : (edgeMap (dgAlgebraPiZero k) ((nerve.edgeMk φ).map (ofNerve _) :
      SSet.Edge (dgVertex R) (dgVertex X))).hom (cycleClassAt R f) =
        (eqToHom (pointRing_dgVertex X).symm).hom
          (ReducedPoints.mapsClass (S := X.1) ψ (𝟙 _) f) := by
    refine (congrArg (fun F => F.hom (toZeroHomology R.1 f)) hE).trans ?_
    refine congrArg (eqToHom (pointRing_dgVertex X).symm).hom ?_
    rw [hφ]
    change CommDGAlgCat.zeroHomologyMap (ψ.1.app (op ⦋0⦌) (𝟙 _))
      (CommDGAlgCat.zeroHomologyMap (constants R.1 (op ⦋0⦌)) (toZeroHomology R.1 f)) = _
    unfold ReducedPoints.mapsClass
    rw [(tensorForms X.1).map_id, Category.comp_id]
    rfl
  refine ((congrArg IsNilpotent hval).to_iff.trans (isNilpotent_hom_iff _ _)).trans ?_
  exact ⟨fun h θ => (ReducedPoints.mapsClass_eq (S := X.1) ψ θ (𝟙 _)) ▸ h, fun h => h _⟩

/-- The cycle is nilpotent in the homology of a stage. -/
theorem isNilpotent_zeroHomology_koszulBase (n : ℕᵒᵖ) :
    IsNilpotent (toZeroHomology (koszulObj R f n).1 (zeroCyclesMap (koszulBase R f n) f)) := by
  obtain ⟨n⟩ := n
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_pow]
  refine (Ideal.Quotient.eq_zero_iff_mem (I := zeroBoundaries _)).2
    ⟨CommDGAlgCat.oddGenerator (zeroCyclesMap
      ((CommDGAlgCat.koszulStage []).base.app (op n)) f ^ n),
      CommDGAlgCat.oddGenerator_mem _, ?_⟩
  refine (CommDGAlgCat.d_oddGenerator _).trans ?_
  exact congrArg (fun z => (CommDGAlgCat.toAdjoinOdd _).hom.toAlgHom z)
    (congrArg Subtype.val
      (map_pow (zeroCyclesMap ((CommDGAlgCat.koszulStage []).base.app (op n))) f n).symm)

variable {P : Set (K _⦋0⦌)} (hP : ∀ {y} (e : SSet.Edge x y)
  (e' : SSet.Edge (dgVertex R) (v.app _ y)), e'.edge = v.app _ e.edge →
    (y ∈ P ↔ IsNilpotent ((edgeMap (dgAlgebraPiZero k) e').hom (cycleClassAt R f))))

include hx hvx hP in
/-- The sieve is closed under targets of edges. -/
theorem mem_of_edge {y z : K _⦋0⦌} (b : SSet.Edge y z) (hy : y ∈ P) : z ∈ P := by
  obtain ⟨e, e', he⟩ := exists_edge_image R hx hvx y
  obtain ⟨e₁, e₁', he₁⟩ := exists_edge_image R hx hvx z
  rw [hP e₁ e₁' he₁, ← edgeMap_image_comp R hx b e e₁ e' e₁' he he₁]
  exact ((hP e e' he).1 hy).map (edgeMap (dgAlgebraPiZero k) (b.map v)).hom

include hP in
/-- The base change of the sieve lies in the nilpotent part. -/
theorem range_baseChange_le (s : (DGAlgebra k) _⦋0⦌) :
    SSet.Subcomplex.range (SSet.baseChange.map (SSet.overVertex.forget s)
        (fullSubcomplex K P).ι (rfl : (fullSubcomplex K P).ι ≫ v = _)) ≤
      fullSubcomplex _ (sliceNilpotent R f v x s) := by
  rintro d _ ⟨w, rfl⟩ i e e' he
  exact ((hP e e' he).1 (w.1.1.2 i)).map _

include hx hvx hP in
/-- A vertex of the fibre in the nilpotent part is in the sieve. -/
theorem mem_of_toSliceBaseChange_mem (s : (DGAlgebra k) _⦋0⦌)
    (y : (pullback v (SSet.const (X := Δ[0]) s)) _⦋0⦌)
    (h : (SSet.toSliceBaseChange v s).app _ y ∈
      (fullSubcomplex _ (sliceNilpotent R f v x s)).obj _) :
    (pullback.fst v (SSet.const (X := Δ[0]) s)).app _ y ∈ P := by
  let z := (SSet.toSliceBaseChange v s).app _ y
  obtain ⟨e, e', he⟩ := exists_edge_image R hx hvx z.1.1
  have hz : z ∈ sliceNilpotent R f v x s := by
    have := h (𝟙 _)
    rwa [show (𝟙 ⦋0⦌).op = 𝟙 _ from rfl, Functor.map_id_apply] at this
  refine (hP e e' he).2 ((isNilpotent_edgeMap_degenerate _ (sliceEdge z) ?_ _).1
    (mem_sliceNilpotent R f hz e e' he))
  exact congrArg Subtype.val (const_app_zero (SSet.overVertex.idVertex s) y)

/-- The shape of the cone of the tower, with `R` at its initial object. -/
abbrev ConeShape : Type (u + 1) :=
  LiftedShape.{u} (WithInitial ℕᵒᵖ)

/-- The initial object of the shape of the cone. -/
abbrev coneStar : ConeShape.{u} :=
  LiftedShape.up.obj WithInitial.star

/-- The initial object is initial. -/
def isInitialConeStar : IsInitial coneStar.{u} :=
  IsInitial.ofUniqueHom (fun a => LiftedShape.up.map
    (WithInitial.starInitial.to (LiftedShape.down.obj a)))
    fun a g => ULift.ext _ _ (WithInitial.starInitial.hom_ext g.down
      (WithInitial.starInitial.to (LiftedShape.down.obj a)))

/-- The stages in the cone. -/
abbrev coneIncl : TowerShape.{u} ⥤ ConeShape.{u} :=
  LiftedShape.map WithInitial.incl

/-- The cone of the Koszul algebras of the powers of `f`, on the lifted shape. -/
abbrev coneDiagramOfCycle : ConeShape.{u} ⥤ (semifreeAlgebras k).Obj :=
  LiftedShape.down ⋙ koszulCone R f

variable (τ : nerve ConeShape.{u} ⟶ K)
  (hτ : τ ≫ v = nerveMap (coneDiagramOfCycle R f) ≫ ofNerve _)
  (hτx : τ.app (op ⦋0⦌) (nerveEquiv.symm coneStar.{u}) = x)

include hτ hτx hP in
/-- **The stages lie in the sieve.** -/
theorem mem_of_sieveTower (a : TowerShape.{u}) :
    τ.app (op ⦋0⦌) (nerveEquiv.symm (coneIncl.obj a)) ∈ P := by
  let n := LiftedShape.down.obj a
  let e : SSet.Edge x (τ.app (op ⦋0⦌) (nerveEquiv.symm (coneIncl.obj a))) :=
    ((nerve.edgeMk (isInitialConeStar.{u}.to (coneIncl.obj a))).map τ).ofEq hτx rfl
  have hy : v.app _ (τ.app (op ⦋0⦌) (nerveEquiv.symm (coneIncl.obj a))) =
    dgVertex (koszulObj R f n) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋0⦌)) _).trans ?_
    exact congrArg ((ofNerve _).app _) (ComposableArrows.ext₀ rfl)
  let d : SSet.Edge (dgVertex R) (dgVertex (koszulObj R f n)) := dgEdge (koszulBase R f n)
  have he : d.edge = v.app _ e.edge := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hτ (op ⦋1⦌))
      (nerve.edgeMk (isInitialConeStar.{u}.to (coneIncl.obj a))).edge).symm
    refine congrArg ((ofNerve _).app _) (Eq.trans ?_ (nerveMap_app_mk₁ _ _).symm)
    exact congrArg ComposableArrows.mk₁ rfl
  refine (hP e (d.ofEq rfl hy.symm) he).2
    ((isNilpotent_edgeMap_congr _ d (d.ofEq rfl hy.symm) rfl _).1 ?_)
  rw [edgeMap_cycleClassAt]
  exact (isNilpotent_zeroHomology_koszulBase R f n).map
    (constantsClass (koszulObj R f n) ≫ eqToHom (pointRing_dgVertex _).symm).hom

omit hvx in
include hx in
/-- Over the initial vertex the nilpotent part is read off from the edge to `s`. -/
theorem mem_sliceNilpotent_iff_of_eq {s : (DGAlgebra k) _⦋0⦌}
    (z : (SSet.baseChange.complex (SSet.overVertex.forget s) v : SSet.{u + 1}) _⦋0⦌)
    (hz : z.1.1 = x) (hvx : v.app _ x = dgVertex R) (g : SSet.Edge (dgVertex R) s)
    (hg : g.edge = z.1.2.1) :
    z ∈ sliceNilpotent R f v x s ↔
      IsNilpotent ((edgeMap (dgAlgebraPiZero k) g).hom (cycleClassAt R f)) := by
  have key : ∀ (y : K _⦋0⦌), y = x → ∀ (a : (DGAlgebra k) _⦋0⦌), a = v.app _ x →
      ∀ (c : pointRing (dgAlgebraPiZero k) (𝟙 _) a) (e : SSet.Edge x y)
        (e' : SSet.Edge a (v.app _ y)), e'.edge = v.app _ e.edge →
        ∀ (g₁ : SSet.Edge (v.app _ y) s) (g₀ : SSet.Edge a s), g₁.edge = g₀.edge →
        (IsNilpotent ((edgeMap (dgAlgebraPiZero k) g₁).hom
            ((edgeMap (dgAlgebraPiZero k) e').hom c)) ↔
          IsNilpotent ((edgeMap (dgAlgebraPiZero k) g₀).hom c)) := by
    rintro y rfl a rfl c e e' he g₁ g₀ hg'
    obtain rfl : e.map v = e' := SSet.Edge.ext he.symm
    obtain rfl := SSet.Edge.ext hg'
    obtain ⟨t⟩ := hx.nonempty_compStruct (SSet.Edge.id _) e (SSet.Edge.id _)
    have h := nerve.homEquiv_comp (t.map (v ≫ 𝟙 _ ≫ dgAlgebraPiZero k))
    have hid := (congrArg nerve.homEquiv (SSet.Edge.map_id y (v ≫ 𝟙 _ ≫ dgAlgebraPiZero k))).trans
      (nerve.homEquiv_id _)
    rw [show edgeMap (dgAlgebraPiZero k) (e.map v) = 𝟙 _ from
      (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hid.symm).trans (h.trans hid))]
    exact Iff.rfl
  refine ⟨fun h => ?_, fun h e e' he => ?_⟩
  · obtain ⟨e, e', he⟩ := exists_edge_image R hx hvx z.1.1
    exact (key _ hz _ hvx.symm _ e e' he (sliceEdge z) g hg.symm).1
      (mem_sliceNilpotent R f h e e' he)
  · exact (key _ hz _ hvx.symm _ e e' he (sliceEdge z) g hg.symm).2 h

variable (Z : (semifreeAlgebras k).Obj)

/-- The maps to `Z` out of the cone of the tower. -/
def coneMaps : ConeShape.{u}ᵒᵖ ⥤ SSet.{u} where
  obj a := sHom ((coneDiagramOfCycle R f).obj a.unop) Z
  map g := sPrecomp ((coneDiagramOfCycle R f).map g.unop) Z
  map_id a := by rw [unop_id, (coneDiagramOfCycle R f).map_id, sPrecomp_id]
  map_comp g h := by rw [unop_comp, (coneDiagramOfCycle R f).map_comp, sPrecomp_comp]

/-- Restriction of the maps out of the stages to `R`. -/
def mapsToPoint : coneIncl.{u}.op ⋙ coneMaps R f Z ⟶
    toPoint.{u}.op ⋙ (Functor.const PointShape.{u}ᵒᵖ).obj (nilpotentMaps R.1 Z.1 f : SSet.{u}) where
  app a := SSet.Subcomplex.lift
    (sPrecomp ((coneDiagramOfCycle R f).map (isInitialConeStar.{u}.to (coneIncl.obj a.unop))) Z) (by
      rintro d _ ⟨φ, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (sPrecomp_homOfMap_eq_mapsPrecomp (X := R)
          (Y := koszulObj R f (LiftedShape.down.obj a.unop)) (koszulBase R f _) Z) d) φ).symm ▸
        mem_nilpotentMaps_base R f Z.1 (TowerShape.number a.unop) φ)
  naturality a b g := by
    rw [← cancel_mono (nilpotentMaps R.1 Z.1 f).ι]
    change sPrecomp ((coneDiagramOfCycle R f).map (coneIncl.map g.unop)) Z ≫
        sPrecomp ((coneDiagramOfCycle R f).map (isInitialConeStar.{u}.to _)) Z =
      sPrecomp ((coneDiagramOfCycle R f).map (isInitialConeStar.{u}.to _)) Z
    rw [← sPrecomp_comp, ← (coneDiagramOfCycle R f).map_comp, isInitialConeStar.{u}.to_comp]

/-- The values of the maps out of the stages are the maps out of the Koszul algebras. -/
def coneMapsIso : values (coneIncl.{u}.op ⋙ coneMaps R f Z) ≅ koszulMaps R f Z.1 :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {n m} _ =>
    (Category.comp_id _).trans ((sPrecomp_homOfMap_eq_mapsPrecomp (X := koszulObj R f (op m))
      (Y := koszulObj R f (op n)) _ Z).trans (Category.id_comp _).symm)

/-- **The cone space of the maps out of the stages is that of the nilpotent components.** -/
theorem isWeakEquivalence_coneMap_mapsToPoint :
    HigherCat.IsWeakEquivalence (coneMap toPoint (mapsToPoint R f Z)) := by
  refine isWeakEquivalence_coneMap_toPoint_of_iso (coneMapsIso R f Z)
    (r := koszulMapsCocone R f Z.1) (colimit.isColimit _)
    (rlp_monomorphisms_koszulMaps R f Z.1 (colimit.isColimit _)) _ fun a => ?_
  refine ((cancel_mono (nilpotentMaps R.1 Z.1 f).ι).1 ?_).trans (Category.id_comp _).symm
  exact sPrecomp_homOfMap_eq_mapsPrecomp (X := R)
    (Y := koszulObj R f (LiftedShape.down.obj a.unop)) (koszulBase R f _) Z

omit [Algebra ℚ k] in
/-- The map from a cone space to the base change of the slice is an isomorphism if the presheaf
consists of all maps to the object. -/
theorem isIso_coneToBaseChange {E : Type (u + 1)} [Category.{u} E] {M : Eᵒᵖ ⥤ SSet.{u}}
    {C : Type (u + 1)} [Category.{u} C] [SimplicialCategory C] (F : E ⥤ C) (y : C)
    (β : ∀ a : E, M.obj (op a) ⟶ sHom (F.obj a) y)
    (hβ : ∀ {a b : E} (g : a ⟶ b) (d : SimplexCategoryᵒᵖ) (m : (M.obj (op b)).obj d),
      (β a).app d ((M.map g.op).app d m) =
        (sHomComp _ _ _).app d (constSimplex (F.map g) d, (β b).app d m))
    (hiso : ∀ a, IsIso (β a)) : IsIso (coneToBaseChange F y β hβ) := by
  have hsurj : ∀ a d, Function.Surjective ((β a).app d) := fun a d => by
    have := hiso a
    exact ((isIso_iff_bijective _).1 (inferInstance : IsIso ((β a).app d))).2
  have hrange := range_coneToBaseChange F y β hβ (fun a => have := hiso a; inferInstance)
    fun a d p _ => hsurj a d p
  have := mono_coneToBaseChange F y β hβ fun a => have := hiso a; inferInstance
  have : ∀ d, IsIso ((coneToBaseChange F y β hβ).app d) := fun d => by
    refine (isIso_iff_bijective _).2 ⟨(mono_iff_injective _).1 inferInstance, fun p => ?_⟩
    have hp : p ∈ (SSet.Subcomplex.range (coneToBaseChange F y β hβ)).obj d := by
      rw [hrange]
      intro g
      obtain ⟨e, φ, hφ⟩ := exists_sliceVertex F y ((sliceBaseChange F y : SSet.{u + 1}).map g.op p)
      rw [hφ]
      exact (mem_coneVertices_iff F y β e φ).2 (hsurj e _ _)
    exact hp
  exact NatIso.isIso_of_isIso_app _

/-- The constant functor at the initial object of the cone. -/
abbrev coneStart : PointShape.{u} ⥤ ConeShape.{u} :=
  (Functor.const _).obj coneStar.{u}

/-- The nilpotent components, at a point. -/
abbrev pointMaps : PointShape.{u}ᵒᵖ ⥤ SSet.{u} :=
  (Functor.const _).obj (nilpotentMaps R.1 Z.1 f : SSet.{u})

/-- The nilpotent components, as maps to `Z` out of the initial object of the cone. -/
def nilpotentInclusion : pointMaps R f Z ⟶ coneStart.{u}.op ⋙ coneMaps R f Z where
  app _ := (nilpotentMaps R.1 Z.1 f).ι
  naturality _ _ _ := by
    refine (Category.id_comp _).trans
      ((Category.comp_id _).symm.trans (congrArg ((nilpotentMaps R.1 Z.1 f).ι ≫ ·) ?_))
    exact (sPrecomp_id R Z).symm.trans
      (congrArg (sPrecomp · Z) ((coneDiagramOfCycle R f).map_id coneStar.{u}).symm)

/-- The maps of the nilpotent components into the maps out of `R`. -/
abbrev nilpotentPointValue (a : PointShape.{u}) :
    (pointMaps R f Z).obj (op a) ⟶ sHom ((coneStart.{u} ⋙ coneDiagramOfCycle R f).obj a) Z :=
  (nilpotentMaps R.1 Z.1 f).ι

/-- They are natural. -/
theorem nilpotentPointValue_natural {a b : PointShape.{u}} (g : a ⟶ b) (d : SimplexCategoryᵒᵖ)
    (m : ((pointMaps R f Z).obj (op b)).obj d) :
    (nilpotentPointValue R f Z a).app d (((pointMaps R f Z).map g.op).app d m) =
      (sHomComp _ _ _).app d (constSimplex ((coneStart.{u} ⋙ coneDiagramOfCycle R f).map g) d,
        (nilpotentPointValue R f Z b).app d m) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (sPrecomp · Z) ((coneDiagramOfCycle R f).map_id coneStar.{u}).symm) d) m.1)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (sPrecomp_id R Z) d) m.1).symm

/-- The point part of the base change. -/
def pointPart : (coneSpace (pointMaps R f Z) : SSet.{u + 1}) ⟶
    (SSet.baseChange.complex (SSet.overVertex.forget (vertexOf Z)) v : SSet.{u + 1}) :=
  coneToBaseChange (coneStart.{u} ⋙ coneDiagramOfCycle R f) Z (nilpotentPointValue R f Z)
      (nilpotentPointValue_natural R f Z) ≫
    SSet.baseChange.map (SSet.overVertex.forget (vertexOf Z)) (nerveMap coneStart.{u} ≫ τ)
      ((Category.assoc _ _ _).trans (congrArg (nerveMap coneStart.{u} ≫ ·) hτ))

include hx hvx hτx in
/-- **The point part is the nilpotent part of the base change.** -/
theorem exists_pointPart_isWeakEquivalence :
    ∃ h, HigherCat.IsWeakEquivalence (SSet.Subcomplex.lift (pointPart R f τ hτ Z) h :
      _ ⟶ (fullSubcomplex _ (sliceNilpotent R f v x (vertexOf Z)) : SSet.{u + 1})) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) :=
    quasicategory_dgAlgebra (k := k)
  let G := fullSubcomplex _ (sliceNilpotent R f v x (vertexOf Z))
  let F := coneStart.{u} ⋙ coneDiagramOfCycle R f
  let γ := SSet.baseChange.map (SSet.overVertex.forget (vertexOf Z)) (nerveMap coneStart.{u} ≫ τ)
    ((Category.assoc _ _ _).trans (congrArg (nerveMap coneStart.{u} ≫ ·) hτ) :
      (nerveMap coneStart.{u} ≫ τ) ≫ v = nerveMap F ≫ ofNerve _)
  let β := nilpotentPointValue R f Z
  have hmono : ∀ a, Mono (β a) := fun _ =>
    inferInstanceAs (Mono (nilpotentMaps R.1 Z.1 f).ι)
  let c := coneToBaseChange F Z β (nilpotentPointValue_natural R f Z)
  -- the vertices
  have hv₀ : ∀ p, p ∈ coneVertices (M := pointMaps R f Z) F Z β ↔ γ.app _ p ∈ sliceNilpotent R f v x
    (vertexOf Z) := by
    intro p
    obtain ⟨e, φ, rfl⟩ := exists_sliceVertex F Z p
    have hz : (γ.app _ (sliceVertex F Z e φ)).1.1 = x := by
      refine Eq.trans ?_ hτx
      exact congrArg (τ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    refine (mem_coneVertices_iff F Z β e φ).trans (Iff.trans ?_
      (mem_sliceNilpotent_iff_of_eq R f hx _ hz hvx
        ((nerve.edgeMk φ).map (ofNerve _)) rfl).symm)
    refine Iff.trans ?_ (isNilpotent_edgeMap_iff_mem R f φ).symm
    exact ⟨fun ⟨m, hm⟩ => hm ▸ m.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  have hrange : SSet.Subcomplex.range c =
      G.preimage γ := by
    rw [range_coneToBaseChange F Z β (nilpotentPointValue_natural R f Z) hmono fun a d p hp => ?_]
    · refine Subfunctor.ext (funext fun d => Set.ext fun p => forall_congr' fun w => ?_)
      exact (hv₀ _).trans (Iff.of_eq (congrArg (· ∈ sliceNilpotent R f v x (vertexOf Z))
        (NatTrans.naturality_apply γ w.op p)))
    · refine ⟨⟨p, isComponentwise_nilpotentMaps R.1 Z.1 f p
        (SimplexCategory.const ⦋0⦌ d.unop 0).op ?_⟩, rfl⟩
      obtain ⟨m, hm⟩ := hp 0
      exact hm ▸ m.2
  -- the base change of the vertex `x`
  have hγ : HigherCat.IsWeakEquivalence γ := by
    let i := SSet.stdSimplex.isTerminalObj₀.from (nerve PointShape.{u})
    have hsub : ∀ d, Subsingleton ((nerve PointShape.{u}).obj d) := fun d =>
      ⟨fun a b => nerve.ext_of_isThin (funext fun j => by
        exact ULift.ext _ _ (Subsingleton.elim (α := Discrete PUnit.{1}) _ _))⟩
    have : ∀ d, IsIso (i.app d) := fun d => (isIso_iff_bijective _).2
      ⟨fun a b _ => (hsub d).elim a b, fun z =>
        ⟨(nerve PointShape.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (nerveEquiv.symm (LiftedShape.up.obj ⟨⟨⟩⟩)),
          SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩⟩
    have : IsIso i := NatIso.isIso_of_isIso_app _
    have he : nerveMap coneStart.{u} ≫ τ = i ≫ SSet.yonedaEquiv.symm x := by
      rw [← IsIso.inv_comp_eq]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, ← hτx]
      exact congrArg (τ.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    refine SSet.isWeakEquivalence_of_leftAnodyne (SSet.leftAnodyne_baseChange_map
      (SSet.liftsHomotopiesFromOne_overVertex_forget _) ?_ _)
    refine he.symm ▸ ?_
    exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ i) hx.leftAnodyne
  have hle : SSet.Subcomplex.range (pointPart R f τ hτ Z) ≤ G := by
    rintro d _ ⟨σ, rfl⟩
    exact (hrange.le d ⟨σ, rfl⟩ : _)
  refine ⟨hle, ?_⟩
  let c' : _ ⟶ (G.preimage γ : SSet.{u + 1}) := SSet.Subcomplex.lift c hrange.le
  have : Mono c := mono_coneToBaseChange F Z β (nilpotentPointValue_natural R f Z) hmono
  have : ∀ d, IsIso (c'.app d) := fun d => (isIso_iff_bijective _).2
    ⟨fun a b h => (mono_iff_injective (c.app d)).1 inferInstance (congrArg Subtype.val h),
      fun z => by
        obtain ⟨σ, hσ⟩ := hrange.ge d z.2
        exact ⟨σ, Subtype.ext hσ⟩⟩
  have : IsIso c' := NatIso.isIso_of_isIso_app _
  exact (HigherCat.isWeakEquivalence_of_isIso c').comp
    (isWeakEquivalence_preimage_of_isComponentwise hγ
      (isComponentwise_sliceNilpotent R f hx hvx (vertexOf Z)))

/-- The maps out of the stages are natural. -/
theorem coneMaps_natural {a b : ConeShape.{u}} (g : a ⟶ b) (d : SimplexCategoryᵒᵖ)
    (m : ((coneMaps R f Z).obj (op b)).obj d) :
    (𝟙 (sHom ((coneDiagramOfCycle R f).obj a) Z) :
        (coneMaps R f Z).obj (op a) ⟶ _).app d (((coneMaps R f Z).map g.op).app d m) =
      (sHomComp _ _ _).app d (constSimplex ((coneDiagramOfCycle R f).map g) d,
        (𝟙 (sHom ((coneDiagramOfCycle R f).obj b) Z) :
          (coneMaps R f Z).obj (op b) ⟶ _).app d m) :=
  rfl

variable (τD : nerve TowerShape.{u} ⟶ (fullSubcomplex K P : SSet.{u + 1}))
  (hτD : τD ≫ (fullSubcomplex K P).ι = nerveMap coneIncl.{u} ≫ τ)

include hτ hτD in
/-- The image of the tower in the algebras. -/
theorem sieveTower_comp :
    τD ≫ (fullSubcomplex K P).ι ≫ v =
      nerveMap (coneIncl.{u} ⋙ coneDiagramOfCycle R f) ≫ ofNerve _ :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ v) hτD)).trans
    ((Category.assoc _ _ _).trans (congrArg (nerveMap coneIncl.{u} ≫ ·) hτ))

include hx hvx hP hτ hτx hτD in
/-- **The tower and the sieve agree after base change to every slice of the algebras.** -/
theorem isWeakEquivalence_baseChange_sieveTower (hv : SSet.leftFibrations v)
    (s : (DGAlgebra k) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (SSet.baseChange.map (SSet.overVertex.forget s) τD
      (rfl : τD ≫ (fullSubcomplex K P).ι ≫ v = _)) := by
  obtain ⟨Z, rfl⟩ : ∃ Z : (semifreeAlgebras k).Obj, s = dgVertex Z :=
    ⟨_, eq_ofNerve_zero s⟩
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra (k := k)
  let ω := SSet.overVertex.forget (dgVertex Z)
  let D := fullSubcomplex K P
  let G := fullSubcomplex _ (sliceNilpotent R f v x (dgVertex Z))
  have hG := isComponentwise_sliceNilpotent R f hx hvx (dgVertex Z)
  have hπ := sieveTower_comp R f τ hτ τD hτD
  refine isWeakEquivalence_baseChange_map_congr hπ rfl ?_
  -- the two maps of the cone space of the maps out of the stages
  let Φ₀ : (coneSpace (coneIncl.{u}.op ⋙ coneMaps R f Z) : SSet.{u + 1}) ⟶ _ :=
    coneToBaseChange (M := coneIncl.{u}.op ⋙ coneMaps R f Z)
      (coneIncl.{u} ⋙ coneDiagramOfCycle R f) Z (fun _ => 𝟙 _)
      (fun g d m => coneMaps_natural R f Z (coneIncl.{u}.map g) d m)
  have : IsIso Φ₀ := isIso_coneToBaseChange _ _ _ _ fun a =>
    inferInstanceAs (IsIso (𝟙 (sHom ((coneDiagramOfCycle R f).obj (coneIncl.obj a)) Z)))
  have hle := range_baseChange_le R f hP (dgVertex Z)
  let m := SSet.Subcomplex.lift (SSet.baseChange.map ω D.ι (rfl : D.ι ≫ v = _)) hle
  have hm : HigherCat.IsWeakEquivalence m := isWeakEquivalence_lift_sieve hv P
    (fun y z b => mem_of_edge R f hx hvx hP b) (dgVertex Z) hG hle
    (mem_of_toSliceBaseChange_mem R f hx hvx hP (dgVertex Z))
  obtain ⟨hpt, hΨ⟩ := exists_pointPart_isWeakEquivalence R f hx hvx τ hτ hτx Z
  let Ψ₁ := SSet.Subcomplex.lift (pointPart R f τ hτ Z) hpt
  let Γ := coneMap toPoint (mapsToPoint R f Z)
  let Φ : _ ⟶ (G : SSet.{u + 1}) := Φ₀ ≫ SSet.baseChange.map ω τD hπ ≫ m
  -- they are homotopic in the base change of `K`
  let ν : (Functor.const TowerShape.{u}).obj coneStar.{u} ⟶ coneIncl.{u} :=
    { app := fun a => isInitialConeStar.{u}.to (coneIncl.obj a)
      naturality := fun a b g => isInitialConeStar.{u}.hom_ext _ _ }
  let α : coneIncl.{u}.op ⋙ coneMaps R f Z ⟶ coneIncl.{u}.op ⋙ coneMaps R f Z := 𝟙 _
  let E : (coneSpace (coneMaps R f Z) : SSet.{u + 1}) ⟶ _ :=
    coneToBaseChange (coneDiagramOfCycle R f) Z (fun _ => 𝟙 _)
      (fun g d m => coneMaps_natural R f Z g d m) ≫ SSet.baseChange.map ω τ hτ
  have h₁ : coneMap coneIncl.{u} α ≫ E = Φ ≫ G.ι := by
    have hn := coneMap_comp_coneToBaseChange coneIncl.{u} α (coneDiagramOfCycle R f) Z
      (fun _ => 𝟙 _) (fun g d m => coneMaps_natural R f Z g d m) (fun _ => 𝟙 _)
      (fun g d m => coneMaps_natural R f Z (coneIncl.{u}.map g) d m)
      fun _ => Category.id_comp _
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Φ₀ ≫ ·) ?_).trans (by
      simp only [Φ, Category.assoc]
      exact congrArg (Φ₀ ≫ ·) (congrArg (SSet.baseChange.map ω τD hπ ≫ ·)
        (SSet.Subcomplex.lift_ι _ hle).symm))
    refine (baseChange_map_comp ω _ _ _ _
      ((Category.assoc _ _ _).trans (congrArg (nerveMap coneIncl.{u} ≫ ·) hτ))).trans
      (Eq.symm ((baseChange_map_comp ω τD D.ι _ _ ((Category.assoc _ _ _).trans hπ)).trans ?_))
    congr 1
  have h₀ : coneMap _ (restrictNatTrans ν α) ≫ E = (Γ ≫ Ψ₁) ≫ G.ι := by
    have hs : coneMap toPoint (mapsToPoint R f Z) ≫
        coneMap coneStart.{u} (nilpotentInclusion R f Z) =
        coneMap ((Functor.const TowerShape.{u}).obj coneStar.{u}) (restrictNatTrans ν α) :=
      coneMap_comp (M' := pointMaps R f Z) toPoint _ coneStart.{u} _ _ rfl _
        fun a => heq_of_eq (Category.id_comp _).symm
    refine (congrArg (· ≫ E) hs.symm).trans ((Category.assoc _ _ _).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm))
    refine congrArg (coneMap toPoint (mapsToPoint R f Z) ≫ ·) (Eq.trans ?_
      (SSet.Subcomplex.lift_ι _ hpt).symm)
    have hn := coneMap_comp_coneToBaseChange coneStart.{u} (nilpotentInclusion R f Z)
      (coneDiagramOfCycle R f) Z (fun _ => 𝟙 _) (fun g d m => coneMaps_natural R f Z g d m)
      (nilpotentPointValue R f Z) (nilpotentPointValue_natural R f Z) fun _ => Category.comp_id _
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (_ ≫ ·) (baseChange_map_comp ω _ _ _ _ _)
  let H := coneHomotopy ν α ≫ E
  have hHG : SSet.Subcomplex.range H ≤ G := by
    rintro d _ ⟨⟨σ, t⟩, rfl⟩
    refine hG.homotopy_mem H σ t ?_
    rw [show SSet.ι₁ ≫ H = Φ ≫ G.ι from (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ E) (ι₁_coneHomotopy ν α)).trans h₁)]
    exact ((Φ.app d σ).2 : _)
  let HG := SSet.Subcomplex.lift H hHG
  have : Mono G.ι := inferInstanceAs (Mono (Subfunctor.ι _))
  have e₀ : SSet.ι₀ ≫ HG = Γ ≫ Ψ₁ := (cancel_mono G.ι).1 <| by
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, ι₀_coneHomotopy, h₀]
    rfl
  have e₁ : SSet.ι₁ ≫ HG = Φ := (cancel_mono G.ι).1 <| by
    rw [Category.assoc, SSet.Subcomplex.lift_ι, ← Category.assoc, ι₁_coneHomotopy, h₁]
  have hΦ : HigherCat.IsWeakEquivalence Φ :=
    ((isWeakEquivalence_coneMap_mapsToPoint R f Z).comp hΨ).of_homotopyClass_eq
      (HigherCat.HomotopyClass.mk_eq_of_homotopy (InfinityCat.homotopyOfCylinder HG e₀ e₁))
  exact hm.of_comp_right ((HigherCat.isWeakEquivalence_of_isIso Φ₀).of_comp_left hΦ)

end LanglandsSpectral

end
