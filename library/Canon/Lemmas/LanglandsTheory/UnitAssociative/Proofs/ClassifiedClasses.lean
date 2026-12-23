import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.InfinityCat.StableTriangulated
import Canon.Lemmas.DerivedGeometry.IndProper.BaseChange
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.InjectClassified
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.SectionClasses

/-!
# Classes at points joined to sections of a classified prestack

Let a prestack over the points of a domain of dimension at most one be classified by a functor
presented by projective schemes, with sections apart at every rational point, and let the values
off the sections vanish in the degrees that the strata ask for.  Then at points joined to the
images of a field point under the sections, the classes of degree `m` inject into the push.  The
transports can be taken along the edges of points of `Spec R`: such an edge is determined by its
map of algebras.

## Main results

* `LanglandsTheory.eq_of_algebra_eq`: edges of points of `Spec R` up to de Rham;
* `LanglandsTheory.injective_sum_classes_of_classified`: joint injectivity on classes.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Koszul InfinityCat InfinityFoundations LanglandsSpectral
open DerivedGeometry.Prestack

namespace LanglandsTheory

section Edges

variable {k : Type u} [Field k] [CharZero k] {R : CommAlgCat.{u} k}

omit [CharZero k] in
/-- Edges of dg points of the de Rham prestack of `Spec R` with one map of algebras are equal. -/
theorem eq_of_algebra_eq {y₁ y₂ : (dgPoints ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}) _⦋0⦌} (e e' : SSet.Edge y₁ y₂)
    (h : (dgPoints.algebra _).app _ e.edge = (dgPoints.algebra _).app _ e'.edge) : e = e' := by
  have ha : e.edge.1.1.1.2 = e'.edge.1.1.1.2 :=
    e.edge.2.trans ((congrArg ((toAnimated k).app _) h).trans e'.edge.2.symm)
  have hn := e.edge.1.1.2.trans
    ((congrArg ((animatedAlgebras.reducedPiZero k).app _) ha).trans e'.edge.1.1.2.symm)
  have h₁ := congrArg (fun z : (dgPoints ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}) _⦋0⦌ => z.1.1.1.1.obj 0)
    (e.src_eq.trans e'.src_eq.symm)
  have h₀ := congrArg (fun z : (dgPoints ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}) _⦋0⦌ => z.1.1.1.1.obj 0)
    (e.tgt_eq.trans e'.tgt_eq.symm)
  refine SSet.Edge.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ha)) h))
  refine ComposableArrows.ext₁ h₁ h₀ (CategoryOfElements.ext _ _ _ ?_)
  let π := CategoryOfElements.π ((Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)))
  exact (CategoryTheory.Functor.congr_hom hn (homOfLE (Fin.zero_le (1 : Fin 2)))).trans
    ((congrArg₂ (fun a b => a ≫ _ ≫ b) (eqToHom_map π h₁).symm
      (eqToHom_map π h₀.symm).symm).trans ((congrArg (_ ≫ ·) (π.map_comp _ _).symm).trans
        (π.map_comp _ _).symm))

end Edges

section Maps

variable {k : Type u} [Field k] [CharZero k] {U Y : Prestack k}

omit [CharZero k] in
/-- A section followed by the projection is the identity. -/
theorem classifiedSection_comp_classifiedProjection {R : CommAlgCat.{u} k}
    {W : ClassicalPrestack k}
    {P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory}
    {G : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ W.toBasedCategory}
    (hG : G.comp P = BasedFunctor.id _) :
    classifiedSection G ≫ classifiedProjection P = 𝟙 _ := by
  have h : ClassicalPrestack.deRhamMap G ≫ ClassicalPrestack.deRhamMap P =
      (functorDeRham k).map (𝟙 (coyoneda.obj (op R))) :=
    congrArg ClassicalPrestack.deRhamMap hG
  rw [(functorDeRham k).map_id] at h
  let b := (functorDeRham k).map (coyonedaIsoSchemePoints R).inv
  exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (functorDeRham k).map (coyonedaIsoSchemePoints R).hom) h).trans
        (Category.id_comp _)))).trans (((functorDeRham k).map_comp _ _).symm.trans
    ((congrArg _ (coyonedaIsoSchemePoints R).inv_hom_id).trans ((functorDeRham k).map_id _))))

omit [CharZero k] in
/-- An edge to the image of a point under a section maps to an edge to the point. -/
theorem exists_edge_dgPointsMap {s : Y ⟶ U} {π : U ⟶ Y} (h : s ≫ π = 𝟙 Y)
    {z : (dgPoints U : SSet.{u + 1}) _⦋0⦌} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (c : SSet.Edge z ((dgPointsMap s).app _ y)) :
    ∃ g : SSet.Edge ((dgPointsMap π).app _ z) y, g.edge = (dgPointsMap π).app _ c.edge ∧
      (dgPoints.algebra Y).app _ g.edge = (dgPoints.algebra U).app _ c.edge :=
  have hy : (dgPointsMap π).app _ ((dgPointsMap s).app _ y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app ((dgPointsMap_comp s π).symm.trans
      ((congrArg dgPointsMap h).trans (dgPointsMap_id Y))) (op ⦋0⦌)) y
  ⟨SSet.Edge.mk ((dgPointsMap π).app _ c.edge) (c.map (dgPointsMap π)).src_eq
    ((c.map (dgPointsMap π)).tgt_eq.trans hy), rfl,
    ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra π) (op ⦋1⦌)) c.edge⟩

/-- The values of a pulled back sheaf along an edge are those along the image of the edge. -/
theorem qcohFamily_pullback_edge (π : U ⟶ Y) (x : (dgPoints U : SSet.{u + 1}) _⦋1⦌)
    (n : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (qcohFamily Y).app _ ((dgPointsMap π).app _ x, (QCoh Y : SSet.{u + 1}).σ 0 n) =
      (qcohFamily U).app _
        (x, (QCoh U : SSet.{u + 1}).σ 0 ((underlyingPullback π).app _ n)) := by
  refine (congrArg (fun g => g.app (op ⦋1⦌) (x, (QCoh Y : SSet.{u + 1}).σ 0 n))
    (whiskerLeft_underlyingPullback π)).symm.trans ?_
  exact congrArg (fun z => (qcohFamily U).app _ (x, z))
    (SSet.σ_naturality_apply (underlyingPullback π) 0 n)

variable [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  [Limits.HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (φ : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  (hdist : ∀ T : Pretriangulated.Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)

include φ hdist in
/-- Joint injectivity at points joined to section points, for a map of sheaves to a pulled back
sheaf given by its vertex and transports given on the base. -/
theorem injective_sum_unaryClass_of_projection {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)
    {ι : Type} [Fintype ι] {s : ι → (Y ⟶ U)} {π : U ⟶ Y}
    (e : ∀ i, (SSet.hoFunctor.map (underlyingPullback π)).toFunctor ⋙
      (SSet.hoFunctor.map (underlyingPullback (s i))).toFunctor = 𝟭 _)
    {v : (QCoh U : SSet.{u + 1}) _⦋0⦌} {n : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (d : SSet.Edge v ((underlyingPullback π).app _ n)) {m : ℤ}
    (hinj : Function.Injective fun x : ∀ i, (valueHomologyGroup hy).obj
        (((SSet.hoFunctor.map (underlyingPullback (s i))).toFunctor.obj (SSet.hoObj v))⟦-m⟧) =>
      ∑ i, (valueHomologyGroup hy).map ((shiftFunctor _ (-m)).map
        ((SSet.hoFunctor.map (underlyingPullback (s i))).toFunctor.map
          (SSet.Truncated.HomotopyCategory.homMk d.toTruncated :
            (SSet.hoObj v : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ⟶
              (SSet.hoFunctor.map (underlyingPullback π)).toFunctor.obj (SSet.hoObj n)) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (e i) (SSet.hoObj n)))) (x i))
    {q : ι → (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hq : ∀ i, (dgPoints.algebra U).app _ (q i) = algebraVertex R)
    (c : ∀ i, SSet.Edge (q i) ((dgPointsMap (s i)).app _ y))
    (hc : ∀ i, (dgPoints.algebra U).app _ (c i).edge = (DGAlgebra k).σ 0 (algebraVertex R))
    (T : ∀ i, SSet.Edge (valueVertexAt (hq i) ((underlyingPullback π).app _ n))
      (valueVertexAt hy n))
    (hT : ∀ i, (T i).edge = (qcohFamily Y).app _
      ((dgPointsMap π).app _ (c i).edge, (QCoh Y : SSet.{u + 1}).σ 0 n))
    {a : ∀ i, Fin (vertexTuple (valueVertexAt (hq i) v)).index.card}
    {b : ∀ i, Fin (vertexTuple (valueVertexAt (hq i)
      ((underlyingPullback π).app _ n))).index.card}
    {l : Fin (vertexTuple (valueVertexAt hy n)).index.card}
    (hd' : ∀ i, Koszul.fibre (levelEdgeMap (valueEdgeAt (hq i) d)).indexHom (b i) = {a i})
    (hTl : ∀ i, Koszul.fibre (levelEdgeMap (T i)).indexHom l = {b i}) :
    Function.Injective fun u : ∀ i, ((vertexTuple (valueVertexAt (hq i) v)).obj (a i)).homology m =>
      ∑ i, unaryClass (levelEdgeMap (T i)) l (hTl i) m
        (unaryClass (levelEdgeMap (valueEdgeAt (hq i) d)) (b i) (hd' i) m (u i)) :=
  injective_sum_unaryClass hy φ hdist (s := s) (N := SSet.hoObj n)
    (Q := (SSet.hoFunctor.map (underlyingPullback π)).toFunctor)
    (P := fun i => (SSet.hoFunctor.map (underlyingPullback (s i))).toFunctor) (fun _ => rfl) e d
    hinj hq c hc T (fun i => (hT i).trans (qcohFamily_pullback_edge π _ n)) hd' hTl

end Maps

section Classes

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {R : CommAlgCat.{u} k}
  {W : ClassicalPrestack k} {F : CommAlgCat.{u} k ⥤ Type (u + 1)}
  {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1}}
  {c : ∀ w : W.obj, F.obj (W.p.obj w)}
  (P : W.toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory)
  (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
  (hP : ∀ w : W.obj,
    (coyonedaIsoSchemePoints R).inv.app _ (p.app _ (c w)).down = ClassicalPrestack.valueAt P w)
  (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'), _root_.IsReduced (W.p.obj w) →
    F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
  (hsurj : ∀ A : CommAlgCat.{u} k, _root_.IsReduced A → ∀ a : F.obj A,
    ∃ (w : W.obj) (e : W.p.obj w = A), F.map (eqToHom e) (c w) = a)
  {D : ULift.{u} ℕ ⥤ Over (Spec (CommRingCat.of k))}
  {κ : ∀ j, (Scheme.schemePoints (CommRingCat.of k)).obj (D.obj j) ⋙ uliftFunctor.{u + 1} ⟶ F}
  (hR : Algebra.FiniteType k R) [IsDomain R] (hκ : IsIndPresentation D κ)
  (q : ∀ j, D.obj j ⟶ (algSpec (CommRingCat.of k)).obj (op R))
  (hq : ∀ j, IsProjectiveOver (q j))
  (hqκ : ∀ j, Functor.whiskerRight ((Scheme.schemePoints (CommRingCat.of k)).map (q j))
    uliftFunctor.{u + 1} = κ j ≫ p)
  {ι : Type} [Fintype ι]
  (G : ι → ((ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).toBasedCategory ⥤ᵇ
    W.toBasedCategory))
  (hG : ∀ i, (G i).comp P = BasedFunctor.id _)
  (hne : ∀ i j, i ≠ j → ∀ r : R ⟶ CommAlgCat.of k k,
    IsEmpty ((G i).obj ((coyoneda.obj (op R)).elementsMk _ r) ⟶
      (G j).obj ((coyoneda.obj (op R)).elementsMk _ r)))
  (hdim : ringKrullDim R ≤ 1)
  {v : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌}
  {n : (QCoh ((schemeDeRham k).obj
    ((algSpec (CommRingCat.of k)).obj (op R))) : SSet.{u + 1}) _⦋0⦌}
  (d : SSet.Edge v ((underlyingPullback (classifiedProjection P)).app _ n))
  (hd : (sheafPullback (classifiedProjection P)).IsUniversalArrowTo
    (M := SSet.hoObj v) (N := SSet.hoObj n) (SSet.Truncated.HomotopyCategory.homMk d.toTruncated))
  {m : ℤ}
  (hfam : ∀ a : W.obj, IsDomain (W.p.obj a) → Algebra.FiniteType k (W.p.obj a) →
    ∃ (g₀ : W.p.obj a) (r : ℕ), g₀ ≠ 0 ∧
      (∀ (z : W.obj) (φ : a ⟶ z), IsField (W.p.obj z) → (W.p.map φ).hom g₀ ≠ 0 →
        (∀ (i : ι) (w : (ClassicalPrestack.ofFunctor (coyoneda.obj (op R))).obj), IsField w.1 →
          IsEmpty ((G i).obj w ⟶ z)) →
        ∀ (R' : {R : CommDGAlgCat.{u} k // IsSemifree R})
          (y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌),
          (dgPoints.algebra W.deRham).app _ y = algebraVertex R' → IsFieldAlgebra R' →
            ClassicalPrestack.classicalPointAt y = z → ∀ j, m - 2 * (r : ℤ) < j →
              ∀ i, ((valueTuple W.deRham v y).obj i).toDGModule.HomologyVanishes j) ∧
      ∀ b : W.obj, Algebra.FiniteType k (W.p.obj b) → _root_.IsReduced (W.p.obj b) →
        (∀ s : W.p.obj b ⟶ CommAlgCat.of k k, ∃ (z : W.obj) (φ : a ⟶ z) (ψ : b ⟶ z)
          (e : W.p.obj z = CommAlgCat.of k k),
          W.p.map ψ ≫ eqToHom e = s ∧ (W.p.map φ).hom g₀ ≠ 0) →
        (∀ s s' : W.p.obj b ⟶ CommAlgCat.of k k,
          ClassicalPrestack.valueAt P b ≫ s = ClassicalPrestack.valueAt P b ≫ s') →
        (∀ (z z' : W.obj) (ψ : b ⟶ z) (ψ' : b ⟶ z') (e : W.p.obj z = CommAlgCat.of k k)
          (e' : W.p.obj z' = CommAlgCat.of k k), Nonempty (z ⟶ z') →
          W.p.map ψ ≫ eqToHom e = W.p.map ψ' ≫ eqToHom e') →
        ringKrullDim (W.p.obj b) ≤ r)
  {R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {y : (dgPoints ((schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R))) :
    SSet.{u + 1}) _⦋0⦌}
  (hy : (dgPoints.algebra _).app _ y = algebraVertex R') (hR' : IsFieldAlgebra R')

include hc hP hiso hsurj hR hκ hq hqκ hG hne hdim hd hfam hR' in
/-- **Classes at points joined to sections inject into the push in the top degree.** -/
theorem injective_sum_classes_of_classified
    {z : ι → (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌}
    (hz : ∀ i, (dgPoints.algebra W.deRham).app _ (z i) = algebraVertex R')
    (c' : ∀ i, SSet.Edge (z i) ((dgPointsMap (classifiedSection (G i))).app _ y))
    (hc' : ∀ i, (dgPoints.algebra W.deRham).app _ (c' i).edge =
      (DGAlgebra k).σ 0 (algebraVertex R'))
    (f : ∀ i, SSet.Edge ((dgPointsMap (classifiedProjection P)).app _ (z i)) y)
    (hf : ∀ i, (dgPoints.algebra _).app _ (f i).edge = (DGAlgebra k).σ 0 (algebraVertex R'))
    (T : ∀ i, SSet.Edge
      (valueVertexAt (hz i) ((underlyingPullback (classifiedProjection P)).app _ n))
      (valueVertexAt hy n))
    (hT : ∀ i, (T i).edge =
      (qcohFamily ((schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R)))).app _
        ((f i).edge, (QCoh _ : SSet.{u + 1}).σ 0 n))
    {a : ∀ i, Fin (vertexTuple (valueVertexAt (hz i) v)).index.card}
    {b : ∀ i, Fin (vertexTuple (valueVertexAt (hz i)
      ((underlyingPullback (classifiedProjection P)).app _ n))).index.card}
    {l : Fin (vertexTuple (valueVertexAt hy n)).index.card}
    (hd' : ∀ i, Koszul.fibre (levelEdgeMap (valueEdgeAt (hz i) d)).indexHom (b i) = {a i})
    (hTl : ∀ i, Koszul.fibre (levelEdgeMap (T i)).indexHom l = {b i}) :
    Function.Injective fun u : ∀ i, ((vertexTuple (valueVertexAt (hz i) v)).obj (a i)).homology m =>
      ∑ i, unaryClass (levelEdgeMap (T i)) l (hTl i) m
        (unaryClass (levelEdgeMap (valueEdgeAt (hz i) d)) (b i) (hd' i) m (u i)) := by
  have hW := isStableCategory_qcoh W.deRham
  have hY := isStableCategory_qcoh ((schemeDeRham k).obj ((algSpec (CommRingCat.of k)).obj (op R)))
  have := hW.quasicategory
  have := hY.quasicategory
  obtain ⟨_, _, _, _, _, φ, -, hdist⟩ := exists_isTriangulated_hoFunctor _ hW
  obtain ⟨_, _, _, _, _, φY, -, hdistY⟩ := exists_isTriangulated_hoFunctor _ hY
  obtain ⟨hQs, hQt⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingPullback_field (classifiedProjection P)) hW.exists_zero φY φ
    hY.exists_zero (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh _) fun _ => inferInstance)
    hdistY hdist
  choose hPs' hPt using fun i => exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingPullback_field (classifiedSection (G i))) hY.exists_zero φ φY
    hW.exists_zero (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh W.deRham)
      fun _ => inferInstance) hdist hdistY
  have hsec : ∀ i, classifiedSection (G i) ≫ classifiedProjection P = 𝟙 _ := fun i =>
    classifiedSection_comp_classifiedProjection (hG i)
  have e : ∀ i, (SSet.hoFunctor.map (underlyingPullback (classifiedProjection P))).toFunctor ⋙
      (SSet.hoFunctor.map (underlyingPullback (classifiedSection (G i)))).toFunctor = 𝟭 _ :=
    fun i => (sheafPullback_comp (classifiedSection (G i)) (classifiedProjection P)).symm.trans
      ((congrArg sheafPullback (hsec i)).trans (sheafPullback_id _))
  have key : ∀ i, (dgPointsMap (classifiedProjection P)).app _ (c' i).edge = (f i).edge :=
    fun i => by
      obtain ⟨g, hg, hga⟩ := exists_edge_dgPointsMap (hsec i) (c' i)
      exact hg.symm.trans (congrArg SSet.Edge.edge
        (eq_of_algebra_eq g (f i) ((hga.trans (hc' i)).trans (hf i).symm)))
  have htop := injective_top_of_classified P hc hP hiso hsurj hR hκ q hq hqκ G hG hne φ hdist
    (Q := (SSet.hoFunctor.map (underlyingPullback (classifiedProjection P))).toFunctor) rfl
    (Ps := fun i => (SSet.hoFunctor.map (underlyingPullback (classifiedSection (G i)))).toFunctor)
    (fun _ => rfl) e (M := SSet.hoObj v) (N := SSet.hoObj n) hd hdim hfam
    φY hdistY hy hR'
  refine injective_sum_unaryClass_of_projection φY hdistY hy e d htop hz c' hc' T (fun i => ?_)
    hd' hTl
  rw [key i]
  exact hT i

end Classes

end LanglandsTheory

end
