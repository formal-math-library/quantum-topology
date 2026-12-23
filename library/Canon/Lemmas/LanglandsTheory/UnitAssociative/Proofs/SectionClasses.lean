import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.HomClasses
import Canon.Lemmas.LanglandsTheory.UnitAssociative.UnaryClasses

/-!
# Reading maps of sheaves at points joined to section points

The values of sheaves form one family over the dg points and the sheaves, so the edge of a map of
sheaves and the transport along an edge of points commute on classes, and a transport over one
algebra is bijective on classes.  So the classes at points joined to the images of one point under
sections are the homology of the restrictions there, and when the restrictions inject into a push
in a degree, so does the sum of the maps on classes at these points followed by the transports.

## Main results

* `LanglandsTheory.bijective_unaryClass_of_transport`: transports over one algebra;
* `LanglandsTheory.unaryClass_valueSquare`: maps of sheaves and transports commute;
* `LanglandsTheory.injective_sum_unaryClass`: joint injectivity at points joined to section points;
* `LanglandsTheory.unaryClass_valueEdgeAt_comp`: composites of maps of sheaves.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits
  CategoryTheory.Pretriangulated Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Koszul DerivedGeometry.Prestack InfinityFoundations

noncomputable section

namespace LanglandsTheory

section Edges

variable {k : Type u} [CommRing k]

/-- A sum of maps that read as a jointly injective sum is injective. -/
theorem injective_sum_of_read {ι : Type*} [Fintype ι] {A A' : ι → Type*} {B C : Type*}
    [AddCommMonoid B] [AddCommMonoid C] (f : ∀ i, A i → B)
    (hf : Function.Injective fun x : ∀ i, A i => ∑ i, f i (x i)) (ε : B ≃+ C)
    (θ : ∀ i, A' i → A i) (hθ : ∀ i, Function.Injective (θ i)) (r : ∀ i, A' i → C)
    (hr : ∀ i u, r i u = ε (f i (θ i u))) :
    Function.Injective fun u : ∀ i, A' i => ∑ i, r i (u i) := fun u u' h => by
  simp only [hr, ← map_sum] at h
  exact funext fun i => hθ i (congrFun (hf (ε.injective h)) i)

/-- Additive maps whose sum is injective are injective, and two of them meet only in zero. -/
theorem eq_zero_of_injective_sum {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, AddCommGroup (A i)]
    {B : Type*} [AddCommGroup B] (f : ∀ i, A i →+ B)
    (h : Function.Injective fun u : ∀ i, A i => ∑ i, f i (u i)) :
    (∀ i, Function.Injective (f i)) ∧
      ∀ i j, i ≠ j → ∀ u u', f i u = f j u' → u = 0 := by
  classical
  have hsum : ∀ i (a : A i), ∑ l, f l (Pi.single i a l) = f i a := fun i a => by
    rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same]
  refine ⟨fun i u u' huu => Pi.single_injective i (h ?_), fun i j hij u u' huu => ?_⟩
  · simpa [hsum] using huu
  · have e : Pi.single i u = Pi.single j u' := h (by simpa [hsum] using huu)
    simpa [hij] using congrFun e i

end Edges

section Transports

variable {k : Type u} [Field k] [CharZero k] {U : Prestack k}

/-- The values of sheaves have one position at every edge. -/
theorem fibre_levelEdgeMap_qcohFamily {a b : (moduleFamily k) _⦋0⦌} (φ : SSet.Edge a b)
    {z : ((dgPoints U : SSet.{u + 1}) ⊗ (QCoh U : SSet.{u + 1})) _⦋1⦌}
    (hφ : φ.edge = (qcohFamily U).app _ z) (i : Fin (vertexTuple a).index.card)
    (l : Fin (vertexTuple b).index.card) : fibre (levelEdgeMap φ).indexHom l = {i} := by
  obtain ⟨P, Q, f, hf⟩ := SemifreePair.exists_edgeOne_eq ((qcohSingle U).app _ z)
  refine fibre_levelEdgeMap_of_pair_edge φ (f := f) (hφ.trans ?_) i l
  exact (congrArg (fun g => g.app (op ⦋1⦌) z) (qcohSingle_ι U)).symm.trans
    (congrArg Subtype.val hf).symm

variable {q q' : (dgPoints U : SSet.{u + 1}) _⦋0⦌} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Transports over one algebra are bijective on classes.** -/
theorem bijective_unaryClass_of_transport (c : SSet.Edge q q')
    (hc : (dgPoints.algebra U).app _ c.edge = (DGAlgebra k).σ 0 (algebraVertex R))
    (w : (QCoh U : SSet.{u + 1}) _⦋0⦌) {a b : (moduleFamily k) _⦋0⦌} (φ : SSet.Edge a b)
    (hφ : φ.edge = (qcohFamily U).app _ (c.edge, (QCoh U : SSet.{u + 1}).σ 0 w))
    {i : Fin (vertexTuple a).index.card} {l : Fin (vertexTuple b).index.card}
    (hi : fibre (levelEdgeMap φ).indexHom l = {i}) (n : ℤ) :
    Function.Bijective (unaryClass (levelEdgeMap φ) l hi n) := by
  refine bijective_unaryClass_of_isQuasiIsoAt _ hi (isQuasiIsoAt_of_coCartesian φ ?_ ?_ hi) n
  · rw [hφ]
    exact MarkedPair.isCoCartesianEdge_sectionFamily c.edge w
  · have hA : (moduleFamilyToAlgebra k).app _ φ.edge = (DGAlgebra k).σ 0 (algebraVertex R) := by
      rw [hφ]
      refine Eq.trans ?_ hc
      exact congrArg Prod.fst (congrArg (fun g => g.app (op ⦋1⦌)
        (c.edge, (QCoh U : SSet.{u + 1}).σ 0 w)) (qcohFamily_comp_proj U))
    have ha : (moduleFamilyToAlgebra k).app _ a = algebraVertex R := by
      rw [← φ.src_eq, SSet.δ_naturality_apply, hA]
      exact SSet.δ_comp_σ_succ_apply (S := DGAlgebra k) (i := (0 : Fin 1)) _
    rw [hA, ha]

/-- **Maps of sheaves and transports commute on classes.** -/
theorem unaryClass_valueSquare (c : SSet.Edge q q') {v w : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (η : SSet.Edge v w) {A B C D : (moduleFamily k) _⦋0⦌} (f : SSet.Edge A B) (g : SSet.Edge B D)
    (f' : SSet.Edge A C) (g' : SSet.Edge C D)
    (ef : f.edge = (qcohFamily U).app _ ((dgPoints U : SSet.{u + 1}).σ 0 q, η.edge))
    (eg : g.edge = (qcohFamily U).app _ (c.edge, (QCoh U : SSet.{u + 1}).σ 0 w))
    (ef' : f'.edge = (qcohFamily U).app _ (c.edge, (QCoh U : SSet.{u + 1}).σ 0 v))
    (eg' : g'.edge = (qcohFamily U).app _ ((dgPoints U : SSet.{u + 1}).σ 0 q', η.edge))
    {i : Fin (vertexTuple A).index.card} {j : Fin (vertexTuple B).index.card}
    {j' : Fin (vertexTuple C).index.card} {l : Fin (vertexTuple D).index.card}
    (hf : fibre (levelEdgeMap f).indexHom j = {i}) (hg : fibre (levelEdgeMap g).indexHom l = {j})
    (hf' : fibre (levelEdgeMap f').indexHom j' = {i})
    (hg' : fibre (levelEdgeMap g').indexHom l = {j'})
    {n : ℤ} (ξ : ((vertexTuple A).obj i).homology n) :
    unaryClass (levelEdgeMap g) l hg n (unaryClass (levelEdgeMap f) j hf n ξ) =
      unaryClass (levelEdgeMap g') l hg' n (unaryClass (levelEdgeMap f') j' hf' n ξ) := by
  let P : SSet.{u + 1} := dgPoints U
  let K : SSet.{u + 1} := QCoh U
  let F := qcohFamily U
  have hδ : ∀ (m : Fin 3) (x : P _⦋2⦌) (z : K _⦋2⦌),
      (moduleFamily k).δ m (F.app _ (x, z)) = F.app _ (P.δ m x, K.δ m z) :=
    fun m x z => (SSet.δ_naturality_apply F m _).symm
  have hδ₀ : ∀ (m : Fin 2) (x : P _⦋1⦌) (z : K _⦋1⦌),
      (moduleFamily k).δ m (F.app _ (x, z)) = F.app _ (P.δ m x, K.δ m z) :=
    fun m x z => (SSet.δ_naturality_apply F m _).symm
  have h₁ : (P.δ 1 c.edge, K.δ 1 η.edge) = (P.δ 1 (P.σ 0 q), K.δ 1 η.edge) := Prod.ext
    (c.src_eq.trans (SSet.δ_comp_σ_succ_apply (S := P) (i := (0 : Fin 1)) q).symm) rfl
  have h₀ : (P.δ 0 c.edge, K.δ 0 η.edge) = (P.δ 0 c.edge, K.δ 0 (K.σ 0 w)) := Prod.ext rfl
    (η.tgt_eq.trans (SSet.δ_comp_σ_self_apply (S := K) (i := (0 : Fin 1)) w).symm)
  let h : SSet.Edge A D := SSet.Edge.mk (F.app _ (c.edge, η.edge))
    (((hδ₀ 1 _ _).trans ((congrArg (F.app _) h₁).trans (hδ₀ 1 _ _).symm)).trans
      ((congrArg _ ef.symm).trans f.src_eq))
    (((hδ₀ 0 _ _).trans ((congrArg (F.app _) h₀).trans (hδ₀ 0 _ _).symm)).trans
      ((congrArg _ eg.symm).trans g.tgt_eq))
  have hh := fibre_levelEdgeMap_qcohFamily h rfl i l
  have T₁ : SSet.Edge.CompStruct f g h := SSet.Edge.CompStruct.mk
    (F.app _ (P.σ 0 c.edge, K.σ 1 η.edge))
    ((hδ 2 _ _).trans (Eq.trans (congrArg (F.app _) (Prod.ext
      ((SSet.δ_comp_σ_of_gt_apply (S := P) (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide) _).trans (congrArg _ c.src_eq))
      (SSet.δ_comp_σ_succ_apply (S := K) (i := (1 : Fin 2)) _))) ef.symm))
    ((hδ 0 _ _).trans (Eq.trans (congrArg (F.app _) (Prod.ext
      (SSet.δ_comp_σ_self_apply (S := P) (i := (0 : Fin 2)) _)
      ((SSet.δ_comp_σ_of_le_apply (S := K) (i := (0 : Fin 2)) (j := (0 : Fin 1))
        (by decide) _).trans (congrArg _ η.tgt_eq)))) eg.symm))
    ((hδ 1 _ _).trans (congrArg (F.app _) (Prod.ext
      (SSet.δ_comp_σ_succ_apply (S := P) (i := (0 : Fin 2)) _)
      (SSet.δ_comp_σ_self_apply (S := K) (i := (1 : Fin 2)) _))))
  have T₂ : SSet.Edge.CompStruct f' g' h := SSet.Edge.CompStruct.mk
    (F.app _ (P.σ 1 c.edge, K.σ 0 η.edge))
    ((hδ 2 _ _).trans (Eq.trans (congrArg (F.app _) (Prod.ext
      (SSet.δ_comp_σ_succ_apply (S := P) (i := (1 : Fin 2)) _)
      ((SSet.δ_comp_σ_of_gt_apply (S := K) (i := (1 : Fin 2)) (j := (0 : Fin 1))
        (by decide) _).trans (congrArg _ η.src_eq)))) ef'.symm))
    ((hδ 0 _ _).trans (Eq.trans (congrArg (F.app _) (Prod.ext
      ((SSet.δ_comp_σ_of_le_apply (S := P) (i := (0 : Fin 2)) (j := (0 : Fin 1))
        (by decide) _).trans (congrArg _ c.tgt_eq))
      (SSet.δ_comp_σ_self_apply (S := K) (i := (0 : Fin 2)) _))) eg'.symm))
    ((hδ 1 _ _).trans (congrArg (F.app _) (Prod.ext
      (SSet.δ_comp_σ_self_apply (S := P) (i := (1 : Fin 2)) _)
      (SSet.δ_comp_σ_succ_apply (S := K) (i := (0 : Fin 2)) _))))
  exact (unaryClass_comp T₁ hf hg hh _ ξ).trans (unaryClass_comp T₂ hf' hg' hh _ ξ).symm

end Transports

section Sections

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {U Y : Prestack k} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (hy : (dgPoints.algebra Y).app _ y = algebraVertex R)

/-- The edge of the value of a map of sheaves is that of the family of all sheaves. -/
theorem valueEdgeAt_edge {v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w) :
    (valueEdgeAt hy e).edge =
      (qcohFamily Y).app _ ((dgPoints Y : SSet.{u + 1}).σ 0 y, e.edge) := by
  refine (congrArg (fun f : (QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k => f.app (op ⦋1⦌) e.edge)
    (Prestack.pointValue_incl hy)).trans (congrArg ((qcohFamily Y).app _) (Prod.ext ?_ rfl))
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (dgPoints Y : SSet.{u + 1}).map r.op y)
    (Subsingleton.elim _ _)

/-- Composite maps of sheaves act on classes by the composite. -/
theorem unaryClass_valueEdgeAt_comp {u v w : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge u v)
    (e' : SSet.Edge v w) (e'' : SSet.Edge u w)
    (h : SSet.Truncated.HomotopyCategory.homMk e.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk e'.toTruncated =
        SSet.Truncated.HomotopyCategory.homMk e''.toTruncated)
    {i : Fin (vertexTuple (valueVertexAt hy u)).index.card}
    {j : Fin (vertexTuple (valueVertexAt hy v)).index.card}
    {l : Fin (vertexTuple (valueVertexAt hy w)).index.card}
    (he : fibre (levelEdgeMap (valueEdgeAt hy e)).indexHom j = {i})
    (he' : fibre (levelEdgeMap (valueEdgeAt hy e')).indexHom l = {j})
    (he'' : fibre (levelEdgeMap (valueEdgeAt hy e'')).indexHom l = {i}) {m : ℤ}
    (ξ : ((vertexTuple (valueVertexAt hy u)).obj i).homology m) :
    unaryClass (levelEdgeMap (valueEdgeAt hy e')) l he' m
        (unaryClass (levelEdgeMap (valueEdgeAt hy e)) j he m ξ) =
      unaryClass (levelEdgeMap (valueEdgeAt hy e'')) l he'' m ξ := by
  have := (isStableCategory_qcoh Y).quasicategory
  obtain ⟨T⟩ : Nonempty (SSet.Edge.CompStruct (valueEdgeAt hy e) (valueEdgeAt hy e')
      (valueEdgeAt hy e'')) := ((InfinityCat.TwoCells.nonempty_compStruct_iff e e' e'').2 h).map
    fun T => T.map (Prestack.pointValue hy ≫ moduleCategoryIncl R)
  exact unaryClass_comp T he he' he'' _ ξ

/-- The value of a pulled back map of sheaves is that at the image point. -/
theorem valueEdgeAt_pullback (s : Y ⟶ U) {x : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hsy : (dgPointsMap s).app _ y = x) (hx : (dgPoints.algebra U).app _ x = algebraVertex R)
    {v w : (QCoh U : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w) :
    (valueEdgeAt hy (e.map (underlyingPullback s))).edge = (valueEdgeAt hx e).edge :=
  congrArg (fun f : (QCoh U : SSet.{u + 1}) ⟶ moduleFamily k => f.app (op ⦋1⦌) e.edge)
    (congrArg (· ≫ moduleCategoryIncl R) (underlyingPullback_comp_pointValue s hy hsy hx))

/-- The value of a pulled back sheaf is that at the image point. -/
theorem valueVertexAt_pullback (s : Y ⟶ U) (v : (QCoh U : SSet.{u + 1}) _⦋0⦌) :
    valueVertexAt hy ((underlyingPullback s).app _ v) =
      (qcohFamily U).app _ ((dgPointsMap s).app _ y, v) := by
  have hx : (dgPoints.algebra U).app _ ((dgPointsMap s).app _ y) = algebraVertex R :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra s) (op ⦋0⦌)) y).trans hy
  refine (congrArg (fun f : (QCoh U : SSet.{u + 1}) ⟶ moduleFamily k => f.app (op ⦋0⦌) v)
    ((congrArg (· ≫ moduleCategoryIncl R) (underlyingPullback_comp_pointValue s hy rfl hx)).trans
      (Prestack.pointValue_incl hx))).trans ?_
  refine congrArg ((qcohFamily U).app _) (Prod.ext ?_ rfl)
  exact (congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => (dgPoints U : SSet.{u + 1}).map r.op _)
    (Subsingleton.elim _ (𝟙 _))).trans (Functor.map_id_apply (dgPoints U : SSet.{u + 1}) _ _)

/-- A sheaf has a position at the value at a point. -/
theorem nonempty_position (v : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (Fin (vertexTuple (valueVertexAt hy v)).index.card) := by
  rw [show vertexTuple (valueVertexAt hy v) = (oneTuple R _).level (op ⦋0⦌) from
    congrArg (fun X : SemifreeTuple k => X.level (op ⦋0⦌)) (tupleOf_moduleCategoryIncl R _)]
  exact ⟨(0 : Fin 1)⟩

/-- The transport of the value of a sheaf to its pullback at the point. -/
theorem exists_transport_pullback {q : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hq : (dgPoints.algebra U).app _ q = algebraVertex R) (s : Y ⟶ U)
    (c : SSet.Edge q ((dgPointsMap s).app _ y)) (v : (QCoh U : SSet.{u + 1}) _⦋0⦌) :
    ∃ S : SSet.Edge (valueVertexAt hq v) (valueVertexAt hy ((underlyingPullback s).app _ v)),
      S.edge = (qcohFamily U).app _ (c.edge, (QCoh U : SSet.{u + 1}).σ 0 v) := by
  let P : SSet.{u + 1} := dgPoints U
  let K : SSet.{u + 1} := QCoh U
  let z : (P ⊗ K) _⦋1⦌ := (c.edge, K.σ 0 v)
  have h₁ : (P ⊗ K).δ 1 z = (P ⊗ K).δ 1 (P.σ 0 q, (SSet.Edge.id v).edge) := Prod.ext
    (c.src_eq.trans (SSet.δ_comp_σ_succ_apply (S := P) (i := (0 : Fin 1)) q).symm) rfl
  have h₀ : (P ⊗ K).δ 0 z = ((dgPointsMap s).app _ y, v) := Prod.ext c.tgt_eq
    (SSet.δ_comp_σ_self_apply (S := K) (i := (0 : Fin 1)) v)
  refine ⟨SSet.Edge.mk ((qcohFamily U).app _ z) ?_ ?_, rfl⟩
  · exact (SSet.δ_naturality_apply (qcohFamily U) 1 z).symm.trans ((congrArg _ h₁).trans
      ((SSet.δ_naturality_apply (qcohFamily U) 1 _).trans
        ((congrArg _ (valueEdgeAt_edge hq (SSet.Edge.id v)).symm).trans
          (valueEdgeAt hq (SSet.Edge.id v)).src_eq)))
  · exact (SSet.δ_naturality_apply (qcohFamily U) 0 z).symm.trans ((congrArg _ h₀).trans
      (valueVertexAt_pullback hy s v).symm)

/-- The image of a class under a map of simplicial sets, followed by an identification of objects,
is the class of an edge. -/
private theorem exists_hoMap_homMk_comp_eqToHom {A B : SSet.{u + 1}} (f : A ⟶ B) {v w : A _⦋0⦌}
    (η : SSet.Edge v w) {n : B _⦋0⦌}
    (h : (SSet.hoFunctor.map f).toFunctor.obj (SSet.hoObj w) = SSet.hoObj n) :
    ∃ η' : SSet.Edge (f.app _ v) n, η'.edge = f.app _ η.edge ∧
      (SSet.hoFunctor.map f).toFunctor.map (SSet.Truncated.HomotopyCategory.homMk η.toTruncated :
          SSet.hoObj v ⟶ SSet.hoObj w) ≫ eqToHom h =
        SSet.Truncated.HomotopyCategory.homMk η'.toTruncated := by
  obtain rfl : f.app _ w = n := congrArg (fun X : SSet.hoFunctor.obj B => X.as.as) h
  exact ⟨η.map f, rfl,
    (Category.comp_id _).trans (SSet.Truncated.mapHomotopyCategory_homMk _ _)⟩

/-- A pulled back class followed by an identification of objects is the class of an edge. -/
theorem exists_map_homMk_comp_eqToHom (s : Y ⟶ U) {v w : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (η : SSet.Edge v w) {n : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (h : (sheafPullback s).obj (SSet.hoObj w) =
      (SSet.hoObj n : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))) :
    ∃ η' : SSet.Edge ((underlyingPullback s).app _ v) n,
      η'.edge = (underlyingPullback s).app _ η.edge ∧
      (sheafPullback s).map (SSet.Truncated.HomotopyCategory.homMk η.toTruncated :
          (SSet.hoObj v : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ⟶ SSet.hoObj w) ≫ eqToHom h =
        SSet.Truncated.HomotopyCategory.homMk η'.toTruncated :=
  exists_hoMap_homMk_comp_eqToHom (underlyingPullback s) η h

/-- A map at a point joined to a section point is its restriction after the transport. -/
theorem unaryClass_eq_of_transports {q : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hq : (dgPoints.algebra U).app _ q = algebraVertex R) (s : Y ⟶ U)
    (c : SSet.Edge q ((dgPointsMap s).app _ y)) {v w : (QCoh U : SSet.{u + 1}) _⦋0⦌}
    (η : SSet.Edge v w) {n : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
    (η' : SSet.Edge ((underlyingPullback s).app _ v) n)
    (hη' : η'.edge = (underlyingPullback s).app _ η.edge)
    (T : SSet.Edge (valueVertexAt hq w) (valueVertexAt hy n))
    (S : SSet.Edge (valueVertexAt hq v) (valueVertexAt hy ((underlyingPullback s).app _ v)))
    (hT : T.edge = (qcohFamily U).app _ (c.edge, (QCoh U : SSet.{u + 1}).σ 0 w))
    (hS : S.edge = (qcohFamily U).app _ (c.edge, (QCoh U : SSet.{u + 1}).σ 0 v))
    {a : Fin (vertexTuple (valueVertexAt hq v)).index.card}
    {b : Fin (vertexTuple (valueVertexAt hq w)).index.card}
    {a' : Fin (vertexTuple (valueVertexAt hy ((underlyingPullback s).app _ v))).index.card}
    {d : Fin (vertexTuple (valueVertexAt hy n)).index.card}
    (hη : fibre (levelEdgeMap (valueEdgeAt hq η)).indexHom b = {a})
    (hTd : fibre (levelEdgeMap T).indexHom d = {b})
    (hSa : fibre (levelEdgeMap S).indexHom a' = {a})
    (hηy : fibre (levelEdgeMap (valueEdgeAt hy η')).indexHom d = {a'}) {m : ℤ}
    (u : ((vertexTuple (valueVertexAt hq v)).obj a).homology m) :
    unaryClass (levelEdgeMap T) d hTd m (unaryClass (levelEdgeMap (valueEdgeAt hq η)) b hη m u) =
      unaryClass (levelEdgeMap (valueEdgeAt hy η')) d hηy m
        (unaryClass (levelEdgeMap S) a' hSa m u) := by
  have hx : (dgPoints.algebra U).app _ ((dgPointsMap s).app _ y) = algebraVertex R :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra s) (op ⦋0⦌)) y).trans hy
  refine unaryClass_valueSquare c η (valueEdgeAt hq η) T S (valueEdgeAt hy η')
    (valueEdgeAt_edge hq η) hT hS ?_ hη hTd hSa hηy u
  exact ((congrArg ((Prestack.pointValue hy ≫ moduleCategoryIncl R).app _) hη').trans
    (valueEdgeAt_pullback hy s rfl hx η)).trans (valueEdgeAt_edge hx η)

variable [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (φ : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  {ι : Type} [Fintype ι] {s : ι → (Y ⟶ U)}
  {Q : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}) ⥤ SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})}
  {P : ι → (SSet.hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤
    SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))}
  (hP : ∀ i, P i = sheafPullback (s i)) (e : ∀ i, Q ⋙ P i = 𝟭 _)
  {v : (QCoh U : SSet.{u + 1}) _⦋0⦌} {N : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})}
  (η : SSet.Edge v (Q.obj N).as.as) {m : ℤ}

omit [Fintype ι] in
include φ hdist in
/-- A map at a point joined to a section point, read as the map of its restriction. -/
theorem exists_sectionClasses (m : ℤ) :
    ∃ ε : ∀ (v : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
        (c : Fin (vertexTuple (valueVertexAt hy v)).index.card),
        (valueHomologyGroup hy).obj
            ((SSet.hoObj v : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))⟦-m⟧) ≃+
          ((vertexTuple (valueVertexAt hy v)).obj c).homology m,
      ∀ {q : (dgPoints U : SSet.{u + 1}) _⦋0⦌}
        (hq : (dgPoints.algebra U).app _ q = algebraVertex R) (s : Y ⟶ U)
        (c : SSet.Edge q ((dgPointsMap s).app _ y))
        (_ : (dgPoints.algebra U).app _ c.edge = (DGAlgebra k).σ 0 (algebraVertex R))
        {v w : (QCoh U : SSet.{u + 1}) _⦋0⦌} (η : SSet.Edge v w)
        {n : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
        (h : (sheafPullback s).obj (SSet.hoObj w) =
          (SSet.hoObj n : SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})))
        (T : SSet.Edge (valueVertexAt hq w) (valueVertexAt hy n))
        (_ : T.edge = (qcohFamily U).app _ (c.edge, (QCoh U : SSet.{u + 1}).σ 0 w))
        {a : Fin (vertexTuple (valueVertexAt hq v)).index.card}
        {b : Fin (vertexTuple (valueVertexAt hq w)).index.card}
        {d : Fin (vertexTuple (valueVertexAt hy n)).index.card}
        (hη : fibre (levelEdgeMap (valueEdgeAt hq η)).indexHom b = {a})
        (hTd : fibre (levelEdgeMap T).indexHom d = {b}),
        ∃ θ : ((vertexTuple (valueVertexAt hq v)).obj a).homology m →
            (valueHomologyGroup hy).obj
              ((shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (-m)).obj
                ((sheafPullback s).obj (SSet.hoObj v))),
          Function.Injective θ ∧ ∀ u, unaryClass (levelEdgeMap T) d hTd m
              (unaryClass (levelEdgeMap (valueEdgeAt hq η)) b hη m u) =
            ε n d ((valueHomologyGroup hy).map
              ((shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (-m)).map
                ((sheafPullback s).map
                  (SSet.Truncated.HomotopyCategory.homMk η.toTruncated :
                    (SSet.hoObj v : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ⟶ SSet.hoObj w) ≫
                  eqToHom h)) (θ u)) := by
  obtain ⟨ε, hε⟩ := exists_valueHomology_shift_classes hy φ hdist m
  refine ⟨ε, fun {q} hq s c hc {v w} η {n} h T hT {a b d} hη hTd => ?_⟩
  obtain ⟨η', hη', hmap⟩ := exists_map_homMk_comp_eqToHom s η h
  obtain ⟨S, hSe⟩ := exists_transport_pullback hy hq s c v
  obtain ⟨a'⟩ := nonempty_position hy ((underlyingPullback s).app _ v)
  have hS : fibre (levelEdgeMap S).indexHom a' = {a} := fibre_levelEdgeMap_qcohFamily S hSe a a'
  have hηy := fibre_valueEdgeAt hy η' a' d
  let ζ := fun u => (ε _ a').symm (unaryClass (levelEdgeMap S) a' hS m u)
  refine ⟨ζ, (ε _ a').symm.injective.comp (bijective_unaryClass_of_transport c hc v S hSe hS m).1,
    fun u => ?_⟩
  have h₁ := hε η' a' d hηy (ζ u)
  have h₂ : ε _ a' (ζ u) = unaryClass (levelEdgeMap S) a' hS m u := (ε _ a').apply_symm_apply _
  rw [h₂, ← unaryClass_eq_of_transports hy hq s c η η' hη' T S hT hSe hη hTd hS hηy u] at h₁
  exact h₁.symm.trans (congrArg (fun f => ε n d ((valueHomologyGroup hy).map
    ((shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (-m)).map f) (ζ u))) hmap.symm)

include φ hdist hP in
/-- **Joint injectivity at points joined to section points.**  When the restrictions along sections
inject in degree `m` into the target at a point, so does the sum of the maps on classes of degree
`m` of the map at points joined to the section points over one algebra, each followed by the
transport to the point. -/
theorem injective_sum_unaryClass
    (hinj : Function.Injective fun x : ∀ i, (valueHomologyGroup hy).obj
        (((P i).obj (SSet.hoObj v))⟦-m⟧) =>
      ∑ i, (valueHomologyGroup hy).map ((shiftFunctor _ (-m)).map ((P i).map
        (SSet.Truncated.HomotopyCategory.homMk η.toTruncated :
          (SSet.hoObj v : SSet.hoFunctor.obj (QCoh U : SSet.{u + 1})) ⟶ Q.obj N) ≫
        eqToHom (CategoryTheory.Functor.congr_obj (e i) N))) (x i))
    {q : ι → (dgPoints U : SSet.{u + 1}) _⦋0⦌}
    (hq : ∀ i, (dgPoints.algebra U).app _ (q i) = algebraVertex R)
    (c : ∀ i, SSet.Edge (q i) ((dgPointsMap (s i)).app _ y))
    (hc : ∀ i, (dgPoints.algebra U).app _ (c i).edge = (DGAlgebra k).σ 0 (algebraVertex R))
    (T : ∀ i, SSet.Edge (valueVertexAt (hq i) (Q.obj N).as.as) (valueVertexAt hy N.as.as))
    (hT : ∀ i, (T i).edge =
      (qcohFamily U).app _ ((c i).edge, (QCoh U : SSet.{u + 1}).σ 0 (Q.obj N).as.as))
    {a : ∀ i, Fin (vertexTuple (valueVertexAt (hq i) v)).index.card}
    {b : ∀ i, Fin (vertexTuple (valueVertexAt (hq i) (Q.obj N).as.as)).index.card}
    {d : Fin (vertexTuple (valueVertexAt hy N.as.as)).index.card}
    (hη : ∀ i, fibre (levelEdgeMap (valueEdgeAt (hq i) η)).indexHom (b i) = {a i})
    (hTd : ∀ i, fibre (levelEdgeMap (T i)).indexHom d = {b i}) :
    Function.Injective fun u : ∀ i, ((vertexTuple (valueVertexAt (hq i) v)).obj (a i)).homology m =>
      ∑ i, unaryClass (levelEdgeMap (T i)) d (hTd i) m
        (unaryClass (levelEdgeMap (valueEdgeAt (hq i) η)) (b i) (hη i) m (u i)) := by
  obtain rfl : P = fun i => sheafPullback (s i) := funext hP
  obtain ⟨ε, hε⟩ := exists_sectionClasses (U := U) hy φ hdist m
  choose θ hθ hread using fun i =>
    hε (hq i) (s i) (c i) (hc i) η (CategoryTheory.Functor.congr_obj (e i) N) (T i) (hT i) (hη i)
      (hTd i)
  exact injective_sum_of_read _ hinj (ε N.as.as d) θ hθ _ hread

end Sections

end LanglandsTheory

end
