import Canon.Lemmas.AlgebraicGeometry.SeparatedEqualiserIdeal
import Canon.Lemmas.LanglandsSpectral.RK1.PathPoints.Algebra
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Points over the algebra of paths

A graph of reduced algebras with points of a separated scheme at the vertices, agreeing along the
edges, has a point over its algebra of paths: near each vertex it is the point there.  Its values
at the vertices are the given points and along an edge it is constant.

## Main results

* `LanglandsSpectral.eq_of_jointly_injective`: points agreeing after a jointly injective family
  agree;
* `LanglandsSpectral.exists_pathPoint`: the point, with its values.
-/

universe u

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

open AlgebraicGeometry

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

/-- The points of a scheme over an algebra. -/
abbrev AlgPoint (X : Over (Spec (CommRingCat.of k))) (A : CommAlgCat.{u} k) :=
  (algSpec (CommRingCat.of k)).obj (op A) ⟶ X

/-- A point moved along a map of algebras. -/
abbrev AlgPoint.map {A B : CommAlgCat.{u} k} (p : AlgPoint X A) (h : A ⟶ B) : AlgPoint X B :=
  (algSpec (CommRingCat.of k)).map h.op ≫ p

omit [IsSeparated X.hom] in
/-- Points map functorially along composites. -/
theorem AlgPoint.map_map {A B C : CommAlgCat.{u} k} (p : AlgPoint X A) (h : A ⟶ B) (h' : B ⟶ C) :
    (p.map h).map h' = p.map (h ≫ h') := by
  rw [AlgPoint.map, AlgPoint.map, AlgPoint.map, op_comp, Functor.map_comp, Category.assoc]

omit [IsSeparated X.hom] in
/-- The identity fixes each point. -/
theorem AlgPoint.map_id {A : CommAlgCat.{u} k} (p : AlgPoint X A) : p.map (𝟙 A) = p := by
  rw [AlgPoint.map, op_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **Points of a separated scheme that agree after a jointly injective family agree.** -/
theorem eq_of_jointly_injective {A : CommAlgCat.{u} k} {ι : Type*} {B : ι → CommAlgCat.{u} k}
    (h : ∀ i, A ⟶ B i) (hinj : ∀ a : A, (∀ i, (h i).hom a = 0) → a = 0) {p q : AlgPoint X A}
    (he : ∀ i, p.map (h i) = q.map (h i)) : p = q := by
  obtain ⟨K, hK⟩ := exists_ideal_forall_map_comp_eq_iff p q
  have h₀ : p.map (𝟙 A) = q.map (𝟙 A) :=
    (hK A (𝟙 A)).2 fun a ha => hinj a fun i => (hK (B i) (h i)).1 (he i) ha
  rwa [p.map_id, q.map_id] at h₀

variable (G : AlgGraph k)

/-- The algebra of paths as an object. -/
abbrev pathObj : CommAlgCat.{u} k :=
  CommAlgCat.of k G.pathAlgebra

/-- The functions near a vertex. -/
abbrev nearObj (v : G.vertices) : CommAlgCat.{u} k :=
  CommAlgCat.of k (Localization.Away (G.bump v 1))

variable {G} (p : ∀ v, AlgPoint X (G.vertexAlg v))

/-- The point of a vertex near it. -/
abbrev nearPoint (v : G.vertices) : AlgPoint X (nearObj G v) :=
  (p v).map (CommAlgCat.ofHom (G.bumpHom v))

omit [IsSeparated X.hom] in
/-- A map killing no bump composes with the map of a vertex as its restriction. -/
theorem comp_bumpHom {S : CommAlgCat.{u} k} (g : pathObj G ⟶ S) (v : G.vertices)
    (gv : nearObj G v ⟶ S) (hg : CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _) ≫ gv = g)
    (j : G.vertexAlg v ⟶ S) (hj : ∀ x, g.hom (G.bump v x) = g.hom (G.bump v 1) * j.hom x) :
    CommAlgCat.ofHom (G.bumpHom v) ≫ gv = j := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  change gv.hom (algebraMap G.pathAlgebra _ (G.bump v x) *
    IsLocalization.Away.invSelf (G.bump v 1)) = j.hom x
  have hx : ∀ z, gv.hom (algebraMap G.pathAlgebra _ z) = g.hom z := fun z =>
    ConcreteCategory.congr_hom hg z
  rw [map_mul, hx, hj, mul_comm (g.hom _), mul_assoc, ← hx, ← map_mul,
    IsLocalization.Away.mul_invSelf, map_one, mul_one]

variable (G) in
/-- The map to the functions near a vertex. -/
abbrev toNear (v : G.vertices) : pathObj G ⟶ nearObj G v :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k G.pathAlgebra (Localization.Away (G.bump v 1)))

variable (G) in
/-- The constant paths along an edge. -/
abbrev constantPaths (e : G.edges) :
    G.edgeAlg e ⟶ CommAlgCat.of k (Polynomial (G.edgeAlg e)) :=
  CommAlgCat.ofHom (Polynomial.CAlgHom : G.edgeAlg e →ₐ[k] Polynomial (G.edgeAlg e))

/-- Points over the zero algebra agree. -/
theorem eq_of_subsingleton {S : CommAlgCat.{u} k} [Subsingleton S] (q q' : AlgPoint X S) :
    q = q' :=
  eq_of_jointly_injective (B := fun _ : PEmpty.{1} => S) (fun i => i.elim)
    (fun a _ => Subsingleton.elim a 0) fun i => i.elim

omit [IsSeparated X.hom] in
/-- A map inverting an element extends to the functions near where it does not vanish. -/
theorem exists_comp_away {x : G.pathAlgebra} {S : CommAlgCat.{u} k} (g : pathObj G ⟶ S)
    (hx : IsUnit (g.hom x)) : ∃ g' : CommAlgCat.of k (Localization.Away x) ⟶ S,
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k G.pathAlgebra (Localization.Away x)) ≫ g' = g := by
  let g₀ : Localization.Away x →+* S := IsLocalization.Away.lift x (g := g.hom.toRingHom) hx
  have h₀ : ∀ r : G.pathAlgebra, g₀ (algebraMap _ (Localization.Away x) r) = g.hom r := fun r =>
    IsLocalization.Away.lift_eq x hx r
  have hc : ∀ c : k, g₀ (algebraMap k (Localization.Away x) c) = algebraMap k S c := fun c =>
    (congrArg g₀ (IsScalarTower.algebraMap_apply k G.pathAlgebra (Localization.Away x) c)).trans
      ((h₀ _).trans (g.hom.commutes c))
  exact ⟨CommAlgCat.ofHom ⟨g₀, hc⟩, CommAlgCat.hom_ext (AlgHom.ext h₀)⟩

/-- In a reduced ring what vanishes where a function does not vanish is killed by the function. -/
theorem mul_eq_zero_of_away {R : Type u} [CommRing R] [_root_.IsReduced R] {a b : R}
    (h : algebraMap R (Localization.Away b) a = 0) : a * b = 0 := by
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers b) (Localization.Away b) a).1 h
  refine IsReduced.eq_zero _ ⟨m + 1, ?_⟩
  rw [mul_pow, pow_succ' a, pow_succ b]
  linear_combination a ^ m * b * hm

/-- Two maps out of a basic open and out of another agree on their intersection if they agree on
the localisation at the product. -/
theorem pullback_fst_comp_eq_of_away {R S T L : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing L] [Algebra R S] [Algebra R T] [Algebra R L] (s t : R) [IsLocalization.Away s S]
    [IsLocalization.Away t T] [IsLocalization.Away (s * t) L] {Y : Scheme.{u}}
    (a : Spec (CommRingCat.of S) ⟶ Y) (b : Spec (CommRingCat.of T) ⟶ Y) (l : S →+* L)
    (r : T →+* L) (hl : l.comp (algebraMap R S) = algebraMap R L)
    (hr : r.comp (algebraMap R T) = algebraMap R L)
    (h : Spec.map (CommRingCat.ofHom l) ≫ a = Spec.map (CommRingCat.ofHom r) ≫ b) :
    pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R S)))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) ≫ a = pullback.snd _ _ ≫ b := by
  have : IsLocalization.Away (algebraMap R S t) (S ⊗[R] T) := by
    have hT := IsLocalization.tensor (R := R) (S := S) T (Submonoid.powers t)
    rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at hT
  have : IsLocalization.Away (s * t) (S ⊗[R] T) :=
    IsLocalization.Away.mul' S (S ⊗[R] T) s t
  let e : L ≃ₐ[R] S ⊗[R] T := IsLocalization.algEquiv (Submonoid.powers (s * t)) L (S ⊗[R] T)
  have hl' : (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] T) =
      (e : L →+* S ⊗[R] T).comp l :=
    IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun x => by
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply l, hl]
      exact ((Algebra.TensorProduct.includeLeft : S →ₐ[R] S ⊗[R] T).commutes x).trans
        (e.commutes x).symm)
  have hr' : ((Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T) : T →+* S ⊗[R] T) =
      (e : L →+* S ⊗[R] T).comp r :=
    IsLocalization.ringHom_ext (Submonoid.powers t) (RingHom.ext fun x => by
      simp only [RingHom.comp_apply]
      rw [← RingHom.comp_apply r, hr]
      exact ((Algebra.TensorProduct.includeRight : T →ₐ[R] S ⊗[R] T).commutes x).trans
        (e.commutes x).symm)
  refine (cancel_epi (pullbackSpecIso R S T).inv).1 ?_
  refine (pullbackSpecIso_inv_fst_assoc R S T _).trans
    (Eq.trans ?_ (pullbackSpecIso_inv_snd_assoc R S T _).symm)
  refine (congrArg (fun q => Spec.map (CommRingCat.ofHom q) ≫ a) hl').trans (Eq.trans ?_
    (congrArg (fun q => Spec.map (CommRingCat.ofHom q) ≫ b) hr').symm)
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, h]

omit [IsSeparated X.hom] in
/-- A unit bump is not zero. -/
theorem subsingleton_of_bump_eq_zero {S : CommAlgCat.{u} k} {g : pathObj G ⟶ S} {v : G.vertices}
    {gv : nearObj G v ⟶ S} (hg : toNear G v ≫ gv = g) (h : g.hom (G.bump v 1) = 0) :
    Subsingleton S := by
  have hu : IsUnit (g.hom (G.bump v 1)) := by
    rw [← hg]
    exact (IsLocalization.Away.algebraMap_isUnit (G.bump v 1)).map gv.hom
  rw [h, isUnit_zero_iff] at hu
  exact subsingleton_of_zero_eq_one hu

/-- Near a vertex, at a vertex. -/
theorem nearPoint_map_vertex {S : CommAlgCat.{u} k} {v w : G.vertices} {gv : nearObj G v ⟶ S}
    (l : G.vertexAlg w ⟶ S) (hg : toNear G v ≫ gv = CommAlgCat.ofHom (G.vertexProj w) ≫ l) :
    (nearPoint p v).map gv = (p w).map l := by
  obtain rfl | h := eq_or_ne w v
  · rw [nearPoint, AlgPoint.map_map, comp_bumpHom _ w gv hg l fun x => ?_]
    change l.hom (G.vertexProj w (G.bump w x)) =
      l.hom (G.vertexProj w (G.bump w 1)) * l.hom x
    rw [AlgGraph.vertexProj_bump, AlgGraph.vertexProj_bump, ← map_mul]
    exact congrArg _ (show G.atVertex w x w = G.atVertex w 1 w * x by simp)
  · have := subsingleton_of_bump_eq_zero hg (by
      change l.hom (G.vertexProj w (G.bump v 1)) = 0
      rw [AlgGraph.vertexProj_bump]
      exact (congrArg _ (Pi.single_eq_of_ne h _)).trans (map_zero l.hom))
    exact eq_of_subsingleton _ _

/-- Near a vertex, along an edge. -/
theorem nearPoint_map_edge (hp : ∀ e, (p (G.src e)).map (G.srcHom e) = (p (G.tgt e)).map
    (G.tgtHom e))
    {S : CommAlgCat.{u} k} {v : G.vertices} {e : G.edges} {gv : nearObj G v ⟶ S}
    (l : CommAlgCat.of k (Polynomial (G.edgeAlg e)) ⟶ S)
    (hg : toNear G v ≫ gv = CommAlgCat.ofHom (G.edgeProj e) ≫ l) :
    (nearPoint p v).map gv = ((p (G.src e)).map (G.srcHom e)).map (constantPaths G e ≫ l) := by
  have hl : ∀ x, (CommAlgCat.ofHom (G.edgeProj e) ≫ l).hom (G.bump v x) =
      l.hom ((1 - Polynomial.X) *
          Polynomial.C ((G.srcHom e).hom (G.atVertex v x (G.src e))) +
        Polynomial.X * Polynomial.C ((G.tgtHom e).hom (G.atVertex v x (G.tgt e)))) := fun x =>
    congrArg l.hom (G.edgeProj_bump v e x)
  obtain h | h := eq_or_ne (G.src e) v
  · subst h
    rw [nearPoint, AlgPoint.map_map,
      comp_bumpHom _ _ gv hg (G.srcHom e ≫ constantPaths G e ≫ l) fun x => ?_,
      ← AlgPoint.map_map]
    rw [hl, hl]
    change _ = _ * l.hom (Polynomial.C ((G.srcHom e).hom x))
    rw [← map_mul]
    simp [(G.src_ne_tgt e).symm]
  obtain h' | h' := eq_or_ne (G.tgt e) v
  · subst h'
    rw [nearPoint, AlgPoint.map_map,
      comp_bumpHom _ _ gv hg (G.tgtHom e ≫ constantPaths G e ≫ l) fun x => ?_,
      ← AlgPoint.map_map, hp]
    rw [hl, hl]
    change _ = _ * l.hom (Polynomial.C ((G.tgtHom e).hom x))
    rw [← map_mul]
    simp [G.src_ne_tgt e]
  have := subsingleton_of_bump_eq_zero hg (by
    rw [hl]
    simp [h, h'])
  exact eq_of_subsingleton _ _

variable (G) in
/-- The functions near two vertices. -/
abbrev bothObj (v w : G.vertices) : CommAlgCat.{u} k :=
  CommAlgCat.of k (Localization.Away (G.bump v 1 * G.bump w 1))

variable (G) in
/-- The map to the functions near two vertices. -/
abbrev toBoth (v w : G.vertices) : pathObj G ⟶ bothObj G v w :=
  CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k G.pathAlgebra (Localization.Away (G.bump v 1 * G.bump w 1)))

variable (G) in
/-- Where a bump does not vanish and every vertex and edge is reduced, the values determine a
function near two vertices. -/
theorem exists_family_near (hB : ∀ e, _root_.IsReduced (G.edgeAlg e))
    (hA : ∀ v, _root_.IsReduced (G.vertexAlg v)) (v w : G.vertices) :
    ∃ (S : G.vertices ⊕ G.edges → CommAlgCat.{u} k) (g' : ∀ i, bothObj G v w ⟶ S i),
      (∀ z : bothObj G v w, (∀ i, (g' i).hom z = 0) → z = 0) ∧
      (∀ a, ∃ l, toBoth G v w ≫ g' (.inl a) = CommAlgCat.ofHom (G.vertexProj a) ≫ l) ∧
      ∀ e, ∃ l, toBoth G v w ≫ g' (.inr e) = CommAlgCat.ofHom (G.edgeProj e) ≫ l := by
  let x := G.bump v 1 * G.bump w 1
  let S : G.vertices ⊕ G.edges → CommAlgCat.{u} k := Sum.elim
    (fun a => CommAlgCat.of k (Localization.Away (G.vertexProj a x)))
    (fun e => CommAlgCat.of k (Localization.Away (G.edgeProj e x)))
  let g : ∀ i, pathObj G ⟶ S i
    | .inl a => CommAlgCat.ofHom (G.vertexProj a) ≫ CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k (G.vertexAlg a) (Localization.Away (G.vertexProj a x)))
    | .inr e => CommAlgCat.ofHom (G.edgeProj e) ≫ CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k (Polynomial (G.edgeAlg e)) (Localization.Away (G.edgeProj e x)))
  have hunit : ∀ i, IsUnit ((g i).hom x)
    | .inl a => IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (G.vertexProj a x))
        (G.vertexProj a x)
    | .inr e => IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (G.edgeProj e x))
        (G.edgeProj e x)
  choose g' hg' using fun i => exists_comp_away (g i) (hunit i)
  refine ⟨S, g', fun z hz => ?_, fun a => ⟨_, hg' (.inl a)⟩, fun e => ⟨_, hg' (.inr e)⟩⟩
  obtain ⟨⟨r, c⟩, hc⟩ := IsLocalization.surj (Submonoid.powers x) z
  have hz' : ∀ i, (g i).hom r = 0 := fun i => by
    rw [← hg' i]
    change (g' i).hom (algebraMap G.pathAlgebra (Localization.Away x) r) = 0
    rw [← hc, map_mul, hz i, zero_mul]
  have hr0 : r * x = 0 := G.ext_proj
    (fun a => by
      rw [map_mul, map_zero]
      have := hA a
      exact mul_eq_zero_of_away (hz' (.inl a)))
    (fun e => by
      rw [map_mul, map_zero]
      have := hB e
      have : _root_.IsReduced (Polynomial (G.edgeAlg e)) :=
        ⟨fun y hy => Polynomial.ext fun n => (hB e).eq_zero _ (Polynomial.isNilpotent_iff.1 hy n)⟩
      exact mul_eq_zero_of_away (hz' (.inr e)))
  refine (IsLocalization.map_units (Localization.Away x) c).mul_left_eq_zero.1 (hc.trans ?_)
  exact (IsLocalization.map_eq_zero_iff (Submonoid.powers x) _ r).2
    ⟨⟨_, 1, pow_one _⟩, (mul_comm _ _).trans hr0⟩

variable (G) in
/-- The maps from the functions near either vertex to those near both. -/
theorem exists_toBoth (v w : G.vertices) :
    ∃ (gv : nearObj G v ⟶ bothObj G v w) (gw : nearObj G w ⟶ bothObj G v w),
      toNear G v ≫ gv = toBoth G v w ∧ toNear G w ≫ gw = toBoth G v w := by
  have h : IsUnit ((toBoth G v w).hom (G.bump v 1) * (toBoth G v w).hom (G.bump w 1)) := by
    rw [← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit (G.bump v 1 * G.bump w 1)
  obtain ⟨gv, hv⟩ := exists_comp_away (toBoth G v w) (isUnit_of_mul_isUnit_left h)
  obtain ⟨gw, hw⟩ := exists_comp_away (toBoth G v w) (isUnit_of_mul_isUnit_right h)
  exact ⟨gv, gw, hv, hw⟩

/-- The points near two vertices agree on both. -/
theorem nearPoint_map_both (hB : ∀ e, _root_.IsReduced (G.edgeAlg e))
    (hA : ∀ v, _root_.IsReduced (G.vertexAlg v))
    (hp : ∀ e, (p (G.src e)).map (G.srcHom e) = (p (G.tgt e)).map (G.tgtHom e))
    {v w : G.vertices} (gv : nearObj G v ⟶ bothObj G v w) (gw : nearObj G w ⟶ bothObj G v w)
    (hv : toNear G v ≫ gv = toBoth G v w) (hw : toNear G w ≫ gw = toBoth G v w) :
    (nearPoint p v).map gv = (nearPoint p w).map gw := by
  obtain ⟨S, g', hinj, hl, hle⟩ := exists_family_near G hB hA v w
  refine eq_of_jointly_injective g' hinj fun i => ?_
  refine (AlgPoint.map_map (nearPoint p v) gv (g' i)).trans
    (Eq.trans ?_ (AlgPoint.map_map (nearPoint p w) gw (g' i)).symm)
  have hv' : toNear G v ≫ gv ≫ g' i = toBoth G v w ≫ g' i := by rw [← Category.assoc, hv]
  have hw' : toNear G w ≫ gw ≫ g' i = toBoth G v w ≫ g' i := by rw [← Category.assoc, hw]
  match i with
  | .inl a =>
    obtain ⟨l, hl⟩ := hl a
    exact (nearPoint_map_vertex p l (hv'.trans hl)).trans
      (nearPoint_map_vertex p l (hw'.trans hl)).symm
  | .inr e =>
    obtain ⟨l, hle⟩ := hle e
    exact (nearPoint_map_edge p hp l (hv'.trans hle)).trans
      (nearPoint_map_edge p hp l (hw'.trans hle)).symm

omit [IsSeparated X.hom] in
/-- A bump is one at its vertex. -/
theorem vertexProj_bump_one (v : G.vertices) : G.vertexProj v (G.bump v 1) = 1 := by
  simp [AlgGraph.vertexProj_bump]

/-- A point that near each vertex is the point there takes that value at the vertex. -/
theorem map_vertexProj {P : AlgPoint X (pathObj G)} (hP : ∀ v, P.map (toNear G v) = nearPoint p v)
    (v : G.vertices) : P.map (CommAlgCat.ofHom (G.vertexProj v)) = p v := by
  obtain ⟨gv, hg⟩ := exists_comp_away (x := G.bump v 1) (CommAlgCat.ofHom (G.vertexProj v))
    (by change IsUnit (G.vertexProj v (G.bump v 1)); rw [vertexProj_bump_one]; exact isUnit_one)
  refine (congrArg P.map hg.symm).trans ?_
  rw [← AlgPoint.map_map, hP]
  exact (nearPoint_map_vertex p _ (hg.trans (Category.comp_id _).symm)).trans (p v).map_id

/-- A point that near each vertex is the point there is constant along an edge. -/
theorem map_edgeProj (hB : ∀ e, _root_.IsReduced (G.edgeAlg e))
    (hp : ∀ e, (p (G.src e)).map (G.srcHom e) = (p (G.tgt e)).map (G.tgtHom e))
    {P : AlgPoint X (pathObj G)} (hP : ∀ v, P.map (toNear G v) = nearPoint p v) (e : G.edges) :
    P.map (CommAlgCat.ofHom (G.edgeProj e)) =
      ((p (G.src e)).map (G.srcHom e)).map (constantPaths G e) := by
  let f : Bool → Polynomial (G.edgeAlg e) := fun i => cond i Polynomial.X (1 - Polynomial.X)
  let S : Bool → CommAlgCat.{u} k := fun i => CommAlgCat.of k (Localization.Away (f i))
  let l : ∀ i, CommAlgCat.of k (Polynomial (G.edgeAlg e)) ⟶ S i := fun i =>
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Polynomial (G.edgeAlg e)) (Localization.Away (f i)))
  refine eq_of_jointly_injective l (fun a ha => ?_) fun i => ?_
  · have := hB e
    have : _root_.IsReduced (Polynomial (G.edgeAlg e)) :=
      ⟨fun x hx => Polynomial.ext fun n => (hB e).eq_zero _ (Polynomial.isNilpotent_iff.1 hx n)⟩
    have key : ∀ i, a * f i = 0 := fun i => mul_eq_zero_of_away (ha i)
    have h₁ : a * Polynomial.X = 0 := key true
    have h₂ : a * (1 - Polynomial.X) = 0 := key false
    exact (mul_one a).symm.trans (by linear_combination h₁ + h₂)
  · have hφ : G.edgeProj e (G.bump (cond i (G.tgt e) (G.src e)) 1) = f i := by
      cases i <;> simp [f, AlgGraph.edgeProj_bump, G.src_ne_tgt e, (G.src_ne_tgt e).symm]
    obtain ⟨gv, hg⟩ := exists_comp_away (x := G.bump (cond i (G.tgt e) (G.src e)) 1)
      (CommAlgCat.ofHom (G.edgeProj e) ≫ l i)
      (by
        change IsUnit (algebraMap _ (Localization.Away (f i))
          (G.edgeProj e (G.bump (cond i (G.tgt e) (G.src e)) 1)))
        rw [hφ]
        exact IsLocalization.Away.algebraMap_isUnit _)
    refine (AlgPoint.map_map P _ (l i)).trans ((congrArg P.map hg.symm).trans ?_)
    rw [← AlgPoint.map_map, hP]
    exact (nearPoint_map_edge p hp _ hg).trans (AlgPoint.map_map _ _ _).symm

/-- **The point over the algebra of paths.** -/
theorem exists_pathPoint (hB : ∀ e, _root_.IsReduced (G.edgeAlg e))
    (hA : ∀ v, _root_.IsReduced (G.vertexAlg v))
    (hp : ∀ e, (p (G.src e)).map (G.srcHom e) = (p (G.tgt e)).map (G.tgtHom e)) :
    ∃ P : AlgPoint X (pathObj G),
      (∀ v, P.map (CommAlgCat.ofHom (G.vertexProj v)) = p v) ∧
      ∀ e, P.map (CommAlgCat.ofHom (G.edgeProj e)) =
        ((p (G.src e)).map (G.srcHom e)).map (constantPaths G e) := by
  have hs : Ideal.span (Set.range fun v => G.bump v 1) = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (G.sum_bump ▸ sum_mem fun v _ =>
      Ideal.subset_span ⟨v, rfl⟩)
  let 𝒰 : (Spec (CommRingCat.of G.pathAlgebra)).OpenCover :=
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of G.pathAlgebra)
      (fun v => G.bump v 1) hs).openCover
  have hf : ∀ v w, pullback.fst (𝒰.f v) (𝒰.f w) ≫ (nearPoint p v).left =
      pullback.snd _ _ ≫ (nearPoint p w).left := fun v w => by
    obtain ⟨gv, gw, hv, hw⟩ := exists_toBoth G v w
    exact pullback_fst_comp_eq_of_away (L := Localization.Away (G.bump v 1 * G.bump w 1))
      (G.bump v 1) (G.bump w 1) _ _ gv.hom.toRingHom gw.hom.toRingHom
      (RingHom.ext fun r => ConcreteCategory.congr_hom hv r)
      (RingHom.ext fun r => ConcreteCategory.congr_hom hw r)
      (congrArg CommaMorphism.left (nearPoint_map_both p hB hA hp gv gw hv hw))
  obtain ⟨P, hP⟩ : ∃ P : AlgPoint X (pathObj G), ∀ v, P.map (toNear G v) = nearPoint p v := by
    refine ⟨Over.homMk (𝒰.glueMorphisms (fun v => (nearPoint p v).left) hf)
      (Scheme.Cover.hom_ext 𝒰 _ _ fun v => ?_), fun v => Over.OverMorphism.ext ?_⟩
    · refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ X.hom) (Scheme.Cover.ι_glueMorphisms 𝒰 _ hf v)).trans ?_)
      refine (Over.w (nearPoint p v)).trans ?_
      exact (Over.w ((algSpec (CommRingCat.of k)).map (toNear G v).op)).symm
    · exact Scheme.Cover.ι_glueMorphisms 𝒰 _ hf v
  exact ⟨P, fun v => map_vertexProj p hP v, fun e => map_edgeProj p hB hp hP e⟩

end LanglandsSpectral

end
