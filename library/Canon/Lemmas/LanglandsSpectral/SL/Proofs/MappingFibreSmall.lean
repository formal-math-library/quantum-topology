import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorFibre
import Canon.Lemmas.InfinityCat.SectionsSmall.SectionClasses
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Fibres of mapping objects with a small local part

Let `Z` be a left fibration with small fillers over a quasicategory `A` with small fillers, whose
fibres have small sets of classes of objects.  The maps over `A` from a simplicial set with small
sets of simplices to `Z` form a quasicategory with small fillers and a small set of classes of
objects.  The fibre at `x` of the mapping object into the base change of `Z` is the simplicial set
of maps out of the triples at `x`; when `Z` is local along the inclusion of a small part of the
triples, it has small fillers and a small set of classes of objects as well.

See more: Lurie, *Higher topos theory*, Proposition 5.4.4.3.

## Main results

* `LanglandsSpectral.hasSmallFillers_mapOver`
* `LanglandsSpectral.exists_small_classes_mapOver`
* `LanglandsSpectral.hasSmallFillers_and_classes_fibre_mappingFibration`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {K A Z : SSet.{u}} {q : Z ⟶ A}

/-- The maps over the base are the fibre of composition between the simplicial sets of maps. -/
theorem exists_iso_mapOver_fibre (j : K ⟶ A) (q : Z ⟶ A) :
    ∃ s : ((ihom K).obj A) _⦋0⦌,
      Nonempty (InfinityCat.mapOver j q ≅ (fibre ((ihom K).map q) s : SSet.{u})) := by
  let s : ((ihom K).obj A) _⦋0⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ j))
  have hs : SSet.homOfVertex s = j := by
    rw [SSet.homOfVertex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
      lift_fst_assoc, Category.id_comp]
  let F : ((ihom K).obj Z).Subcomplex := fibre ((ihom K).map q) s
  have hF : MonoidalClosed.uncurry F.ι ≫ q = fst K (F : SSet.{u}) ≫ j := by
    rw [← MonoidalClosed.uncurry_natural_right, fibre_ι_comp, uncurry_const_homOfVertex, hs]
  refine ⟨s, ⟨{
    hom := Subcomplex.lift (MonoidalClosed.curry (mapOver.ev j q)) (range_le_fibre _ _ _ (by
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, mapOver.ev_comp,
        uncurry_const_homOfVertex, hs]))
    inv := mapOver.curry j q (MonoidalClosed.uncurry F.ι) hF
    hom_inv_id := mapOver.hom_ext _ _ (by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
        ← MonoidalClosed.uncurry_natural_left, Subcomplex.lift_ι, MonoidalClosed.uncurry_curry,
        MonoidalCategory.whiskerLeft_id, Category.id_comp])
    inv_hom_id := by
      rw [← cancel_mono F.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        mapOver.whiskerLeft_curry_ev] }⟩⟩

/-- Maps over the base from a simplicial set with small sets of simplices into a left fibration
with small fillers have small fillers. -/
theorem hasSmallFillers_mapOver [Quasicategory A] (hA : HasSmallFillers.{w} A)
    (hq : leftFibrations q) (hZ : HasSmallFillers.{w} Z) (hK : ∀ d, Small.{w} (K.obj d))
    (j : K ⟶ A) : HasSmallFillers.{w} (InfinityCat.mapOver j q) := by
  have := hq.innerFibration
  have : Quasicategory Z := quasicategory_of_innerFibration q
  obtain ⟨s, ⟨e⟩⟩ := exists_iso_mapOver_fibre j q
  exact HasSmallFillers.of_iso e (hasSmallFillers_functorFibre q hZ hA hK s)

/-- In a left fibration with small sets of classes over a vertex, a small set of points over the
vertex starts vertical edges to all of them. -/
theorem exists_small_vertical_points [Quasicategory A] (hA : HasSmallFillers.{w} A)
    (hq : leftFibrations q) (a : A _⦋0⦌) (S : Set (Z _⦋0⦌)) [Small.{w} S]
    (hS : ∀ z, q.app _ z = a → ∃ s ∈ S, ∃ e : Edge s z, IsInvertibleEdge e) :
    ∃ P : Set (Z _⦋0⦌), Small.{w} P ∧ (∀ y ∈ P, q.app _ y = a) ∧
      ∀ z, q.app _ z = a → ∃ y ∈ P, ∃ ε : Edge y z, q.app _ ε.edge = A.σ 0 a := by
  let W : Over A := Over.mk q
  have hW : leftFibrations W.hom := hq
  have : ∀ s : S, Small.{w} (hoObj (q.app _ s.1) ⟶ hoObj a) := fun s =>
    hA.small_hom (q.app _ s.1) a
  choose p hp using fun s : S => exists_fibre_point (W := W) s.1 (rfl : q.app _ s.1 = _)
  choose y hy using fun c : Σ s : S, hoObj (q.app _ s.1) ⟶ hoObj a =>
    Transports.exists_right hW c.2 (p c.1)
  refine ⟨Set.range fun c => (pullback.fst _ _ : _ ⟶ W.left).app _ (y c), small_range _, ?_,
    fun z hz => ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact hom_app_fst (y c)
  obtain ⟨s, hs, e, -⟩ := hS z hz
  obtain ⟨zp, hzp⟩ := exists_fibre_point (W := W) z hz
  let g : Edge (q.app _ s) a := (e.map q).ofEq rfl hz
  let c : Σ s : S, hoObj (q.app _ s.1) ⟶ hoObj a := ⟨⟨s, hs⟩, edgeClass g⟩
  have hz' : Transports (W := W) (edgeClass g) (p ⟨s, hs⟩) zp :=
    Transports.of_edge g (e.ofEq (hp ⟨s, hs⟩).symm hzp.symm) rfl
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW a
  obtain ⟨δ⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ ((hy c).π₀_mk_eq hW hz')
  refine ⟨_, ⟨c, rfl⟩, (δ.map (pullback.fst _ _)).ofEq rfl hzp, ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := W.hom)
    (g := SSet.const (X := Δ[0]) a)) (op ⦋1⦌)) δ.edge :).trans ?_
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => A.map g.op a) (Subsingleton.elim _ _)

/-- A map over the base into a left fibration moves along vertical edges at the vertices that end
at its values. -/
theorem exists_map_move (hq : leftFibrations q) (j g : K ⟶ _) (hg : g ≫ q = j)
    (c : K _⦋0⦌ → Z _⦋1⦌) (hc : ∀ k, Z.δ 0 (c k) = g.app _ k)
    (hcq : ∀ k, q.app _ (c k) = A.σ 0 (j.app _ k)) :
    ∃ L : K ⊗ Δ[1] ⟶ Z, L ≫ q = fst K _ ≫ j ∧ ι₁ ≫ L = g ∧
      ∀ k, (ι₀ ≫ L).app _ k = Z.δ 1 (c k) := by
  let K₀ : K.Subcomplex := ⨆ k : K _⦋0⦌, Subcomplex.ofSimplex k
  obtain ⟨u, hu⟩ := exists_hom_tensor_vertices (K := K) (X := Z)
    fun k => SSet.yonedaEquiv.symm (c k)
  let u' : (K₀ : SSet.{u}) ⊗ Δ[1] ⟶ Z := lift (snd _ _) (fst _ _) ≫ u
  obtain ⟨L, hL, hLu, hL₁⟩ := hq.exists_homotopy_lift_one_of_const K₀.ι j u' g (by
      ext d ⟨b, t⟩
      obtain ⟨k, hk⟩ := (mem_iSup_ofSimplex_vertex_iff b.1).1 b.2
      change q.app d (u.app d (t, b)) = j.app d b.1
      rw [hu d t b k hk, ← NatTrans.comp_app_apply, yonedaEquiv_symm_comp, hcq, hk,
        NatTrans.naturality_apply]
      obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
      rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, SimplicialObject.σ, ← Functor.map_comp_apply,
        ← op_comp]
      exact congrArg (fun r : d.unop ⟶ ⦋0⦌ => A.map r.op _) (Subsingleton.elim _ _))
    hg (by
      ext d b
      obtain ⟨k, hk⟩ := (mem_iSup_ofSimplex_vertex_iff b.1).1 b.2
      refine Eq.symm ((hu d _ b k hk).trans ?_)
      change _ = g.app d b.1
      rw [hk, NatTrans.naturality_apply, ← hc k]
      refine ((SSet.yonedaEquiv_symm_app_objEquiv_symm (x := c k)
        (SimplexCategory.const d.unop ⦋1⦌ 1))).trans ?_
      rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
      congr 3)
  refine ⟨L, hL, hL₁, fun k => ?_⟩
  have hk : k ∈ K₀.obj (op ⦋0⦌) := (mem_iSup_ofSimplex_vertex_iff k).2 ⟨k, by
    rw [Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _), op_id, Functor.map_id_apply]⟩
  refine (congrArg (fun φ : (K₀ : SSet.{u}) ⊗ Δ[1] ⟶ Z =>
    φ.app (op ⦋0⦌) (⟨k, hk⟩, stdSimplex.obj₀Equiv.symm 0)) hLu).trans ?_
  refine (hu (op ⦋0⦌) _ ⟨k, hk⟩ k ?_).trans ?_
  · rw [Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _), op_id, Functor.map_id_apply]
  · refine ((SSet.yonedaEquiv_symm_app_objEquiv_symm (x := c k)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).trans ?_
    rw [SimplexCategory.δ_one_eq_const.symm]
    rfl

/-- A homotopy over the base gives an edge between the two maps over the base. -/
theorem nonempty_edge_mapOver {j : K ⟶ A} {L : K ⊗ Δ[1] ⟶ Z} (hL : L ≫ q = fst K _ ≫ j)
    {f g : K ⟶ Z} (hf : f ≫ q = j) (hg : g ≫ q = j) (h₀ : ι₀ ≫ L = f) (h₁ : ι₁ ≫ L = g) :
    Nonempty (Edge
      (SSet.yonedaEquiv (mapOver.curry j q (fst K Δ[0] ≫ f) (by rw [Category.assoc, hf])))
      (SSet.yonedaEquiv (mapOver.curry j q (fst K Δ[0] ≫ g) (by rw [Category.assoc, hg])))) := by
  refine ⟨Edge.mk (SSet.yonedaEquiv (mapOver.curry j q L hL)) ?_ ?_⟩ <;>
    rw [← stdSimplex.yonedaEquiv_δ_comp] <;> refine congrArg SSet.yonedaEquiv
      (mapOver.hom_ext _ _ ?_) <;>
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      mapOver.whiskerLeft_curry_ev]
  · rw [← h₀, ← Category.assoc, stdSimplex.δ_one_eq_const]
    exact congrArg (· ≫ L) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · rw [← h₁, ← Category.assoc, stdSimplex.δ_zero_eq_const]
    exact congrArg (· ≫ L) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- Maps over the base from a simplicial set with small sets of simplices into a left fibration
with small sets of classes over every vertex have a small set of classes. -/
theorem exists_small_classes_mapOver [Quasicategory A] (hA : HasSmallFillers.{w} A)
    (hq : leftFibrations q) (hZ : HasSmallFillers.{w} Z) (hK : ∀ d, Small.{w} (K.obj d))
    (hcl : ∀ a, ∃ S : Set (Z _⦋0⦌), Small.{w} S ∧
      ∀ z, q.app _ z = a → ∃ s ∈ S, ∃ e : Edge s z, IsInvertibleEdge e)
    (j : K ⟶ A) :
    ∃ R : Set ((InfinityCat.mapOver j q) _⦋0⦌), Small.{w} R ∧
      ∀ y, ∃ r ∈ R, ∃ e : Edge r y, IsInvertibleEdge e := by
  classical
  have := hq.innerFibration
  have : Quasicategory Z := quasicategory_of_innerFibration q
  have := hq.kanComplex_mapOver j
  choose S hS hScl using hcl
  choose P hP hPa hPcov using fun a =>
    have := hS a
    exists_small_vertical_points hA hq a (S a) (hScl a)
  let K₀ : K.Subcomplex := ⨆ k : K _⦋0⦌, Subcomplex.ofSimplex k
  have hK₀ : ∀ b : K _⦋0⦌, b ∈ K₀.obj (op ⦋0⦌) := fun b =>
    (mem_iSup_ofSimplex_vertex_iff b).2 ⟨b, by
      rw [Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _), op_id, Functor.map_id_apply]⟩
  have := hK (op ⦋0⦌)
  let V := {v : ∀ k : K _⦋0⦌, P (j.app _ k) //
    ∃ g : K ⟶ Z, g ≫ q = j ∧ ∀ k, g.app _ k = (v k).1}
  have : ∀ a, Small.{w} (P a) := hP
  have : Small.{w} V := small_subtype _ _
  choose g₀ hg₀ hg₀v using fun v : V => v.2
  choose R hR hRa hRcov using fun v : V =>
    exists_small_lifts (p := q) hZ hA hK K₀ hK₀ (K₀.ι ≫ g₀ v) j
  let pt : (Σ v : V, R v) → (InfinityCat.mapOver j q) _⦋0⦌ := fun c =>
    SSet.yonedaEquiv (mapOver.curry j q (fst K Δ[0] ≫ c.2.1)
      (by rw [Category.assoc, (hRa _ _ c.2.2).2]))
  have : ∀ v, Small.{w} (R v) := hR
  refine ⟨Set.range pt, small_range pt, fun y => ?_⟩
  let Y : Δ[0] ⟶ InfinityCat.mapOver j q := SSet.yonedaEquiv.symm y
  let g : K ⟶ Z := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (K ◁ Y) ≫ mapOver.ev j q
  have hg : g ≫ q = j := by
    simp only [g, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp]
  have hy : SSet.yonedaEquiv (mapOver.curry j q (fst K Δ[0] ≫ g)
      (by rw [Category.assoc, hg])) = y := by
    refine (Equiv.eq_symm_apply _).1 (mapOver.hom_ext _ _ ?_)
    rw [mapOver.whiskerLeft_curry_ev, ← Category.assoc]
    refine (congrArg (· ≫ (K ◁ Y) ≫ mapOver.ev j q) ?_).trans (Category.id_comp _)
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  choose p hp ε hε using fun k : K _⦋0⦌ => hPcov (j.app _ k) (g.app _ k)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hg (op ⦋0⦌)) k :))
  obtain ⟨L, hL, hL₁, hL₀⟩ := exists_map_move hq j g hg (fun k => (ε k).edge)
    (fun k => (ε k).tgt_eq) hε
  let v : V := ⟨fun k => ⟨p k, hp k⟩, ι₀ ≫ L, by
      rw [Category.assoc, hL, ι₀_fst_assoc], fun k => (hL₀ k).trans (ε k).src_eq⟩
  have hv : K₀.ι ≫ ι₀ ≫ L = K₀.ι ≫ g₀ v := by
    ext d b
    obtain ⟨k, hk⟩ := (mem_iSup_ofSimplex_vertex_iff b.1).1 b.2
    change (ι₀ ≫ L).app d b.1 = (g₀ v).app d b.1
    rw [hk, NatTrans.naturality_apply, NatTrans.naturality_apply, hg₀v, hL₀, (ε k).src_eq]
  obtain ⟨r, hr, M, M₀, M₁, -, Mq⟩ := hRcov v (ι₀ ≫ L) hv
    (by rw [Category.assoc, hL, ι₀_fst_assoc])
  have hf : (ι₀ ≫ L) ≫ q = j := by rw [Category.assoc, hL, ι₀_fst_assoc]
  obtain ⟨e₁⟩ := nonempty_edge_mapOver Mq hf (hRa v r hr).2 M₀ M₁
  obtain ⟨e₂⟩ := nonempty_edge_mapOver hL hf hg rfl hL₁
  obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _
    ((π₀.sound e₁).symm.trans (π₀.sound e₂))
  exact ⟨pt ⟨v, r, hr⟩, ⟨_, rfl⟩, e.ofEq rfl hy, isInvertibleEdge_of_kanComplex _⟩

/-- Small fillers and small sets of classes of objects of the target of an equivalence give those
of its source. -/
theorem hasSmallFillers_and_classes_of_isEquivalence_target {R C : SSet.{u}} {F : R ⟶ C}
    (hF : IsEquivalence F) (hC : HasSmallFillers.{w} C) (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ y, ∃ s ∈ S, ∃ e : Edge s y, IsInvertibleEdge e) :
    HasSmallFillers.{w} R ∧ ∃ T : Set (R _⦋0⦌), Small.{w} T ∧
      ∀ x, ∃ t ∈ T, ∃ e : Edge t x, IsInvertibleEdge e := by
  refine ⟨hC.of_isEquivalence hF, ?_⟩
  obtain ⟨_, _, G, h₁, -⟩ := hF
  refine ⟨G.app (op ⦋0⦌) '' S, small_image _ _, fun x => ?_⟩
  obtain ⟨s, hs, e, he⟩ := hS (F.app _ x)
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h₁.symm x
  obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_iso i
  exact ⟨_, ⟨s, hs, rfl⟩, exists_invertible_composite_edge (IsInvertibleEdge.map he G) hf⟩

/-- **The fibre of a mapping object with a small local part** has small fillers and a small set of
classes of objects. -/
theorem hasSmallFillers_and_classes_fibre_mappingFibration {T A K : SSet.{u + 1}}
    [Quasicategory A] (hA : HasSmallFillers.{u} A) (τ : T ⟶ A) (N : Over T)
    {Z : Over A} (hZ : leftFibrations Z.hom) (hZs : HasSmallFillers.{u} Z.left) (x : T _⦋0⦌)
    (hK : ∀ d, Small.{u} (K.obj d))
    (hcl : ∀ a, ∃ S : Set (Z.left _⦋0⦌), Small.{u} S ∧
      ∀ z, Z.hom.app _ z = a → ∃ s ∈ S, ∃ e : Edge s z, IsInvertibleEdge e)
    (i : K ⟶ arrowTriples (SSet.const x : Δ[0] ⟶ T) N.hom)
    (hloc : IsLocalAlong (Over.homMk i :
      Over.mk (i ≫ arrowTriples.hom (SSet.const x : Δ[0] ⟶ T) N.hom ≫ τ) ⟶
        Over.mk (arrowTriples.hom (SSet.const x : Δ[0] ⟶ T) N.hom ≫ τ)) Z) :
    HasSmallFillers.{u}
        (InfinityCat.fibre (mappingFibration N ((Over.pullback τ).obj Z)).hom x : SSet.{u + 1}) ∧
      ∃ S : Set ((InfinityCat.fibre (mappingFibration N ((Over.pullback τ).obj Z)).hom x :
          SSet.{u + 1}) _⦋0⦌),
        Small.{u} S ∧ ∀ y, ∃ s ∈ S, ∃ e : Edge s y, IsInvertibleEdge e := by
  let W := (Over.pullback τ).obj Z
  let M := mappingFibration N W
  let X : Over T := Over.mk (SSet.const x : Δ[0] ⟶ T)
  have := hZ.kanComplex_mapOver (arrowTriples.hom X.hom N.hom ≫ τ)
  let e : (InfinityCat.fibre M.hom x : SSet.{u + 1}) ≅
      InfinityCat.mapOver (arrowTriples.hom X.hom N.hom ≫ τ) Z.hom :=
    (isPullback_fibre_point M.hom x).isoPullback ≪≫ (mapOver.pointIso M.hom x).symm ≪≫
      asIso (mappingFibration.curriedMap X N W) ≪≫
      mapOverIsoOfIsPullback (IsPullback.of_hasPullback Z.hom τ) (arrowTriples.hom X.hom N.hom)
  have hp := (isLocalAlong_iff_isEquivalence_precomp _ Z).1 hloc
  obtain ⟨S, hS, hScl⟩ := exists_small_classes_mapOver hA hZ hZs hK hcl
    (i ≫ arrowTriples.hom X.hom N.hom ≫ τ)
  obtain ⟨h, S', hS', hS'cl⟩ := hasSmallFillers_and_classes_of_isEquivalence_target hp
    (hasSmallFillers_mapOver hA hZ hZs hK _) S hScl
  have := (isEquivalence_of_isIso e.inv).2.1
  exact hasSmallFillers_and_classes_of_isEquivalence_target (isEquivalence_of_isIso e.hom) h S'
    hS'cl

end LanglandsSpectral
