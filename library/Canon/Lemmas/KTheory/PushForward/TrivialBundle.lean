/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle.Product
import Canon.Lemmas.KTheory.PushForward.PulledProducts
import Canon.Lemmas.KTheory.Spinors.TorusLines

/-!
# The product bundle of a representation with spinors

Spinors of a representation `V` of a compact group make the product of a compact space with `V`, and
every bundle isomorphic to it, a `K`-oriented vector bundle.  Its Thom homomorphism is that of the
representation.

## Main results

* `KTheory.EquivariantVectorBundle.isThomClass_of_coordinate`: bundles isomorphic to a product.
* `KTheory.KOrientedBundle.ofSpinors X S`: the `K`-oriented product bundle.
* `KTheory.KOrientedBundle.thomHom_eq`: its Thom homomorphism, and that of every bundle whose Thom
  class is pulled back from a representation.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

namespace SpinorModule

variable {G K V W : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [MulAction K W] {q : V → ℝ}
  (S : SpinorModule G V q) (φ : K →ₜ* G) (e : W ≃L[ℝ] V) (he : ∀ (k : K) w, e (k • w) = φ k • e w)

/-- The spinors of an isomorphic representation of another group. -/
def transport : SpinorModule K W fun w => q (e w) where
  m := S.m
  finiteDimensional := have := S.finiteDimensional; e.symm.toLinearEquiv.finiteDimensional
  finrank_eq := e.toLinearEquiv.finrank_eq.trans S.finrank_eq
  rep := S.rep.comp φ.toMonoidHom
  continuous_rep := S.continuous_rep.comp (map_continuous φ)
  rep_mem_unitary k := S.rep_mem_unitary (φ k)
  even := S.even
  rep_even k := S.rep_even (φ k)
  clifford := S.clifford ∘ₗ e.toLinearMap
  continuous_clifford := S.continuous_clifford.comp e.continuous
  clifford_odd w := S.clifford_odd (e w)
  clifford_conjTranspose w := S.clifford_conjTranspose (e w)
  clifford_mul_self w := S.clifford_mul_self (e w)
  rep_clifford k w := (S.rep_clifford (φ k) (e w)).trans
    (congrArg (fun v => S.clifford v * S.rep (φ k)) (he k w).symm)
  continuous_form := S.continuous_form.comp e.continuous
  tendsto_form := S.tendsto_form.comp e.toHomeomorph.isClosedEmbedding.tendsto_cocompact
  form_pos w hw := S.form_pos (e w) fun h => hw (e.map_eq_zero_iff.1 h)

variable [ContinuousSMul G V] [ContinuousSMul K W]

/-- The Thom class of the transported spinors is the pull-back of the Thom class. -/
theorem k0Map_thomClass {f : W → Along φ V}
    {F : (trivialProjectiveRep K ℂ).Frames W → Along φ ((trivialProjectiveRep G ℂ).Frames V)}
    (hF : IsBundleMap (trivialTwisting K W ℂ) ((trivialTwisting G V ℂ).along φ) f F)
    (hf : IsProperMap f) (hfe : ∀ w, (f w).out = e w) :
    hF.k0Map hf S.thomClass = (S.transport φ e he).thomClass := by
  have hF' : ∀ p, (F p).out.1 = e p.1 := fun p =>
    (congrArg Along.out (hF.proj_map p)).trans (hfe p.1)
  rw [thomClass, map_sub, thomClass]
  simp only [IsBundleMap.k0Map, AddMonoidHom.comp_apply, equivariantK0.restrict_of,
    equivariantK0.map_of]
  refine congrArg₂ (fun P Q => equivariantK0.of P - equivariantK0.of Q)
    (EquivariantIdempotent.mk_congr (Matrix.ext fun i j => ?_))
    (EquivariantIdempotent.mk_congr (Matrix.ext fun i j => ?_))
  · change hF.unitMap hf (S.graphMatrix i j) = (S.transport φ e he).graphMatrix i j
    refine (map_add (hF.unitMap hf) _ _).trans
      (congrArg₂ (· + ·) (AlgHom.commutes (hF.unitMap hf) _) ?_)
    simp only [IsBundleMap.unitMap, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
      Unitization.fst_inr, map_zero, zero_add, Unitization.snd_inr]
    refine congrArg Unitization.inr (Subtype.ext (funext fun p => ?_))
    change (S.graphProj (F p).out.1 i j - S.oddProj i j) • (1 : ℂ →L[ℂ] ℂ) = _
    rw [hF' p]
    rfl
  · exact AlgHom.commutes (hF.unitMap hf) _

end SpinorModule

namespace EquivariantVectorBundle

variable {G V X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  {q : V → ℝ} [TopologicalSpace X] [MulAction G X] [T2Space X] [ContinuousSMul G X]
  (E : EquivariantVectorBundle G X) (S : SpinorModule G V q)

/-- **A bundle isomorphic to a product** with a representation with spinors has the pull-back of the
Thom class of the representation as a Thom class. -/
theorem isThomClass_of_coordinate (c : EquivariantMap G E.Total V) (hc : IsProperMap c.1)
    (e : ∀ x, E.Fibre x ≃L[ℝ] V) (he : ∀ x v, c.1 (E.fibreMap x v).out = e x v) :
    E.IsThomClass ((isBundleMap_trivial c).twistedMap hc S.compactThomClass) := by
  intro x
  have hx : ∀ (k : MulAction.stabilizer G x) (v : E.Fibre x), e x (k • v) =
      ((ContinuousMonoidHom.id G).comp (stabilizerHom x)) k • e x v := fun k v => by
    have h : (E.fibreMap x (k • v)).out = (k : G) • (E.fibreMap x v).out := E.mk_smul k v
    rw [← he, ← he, h, c.2]
    rfl
  refine ⟨_, S.transport ((ContinuousMonoidHom.id G).comp (stabilizerHom x)) (e x) hx,
    Subtype.ext ?_⟩
  exact (FurtherNotions.TwistedDegree.k0Map_k0Map (isBundleMap_trivial c) hc (E.isBundleMap_fibreMap x)
    (E.isProperMap_fibreMap x) S.thomClass).trans
      (S.k0Map_thomClass _ (e x) hx _ _ fun v => he x v)

end EquivariantVectorBundle

namespace KOrientedBundle

open EquivariantVectorBundle

/-- A bundle isomorphic to a product with a representation with spinors is `K`-oriented. -/
def ofCoordinate {G V X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
    [ContinuousSMul G V] {q : V → ℝ} [TopologicalSpace X] [MulAction G X] [T2Space X]
    [CompactSpace X] [ContinuousSMul G X] (E : EquivariantVectorBundle G X) (S : SpinorModule G V q)
    (c : EquivariantMap G E.Total V) (hc : IsProperMap c.1) (e : ∀ x, E.Fibre x ≃L[ℝ] V)
    (he : ∀ x v, c.1 (E.fibreMap x v).out = e x v) : KOrientedBundle G X where
  toEquivariantVectorBundle := E
  thomClass := (isBundleMap_trivial c).twistedMap hc S.compactThomClass
  isThomClass := E.isThomClass_of_coordinate S c hc e he

section product

variable {G V : Type} {X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] (S : SpinorModule G V q)

variable (X) in
/-- The product bundle of a representation with spinors. -/
abbrev productBundle : EquivariantVectorBundle G X :=
  .product X S.finiteDimensional S.exists_linearMap_smul

/-- The coordinate of a vector of the product bundle in the representation. -/
def productCoordinate : EquivariantMap G (productBundle X S).Total V :=
  ⟨⟨fun v => v.2, continuous_snd.comp (productHomeomorph X _ _).continuous⟩, fun _ _ => rfl⟩

variable [CompactSpace X]

/-- It is proper. -/
theorem isProperMap_productCoordinate : IsProperMap (productCoordinate (X := X) S).1 :=
  isProperMap_snd_of_compactSpace.comp (productHomeomorph X _ _).isProperMap

variable [CompactSpace G] [T2Space X]

variable (X) in
/-- **The `K`-oriented product bundle** of a representation with spinors. -/
def ofSpinors : KOrientedBundle G X :=
  ofCoordinate (productBundle X S) S (productCoordinate S) (isProperMap_productCoordinate S)
    (productFibre _ _) fun _ _ => rfl

end product

section ThomHom

variable {G X V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace V] [MulAction G V] (N : KOrientedBundle G X) (a : ℕ)
  (c : EquivariantMap G N.Total V) (hc : IsProperMap c.1)

/-- The point `((π v, t), c v)` for `(v, t)`. -/
def coordinates (w : Suspended G N.Total a) : Suspended G X a × V :=
  ((N.graph a w).1, c.1 (N.graph a w).2)

include hc in
/-- It is proper. -/
theorem isProperMap_coordinates : IsProperMap (N.coordinates a c) :=
  (isProperMap_id.prodMap hc).comp (N.isProperMap_graph a)

variable [ContinuousSMul G V] {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  (σ : CompactOperatorBundle G X H P)

/-- It is a map of the pull-backs of a twisting. -/
theorem isBundleMap_coordinates : IsBundleMap (σ.pullback (N.toBase a))
    ((σ.pullback (compFst (V := V) (EquivariantMap.fst :
      EquivariantMap G (Suspended G X a) X))).along (.id G))
    (N.coordinates a c) (fun q => ⟨(N.coordinates a c q.1.1, q.1.2), q.2⟩) where
  continuous_map := ((isBundleMap_sndMap σ (EquivariantMap.fst :
    EquivariantMap G (Suspended G X a) X) c).continuous_map).comp
      (N.isBundleMap_graph a σ).continuous_map
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul g q := Subtype.ext (Prod.ext (Prod.ext (Prod.ext (N.proj_smul g q.1.1.1) rfl)
    (c.2 g q.1.1.1)) rfl)

variable [AddCommGroup V] [Module ℝ V] {q : V → ℝ} (S : SpinorModule G V q)

/-- **The Thom homomorphism of a bundle whose Thom class is pulled back** from a representation. -/
theorem thomHom_eq (hN : N.thomClass = (isBundleMap_trivial c).twistedMap hc S.compactThomClass)
    (x : σ.TwistedKDegree a) :
    N.thomHom a σ x = (N.isBundleMap_coordinates a c σ).twistedMap
      (N.isProperMap_coordinates a c hc)
        (σ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X) S x) := by
  have e := (congrArg ((σ.scalarPairing (V := N.Total) (EquivariantMap.fst :
    EquivariantMap G (Suspended G X a) X)).exteriorProduct IsHomeomorph.id x) hN).trans
      (exteriorProduct_twistedMap σ _ c hc x S.compactThomClass)
  exact (congrArg ((N.isBundleMap_graph a σ).twistedMap (N.isProperMap_graph a)) e).trans
    ((isBundleMap_sndMap σ _ c).twistedMap_twistedMap _ _ _ _ _ rfl rfl _)

end ThomHom

end KOrientedBundle

end KTheory
