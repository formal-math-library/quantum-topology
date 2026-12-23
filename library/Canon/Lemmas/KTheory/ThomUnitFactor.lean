/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.TwistedThom
import Canon.Lemmas.KTheory.FHT.ProductComm
import Canon.Lemmas.KTheory.PushForward.Morita
import Canon.Lemmas.KTheory.ScalarPairing

/-!
# Exterior products with the Thom image of one

Over a point times a representation with spinors, the Thom image of the class one is the Thom class.
So the exterior product with it is the Thom homomorphism, and a class whose product with it is zero
is zero.

## Main results

* `KTheory.CompactOperatorBundle.isBundleMap_toTrivial`: maps to untwisted bundles.
* `KTheory.CompactOperatorBundle.IsBundleMap.isProduct_push`: push-forward of a factor.
* `KTheory.CompactOperatorBundle.eq_zero_of_isProduct_isThomImage_one`: the injectivity.
-/

noncomputable section

open Topology FurtherNotions.TwistedDegree

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section pullback

variable {G K X Y H P Q : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction K Y]
  [ContinuousSMul K Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q]
  {φ : K →ₜ* G} {f : Y → Along φ X}

/-- Pull-back keeps the class of the section one. -/
theorem IsBundleMap.k0Map_oneClass {τ : CompactOperatorBundle G X H P}
    {σ : CompactOperatorBundle K Y H Q} {F : Q → Along φ P} (hF : IsBundleMap σ (τ.along φ) f F)
    (hf : IsProperMap f) (h : τ.IsSection 1) (h' : σ.IsSection 1) :
    hF.k0Map hf (τ.oneClass h) = σ.oneClass h' := by
  refine ((congrArg _ (equivariantK0.restrict_of φ _)).trans (equivariantK0.map_of _ _ _)).trans ?_
  refine equivariantK0.of_eq_of_rank_one rfl rfl (fun _ _ _ _ => ?_) rfl rfl
  change hF.unitMap hf ((⟨1, h⟩ : τ.sectionAlgebra) : Unitization ℂ τ.sectionAlgebra) =
    ((⟨1, h'⟩ : σ.sectionAlgebra) : Unitization ℂ σ.sectionAlgebra)
  simp [IsBundleMap.unitMap]
  rfl

/-- A twisting with fibre `ℂ` maps to the untwisted bundle over every equivariant map. -/
theorem isBundleMap_toTrivial (σ : CompactOperatorBundle K Y ℂ Q) (hf : Continuous f)
    (h : ∀ (k : K) y, f (k • y) = k • f y) :
    IsBundleMap σ ((trivialTwisting G X ℂ).along φ) f
      (fun p => Along.mk φ ((f (σ.proj p)).out, Frame.one)) where
  continuous_map := (hf.comp σ.continuous_proj).prodMk continuous_const
  proj_map _ := rfl
  map_act p u := Prod.ext (congrArg f (σ.proj_act p u)) (Frame.act_scalar_eq _ u).symm
  map_smul k p := by
    refine Eq.trans ?_ (smul_trivialTwisting (φ k)
      (((f (σ.proj p)).out, Frame.one) : (trivialProjectiveRep G ℂ).Frames X)).symm
    exact Prod.ext ((congrArg f (σ.proj_smul k p)).trans (h k _)) rfl

end pullback

section push

variable {G A B B' P Q Q' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace A] [T2Space A] [MulAction G A] [ContinuousSMul G A]
  [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B]
  [TopologicalSpace B'] [T2Space B'] [MulAction G B'] [ContinuousSMul G B']
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  [TopologicalSpace Q'] [MulAction G Q'] {τ : CompactOperatorBundle G A ℂ P}
  {σ : CompactOperatorBundle G B ℂ Q} {σ' : CompactOperatorBundle G B' ℂ Q'} {j : B → B'}
  {F : Q → Q'}

/-- If an exterior product is zero, then so is that with the push-forward of the second factor. -/
theorem IsBundleMap.isProduct_push (hb : IsBundleMap σ σ' j F) (hj : IsOpenEmbedding j)
    {x : equivariantK0 τ.action} {y : equivariantK0 σ.action}
    (h : (scalarPairingTo τ σ ⟨.id _, fun _ _ => rfl⟩).IsProduct x y 0) :
    (scalarPairingTo τ σ' ⟨.id _, fun _ _ => rfl⟩).IsProduct x (hb.push hj y) 0 := by
  have h₁ : IsBundleMap τ τ id id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hs : ∀ (g : G) y, j (g • y) = g • j y := fun g y => by
    obtain ⟨q, rfl⟩ := σ.surjective_proj y
    rw [← σ.proj_smul, ← hb.proj_map, hb.map_smul, σ'.proj_smul, hb.proj_map]
  have h₀ : IsBundleMap (trivialTwisting G (A × B) ℂ) (trivialTwisting G (A × B') ℂ)
      (Prod.map id j) (fun q => (Prod.map id j q.1, q.2)) :=
    ⟨((continuous_id.prodMap hj.continuous).comp continuous_fst).prodMk continuous_snd,
      fun _ => rfl, fun _ _ => rfl, fun g q => Prod.ext (Prod.ext rfl (hs g _)) rfl⟩
  have h₂ := h.push (μ' := scalarPairingTo τ σ' ⟨.id _, fun _ _ => rfl⟩) h₁ hb h₀ .id hj
    (IsOpenEmbedding.id.prodMap hj) rfl rfl (fun p q => ?_) IsHomeomorph.id fun _ => rfl
  · rw [map_zero] at h₂
    exact (congrArg (fun w => Pairing.IsProduct _ w _ _)
      (h₁.push_eq_self .id (fun _ => rfl) _)).mp h₂
  · exact Prod.ext (Prod.ext rfl (hb.proj_map q)) rfl

end push

section thom

variable {G : Type} {V X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace V]
  [MulAction G V] [ContinuousSMul G V] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  (g : EquivariantMap G (WithTrivialAction G PUnit.{1}) X)

/-- A space as its product with a point, over a point of another space. -/
theorem isBundleMap_uniqueProd :
    IsBundleMap (trivialTwisting G V ℂ)
      (((trivialTwisting G X ℂ).pullback (compFst (V := V) g)).along (.id G))
      (fun v => Along.mk _ (default, v))
      (fun q => Along.mk _ ⟨((default, q.1), (g.1 default, q.2)), rfl⟩) where
  continuous_map := Continuous.subtype_mk ((continuous_const.prodMk continuous_fst).prodMk
    (continuous_const.prodMk continuous_snd)) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul k _ := Subtype.ext (Prod.ext rfl (Prod.ext (g.2 k default) rfl))

/-- A point untwisted, over a point of another space. -/
theorem isBundleMap_point :
    IsBundleMap (trivialTwisting G (WithTrivialAction G PUnit.{1}) ℂ)
      (((trivialTwisting G X ℂ).pullback g).along (.id G)) (Along.mk _)
      (fun q => Along.mk _ ⟨(q.1, (g.1 q.1, q.2)), rfl⟩) where
  continuous_map := Continuous.subtype_mk (continuous_fst.prodMk
    ((g.1.continuous.comp continuous_fst).prodMk continuous_snd)) _
  proj_map _ := rfl
  map_act _ _ := rfl
  map_smul k q := Subtype.ext (Prod.ext rfl (Prod.ext (g.2 k q.1) rfl))

variable [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup V] [Module ℝ V] {q : V → ℝ}
  (S : SpinorModule G V q)

/-- The class one of a point times the Thom class is the Thom class. -/
theorem isProduct_one_thomClass :
    ((unitPairing (trivialTwisting G V ℂ)).exchange
      (f' := ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩) fun _ _ => rfl).IsProduct
        ((trivialTwisting G (WithTrivialAction G PUnit.{1}) ℂ).oneClass (isSection_one _))
        S.thomClass S.thomClass :=
  (((Stabilization.refl (trivialTwisting G V ℂ)).equiv_eq_iff S.compactThomClass _).1
    (Stabilization.refl_equiv _ _)).comm (fun _ _ => rfl) rfl rfl

variable {g S} {h₁ : ((trivialTwisting G X ℂ).pullback g).IsSection 1}
  {z : equivariantK0 ((trivialTwisting G X ℂ).pullback (compFst (V := V) g)).action}

/-- **The Thom image of the class one** at a point is the Thom class. -/
theorem k0Map_eq_thomClass (hz : (trivialTwisting G X ℂ).IsThomImage g S (oneClass _ h₁) z) :
    (isBundleMap_uniqueProd g).k0Map
      (Homeomorph.uniqueProd (WithTrivialAction G PUnit.{1}) V).symm.isHomeomorph.isProperMap z =
        S.thomClass := by
  have hid : IsBundleMap (trivialTwisting G V ℂ) ((trivialTwisting G V ℂ).along (.id G))
      (Along.mk _) (Along.mk _) := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := hz.k0Map (μ' := (unitPairing (trivialTwisting G V ℂ)).exchange
      (f' := ⟨⟨Prod.snd, continuous_snd⟩, fun _ _ => rfl⟩) fun _ _ => rfl)
    (Homeomorph.uniqueProd _ _).isHomeomorph (isBundleMap_point g) isProperMap_id hid isProperMap_id
    (isBundleMap_uniqueProd g)
    (Homeomorph.uniqueProd (WithTrivialAction G PUnit.{1}) V).symm.isHomeomorph.isProperMap
    ?_ ?_ fun p q => ?_
  · exact ((congrArg₂ (fun u w => Pairing.IsProduct _ u w _)
      ((isBundleMap_point g).k0Map_oneClass isProperMap_id h₁ (isSection_one _))
      (k0Map_id hid S.thomClass)).mp h).unique (isProduct_one_thomClass S)
  · refine AlgHom.ext fun T => ContinuousLinearMap.ext_ring ?_
    simp [Pairing.exchange, unitPairing, scalarPairing, Algebra.ofId_apply]
    rfl
  · refine AlgHom.ext fun T => ContinuousLinearMap.ext_ring ?_
    simp [Pairing.exchange, unitPairing, scalarPairing, Algebra.ofId_apply]
    rfl
  · have := subsingleton_frame_complex
    exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

/-- **The exterior product with the Thom image of one is injective.** -/
theorem eq_zero_of_isProduct_isThomImage_one {Y Z P : Type*} [TopologicalSpace Y] [MulAction G Y]
    [ContinuousSMul G Y] [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
    [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G Y ℂ P)
    (f : EquivariantMap G Z Y)
    (hz : (trivialTwisting G X ℂ).IsThomImage g S (oneClass _ h₁) z) {y : (τ.pullback f).twistedK}
    (h : (scalarPairingTo (τ.pullback f) ((trivialTwisting G X ℂ).pullback (compFst (V := V) g))
      ⟨.id _, fun _ _ => rfl⟩).IsProduct y.1 z 0) : y = 0 := by
  have hid : IsBundleMap (τ.pullback f) ((τ.pullback f).along (.id G)) (Along.mk _) (Along.mk _) :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ := h.k0Map (μ' := τ.scalarPairing (V := V) f) IsHomeomorph.id hid isProperMap_id
    (isBundleMap_uniqueProd g)
    (Homeomorph.uniqueProd (WithTrivialAction G PUnit.{1}) V).symm.isHomeomorph.isProperMap
    (isBundleMap_toTrivial (φ := .id G)
      (f := fun r : Z × V => Along.mk (.id G) (r.1, (default, r.2))) (τ.pullback (compFst f))
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)) fun _ _ => rfl)
    ((Homeomorph.refl Z).prodCongr
      (Homeomorph.uniqueProd (WithTrivialAction G PUnit.{1}) V).symm).isHomeomorph.isProperMap
    rfl ?_ fun _ _ => rfl
  · have h₃ : τ.IsThomImage f S y.1 0 := (congr (congrArg₂ (τ.scalarPairing f).IsProduct
      (k0Map_id hid y.1) (k0Map_eq_thomClass hz)) (map_zero _)).mp h₂
    refine (τ.thomHom_bijective f S).1 ((Subtype.ext ?_).trans (map_zero _).symm)
    exact (τ.isThomImage_thomHom f S y).unique h₃
  · refine AlgHom.ext fun T => ContinuousLinearMap.ext_ring ?_
    simp [scalarPairingTo, scalarPairing, Algebra.ofId_apply]
    rfl

end thom

end KTheory.CompactOperatorBundle
