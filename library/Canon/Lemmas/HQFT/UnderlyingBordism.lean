/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces
import Canon.Lemmas.HQFT.CobordismEnds
import Canon.Lemmas.HQFT.CollarEmbedding
import Canon.Lemmas.InstantonFloer.CylinderChart
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphSum

/-!
# The bordism under an X-cobordism

An X-cobordism becomes a collared bordism between the closed oriented surfaces of its bases, with
the same manifold and orientation.

## Main results

* `DefectTQFT.SurgeryHQFT.preservesAt_collar`: the orientation along a collar is read off from the
  sign rule of the base.
* `DefectTQFT.SurgeryHQFT.exists_collars`: disjoint collars of the bases.

## Main definitions

* `DefectTQFT.SurgeryHQFT.cobordismBordism`: the bordism.
-/

open Set Function Module HQFT AlgebraicTopology Manifold Manifold.ProdOverHalfSpace
open scoped Manifold ContDiff Topology

universe v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

section Orientation

variable {n : ℕ}

/-- The standard orientation of `ℝⁿ`. -/
private def stdOrientation (n : ℕ) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)).orientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) W] [IsManifold (𝓡∂ (n + 1)) ∞ W]

/-- The line followed by the standard space is the standard space. -/
private theorem prod_std (h : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n))) :
    _root_.Orientation.prod (stdOrientation 1) (stdOrientation n) =
      (((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.map
        (modelEquiv n).toLinearEquiv.symm).reindex (finCongr h)).orientation := by
  rw [stdOrientation, stdOrientation, _root_.Orientation.prod_reindex_orientation
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin _ _ ((add_comm 1 n).trans h)]
  congr 1
  ext i : 1
  simp only [Basis.reindex_apply, Basis.map_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply]
  obtain ⟨j, rfl⟩ := (finCongr ((add_comm 1 n).trans h)).surjective i
  obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective j
  · simp only [Equiv.symm_apply_apply]
    obtain rfl : a = 0 := Subsingleton.elim _ _
    refine (modelEquiv n).toLinearEquiv.injective ?_
    ext i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [Fin.ext_iff]
  · simp only [Equiv.symm_apply_apply]
    refine (modelEquiv n).toLinearEquiv.injective ?_
    ext i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [Fin.ext_iff]

/-- The differential of a collar at the bottom preserves the orientations when the base obeys the
sign rule of an incoming end. -/
theorem preservesAt_collar (o : ManifoldOrientation (𝓡∂ (n + 1)) W)
    (oM : ManifoldOrientation (𝓡 n) M) {c : EuclideanHalfSpace 1 × M → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c) {i : M → W}
    (hi : ∀ x, c (halfLineMk 0, x) = i x) {x : M}
    (hb : i x ∈ (𝓡∂ (n + 1)).boundary W)
    (hs : (((o.sign (i x) * oM.sign x : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) i x) < 0) :
    (BordismB.halfLine.prod oM.toOrientation).PreservesAt o.toOrientation c (halfLineMk 0, x) := by
  obtain rfl : i = fun x => c (halfLineMk 0, x) := funext fun x => (hi x).symm
  set p : EuclideanHalfSpace 1 × M := (halfLineMk 0, x)
  let D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) := (hc p).mfderivToContinuousLinearEquiv (by simp)
  let D' : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (D : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1))).comp ((modelEquiv n).symm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _)
  let A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) (fun x => c (halfLineMk 0, x)) x
  let E0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (modelEquiv n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  have hcd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) c p :=
    (hc.contMDiff p).mdifferentiableAt (by simp)
  have hd₀ : HasMFDerivAt (𝓡 n) (𝓡∂ (n + 1)) (fun x => c (halfLineMk 0, x)) x
      ((mfderiv ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) c p).comp
        ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) :=
    hcd.hasMFDerivAt.comp x ((hasMFDerivAt_const (halfLineMk 0) x).prodMk (hasMFDerivAt_id x))
  have hA : D'.comp E0 = A := by
    refine Eq.trans ?_ hd₀.mfderiv.symm
    ext1 v
    show D ((modelEquiv n).symm (modelEquiv n (0, v))) = D (0, v)
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have h0 : ∀ v, D' (E0 v) 0 = 0 := fun v => by
    rw [← ContinuousLinearMap.comp_apply, hA]
    exact Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary hd₀.mdifferentiableAt hb v
  have hE0 : boundaryOrientationDet E0 = -1 := by
    have h1 : Matrix.of (fun i : Fin (n + 1) => Fin.cons (-(EuclideanSpace.single 0 1 :
        EuclideanSpace ℝ (Fin (n + 1))) i : ℝ) fun k => E0 (EuclideanSpace.single k 1) i) =
        Matrix.diagonal (Fin.cons (-1) fun _ => 1) := by
      ext i j
      refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun m => ?_) j <;>
        simp [E0, Matrix.diagonal, (Fin.succ_ne_zero _).symm]
    rw [boundaryOrientationDet, h1, Matrix.det_diagonal, Fin.prod_univ_succ]
    simp
  -- the normal factor
  have hn : 0 ≤ D' (EuclideanSpace.single 0 1) 0 := by
    have hd := hcd.hasMFDerivAt.comp (ofProd p : ProdOverHalfSpace n (EuclideanHalfSpace 1 × M))
      (hasMFDerivAt_toProd (ofProd p))
    have h := mfderiv_single_zero_nonneg hd.mdifferentiableAt (show c p ∈ _ from hb)
    rw [hd.mfderiv] at h
    exact h
  have hdet : LinearMap.det D'.toLinearMap ≠ 0 :=
    ((modelEquiv n).symm.trans D).toLinearEquiv.isUnit_det'.ne_zero
  have key := boundaryOrientationDet_comp_left D' h0
  rw [hA, hE0] at key
  set a := D' (EuclideanSpace.single 0 1) 0
  have hpos : 0 < (((oM.sign x * o.sign (c p) : ℤˣ) : ℤ) : ℝ) *
      LinearMap.det D'.toLinearMap := by
    have ha : 0 < a := hn.lt_of_ne fun h => hdet (by
      rw [← h, zero_mul] at key
      linarith)
    rw [mul_comm (oM.sign x)]
    have hs' : (((o.sign (c p) * oM.sign x : ℤˣ) : ℤ) : ℝ) * boundaryOrientationDet A < 0 := hs
    have h3 : a * ((((o.sign (c p) * oM.sign x : ℤˣ) : ℤ) : ℝ) * boundaryOrientationDet A) =
        -((((o.sign (c p) * oM.sign x : ℤˣ) : ℤ) : ℝ) * LinearMap.det D'.toLinearMap) := by
      linear_combination (((o.sign (c p) * oM.sign x : ℤˣ) : ℤ) : ℝ) * key
    linarith [mul_neg_of_pos_of_neg ha hs']
  -- the orientations
  refine ⟨D.toLinearEquiv, fun v => rfl, ?_⟩
  have hfr : n + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)) := by
    simp [add_comm]
  let B := ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.map
    (modelEquiv n).toLinearEquiv.symm).reindex (finCongr hfr)
  let T : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ((modelEquiv n).symm.trans D).toLinearEquiv
  have hT : LinearMap.det (T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] _) =
      LinearMap.det D'.toLinearMap := rfl
  have hmap : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (finCongr D.toLinearEquiv.finrank_eq)
      (_root_.Orientation.map _ D.toLinearEquiv B.orientation) =
      _root_.Orientation.map _ T (stdOrientation (n + 1)) := by
    rw [stdOrientation, ← Basis.orientation_map, ← Basis.orientation_reindex,
      ← Basis.orientation_map]
    congr 1
    ext i
    simp [B, T]
  have hcard : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) =
      finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := Fintype.card_fin _
  show _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    (finCongr D.toLinearEquiv.finrank_eq) (_root_.Orientation.map _ D.toLinearEquiv
      (_root_.Orientation.prod (stdOrientation 1)
        (if oM.sign x = 1 then stdOrientation n else -stdOrientation n))) =
    if o.sign (c p) = 1 then stdOrientation (n + 1) else -stdOrientation (n + 1)
  rw [← hT] at hpos
  rcases Int.units_eq_one_or (oM.sign x) with h1 | h1 <;>
    rcases Int.units_eq_one_or (o.sign (c p)) with h2 | h2 <;>
    simp [h1, h2, show (-1 : ℤˣ) ≠ 1 by decide] at hpos ⊢
  · rw [prod_std hfr, hmap]
    exact (_root_.Orientation.map_eq_iff_det_pos _ T hcard).2 hpos
  · rw [prod_std hfr, hmap]
    exact (_root_.Orientation.map_eq_neg_iff_det_neg _ T hcard).2 hpos
  · rw [_root_.Orientation.prod_neg_right, prod_std hfr, _root_.Orientation.map_neg,
      _root_.Orientation.reindex_neg, hmap, _root_.Orientation.neg_eq_iff]
    exact (_root_.Orientation.map_eq_neg_iff_det_neg _ T hcard).2 hpos
  · rw [_root_.Orientation.prod_neg_right, prod_std hfr, _root_.Orientation.map_neg,
      _root_.Orientation.reindex_neg, hmap]
    exact congrArg Neg.neg ((_root_.Orientation.map_eq_iff_det_pos _ T hcard).2 hpos)

/-- A collar of a base that obeys the sign rule of an incoming end preserves orientations. -/
theorem preserves_collar (o : ManifoldOrientation (𝓡∂ (n + 1)) W)
    (oM : ManifoldOrientation (𝓡 n) M) {c : EuclideanHalfSpace 1 × M → W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 n)) (𝓡∂ (n + 1)) ∞ c) {i : M → W}
    (hi : ∀ x, c (halfLineMk 0, x) = i x) (hb : ∀ x, i x ∈ (𝓡∂ (n + 1)).boundary W)
    (hs : ∀ x, (((o.sign (i x) * oM.sign x : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 n) (𝓡∂ (n + 1)) i x) < 0) :
    (BordismB.halfLine.prod oM.toOrientation).Preserves o.toOrientation c := fun p => by
  have hpre : IsPreconnected {q : EuclideanHalfSpace 1 × M | q.2 = p.2} := by
    have h : {q : EuclideanHalfSpace 1 × M | q.2 = p.2} =
        (fun u => (u, p.2)) '' {u | (-1 : ℝ) < halfLineCoord u} := by
      ext ⟨u, y⟩
      simp only [mem_ofPred_eq, mem_image]
      exact ⟨fun h => ⟨u, (by norm_num : (-1 : ℝ) < 0).trans_le (halfLineCoord_nonneg u),
        h ▸ rfl⟩, fun ⟨_, _, h⟩ => (congrArg Prod.snd h).symm⟩
    rw [h]
    exact (isPreconnected_setOf_lt_halfLineCoord _).image _ (by fun_prop)
  exact Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) hpre (fun q _ => hc q) (x₀ := (halfLineMk 0, p.2)) rfl
    (preservesAt_collar o oM hc hi (hb _) (hs _)) rfl

end Orientation

variable {X : Type v'} [TopologicalSpace X] {x : X} (W : XCobordism.{0} X x 2)

/-- The bases of an X-cobordism have disjoint collars. -/
theorem exists_collars : ∃ (c₀ : EuclideanHalfSpace 1 × W.xBase₀.M → W.W)
    (c₁ : EuclideanHalfSpace 1 × W.xBase₁.M → W.W),
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₀ ∧ Injective c₀ ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₁ ∧ Injective c₁ ∧
      Disjoint (range c₀) (range c₁) ∧ (∀ m, c₀ (halfLineMk 0, m) = W.incl₀ m) ∧
      ∀ m, c₁ (halfLineMk 0, m) = W.incl₁ m := by
  obtain ⟨c, hc, hci, hc0⟩ := exists_collar_of_embedding W.contMDiff_sumElim_incl
    W.isClosedEmbedding_sumElim_incl.injective
    (fun y => W.range_sumElim_incl.subset ⟨y, rfl⟩) W.injective_mfderiv_sumElim_incl
  refine ⟨c ∘ Prod.map id Sum.inl, c ∘ Prod.map id Sum.inr, fun p => ?_, hci.comp
    (injective_id.prodMap Sum.inl_injective), fun p => ?_, hci.comp
    (injective_id.prodMap Sum.inr_injective), ?_, fun m => hc0 (Sum.inl m),
    fun m => hc0 (Sum.inr m)⟩
  · exact ((IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1) (isLocalDiffeomorphAt_inl p.2))).comp _ _ (hc _)
  · exact ((IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph p.1) (isLocalDiffeomorphAt_inr p.2))).comp _ _ (hc _)
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Sum.inr_ne_inl (congrArg Prod.snd (hci hq))

/-- The collared bordism under an X-cobordism. -/
def cobordismBordism : BordismB (toClosedSurface W.xBase₀) (toClosedSurface W.xBase₁) where
  carrier := W.W
  orientation := W.orientation.toOrientation
  inCollar := (exists_collars W).choose
  outCollar := (exists_collars W).choose_spec.choose
  isLocalDiffeomorph_inCollar := (exists_collars W).choose_spec.choose_spec.1
  injective_inCollar := (exists_collars W).choose_spec.choose_spec.2.1
  preserves_inCollar := by
    obtain ⟨h₀, -, -, -, -, hi₀, -⟩ := (exists_collars W).choose_spec.choose_spec
    exact preserves_collar W.orientation W.xBase₀.orientation h₀ hi₀
      (fun m => W.range_union.subset (Or.inl ⟨m, rfl⟩)) W.orientation₀
  isLocalDiffeomorph_outCollar := (exists_collars W).choose_spec.choose_spec.2.2.1
  injective_outCollar := (exists_collars W).choose_spec.choose_spec.2.2.2.1
  reverses_outCollar := by
    obtain ⟨-, -, h₁, -, -, -, hi₁⟩ := (exists_collars W).choose_spec.choose_spec
    have h := preserves_collar W.orientation.reverse W.xBase₁.orientation h₁ hi₁
      (fun m => W.range_union.subset (Or.inr ⟨m, rfl⟩)) fun m => by
        have h := W.orientation₁ m
        simp only [ManifoldOrientation.reverse, neg_mul, Units.val_neg, Units.val_mul, Int.cast_neg,
          Int.cast_mul, neg_lt_zero] at h ⊢
        exact h
    rwa [ManifoldOrientation.toOrientation_reverse] at h
  disjoint_range := (exists_collars W).choose_spec.choose_spec.2.2.2.2.1
  boundary_eq := by
    obtain ⟨-, -, -, -, -, hi₀, hi₁⟩ := (exists_collars W).choose_spec.choose_spec
    have h : ∀ p : EuclideanHalfSpace 1, p.1 0 = 0 ↔ p = halfLineMk 0 := fun p =>
      ⟨fun hp => by rw [← halfLineMk_coord p, show halfLineCoord p = 0 from hp],
        fun hp => hp ▸ halfLineCoord_mk_of_nonneg le_rfl⟩
    have key : ∀ {N : Type} (c : EuclideanHalfSpace 1 × N → W.W) (i : N → W.W),
        (∀ m, c (halfLineMk 0, m) = i m) → c '' {p | p.1.1 0 = 0} = range i := by
      intro N c i hc
      ext w
      constructor
      · rintro ⟨⟨u, m⟩, hu, rfl⟩
        exact ⟨m, by rw [(h u).1 hu, hc]⟩
      · rintro ⟨m, rfl⟩
        exact ⟨(halfLineMk 0, m), (h _).2 rfl, hc m⟩
    exact W.range_union.symm.trans
      (congrArg₂ (· ∪ ·) (key _ _ hi₀).symm (key _ _ hi₁).symm)

/-- The bottom of the incoming collar is the incoming base. -/
theorem cobordismBordism_inCollar (m : W.xBase₀.M) :
    (cobordismBordism W).inCollar (halfLineMk 0, m) = W.incl₀ m :=
  (exists_collars W).choose_spec.choose_spec.2.2.2.2.2.1 m

/-- The bottom of the outgoing collar is the outgoing base. -/
theorem cobordismBordism_outCollar (m : W.xBase₁.M) :
    (cobordismBordism W).outCollar (halfLineMk 0, m) = W.incl₁ m :=
  (exists_collars W).choose_spec.choose_spec.2.2.2.2.2.2 m

end DefectTQFT.SurgeryHQFT

end
