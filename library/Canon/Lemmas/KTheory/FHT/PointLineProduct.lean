/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SymbolSum
import Canon.Lemmas.KTheory.FHT.ProductRestrict
import Canon.Lemmas.KTheory.FHT.RepresentationClass
import Canon.Lemmas.KTheory.FHT.ThomInjective

/-!
# Exterior products of classes at a point with classes of functions

Over a point let a frame be moved by a unitary representation `π` of the group, and let a unit
vector be an eigenvector with the character `ν`.  The line of the vector takes sections of no
twisting to sections of a pairing with no twisting, and a class at the point that realises a
representation `V` times a class `u` of no twisting is the image of the class whose functions
are those of `u` times the class of `ν⁻¹ V`.

## Main definitions and results

* `KTheory.invTwistRep`: a representation times the inverse of a character.
* `KTheory.CompactOperatorBundle.pointPairing`: the pairing of two untwisted bases, one a point.
* `KTheory.CompactOperatorBundle.map_scalarValues_pointProduct`: the product with a class at a
  point without twisting.
* `KTheory.CompactOperatorBundle.exists_invariantLine`: the line of an eigenvector.
* `KTheory.CompactOperatorBundle.exists_lineProduct`: the product.
-/

noncomputable section

open Topology InnerProductSpace
open scoped OnePoint

namespace KTheory

/-- A representation times the inverse of a character. -/
def invTwistRep {G : Type*} [Group G] {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ) (ν : G →* ℂ) :
    G →* Matrix (Fin k) (Fin k) ℂ where
  toFun g := (ν g)⁻¹ • V g
  map_one' := by simp
  map_mul' g g' := by rw [map_mul, map_mul, mul_inv, smul_mul_smul_comm]

/-- The values of such a representation. -/
theorem invTwistRep_apply {G : Type*} [Group G] {k : ℕ} (V : G →* Matrix (Fin k) (Fin k) ℂ)
    (ν : G →* ℂ) (g : G) : invTwistRep V ν g = (ν g)⁻¹ • V g :=
  rfl

/-- A character has no zero. -/
theorem monoidHom_complex_ne_zero {G : Type*} [Group G] (ν : G →* ℂ) (g : G) : ν g ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := ν g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])

/-- A representation times the inverse of a continuous character is continuous. -/
theorem continuous_invTwistRep {G : Type*} [Group G] [TopologicalSpace G] {k : ℕ}
    {V : G →* Matrix (Fin k) (Fin k) ℂ} {ν : G →* ℂ} (hV : Continuous V) (hν : Continuous ν) :
    Continuous (invTwistRep V ν) :=
  (hν.inv₀ (monoidHom_complex_ne_zero ν)).smul hV

namespace CompactOperatorBundle

/-- The scalar of an operator of `ℂ` is its value at one. -/
theorem scalarOf_apply (T : ℂ →L[ℂ] ℂ) : scalarOf T = T 1 :=
  rfl

/-- The value of a section of a twisting with Hilbert space `ℂ` is a scalar. -/
theorem eq_scalarOf_smul_one (T : ℂ →L[ℂ] ℂ) : T = scalarOf T • (1 : ℂ →L[ℂ] ℂ) :=
  ContinuousLinearMap.ext_ring (show T 1 = T 1 * 1 from (mul_one _).symm)

variable {G Y X X' H H' Q P' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [Unique Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace P'] [MulAction G P']
  {σ : CompactOperatorBundle G Y H Q} {τ' : CompactOperatorBundle G X' H' P'}
  {f : EquivariantMap G (Y × X) X'}

section Scalar

variable (G Y X)

/-- The map over a point of itself. -/
abbrev pointId : EquivariantMap G Y Y := ⟨ContinuousMap.id _, fun _ _ => rfl⟩

/-- The pairing of no twisting over a point with no twisting over a space. -/
abbrev pointPairing :=
  (trivialTwisting G Y ℂ).scalarPairing (pointId G Y) (V := X)

/-- A frame over the point. -/
def pointFrame : (trivialTwisting G Y ℂ).PullbackFrames (pointId G Y) :=
  ⟨(default, unitFrame G default), rfl⟩

variable {G Y X}

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A section over the point has one value. -/
theorem apply_pointFrame (a : ((trivialTwisting G Y ℂ).pullback (pointId G Y)).sectionAlgebra)
    (q : (trivialTwisting G Y ℂ).PullbackFrames (pointId G Y)) : a.1 q = a.1 (pointFrame G Y) :=
  ((trivialTwisting G Y ℂ).pullback (pointId G Y)).apply_eq_of_proj_eq a (Subsingleton.elim _ _)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The scalar of a class at the point commutes with the actions. -/
theorem valueAt_pointFrame_action (g : G)
    (a : Unitization ℂ ((trivialTwisting G Y ℂ).pullback (pointId G Y)).sectionAlgebra) :
    ((trivialTwisting G Y ℂ).pullback (pointId G Y)).valueAt (pointFrame G Y)
        (((trivialTwisting G Y ℂ).pullback (pointId G Y)).action g a) =
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g
        (((trivialTwisting G Y ℂ).pullback (pointId G Y)).valueAt (pointFrame G Y) a) := by
  show _ = ((trivialTwisting G Y ℂ).pullback (pointId G Y)).valueAt (pointFrame G Y) a
  rw [valueAt_apply, valueAt_apply, fst_action, snd_action]
  exact congrArg (fun T : ℂ →L[ℂ] ℂ => a.fst + T 1) (apply_pointFrame a.snd (g⁻¹ • pointFrame G Y))

variable (G Y X)

/-- The slice over the point of a section over the pairs. -/
def pointSlice :
    ((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).sectionAlgebra →ₙₐ[ℂ]
      (trivialTwisting G X ℂ).sectionAlgebra :=
  ((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).sectionsComp
    (trivialTwisting G X ℂ) (Homeomorph.uniqueProd Y X).symm.isProperMap
    (fun r => (pointPairing G Y X).frame (pointFrame G Y) r)
    ((pointPairing G Y X).continuous_frame.comp (continuous_const.prodMk continuous_id))
    (fun r => ((pointPairing G Y X).proj_frame _ r).trans (Prod.ext (Subsingleton.elim _ _) rfl))
    fun r z => by
      obtain ⟨w, hw, h⟩ := (pointPairing G Y X).frame_act_right (pointFrame G Y) r z
      rw [show w = z from Subtype.ext (hw.trans (eq_scalarOf_smul_one _).symm)] at h
      exact h

variable {G Y X}

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] in
/-- The values of a section over the pairs are those of its slice. -/
theorem apply_pointPairing_frame
    (c : ((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).sectionAlgebra)
    (q : (trivialTwisting G Y ℂ).PullbackFrames (pointId G Y))
    (r : (trivialProjectiveRep G ℂ).Frames X) :
    c.1 ((pointPairing G Y X).frame q r) = (pointSlice G Y X c).1 r :=
  ((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).apply_eq_of_proj_eq c
    (((pointPairing G Y X).proj_frame q r).trans
      (((congrArg (fun y : Y => (y, (trivialTwisting G X ℂ).proj r))
        (Subsingleton.elim _ _))).trans ((pointPairing G Y X).proj_frame (pointFrame G Y) r).symm))

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] in
/-- The slice commutes with the translations. -/
theorem pointSlice_translate (g : G)
    (c : ((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).sectionAlgebra) :
    pointSlice G Y X
        (((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).translate g c) =
      (trivialTwisting G X ℂ).translate g (pointSlice G Y X c) :=
  Subtype.ext (funext fun r => by
    show c.1 (g⁻¹ • (pointPairing G Y X).frame (pointFrame G Y) r) =
      (pointSlice G Y X c).1 (g⁻¹ • r)
    rw [← (pointPairing G Y X).frame_smul, apply_pointPairing_frame])

variable (G Y) in
/-- The scalar value at the point of the normed algebra of its sections. -/
def pointEval :
    WithLp 1 (Unitization ℂ ((trivialTwisting G Y ℂ).pullback (pointId G Y)).Sections) →ₐ[ℂ] ℂ :=
  scalarOf.comp ((Pi.evalAlgHom ℂ (fun _ => ℂ →L[ℂ] ℂ) (pointFrame G Y)).comp
    ((AlgHom.snd ℂ ℂ _).comp
      (scalarAndValues ((trivialTwisting G Y ℂ).pullback (pointId G Y)))))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The scalar value is continuous. -/
theorem continuous_pointEval : Continuous (pointEval G Y) := by
  have h : ⇑(pointEval G Y) = fun r =>
      (WithLp.ofLp r).fst + (WithLp.ofLp r).snd (pointFrame G Y) 1 := funext fun r => by
    simp [pointEval, scalarAndValues_apply, scalarOf_apply]
  rw [h]
  exact AlgAction.continuous_fst_ofLp.add
    ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.comp
      ((AddMonoidHomClass.continuous_of_bound
        (((trivialTwisting G Y ℂ).pullback (pointId G Y)).frameEval (pointFrame G Y)) 1 fun s => by
          simpa using s.norm_apply_le (pointFrame G Y)).comp AlgAction.continuous_snd_ofLp))

/-- The scalar value commutes with the actions. -/
theorem pointEval_action (g : G)
    (r : WithLp 1 (Unitization ℂ ((trivialTwisting G Y ℂ).pullback (pointId G Y)).Sections)) :
    pointEval G Y (((trivialTwisting G Y ℂ).pullback (pointId G Y)).sectionsAction.l1Action g r) =
      pointEval G Y r := by
  simp only [pointEval, AlgHom.comp_apply, scalarAndValues_apply, AlgHom.snd_apply,
    Pi.evalAlgHom_apply, AlgAction.l1Action_apply, AlgAction.unitAction_apply, sectionsAction]
  simp
  exact congrArg scalarOf (apply_pointFrame ⟨_, Sections.isSection _⟩ (g⁻¹ • (pointFrame G Y)))

variable (G Y X) in
/-- The functions of the algebra of products with the point. -/
def pointValues : (pointPairing G Y X).productAlgebra →ₐ[ℂ] C(OnePoint X, ℂ) :=
  ((pointEval G Y).compLeftContinuous ℂ continuous_pointEval).comp
    ((trivialTwisting G Y ℂ).thomValues (pointId G Y) X)

/-- The functions commute with the actions. -/
theorem pointValues_action (g : G) (d : (pointPairing G Y X).productAlgebra) :
    pointValues G Y X ((pointPairing G Y X).productAction g d) =
      onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g (pointValues G Y X d) :=
  ContinuousMap.ext fun z => by
    show pointEval G Y ((trivialTwisting G Y ℂ).thomValues (pointId G Y) X
        ((pointPairing G Y X).productAction g d) z) = pointEval G Y
      ((trivialTwisting G Y ℂ).thomValues (pointId G Y) X d (onePointTranslation X g⁻¹ z))
    rw [(trivialTwisting G Y ℂ).thomValues_action (pointId G Y) X]
    exact pointEval_action g _

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A class at the point becomes a constant. -/
theorem pointValues_left
    (a : Unitization ℂ ((trivialTwisting G Y ℂ).pullback (pointId G Y)).sectionAlgebra) :
    pointValues G Y X ((pointPairing G Y X).commutingMaps.left a) =
      constAlgHom
        (((trivialTwisting G Y ℂ).pullback (pointId G Y)).valueAt (pointFrame G Y) a) := by
  refine ContinuousMap.ext fun z => ?_
  show pointEval G Y ((trivialTwisting G Y ℂ).thomValues (pointId G Y) X _ z) = _
  rw [(trivialTwisting G Y ℂ).thomValues_left (pointId G Y) X, constAlgHom_apply]
  simp [pointEval, scalarAndValues_toNormed, valueAt_apply, scalarOf_apply]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A function becomes itself. -/
theorem pointValues_right (b : Unitization ℂ (trivialTwisting G X ℂ).sectionAlgebra) :
    pointValues G Y X ((pointPairing G Y X).commutingMaps.right b) =
      scalarFun ℂ X (scalarValues G X b) :=
  ContinuousMap.ext fun z => by
    show pointEval G Y ((trivialTwisting G Y ℂ).thomValues (pointId G Y) X _ z) = _
    rw [(trivialTwisting G Y ℂ).thomValues_right (pointId G Y) X]
    exact (pointEval G Y).commutes _

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- A section over the pairs becomes the functions of its slice. -/
theorem pointValues_target (c : Unitization ℂ
    ((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).sectionAlgebra) :
    pointValues G Y X ((pointPairing G Y X).targetMap c) =
      scalarValues G X (sectionUnitMap (pointSlice G Y X) c) := by
  refine ContinuousMap.ext fun z => ?_
  refine (congrArg (fun F => scalarOf (F.2 (pointFrame G Y)))
    ((trivialTwisting G Y ℂ).scalarAndValues_thomValues (pointId G Y) X _ z)).trans ?_
  induction z using OnePoint.rec with
  | infty =>
    rw [ambientValue_infty, Pairing.targetMap_fst, scalarValues_infty, fst_sectionUnitMap,
      Unitization.algebraMap_eq_inl, Unitization.fst_inl, Unitization.snd_inl]
    exact (congrArg scalarOf (add_zero _)).trans (by simp [scalarOf_apply])
  | coe x =>
    rw [ambientValue_coe]
    refine (congrArg scalarOf (Pairing.targetMap_value _ c (pointFrame G Y) (unitFrame G x))).trans
      ?_
    rw [apply_pointPairing_frame]
    refine Eq.trans ?_ (valueAt_apply _ _ _).symm
    rw [fst_sectionUnitMap, snd_sectionUnitMap, map_add, scalarOf_apply, scalarOf_apply]
    simp [Algebra.algebraMap_eq_smul_one]

/-- **The product with a class at a point without twisting** has the functions of the exterior
product, for a class whose idempotent is a scalar multiple of the identity. -/
theorem map_scalarValues_pointProduct {k : ℕ} {W : G →* Matrix (Fin k) (Fin k) ℂ}
    (hW : Continuous W)
    {e₀ : EquivariantIdempotent ((trivialTwisting G Y ℂ).pullback (pointId G Y)).action}
    (hl₀ : equivariantK0.map
      (((trivialTwisting G Y ℂ).pullback (pointId G Y)).valueAt (pointFrame G Y))
      (valueAt_pointFrame_action) (equivariantK0.of e₀) = repClass W hW)
    {u : equivariantK0 (trivialTwisting G X ℂ).action}
    {w₀ : equivariantK0 ((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).action}
    (hw₀ : (pointPairing G Y X).IsProduct (equivariantK0.of e₀) u w₀) :
    equivariantK0.map (scalarValues G X) scalarValues_action
        (equivariantK0.map (sectionUnitMap (pointSlice G Y X))
          (sectionUnitMap_action _ pointSlice_translate) w₀) =
      exteriorMul X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
        (equivariantK0.map (scalarValues G X) scalarValues_action u) (repClass W hW) := by
  rw [← hl₀]
  refine Eq.trans ?_ (map_cross_eq_exteriorMul (σ := (1 : G →* (ℂ →ₐ[ℂ] ℂ)))
    (pointPairing G Y X).commutingMaps (pointValues G Y X) (hσ := fun _ => continuous_id)
    pointValues_action _ valueAt_pointFrame_action (scalarValues G X) scalarValues_action
    pointValues_left pointValues_right (equivariantK0.of e₀) u)
  refine Eq.trans ?_ (congrArg _ hw₀.map_eq_cross)
  have hf : ∀ g a, (scalarValues G X).comp (sectionUnitMap (pointSlice G Y X))
      (((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).action g a) =
      onePointAction X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id) g
        ((scalarValues G X).comp (sectionUnitMap (pointSlice G Y X)) a) := fun g a => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply,
      sectionUnitMap_action (pointSlice G Y X) pointSlice_translate, scalarValues_action]
  exact (k0_map_map_eq _ _ _ scalarValues_action _ hf (fun _ => rfl) w₀).trans
    (k0_map_map_eq _ _ _ pointValues_action _ hf (fun c => pointValues_target c) w₀).symm

variable (G Y) in
/-- The unit of the sections over the point. -/
def pointUnit : ((trivialTwisting G Y ℂ).pullback (pointId G Y)).sectionAlgebra :=
  ⟨fun _ => 1, continuous_const, fun _ => isCompactOperator_id (E := ℂ),
    fun _ u => by rw [mul_one]; exact (Unitary.star_mul_self_of_mem u.2).symm,
    fun _ _ => ⟨Set.univ, Set.subsingleton_univ.finite.isCompact,
      fun _ h => absurd (Set.mem_univ _) h⟩⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The unit at the point is an idempotent. -/
theorem pointUnit_mul_self : pointUnit G Y * pointUnit G Y = pointUnit G Y :=
  Subtype.ext (funext fun _ => one_mul 1)

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The unit at the point is invariant. -/
theorem action_pointUnit (g : G) :
    ((trivialTwisting G Y ℂ).pullback (pointId G Y)).action g
        (pointUnit G Y : Unitization ℂ _) = pointUnit G Y := by
  exact Unitization.ext (fst_action _ g _) (snd_action _ g _)

variable (Y) in
/-- The idempotent at the point of a representation. -/
abbrev pointIdempotent {k : ℕ} (W : G →* Matrix (Fin k) (Fin k) ℂ) (hW : Continuous W) :
    EquivariantIdempotent ((trivialTwisting G Y ℂ).pullback (pointId G Y)).action where
  rank := k
  rep := W
  continuous_rep := hW
  matrix := Matrix.diagonal fun _ => (pointUnit G Y : Unitization ℂ _)
  isIdempotentElem := by
    rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Unitization.inr_mul, pointUnit_mul_self]
  equivariant g := by
    rw [Matrix.diagonal_map (map_zero _)]
    ext1 i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, action_pointUnit, Matrix.map_apply]
    exact Algebra.commutes (W g i j) _

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The class of a representation at the point has rank zero at infinity. -/
theorem augmentation_pointIdempotent {k : ℕ} (W : G →* Matrix (Fin k) (Fin k) ℂ)
    (hW : Continuous W) :
    ((trivialTwisting G Y ℂ).pullback (pointId G Y)).augmentation
      (equivariantK0.of (pointIdempotent Y W hW)) = 0 := by
  rw [← idemClass_matrix]
  refine (map_idemClass _ _ _ _ _).trans
    ((idemClass_of_eq _ _ IsIdempotentElem.zero _ intertwines_zero ?_).trans (idemClass_zero _))
  refine Matrix.ext fun (i j : Fin k) => ?_
  by_cases h : i = j <;> simp [pointIdempotent, h]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The scalars of the class of a representation at the point are its class. -/
theorem map_valueAt_pointIdempotent {k : ℕ} (W : G →* Matrix (Fin k) (Fin k) ℂ)
    (hW : Continuous W) :
    equivariantK0.map (((trivialTwisting G Y ℂ).pullback (pointId G Y)).valueAt (pointFrame G Y))
      valueAt_pointFrame_action (equivariantK0.of (pointIdempotent Y W hW)) = repClass W hW := by
  rw [← idemClass_matrix]
  refine (map_idemClass _ _ _ _ _).trans (idemClass_of_eq _ _ _ _ _ ?_)
  refine Matrix.ext fun (i j : Fin k) => ?_
  by_cases h : i = j <;> simp [pointUnit, h, valueAt_apply, Matrix.one_apply]

end Scalar

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X] [MulAction G X]
  [ContinuousSMul G X] in
/-- **The line of an eigenvector** is an invariant idempotent section. -/
theorem exists_invariantLine {p : Q} {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ g, g • p = σ.act p (π g)) {v : H} (hv : ‖v‖ = 1) {ν : G →* ℂ}
    (heig : ∀ g, (π g : H →L[ℂ] H) v = ν g • v) :
    ∃ E : σ.sectionAlgebra, E.1 p = rankOne ℂ v v ∧ E * E = E ∧
      ∀ g, σ.translate g E = E := by
  obtain ⟨E₀, hE₀⟩ := σ.exists_frameEval_eq p (isCompactOperator_rankOne_apply v v)
  let E : σ.sectionAlgebra := ⟨⇑E₀, E₀.isSection⟩
  have hEp : E.1 p = rankOne ℂ v v := hE₀
  have hνn : ∀ g, starRingEnd ℂ (ν g) * ν g = 1 := fun g => by
    have h := Unitary.norm_map (π g) v
    rw [heig, norm_smul, hv, mul_one] at h
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, h]
    simp
  have hEE : E * E = E := by
    refine Unitization.inr_injective (R := ℂ) (σ.eq_of_operatorAt_eq p (by simp) ?_)
    rw [operatorAt_inr, operatorAt_inr]
    show E.1 p * E.1 p = E.1 p
    rw [hEp]
    exact (isIdempotentElem_rankOne_self hv).eq
  have hEinv : ∀ g, σ.translate g E = E := fun g => by
    have hc : σ.action g (E : Unitization ℂ σ.sectionAlgebra) = (σ.translate g E : _) :=
      Unitization.ext (σ.fst_action g _) (σ.snd_action g _)
    refine Unitization.inr_injective (R := ℂ) (σ.eq_of_operatorAt_eq p (by simp) ?_)
    rw [← hc, σ.operatorAt_action (hπ g), operatorAt_inr, hEp]
    refine ContinuousLinearMap.ext fun x => ?_
    have hs : star (π g : H →L[ℂ] H) v = starRingEnd ℂ (ν g) • v := by
      conv_lhs => rw [show v = starRingEnd ℂ (ν g) • (π g : H →L[ℂ] H) v by
        rw [heig, smul_smul, hνn, one_smul]]
      rw [map_smul, star_apply_apply]
    have hi : inner ℂ v (star (π g : H →L[ℂ] H) x) = starRingEnd ℂ (ν g) * inner ℂ v x := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, heig,
        inner_smul_left]
    simp only [mul_apply_eq_comp, rankOne_apply, map_smul, heig, hi, smul_smul]
    rw [mul_comm (starRingEnd ℂ (ν g)), mul_assoc, hνn, mul_one]
  exact ⟨E, hEp, hEE, hEinv⟩

omit [IsTopologicalGroup G] [CompactSpace G] [Unique Y] [T2Space X] in
/-- **An invariant idempotent section times functions** gives sections of a pairing. -/
theorem exists_leftMulHom (μ : Pairing σ (trivialTwisting G X ℂ) τ' f) (hf : IsHomeomorph f.1)
    {E : σ.sectionAlgebra} (hEE : E * E = E) (hEinv : ∀ g, σ.translate g E = E) :
    ∃ φ : (trivialTwisting G X ℂ).sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra,
      (∀ g b, φ ((trivialTwisting G X ℂ).translate g b) = τ'.translate g (φ b)) ∧
      ∀ b q r, (φ b).1 (μ.frame q r) = μ.left (E.1 q) * μ.right (b.1 r) := by
  have hEq : ∀ (g : G) q, E.1 (g • q) = E.1 q := fun g q => by
    conv_lhs => rw [← hEinv g]
    show E.1 (g⁻¹ • g • q) = E.1 q
    rw [inv_smul_smul]
  choose φ' hφ' using fun b => μ.exists_section_left_mul_right hf E b
  have hext := fun {c c' : τ'.sectionAlgebra} => μ.section_ext (c := c) (c' := c') hf.surjective
  let φ : (trivialTwisting G X ℂ).sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra :=
    { toFun := φ'
      map_smul' := fun z b => hext fun q r => by
        show _ = z • (φ' b).1 (μ.frame q r)
        rw [hφ', hφ', ← mul_smul_comm, ← map_smul]
        rfl
      map_zero' := hext fun q r => by
        show _ = (0 : H' →L[ℂ] H')
        rw [hφ']
        show _ * μ.right 0 = 0
        rw [map_zero, mul_zero]
      map_add' := fun b b' => hext fun q r => by
        show _ = (φ' b).1 (μ.frame q r) + (φ' b').1 (μ.frame q r)
        rw [hφ', hφ', hφ', ← mul_add, ← map_add]
        rfl
      map_mul' := fun b b' => hext fun q r => by
        show _ = (φ' b).1 (μ.frame q r) * (φ' b').1 (μ.frame q r)
        rw [hφ', hφ', hφ', mul_assoc, ← mul_assoc (μ.right _),
          ← (μ.commute_left_right _ _).eq, mul_assoc, ← map_mul μ.right, ← mul_assoc, ← map_mul,
          show E.1 q * E.1 q = E.1 q from congrFun (congrArg Subtype.val hEE) q]
        rfl }
  have hφv : ∀ b q r, (φ b).1 (μ.frame q r) = μ.left (E.1 q) * μ.right (b.1 r) := hφ'
  have hφ : ∀ g b, φ ((trivialTwisting G X ℂ).translate g b) = τ'.translate g (φ b) := fun g b =>
    hext fun q r => by
      show _ = (φ b).1 (g⁻¹ • μ.frame q r)
      rw [hφv, ← μ.frame_smul, hφv, hEq]
      rfl
  exact ⟨φ, hφ, hφv⟩

/-- The map of the scalars at the point along an idempotent section. -/
def lineMap {E : σ.sectionAlgebra} (hEE : E * E = E) :
    ((trivialTwisting G Y ℂ).pullback (pointId G Y)).sectionAlgebra →ₙₐ[ℂ] σ.sectionAlgebra where
  toFun a := scalarOf (a.1 (pointFrame G Y)) • E
  map_smul' z a := by
    rw [show (z • a).1 (pointFrame G Y) = z • a.1 (pointFrame G Y) from rfl, map_smul, smul_assoc,
      MonoidHom.id_apply]
  map_zero' := by
    rw [show ((0 : ((trivialTwisting G Y ℂ).pullback (pointId G Y)).sectionAlgebra)).1
      (pointFrame G Y) = 0 from rfl, map_zero, zero_smul]
  map_add' a b := by
    rw [show (a + b).1 (pointFrame G Y) = a.1 (pointFrame G Y) + b.1 (pointFrame G Y) from rfl,
      map_add, add_smul]
  map_mul' a b := by
    rw [show (a * b).1 (pointFrame G Y) = a.1 (pointFrame G Y) * b.1 (pointFrame G Y) from rfl,
      map_mul, smul_mul_smul_comm, hEE]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The map commutes with the translations when the section is invariant. -/
theorem lineMap_translate {E : σ.sectionAlgebra} (hEE : E * E = E)
    (hEinv : ∀ g, σ.translate g E = E) (g : G)
    (a : ((trivialTwisting G Y ℂ).pullback (pointId G Y)).sectionAlgebra) :
    lineMap hEE (((trivialTwisting G Y ℂ).pullback (pointId G Y)).translate g a) =
      σ.translate g (lineMap hEE a) := by
  show scalarOf (a.1 (g⁻¹ • (pointFrame G Y))) • E =
    σ.translate g (scalarOf (a.1 (pointFrame G Y)) • E)
  rw [apply_pointFrame a (g⁻¹ • (pointFrame G Y)), map_smul, hEinv]

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] in
/-- The map is compatible with the product with functions. -/
theorem isPairingMap_lineMap (μ : Pairing σ (trivialTwisting G X ℂ) τ' f) {E : σ.sectionAlgebra}
    (hEE : E * E = E) (φ : (trivialTwisting G X ℂ).sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra)
    (hφv : ∀ b q r, (φ b).1 (μ.frame q r) = μ.left (E.1 q) * μ.right (b.1 r)) :
    Pairing.IsPairingMap (pointPairing G Y X) μ (lineMap hEE) (NonUnitalAlgHom.id ℂ _)
      (φ.comp (pointSlice G Y X)) := by
  have hl : ∀ a (q : (trivialTwisting G Y ℂ).PullbackFrames (pointId G Y)) (q' : Q),
      μ.left ((lineMap hEE a).1 q') = scalarOf (a.1 q) • μ.left (E.1 q') := fun a q q' => by
    rw [apply_pointFrame a q]
    show μ.left (scalarOf (a.1 (pointFrame G Y)) • E.1 q') = _
    exact map_smul μ.left _ _
  have hs : ∀ (b : (trivialTwisting G X ℂ).sectionAlgebra)
      (r : (trivialProjectiveRep G ℂ).Frames X),
      μ.right (b.1 r) = scalarOf (b.1 r) • (1 : H' →L[ℂ] H') := fun b r => by
    conv_lhs => rw [eq_scalarOf_smul_one (b.1 r), map_smul, map_one]
  have hc : ∀ c q' r, ((φ.comp (pointSlice G Y X)) c).1 (μ.frame q' r) =
      scalarOf ((pointSlice G Y X c).1 r) • μ.left (E.1 q') := fun c q' r => by
    rw [NonUnitalAlgHom.comp_apply, hφv, hs, mul_smul_comm, mul_one]
  have hv₀ : ∀ c q r, scalarOf ((pointSlice G Y X c).1 r) =
      scalarOf (c.1 ((pointPairing G Y X).frame q r)) := fun c q r => by
    rw [apply_pointPairing_frame]
  have hr₀ : ∀ T : ℂ →L[ℂ] ℂ, scalarOf ((pointPairing G Y X).right T) = scalarOf T :=
    fun T => scalarOf.commutes (scalarOf T)
  have hl₀ : ∀ T : ℂ →L[ℂ] ℂ, (pointPairing G Y X).left T = T := fun _ => rfl
  have hEq' : ∀ q', μ.left (E.1 q') * μ.left (E.1 q') = μ.left (E.1 q') := fun q' => by
    rw [← map_mul, show E.1 q' * E.1 q' = E.1 q' from congrFun (congrArg Subtype.val hEE) q']
  constructor <;> intro a b c h q' r <;>
    rw [hc, hv₀ _ (pointFrame G Y), h (pointFrame G Y) r] <;>
    simp only [NonUnitalAlgHom.coe_id, id_eq, map_mul, hc, hv₀ _ (pointFrame G Y),
      hl _ (pointFrame G Y), hs, hl₀, hr₀, smul_mul_smul_comm, mul_one, one_mul, hEq']

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The copies of an eigenline with `ν⁻¹ V` give a class that realises `V`. -/
theorem of_diagonal_eq_of_realisation {p : Q} {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ g, g • p = σ.act p (π g)) {v : H} (hv : ‖v‖ = 1) {ν : G →* ℂ}
    (heig : ∀ g, (π g : H →L[ℂ] H) v = ν g • v) {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    {e : EquivariantIdempotent σ.action} (he : ∀ i j, (e.matrix i j).fst = 0)
    {T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)} (hT : Function.Injective T)
    (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hV : ∀ g w, T ((V g).mulVec w) = tensorAction e.rep π g (T w))
    {E : σ.sectionAlgebra} (hEp : E.1 p = rankOne ℂ v v)
    {M : Matrix (Fin k) (Fin k) (Unitization ℂ σ.sectionAlgebra)}
    (hM : M = Matrix.diagonal fun _ => (E : Unitization ℂ σ.sectionAlgebra))
    {hc : Continuous (invTwistRep V ν)} (hid : IsIdempotentElem M)
    (heq : Intertwines σ.action (invTwistRep V ν) (invTwistRep V ν) M) :
    equivariantK0.of ⟨k, invTwistRep V ν, hc, M, hid, heq⟩ = equivariantK0.of e := by
  subst hM
  let T' : (Fin k → ℂ) →ₗ[ℂ] (Fin k → H) :=
    { toFun := fun w i => w i • v
      map_add' := fun w w' => funext fun i => add_smul _ _ _
      map_smul' := fun z w => funext fun i => mul_smul _ _ _ }
  have hop : ∀ (x : Fin k → H) i, matrixOperator p
      (Matrix.diagonal fun _ : Fin k => (E : Unitization ℂ σ.sectionAlgebra)) x i =
        inner ℂ v (x i) • v := fun x i => by
    rw [matrixOperator_apply, Finset.sum_eq_single i (fun j _ hj => by
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hj), map_zero]; simp) (by simp),
      Matrix.diagonal_apply_eq, operatorAt_inr, hEp, rankOne_apply]
  refine equivariantK0.of_eq_of_equivalent (equivalent_of_realisation (V := V) (T' := T) (T := T')
    hπ (fun i j => ?_) he (fun w w' h => funext fun i => ?_) hT ?_ hr (fun g w => ?_) hV)
  · dsimp only at i j ⊢
    by_cases h : i = j <;> simp [h]
  · exact smul_left_injective ℂ (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero) : v ≠ 0)
      (congrFun h i)
  · refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨w, rfl⟩
      exact ⟨fun i => w i • v, funext fun i => (hop _ i).trans
        (by simp [hv, T'])⟩
    · rintro ⟨x, rfl⟩
      exact ⟨fun i => inner ℂ v (x i), funext fun i => (hop x i).symm⟩
  · dsimp only
    funext i
    show ((V g).mulVec w) i • v = _
    rw [tensorAction_apply]
    show _ = ∑ j : Fin k, invTwistRep V ν g i j • (π g : H →L[ℂ] H) (w j • v)
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, invTwistRep_apply, map_smul, heig,
      smul_smul, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => congrArg (· • v) ?_
    field_simp [monoidHom_complex_ne_zero ν g]

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- The map takes the class of `ν⁻¹ V` at the point to a class that realises `V`. -/
theorem map_lineMap_pointIdempotent {p : Q} {π : G →* unitary (H →L[ℂ] H)}
    (hπ : ∀ g, g • p = σ.act p (π g)) {v : H} (hv : ‖v‖ = 1) {ν : G →* ℂ} (hνc : Continuous ν)
    (heig : ∀ g, (π g : H →L[ℂ] H) v = ν g • v) {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    (hVc : Continuous V) {e : EquivariantIdempotent σ.action}
    (he : ∀ i j, (e.matrix i j).fst = 0) {T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)}
    (hT : Function.Injective T) (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hV : ∀ g w, T ((V g).mulVec w) = tensorAction e.rep π g (T w))
    {E : σ.sectionAlgebra} (hEp : E.1 p = rankOne ℂ v v) (hEE : E * E = E)
    (hEinv : ∀ g, σ.translate g E = E) :
    equivariantK0.map (sectionUnitMap (lineMap (Y := Y) hEE))
        (sectionUnitMap_action _ (lineMap_translate hEE hEinv))
        (equivariantK0.of (pointIdempotent Y (invTwistRep V ν) (continuous_invTwistRep hVc hνc))) =
      equivariantK0.of e := by
  refine (equivariantK0.map_of _ _ _).trans
    (of_diagonal_eq_of_realisation hπ hv heig he hT hr hV hEp ?_ _ _)
  refine (Matrix.diagonal_map (map_zero _)).trans (congrArg Matrix.diagonal (funext fun i => ?_))
  have h₁ : lineMap (Y := Y) hEE (pointUnit G Y) = E := by
    show scalarOf (1 : ℂ →L[ℂ] ℂ) • E = E
    rw [map_one, one_smul]
  exact Unitization.ext (fst_sectionUnitMap _ _) ((snd_sectionUnitMap _ _).trans h₁)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X] in
/-- The map takes products with functions to products. -/
theorem isProduct_lineMap (μ : Pairing σ (trivialTwisting G X ℂ) τ' f) (hf : IsHomeomorph f.1)
    {E : σ.sectionAlgebra} (hEE : E * E = E) (hEinv : ∀ g, σ.translate g E = E)
    {φ : (trivialTwisting G X ℂ).sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra}
    (hφ : ∀ g b, φ ((trivialTwisting G X ℂ).translate g b) = τ'.translate g (φ b))
    (hφv : ∀ b q r, (φ b).1 (μ.frame q r) = μ.left (E.1 q) * μ.right (b.1 r))
    {a : equivariantK0 ((trivialTwisting G Y ℂ).pullback (pointId G Y)).action}
    {u : equivariantK0 (trivialTwisting G X ℂ).action}
    {w₀ : equivariantK0 ((trivialTwisting G Y ℂ).pullback (compFst (V := X) (pointId G Y))).action}
    (hw₀ : (pointPairing G Y X).IsProduct a u w₀) :
    μ.IsProduct (equivariantK0.map (sectionUnitMap (lineMap (Y := Y) hEE))
        (sectionUnitMap_action _ (lineMap_translate hEE hEinv)) a) u
      (equivariantK0.map (sectionUnitMap φ) (sectionUnitMap_action φ hφ)
        (equivariantK0.map (sectionUnitMap (pointSlice G Y X))
          (sectionUnitMap_action _ pointSlice_translate) w₀)) := by
  have h := hw₀.map (isPairingMap_lineMap μ hEE φ hφv) hf
    (lineMap_translate hEE hEinv) (fun _ _ => rfl) (fun g c => by
      rw [NonUnitalAlgHom.comp_apply, NonUnitalAlgHom.comp_apply, pointSlice_translate, hφ])
  have hu₁ : ∀ hh, equivariantK0.map (sectionUnitMap (NonUnitalAlgHom.id ℂ
      (trivialTwisting G X ℂ).sectionAlgebra)) hh u = u := fun hh =>
    (k0_map_congr (f' := AlgHom.id ℂ _) (AlgHom.ext fun a => Unitization.ext
      (fst_sectionUnitMap _ a) (snd_sectionUnitMap _ a)) _ (fun _ _ => rfl) u).trans
      (k0_map_id (fun _ _ => rfl) u)
  rw [hu₁] at h
  refine (congrArg (μ.IsProduct _ _) ?_).mp h
  exact (k0_map_map_eq _ _ _ _ _ _ (fun c => Unitization.ext
    (by rw [fst_sectionUnitMap, fst_sectionUnitMap, fst_sectionUnitMap])
    (by rw [snd_sectionUnitMap, snd_sectionUnitMap, snd_sectionUnitMap]; rfl)) w₀).symm

/-- **The product of a class at a point with a class of functions.** -/
theorem exists_lineProduct (μ : Pairing σ (trivialTwisting G X ℂ) τ' f) (hf : IsHomeomorph f.1)
    {p : Q} {π : G →* unitary (H →L[ℂ] H)} (hπ : ∀ g, g • p = σ.act p (π g))
    {v : H} (hv : ‖v‖ = 1) {ν : G →* ℂ} (hνc : Continuous ν)
    (heig : ∀ g, (π g : H →L[ℂ] H) v = ν g • v) {k : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
    (hVc : Continuous V) {e : EquivariantIdempotent σ.action}
    (he : ∀ i j, (e.matrix i j).fst = 0) {T : (Fin k → ℂ) →ₗ[ℂ] (Fin e.rank → H)}
    (hT : Function.Injective T) (hr : Set.range T = Set.range (matrixOperator p e.matrix))
    (hV : ∀ g w, T ((V g).mulVec w) = tensorAction e.rep π g (T w))
    {u : equivariantK0 (trivialTwisting G X ℂ).action}
    (hu : (trivialTwisting G X ℂ).augmentation u = 0) :
    ∃ (E : σ.sectionAlgebra)
      (φ : (trivialTwisting G X ℂ).sectionAlgebra →ₙₐ[ℂ] τ'.sectionAlgebra)
      (hφ : ∀ g b, φ ((trivialTwisting G X ℂ).translate g b) = τ'.translate g (φ b))
      (w : equivariantK0 (trivialTwisting G X ℂ).action),
      E.1 p = rankOne ℂ v v ∧
      (∀ b q r, (φ b).1 (μ.frame q r) = μ.left (E.1 q) * μ.right (b.1 r)) ∧
      equivariantK0.map (scalarValues G X) scalarValues_action w =
        exteriorMul X (1 : G →* (ℂ →ₐ[ℂ] ℂ)) (fun _ => continuous_id)
          (equivariantK0.map (scalarValues G X) scalarValues_action u)
          (repClass (invTwistRep V ν) (continuous_invTwistRep hVc hνc)) ∧
      μ.IsProduct (equivariantK0.of e) u
        (equivariantK0.map (sectionUnitMap φ) (sectionUnitMap_action φ hφ) w) := by
  obtain ⟨E, hEp, hEE, hEinv⟩ := exists_invariantLine hπ hv heig
  obtain ⟨φ, hφ, hφv⟩ := exists_leftMulHom μ hf hEE hEinv
  have hf₀ : IsHomeomorph (ContinuousMap.id (Y × X)) := IsHomeomorph.id
  obtain ⟨w₀, hw₀, -⟩ := (pointPairing G Y X).existsUnique_isProduct hf₀
    (augmentation_pointIdempotent (Y := Y) (invTwistRep V ν) (continuous_invTwistRep hVc hνc)) hu
  refine ⟨E, φ, hφ, _, hEp, hφv,
    map_scalarValues_pointProduct _ (map_valueAt_pointIdempotent _ _) hw₀, ?_⟩
  rw [← map_lineMap_pointIdempotent (Y := Y) hπ hv hνc heig hVc he hT hr hV hEp hEE hEinv]
  exact isProduct_lineMap μ hf hEE hEinv hφ hφv hw₀

end CompactOperatorBundle

end KTheory
