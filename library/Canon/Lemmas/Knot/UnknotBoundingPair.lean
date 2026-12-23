/-
The zero surgery along the great circle and the cylinder over it.
-/
import Canon.Bordism.SingularBordismGroup
import Canon.Knot.TwistedIntersectionMatrix
import Canon.Knot.ZeroSurgeryOfLift
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.FundamentalCycle
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Knot.TwistedPrism
import Canon.Lemmas.Knot.UnknotLiftSurgery
import Canon.Lemmas.Knot.UnknotTubeOrientation
import Canon.Lemmas.Manifold.SignatureDeform
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.SingularHomology.ChainHom

/-!
# Two copies of the zero surgery along the great circle

`S¹ × S²` is the zero surgery of the 3-sphere along the great circle.  Turned over by the
antipodal map of the second factor it changes orientation and keeps the angle of the circle
factor, so its cylinder bounds two copies of it over which the angle extends.

## Main results

* `Knot.UnknotSurgery.exists_isLiftMeridian`: `S¹ × S²` is the zero surgery.
* `Knot.UnknotSurgery.preserves_neg_turnOver`: turning over reverses every orientation.
* `Knot.UnknotSurgery.isTwistedIntersectionMatrix_empty`: the twisted form of the cylinder has
  rank zero, as turning the circle factor once multiplies twisted cohomology by `t`.
* `Knot.UnknotSurgery.isSignature_zero`: the cylinder has signature zero.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial
open CategoryTheory Simplicial Opposite AlgebraicTopology Metric Set

noncomputable section

namespace Knot

namespace UnknotSurgery

open IsZeroSurgeryOfLift (circleSimplex chainImage chainClass)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- `S¹ × S²` with an orientation, as a closed oriented manifold. -/
abbrev closed (oN : Manifold.Orientation (𝓡 3) Carrier) : BordismB.ClosedOrientedManifold 3 where
  carrier := Carrier
  orientation := oN

/-- The antipodal map of the second factor is an involution. -/
theorem antipodeSnd_antipodeSnd (q : Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Surgery.Unknot.antipodeSnd (Surgery.Unknot.antipodeSnd q) = q :=
  Prod.ext rfl (neg_neg q.2)

/-- The antipodal map of the second factor. -/
def turnOver : Carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Carrier where
  toFun y := toCarrier (Surgery.Unknot.antipodeSnd (toCarrier.symm y))
  invFun y := toCarrier (Surgery.Unknot.antipodeSnd (toCarrier.symm y))
  left_inv y := by
    simp only [Diffeomorph.symm_apply_apply]
    rw [antipodeSnd_antipodeSnd, Diffeomorph.apply_symm_apply]
  right_inv y := by
    simp only [Diffeomorph.symm_apply_apply]
    rw [antipodeSnd_antipodeSnd, Diffeomorph.apply_symm_apply]
  contMDiff_toFun := toCarrier.contMDiff.comp
    (Surgery.Unknot.contMDiff_antipodeSnd.comp toCarrier.symm.contMDiff)
  contMDiff_invFun := toCarrier.contMDiff.comp
    (Surgery.Unknot.contMDiff_antipodeSnd.comp toCarrier.symm.contMDiff)

/-- Turning over keeps the angle of the circle factor. -/
theorem angle_turnOver (y : Carrier) : angle (turnOver y) = angle y := by
  change (toCarrier.symm (toCarrier (Surgery.Unknot.antipodeSnd (toCarrier.symm y)))).1 = _
  rw [Diffeomorph.symm_apply_apply]
  rfl

/-- Turning over reverses every orientation. -/
theorem preserves_neg_turnOver (oN : Manifold.Orientation (𝓡 3) Carrier) :
    oN.Preserves (-oN) turnOver := by
  obtain ⟨o', ho', -⟩ :=
    Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) oN toCarrier.symm
  have hd := toCarrier.contMDiff.mdifferentiable (by simp)
  have hd' := toCarrier.symm.contMDiff.mdifferentiable (by simp)
  have hback : ∀ q, o'.PreservesAt oN toCarrier q := fun q => by
    have h := Manifold.Orientation.PreservesAt.of_comp_right (ho' (toCarrier q))
      ((oN.preservesAt_id (toCarrier q)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => (toCarrier.apply_symm_apply y).symm)) (hd _) (hd' _)
    rwa [Diffeomorph.symm_apply_apply] at h
  intro y
  have h1 := (Surgery.Unknot.antipodeSnd_preservesAt_neg o' (toCarrier.symm y)).comp (ho' y)
    (Surgery.Unknot.contMDiff_antipodeSnd.mdifferentiable (by simp) _) (hd' y)
  exact (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hback _)).comp h1 (hd _)
    ((Surgery.Unknot.contMDiff_antipodeSnd.comp toCarrier.symm.contMDiff).mdifferentiable
      (by simp) y)

/-- A combination of pairs with first entry zero is computed in the second entry. -/
theorem linearCombination_pair {ι : Type*} (m : ℕ) (φ : ι → ℤ) (c : ι →₀ ℤ) :
    Finsupp.linearCombination ℤ (fun i => ((0 : ZMod m), φ i)) c =
      (0, Finsupp.linearCombination ℤ φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [Prod.ext_iff]
  | add c c' hc hc' => simp [hc, hc']
  | single i k => simp

/-- `S¹ × S²` is, suitably oriented, the zero surgery of the 3-sphere, the trivial cover of
itself, along the great circle. -/
theorem exists_isLiftMeridian {n : ℕ}
    (h : IsSmoothCyclicBranchedCover n SphereTube.greatCircle (Manifold.sphereOrientation 3) id) :
    ∃ oN : Manifold.Orientation (𝓡 3) Carrier,
      IsLiftMeridian SphereTube.greatCircle (Manifold.sphereOrientation 3) id oN inclusion
        (chainClass (chainImage inclusion (Finsupp.single (circleSimplex meridian) 1))) := by
  obtain ⟨oN, hoN⟩ := exists_orientation_preserves_complementChart (Manifold.sphereOrientation 3)
  obtain ⟨c, hc⟩ := exists_longitude_chain (circleSimplex longitude) fun _ => rfl
  refine ⟨oN, ⟨n, (h.2.2.1 (SphereTube.greatCircle 0 0) (mem_iUnion.2 ⟨0, 0, rfl⟩)).1, h⟩,
      tubeChart, complementChart, meridian,
    ⟨rfl, fun s => ?_, fun s => preserves_tubeCoord _, fun q _ hq => tubeChart_mem_compl q.1 hq,
      longitude, c, longitudeDisc_circle, hc⟩,
    ⟨inferInstance, inferInstance, rfl, fillChart, rfl, target_complementChart, hoN,
      fun u v s hs => ?_⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · exact tubeChart_core s
  · rw [Complex.real_smul, Complex.real_smul]
    exact complementChart_tubeChart u v hs.1

/-- The cylinder over `S¹ × S²`. -/
abbrev Cylinder (oN : Manifold.Orientation (𝓡 3) Carrier) : Type :=
  (BordismB.cylinder (closed oN)).carrier

variable {oN : Manifold.Orientation (𝓡 3) Carrier}

/-- The point at the height `s` over `x`. -/
def level (q : Icc (0 : ℝ) 1 × Carrier) : Cylinder oN :=
  (BordismB.cylinderDiffeomorph (closed oN)).symm q

/-- The height and the projection of a point of the cylinder. -/
def coords (p : Cylinder oN) : Icc (0 : ℝ) 1 × Carrier :=
  BordismB.cylinderDiffeomorph (closed oN) p

/-- The point of the height and projection of a point is that point. -/
theorem level_coords (p : Cylinder oN) : level (coords p) = p :=
  (BordismB.cylinderDiffeomorph (closed oN)).symm_apply_apply p

/-- The point at a height over a point depends continuously on both. -/
theorem continuous_level : Continuous (level (oN := oN)) :=
  (BordismB.cylinderDiffeomorph (closed oN)).symm.continuous

/-- The height and projection of a point of the cylinder are continuous. -/
theorem continuous_coords : Continuous (coords (oN := oN)) :=
  (BordismB.cylinderDiffeomorph (closed oN)).continuous

/-- The angle of the cylinder. -/
def cylinderAngle : C(Cylinder oN, Circle) := angle.comp (BordismB.cylinderSnd (closed oN))

/-- The cocycle of the character of the cylinder: zero in the first factor, the winding number in
the second. -/
def cylinderCochain (m : ℕ) : singularCochain (Cylinder oN) (ZMod m × ℤ) 1 := fun σ =>
  (0, circleCochain ℤ 1 (singularSimplexMap 1 cylinderAngle σ))

/-- The cochain of the character of the cylinder is a cocycle. -/
theorem cylinderCochain_mem (m : ℕ) :
    (cylinderCochain m : singularCochain (Cylinder oN) (ZMod m × ℤ) 1) ∈
      singularCocyclesB ℤ (Cylinder oN) (ZMod m × ℤ) 1 := by
  rw [singularCocycles_one_eq, SingularCochain.mem_oneCocyclesSubmodule,
    SingularCochain.mem_oneCocycles]
  intro s
  have h := circleCochain_mem_oneCocycles ℤ 1 (singularSimplexMap 2 (cylinderAngle (oN := oN)) s)
  simp only [δ_singularSimplexMap] at h
  exact Prod.ext (by simp [cylinderCochain]) h

/-- The turn of `S¹ × S²` by `z`. -/
def rotate (z : Circle) (x : Carrier) : Carrier :=
  toCarrier (z * (toCarrier.symm x).1, (toCarrier.symm x).2)

/-- One full turn of the cylinder. -/
def fullTurn : C(unitInterval × Cylinder oN, Cylinder oN) where
  toFun q := level ((coords q.2).1, rotate (Circle.exp (2 * Real.pi * q.1)) (coords q.2).2)
  continuous_toFun := by
    refine continuous_level.comp ((continuous_coords.comp continuous_snd).fst.prodMk ?_)
    have h : Continuous fun q : unitInterval × Cylinder oN => toCarrier.symm (coords q.2).2 :=
      toCarrier.symm.continuous.comp (continuous_coords.comp continuous_snd).snd
    exact toCarrier.continuous.comp
        (((by fun_prop : Continuous fun q : unitInterval × Cylinder oN =>
      Circle.exp (2 * Real.pi * q.1)).mul h.fst).prodMk h.snd)

/-- At whole turns the rotation of the cylinder is the identity. -/
theorem fullTurn_of_exp_eq_one {t : unitInterval} (ht : Circle.exp (2 * Real.pi * t) = 1)
    (p : Cylinder oN) : fullTurn (t, p) = p := by
  change level ((coords p).1, rotate (Circle.exp (2 * Real.pi * t)) (coords p).2) = p
  rw [ht, rotate, one_mul, Prod.mk.eta, Diffeomorph.apply_symm_apply, Prod.mk.eta, level_coords]

/-- Along one full turn the character takes the value `(0, 1)`. -/
theorem cylinderCochain_track (m : ℕ) (p : Cylinder oN) :
    cylinderCochain m (IsTwistedIntersectionMatrix.trackSimplex fullTurn p) = (0, 1) := by
  refine Prod.ext rfl ?_
  let z : Circle := cylinderAngle p
  let δ : Path z z :=
    { toFun := fun t => Circle.exp (2 * Real.pi * t) * z
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have h : singularSimplexMap 1 cylinderAngle (IsTwistedIntersectionMatrix.trackSimplex fullTurn p)
      = SingularSimplex.ofPath δ := by
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [SingularSimplex.toMap_ofPath, toMap_singularSimplexMap,
      IsTwistedIntersectionMatrix.trackSimplex, SingularSimplex.toMap_ofMap]
    change (toCarrier.symm (toCarrier (Circle.exp (2 * Real.pi * s 1) *
      (toCarrier.symm (coords p).2).1, (toCarrier.symm (coords p).2).2))).1 = _
    rw [Diffeomorph.symm_apply_apply]
    rfl
  change circleCochain ℤ 1 _ = 1
  rw [h, circleCochain_ofPath,
    (Circle.fundamentalGroupEquiv_apply_eq_iff δ
      ⟨fun t => 2 * Real.pi * t + Complex.arg (z : ℂ), by fun_prop⟩
      (fun t => by
        change Circle.exp (2 * Real.pi * t + Complex.arg (z : ℂ)) = _
        rw [Circle.exp_add, Circle.exp_arg]
        rfl) 1).2 (by simp [add_comm])]
  simp

/-- The twisted intersection form of the cylinder has rank zero: one full turn of the circle
factor multiplies by `t`, so `t - 1` annihilates the twisted relative cohomology. -/
theorem isTwistedIntersectionMatrix_empty {m : ℕ} (hm : 0 < m)
    (z : singularChain (Cylinder oN) 4) :
    IsTwistedIntersectionMatrix.IsBasisMatrix ((𝓡∂ 4).boundary (Cylinder oN)) (cylinderCochain m) z
      (0 : Matrix (Fin 0) (Fin 0) ℂ[T;T⁻¹]) := by
  refine ⟨hm, cylinderCochain_mem m, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    fun ψ hψ => ⟨LaurentPolynomial.T 1 - 1, Fin.elim0, fun h => ?_, ?_⟩,
    fun b _ => Subsingleton.elim _ _⟩
  · have h2 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Units.mk0 (2 : ℂ) two_ne_zero)) h
    simp at h2
    norm_num at h2
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    refine ⟨IsTwistedIntersectionMatrix.prismCochain fullTurn ψ,
      mem_relativeCochains_iff_forall.2 fun σ hσ => Finset.sum_eq_zero fun i _ => ?_,
      IsTwistedIntersectionMatrix.twistedCoboundary_prismCochain fullTurn
        (fullTurn_of_exp_eq_one (by simp)) (fun p => ?_) hψ.2
        fun σ => congrArg ψ (SingularSimplex.ext_toMap fun s => by
          rw [toMap_singularSimplexMap]
          exact fullTurn_of_exp_eq_one (by simp) _)⟩
    · rw [mem_relativeCochains_iff_forall.1 hψ.1 _ fun t => ?_, smul_zero]
      rw [prismSimplex, SingularSimplex.toMap_ofMap]
      have key : ∀ (u : unitInterval) (q : Cylinder oN), q ∈ (𝓡∂ 4).boundary (Cylinder oN) →
          fullTurn (u, q) ∈ (𝓡∂ 4).boundary (Cylinder oN) := by
        intro u q hq
        rw [(BordismB.cylinder (closed oN)).boundary_eq,
          BordismB.image_inCollar_zero, BordismB.image_outCollar_zero] at hq ⊢
        rcases hq with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · exact Or.inl ⟨rotate (Circle.exp (2 * Real.pi * u)) x, rfl⟩
        · exact Or.inr ⟨rotate (Circle.exp (2 * Real.pi * u)) x, rfl⟩
      exact key _ _ (hσ _)
    · rw [cylinderCochain_track, IsTwistedIntersectionMatrix.monomial]
      simp

/-- Zero is the only signature of the cylinder. -/
theorem isSignature_eq_zero {s : ℤ}
    (h : Manifold.IsSignature 1 (BordismB.cylinder (closed oN)).orientation s) : s = 0 := by
  let r : C(Cylinder oN, Cylinder oN) :=
    ⟨fun p => (BordismB.cylinder (closed oN)).outEnd (coords p).2,
      (map_continuous _).comp continuous_coords.snd⟩
  have hr : ∀ p, r p ∈ (𝓡∂ 4).boundary (Cylinder oN) := fun p => by
    rw [(BordismB.cylinder (closed oN)).boundary_eq, BordismB.image_outCollar_zero]
    exact Or.inr ⟨(coords p).2, rfl⟩
  let F : (ContinuousMap.id (Cylinder oN)).Homotopy r :=
    { toFun := fun q => level (Set.projIcc 0 1 zero_le_one
        ((1 - (q.1 : ℝ)) * ((coords q.2).1 : ℝ) + q.1), (coords q.2).2)
      continuous_toFun := continuous_level.comp
        ((continuous_projIcc.comp (((continuous_const.sub (continuous_subtype_val.comp
          continuous_fst)).mul (continuous_subtype_val.comp
            (continuous_coords.comp continuous_snd).fst)).add
              (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_coords.comp continuous_snd).snd)
      map_zero_left := fun p => by
        simp only [Set.Icc.coe_zero, sub_zero, one_mul, add_zero, Set.projIcc_val, Prod.mk.eta,
          level_coords, ContinuousMap.id_apply]
      map_one_left := fun p => by
        change level (oN := oN) _ = level _
        refine congrArg level (Prod.ext (Subtype.ext ?_) rfl)
        simp [BordismB.collarProfile, Manifold.halfLineCoord, Manifold.halfLineMk] }
  exact h.eq_zero_of_homotopy r hr F

/-- The cylinder has signature zero. -/
theorem isSignature_zero {z : singularChain (Cylinder oN) 4}
    (hz : Manifold.IsFundamentalCycle (BordismB.cylinder (closed oN)).orientation z) :
    Manifold.IsSignature 1 (BordismB.cylinder (closed oN)).orientation 0 := by
  obtain ⟨s, hs⟩ := Manifold.exists_isSignature_of_isFundamentalCycle (k := 1) hz
  rwa [← isSignature_eq_zero hs]

end UnknotSurgery

end Knot
