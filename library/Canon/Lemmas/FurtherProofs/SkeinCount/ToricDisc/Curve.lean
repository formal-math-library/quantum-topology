/-
The disc on the toric brane of ℂ³ as a curve of a skein-valued count.
-/
import Canon.Geometry.Manifold.AlmostComplex
import Canon.Homfly.FramedAnnulus.SkeinCount.Perturbation
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Homfly.PlaneCircle
import Canon.Lemmas.FurtherProofs.SkeinCount.ChainHits
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscLoop
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscMaps
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Boundary
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Chain
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Lagrangian
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Operator

/-!
# The disc on the toric brane as a bare curve

## Main definitions and results

* `SkeinCount.ToricDisc.isTransverse_disc`, `SkeinCount.ToricDisc.linkingNumber_disc`: the disc is
  transverse to the brane, with the linking number `0`.
* `SkeinCount.ToricDisc.bareDisc`: the disc as a bare map, which is holomorphic.
* `SkeinCount.ToricDisc.isBoundaryLink_disc`: its boundary is the unit circle of the plane.
-/

open Canon.Models.CayleyDisc Set SkeinsOnBranes SkeinsOnBranes.Flat
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

/-- The disc is immersed in the plane. -/
theorem eq_zero_of_velocity_eq_zero {p : Surface} {v : EuclideanSpace ℝ (Fin 2)}
    (h : velocity p v = 0) : v = 0 := by
  rw [← vectorOf_velocity p v, h, vectorOf, mul_zero, map_zero]

/-- The rays from the brane meet the first axis in the unit circle only. -/
theorem norm_eq_one_of_sheet_eq {e : ℝ} {p : wall (thickening punctured)} {z : ℂ}
    (h : sheet e p = (z, 0, 0)) : ‖z‖ = 1 := by
  have hv := horizontal_tail_ne_zero p
  have h1 := sheetFormula_snd_fst e hv
  have h2 := norm_sheetFormula_snd_snd e hv
  have h3 := sq_norm_sheetFormula_fst e hv
  rw [show sheetFormula e p.1.1 = (z, 0, 0) from h] at h1 h2 h3
  have h4 := norm_eq_zero.1 (h2.symm.trans norm_zero)
  have h5 : level (tail p.1.1) = 0 := by linear_combination (h4 - h1) / 2
  have h6 : e * p.1.1 0 = 0 := by
    rw [h5, zero_add] at h1
    simpa using congrArg Complex.im h1.symm
  rw [h5, h6] at h3
  simp only [norm_zero, zero_pow two_ne_zero, zero_mul, add_zero] at h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h3

/-- The interior points of the disc do not lie on the unit circle. -/
theorem norm_val_ne_one {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) : ‖val p‖ ≠ 1 := fun h =>
  (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2)).notMem_of_mem_left hp
    ((mem_boundary_iff p).2 h)

/-- The interior of the disc misses the chain. -/
theorem disc_ne_chain {p : Surface} (hp : p ∈ (𝓡∂ 2).interior Surface) (w : chain.carrier) :
    disc p ≠ chain.toFun w := by
  intro h
  refine norm_val_ne_one hp ?_
  rcases w with w | w
  exacts [norm_eq_one_of_sheet_eq h.symm, norm_eq_one_of_sheet_eq h.symm]

/-- The disc is transverse to the brane. -/
theorem isTransverse_disc : chain.IsTransverse disc where
  contMDiff := contMDiff_disc
  exists_linearIndependent p hp := by
    have h1 := (mem_boundary_iff p).1 hp
    let m : thickening punctured := ⟨lift (val p), lift_mem isTube_punctured h1⟩
    refine ⟨m, (brane_eq_disc_iff isTube_punctured).2 ⟨rfl, horizontal_lift _, h1⟩, ?_⟩
    have h2 : (show ℂ × ℂ × ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ × ℂ) torus m (upward _ m)) =
        riser m.1 := DFunLike.congr_fun (braneDeriv_eq (mem_thickening_punctured.1 m.2)) field
    have h3 : velocity p (EuclideanSpace.single 1 1) ≠ 0 := fun h => by
      simpa using congrArg (fun v => v 1) (eq_zero_of_velocity_eq_zero h)
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    replace hst : s • ((velocity p (EuclideanSpace.single 1 1), 0, 0) : ℂ × ℂ × ℂ) +
        t • riser m.1 = 0 := by
      rw [← h2, ← mfderiv_disc]
      exact hst
    rw [riser_eq (mem_thickening_punctured.1 m.2)] at hst
    have h5 : t = 0 := by simpa using congrArg (fun b => b.2.1) hst
    refine ⟨?_, h5⟩
    have h6 := congrArg Prod.fst hst
    simpa [h5, h3] using h6
  notMem_range p hp := by
    rintro ⟨m, hm⟩
    exact norm_val_ne_one hp ((brane_eq_disc_iff isTube_punctured).1 hm).2.2
  surjective_sumDeriv p hp w hw := (disc_ne_chain hp w hw).elim

/-- The disc does not meet the four-chain inside. -/
theorem linkingNumber_disc :
    chain.linkingNumber (isAlmostComplexStructure_acs 0) disc = 0 := by
  have hL := isLagrangianEmbedding_brane isTube_punctured
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint q.1 with h | h
  · exact Manifold.intersectionSign_of_ne (disc_ne_chain h q.2)
  · exact isTransverse_disc.intersectionSign_eq_zero hL.1.isEmbedding hL.1.injective_mfderiv _ _ h _

/-- The disc is embedded. -/
theorem injective_disc : Function.Injective disc := fun _ _ h => val_injective (congrArg Prod.fst h)

/-- The disc as a bare map. -/
def bareDisc : BareMap (range torus) where
  carrier := Surface
  toFun := disc
  continuous_toFun := contMDiff_disc.continuous
  mapsTo_boundary p hp := by
    have h1 := (mem_boundary_iff p).1 hp
    exact ⟨⟨lift (val p), lift_mem isTube_punctured h1⟩,
      (brane_eq_disc_iff isTube_punctured).2 ⟨rfl, horizontal_lift _, h1⟩⟩
  isBare p := by
    obtain ⟨q, hq⟩ := DiscMaps.exists_val_ne (val p)
    exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ (X := Surface) p ▸ mem_univ _,
      fun h => hq (congrArg Prod.fst h)⟩

/-- The disc is holomorphic for every parameter `c`. -/
theorem isHolomorphic_bareDisc (c : ℝ) : bareDisc.IsHolomorphic fun _ => acs c := by
  refine ⟨contMDiff_disc, fun p => ?_⟩
  have h1 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) =
      !₂[(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) 1,
        -(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) 0] := by
    ext k
    fin_cases k <;> simp
  have h2 := velocity_turned p (EuclideanSpace.single 1 1)
  rw [← h1] at h2
  refine (mfderiv_disc p _).trans
    (Eq.trans ?_ (congrArg (structureMap c 0) (mfderiv_disc p _)).symm)
  simp only [structureMap_apply, h2, mul_zero, zero_mul, sub_zero]
  rfl

/-- The boundary of the disc is the standard unknot. -/
theorem lift_rim (t : ℝ) : lift (rim t) = Knot.unknotCurve (2 * Real.pi * t) := by
  rw [rim_eq]
  rfl

/-- The unit circle of the plane without the origin, framed by the vertical field. -/
def core : Homfly.ClosedLink punctured :=
  ⟨Homfly.PlaneCircle.circle, by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, -, -, a₈, a₉, a₁₀⟩ := Homfly.PlaneCircle.isSurfaceTangle_circle
    refine ⟨a₁, a₂, a₃, a₄, a₅, fun i => i.elim0, fun j t => ?_, a₈, a₉, a₁₀⟩
    have h := lift_mem isTube_punctured (norm_rim t)
    rw [lift_rim] at h
    exact h⟩

/-- It is the boundary of the disc. -/
theorem isBoundaryLink_disc : IsBoundaryLink torus (upward _) disc core := by
  refine ⟨fun _ => discLoop, fun _ => ⟨contMDiff_discLoop, periodic_discLoop⟩,
    fun _ t => ⟨discLoop_mem_boundary t, boundarySpeed_discLoop_pos t⟩, fun p hp => ?_,
    fun _ t => ⟨⟨lift (rim t), lift_mem isTube_punctured (norm_rim t)⟩, ?_, ?_, ?_⟩⟩
  · obtain ⟨t, ht, hu⟩ := existsUnique_discLoop hp
    exact ⟨((0 : Fin 1), t), ht,
      fun q hq => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (hu _ hq)⟩
  · exact (brane_eq_disc_iff isTube_punctured).2 ⟨rfl, horizontal_lift _, norm_rim t⟩
  · exact (lift_rim t).symm
  · show Homfly.vertical = field
    ext k
    fin_cases k <;> simp [Homfly.vertical, field]

/-- The disc has Euler characteristic one. -/
theorem eulerCharacteristic_surface : AlgebraicTopology.eulerCharacteristic Surface = 1 := by
  have : ContractibleSpace Surface := (convex_closedBall (0 : ℂ) 1).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact BordismB.eulerCharacteristic_eq_one_of_contractibleSpace Surface

end SkeinCount.ToricDisc
