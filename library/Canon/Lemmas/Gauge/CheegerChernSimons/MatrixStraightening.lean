/-
Straightening singular simplices of matrices of nearly unit determinant.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicPeriods
import Canon.Lemmas.Geometry.Manifold.SmoothCycleHomology
import Canon.Lemmas.SingularHomology.HomotopyBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Straight simplices of matrices

The matrices whose determinant avoids the slit `ℝ≤0` form an open set containing `SL(n, ℂ)`, with
the smooth retraction `Y ↦ exp (-log (det Y) / n) Y`. A singular chain of this set is made small,
so that its simplices have their convex hulls in it, and then replaced by the affine simplices on
the vertices.

## Main definitions

* `Gauge.detSlit n`: the open set.
* `Gauge.unitDet n`: the retraction, as a gauge transformation.
* `Gauge.straighten n`: the smooth chain of a singular chain.

## Main results

* `Gauge.exists_straighten_boundary`: straightening is a chain homotopy equivalence.
-/

open TopologicalSpace SingularSubdivision Finsupp
open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable (n : ℕ) {q : ℕ}

/-- The determinant is smooth. -/
theorem contDiff_det : ContDiff ℝ ∞ (Matrix.det : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
  simp only [funext fun Y : Matrix (Fin n) (Fin n) ℂ => Matrix.det_apply' Y]
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ =>
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ (σ i) i)).contDiff)

/-- The matrices whose determinant avoids the slit. -/
def detSlit : Opens (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨{Y | Y.det ∈ Complex.slitPlane},
    Complex.isOpen_slitPlane.preimage (contDiff_det n).continuous⟩

/-- The smooth retraction onto the matrices of determinant one. -/
def unitDet :
    GaugeTransformation 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) (specialLinearMker n) :=
  .ofDet (fun x => Complex.exp (-Complex.log x.1.det / n) • x.1)
    (fun x => by
      have h : ContDiffAt ℝ ∞ (fun Y : Matrix (Fin n) (Fin n) ℂ =>
          Complex.exp (-Complex.log Y.det / n) • Y) x.1 :=
        ((((Complex.contDiffAt_log x.2).restrict_scalars ℝ).comp x.1
          (contDiff_det n).contDiffAt).neg.div_const (n : ℂ)).cexp.smul contDiffAt_id
      exact h.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt)
    fun x => by
      rcases eq_or_ne n 0 with rfl | hn
      · exact det_isEmpty
      · rw [det_smul, Fintype.card_fin, ← Complex.exp_nat_mul,
          mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn), Complex.exp_neg,
          Complex.exp_log (Complex.slitPlane_ne_zero x.2),
          inv_mul_cancel₀ (Complex.slitPlane_ne_zero x.2)]

/-- The retraction fixes the matrices of determinant one. -/
theorem unitDet_apply_of_det_eq_one {x : detSlit n} (h : x.1.det = 1) : unitDet n x = x.1 := by
  show Complex.exp (-Complex.log x.1.det / n) • x.1 = x.1
  rw [h, Complex.log_one, neg_zero, zero_div, Complex.exp_zero, one_smul]

theorem coe_mem_detSlit (a : SpecialLinearGroup (Fin n) ℂ) :
    (a : Matrix (Fin n) (Fin n) ℂ) ∈ detSlit n := by
  show (a : Matrix (Fin n) (Fin n) ℂ).det ∈ Complex.slitPlane
  rw [a.2]
  exact Complex.one_mem_slitPlane

/-- A matrix of determinant one in the open set. -/
def slInclusion : C(SpecialLinearGroup (Fin n) ℂ, detSlit n) :=
  ⟨fun a => ⟨a, coe_mem_detSlit n a⟩, Continuous.subtype_mk continuous_subtype_val _⟩

open Classical in
/-- A left inverse of the inclusion of the open set. -/
def intoDetSlit (Y : Matrix (Fin n) (Fin n) ℂ) : detSlit n :=
  if h : Y ∈ detSlit n then ⟨Y, h⟩ else slInclusion n 1

theorem intoDetSlit_coe (x : detSlit n) : intoDetSlit n x.1 = x := dif_pos x.2

theorem coe_intoDetSlit {Y : Matrix (Fin n) (Fin n) ℂ} (h : Y ∈ detSlit n) :
    (intoDetSlit n Y).1 = Y := congrArg Subtype.val (dif_pos h)

theorem contMDiffOn_intoDetSlit :
    ContMDiffOn 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞
      (intoDetSlit n) (detSlit n) := fun Y hY => by
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  exact contMDiff_id.contMDiffAt.contMDiffWithinAt.congr (fun Z hZ => coe_intoDetSlit n hZ)
    (coe_intoDetSlit n hY)

/-- The sets with convex hull in the open set. -/
def hullCover : Set (Set (detSlit n)) :=
  {S | convexHull ℝ (Subtype.val '' S) ⊆ (detSlit n : Set (Matrix (Fin n) (Fin n) ℂ))}

theorem iUnion_interior_hullCover : ⋃ S ∈ hullCover n, interior S = Set.univ :=
  Manifold.iUnion_interior_hull continuous_subtype_val (detSlit n).2 fun x => x.2

/-- The straight homotopies. -/
def straightPrism : ∀ q, C(Splx q, detSlit n) → C(Splx (q + 1 + q), detSlit n) :=
  Manifold.straight continuous_subtype_val (intoDetSlit n) (contMDiffOn_intoDetSlit n).continuousOn

/-- The affine simplex on the vertices. -/
def affineSimplexOf (σ : C(Splx q, detSlit n)) :
    Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) q :=
  ⟨(straightPrism n q σ).comp (SingularSubdivision.affine (doubledVertex q ∘ Sum.inr)),
    Manifold.straight_inr_mem (detSlit n).2 (contMDiffOn_intoDetSlit n) σ⟩

/-- The chain of affine simplices on the vertices. -/
def affineChain (q : ℕ) : SChain (detSlit n) q →ₗ[ℤ]
    (Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) q →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (affineSimplexOf n)

theorem toSChain_affineChain (c : SChain (detSlit n) q) :
    Manifold.toSChain q (affineChain n q c) = moveChain (straightPrism n) q c := by
  suffices h : Manifold.toSChain q ∘ₗ affineChain n q = moveChain (straightPrism n) q from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, moveChain, Finsupp.linearCombination_single, one_smul,
    affineChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact Finsupp.mapDomain_single

/-- The smooth chain of a singular chain. -/
def straighten (q : ℕ) : SChain (detSlit n) q →ₗ[ℤ]
    (Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n) q →₀ ℤ) :=
  affineChain n q ∘ₗ toSmall (hullCover n) q

/-- The straight homotopy of a chain of small simplices. -/
theorem sbdry_prismChain_straightPrism {c : SChain (detSlit n) (q + 1)}
    (hc : SmallSupp (hullCover n) c) :
    sbdry _ (q + 1) (prismChain (straightPrism n) (q + 1) c) +
        prismChain (straightPrism n) q (sbdry _ q c) =
      moveChain (straightPrism n) (q + 1) c - c :=
  Manifold.sbdry_prismChain_straight (intoDetSlit_coe n) hc

/-- A chain and its straightening differ by a boundary and the image of the boundary. -/
theorem exists_straighten_boundary (c : SChain (detSlit n) (q + 1)) :
    ∃ w, sbdry _ (q + 1) w = Manifold.toSChain (q + 1) (straighten n (q + 1) c) - c +
      hop (hullCover n) q (sbdry _ q c) -
        prismChain (straightPrism n) q (toSmall (hullCover n) q (sbdry _ q c)) := by
  refine ⟨prismChain (straightPrism n) (q + 1) (toSmall (hullCover n) (q + 1) c) -
    hop (hullCover n) (q + 1) c, ?_⟩
  have e := sbdry_prismChain_straightPrism n
    (smallSupp_toSmall (iUnion_interior_hullCover n) c)
  rw [sbdry_toSmall, ← toSChain_affineChain] at e
  rw [map_sub, eq_sub_of_add_eq e]
  show _ = Manifold.toSChain (q + 1) (affineChain n (q + 1) (toSmall (hullCover n) (q + 1) c)) -
    c + _ - _
  generalize Manifold.toSChain (q + 1) (affineChain n (q + 1)
    (toSmall (hullCover n) (q + 1) c)) = m
  simp only [toSmall, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
  abel

/-- The straightening of a cycle is a homologous smooth cycle. -/
theorem exists_straighten_cycle {c : SChain (detSlit n) (q + 1)} (hc : sbdry _ q c = 0) :
    Manifold.chainBoundary q (straighten n (q + 1) c) = 0 ∧
      ∃ w, sbdry _ (q + 1) w = Manifold.toSChain (q + 1) (straighten n (q + 1) c) - c := by
  obtain ⟨w, hw⟩ := exists_straighten_boundary n c
  simp only [hc, map_zero, add_zero, sub_zero] at hw
  refine ⟨Manifold.toSChain_injective ?_, w, hw⟩
  have h := congrArg (sbdry _ q) hw
  rw [sbdry_sbdry, map_sub, hc, sub_zero, Manifold.sbdry_toSChain] at h
  rw [← h, map_zero]

end Gauge

end
