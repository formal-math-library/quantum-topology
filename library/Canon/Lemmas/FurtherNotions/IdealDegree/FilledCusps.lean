/-
Corners of an idealization at which its map is not continuous.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.ClosedLift
import Canon.Lemmas.Hyperbolic.FiniteOrder
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Kleinian.GeometricallyFinite.BoundedParabolic

/-!
# Filled cusps of idealizations

Let the lift of a tetrahedron tend to the point at infinity of one of its corners. If that point is
fixed by a loxodromic element of the group, then the map of the idealization has no continuous
extension to the vertex: this happens at the filled cusps of a triangulation.

## Main results

* `FurtherNotions.IdealDegree.trace_im_eq_zero`: the stabilisers of parabolic fixed points.
* `FurtherNotions.IdealDegree.isParabolicFixedPoint_of_continuous`
-/

noncomputable section

open Set Filter Topology Hyperbolic
open scoped MatrixGroups OnePoint

namespace FurtherNotions.IdealDegree

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- **The stabiliser of a parabolic fixed point** has real traces. -/
theorem trace_im_eq_zero (hΓ : S.IsOriented) {x : OnePoint ℂ} (hx : IsParabolicFixedPoint S.Γ x)
    {A : SL(2, ℂ)} (hA : moebius A ∈ S.Γ) (hAx : moebiusAtInfinity A x = x) :
    A.1.trace.im = 0 := by
  obtain ⟨B, hB, hpar, hBx⟩ := hx
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  have := (discreteTopology_comap_moebius_iff hΓ).2 S.properlyDiscontinuous
  have h1 := Kleinian.norm_apply_zero_zero_eq_one (Γ := S.Γ.comap moebius) hB hA hpar hBx hAx
  have h2 : (G⁻¹ * A * G) 1 0 = 0 := by
    rw [← Kleinian.moebiusAtInfinity_infty_iff, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hAx]
    exact moebiusAtInfinity_inv_apply _ _
  have h3 := (G⁻¹ * A * G).det_coe
  have h4 := Jorgensen.trace_conj G⁻¹ A
  rw [inv_inv] at h4
  rw [← h4, Matrix.trace_fin_two]
  rw [Matrix.det_fin_two, h2, mul_zero, sub_zero] at h3
  generalize (G⁻¹ * A * G).1 0 0 = z at h1 h3
  rw [eq_inv_of_mul_eq_one_right h3, Complex.inv_eq_conj h1, Complex.add_im, Complex.conj_im,
    add_neg_cancel]

/-- A limit in hyperbolic space is not a point at infinity. -/
theorem not_tendsto_nhds_of_tendsto_idealNhds {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → UpperHalfSpace} {w : OnePoint ℂ} (h : Tendsto u l (idealNhds w)) (q : UpperHalfSpace) :
    ¬ Tendsto u l (𝓝 q) := fun hq => by
  have e := tendsto_nhds_unique ((OnePoint.continuous_coe.comp
    UpperHalfSpace.continuous_coords).continuousAt.tendsto.comp hq) (tendsto_comap_iff.1 h)
  induction w using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty _ e
  | coe z => exact q.t_pos.ne' (congrArg Prod.snd (OnePoint.coe_injective e))

variable {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Where the map of an idealization cannot be continuous.** Let the lift of a tetrahedron tend to
the point at infinity of a corner. If a continuous map agrees with that of the idealization off the
vertices, then the point is a parabolic fixed point. -/
theorem isParabolicFixedPoint_of_continuous (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) {K : OrderedGluing}
    {f φ : K.Space → CuspCompactification S.Γ} (I : IdealizationData S.Γ K f) (hφ : Continuous φ)
    (hf : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → φ (K.toSpace t x) = f (K.toSpace t x))
    {t : Fin K.numTet} {i : Fin 4}
    (ht : Tendsto (I.lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (I.point t i))) :
    IsParabolicFixedPoint S.Γ (I.point t i) := by
  obtain ⟨y, hy⟩ := CuspCompactification.surjective_mk (φ (K.toSpace t (stdSimplex.vertex i)))
  have hc : Continuous fun x => φ (K.toSpace t x) :=
    hφ.comp (continuous_quot_mk.comp (Continuous.prodMk_right t))
  obtain ⟨z, -, hz⟩ := h.exists_tendsto_ofPoint hΓ (I.continuousOn_lift t) (i := i) (y := y) (by
    rw [hy]
    refine (hc.continuousAt.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [stdSimplex.eventually_ne_vertex i] with x hx using
      (hf t x hx).trans (I.lift_spec t x hx).symm)
  rcases z with q | p
  · exact (not_tendsto_nhds_of_tendsto_idealNhds ht q
      (CuspidalHalfSpace.isOpenEmbedding_ofPoint.isInducing.tendsto_nhds_iff.2 hz)).elim
  · rw [eq_of_tendsto_idealNhds ht (CuspidalHalfSpace.tendsto_idealNhds hz)]
    exact p.2

end FurtherNotions.IdealDegree

end
