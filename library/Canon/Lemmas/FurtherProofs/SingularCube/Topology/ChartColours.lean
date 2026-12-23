/-
The colours of the plane in a chart at a crossing.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.CrossingChart
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Sides

/-!
# The colours of the plane in a chart at a crossing

In the chart of the plane under a chart of space at a crossing the diagram is the two diagonals.
A checkerboard colouring gives the same colour to opposite sectors and different colours to
neighbouring ones.  So black lies on the left of one direction of every half of a diagonal, away
from the crossing on one diagonal and towards the crossing on the other one.

## Main definitions and results

* `FurtherProofs.SingularCube.planeChart`: the chart of the plane under a chart of space.
* `FurtherProofs.SingularCube.IsCrossingChart.exists_colour`: the colours of the sectors.
* `FurtherProofs.SingularCube.IsCrossingChart.hasBlackLeft`: the directions with black on their
  left.
-/

open Set Filter Topology Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- **A direction across a zero set, read in a chart.**  If a function increases in the chart `ψ`
along the direction `V`, then the points a little further in this direction come from points of
the chart near `p` at which the function is positive. -/
theorem eventually_exists_chart {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : E → F} {A : E ≃L[ℝ] F} {p : E}
    (hψ : HasStrictFDerivAt ψ (A : E →L[ℝ] F) p) {f : E → ℝ} {f' : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f f' p) (h0 : f p = 0) {V : F} (hV : 0 < f' (A.symm V)) {U : Set E}
    (hU : U ∈ 𝓝 p) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ p' ∈ U, ψ p' = ψ p + r • V ∧ 0 < f p' := by
  have hl : HasDerivAt (fun r : ℝ => ψ p + r • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add (ψ p)
  have hl0 : ψ p + (0 : ℝ) • V = ψ p := by simp
  have hg0 := hψ.localInverse_apply_image
  have hg : HasDerivAt (fun r : ℝ => hψ.localInverse ψ A p (ψ p + r • V)) (A.symm V) 0 := by
    have h := hψ.to_localInverse.hasFDerivAt
    rw [← hl0] at h
    exact h.comp_hasDerivAt 0 hl
  have hfg : HasDerivAt (fun r : ℝ => f (hψ.localInverse ψ A p (ψ p + r • V)))
      (f' (A.symm V)) 0 := by
    have e : hψ.localInverse ψ A p (ψ p + (0 : ℝ) • V) = p := by rw [hl0, hg0]
    rw [← e] at hf
    exact hf.comp_hasDerivAt 0 hg
  have hpos := eventually_nhdsWithin_sign_eq_of_deriv_pos (hfg.deriv.symm ▸ hV)
    (by rw [hl0, hg0, h0])
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), ψ (hψ.localInverse ψ A p (ψ p + r • V)) = ψ p + r • V := by
    refine (hl.continuousAt.tendsto.eventually (p := fun y => ψ (hψ.localInverse ψ A p y) = y) ?_)
    rw [hl0]
    exact hψ.eventually_right_inverse
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), hψ.localInverse ψ A p (ψ p + r • V) ∈ U := by
    refine hg.continuousAt.tendsto.eventually ?_
    rw [hl0, hg0]
    exact hU
  filter_upwards [nhdsWithin_le_nhds hpos, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2,
    self_mem_nhdsWithin] with r h3 h4 h5 h6
  refine ⟨_, h5, h4, ?_⟩
  rw [sub_zero, sign_pos (mem_Ioi.1 h6)] at h3
  exact sign_eq_one_iff.1 h3

/-- The chart of the plane under a chart of space that carries vertical lines to vertical
lines. -/
def planeChart (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  vertProj (φ !₂[0, p.1, p.2])

namespace IsColumnChart

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : IsColumnChart φ)
include hφ

/-- The chart of the plane lies under the chart of space. -/
theorem vertProj_apply (q : EuclideanSpace ℝ (Fin 3)) :
    vertProj (φ q) = planeChart φ (q 1, q 2) := by
  obtain ⟨a, -, ha⟩ := hφ.exists_shift
  have h0 : vertProjL (EuclideanSpace.single 2 1) = 0 := by
    ext k
    fin_cases k <;> simp [vertProjL_apply, vertProj]
  have hq : !₂[0, q 1, q 2] + q 0 • EuclideanSpace.single 0 1 = q := by
    ext k
    fin_cases k <;> simp
  rw [planeChart, ← hq, ha, ← vertProjL_apply, ← vertProjL_apply, map_add, map_smul, h0, smul_zero,
    add_zero]
  simp

/-- The chart of the plane preserves orientation, and its differential is that of the chart of
space. -/
theorem exists_hasStrictFDerivAt_planeChart (p : ℝ × ℝ) :
    ∃ A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasStrictFDerivAt (planeChart φ) (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) p ∧
        (∀ q v : EuclideanSpace ℝ (Fin 3), (q 1, q 2) = p →
          vertProj (fderiv ℝ φ q v) = A (v 1, v 2)) ∧
        ∃ κ > (0 : ℝ), ∀ a b, planeDet (A a) (A b) = κ * (a.1 * b.2 - a.2 * b.1) := by
  have hφc : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 hφ.isOrientedBall.1
  have hι : ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[0, p.1, p.2] : EuclideanSpace ℝ (Fin 3)) :=
    contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact contDiff_const
      · exact contDiff_fst
      · exact contDiff_snd
  have hs : ContDiff ℝ ∞ (planeChart φ) := vertProjL.contDiff.comp (hφc.comp hι)
  set L := fderiv ℝ (planeChart φ) p with hL
  have hL0 : HasStrictFDerivAt (planeChart φ) L p := hs.contDiffAt.hasStrictFDerivAt (by simp)
  have hv : ∀ q v : EuclideanSpace ℝ (Fin 3), (q 1, q 2) = p →
      vertProj (fderiv ℝ φ q v) = L (v 1, v 2) := by
    intro q v hq
    have hl : HasDerivAt (fun r : ℝ => q + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    have h1 : HasDerivAt (fun r : ℝ => vertProj (φ (q + r • v))) (vertProj (fderiv ℝ φ q v)) 0 := by
      have h := (hφc.differentiable (by simp) (q + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
      rw [zero_smul, add_zero] at h
      exact vertProjL.hasFDerivAt.comp_hasDerivAt 0 h
    have h2 : HasDerivAt (fun r : ℝ => planeChart φ ((q + r • v) 1, (q + r • v) 2)) (L (v 1, v 2))
        0 := by
      have h3 : HasDerivAt (fun r : ℝ => ((q + r • v) 1, (q + r • v) 2)) (v 1, v 2) 0 := by
        have e : (fun r : ℝ => ((q + r • v) 1, (q + r • v) 2)) = fun r => p + r • (v 1, v 2) := by
          funext r
          rw [← hq]
          simp
        rw [e]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v 1, v 2)).const_add p
      have h4 : HasFDerivAt (planeChart φ) L ((q + (0 : ℝ) • v) 1, (q + (0 : ℝ) • v) 2) := by
        rw [zero_smul, add_zero, hq]
        exact hL0.hasFDerivAt
      exact h4.comp_hasDerivAt 0 h3
    simp only [hφ.vertProj_apply] at h1
    exact h1.unique h2
  obtain ⟨a, ha, hsh⟩ := hφ.exists_shift
  set q : EuclideanSpace ℝ (Fin 3) := !₂[0, p.1, p.2] with hqdef
  have hq : (q 1, q 2) = p := by simp [hqdef]
  have he : fderiv ℝ φ q (EuclideanSpace.single 0 1) = a • EuclideanSpace.single 2 1 := by
    have hl : HasDerivAt (fun r : ℝ => q + r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single 0 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add q
    have h := (hφc.differentiable (by simp) (q + (0 : ℝ) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).hasFDerivAt.comp_hasDerivAt 0 hl
    rw [zero_smul, add_zero] at h
    refine h.unique ?_
    have e : φ ∘ (fun r : ℝ => q + r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
        fun r => φ q + r • (a • EuclideanSpace.single 2 1) := by
      funext r
      rw [Function.comp_apply, hsh, smul_smul, mul_comm]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (a • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add (φ q)
  have hκ : 0 < planeDet (L (1, 0)) (L (0, 1)) := by
    have h := hφ.isOrientedBall.2.1 q
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
      Matrix.det_fin_three] at h
    simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, he] at h
    have h1 := hv q (EuclideanSpace.single 1 1) hq
    have h2 := hv q (EuclideanSpace.single 2 1) hq
    simp only [PiLp.single_apply] at h1 h2
    have h3 : a * planeDet (L (1, 0)) (L (0, 1)) =
        a * planeDet (vertProj (fderiv ℝ φ q (EuclideanSpace.single 1 1)))
          (vertProj (fderiv ℝ φ q (EuclideanSpace.single 2 1))) := by
      rw [h1, h2]
      simp
    rw [← mul_pos_iff_of_pos_left ha, h3]
    simp [planeDet, vertProj] at h ⊢
    nlinarith
  have hdet : ∀ a b : ℝ × ℝ, planeDet (L a) (L b) =
      planeDet (L (1, 0)) (L (0, 1)) * (a.1 * b.2 - a.2 * b.1) := by
    intro a b
    have e : ∀ a : ℝ × ℝ, L a = a.1 • L (1, 0) + a.2 • L (0, 1) := fun a => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [e a, e b]
    simp only [planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv0
    have h1 := hdet v (0, 1)
    have h2 := hdet v (1, 0)
    rw [hv0] at h1 h2
    simp only [planeDet, PiLp.zero_apply, zero_mul, sub_self, mul_one, mul_zero, sub_zero,
      zero_sub] at h1 h2
    refine Prod.ext ?_ ?_
    · exact (mul_eq_zero.1 h1.symm).resolve_left hκ.ne'
    · exact neg_eq_zero.1 ((mul_eq_zero.1 h2.symm).resolve_left hκ.ne')
  let A := (LinearMap.linearEquivOfInjective (L : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hinj
    (by simp)).toContinuousLinearEquiv
  have hA : (A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) = L := ContinuousLinearMap.ext fun _ => rfl
  exact ⟨A, hA ▸ hL0, hv, _, hκ, hdet⟩

end IsColumnChart

variable {n : ℕ} {D : PlaneDiagram n}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hφ : IsCrossingChart K φ)

namespace IsCrossingChart

include hφ

/-- **Black on the left of a diagonal.**  If the colours of the sectors are given by the sign `σ`,
then `σ` also tells which direction of a diagonal has black on its left. -/
theorem hasBlackLeft {c : EuclideanSpace ℝ (Fin 2) → Bool} {σ : ℝ} (hσ : ∀ p : ℝ × ℝ,
      p.1 ^ 2 ≠ p.2 ^ 2 → (c (planeChart φ p) = true ↔ 0 < σ * (p.2 ^ 2 - p.1 ^ 2)))
    {q v : EuclideanSpace ℝ (Fin 3)} (hq : q 1 ^ 2 = q 2 ^ 2) (hv : v 1 * q 2 = v 2 * q 1)
    (h : 0 < σ * (v 1 * q 2)) :
    HasBlackLeft c (vertProj (φ q)) (vertProj (fderiv ℝ φ q v)) := by
  obtain ⟨A, hA, hAv, κ, hκ, hdet⟩ := hφ.exists_hasStrictFDerivAt_planeChart (q 1, q 2)
  rw [hAv q v rfl, hφ.vertProj_apply]
  set V := A (v 1, v 2) with hV
  have hv0 : V ≠ 0 := by
    rw [hV, Ne, map_eq_zero_iff _ A.injective]
    intro h0
    rw [Prod.mk_eq_zero] at h0
    rw [h0.1] at h
    simp at h
  set w := A.symm (leftTurn V) with hw
  have hdw : 0 < v 1 * w.2 - v 2 * w.1 := by
    have h1 := planeDet_leftTurn hv0
    rw [← A.apply_symm_apply (leftTurn V), hV, hdet] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 hκ
  set f : ℝ × ℝ → ℝ := fun x => σ * (x.2 ^ 2 - x.1 ^ 2) with hfdef
  set f' : ℝ × ℝ →L[ℝ] ℝ := σ • ((2 * q 2) • ContinuousLinearMap.snd ℝ ℝ ℝ -
    (2 * q 1) • ContinuousLinearMap.fst ℝ ℝ ℝ) with hf'def
  have hf : HasFDerivAt f f' (q 1, q 2) := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (q 1, q 2))).pow 2
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (q 1, q 2))).pow 2
    refine ((h2.sub h1).const_mul σ).congr_fderiv ?_
    simp [hf'def]
  have hf0 : f (q 1, q 2) = 0 := by simp [hfdef, hq]
  have hpos : 0 < f' w := by
    have e : f' w = 2 * (σ * (q 2 * w.2 - q 1 * w.1)) := by
      simp [hf'def]
      ring
    have h1 : (v 1 * q 2) * (q 2 * w.2 - q 1 * w.1) = q 2 ^ 2 * (v 1 * w.2 - v 2 * w.1) := by
      linear_combination -(q 1 * w.1) * hv - v 2 * w.1 * hq
    have h2 : 0 < q 2 ^ 2 := by
      refine sq_pos_of_ne_zero fun h0 => ?_
      rw [h0] at h
      simp at h
    have h3 : 0 < (σ * (v 1 * q 2)) * (σ * (q 2 * w.2 - q 1 * w.1)) := by
      have h4 : σ ≠ 0 := fun h0 => by rw [h0] at h; simp at h
      have h5 := mul_pos (sq_pos_of_ne_zero h4) (mul_pos h2 hdw)
      rw [← h1] at h5
      linarith
    rw [e]
    linarith [(pos_iff_pos_of_mul_pos h3).1 h]
  have h1 := eventually_exists_chart hA hf hf0 hpos univ_mem
  have h2 := eventually_exists_chart hA hf.neg (by rw [Pi.neg_apply, hf0, neg_zero])
    (V := -leftTurn V) (by simpa using hpos) univ_mem
  obtain ⟨ε, hε, hU⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and h2)
  refine ⟨ε, hε, fun r hr => ?_⟩
  obtain ⟨⟨a, -, ha, hfa⟩, ⟨b, -, hb, hfb⟩⟩ := hU hr
  rw [sub_eq_add_neg, ← smul_neg, ← ha, ← hb]
  have hfb' : f b < 0 := by simpa using hfb
  constructor
  · exact (hσ a fun h0 => by simp [hfdef, h0] at hfa).2 hfa
  · rw [← Bool.not_eq_true, hσ b fun h0 => by simp [hfdef, h0] at hfb']
    exact hfb'.not_gt

variable (hK : D.IsProjectionOf K)
include hK

/-- A point of the diagram in the chart is the projection of a point of the picture of the
crossing. -/
theorem exists_mem_longArcs {i : Fin n} {t : ℝ} {p : ℝ × ℝ} (h : D i t = planeChart φ p) :
    ∃ q ∈ longArcs, (q 1, q 2) = p ∧ K i t = φ q := by
  obtain ⟨a, ha, hsh⟩ := hφ.exists_shift
  set q : EuclideanSpace ℝ (Fin 3) := !₂[0, p.1, p.2] +
    ((K i t 2 - φ !₂[0, p.1, p.2] 2) / a) • EuclideanSpace.single 0 1 with hqdef
  have hq : (q 1, q 2) = p := by simp [hqdef]
  have hKq : K i t = φ q := by
    refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
    · rw [hφ.vertProj_apply, hq, ← h, hK.1]
    · rw [hqdef, hsh]
      simp
      field_simp
      ring
  exact ⟨q, (hφ.mem_iff q).1 (hKq ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩), hq, hKq⟩

/-- In the chart the diagram is the two diagonals. -/
theorem sq_eq_sq {i : Fin n} {t : ℝ} {p : ℝ × ℝ} (h : D i t = planeChart φ p) :
    p.1 ^ 2 = p.2 ^ 2 := by
  obtain ⟨q, hq, rfl, -⟩ := hφ.exists_mem_longArcs hK h
  rcases (mem_longArcs_iff q).1 hq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [h1]

/-- Only one point of the circles lies over a point of a diagonal away from the crossing. -/
theorem sameParam {i j : Fin n} {t s : ℝ} {p : ℝ × ℝ} (h : D i t = planeChart φ p)
    (h' : D j s = planeChart φ p) (hp : p.2 ≠ 0) : SameParam i j t s := by
  obtain ⟨q, hq, hqp, h1⟩ := hφ.exists_mem_longArcs hK h
  obtain ⟨q', hq', hqp', h2⟩ := hφ.exists_mem_longArcs hK h'
  have e1 : q 1 = q' 1 := by rw [← hqp', Prod.mk.injEq] at hqp; exact hqp.1
  have e2 : q 2 = q' 2 := by rw [← hqp', Prod.mk.injEq] at hqp; exact hqp.2
  have e3 : q' 2 ≠ 0 := by rwa [← hqp'] at hp
  have e0 : q 0 = q' 0 := by
    rcases (mem_longArcs_iff q).1 hq with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases (mem_longArcs_iff q').1 hq' with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rw [e1, e2] at h3 <;> rw [e2] at h4
    · rw [h4, h6]
    · exact absurd (by linarith : q' 2 = 0) e3
    · exact absurd (by linarith : q' 2 = 0) e3
    · rw [h4, h6]
  have e : q = q' := by
    ext k
    fin_cases k
    · exact e0
    · exact e1
    · exact e2
  exact K.injective (h1.trans (e ▸ h2.symm))

/-- Over a point of a diagonal there is a point of the diagram. -/
theorem exists_apply_eq {p : ℝ × ℝ} (hp : p.1 ^ 2 = p.2 ^ 2) : ∃ i t, D i t = planeChart φ p := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, (!₂[x, p.1, p.2] : EuclideanSpace ℝ (Fin 3)) ∈ longArcs := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hp with h | h
    · exact ⟨pictureHeight p.2, (mem_longArcs_iff _).2 (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨-pictureHeight p.2, (mem_longArcs_iff _).2 (Or.inr ⟨h, rfl⟩)⟩
  obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((hφ.mem_iff _).2 hx)
  refine ⟨i, t, ?_⟩
  rw [hK.1, ht, hφ.vertProj_apply]
  simp

variable {c : EuclideanSpace ℝ (Fin 2) → Bool} (hc : IsColouring D c)
include hc

/-- A convex part of the chart off the diagonals has one colour. -/
theorem colour_eq {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (h : ∀ p ∈ S, p.1 ^ 2 ≠ p.2 ^ 2)
    {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) : c (planeChart φ p) = c (planeChart φ q) := by
  have hcont : ContinuousOn (fun p => c (planeChart φ p)) S := by
    intro p hp
    obtain ⟨A, hA, -⟩ := hφ.exists_hasStrictFDerivAt_planeChart p
    refine ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq ?_)
    exact hA.hasFDerivAt.continuousAt.eventually (hc.eventually_eq fun i t ht =>
      h p hp (hφ.sq_eq_sq hK ht))
  exact hS.isPreconnected.constant hcont hp hq

/-- The two sides of a diagonal have different colours, away from the crossing. -/
theorem exists_ne {p : ℝ × ℝ} (hp : p.1 ^ 2 = p.2 ^ 2) (hp0 : p.2 ≠ 0) {U : Set (ℝ × ℝ)}
    (hU : U ∈ 𝓝 p) : ∃ a ∈ U, ∃ b ∈ U, 0 < a.1 ^ 2 - a.2 ^ 2 ∧ b.1 ^ 2 - b.2 ^ 2 < 0 ∧
      c (planeChart φ a) ≠ c (planeChart φ b) := by
  obtain ⟨A, hA, -, κ, hκ, hdet⟩ := hφ.exists_hasStrictFDerivAt_planeChart p
  obtain ⟨i, t, hit⟩ := hφ.exists_apply_eq hK hp
  have hs : ∀ j s, D j s = D i t → SameParam j i s t := fun j s h =>
    hφ.sameParam hK (h.trans hit) hit hp0
  set V := deriv (D i) t with hV
  have hdir : ∀ v w : EuclideanSpace ℝ (Fin 2),
      planeDet v w = κ * ((A.symm v).1 * (A.symm w).2 - (A.symm v).2 * (A.symm w).1) := by
    intro v w
    rw [← hdet, A.apply_symm_apply, A.apply_symm_apply]
  set f : ℝ × ℝ → ℝ := fun x => x.1 ^ 2 - x.2 ^ 2 with hfdef
  set f' : ℝ × ℝ →L[ℝ] ℝ := (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ -
    (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ with hf'def
  have hf : HasFDerivAt f f' p := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
    refine (h1.sub h2).congr_fderiv ?_
    simp [hf'def]
  have hf0 : f p = 0 := sub_eq_zero.2 hp
  have hf'a : ∀ w, f' w = 2 * (p.1 * w.1 - p.2 * w.2) := fun w => by
    simp [hf'def]
    ring
  -- the diagram runs along the diagonal
  have htan : f' (A.symm V) = 0 := by
    have hg : HasDerivAt (fun u => hA.localInverse (planeChart φ) A p (D i u)) (A.symm V) t := by
      have h := hA.to_localInverse.hasFDerivAt
      rw [← hit] at h
      exact h.comp_hasDerivAt t ((D.contDiff i).differentiable (by simp) t).hasDerivAt
    have hgt : hA.localInverse (planeChart φ) A p (D i t) = p := by
      rw [hit, hA.localInverse_apply_image]
    have hfg : HasDerivAt (fun u => f (hA.localInverse (planeChart φ) A p (D i u)))
        (f' (A.symm V)) t := by
      rw [← hgt] at hf
      exact hf.comp_hasDerivAt t hg
    refine hfg.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hr := ((D.contDiff i).continuous.tendsto' t _ hit).eventually
      hA.eventually_right_inverse
    filter_upwards [hr] with u hu
    exact sub_eq_zero.2 (hφ.sq_eq_sq hK hu.symm)
  -- and so the lines across it leave the diagonal
  have hne : f' (A.symm (leftTurn V)) ≠ 0 := by
    intro h0
    have h1 := planeDet_leftTurn (D.deriv_ne_zero i t)
    rw [hdir] at h1
    have h2 := (pos_iff_pos_of_mul_pos h1).1 hκ
    rw [hf'a] at h0 htan
    have h3 : p.2 * ((A.symm V).1 * (A.symm (leftTurn V)).2 -
        (A.symm V).2 * (A.symm (leftTurn V)).1) = 0 := by
      linear_combination (A.symm (leftTurn V)).1 * htan / 2 - (A.symm V).1 * h0 / 2
    exact h2.ne' ((mul_eq_zero.1 h3).resolve_left hp0)
  have key : ∀ W : EuclideanSpace ℝ (Fin 2), (∀ᶠ r in 𝓝[>] (0 : ℝ),
      c (planeChart φ p + r • W) ≠ c (planeChart φ p + r • -W)) → 0 < f' (A.symm W) →
      ∃ a ∈ U, ∃ b ∈ U, 0 < a.1 ^ 2 - a.2 ^ 2 ∧ b.1 ^ 2 - b.2 ^ 2 < 0 ∧
        c (planeChart φ a) ≠ c (planeChart φ b) := by
    intro W hW hpos
    have h1 := eventually_exists_chart hA hf hf0 hpos hU
    have h2 := eventually_exists_chart hA hf.neg (by simp [hf0]) (V := -W) (by simpa using hpos) hU
    obtain ⟨r, ⟨a, haU, ha, hfa⟩, ⟨b, hbU, hb, hfb⟩, hr⟩ := (h1.and (h2.and hW)).exists
    refine ⟨a, haU, b, hbU, hfa, ?_, ha ▸ hb ▸ hr⟩
    simpa [hfdef] using hfb
  obtain ⟨ε, hε, hband⟩ := exists_band D hs
  have hside : ∀ᶠ r in 𝓝[>] (0 : ℝ), c (planeChart φ p + r • leftTurn V) ≠
      c (planeChart φ p + r • -leftTurn V) := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    have h := (hc.band (hband t · (by rwa [sub_self, abs_zero])) hr.1 hr.2 hr.1 hr.2).2.2
    rwa [sub_eq_add_neg, ← smul_neg, hit] at h
  rcases hne.lt_or_gt with h | h
  · refine key (-leftTurn V) ?_ (by simpa using h)
    simpa only [neg_neg] using hside.mono fun r hr => hr.symm
  · exact key _ hside h

/-- **The colours of the sectors.**  Opposite sectors between the diagonals have the same colour,
neighbouring ones have different colours. -/
theorem exists_colour : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ p : ℝ × ℝ, p.1 ^ 2 ≠ p.2 ^ 2 →
    (c (planeChart φ p) = true ↔ 0 < σ * (p.2 ^ 2 - p.1 ^ 2)) := by
  let S : ℝ → ℝ → Set (ℝ × ℝ) := fun e d => {p | 0 < e * (p.1 + p.2)} ∩ {p | 0 < d * (p.1 - p.2)}
  have hS : ∀ e d, Convex ℝ (S e d) := fun e d =>
    (convex_halfSpace_gt ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩ 0).inter
      (convex_halfSpace_gt ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩ 0)
  have hS0 : ∀ e d, ∀ p ∈ S e d, p.1 ^ 2 ≠ p.2 ^ 2 := by
    rintro e d p ⟨h1, h2⟩ h
    have h3 : (e * (p.1 + p.2)) * (d * (p.1 - p.2)) = 0 := by linear_combination e * d * h
    exact (mul_pos h1 h2).ne' h3
  have hmem : ∀ {e d : ℝ} {p : ℝ × ℝ}, 0 < e * (p.1 + p.2) → 0 < d * (p.1 - p.2) → p ∈ S e d :=
    fun h1 h2 => ⟨h1, h2⟩
  have hcol : ∀ {e d p q}, p ∈ S e d → q ∈ S e d → c (planeChart φ p) = c (planeChart φ q) :=
    fun {e d} _ _ hp hq => hφ.colour_eq hK hc (hS e d) (hS0 e d) hp hq
  have hrep : ∀ e d : ℝ, e ≠ 0 → d ≠ 0 → (e + d, e - d) ∈ S e d := fun e d he hd =>
    ⟨by show 0 < e * (e + d + (e - d)); nlinarith [sq_pos_of_ne_zero he],
      by show 0 < d * (e + d - (e - d)); nlinarith [sq_pos_of_ne_zero hd]⟩
  have hne : ∀ e : ℝ, e ≠ 0 →
      c (planeChart φ (e + e, e - e)) ≠ c (planeChart φ (e + -e, e - -e)) ∧
      c (planeChart φ (e + e, e - e)) ≠ c (planeChart φ (-e + e, -e - e)) := by
    intro e he
    have he2 := sq_pos_of_ne_zero he
    constructor
    · obtain ⟨a, ha, b, hb, hfa, hfb, hab⟩ := hφ.exists_ne hK hc (p := (e, e)) rfl he
        (U := {p | 0 < e * (p.1 + p.2)}) ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
          (by show 0 < e * (e + e); nlinarith))
      have ha' : a ∈ S e e := ⟨ha, by
        have h1 : 0 < e * (a.1 + a.2) := ha
        have h2 : 0 < (e * (a.1 + a.2)) * (e * (a.1 - a.2)) := by nlinarith
        exact (pos_iff_pos_of_mul_pos h2).1 h1⟩
      have hb' : b ∈ S e (-e) := ⟨hb, by
        have h1 : 0 < e * (b.1 + b.2) := hb
        have h2 : 0 < (e * (b.1 + b.2)) * (-e * (b.1 - b.2)) := by nlinarith
        exact (pos_iff_pos_of_mul_pos h2).1 h1⟩
      rwa [hcol (hrep e e he he) ha', hcol (hrep e (-e) he (neg_ne_zero.2 he)) hb']
    · obtain ⟨a, ha, b, hb, hfa, hfb, hab⟩ := hφ.exists_ne hK hc (p := (e, -e)) (by simp)
        (neg_ne_zero.2 he) (U := {p | 0 < e * (p.1 - p.2)})
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds
          (by show 0 < e * (e - -e); nlinarith))
      have ha' : a ∈ S e e := ⟨by
        have h1 : 0 < e * (a.1 - a.2) := ha
        have h2 : 0 < (e * (a.1 - a.2)) * (e * (a.1 + a.2)) := by nlinarith
        exact (pos_iff_pos_of_mul_pos h2).1 h1, ha⟩
      have hb' : b ∈ S (-e) e := ⟨by
        have h1 : 0 < e * (b.1 - b.2) := hb
        have h2 : 0 < (e * (b.1 - b.2)) * (-e * (b.1 + b.2)) := by nlinarith
        exact (pos_iff_pos_of_mul_pos h2).1 h1, hb⟩
      rwa [hcol (hrep e e he he) ha', hcol (hrep (-e) e (neg_ne_zero.2 he) he) hb']
  have h1 := hne 1 one_ne_zero
  have h2 := hne (-1) (neg_ne_zero.2 one_ne_zero)
  have r1 := hrep 1 1 one_ne_zero one_ne_zero
  have r2 := hrep 1 (-1) one_ne_zero (neg_ne_zero.2 one_ne_zero)
  have r3 := hrep (-1) 1 (neg_ne_zero.2 one_ne_zero) one_ne_zero
  have r4 := hrep (-1) (-1) (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 one_ne_zero)
  norm_num at h1 h2 r1 r2 r3 r4
  have hp : ∀ p : ℝ × ℝ, p.1 ^ 2 ≠ p.2 ^ 2 →
      (p.1 ^ 2 - p.2 ^ 2 < 0 ∧ c (planeChart φ p) ≠ c (planeChart φ (2, 0))) ∨
        (0 < p.1 ^ 2 - p.2 ^ 2 ∧ c (planeChart φ p) = c (planeChart φ (2, 0))) := by
    intro p hp
    have h3 : (p.1 + p.2) * (p.1 - p.2) ≠ 0 := fun h => hp (by linear_combination h)
    have e : p.1 ^ 2 - p.2 ^ 2 = (p.1 + p.2) * (p.1 - p.2) := by ring
    rw [e]
    rcases (left_ne_zero_of_mul h3).lt_or_gt with hu | hu <;>
      rcases (right_ne_zero_of_mul h3).lt_or_gt with hw | hw
    · refine Or.inr ⟨mul_pos_of_neg_of_neg hu hw, ?_⟩
      rw [hcol (hmem (e := -1) (d := -1) (by linarith) (by linarith)) r4]
      exact (Bool.eq_not.2 h2.1).trans (Bool.eq_not.2 h1.2).symm
    · refine Or.inl ⟨mul_neg_of_neg_of_pos hu hw, ?_⟩
      rw [hcol (hmem (e := -1) (d := 1) (by linarith) (by linarith)) r3]
      exact Ne.symm h1.2
    · refine Or.inl ⟨mul_neg_of_pos_of_neg hu hw, ?_⟩
      rw [hcol (hmem (e := 1) (d := -1) (by linarith) (by linarith)) r2]
      exact Ne.symm h1.1
    · refine Or.inr ⟨mul_pos hu hw, ?_⟩
      exact hcol (hmem (e := 1) (d := 1) (by linarith) (by linarith)) r1
  rcases h0 : c (planeChart φ (2, 0)) with _ | _ <;> rw [h0] at hp
  · refine ⟨1, one_pow 2, fun p h => ?_⟩
    rcases hp p h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact iff_of_true (by simpa using h4) (by linarith)
    · exact iff_of_false (by simp [h4]) (by linarith)
  · refine ⟨-1, by norm_num, fun p h => ?_⟩
    rcases hp p h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact iff_of_false h4 (by linarith)
    · exact iff_of_true h4 (by linarith)

end IsCrossingChart

end FurtherProofs.SingularCube
