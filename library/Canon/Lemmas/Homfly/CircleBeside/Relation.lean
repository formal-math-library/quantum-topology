/-
A null-homotopic circle beside a framed tangle with a strand, by the crossing and curl relations.
-/
import Canon.Lemmas.Homfly.CircleBeside.Moved
import Canon.Lemmas.Homfly.CircleBeside.StrandChart
import Canon.Lemmas.Homfly.SmallCircle.Value

/-!
# The value of a circle beside a strand

The crossing and curl relations give a null-homotopic circle the value `(v⁻¹ - v) / z` beside every
diagram of a surface that has a strand in the same component of the surface, with or without
distinguished points on the boundary. The circle is moved until it meets a strand, and there it is
the smoothing of a curl.

## Main results

* `Homfly.CrossingCurlSkein.smul_mk_trivialCircle`: the relation.
-/

noncomputable section

namespace Homfly

open Set Skein
open scoped ContDiff Topology

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {R : Type*} [CommRing R] (x v : Rˣ) (z : R) {F Qin Qout : Set ℂ}

/-- The standard cube without its first axis is connected. -/
theorem isPreconnected_standardBall_diff :
    IsPreconnected {p ∈ standardBall | ¬ (p 1 = 0 ∧ p 2 = 0)} := by
  let H (k : Fin 3) (e : ℝ) : Set R3 := standardBall ∩ {p | 0 < e * p k}
  have hc : ∀ k e, IsPreconnected (H k e) := fun k e =>
    (convex_standardBall.inter fun p hp q hq a b ha hb hab => by
      have h1 : 0 < e * p k := hp
      have h2 : 0 < e * q k := hq
      show 0 < e * (a * p k + b * q k)
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab
        simpa [hab] using h2
      · nlinarith [mul_pos ha' h1, mul_nonneg hb h2.le]).isPreconnected
  have hm : ∀ a b : ℝ, a ^ 2 = 1 → b ^ 2 = 1 → (!₂[0, a, b] : R3) ∈ H 1 a ∩ H 2 b :=
    fun a b ha hb => by
      have h1 : |a| ≤ 3 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
      have h2 : |b| ≤ 3 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
      have h3 : (!₂[0, a, b] : R3) ∈ standardBall := fun k => by
        fin_cases k <;> simp [h1, h2]
      refine ⟨⟨h3, ?_⟩, h3, ?_⟩
      · show 0 < a * a
        nlinarith
      · show 0 < b * b
        nlinarith
  have e : {p ∈ standardBall | ¬ (p 1 = 0 ∧ p 2 = 0)} = H 1 1 ∪ H 2 1 ∪ H 1 (-1) ∪ H 2 (-1) := by
    ext p
    simp only [H, mem_union, mem_inter_iff, mem_ofPred_eq, one_mul, neg_one_mul, neg_pos,
      not_and_or, ← ne_eq, ne_iff_lt_or_gt]
    tauto
  rw [e]
  have h1 := hm 1 1 (by norm_num) (by norm_num)
  have h2 := hm (-1) 1 (by norm_num) (by norm_num)
  have h3 := hm (-1) (-1) (by norm_num) (by norm_num)
  exact .union _ (Or.inr h3.1) h3.2 (.union _ (Or.inr h2.2) h2.1
    (.union _ h1.1 h1.2 (hc 1 1) (hc 2 1)) (hc 1 (-1))) (hc 2 (-1))

/-- In a cube that shows a straight strand the points off the strand form a connected set. -/
theorem isPreconnected_image_diff {ψ : R3 → R3} (hψ : IsChartIn (thickening F) ψ)
    {T : FramedCurves} (hT : ShowsPicture ψ (twistedStrand 0) T) :
    IsPreconnected (ψ '' standardBall \ Prod.fst '' T.points) := by
  have e : ψ '' standardBall \ Prod.fst '' T.points =
      ψ '' {p ∈ standardBall | ¬ (p 1 = 0 ∧ p 2 = 0)} := by
    ext y
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hy⟩
      refine ⟨p, ⟨hp, fun h0 => hy ?_⟩, rfl⟩
      have hq : (ψ p, fderiv ℝ ψ p (deriv (fun t : ℝ => (!₂[t, 0, 0] : R3)) (p 0)),
          fderiv ℝ ψ p (twistFrame 0 (p 0))) ∈ T.points ∩ Prod.fst ⁻¹' (ψ '' standardBall) := by
        rw [show T.points ∩ _ = _ from hT]
        refine ⟨(p, _, _), ⟨⟨p 0, mem_univ _, 1, 1, 0, one_pos, one_pos, ?_⟩, hp⟩, rfl⟩
        refine Prod.ext ?_ (by simp [twistFrame])
        ext k
        fin_cases k <;> simp [h0.1, h0.2]
      exact ⟨_, hq.1, rfl⟩
    · rintro ⟨p, ⟨hp, h0⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rintro ⟨q, hq, hqp⟩
      have hq' : q ∈ T.points ∩ Prod.fst ⁻¹' (ψ '' standardBall) := ⟨hq, p, hp, hqp.symm⟩
      rw [show T.points ∩ _ = _ from hT] at hq'
      obtain ⟨_, ⟨⟨t, -, a, e, b, -, -, rfl⟩, hb⟩, rfl⟩ := hq'
      have := hψ.1.2.2 hb hp hqp
      exact h0 (by simp [← this])
  rw [e]
  exact isPreconnected_standardBall_diff.image _ hψ.1.1.continuous.continuousOn

/-- **A null-homotopic circle beside a strand** has the value `(v⁻¹ - v) / z` by the crossing and
curl relations alone: `z (D ⊔ O) = (v⁻¹ - v) D` for every diagram `D` with a strand in the component
of the surface in which the circle `O` lies. -/
theorem CrossingCurlSkein.smul_mk_trivialCircle (hQ : Disjoint (Qin ∪ Qout) (interior F))
    {T T' : {L // IsSurfaceTangle F Qin Qout L}} {φ : R3 → R3} (hφ : IsChartIn (thickening F) φ)
    (h : ShowsPicture φ ∅ T.1) (h' : ShowsPicture φ trivialCircle T'.1) (ha : AgreeOff φ T.1 T'.1)
    (hT : ∃ q ∈ T.1.points, q.1 ∈ connectedComponentIn (thickening F) (φ 0)) :
    z • mk x v z T' = ((↑v⁻¹ : R) - v) • mk x v z T := by
  have h00 : (0 : R3) ∈ standardBall := fun k => by simp
  set K := Prod.fst '' T.1.points with hK
  have hKc : IsClosed K := T.2.isCompact_fst_points.isClosed
  have hmiss : ∀ {φ : R3 → R3}, ShowsPicture φ ∅ T.1 → φ 0 ∉ K := by
    rintro φ h ⟨q, hq, e⟩
    have h0 : T.1.points ∩ Prod.fst ⁻¹' (φ '' standardBall) = ∅ := by simpa [ShowsPicture] using h
    exact h0.subset ⟨hq, 0, h00, e.symm⟩
  let W := thickening F \ K
  have hW : IsOpen W := (isOpen_thickening F).sdiff hKc
  let A := connectedComponentIn W (φ 0)
  have h0F : φ 0 ∈ thickening F := hφ.2 ⟨0, h00, rfl⟩
  have h0W : φ 0 ∈ W := ⟨h0F, hmiss h⟩
  have hA : IsOpen A := hW.connectedComponentIn
  have hAcl : ∀ p ∈ W, p ∈ closure A → p ∈ A := fun p hp hpA => by
    obtain ⟨a, ha1, ha2⟩ := mem_closure_iff.1 hpA _ hW.connectedComponentIn
      (mem_connectedComponentIn hp)
    show p ∈ connectedComponentIn W (φ 0)
    rw [connectedComponentIn_eq ha2, ← connectedComponentIn_eq ha1]
    exact mem_connectedComponentIn hp
  -- the strand at which the circle arrives
  obtain ⟨p, hpF, hpK, hpA⟩ : ∃ p ∈ thickening F, p ∈ K ∧ p ∈ closure A := by
    by_contra! hn
    obtain ⟨q, hq, hqC⟩ := hT
    have h1 : connectedComponentIn (thickening F) (φ 0) ⊆ A := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hA
        isClosed_closure.isOpen_compl (disjoint_left.2 fun a ha ha' => ha' (subset_closure ha))
        (fun a ha => ?_) ⟨φ 0, mem_connectedComponentIn h0F, mem_connectedComponentIn h0W⟩
      by_cases hac : a ∈ closure A
      · have haF := connectedComponentIn_subset _ _ ha
        exact Or.inl (hAcl a ⟨haF, fun haK => hn a haF haK hac⟩ hac)
      · exact Or.inr hac
    exact (connectedComponentIn_subset _ _ (h1 hqC)).2 ⟨q, hq, rfl⟩
  have hend : p ∉ T.1.ends := by
    rw [FramedCurves.ends, T.2.2.2.2.2.2.2.2.1, T.2.2.2.2.2.2.2.2.2.1, ← image_union]
    rintro ⟨w, hw, rfl⟩
    exact disjoint_left.1 hQ hw (by simpa [thickening, shadow, onPlane] using hpF)
  obtain ⟨ψ, hψ, rfl, hψT, hψe⟩ := T.2.exists_strandChart hpK hend hpF
  obtain ⟨φ₂, T₂, hφ₂, h₂, h₂', ha₂, hrel⟩ := SmallCircle.exists_circle_beside x v z T hψ hψT hψe
  have hφ₂F : IsChartIn (thickening F) φ₂ :=
    ⟨hφ₂.1, hφ₂.2.trans ((image_mono interior_subset).trans hψ.2)⟩
  obtain ⟨e, he, her, he0, -⟩ := exists_isCell hψ.1
  obtain ⟨a, ha1, ha2⟩ := mem_closure_iff.1 hpA _ he.isOpen_range ⟨0, he0⟩
  have haW := connectedComponentIn_subset _ _ ha2
  have hU : IsPreconnected (A ∪ (ψ '' standardBall \ K)) :=
    .union a ha2 ⟨her ha1, haW.2⟩ isPreconnected_connectedComponentIn
      (isPreconnected_image_diff hψ hψT)
  have e1 := mk_eq_of_trivialCircle hφ h h' ha hφ₂F h₂ h₂' ha₂ hU
    (union_subset ((connectedComponentIn_subset _ _).trans sdiff_subset)
      (sdiff_subset.trans hψ.2))
    (disjoint_left.2 fun b hb hbK => hb.elim
      (fun h => (connectedComponentIn_subset _ _ h).2 hbK) fun h => h.2 hbK)
    (Or.inl (mem_connectedComponentIn h0W))
    (Or.inr ⟨(image_mono interior_subset) (hφ₂.2 ⟨0, h00, rfl⟩), hmiss h₂⟩)
  rw [← hrel, mk, mk, e1]

end Homfly
