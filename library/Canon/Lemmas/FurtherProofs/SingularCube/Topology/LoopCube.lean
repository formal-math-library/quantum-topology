/-
The smoothings of a diagram with a circle added, and a chart at a marked point on the circle.
-/
import Canon.InstantonFloer.Meridian
import Canon.Lemmas.Analysis.BoundedIdentity
import Canon.Lemmas.Diagram.PresentsAddLoop
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.ColumnChartCriterion
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.PlanarCubeExists

/-!
# The smoothings of a diagram with a circle added

A far round circle beside a link adds a circle to its diagram and to all smoothings.  A marked point
on the circle has a chart in which the circle is the second axis, and the plane across it is the
standard one.

## Main results

* `FurtherProofs.SingularCube.exists_circleChart`: the chart at a point of the circle.
* `FurtherProofs.SingularCube.PlanarCube.exists_strand_eq`: the marked point can be moved.
* `FurtherProofs.SingularCube.exists_planarCube_addLoop`: the smoothings with a circle added.
-/

open Diagram KhovanovB Metric Set SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

/-- **A round circle in a chart of space.**  In the chart the circle is the second axis, and the
plane across it at one of its points is the standard one. -/
theorem exists_circleChart (a : EuclideanSpace ℝ (Fin 3)) :
    ∃ ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsColumnChart ψ ∧
      (∀ q, ψ q ∈ range (fun θ => a + ballCircle θ) ↔ q 0 = 0 ∧ q 2 = 0) ∧
      (∀ q, dist (vertProj (ψ q)) (vertProj a) < 1) ∧ a + ballCircle Real.pi ∉ range ψ ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → crossDisk ψ w = a + ballDisk ((starRingEnd ℂ) w) := by
  obtain ⟨k, hk, hk', hk1, hk2⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_eq_id
  have hinj : Function.Injective k := (strictMono_of_deriv_pos hk').injective
  have hk0 : k 0 = 0 := hk1 0 (by simp)
  -- the second coordinate on the circle
  have hy (t : ℝ) : (k t / 100) ^ 2 < 1 / 1000 := by
    have := abs_lt.1 (hk2 t)
    nlinarith [this.1, this.2]
  set s : ℝ → ℝ := fun t => √(1 / 16 - (k t / 100) ^ 2) with hs
  have hs2 (t : ℝ) : s t ^ 2 = 1 / 16 - (k t / 100) ^ 2 := Real.sq_sqrt (by linarith [hy t])
  have hs0 (t : ℝ) : 1 / 5 < s t := Real.lt_sqrt_of_sq_lt (by linarith [hy t])
  have hs1 (t : ℝ) : s t ≤ 1 / 4 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (k t / 100)]⟩
  have hsc : ContDiff ℝ ∞ s := (contDiff_const.sub ((hk.div_const 100).pow 2)).sqrt fun t => by
    linarith [hy t]
  have hd (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
      HasDerivAt (fun t => f (c + t)) (deriv f c) 0 :=
    HasDerivAt.comp_const_add c 0 (by
      rw [add_zero]
      exact (hf.differentiable (by simp) c).hasDerivAt)
  have h0 (q : EuclideanSpace ℝ (Fin 3)) :
      vertProj (a + !₂[k (q 2) / 4 + s (q 1), -(k (q 1) / 100), q 0 / 4]) =
        !₂[a 0 + (k (q 2) / 4 + s (q 1)), a 1 - k (q 1) / 100] := by
    ext i
    fin_cases i <;> simp [vertProj, sub_eq_add_neg]
  refine ⟨fun q => a + !₂[k (q 2) / 4 + s (q 1), -(k (q 1) / 100), q 0 / 4], ?_, fun q => ?_,
    fun q => ?_, ?_, fun w hw => ?_⟩
  · refine isColumnChart_of_hasDerivAt (a := 1 / 4) ?_ (by norm_num) (fun q h => ?_) (fun q => ?_)
      fun p q h => ?_
    · have hq (i : Fin 3) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
      refine contDiff_const.add (contDiff_euclidean.2 fun i => ?_)
      fin_cases i
      · exact ((hk.comp (hq 2)).div_const 4).add (hsc.comp (hq 1))
      · exact ((hk.comp (hq 1)).div_const 100).neg
      · exact (hq 0).div_const 4
    · ext i
      fin_cases i
      · simp
      · simp
      · simp
        ring
    · refine ⟨!₂[deriv s (q 1), -(deriv k (q 1) / 100)], !₂[deriv k (q 2) / 4, 0], ?_, ?_, ?_⟩
      · simp only [h0]
        refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
        fin_cases i
        · simpa using ((hd s hsc (q 1)).const_add (k (q 2) / 4)).const_add (a 0)
        · simpa using ((hd k hk (q 1)).div_const 100).const_sub (a 1)
      · simp only [h0]
        refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
        fin_cases i
        · simpa using (((hd k hk (q 2)).div_const 4).add_const (s (q 1))).const_add (a 0)
        · simpa using hasDerivAt_const (0 : ℝ) (a 1 - k (q 1) / 100)
      · simp only [planeDet]
        simp
        have h1 := hk' (q 1)
        have h2 := hk' (q 2)
        positivity
    · simp only [h0] at h
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      have h3 : p 1 = q 1 := hinj (by linarith)
      rw [h3] at h2
      exact ⟨h3, hinj (by linarith)⟩
  · -- the circle
    constructor
    · rintro ⟨θ, hθ⟩
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (add_left_cancel hθ)
      have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) (add_left_cancel hθ)
      have h3 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) (add_left_cancel hθ)
      simp only [ballCircle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
      have h4 : k (q 2) * (k (q 2) / 4 + 2 * s (q 1)) = 0 := by
        have h5 := Real.sin_sq_add_cos_sq θ
        rw [show Real.cos θ = k (q 2) + 4 * s (q 1) by linarith,
          show Real.sin θ = -(k (q 1) / 25) by linarith] at h5
        linear_combination 1 / 4 * h5 - 4 * hs2 (q 1)
      have h5 := abs_lt.1 (hk2 (q 2))
      have h6 := (mul_eq_zero.1 h4).resolve_right (by linarith [hs0 (q 1), h5.1])
      exact ⟨by linarith, hinj (h6.trans hk0.symm)⟩
    · rintro ⟨h1, h2⟩
      have h3 := abs_lt.1 (hk2 (q 1))
      refine ⟨Real.arcsin (-(k (q 1) / 25)), congrArg (a + ·) ?_⟩
      have h4 : √(1 - (k (q 1) / 25) ^ 2) = 4 * s (q 1) := by
        rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by linarith [hs0 (q 1)])]
        nlinarith [hs2 (q 1)]
      ext i
      fin_cases i
      · simp [ballCircle, Real.cos_arcsin, h4, h2, hk0]
      · simp [ballCircle]
        rw [Real.sin_arcsin (by linarith) (by linarith)]
        ring
      · simp [ballCircle, h1]
  · rw [h0, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    refine Real.sqrt_lt' one_pos |>.2 ?_
    have h3 := abs_lt.1 (hk2 (q 2))
    simp only [Real.dist_eq, sq_abs, vertProj, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hy (q 1), hs0 (q 1), hs1 (q 1)]
  · rintro ⟨q, hq⟩
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) (add_left_cancel hq)
    simp only [ballCircle, Matrix.cons_val_zero, Real.cos_pi] at h1
    linarith [hs0 (q 1), (abs_lt.1 (hk2 (q 2))).1]
  · have h1 : k w.re = w.re := hk1 _ ((Complex.abs_re_le_norm w).trans hw)
    have h2 : s 0 = 1 / 4 := by
      rw [hs]
      simp only [hk0]
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    refine congrArg (a + ·) ?_
    ext i
    fin_cases i
    · simp [ballDisk, h1, h2]
      ring
    · simp [ballDisk, hk0]
    · simp [ballDisk]

/-- The points of the circle lie near its centre. -/
theorem dist_vertProj_circle (a : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    dist (vertProj (a + ballCircle θ)) (vertProj a) < 1 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine (Real.sqrt_lt' one_pos).2 ?_
  simp only [Real.dist_eq, sq_abs, vertProj, Matrix.cons_val_zero, Matrix.cons_val_one, ballCircle,
    PiLp.add_apply]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The circle as a multiple of the unit circle. -/
theorem add_smul_unknotCurve (a : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    a + (1 / 4 : ℝ) • Knot.unknotCurve θ = a + ballCircle θ := by
  refine congrArg (a + ·) ?_
  ext i
  fin_cases i <;> simp [Knot.unknotCurve, ballCircle] <;> ring

/-- A link with a circle beside it, as a set. -/
theorem carrier_snocCircle {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (a : EuclideanSpace ℝ (Fin 3)) (h : ∀ i s t, L i s ≠ a + (1 / 4 : ℝ) • Knot.unknotCurve t) :
    (L.snocCircle a (1 / 4) (by norm_num) h).carrier =
      L.carrier ∪ range fun θ => a + ballCircle θ := by
  ext x
  simp only [Knot.Link.mem_carrier, mem_union, mem_range]
  constructor
  · rintro ⟨i, t, rfl⟩
    induction i using Fin.lastCases with
    | last =>
      exact Or.inr ⟨t, by rw [Knot.Link.snocCircle_last]; exact (add_smul_unknotCurve a t).symm⟩
    | cast i => exact Or.inl ⟨i, t, by simp⟩
  · rintro (⟨i, t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨i.castSucc, t, by simp⟩
    · exact ⟨Fin.last k, t, by rw [Knot.Link.snocCircle_last]; exact add_smul_unknotCurve a t⟩

/-- **The marked point can be moved** along the component of the links on which it lies. -/
theorem PlanarCube.exists_strand_eq {P : PD} {p : P.mirror.Edge} (C : PlanarCube P p)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : ∀ v, S ⊆ range (C.link (vertexIndex v)
      (C.corners.component v (P.mirror.circleOf (mirrorState v) p))))
    (hSφ : ∀ i, Disjoint (range (C.chart i)) S) {b : EuclideanSpace ℝ (Fin 3)} (hb : b ∈ S)
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : IsStrandChart (C.link fun _ => 2) ψ) (h0 : ψ 0 ∈ S) (hbψ : b ∉ range ψ)
    (hψφ : ∀ i, Disjoint (range ψ) (range (C.chart i)))
    (hψe : ∀ e ≠ p, C.corners.point e ∉ range ψ) :
    ∃ C' : PlanarCube P p, C'.chart = C.chart ∧ C'.strand = ψ ∧
      ∀ v, (C'.link v).carrier = (C.link v).carrier := by
  have hp {Q : P.mirror.Edge → EuclideanSpace ℝ (Fin 3) → Prop} (h1 : Q p b)
      (h2 : ∀ e ≠ p, Q e (C.corners.point e)) (e) :
      Q e (Function.update C.corners.point p b e) := by
    rcases eq_or_ne e p with rfl | he
    · rwa [Function.update_self]
    · rw [Function.update_of_ne he]
      exact h2 e he
  have hbφ (i) : b ∉ range (C.chart i) := fun h => disjoint_left.1 (hSφ i) h hb
  exact ⟨{ C with
      corners := { C.corners with
        point := Function.update C.corners.point p b
        point_notMem := fun e i => hp (Q := fun _ x => x ∉ C.chart i '' closedBall 0 1)
          (fun h => hbφ i (image_subset_range _ _ h)) (fun e _ => C.corners.point_notMem e i) e
        point_mem := fun v => hp (hS v hb) fun e _ => C.corners.point_mem v e }
      point_notMem := fun e i => hp (Q := fun _ x => x ∉ range (C.chart i)) (hbφ i)
        (fun e _ => C.point_notMem e i) e
      strand := ψ
      isStrandChart := hψ
      disjoint_range := hψφ
      point_notMem_strand := hp (Q := fun _ x => x ∉ range ψ) hbψ hψe
      strand_mem := fun v => hS v h0 }, rfl, rfl, fun _ => rfl⟩

/-- **A far circle beside a link.**  The smoothings of a link in small charts at its crossings, with
a far round circle, are those of the diagram with a circle added, and the plane across the circle at
the marked point is the standard one. -/
theorem exists_planarCube_addLoop {P : PD} {o : P.Orientation} {k : ℕ} {D : PlaneDiagram k}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hL : D.IsProjectionOf L)
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hM : P.IsMarking o D comp par) :
    ∃ ε > 0, ∃ a : EuclideanSpace ℝ (Fin 3),
      (∀ x ∈ L.carrier, 1 < dist (vertProj x) (vertProj a)) ∧
      ∀ φ : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsChartSystem L φ →
        (∀ c, vertProj (φ c 0) = D (comp (c, 0)) (par (c, 0))) →
          (∀ c q, dist (vertProj (φ c q)) (vertProj (φ c 0)) < ε) →
            (∀ c q, 1 < dist (vertProj (φ c q)) (vertProj a)) ∧
            ∃ C : PlanarCube P.addLoop (Sum.inr (Fin.last _)), C.chart = φ ∧
              (∀ v, (C.link v).carrier = smoothing L φ v ∪ range fun θ => a + ballCircle θ) ∧
              ∀ w : ℂ, ‖w‖ ≤ 1 → crossDisk C.strand w = a + ballDisk ((starRingEnd ℂ) w) := by
  -- a point far away
  obtain ⟨R, hR⟩ := L.isCompact_carrier.isBounded.subset_closedBall 0
  set a : EuclideanSpace ℝ (Fin 3) := !₂[R + 4, 0, 0] with ha0
  have ha : ∀ x ∈ L.carrier, 3 < dist (vertProj x) (vertProj a) := fun x hx => by
    have h1 : |x 0| ≤ R := (PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.1 (hR hx))
    have h2 := PiLp.norm_apply_le (vertProj x - vertProj a) 0
    rw [dist_eq_norm]
    refine lt_of_lt_of_le ?_ h2
    simp only [PiLp.sub_apply, vertProj, Matrix.cons_val_zero, ha0, Real.norm_eq_abs]
    rw [lt_abs]
    exact Or.inr (by linarith [(abs_le.1 h1).2])
  have hsh (i) (s t : ℝ) : vertProj (L i s) ≠ vertProj (a + (1 / 4 : ℝ) • Knot.unknotCurve t) := by
    intro h
    have h1 := ha _ (L.apply_mem_carrier i s)
    rw [h, add_smul_unknotCurve] at h1
    linarith [dist_vertProj_circle a t]
  have hdisj (i) (s t : ℝ) : L i s ≠ a + (1 / 4 : ℝ) • Knot.unknotCurve t := fun h =>
    hsh i s t (congrArg vertProj h)
  -- the diagram with a circle added
  obtain ⟨D', hL', h1, h2, h3, h4⟩ := PlaneDiagram.exists_isProjectionOf_snocCircle hL
    (L := L.snocCircle a (1 / 4) (by norm_num) hdisj) (by norm_num) (fun i t => by simp)
    (fun t => by simp) hsh
  have hM' := hM.addLoop (o' := ⟨o.out, o.out_edge, o.out_opp, fun _ => false⟩) rfl h1 h2 h3 h4
  have hcar := carrier_snocCircle L a hdisj
  obtain ⟨ε, hε, H⟩ := exists_planarCube_of_isChartSystem (P := P.addLoop)
    (p := Sum.inr (Fin.last _)) hL' hM' (i := Fin.last k) (fun d hd => absurd hd Sum.inl_ne_inr)
    fun _ _ t ht => by
      obtain ⟨i, j, u, u', hi, hj, hne⟩ := ht
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact hne ⟨rfl, h4 _ _ (hi.trans hj.symm)⟩
        | cast j => exact h3 j t u' (hj.symm.trans (h1 j u'))
      | cast i => exact h3 i t u (hi.symm.trans (h1 i u))
  refine ⟨min ε 1, lt_min hε one_pos, a, fun x hx => by linarith [ha x hx], fun φ hφ h0 hφε => ?_⟩
  have hfar (c) (q) : 1 < dist (vertProj (φ c q)) (vertProj a) := by
    have h5 := ha _ (L.apply_mem_carrier (comp (c, 0)) (par (c, 0)))
    rw [← hL.1, ← h0] at h5
    have h6 := (hφε c q).trans_le (min_le_right _ _)
    linarith [dist_triangle_left (vertProj (φ c 0)) (vertProj a) (vertProj (φ c q))]
  have hφa (c) : Disjoint (range (φ c)) (range fun θ => a + ballCircle θ) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨θ, hθ⟩
    have h5 := hfar c q
    rw [← hθ] at h5
    exact lt_asymm h5 (dist_vertProj_circle a θ)
  have hφ' : IsChartSystem (L.snocCircle a (1 / 4) (by norm_num) hdisj) φ :=
    ⟨fun i => ⟨(hφ.isCrossingChart i).toIsColumnChart, fun q => by
      rw [hcar, mem_union, or_iff_left fun h => disjoint_left.1 (hφa i) (mem_range_self q) h]
      exact (hφ.isCrossingChart i).mem_iff q⟩, hφ.eq_of_vertProj⟩
  obtain ⟨C, rfl, hCL, hCs⟩ := H φ hφ' (fun c => (h0 c).trans (h1 _ _).symm)
    fun c q => (hφε c q).trans_le (min_le_left _ _)
  refine ⟨hfar, ?_⟩
  have hsm (v) : (C.link v).carrier =
      smoothing L C.chart v ∪ range fun θ => a + ballCircle θ := by
    have h5 : (range fun θ => a + ballCircle θ) \ ⋃ i, C.chart i '' ball 0 1 =
        range fun θ => a + ballCircle θ :=
      (disjoint_iUnion_right.2 fun i =>
        (hφa i).symm.mono_right (image_subset_range _ _)).sdiff_eq_left
    rw [C.carrier_eq, smoothing, hCL, hcar, smoothing, union_sdiff_distrib, union_right_comm, h5]
  -- the component that is the circle
  have hcomp (v : P.addLoop.Crossing → Fin 2) : (range fun θ => a + ballCircle θ) ⊆
      range (C.link (vertexIndex v) (C.corners.component v
        (P.addLoop.mirror.circleOf (mirrorState v) (Sum.inr (Fin.last _))))) := by
    obtain ⟨l, hl⟩ := (C.link (vertexIndex v)).exists_subset_range_of_subset_carrier
      (isPreconnected_range (continuous_const.add contDiff_ballCircle.continuous))
      (range_nonempty fun θ => a + ballCircle θ) (by rw [hsm]; exact subset_union_right)
    have h5 : C.strand 0 ∈ range fun θ => a + ballCircle θ := by
      rw [Knot.Link.snocCircle_last] at hCs
      simpa only [add_smul_unknotCurve] using hCs
    obtain ⟨t, ht⟩ := hl h5
    obtain ⟨t', ht'⟩ := C.strand_mem v
    obtain rfl := ((C.link _).injective (ht.trans ht'.symm)).1
    exact hl
  -- the points on the other arcs lie on the link
  have hpt (e : P.addLoop.mirror.Edge) (he : e ≠ Sum.inr (Fin.last _)) :
      C.corners.point e ∈ L.carrier := by
    have h5 := C.corners.point_mem (fun _ => 0) e
    have h6 : C.corners.point e ∈ (C.link (vertexIndex fun _ => 0)).carrier :=
      Knot.Link.mem_carrier.2 ⟨_, h5⟩
    rw [hsm] at h6
    rcases h6 with (⟨h6, -⟩ | h6) | h6
    · exact h6
    · obtain ⟨i, q, -, hq⟩ := mem_iUnion.1 h6
      exact absurd ⟨q, hq⟩ (C.point_notMem e i)
    · obtain ⟨t, ht⟩ := hcomp _ h6
      obtain ⟨t', ht'⟩ := h5
      have h8 := (C.corners.component _).injective ((C.link _).injective (ht.trans ht'.symm)).1
      rcases e with e | e
      · induction e using Quotient.inductionOn with
        | h d => exact absurd h8.symm (P.addLoop.mirror.dartCircle_ne_loopCircle _ d _)
      · exact absurd (congrArg Sum.inr (Sum.inr.inj h8).symm) he
  obtain ⟨ψ, hψ, hψc, hψa, hψp, hψd⟩ := exists_circleChart a
  have hψL (q) : ψ q ∉ L.carrier := fun h => by linarith [ha _ h, hψa q]
  have hψφ (i) : Disjoint (range ψ) (range (C.chart i)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
    have h5 := hfar i q'
    rw [hq'] at h5
    exact lt_asymm h5 (hψa q)
  obtain ⟨C', h5, h6, h7⟩ := C.exists_strand_eq hcomp hφa (mem_range_self Real.pi)
    ⟨hψ, fun q => by
      rw [hCL, hcar, mem_union, or_iff_right (hψL q)]
      exact hψc q⟩ ((hψc 0).2 ⟨rfl, rfl⟩) hψp hψφ fun e he => by
        rintro ⟨q, hq⟩
        exact hψL q (hq ▸ hpt e he)
  exact ⟨C', h5, fun v => (h7 v).trans (hsm v), fun w hw => h6 ▸ hψd w hw⟩

end FurtherProofs.SingularCube
