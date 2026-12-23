/-
The lift of the sum of a complex line and a trivial line off the zeros of a projection.
-/
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Jump
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LineFrames

/-!
# Lifts of the sum of a complex line and a trivial line

Where the first projection of a complex line in `ℂ × ℂ` has no zero its phase trivialises the line,
so the two branches of the square root of this phase give a lift of the sum of the line and a
trivial line.  Around a transverse zero the phase turns once, and the lift changes its sign.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.LineFrames.rootLift`: the lift.

## Main results

* `FurtherProofs.InstantonKnot.Official.LineFrames.isMarking_rootLift`: it is a marking.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.Marking GaugeAnalysis.SphereMarking

noncomputable section

namespace FurtherProofs.InstantonKnot.Official.LineFrames

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} (s : LineFrames A) {i j : A.Index}
  {x y : Coord n}

/-- The phase of the first projection. -/
def reference (i : A.Index) (x : Coord n) : Circle := phase (s.toFun i x).1

/-- The phases are changed by the changes of frames. -/
theorem reference_eq (hx : x ∈ A.domain i) (hy : y ∈ A.domain j) (h : A.chart i x = A.chart j y)
    (h0 : (s.toFun i x).1 ≠ 0) : s.reference i x = s.reference j y * s.change i j x y := by
  have e : s.product i j x y * (s.toFun j y).1 = (lengthSq (s.toFun j y) : ℂ) * (s.toFun i x).1 :=
    congrArg Prod.fst (s.smul_eq hx hy h)
  have hs := coe_lengthSq_ne_zero (s.ne_zero j y hy)
  have h1 : (s.toFun j y).1 ≠ 0 := fun h1 => mul_ne_zero hs h0 (by rw [← e, h1, mul_zero])
  rw [reference, reference, change, mul_comm, ← phase_mul (s.product_ne_zero hx hy h) h1, e,
    phase_mul hs h0, phase_ofReal (s.size_pos hy), one_mul]

/-- The points of a chart where the first projection is not zero. -/
def support (i : A.Index) : Set (Coord n) := {x ∈ A.domain i | (s.toFun i x).1 ≠ 0}

theorem isOpen_support (i : A.Index) : IsOpen (s.support i) :=
  (s.contDiffOn_fst i).continuousOn.isOpen_inter_preimage (A.isOpen_domain i) isOpen_ne

theorem continuousOn_reference (i : A.Index) : ContinuousOn (s.reference i) (s.support i) := by
  rw [(show Topology.IsInducing (fun z : Circle => (z : ℂ)) from ⟨rfl⟩).continuousOn_iff]
  have h := (s.contDiffOn_fst i).continuousOn.mono fun x (hx : x ∈ s.support i) => hx.1
  exact (h.div (Complex.continuous_ofReal.comp_continuousOn h.norm) fun x hx => by
    simpa using hx.2).congr fun x hx => coe_phase hx.2

/-- The piece of a chart over a slit circle. -/
def slitPiece (i : A.Index) (b : Bool) : A.Index × Set (Coord n) :=
  (i, s.support i ∩ s.reference i ⁻¹' slitCircle b)

open Classical in
/-- The branch of the square root on a piece. -/
def branch (p : A.Index × Set (Coord n)) : Bool :=
  decide (p.2 ⊆ s.reference p.1 ⁻¹' slitCircle true)

/-- The square root of the phase on a piece. -/
def pieceRoot (p : A.Index × Set (Coord n)) (x : Coord n) : Circle :=
  root (s.branch p) (s.reference p.1 x)

/-- On a piece the phase lies in the slit circle of its branch. -/
theorem reference_mem_slitCircle {p : A.Index × Set (Coord n)}
    (hp : p ∈ range fun q : A.Index × Bool => s.slitPiece q.1 q.2) (hx : x ∈ p.2) :
    s.reference p.1 x ∈ slitCircle (s.branch p) := by
  classical
  obtain ⟨⟨i, b⟩, rfl⟩ := hp
  by_cases h : (s.slitPiece i b).2 ⊆ s.reference i ⁻¹' slitCircle true
  · rw [show s.branch (s.slitPiece i b) = true from decide_eq_true h]
    exact h hx
  · rw [show s.branch (s.slitPiece i b) = false from decide_eq_false h]
    cases b
    · exact hx.2
    · exact absurd inter_subset_right h

theorem mem_support {p : A.Index × Set (Coord n)}
    (hp : p ∈ range fun q : A.Index × Bool => s.slitPiece q.1 q.2) (hx : x ∈ p.2) :
    x ∈ s.support p.1 := by
  obtain ⟨⟨i, b⟩, rfl⟩ := hp
  exact hx.1

theorem continuousOn_pieceRoot {p : A.Index × Set (Coord n)}
    (hp : p ∈ range fun q : A.Index × Bool => s.slitPiece q.1 q.2) :
    ContinuousOn (s.pieceRoot p) p.2 :=
  (continuousOn_root _).comp ((s.continuousOn_reference _).mono fun _ => s.mem_support hp)
    fun _ => s.reference_mem_slitCircle hp

/-- **The lift** by the two branches of the square root of the phase, off the set `w` where the
first projection is zero. -/
def rootLift {w : Set M} (hw : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ w ↔ (s.toFun i x).1 = 0) :
    SpinLift s.bundle (univ \ (∅ ∪ w)) where
  pieces := range fun q : A.Index × Bool => s.slitPiece q.1 q.2
  isOpen_piece := by
    rintro p ⟨⟨i, b⟩, rfl⟩
    refine ⟨(s.continuousOn_reference i).isOpen_inter_preimage (s.isOpen_support i)
      (isOpen_slitCircle b), fun x hx => ⟨isRegularPoint_of_mem_domain hx.1.1, mem_univ _, ?_⟩⟩
    rintro (h | h)
    · exact h
    · exact hx.1.2 ((hw i x hx.1.1).1 h)
  exists_piece m hm := by
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
    obtain ⟨b, hb⟩ := exists_mem_slitCircle (s.reference i x)
    exact ⟨s.slitPiece i b, ⟨(i, b), rfl⟩, x,
      ⟨⟨hx, fun h => hm.2 (Or.inr ((hw i x hx).2 h))⟩, hb⟩, rfl⟩
  lift p q x y := axisSpin ((s.pieceRoot q y)⁻¹ * s.pieceRoot p x)
  liftsRotation p hp q hq x hx y hy e := by
    have hx' := s.mem_support hp hx
    have h : (s.pieceRoot q y)⁻¹ * s.pieceRoot p x * ((s.pieceRoot q y)⁻¹ * s.pieceRoot p x) =
        s.change p.1 q.1 x y := by
      rw [mul_mul_mul_comm, ← mul_inv, pieceRoot, pieceRoot, root_mul_self, root_mul_self,
        s.reference_eq hx'.1 (s.mem_support hq hy).1 e hx'.2, inv_mul_cancel_left]
    have h' := liftsRotation_axisSpin ((s.pieceRoot q y)⁻¹ * s.pieceRoot p x)
    rwa [h] at h'
  lift_comp p _ q _ o _ x _ y _ z _ _ _ := by
    rw [← axisSpin_mul, mul_assoc, mul_inv_cancel_left]
  continuousOn_lift p hp q hq U ψ hl :=
    continuous_axisSpin.comp_continuousOn
      (((s.continuousOn_pieceRoot hq).comp (hl.2.2.2.1.continuousOn.mono fun _ hr => hr.1.1)
        fun _ hr => hr.2).inv.mul ((s.continuousOn_pieceRoot hp).mono fun _ hr => hr.1.2))

/-- **The lift changes its sign around the zeros** of the first projection, if through each of them
there is a disc on which the first projection is the coordinate. -/
theorem isMarking_rootLift {w : Set M}
    (hw : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ w ↔ (s.toFun i x).1 = 0)
    (hd : ∀ m ∈ w, IsCodimTwoAt n (univ \ ∅) w m ∧ ∃ i, ∃ x₀ ∈ A.domain i, A.chart i x₀ = m ∧
      ∃ c : ℂ → Coord n, c 0 = x₀ ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt c z ∧ (s.toFun i (c z)).1 = z) :
    (s.rootLift hw).IsMarking univ w := by
  classical
  refine GaugeAnalysis.MarkedExamples.isMarking_of_jump _ (fun m hm => (hd m hm.1.1).1) fun m hm => ?_
  obtain ⟨-, i, x₀, hx₀, hxm, c, hc0, hc⟩ := hd m hm.1.1
  refine ⟨i, x₀, hx₀, hxm, fun O hO hxO => ?_⟩
  have hcO : ∀ᶠ z in 𝓝 (0 : ℂ), c z ∈ O ∩ A.domain i := hc.self_of_nhds.1.eventually
    (by rw [hc0]; exact (hO.inter (A.isOpen_domain i)).mem_nhds ⟨hxO, hx₀⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hc.and hcO)
  set ε := δ / 2
  have h0 : 0 < ε := half_pos hδ
  let u : ℝ → ℂ := fun φ => (ε : ℂ) * (Circle.exp (-φ) : ℂ)
  have hu : ∀ φ, dist (u φ) 0 < δ := fun φ => by
    rw [dist_zero_right, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h0]
    exact half_lt_self hδ
  let ring : ℝ → Coord n := fun φ => c (u φ)
  have hfst : ∀ φ, (s.toFun i (ring φ)).1 = u φ := fun φ => (hball (hu φ)).1.2
  have hne : ∀ φ, u φ ≠ 0 := fun φ => mul_ne_zero (by exact_mod_cast h0.ne') (Circle.coe_ne_zero _)
  have href : ∀ φ, s.reference i (ring φ) = Circle.exp (-φ) := fun φ => by
    rw [reference, hfst]
    refine Circle.ext ?_
    rw [coe_phase (hne φ), norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h0, mul_div_cancel_left₀ _ (by exact_mod_cast h0.ne')]
  have hring : Continuous ring := continuous_iff_continuousAt.2 fun φ =>
    (hball (hu φ)).1.1.comp (f := u) (by fun_prop)
  have harc : ∀ (b : Bool) (t : Set ℝ),
      (∀ φ ∈ t, 0 ≤ (if b then (1 : ℝ) else -1) * Real.cos φ) →
      ring '' t ⊆ O ∩ (s.slitPiece i b).2 := by
    rintro b t ht _ ⟨φ, hφ, rfl⟩
    refine ⟨(hball (hu φ)).2.1, ⟨(hball (hu φ)).2.2, by rw [hfst]; exact hne φ⟩, ?_⟩
    have h1 := ht φ hφ
    have h2 : Real.cos φ ≠ 0 ∨ Real.sin φ ≠ 0 := by
      by_contra! h2
      simpa [h2] using Real.sin_sq_add_cos_sq φ
    have h3 : (Circle.exp (-φ) : ℂ).re = Real.cos φ := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have h4 : (Circle.exp (-φ) : ℂ).im = -Real.sin φ := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    rw [mem_preimage, href]
    refine Complex.mem_slitPlane_iff.2 ?_
    cases b
    · simpa [h3, h4, -Circle.exp_neg, -Circle.coe_exp] using h2.imp_left
        (by simpa using h1 : Real.cos φ ≤ 0).lt_of_ne
    · simpa [h3, h4, -Circle.exp_neg, -Circle.coe_exp] using h2.imp_left
        (by simpa using h1 : 0 ≤ Real.cos φ).lt_of_ne'
  have htrue := harc true (Icc (-(Real.pi / 2)) (Real.pi / 2)) fun φ hφ => by
    simpa using Real.cos_nonneg_of_mem_Icc hφ
  have hfalse := harc false (Icc (Real.pi / 2) (Real.pi + Real.pi / 2)) fun φ hφ => by
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hφ.1 hφ.2
    simpa using this
  have hπ := Real.pi_pos
  have hper : ring (Real.pi + Real.pi / 2) = ring (-(Real.pi / 2)) := by
    refine congrArg c (congrArg (fun z : Circle => (ε : ℂ) * (z : ℂ)) ?_)
    rw [show -(-(Real.pi / 2)) = -(Real.pi + Real.pi / 2) + 2 * Real.pi by ring,
      Circle.exp_add_two_pi]
  have hbt : s.branch (s.slitPiece i true) = true := decide_eq_true inter_subset_right
  have hbf : s.branch (s.slitPiece i false) = false := by
    refine decide_eq_false fun h => ?_
    have h1 : s.reference i (ring Real.pi) ∈ slitCircle true :=
      h (hfalse ⟨Real.pi, ⟨by linarith, by linarith⟩, rfl⟩).2
    rw [href] at h1
    have h2 : (Circle.exp (-Real.pi) : ℂ) ∈ Complex.slitPlane := h1
    rw [Complex.mem_slitPlane_iff, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at h2
    norm_num at h2
  have hlift : ∀ φ, (s.rootLift hw).lift (s.slitPiece i true) (s.slitPiece i false) (ring φ)
      (ring φ) = axisSpin ((root false (Circle.exp (-φ)))⁻¹ * root true (Circle.exp (-φ))) :=
    fun φ => by
      show axisSpin ((s.pieceRoot (s.slitPiece i false) (ring φ))⁻¹ *
        s.pieceRoot (s.slitPiece i true) (ring φ)) = _
      rw [pieceRoot, pieceRoot, hbt, hbf, show (s.slitPiece i true).1 = i from rfl,
        show (s.slitPiece i false).1 = i from rfl, href]
  refine ⟨s.slitPiece i true, ⟨(i, true), rfl⟩, s.slitPiece i false, ⟨(i, false), rfl⟩, rfl, rfl,
    ring '' Icc (-(Real.pi / 2)) (Real.pi / 2),
    ring '' Icc (Real.pi / 2) (Real.pi + Real.pi / 2),
    isPreconnected_Icc.image _ hring.continuousOn, isPreconnected_Icc.image _ hring.continuousOn,
    htrue, hfalse,
    ring (Real.pi / 2), ⟨mem_image_of_mem _ ⟨by linarith, le_rfl⟩,
      mem_image_of_mem _ ⟨le_rfl, by linarith⟩⟩,
    ring (-(Real.pi / 2)), ⟨mem_image_of_mem _ ⟨le_rfl, by linarith⟩,
      hper ▸ mem_image_of_mem _ ⟨by linarith, le_rfl⟩⟩, ?_⟩
  have e1 : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have e2 : (Circle.exp (-(Real.pi / 2)) : ℂ) = -Complex.I := by
    rw [Circle.exp_neg, Circle.coe_inv, e1, Complex.inv_I]
  rw [hlift, hlift, neg_neg]
  simp only [root, Bool.false_eq_true, if_false, if_true, e1, e2, neg_neg, Complex.arg_I,
    Complex.arg_neg_I, ← Circle.exp_add, ← Circle.exp_neg]
  rw [show -(Real.pi / 2 + Real.pi / 2 / 2) + -(Real.pi / 2) / 2 = -Real.pi by ring,
    show -(Real.pi / 2 + -(Real.pi / 2) / 2) + Real.pi / 2 / 2 = 0 by ring]
  intro h
  have h' := congrArg (fun v : Quaternion ℝ => v.re) h
  simp [axisSpin, Circle.coe_exp] at h'
  norm_num at h'

end FurtherProofs.InstantonKnot.Official.LineFrames

end
