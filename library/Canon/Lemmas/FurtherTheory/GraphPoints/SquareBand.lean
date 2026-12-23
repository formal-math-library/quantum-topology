/-
Bands along the square of the plane, thickened.
-/
import Canon.Lemmas.Skein.LadderGraph
import Canon.Lemmas.Skein.Relative.TransverseToBoundary

/-!
# Bands along a square

In the thickening of the square `[-1, 1] × [-1, 1]` a band over the middle line from the left side
to the right one, which may turn about that line, is a relative framed link.

## Main results

* `FurtherTheory.GraphPoints.mem_regionBoundary_iff`: the two ends lie on the boundary.
* `FurtherTheory.GraphPoints.isTransverseToBoundary_square`: bands which leave the left and right
  sides with a velocity that is not vertical are transverse to the boundary.
* `FurtherTheory.GraphPoints.isRelFramingOf_band`: such bands are framings of the middle line.
-/

open scoped Manifold ContDiff
open Set Skein Skein.LadderGraph

noncomputable section

namespace FurtherTheory.GraphPoints

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The rectangle of parameters. -/
abbrev rect : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1

/-- The band along the edge whose cross-section at `q.1` is given by the heights `y q` across the
strip and `z q` over the plane. -/
def band (y z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : Plane × ℝ := (rung 0 (q.1, y q), z q)

/-- The two ends of a band, directed as the bands of relative links need. -/
def bandEnds (y z : ℝ × ℝ → ℝ) (i : Fin 2) (t : ℝ) : Plane × ℝ :=
  if i = 1 then band y z (1, t) else band y z (0, -t)

/-- The two points of width a half in the middles of the ends, directed the same way across the
edge. -/
def sameWay (i : Fin 2) (t : ℝ) : Plane × ℝ := (rung 0 (if i = 1 then 1 else 0, t / 2), 0)

/-- The straight flat band of width a half, across the strip. -/
def straightY (q : ℝ × ℝ) : ℝ := q.2 / 2

/-- The thickened square. -/
abbrev thickSquare : Set (Plane × ℝ) := box (-1) 1 (-1) 1 ×ˢ Icc (-1 : ℝ) 1

/-- The points of the open thickened square are not on its boundary. -/
theorem notMem_regionBoundary {p : Plane × ℝ} (h0 : |p.1 0| < 1) (h1 : |p.1 1| < 1)
    (h2 : |p.2| < 1) : p ∉ regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare := by
  have hc0 : Continuous fun p : Plane × ℝ => p.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_fst
  have hc1 : Continuous fun p : Plane × ℝ => p.1 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_fst
  rintro (hb | hb)
  · refine hb.2 (mem_interior.2 ⟨{p | p.1 0 ∈ Ioo (-1 : ℝ) 1 ∧ p.1 1 ∈ Ioo (-1 : ℝ) 1 ∧
        p.2 ∈ Ioo (-1 : ℝ) 1}, ?_, ?_, abs_lt.1 h0, abs_lt.1 h1, abs_lt.1 h2⟩)
    · rintro p ⟨h0, h1, h2⟩
      exact ⟨⟨Ioo_subset_Icc_self h0, Ioo_subset_Icc_self h1⟩, Ioo_subset_Icc_self h2⟩
    · exact (isOpen_Ioo.preimage hc0).inter
        ((isOpen_Ioo.preimage hc1).inter (isOpen_Ioo.preimage continuous_snd))
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
    exact hb.2.elim

/-- The frontier of the thickened square away from its top, bottom and long sides consists of the
two ends. -/
theorem mem_regionBoundary_iff {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) {h : ℝ}
    (hy : |q.2| < 1) (hh : |h| < 1) :
    (rung 0 q, h) ∈ regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare ↔ q.1 = 0 ∨ q.1 = 1 := by
  constructor
  · intro hb
    by_contra hne
    rw [not_or] at hne
    have h1 : 0 < q.1 := lt_of_le_of_ne hq.1 (Ne.symm hne.1)
    have h2 : q.1 < 1 := lt_of_le_of_ne hq.2 hne.2
    exact notMem_regionBoundary (abs_lt.2 (by simp; constructor <;> linarith)) (by simpa using hy)
      hh hb
  · intro he
    rw [abs_lt] at hy hh
    have hmem : (rung 0 q, h) ∈ thickSquare := by
      refine ⟨?_, hh.1.le, hh.2.le⟩
      exact ⟨by simp; constructor <;> linarith [hq.1, hq.2],
        by simpa using ⟨hy.1.le, hy.2.le⟩⟩
    refine Or.inl ⟨subset_closure hmem, fun hi => ?_⟩
    obtain ⟨U, hU, hUo, hqU⟩ := mem_interior.1 hi
    have hc : Continuous fun s : ℝ => (rung 0 (s, q.2), h) := by
      unfold rung; fun_prop
    have hV : (fun s : ℝ => (rung 0 (s, q.2), h)) ⁻¹' U ∈ nhds q.1 :=
      (hUo.preimage hc).mem_nhds (by simpa using hqU)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    rcases he with he | he
    · have hb := hU (hball (show q.1 - ε / 2 ∈ Metric.ball q.1 ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      have hb1 := hb.1
      have := hb1.1.1
      simp [he] at this
      linarith
    · have hb := hU (hball (show q.1 + ε / 2 ∈ Metric.ball q.1 ε by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
      have hb1 := hb.1
      have := hb1.1.2
      simp [he] at this
      linarith

/-- Rectangles whose ends lie on the left and right sides of the square, and which leave these sides
with a velocity that is not vertical, are transverse to the boundary.  The sign `e` is `1` on the
left side and `-1` on the right side. -/
theorem isTransverseToBoundary_square {m : ℕ} {a : Fin m → ℝ × ℝ → Plane × ℝ}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (a j) rect)
    (h : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), ∃ e : ℝ, |e| = 1 ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      (a j (s, t)).1 0 = -e ∧ |(a j (s, t)).1 1| < 1 ∧ |(a j (s, t)).2| < 1 ∧
      ∃ c, 0 < (1 - 2 * s) * (e * c) ∧
        HasDerivWithinAt (fun u => (a j (u, t)).1 0) c (Icc 0 1) s) :
    IsTransverseToBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare a := by
  refine .of_hasDerivWithinAt ha fun j s hs t ht => ?_
  obtain ⟨e, he, h⟩ := h j s hs
  obtain ⟨h0, h1, h2, c, hc, hd⟩ := h t ht
  have hee : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : Plane × ℝ => e * p.1 0 :=
    (ContDiff.contMDiff (f := fun p : Plane => e * p 0) (by fun_prop)).comp contMDiff_fst
  have hf0 : e * (a j (s, t)).1 0 = -1 := by rw [h0, mul_neg, hee]
  refine ⟨fun p => e * p.1 0, e * c, hc, hf.mdifferentiableAt (by simp), fun t' ht' => ?_,
    hd.const_mul e, ?_⟩
  · exact congrArg (e * ·) ((h t' ht').1.trans h0.symm)
  · have hc1 : Continuous fun p : Plane × ℝ => |p.1 1| :=
      ((PiLp.continuous_apply 2 _ 1).comp continuous_fst).abs
    have hc2 : Continuous fun p : Plane × ℝ => |p.2| := continuous_snd.abs
    have hev : ∀ᶠ p in nhds (a j (s, t)), e * p.1 0 < 1 ∧ |p.1 1| < 1 ∧ |p.2| < 1 :=
      (hf.continuous.continuousAt.eventually_lt continuousAt_const (hf0.trans_lt (by norm_num))).and
        ((hc1.continuousAt.eventually_lt continuousAt_const h1).and
          (hc2.continuousAt.eventually_lt continuousAt_const h2))
    filter_upwards [hev] with p hp hlt
    replace hlt : -1 < e * p.1 0 := hf0.symm.trans_lt hlt
    have hp0 : |p.1 0| = |e * p.1 0| := by rw [abs_mul, he, one_mul]
    exact notMem_regionBoundary (hp0.trans_lt (abs_lt.2 ⟨hlt, hp.1⟩)) hp.2.1 hp.2.2

/-- A band inside the edge, turning about the middle line, is a relative framing of that line
between its ends. -/
theorem isRelFramingOf_band {y z : ℝ × ℝ → ℝ} (y' z' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) (hy' : ∀ q, HasFDerivAt y (y' q) q)
    (hz' : ∀ q, HasFDerivAt z (z' q) q) (h0 : ∀ s, y (s, 0) = 0 ∧ z (s, 0) = 0)
    (hbound : ∀ q ∈ rect, |y q| < 1 ∧ |z q| < 1)
    (himm : ∀ q ∈ rect, y' q (0, 1) ≠ 0 ∨ z' q (0, 1) ≠ 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun t => (y (s, t), z (s, t))) (Icc (-1) 1)) :
    IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare (bandEnds y z) (band y z '' rect)
      ((rung 0 '' (Icc 0 1 ×ˢ {0})) ×ˢ {0}) := by
  have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => rung 0 (q.1, y q) :=
    contDiff_const.add (rungLinear.contDiff.comp (contDiff_fst.prodMk hy))
  have hp : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare (bandEnds y z)
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => band y z) := by
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩, fun i => i.elim0, fun j => ?_, fun j q hq => ?_,
      fun j j' q hq q' hq' h => ?_, fun i => i.elim0, fun j q hq => ?_, fun j => ?_, fun i => ?_⟩
    · exact (hf.contMDiff.prodMk hz.contMDiff).contMDiffOn
    · have hu : UniqueDiffWithinAt ℝ rect q :=
        ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num))) q hq
      have hF : HasFDerivAt (fun q : ℝ × ℝ => rung 0 (q.1, y q))
          (rungLinear.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (y' q))) q :=
        (rungLinear.hasFDerivAt.comp q (hasFDerivAt_fst.prodMk (hy' q))).const_add _
      have key : Function.Injective
          ((rungLinear.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (y' q))).prod (z' q)) := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have h1 : ((v.1, y' q v) : ℝ × ℝ) = (0, 0) :=
          rungLinear_injective ((congrArg Prod.fst hv).trans (map_zero rungLinear).symm)
        have hv1 : v.1 = 0 := congrArg Prod.fst h1
        have hv2 : y' q v = 0 := congrArg Prod.snd h1
        have h2 : z' q v = 0 := congrArg Prod.snd hv
        have hsm : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simpa using hv1) (by simp)
        rw [hsm, map_smul, smul_eq_mul, mul_eq_zero] at h2 hv2
        rcases himm q hq with h | h
        · rw [hsm, hv2.resolve_right h, zero_smul]
        · rw [hsm, h2.resolve_right h, zero_smul]
      rw [show band y z = fun q => (rung 0 (q.1, y q), z q) from rfl,
        mfderivWithin_prodMk (hf.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt
          (hz.contMDiff.mdifferentiableAt (by simp)).mdifferentiableWithinAt
          hu.uniqueMDiffWithinAt,
        mfderivWithin_eq_fderivWithin, mfderivWithin_eq_fderivWithin,
        hF.hasFDerivWithinAt.fderivWithin hu, (hz' q).hasFDerivWithinAt.fderivWithin hu]
      exact key
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      have e0 := congrArg (fun p : Plane => p 0) h1
      have e1 := congrArg (fun p : Plane => p 1) h1
      simp [band] at e0 e1 h2
      obtain ⟨s, t⟩ := q
      obtain ⟨s', t'⟩ := q'
      obtain rfl : s = s' := e0
      exact ⟨Subsingleton.elim j j', Prod.ext rfl
        (hinj s hq.1 hq.2 hq'.2 (Prod.ext e1 h2))⟩
    · obtain ⟨hby, hbz⟩ := hbound q hq
      refine ⟨⟨?_, abs_le.1 hbz.le⟩, mem_regionBoundary_iff (q := (q.1, y q)) hq.1 hby hbz⟩
      exact ⟨by simp [band]; constructor <;> linarith [hq.1.1, hq.1.2],
        by simpa [band] using abs_le.1 hby.le⟩
    · exact ⟨0, 1, fun t _ => by simp [bandEnds]⟩
    · refine ⟨0, ?_⟩
      fin_cases i <;> simp [bandEnds]
  have hset : band y z '' rect =
      bandSet (fun i : Fin 0 => i.elim0) ∪ arcSet (fun _ : Fin 1 => band y z) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact Or.inr ⟨0, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
    · rintro (⟨i, -⟩ | ⟨_, s, t, h0', h1, ht, rfl⟩)
      · exact i.elim0
      · exact ⟨(s, t), ⟨⟨h0', h1⟩, abs_le.1 ht⟩, rfl⟩
  have ht : IsTransverseToBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare fun _ : Fin 1 => band y z := by
    refine isTransverseToBoundary_square hp.2.2.1 fun j s hs => ⟨1 - 2 * s, ?_, fun t ht => ?_⟩
    · rcases hs with rfl | rfl <;> norm_num
    have hq : (s, t) ∈ rect := by
      refine ⟨?_, ht⟩
      rcases hs with rfl | rfl <;> norm_num
    refine ⟨by simp [band], by simpa [band] using (hbound _ hq).1, (hbound _ hq).2, 2, ?_, ?_⟩
    · rcases hs with rfl | rfl <;> norm_num
    · have hd : HasDerivAt (fun u : ℝ => 2 * u - 1) 2 s := by
        simpa using ((hasDerivAt_id' s).const_mul 2).sub_const 1
      exact hd.hasDerivWithinAt.congr (fun u _ => by simp [band]) (by simp [band])
  refine ⟨⟨0, 1, _, _, hp.isRelBandSystem ht, hset⟩, 0, 1, _, _, hp, hset, ?_⟩
  ext ⟨p, h⟩
  simp only [mem_prod, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨s, t⟩, ⟨hs, rfl : t = 0⟩, rfl⟩, rfl⟩
    exact Or.inr ⟨0, s, hs.1, hs.2, by simp [band, h0]⟩
  · rintro (⟨i, -⟩ | ⟨-, s, hs0, hs1, he⟩)
    · exact i.elim0
    · simp [band, h0] at he
      exact ⟨⟨(s, 0), ⟨⟨hs0, hs1⟩, rfl⟩, he.1⟩, he.2.symm⟩

/-- The straight flat band is a relative framing of the middle line. -/
theorem isRelFramingOf_straight :
    IsRelFramingOf ((𝓡 2).prod 𝓘(ℝ, ℝ)) thickSquare (bandEnds straightY fun _ => 0)
      (band straightY (fun _ => 0) '' rect) ((rung 0 '' (Icc 0 1 ×ˢ {0})) ×ˢ {0}) := by
  refine isRelFramingOf_band (fun _ => (1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (fun _ => 0)
    (contDiff_snd.div_const _) contDiff_const (fun q => ?_) (fun q => hasFDerivAt_const _ _)
    (fun s => by simp [straightY]) (fun q hq => ?_) (fun q _ => Or.inl (by simp))
    (fun s _ t _ t' _ h => by simpa [straightY] using h)
  · convert ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q) using 1
    funext p
    simp [straightY]
    ring
  · simp [straightY, abs_lt]
    constructor <;> linarith [hq.2.1, hq.2.2]

end FurtherTheory.GraphPoints

end
