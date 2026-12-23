/-
The classes on the cables of the great circle that the dots on all strands kill.
-/
import Canon.Lemmas.FoamCategories.Kirby.PairPictures
import Canon.Lemmas.Lasagna.EmptyLink
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.NestedCables
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.ParallelChart
import Canon.Lemmas.FurtherNotions.Models.Discs.DotKernel
import Canon.Lemmas.FurtherNotions.Models.Discs.LevelCharts
import Canon.Lemmas.FurtherNotions.Models.Discs.OuterChart
import Canon.Lemmas.FurtherNotions.Models.Twist.Latitudes

/-!
# Dots on cables of the great circle

The strands of the cables of the great circle, for its tube of framing zero, are latitudes of a
great sphere, so their framings are ignored.  The outermost strand on either side bounds a disc off
the others.  So the classes which the dots on all strands kill are multiples of one class.

## Main results

* `FurtherNotions.ignoresFraming_cable`: the framings.
* `FurtherNotions.exists_dotKernel_le_span_cable`: the classes killed by all dots.
-/

open scoped Manifold ContDiff Topology DirectSum RealInnerProductSpace
open Set Filter Function Metric
open Lasagna
open Lasagna.LevelSheet (Slice)
open Knot.SphereTube (tube)

noncomputable section

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

namespace FurtherNotions

variable {k : Type} [Field k] {A : Theory.{0} k 2} {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- **The framings of the cables are ignored.** -/
theorem ignoresFraming_cable (hA : A.HasUnlinkValues) (c : (Fin 1 → ℕ) × (Fin 1 → ℕ))
    {K : SphereLink} (hK : K.carrier = (cable (tube 0) c).carrier) : A.IgnoresFraming K := by
  classical
  have hsq : ∀ a : Strand c, (√(1 + a.point.re ^ 2)) ^ 2 = 1 + a.point.re ^ 2 := fun a =>
    Real.sq_sqrt (by positivity)
  have hpos : ∀ a : Strand c, 0 < √(1 + a.point.re ^ 2) := fun a => by positivity
  have htube : ∀ (a : Strand c) (t : ℝ), (tube 0 a.1 (t, a.point) : E4) =
      (√(1 + a.point.re ^ 2))⁻¹ • !₂[Real.cos t, Real.sin t, a.point.re, 0] := fun a t => by
    have him := Shape.point_im c a
    have hn : ‖a.point‖ ^ 2 = a.point.re ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, him]
      ring
    show Knot.SphereTube.tubeFun 0 (t, a.point) = _
    rw [Knot.SphereTube.tubeFun]
    simp [Knot.SphereTube.twist, Knot.SphereTube.rho, hn, him]
  refine hA.ignoresFraming_of_latitudes (u := EuclideanSpace.single 2 1)
    (v := EuclideanSpace.single 3 1) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])
    (S := Finset.univ.image fun a : Strand c => (√(1 + a.point.re ^ 2))⁻¹ * a.point.re) ?_
    (hK.trans ?_)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    intro a
    rw [← sq_lt_one_iff_abs_lt_one, mul_pow, inv_pow, hsq, inv_mul_lt_iff₀ (by positivity)]
    linarith
  · ext x
    rw [mem_cable_carrier_iff]
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul, Finset.mem_image,
      Finset.mem_univ, true_and, mem_ofPred_eq]
    constructor
    · rintro ⟨a, t, rfl⟩
      rw [strandCurve, htube]
      simp
    · rintro ⟨h3, a, h2⟩
      let z : ℂ := ⟨(x : E4) 0, (x : E4) 1⟩
      have hn : (x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 + (x : E4) 2 ^ 2 + (x : E4) 3 ^ 2 = 1 := by
        have h := EuclideanSpace.norm_sq_eq (x : E4)
        rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at h
        simpa using h.symm
      have hz : ‖z‖ = (√(1 + a.point.re ^ 2))⁻¹ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (inv_pos.2 (hpos a)).le, Complex.sq_norm,
          Complex.normSq_apply, inv_pow, hsq]
        rw [h3, ← h2, mul_pow, inv_pow, hsq] at hn
        have h0 : (1 : ℝ) + a.point.re ^ 2 ≠ 0 := by positivity
        simp only [z]
        field_simp at hn ⊢
        linarith
      refine ⟨a, a.direction * z.arg, Subtype.ext ?_⟩
      have hd : a.direction * (a.direction * z.arg) = z.arg := by
        rcases a.direction_eq with h | h <;> rw [h] <;> ring
      have hre := Complex.norm_mul_cos_arg z
      have him := Complex.norm_mul_sin_arg z
      rw [hz] at hre him
      rw [strandCurve, hd, htube]
      ext i
      fin_cases i
      · exact hre.symm
      · exact him.symm
      · exact h2.symm
      · simpa using h3

/-- The field of a parallel is the velocity of the segments across it. -/
theorem parallelField_of_curve {m : ℕ} {L : Knot.Link (𝓡 3) S3 m} (T : Knot.Tube L) (p w : ℂ)
    (i : Fin m) (t : ℝ) : T.parallelField p w i t = tangentMap 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s : ℝ => T i (t, p + s * w)) (⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
  have hc : HasDerivAt (fun s : ℝ => ((t, p + s * w) : ℝ × ℂ)) ((0 : ℝ), w) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    have h := ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const w).const_add p
    simpa using h
  have hm : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p) :=
    (T.contMDiff i).mdifferentiableAt (by simp)
  have e : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (t, p) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have hm' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  have h := tangentMap_of_curve hm' hc (by simp)
  refine Eq.trans ?_ h
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun e ((0 : ℝ), w)))

variable {c c' : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- The parallels of the great circle do not depend on the number of the component. -/
theorem mem_tangents_cable_tube_iff {v : TangentBundle (𝓡 3) S3} :
    v ∈ (cable (tube 0) c).tangents ↔ ∃ (z : ℂ) (d : ℝ),
      (∃ a : Strand c, a.point = z ∧ a.direction = d) ∧ ∃ t r : ℝ, 0 < r ∧
        v = ⟨tube 0 0 (d * t, z),
          r • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => tube 0 0 (d * t, z)) t (1 : ℝ)⟩ := by
  constructor
  · rintro ⟨a, t, r, hr, rfl⟩
    exact ⟨_, _, ⟨a, rfl, rfl⟩, t, r, hr, rfl⟩
  · rintro ⟨_, _, ⟨a, rfl, rfl⟩, t, r, hr, rfl⟩
    exact ⟨a, t, r, hr, rfl⟩

theorem mem_framing_cable_tube_iff {v : TangentBundle (𝓡 3) S3} :
    v ∈ (cable (tube 0) c).framing ↔ ∃ (z : ℂ) (d : ℝ),
      (∃ a : Strand c, a.point = z ∧ a.direction = d) ∧ ∃ t : ℝ,
        v = (tube 0).parallelField z Complex.I 0 t := by
  constructor
  · rintro ⟨a, t, rfl⟩
    exact ⟨_, _, ⟨a, rfl, rfl⟩, t, rfl⟩
  · rintro ⟨_, _, ⟨a, rfl, rfl⟩, t, rfl⟩
    exact ⟨a, t, rfl⟩

theorem mem_carrier_cable_tube_iff {y : S3} :
    y ∈ (cable (tube 0) c).carrier ↔ ∃ (z : ℂ) (d : ℝ),
      (∃ a : Strand c, a.point = z ∧ a.direction = d) ∧ ∃ t : ℝ, y = tube 0 0 (t, z) := by
  rw [mem_cable_carrier_iff]
  constructor
  · rintro ⟨a, t, rfl⟩
    exact ⟨_, _, ⟨a, rfl, rfl⟩, a.direction * t, rfl⟩
  · rintro ⟨_, _, ⟨a, rfl, rfl⟩, t, rfl⟩
    refine ⟨a, a.direction * t, ?_⟩
    have hd : a.direction * (a.direction * t) = t := by
      rcases a.direction_eq with h | h <;> rw [h] <;> ring
    rw [strandCurve, hd]
    rfl

variable {k : Type} [Field k] {A : Theory.{0} k 2}
  {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)}

/-- **A further strand outside the others** adds at most a line to the classes which all dots
kill. -/
theorem exists_dotKernel_le_span_of_outer (hA : A.HasUnlinkValues) (hx : A.IsDot x) (e : Strand c)
    (he : ∀ (z : ℂ) (d : ℝ), (∃ a : Strand c, a.point = z ∧ a.direction = d) ↔
      (e.point = z ∧ e.direction = d) ∨ ∃ a : Strand c', a.point = z ∧ a.direction = d)
    (ho : ∀ (a : Strand c') (l : ℝ), 0 < l → e.point.re = l * a.point.re → 1 < l)
    (h : ∃ w, A.dotKernel x (cable (tube 0) c') ≤ Submodule.span k {w}) :
    ∃ w, A.dotKernel x (cable (tube 0) c) ≤ Submodule.span k {w} := by
  have hpt : ∀ {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)} (a : Strand c), a.point = (a.point.re : ℂ) :=
    fun a => Complex.ext rfl (Shape.point_im _ a)
  have hp : e.point.re ≠ 0 := by
    obtain ⟨i, j | j⟩ := e <;> simp [Strand.point, (Strand.copyRadius_pos _).ne']
  set p : ℝ := e.point.re with hpdef
  set d : ℝ := e.direction with hddef
  have hd : d * d = 1 := by rcases e.direction_eq with h | h <;> rw [hddef, h] <;> ring
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧ ∀ (a : Strand c') (l : ℝ), 0 < l →
      p = l * a.point.re → R ≤ l := by
    have hev : ∀ᶠ R in 𝓝[>] (1 : ℝ), ∀ a : Strand c', 0 < p / a.point.re →
        R ≤ p / a.point.re := by
      refine Filter.eventually_all.2 fun a => ?_
      by_cases h : 0 < p / a.point.re
      · have ha : a.point.re ≠ 0 := fun h0 => by simp [h0] at h
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds
          (ho a _ h (div_mul_cancel₀ p ha).symm))] with R hR _ using hR.le
      · exact .of_forall fun _ h' => (h h').elim
    obtain ⟨R, hR1, hR⟩ := (eventually_mem_nhdsWithin.and hev).exists
    refine ⟨R, hR1, fun a l hl hpl => ?_⟩
    have ha : a.point.re ≠ 0 := fun h0 => hp (by rw [hpl, h0, mul_zero])
    have e : p / a.point.re = l := by rw [hpl, mul_div_cancel_right₀ _ ha]
    exact e ▸ hR a (by rwa [e])
  let V : Set Slice := {s | ‖s.1‖ < R}
  have hV : IsOpen V := isOpen_lt continuous_fst.norm continuous_const
  have hVd : ∀ w : ℂ, ‖w‖ ≤ 1 → ((w, 0) : Slice) ∈ V := fun w hw => hw.trans_lt hR1
  have hexp : ∀ (l t : ℝ), 0 < l → ‖(l * Complex.exp (t * Complex.I) : ℂ)‖ = l := fun l t hl => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hl.le]
  have hrest' : ∀ s ∈ V, parallelChart p s ∉ (cable (tube 0) c').carrier := fun s hs h => by
    obtain ⟨_, _, ⟨a, rfl, rfl⟩, t, h⟩ := mem_carrier_cable_tube_iff.1 h
    rw [hpt a] at h
    obtain ⟨l, hl, rfl, hpl⟩ := (parallelChart_eq_tube_iff hp).1 h
    have hs' : ‖(l * Complex.exp (t * Complex.I) : ℂ)‖ < R := hs
    rw [hexp l t hl] at hs'
    exact hs'.not_ge (hR a l hl hpl)
  refine StatementNotions.exists_dotKernel_le_span_of_disc hA hx
    (fun _ => ignoresFraming_cable hA c) (fun _ => ignoresFraming_cable hA c')
    (q := parallelChart p) (V := V) (σ := -d) hV (contMDiff_parallelChart hp).contMDiffOn
    (injective_parallelChart hp).injOn (fun s _ => injective_mfderiv_parallelChart hp s) hVd
    (by rw [neg_mul_neg, hd]) ?_ (fun q hq => ?_) (fun v hv => ⟨?_, ?_⟩) h
  · have hd0 : d ≠ 0 := e.direction_ne_zero
    have hnorm : ∀ w : ℂ, -d * (‖w‖ ^ 2 - 1) = 0 ↔ ‖w‖ = 1 := fun w => by
      rw [mul_eq_zero, or_iff_right (neg_ne_zero.2 hd0), sub_eq_zero,
        pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero]
    have hdf : ∀ w u : ℂ, fderiv ℝ (fun w : ℂ => -d * (‖w‖ ^ 2 - 1)) w u =
        -d * (2 * (w.re * u.re + w.im * u.im)) := fun w u => by
      have h := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const 1).const_mul (-d)
      rw [h.fderiv, ← SphereLink.fderiv_circle w u,
        ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.sub_const 1).fderiv]
      rfl
    have hcirc : ∀ t s : ℝ, parallelChart p (Complex.exp (t * Complex.I), s) =
        tube 0 0 (t, e.point + s * Complex.I) := fun t s => by
      rw [parallelChart_circle hp 0 t s, hpt e]
    refine SphereLink.isPlanarLevel_of_mem (fun s hs => ?_) (fun w _ hw => ?_) fun w _ hw => ?_
    · rw [hnorm]
      constructor
      · intro h
        obtain ⟨z, d', ha, t, h⟩ := mem_carrier_cable_tube_iff.1 h
        rcases (he z d').1 ha with ⟨rfl, rfl⟩ | ha
        · rw [hpt e] at h
          obtain ⟨l, hl, rfl, hpl⟩ := (parallelChart_eq_tube_iff hp).1 h
          obtain rfl : l = 1 := by
            have h1 : l * p = 1 * p := by rw [one_mul]; exact hpl.symm
            exact mul_right_cancel₀ hp h1
          exact ⟨rfl, hexp 1 t one_pos⟩
        · exact (hrest' s hs (mem_carrier_cable_tube_iff.2 ⟨z, d', ha, t, h⟩)).elim
      · rintro ⟨h2, h1⟩
        obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff _).1 h1
        refine mem_carrier_cable_tube_iff.2 ⟨_, _, ⟨e, rfl, rfl⟩, t, ?_⟩
        have hs : s = (Complex.exp (t * Complex.I), 0) := Prod.ext ht.symm h2
        rw [hs, hcirc, Complex.ofReal_zero, zero_mul, add_zero]
    · obtain ⟨φ, rfl⟩ := (Complex.norm_eq_one_iff _).1 ((hnorm w).1 hw)
      have h1 : (Complex.exp (φ * Complex.I)).re ^ 2 +
          (Complex.exp (φ * Complex.I)).im ^ 2 = 1 := by
        rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_sq_add_sin_sq]
      refine ⟨d • (Complex.exp (φ * Complex.I) * Complex.I), ?_, ?_, ?_⟩
      · rw [hdf]
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      · rw [hdf]
        simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im]
        nlinarith
      · have hφ : d * (d * φ) = φ := by rw [← mul_assoc, hd, one_mul]
        have hc : HasDerivAt (fun t : ℝ =>
            ((Complex.exp ((d * t : ℝ) * Complex.I), (0 : ℝ)) : Slice))
            (d • (Complex.exp (φ * Complex.I) * Complex.I), (0 : ℝ)) (d * φ) := by
          have h := (Knot.Tube.hasDerivAt_cexp_mul_I (d * (d * φ))).scomp (d * φ)
            ((hasDerivAt_id _).const_mul d)
          rw [hφ, mul_one] at h
          exact h.prodMk (hasDerivAt_const _ _)
        have hcomp : parallelChart p ∘ (fun t : ℝ =>
            ((Complex.exp ((d * t : ℝ) * Complex.I), (0 : ℝ)) : Slice)) =
            fun t => tube 0 0 (d * t, e.point) := funext fun t => by
          rw [comp_apply, hcirc, Complex.ofReal_zero, zero_mul, add_zero]
        rw [tangentMap_of_curve ((contMDiff_parallelChart hp).mdifferentiableAt (by simp)) hc
          (by rw [hφ]), hcomp]
        exact mem_tangents_cable_tube_iff.2 ⟨_, _, ⟨e, rfl, rfl⟩, d * φ, 1, one_pos,
          Bundle.TotalSpace.ext rfl (heq_of_eq (one_smul ℝ _).symm)⟩
    · obtain ⟨φ, rfl⟩ := (Complex.norm_eq_one_iff _).1 ((hnorm w).1 hw)
      refine mem_framing_cable_tube_iff.2 ⟨_, _, ⟨e, rfl, rfl⟩, φ, ?_⟩
      have hc : HasDerivAt (fun h : ℝ => ((Complex.exp (φ * Complex.I), h) : Slice))
          ((0 : ℂ), (1 : ℝ)) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      rw [tangentMap_of_curve ((contMDiff_parallelChart hp).mdifferentiableAt (by simp)) hc rfl,
        parallelField_of_curve]
      exact congrArg (fun f => tangentMap 𝓘(ℝ, ℝ) (𝓡 3) f _) (funext fun s => hcirc φ s)
  · rintro ⟨s, hs, rfl⟩
    exact hrest' s hs hq
  · rw [mem_tangents_cable_tube_iff, mem_tangents_cable_tube_iff]
    constructor
    · rintro ⟨z, d', ha, t, r, hr, rfl⟩
      rcases (he z d').1 ha with ⟨rfl, rfl⟩ | ha
      · exact (hv ⟨(Complex.exp ((d * t : ℝ) * Complex.I), 0), hVd _
          (by rw [Complex.norm_exp_ofReal_mul_I]), by
            rw [parallelChart_circle hp 0, Complex.ofReal_zero, zero_mul, add_zero, ← hpt e]⟩).elim
      · exact ⟨z, d', ha, t, r, hr, rfl⟩
    · rintro ⟨z, d', ha, h⟩
      exact ⟨z, d', (he z d').2 (.inr ha), h⟩
  · rw [mem_framing_cable_tube_iff, mem_framing_cable_tube_iff]
    constructor
    · rintro ⟨z, d', ha, t, rfl⟩
      rcases (he z d').1 ha with ⟨rfl, rfl⟩ | ha
      · exact (hv ⟨(Complex.exp ((t : ℝ) * Complex.I), 0), hVd _
          (by rw [Complex.norm_exp_ofReal_mul_I]), by
            rw [parallelChart_circle hp 0, Complex.ofReal_zero, zero_mul, add_zero, ← hpt e]
            rfl⟩).elim
      · exact ⟨z, d', ha, t, rfl⟩
    · rintro ⟨z, d', ha, h⟩
      exact ⟨z, d', (he z d').2 (.inr ha), h⟩

/-- **The classes which the dots on all strands kill** are the multiples of one class, on every
cable of the great circle. -/
theorem exists_dotKernel_le_span_cable (hA : A.HasUnlinkValues) (hx : A.IsDot x)
    (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    ∃ w, A.dotKernel x (cable (tube 0) c) ≤ Submodule.span k {w} := by
  obtain ⟨m, n, rfl⟩ : ∃ m n : ℕ, c = (fun _ => m, fun _ => n) :=
    ⟨c.1 0, c.2 0, Prod.ext (funext fun i => by rw [Subsingleton.elim i 0])
      (funext fun i => by rw [Subsingleton.elim i 0])⟩
  induction m with
  | zero =>
    induction n with
    | zero =>
      have hc : cable (tube 0) (fun _ => 0, fun _ => 0) = emptySphereLink :=
        (OrientedFramedLink.eq_empty_iff_carrier_eq_empty _).2 <|
          eq_empty_of_forall_notMem fun y hy => by
            obtain ⟨_, _, ⟨⟨_, j | j⟩, _⟩, _⟩ := mem_carrier_cable_tube_iff.1 hy <;>
              exact j.elim0
      rw [hc]
      refine ⟨A.unitClass, le_trans le_top fun v _ => ?_⟩
      clear * - hA
      induction v using DirectSum.induction_on with
      | zero => exact zero_mem _
      | of p y =>
        obtain ⟨c, hc⟩ := hA.unitSpans p y
        exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
      | add v w hv hw => exact add_mem hv hw
    | succ n ih =>
      refine exists_dotKernel_le_span_of_outer hA hx ⟨0, .inr (Fin.last n)⟩ (fun z d => ?_) ?_ ih
      · constructor
        · rintro ⟨⟨i, j | j⟩, rfl, rfl⟩
          · exact j.elim0
          · cases j using Fin.lastCases with
            | last => exact .inl ⟨rfl, rfl⟩
            | cast j => exact .inr ⟨⟨i, .inr j⟩, rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨⟨i, j | j⟩, rfl, rfl⟩)
          exacts [⟨_, rfl, rfl⟩, j.elim0, ⟨⟨i, .inr j.castSucc⟩, rfl, rfl⟩]
      · rintro ⟨i, j | j⟩ l hl h
        · exact j.elim0
        · have hj : copyRadius j < copyRadius n :=
            FoamCat.KirbyColour.copyRadius_strictMono j.is_lt
          have h' : copyRadius n = l * copyRadius j := by simpa [Strand.point] using h
          have := Strand.copyRadius_pos j
          by_contra hl1
          nlinarith
  | succ m ih =>
    refine exists_dotKernel_le_span_of_outer hA hx ⟨0, .inl (Fin.last m)⟩ (fun z d => ?_) ?_ ih
    · constructor
      · rintro ⟨⟨i, j | j⟩, rfl, rfl⟩
        · cases j using Fin.lastCases with
          | last => exact .inl ⟨rfl, rfl⟩
          | cast j => exact .inr ⟨⟨i, .inl j⟩, rfl, rfl⟩
        · exact .inr ⟨⟨i, .inr j⟩, rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨⟨i, j | j⟩, rfl, rfl⟩)
        exacts [⟨_, rfl, rfl⟩, ⟨⟨i, .inl j.castSucc⟩, rfl, rfl⟩, ⟨⟨i, .inr j⟩, rfl, rfl⟩]
    · rintro ⟨i, j | j⟩ l hl h
      · have hj : copyRadius j < copyRadius m := FoamCat.KirbyColour.copyRadius_strictMono j.is_lt
        have h' : copyRadius m = l * copyRadius j := by simpa [Strand.point] using h
        have := Strand.copyRadius_pos j
        by_contra hl1
        nlinarith
      · have h' : copyRadius m = -(l * copyRadius j) := by simpa [Strand.point] using h
        nlinarith [Strand.copyRadius_pos m, mul_pos hl (Strand.copyRadius_pos j)]

end FurtherNotions

end
