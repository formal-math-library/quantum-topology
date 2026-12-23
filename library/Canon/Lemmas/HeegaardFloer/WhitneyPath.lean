/-
Whitney disks as paths in a space of arcs, and their splicing.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk
import Canon.Lemmas.HeegaardFloer.ModelDisk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.CompactOpen

/-!
# Whitney disks as paths of arcs

The square of the pairs `(t, s)` maps onto the closed unit disk so that `t` is a height between
`-i` and `i` and `s` runs through the horizontal chord at that height from left to right; the two
edges `t = 0` and `t = 1` are collapsed to `-i` and `i`.  Read on the square, a Whitney disk from
`x` to `y` is a path, from the constant arc at `x` to the constant arc at `y`, in the space of
the arcs that start in `Tβ` and end in `Tα`, and a homotopy through Whitney disks is a homotopy
of such paths with fixed ends.  Composing paths splices disks.

## Main definitions and results

* `HeegaardFloer.ArcSpace Tα Tβ`: the arcs from `Tβ` to `Tα`, with the compact-open topology.
* `HeegaardFloer.WhitneyPath.toPath`, `HeegaardFloer.WhitneyPath.toDisk`: the two passages.
* `HeegaardFloer.WhitneyPath.classEquiv`: the classes of Whitney disks are the homotopy classes
  of paths of arcs.
* `HeegaardFloer.WhitneyPath.splice`: the disk made of two disks stacked at the real diameter.
-/

noncomputable section

open Set Metric

open scoped Real unitInterval

namespace HeegaardFloer

variable {X : Type*} [TopologicalSpace X]

/-- The space of the arcs in `X` that start in `Tβ` and end in `Tα`. -/
def ArcSpace (Tα Tβ : Set X) : Type _ := {f : C(I, X) // f 0 ∈ Tβ ∧ f 1 ∈ Tα}

/-- The arcs carry the topology of uniform convergence on compact sets. -/
instance (Tα Tβ : Set X) : TopologicalSpace (ArcSpace Tα Tβ) := by
  unfold ArcSpace; infer_instance

namespace WhitneyPath

/-! ### The square over the disk -/

/-- The complex number at height `sin (π (t - 1/2))` that divides its chord of the disk in the
ratio `s`. -/
def stripFun (p : I × I) : ℂ :=
  ⟨(2 * (p.2 : ℝ) - 1) * Real.cos (π * ((p.1 : ℝ) - 1 / 2)),
    Real.sin (π * ((p.1 : ℝ) - 1 / 2))⟩

/-- The height angle lies between `-π/2` and `π/2`. -/
theorem angle_mem (t : I) : π * ((t : ℝ) - 1 / 2) ∈ Icc (-(π / 2)) (π / 2) := by
  have h := t.2
  constructor <;> nlinarith [Real.pi_pos, h.1, h.2]

/-- The cosine of the height angle is not negative. -/
theorem cos_angle_nonneg (t : I) : 0 ≤ Real.cos (π * ((t : ℝ) - 1 / 2)) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (angle_mem t).1 (angle_mem t).2

/-- The square maps into the closed disk. -/
theorem stripFun_mem (p : I × I) : stripFun p ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_apply]
  have h1 := Real.sin_sq_add_cos_sq (π * ((p.1 : ℝ) - 1 / 2))
  have h2 := p.2.2
  simp only [stripFun]
  nlinarith [sq_nonneg (Real.cos (π * ((p.1 : ℝ) - 1 / 2))),
    mul_nonneg h2.1 (sub_nonneg.2 h2.2)]

/-- The map of the square onto the closed disk. -/
def strip : C(I × I, closedBall (0 : ℂ) 1) where
  toFun p := ⟨stripFun p, stripFun_mem p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have h : Continuous fun p : I × I =>
        Complex.equivRealProdCLM.symm ((2 * (p.2 : ℝ) - 1) * Real.cos (π * ((p.1 : ℝ) - 1 / 2)),
          Real.sin (π * ((p.1 : ℝ) - 1 / 2))) := by fun_prop
    exact h.congr fun p => by apply Complex.ext <;> simp [stripFun]

/-- The values of the map of the square. -/
theorem coe_strip (p : I × I) : (strip p : ℂ) =
    ⟨(2 * (p.2 : ℝ) - 1) * Real.cos (π * ((p.1 : ℝ) - 1 / 2)),
      Real.sin (π * ((p.1 : ℝ) - 1 / 2))⟩ := rfl

/-- The lower edge goes to `-i`. -/
theorem coe_strip_zero (s : I) : (strip (0, s) : ℂ) = -Complex.I := by
  have e : π * ((0 : ℝ) - 1 / 2) = -(π / 2) := by ring
  rw [coe_strip]
  apply Complex.ext <;> simp only [Icc.coe_zero, e] <;> simp

/-- The upper edge goes to `i`. -/
theorem coe_strip_one (s : I) : (strip (1, s) : ℂ) = Complex.I := by
  have e : π * ((1 : ℝ) - 1 / 2) = π / 2 := by ring
  rw [coe_strip]
  apply Complex.ext <;> simp only [Icc.coe_one, e] <;> simp

/-- The left edge lies on the circle. -/
theorem norm_strip_left (t : I) : ‖(strip (t, 0) : ℂ)‖ = 1 := by
  rw [coe_strip, Complex.norm_def, Complex.normSq_apply]
  simp only [Icc.coe_zero, mul_zero, zero_sub]
  rw [Real.sqrt_eq_one]
  nlinarith [Real.sin_sq_add_cos_sq (π * ((t : ℝ) - 1 / 2))]

/-- The right edge lies on the circle. -/
theorem norm_strip_right (t : I) : ‖(strip (t, 1) : ℂ)‖ = 1 := by
  rw [coe_strip, Complex.norm_def, Complex.normSq_apply]
  simp only [Icc.coe_one, mul_one]
  rw [Real.sqrt_eq_one]
  nlinarith [Real.sin_sq_add_cos_sq (π * ((t : ℝ) - 1 / 2))]

/-- The left edge has non-positive real part. -/
theorem re_strip_left (t : I) : (strip (t, 0) : ℂ).re ≤ 0 := by
  rw [coe_strip]
  have := cos_angle_nonneg t
  simp only [Icc.coe_zero, mul_zero, zero_sub]
  linarith

/-- The right edge has non-negative real part. -/
theorem re_strip_right (t : I) : 0 ≤ (strip (t, 1) : ℂ).re := by
  rw [coe_strip]
  have := cos_angle_nonneg t
  simp only [Icc.coe_one, mul_one]
  linarith

/-- The first coordinate is determined by the image. -/
theorem fst_eq_of_strip_eq {p p' : I × I} (h : strip p = strip p') : p.1 = p'.1 := by
  have h' := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).im) h
  simp only [coe_strip] at h'
  have := Real.injOn_sin (angle_mem p.1) (angle_mem p'.1) h'
  apply Subtype.ext
  have := mul_left_cancel₀ Real.pi_pos.ne' this
  linarith

/-- Away from the two collapsed edges the map of the square is injective. -/
theorem eq_of_strip_eq {p p' : I × I} (h : strip p = strip p') :
    p = p' ∨ (p.1 = 0 ∧ p'.1 = 0) ∨ (p.1 = 1 ∧ p'.1 = 1) := by
  have ht := fst_eq_of_strip_eq h
  by_cases h0 : p.1 = 0
  · exact Or.inr (Or.inl ⟨h0, ht ▸ h0⟩)
  by_cases h1 : p.1 = 1
  · exact Or.inr (Or.inr ⟨h1, ht ▸ h1⟩)
  left
  have hpos : 0 < Real.cos (π * ((p.1 : ℝ) - 1 / 2)) := by
    have a : (0 : ℝ) < p.1 := lt_of_le_of_ne p.1.2.1 fun e => h0 (Subtype.ext e.symm)
    have b : (p.1 : ℝ) < 1 := lt_of_le_of_ne p.1.2.2 fun e => h1 (Subtype.ext e)
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [Real.pi_pos]
  have h' := congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ).re) h
  simp only [coe_strip, ← ht] at h'
  have := mul_right_cancel₀ hpos.ne' h'
  exact Prod.ext ht (Subtype.ext (by linarith))

/-- Every point of the disk comes from the square. -/
theorem surjective_strip : Function.Surjective strip := by
  intro z
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im ≤ 1 := by
    have h := mem_closedBall_zero_iff.1 z.2
    rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply] at h
    exact h
  have hy : (z : ℂ).im ∈ Icc (-1 : ℝ) 1 := by constructor <;> nlinarith
  set θ := Real.arcsin (z : ℂ).im with hθ
  have hθm := Real.arcsin_mem_Icc (z : ℂ).im
  have ht : θ / π + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
    have a : -(1 / 2) ≤ θ / π := by rw [le_div_iff₀ Real.pi_pos]; linarith [hθm.1]
    have b : θ / π ≤ 1 / 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith [hθm.2]
    constructor <;> linarith
  have hang : π * (θ / π + 1 / 2 - 1 / 2) = θ := by
    field_simp
    ring
  have hsin : Real.sin θ = (z : ℂ).im := Real.sin_arcsin hy.1 hy.2
  have hc : 0 ≤ Real.cos θ := Real.cos_arcsin_nonneg _
  have hc2 : Real.cos θ * Real.cos θ = 1 - (z : ℂ).im * (z : ℂ).im := by
    have := Real.sin_sq_add_cos_sq θ
    rw [hsin] at this
    linarith
  have habs : |(z : ℂ).re| ≤ Real.cos θ := by
    rw [← abs_of_nonneg hc]
    exact sq_le_sq.1 (by rw [pow_two, pow_two]; linarith)
  have key : ∃ s : I, (2 * (s : ℝ) - 1) * Real.cos θ = (z : ℂ).re := by
    rcases hc.eq_or_lt with h0 | hpos
    · refine ⟨0, ?_⟩
      rw [← h0] at habs ⊢
      rw [abs_nonpos_iff.1 habs, mul_zero]
    · have hq : |(z : ℂ).re / Real.cos θ| ≤ 1 := by
        rwa [abs_div, abs_of_pos hpos, div_le_one hpos]
      refine ⟨⟨((z : ℂ).re / Real.cos θ + 1) / 2, ?_⟩, ?_⟩
      · constructor <;> linarith [abs_le.1 hq]
      · simp only
        field_simp
        ring
  obtain ⟨s, hs⟩ := key
  refine ⟨(⟨θ / π + 1 / 2, ht⟩, s), Subtype.ext ?_⟩
  rw [coe_strip]
  simp only [hang]
  exact Complex.ext hs hsin

/-- The disk is a quotient of the square. -/
theorem isQuotientMap_strip : Topology.IsQuotientMap strip :=
  strip.continuous.isClosedMap.isQuotientMap strip.continuous surjective_strip

/-- The product of the interval with the disk is a quotient of the cube. -/
theorem isQuotientMap_prodMap_strip :
    Topology.IsQuotientMap (Prod.map (id : I → I) strip) :=
  (continuous_id.prodMap strip.continuous).isClosedMap.isQuotientMap
    (continuous_id.prodMap strip.continuous)
    (Function.surjective_id.prodMap surjective_strip)

variable {Tα Tβ : Set X} {x y z : X}

/-- The constant arc at a point of both subsets. -/
def constArc (x : X) (hx : x ∈ Tα ∩ Tβ) : ArcSpace Tα Tβ :=
  ⟨ContinuousMap.const I x, hx.2, hx.1⟩

variable {hx : x ∈ Tα ∩ Tβ} {hy : y ∈ Tα ∩ Tβ} {hz : z ∈ Tα ∩ Tβ}

/-- A Whitney disk read on the square, as a path of arcs. -/
def toPath (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) :
    Path (constArc x hx) (constArc y hy) where
  toFun t := ⟨(u.1.comp strip).curry t,
    u.2.2.2.2 _ (norm_strip_left t) (re_strip_left t),
    u.2.2.2.1 _ (norm_strip_right t) (re_strip_right t)⟩
  continuous_toFun := Continuous.subtype_mk (u.1.comp strip).curry.continuous _
  source' := Subtype.ext (ContinuousMap.ext fun s => u.2.1 _ (coe_strip_zero s))
  target' := Subtype.ext (ContinuousMap.ext fun s => u.2.2.1 _ (coe_strip_one s))

/-- The values of the path of a disk. -/
theorem toPath_apply (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (t s : I) : (toPath (hx := hx) (hy := hy) u t).1 s = u.1 (strip (t, s)) := rfl

/-- A path of arcs, as a function on the square. -/
def squareMap (γ : Path (constArc x hx) (constArc y hy)) : C(I × I, X) :=
  (⟨fun t => (γ t).1, continuous_subtype_val.comp γ.continuous⟩ : C(I, C(I, X))).uncurry

/-- The function on the square is constant on the fibres over the disk. -/
theorem squareMap_eq_of_strip_eq (γ : Path (constArc x hx) (constArc y hy)) {p p' : I × I}
    (h : strip p = strip p') : squareMap γ p = squareMap γ p' := by
  rcases eq_of_strip_eq h with rfl | ⟨a, b⟩ | ⟨a, b⟩
  · rfl
  · change (γ p.1).1 p.2 = (γ p'.1).1 p'.2
    rw [a, b, γ.source]; rfl
  · change (γ p.1).1 p.2 = (γ p'.1).1 p'.2
    rw [a, b, γ.target]; rfl

/-- A preimage in the square of a point of the disk. -/
def lift (w : closedBall (0 : ℂ) 1) : I × I := Function.surjInv surjective_strip w

/-- The preimage maps to the point. -/
theorem strip_lift (w : closedBall (0 : ℂ) 1) : strip (lift w) = w :=
  Function.surjInv_eq surjective_strip w

/-- A path of arcs, as a map of the disk. -/
def toDiskMap (γ : Path (constArc x hx) (constArc y hy)) : C(closedBall (0 : ℂ) 1, X) where
  toFun w := squareMap γ (lift w)
  continuous_toFun := by
    refine isQuotientMap_strip.continuous_iff.2 ((squareMap γ).continuous.congr fun p => ?_)
    exact squareMap_eq_of_strip_eq γ (strip_lift (strip p)).symm

/-- The values of the disk of a path. -/
theorem toDiskMap_strip (γ : Path (constArc x hx) (constArc y hy)) (t s : I) :
    toDiskMap γ (strip (t, s)) = (γ t).1 s :=
  squareMap_eq_of_strip_eq γ (strip_lift (strip (t, s)))

/-- The map of a path of arcs is a Whitney disk. -/
theorem isWhitneyDisk_toDiskMap (γ : Path (constArc x hx) (constArc y hy)) :
    IsWhitneyDisk Tα Tβ x y (toDiskMap γ) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hn hr => ?_, fun w hn hr => ?_⟩
  · rw [show w = strip (0, 0) from Subtype.ext (hw.trans (coe_strip_zero 0).symm),
      toDiskMap_strip, γ.source]
    rfl
  · rw [show w = strip (1, 0) from Subtype.ext (hw.trans (coe_strip_one 0).symm),
      toDiskMap_strip, γ.target]
    rfl
  all_goals
    obtain ⟨⟨t, s⟩, rfl⟩ := surjective_strip w
    rw [toDiskMap_strip]
    rw [coe_strip] at hn hr
    simp only at hr
    have hc := cos_angle_nonneg t
    rcases hc.eq_or_lt with h0 | hpos
    · have : t = 0 ∨ t = 1 := by
        by_contra hne
        rw [not_or] at hne
        have a : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => hne.1 (Subtype.ext e.symm)
        have b : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => hne.2 (Subtype.ext e)
        refine (Real.cos_pos_of_mem_Ioo (x := π * ((t : ℝ) - 1 / 2)) ?_).ne h0
        constructor <;> nlinarith [Real.pi_pos]
      rcases this with rfl | rfl
      · rw [γ.source]
        first | exact hx.1 | exact hx.2
      · rw [γ.target]
        first | exact hy.1 | exact hy.2
    · rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply] at hn
      simp only at hn
      have h1 := Real.sin_sq_add_cos_sq (π * ((t : ℝ) - 1 / 2))
      have h2 : (4 * ((s : ℝ) * ((s : ℝ) - 1))) *
          Real.cos (π * ((t : ℝ) - 1 / 2)) ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by norm_num)) with h4 | h4
        · obtain rfl : s = 0 := Subtype.ext h4
          first
            | exact (γ t).2.1
            | exact absurd hr (not_le.2 (by simp only [Icc.coe_zero]; linarith))
        · obtain rfl : s = 1 := Subtype.ext (sub_eq_zero.1 h4)
          first
            | exact (γ t).2.2
            | exact absurd hr (not_le.2 (by simp only [Icc.coe_one]; linarith))
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h3) hpos.ne'

/-- A path of arcs, as a Whitney disk. -/
def toDisk (γ : Path (constArc x hx) (constArc y hy)) :
    {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u} :=
  ⟨toDiskMap γ, isWhitneyDisk_toDiskMap γ⟩

/-- The two passages are inverse on disks. -/
theorem toDisk_toPath (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}) :
    toDisk (toPath (hx := hx) (hy := hy) u) = u := by
  refine Subtype.ext (ContinuousMap.ext fun w => ?_)
  obtain ⟨⟨t, s⟩, rfl⟩ := surjective_strip w
  exact toDiskMap_strip _ t s

/-- The two passages are inverse on paths. -/
theorem toPath_toDisk (γ : Path (constArc x hx) (constArc y hy)) : toPath (toDisk γ) = γ :=
  Path.ext (funext fun t => Subtype.ext (ContinuousMap.ext fun s => toDiskMap_strip γ t s))

/-- Disks that are homotopic through Whitney disks give homotopic paths. -/
theorem homotopic_toPath {u v : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    (h : ContinuousMap.HomotopicWith u.1 v.1 (IsWhitneyDisk Tα Tβ x y)) :
    (toPath (hx := hx) (hy := hy) u).Homotopic (toPath v) := by
  obtain ⟨F⟩ := h
  let G : C((I × I) × I, X) :=
    ⟨fun p => F (p.1.1, strip (p.1.2, p.2)), by fun_prop⟩
  refine ⟨{ toFun := fun p => ⟨G.curry p, ?_, ?_⟩
            continuous_toFun := Continuous.subtype_mk G.curry.continuous _
            map_zero_left := fun t => Subtype.ext (ContinuousMap.ext fun s => F.apply_zero _)
            map_one_left := fun t => Subtype.ext (ContinuousMap.ext fun s => F.apply_one _)
            prop' := ?_ }⟩
  · exact (F.prop p.1).2.2.2 _ (norm_strip_left p.2) (re_strip_left p.2)
  · exact (F.prop p.1).2.2.1 _ (norm_strip_right p.2) (re_strip_right p.2)
  · rintro r t ht
    refine Subtype.ext (ContinuousMap.ext fun s => ?_)
    rcases ht with rfl | rfl
    · exact ((F.prop r).1 _ (coe_strip_zero s)).trans (u.2.1 _ (coe_strip_zero s)).symm
    · exact ((F.prop r).2.1 _ (coe_strip_one s)).trans (u.2.2.1 _ (coe_strip_one s)).symm

/-- Homotopic paths give disks that are homotopic through Whitney disks. -/
theorem homotopicWith_toDisk {γ γ' : Path (constArc x hx) (constArc y hy)} (h : γ.Homotopic γ') :
    ContinuousMap.HomotopicWith (toDisk γ).1 (toDisk γ').1 (IsWhitneyDisk Tα Tβ x y) := by
  obtain ⟨H⟩ := h
  have hc : Continuous fun p : I × closedBall (0 : ℂ) 1 => toDiskMap (H.eval p.1) p.2 := by
    refine isQuotientMap_prodMap_strip.continuous_iff.2 ?_
    have h0 : Continuous fun q : (I × I) × I => (H q.1).1 q.2 :=
      continuous_eval.comp (((continuous_subtype_val.comp H.continuous).comp continuous_fst).prodMk
        continuous_snd)
    refine (h0.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))).congr fun q => ?_
    exact (toDiskMap_strip (H.eval q.1) q.2.1 q.2.2).symm
  refine ⟨{ toFun := fun p => toDiskMap (H.eval p.1) p.2
            continuous_toFun := hc
            map_zero_left := fun w => ?_
            map_one_left := fun w => ?_
            prop' := fun r => isWhitneyDisk_toDiskMap (H.eval r) }⟩
  · simp only [Path.Homotopy.eval_zero]; rfl
  · simp only [Path.Homotopy.eval_one]; rfl

/-- The classes of Whitney disks from `x` to `y` are the homotopy classes of paths of arcs from
the constant arc at `x` to the constant arc at `y`. -/
def classEquiv (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    WhitneyClass Tα Tβ x y ≃ Path.Homotopic.Quotient (constArc x hx) (constArc y hy) where
  toFun := Quot.lift (fun u => Path.Homotopic.Quotient.mk (toPath u))
    fun _ _ h => Path.Homotopic.Quotient.eq.2 (homotopic_toPath h)
  invFun := _root_.Quotient.lift (fun γ => Quot.mk _ (toDisk γ))
    fun _ _ h => Quot.sound (homotopicWith_toDisk h)
  left_inv := by
    rintro ⟨u⟩
    exact congrArg (Quot.mk _) (toDisk_toPath u)
  right_inv := by
    rintro ⟨γ⟩
    exact congrArg Path.Homotopic.Quotient.mk (toPath_toDisk γ)

/-- The disk made of `u` below the real diameter and `v` above it. -/
def splice (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ) :
    {w : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x z w} :=
  toDisk ((toPath (hx := hx) (hy := hy) u).trans (toPath (hx := hy) (hy := hz) v))

/-- Below the real diameter the spliced disk is the first disk, run at double speed. -/
theorem splice_lower (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) (t s t' : I)
    (ht : (t' : ℝ) = 2 * (t : ℝ)) :
    (splice u v hx hy hz).1 (strip (t, s)) = u.1 (strip (t', s)) := by
  have h : (t : ℝ) ≤ 1 / 2 := by linarith [t'.2.2]
  refine (toDiskMap_strip _ t s).trans ?_
  rw [Path.trans_apply, dif_pos h]
  exact congrArg (fun r => u.1 (strip (r, s))) (Subtype.ext ht.symm)

/-- Above the real diameter the spliced disk is the second disk, run at double speed. -/
theorem splice_upper (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) (t s t' : I)
    (ht : (t' : ℝ) = 2 * (t : ℝ) - 1) :
    (splice u v hx hy hz).1 (strip (t, s)) = v.1 (strip (t', s)) := by
  refine (toDiskMap_strip _ t s).trans ?_
  rw [Path.trans_apply]
  split_ifs with h
  · have hh : (t : ℝ) = 1 / 2 := le_antisymm h (by linarith [t'.2.1])
    refine (u.2.2.1 _ ?_).trans (v.2.1 _ ?_).symm
    · rw [show (⟨2 * (t : ℝ), _⟩ : I) = 1 from Subtype.ext (by simp [hh]), coe_strip_one]
    · rw [show t' = 0 from Subtype.ext (by rw [ht, hh]; norm_num), coe_strip_zero]
  · exact congrArg (fun r => v.1 (strip (r, s))) (Subtype.ext ht.symm)

/-- On classes splicing is the composition of paths of arcs. -/
theorem classEquiv_splice (u : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u})
    (v : {v : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z v}) :
    classEquiv hx hz (Quot.mk _ (splice u v hx hy hz)) =
      Path.Homotopic.Quotient.trans (classEquiv hx hy (Quot.mk _ u))
        (classEquiv hy hz (Quot.mk _ v)) := by
  change Path.Homotopic.Quotient.mk (toPath (toDisk _)) = _
  rw [toPath_toDisk]
  rfl

end WhitneyPath

end HeegaardFloer
