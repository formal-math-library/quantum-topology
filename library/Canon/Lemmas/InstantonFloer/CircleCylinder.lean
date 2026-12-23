/-
The cylinder over a circle of 3-space, and images of links and of slice charts of a surface.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cylinders over circles and their images

* `CircleCylinder.exists_chart`: at each point of `ℝ × C`, for the circle `C` of radius `r` in the
  plane `x₂ = 0`, a chart of `ℝ × ℝ³` in which the cylinder is a coordinate plane.
* `CircleCylinder.exists_chart_revolution`, `CircleCylinder.exists_chart_tip`: the same for
  surfaces of revolution, among them a disc capping a circle and a kinked cylinder.
* `CircleCylinder.exists_link_circle`: that circle is the image of a link.
* `CircleCylinder.exists_link_image`: the image of a link under a map that is an injective local
  diffeomorphism near it is the image of a link.
* `CircleCylinder.exists_chart_image`: such a map carries slice charts of a subset of `ℝ × M` to
  slice charts of its image.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace CircleCylinder

/-- The values of slice charts of surfaces: the plane of a surface and a normal plane. -/
abbrev Target : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- The circle of radius `r` around `0` in the plane `x₂ = 0`. -/
def circleSet (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = r ^ 2 ∧ x 2 = 0}

/-- A point of a circle of radius `r ≥ 0` has norm `r`. -/
theorem norm_of_mem_circleSet {r : ℝ} (hr : 0 ≤ r) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ circleSet r) : ‖x‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, hx.2]
  norm_num [hx.1, Real.sqrt_sq hr]

/-- The circle is compact. -/
theorem isCompact_circleSet (r : ℝ) : IsCompact (circleSet r) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) |r|).of_isClosed_subset ?_ ?_
  · exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro x hx
    have h : x ∈ circleSet |r| := ⟨by rw [sq_abs]; exact hx.1, hx.2⟩
    rw [mem_closedBall_zero_iff, norm_of_mem_circleSet (abs_nonneg r) h]

/-- A surface of revolution `x₀² + x₁² = R t`, `x₂ = 0` in `ℝ × ℝ³`. -/
def revolution (R : ℝ → ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  {q | q.2 0 ^ 2 + q.2 1 ^ 2 = R q.1 ∧ q.2 2 = 0}

/-- A map of `ℝ × ℝ³` to the values of charts is smooth for the product manifold structure when
it is smooth as a map of normed spaces. -/
theorem contMDiffOn_toTarget {f : ℝ × EuclideanSpace ℝ (Fin 3) → Target}
    {U : Set (ℝ × EuclideanSpace ℝ (Fin 3))} (hf : ContDiffOn ℝ ∞ f U) :
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, Target) ∞ f U := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, Target) ∞ f U := hf.contMDiffOn
  rw [show 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) = (𝓘(ℝ, ℝ)).prod (𝓡 3) from
    modelWithCornersSelf_prod, ← chartedSpaceSelf_prod (H := ℝ)
    (H' := EuclideanSpace ℝ (Fin 3))] at h
  exact h

/-- A map from the values of charts to `ℝ × ℝ³` is smooth for the product manifold structure when
it is smooth as a map of normed spaces. -/
theorem contMDiffOn_ofTarget {g : Target → ℝ × EuclideanSpace ℝ (Fin 3)} {T : Set Target}
    (hg : ContDiffOn ℝ ∞ g T) : ContMDiffOn 𝓘(ℝ, Target) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ g T := by
  have h : ContMDiffOn 𝓘(ℝ, Target) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞ g T := hg.contMDiffOn
  rw [show 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) = (𝓘(ℝ, ℝ)).prod (𝓡 3) from
    modelWithCornersSelf_prod, ← chartedSpaceSelf_prod (H := ℝ)
    (H' := EuclideanSpace ℝ (Fin 3))] at h
  exact h

/-- At a point off the axis a surface of revolution with continuous `R` is a coordinate plane of a
chart of `ℝ × ℝ³`, which is smooth with smooth inverse when `R` is smooth. -/
theorem exists_chart_revolution {R : ℝ → ℝ} (hR : Continuous R)
    {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hpR : 0 < R p.1) (hp : p ∈ revolution R) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin 3)) Target,
      p ∈ Φ.source ∧ (ContDiff ℝ ∞ R →
        ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, Target) ∞ Φ Φ.source ∧
        ContMDiffOn 𝓘(ℝ, Target) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ Φ.symm Φ.target) ∧
        ∀ q ∈ Φ.source, q ∈ revolution R ↔ (Φ q).2 = 0 := by
  set r : ℝ := Real.sqrt (R p.1) with hr'
  have hr : 0 < r := Real.sqrt_pos.2 hpR
  have hr2 : r ^ 2 = R p.1 := Real.sq_sqrt hpR.le
  set a₀ : ℝ := p.2 0 / r with ha₀
  set a₁ : ℝ := p.2 1 / r with ha₁
  have ha : a₀ ^ 2 + a₁ ^ 2 = 1 := by
    rw [ha₀, ha₁, div_pow, div_pow, ← add_div, hp.1, hr2, div_self hpR.ne']
  set f : ℝ × EuclideanSpace ℝ (Fin 3) → Target := fun q =>
    (!₂[q.1, a₀ * q.2 1 - a₁ * q.2 0], !₂[q.2 0 ^ 2 + q.2 1 ^ 2 - R q.1, q.2 2]) with hf
  set g : Target → ℝ × EuclideanSpace ℝ (Fin 3) := fun v =>
    (v.1 0, !₂[a₀ * Real.sqrt (v.2 0 + R (v.1 0) - v.1 1 ^ 2) - a₁ * v.1 1,
      a₁ * Real.sqrt (v.2 0 + R (v.1 0) - v.1 1 ^ 2) + a₀ * v.1 1, v.2 1]) with hg
  set T : Set Target := {v | 0 < v.2 0 + R (v.1 0) - v.1 1 ^ 2} with hT
  set U : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {q | 0 < a₀ * q.2 0 + a₁ * q.2 1} with hU
  have key : ∀ q : ℝ × EuclideanSpace ℝ (Fin 3),
      (f q).2 0 + R ((f q).1 0) - (f q).1 1 ^ 2 = (a₀ * q.2 0 + a₁ * q.2 1) ^ 2 := fun q => by
    simp [hf]
    linear_combination (- (q.2 0 ^ 2 + q.2 1 ^ 2)) * ha
  have hfc : Continuous f := by simp only [hf]; fun_prop
  have hgc : Continuous g := by simp only [hg]; fun_prop
  let Φ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin 3)) Target :=
    { toFun := f
      invFun := g
      source := U
      target := T
      map_source' := fun q hq => by
        show 0 < (f q).2 0 + R ((f q).1 0) - (f q).1 1 ^ 2
        rw [key]
        exact pow_pos hq 2
      map_target' := fun v hv => by
        show 0 < a₀ * (g v).2 0 + a₁ * (g v).2 1
        have hs : 0 < Real.sqrt (v.2 0 + R (v.1 0) - v.1 1 ^ 2) := Real.sqrt_pos.2 hv
        simp only [hg]
        simp
        nlinarith [ha]
      left_inv' := fun q hq => by
        have hs : Real.sqrt ((f q).2 0 + R ((f q).1 0) - (f q).1 1 ^ 2) =
            a₀ * q.2 0 + a₁ * q.2 1 := by
          rw [key, Real.sqrt_sq (le_of_lt hq)]
        simp only [hg, hs]
        refine Prod.ext (by simp [hf]) ?_
        ext i
        fin_cases i <;> simp [hf]
        · linear_combination (q.2 0) * ha
        · linear_combination (q.2 1) * ha
      right_inv' := fun v hv => by
        have hs := Real.sq_sqrt (le_of_lt hv : 0 ≤ v.2 0 + R (v.1 0) - v.1 1 ^ 2)
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [hf, hg]
        · linear_combination (v.1 1) * ha
        · linear_combination
            (Real.sqrt (v.2 0 + R (v.1 0) - v.1 1 ^ 2) ^ 2 + v.1 1 ^ 2) * ha + hs
      open_source := isOpen_lt continuous_const (by fun_prop)
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := hfc.continuousOn
      continuousOn_invFun := hgc.continuousOn }
  refine ⟨Φ, ?_, fun hRs => ⟨contMDiffOn_toTarget (f := f) ?_, contMDiffOn_ofTarget (g := g) ?_⟩,
    fun q hq => ?_⟩
  · show 0 < a₀ * p.2 0 + a₁ * p.2 1
    have h1 : a₀ * p.2 0 + a₁ * p.2 1 = r := by
      rw [ha₀, ha₁]
      field_simp
      linear_combination hp.1 - hr2
    rw [h1]
    exact hr
  · refine ContDiff.contDiffOn ?_
    refine ContDiff.prodMk ?_ ?_ <;> rw [contDiff_piLp] <;> intro i <;> fin_cases i <;>
      simp <;> fun_prop
  · show ContDiffOn ℝ ∞ g T
    have hs : ContDiffOn ℝ ∞ (fun v : Target => Real.sqrt (v.2 0 + R (v.1 0) - v.1 1 ^ 2)) T :=
      ContDiffOn.sqrt (ContDiff.contDiffOn (by fun_prop)) fun v hv => (ne_of_gt hv)
    refine ContDiffOn.prodMk (by fun_prop) ?_
    rw [contDiffOn_piLp]
    intro i
    fin_cases i <;> simp <;> fun_prop
  · show q ∈ revolution R ↔ (f q).2 = 0
    constructor
    · rintro ⟨h1, h2⟩
      ext i
      fin_cases i <;> simp [hf, h1, h2]
    · intro h
      have h0 := congrArg (fun v => v 0) h
      have h1 := congrArg (fun v => v 1) h
      simp [hf, sub_eq_zero] at h0 h1
      exact ⟨h0, h1⟩

/-- The part in the slab of a surface of revolution with bounded `R` is compact. -/
theorem isCompact_revolution {R : ℝ → ℝ} (hR : Continuous R) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, R t ≤ C) :
    IsCompact {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q ∈ revolution R} := by
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    (Real.sqrt C))).of_isClosed_subset ?_ ?_
  · exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))
  · rintro q ⟨ht, h1, h2⟩
    refine ⟨ht, mem_closedBall_zero_iff.2 ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.norm_eq_abs, sq_abs, h2]
    norm_num [h1, hC q.1 ht]

/-- Where `R` is constantly `r²`, a slice of a surface of revolution in the slab is the circle of
radius `r`. -/
theorem mem_slice_iff {R : ℝ → ℝ} {r t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hR : R t = r ^ 2)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (t, x) ∈ {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q ∈ revolution R} ↔ x ∈ circleSet r := by
  simp [revolution, circleSet, hR]
  exact fun _ _ => ht

/-- The square of the radius of a surface of revolution with a kink: it is `1` near both ends of
the slab and the square of `5/4 - |t - 1/2|` in the middle. -/
def tent (t : ℝ) : ℝ :=
  (5 / 4 - min |t - 1 / 2| (1 / 4)) ^ 2

/-- The kinked surface of revolution is a topological surface with the unit circle at both
ends. -/
theorem tent_spec :
    Continuous tent ∧ (∀ t, 1 ≤ tent t ∧ tent t ≤ 2) ∧
      ∀ t, (t < 1 / 4 ∨ 3 / 4 < t) → tent t = 1 ^ 2 := by
  refine ⟨by unfold tent; fun_prop, fun t => ?_, fun t ht => ?_⟩
  · have h0 : 0 ≤ min |t - 1 / 2| (1 / 4) := le_min (abs_nonneg _) (by norm_num)
    have h1 : min |t - 1 / 2| (1 / 4) ≤ 1 / 4 := min_le_right _ _
    constructor <;> · unfold tent; nlinarith
  · have h1 : (1 / 4 : ℝ) ≤ |t - 1 / 2| := le_abs.2 (ht.elim (fun h => Or.inr (by linarith))
      fun h => Or.inl (by linarith))
    rw [tent, min_eq_right h1]
    norm_num

/-- The square of the radius of a disc that caps the unit circle: it is `1` near the time `0`,
`1 - 2 t` from the time `1/4` on, and positive before the time `1/2`. -/
def cap (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (8 * t - 1) * (2 * t)

/-- The properties of the radius of the cap. -/
theorem cap_spec :
    ContDiff ℝ ∞ cap ∧ (∀ t, 0 ≤ t → cap t ≤ 1) ∧ (∀ t, t ≤ 1 / 8 → cap t = 1 ^ 2) ∧
      (∀ t, 1 / 4 ≤ t → cap t = 1 - 2 * t) ∧ ∀ t, 0 ≤ t → t < 1 / 2 → 0 < cap t := by
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht ht' => ?_⟩
  · exact contDiff_const.sub ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (by fun_prop))
  · exact sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _) (by linarith))
  · rw [cap, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · rw [cap, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  · have h1 := Real.smoothTransition.le_one (8 * t - 1)
    have h2 := Real.smoothTransition.nonneg (8 * t - 1)
    unfold cap
    nlinarith

/-- At the tip of the cap, and wherever `R t = 1 - 2 t` and `t > 1/4`, the surface of revolution is
the graph of a smooth function of the plane coordinates. -/
theorem exists_chart_tip {R : ℝ → ℝ} (hR : ∀ t, 1 / 4 ≤ t → R t = 1 - 2 * t)
    {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : 1 / 4 < p.1) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin 3)) Target,
      p ∈ Φ.source ∧ ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, Target) ∞ Φ Φ.source ∧
        ContMDiffOn 𝓘(ℝ, Target) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ Φ.symm Φ.target ∧
        ∀ q ∈ Φ.source, q ∈ revolution R ↔ (Φ q).2 = 0 := by
  set f : ℝ × EuclideanSpace ℝ (Fin 3) → Target := fun q =>
    (!₂[q.2 0, q.2 1], !₂[q.2 0 ^ 2 + q.2 1 ^ 2 + 2 * q.1 - 1, q.2 2]) with hf
  set g : Target → ℝ × EuclideanSpace ℝ (Fin 3) := fun v =>
    ((v.2 0 + 1 - v.1 0 ^ 2 - v.1 1 ^ 2) / 2, !₂[v.1 0, v.1 1, v.2 1]) with hg
  have hfs : ContDiff ℝ ∞ f := by
    refine ContDiff.prodMk ?_ ?_ <;> rw [contDiff_piLp] <;> intro i <;> fin_cases i <;>
      simp <;> fun_prop
  have hgs : ContDiff ℝ ∞ g := by
    refine ContDiff.prodMk (by fun_prop) ?_
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simp <;> fun_prop
  let Φ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin 3)) Target :=
    { toFun := f
      invFun := g
      source := {q | 1 / 4 < q.1}
      target := {v | 1 / 4 < (g v).1}
      map_source' := fun q hq => by
        show 1 / 4 < (g (f q)).1
        simp [hf, hg]
        simp at hq
        linarith
      map_target' := fun v hv => hv
      left_inv' := fun q _ => by
        refine Prod.ext (by simp [hf, hg]; ring) ?_
        ext i
        fin_cases i <;> simp [hf, hg]
      right_inv' := fun v _ => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [hf, hg]
        ring
      open_source := isOpen_lt continuous_const continuous_fst
      open_target := isOpen_lt continuous_const (continuous_fst.comp hgs.continuous)
      continuousOn_toFun := hfs.continuous.continuousOn
      continuousOn_invFun := hgs.continuous.continuousOn }
  refine ⟨Φ, hp, contMDiffOn_toTarget hfs.contDiffOn, contMDiffOn_ofTarget hgs.contDiffOn,
    fun q hq => ?_⟩
  show q ∈ revolution R ↔ (f q).2 = 0
  have hRq := hR q.1 (le_of_lt hq)
  constructor
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;> simp [hf, h2]
    linarith
  · intro h
    have h0 := congrArg (fun v => v 0) h
    have h1 := congrArg (fun v => v 1) h
    simp [hf] at h0 h1
    exact ⟨by linarith, h1⟩

/-- Around each of its points the cylinder over the circle of radius `r` is a coordinate plane. -/
theorem exists_chart {r : ℝ} (hr : 0 < r) {p : ℝ × EuclideanSpace ℝ (Fin 3)}
    (hp : p.2 ∈ circleSet r) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin 3)) Target,
      p ∈ Φ.source ∧ ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, Target) ∞ Φ Φ.source ∧
        ContMDiffOn 𝓘(ℝ, Target) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ Φ.symm Φ.target ∧
        ∀ q ∈ Φ.source, q.2 ∈ circleSet r ↔ (Φ q).2 = 0 := by
  obtain ⟨Φ, hpΦ, hΦ, hv⟩ := exists_chart_revolution (R := fun _ => r ^ 2) continuous_const
    (p := p) (pow_pos hr 2) hp
  exact ⟨Φ, hpΦ, (hΦ contDiff_const).1, (hΦ contDiff_const).2, hv⟩

/-- The circle of radius `r > 0` is the image of a knot. -/
theorem exists_link_circle {r : ℝ} (hr : 0 < r) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.carrier = circleSet r := by
  let L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun _ t => r • Knot.unknotCurve t
      contMDiff' := fun _ => (Knot.contDiff_unknotCurve.const_smul r).contMDiff
      periodic' := fun _ t => by simp [Knot.periodic_unknotCurve t]
      mfderiv_ne_zero' := fun _ t h => by
        have h1 : HasDerivAt (fun s => r • Knot.unknotCurve s)
            (r • deriv Knot.unknotCurve t) t :=
          (Knot.hasDerivAt_unknotCurve t).differentiableAt.hasDerivAt.const_smul r
        rw [mfderiv_eq_fderiv] at h
        have h2 := DFunLike.congr_fun h (1 : ℝ)
        have h3 : deriv (fun s => r • Knot.unknotCurve s) t = 0 := h2
        rw [h1.deriv] at h3
        exact Knot.deriv_unknotCurve_ne_zero t ((smul_eq_zero.1 h3).resolve_left hr.ne')
      injective' := fun i j s t h =>
        ⟨Subsingleton.elim i j, Knot.unknotCurve_injective (smul_right_injective _ hr.ne' h)⟩ }
  refine ⟨L, ?_⟩
  ext x
  simp only [Knot.Link.carrier, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨-, t, rfl⟩
    refine ⟨?_, ?_⟩
    · show (r • Knot.unknotCurve t) 0 ^ 2 + (r • Knot.unknotCurve t) 1 ^ 2 = r ^ 2
      simp [Knot.unknotCurve]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq t
    · show (r • Knot.unknotCurve t) 2 = 0
      simp [Knot.unknotCurve]
  · rintro ⟨h1, h2⟩
    have hn : ‖(⟨x 0, x 1⟩ : ℂ)‖ = r := by
      rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h1, Real.sqrt_sq hr.le]
    have hc := Complex.cos_arg (x := ⟨x 0, x 1⟩) fun h0 => by
      rw [h0, norm_zero] at hn
      exact hr.ne hn
    have hs := Complex.sin_arg (⟨x 0, x 1⟩ : ℂ)
    rw [hn] at hc hs
    refine ⟨0, Complex.arg ⟨x 0, x 1⟩, ?_⟩
    show r • Knot.unknotCurve _ = x
    ext i
    fin_cases i
    · simp [Knot.unknotCurve, hc]
      field_simp
    · simp [Knot.unknotCurve, hs]
      field_simp
    · simp [Knot.unknotCurve, h2]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] {f : M → N} {U : Set M}

/-- The image of a link under a map that is an injective local diffeomorphism on a set that
contains it is the image of a link. -/
theorem exists_link_image (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f U) (hinj : InjOn f U)
    {n : ℕ} (L : Knot.Link (𝓡 3) M n) (hL : L.carrier ⊆ U) :
    ∃ L' : Knot.Link (𝓡 3) N n, L'.carrier = f '' L.carrier := by
  have hmem : ∀ i t, L i t ∈ U := fun i t => hL (mem_iUnion.2 ⟨i, t, rfl⟩)
  refine ⟨{ toFun := fun i => f ∘ L i
            contMDiff' := fun i t => ((hf ⟨_, hmem i t⟩).contMDiffAt).comp t
              (L.contMDiff i t)
            periodic' := fun i t => congrArg f (L.periodic i t)
            mfderiv_ne_zero' := fun i t h => ?_
            injective' := fun i j s t h => L.injective (hinj (hmem i s) (hmem j t) h) }, ?_⟩
  · have hd := hf ⟨_, hmem i t⟩
    rw [mfderiv_comp t (hd.mdifferentiableAt (by simp))
      ((L.contMDiff i t).mdifferentiableAt (by simp))] at h
    refine L.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => ?_)
    refine (hd.mfderivToContinuousLinearEquiv (by simp)).injective ?_
    refine Eq.trans ?_ (hd.mfderivToContinuousLinearEquiv (by simp)).map_zero.symm
    exact DFunLike.congr_fun h v
  · simp only [Knot.Link.carrier, image_iUnion, ← range_comp]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A map that is an injective local diffeomorphism on the open set `U` carries slice charts of a
subset of `ℝ × U` to slice charts of its image. -/
theorem exists_chart_image (hU : IsOpen U) (hf : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ f U)
    (hinj : InjOn f U) {S : Set (ℝ × M)} (hS : ∀ p ∈ S, p.2 ∈ U) {p : ℝ × M} (hp : p ∈ S)
    (h : ∃ Φ : OpenPartialHomeomorph (ℝ × M) Target, p ∈ Φ.source ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, Target) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, Target) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ Φ.symm Φ.target ∧
      ∀ q ∈ Φ.source, q ∈ S ↔ (Φ q).2 = 0) :
    ∃ Φ : OpenPartialHomeomorph (ℝ × N) Target,
      Prod.map id f p ∈ Φ.source ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, Target) ∞ Φ Φ.source ∧
      ContMDiffOn 𝓘(ℝ, Target) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞ Φ.symm Φ.target ∧
      ∀ q ∈ Φ.source, q ∈ Prod.map id f '' S ↔ (Φ q).2 = 0 := by
  obtain ⟨Φ, hpΦ, hΦ, hΦs, hval⟩ := h
  obtain ⟨Ψ, hpΨ, heq⟩ := hf ⟨p.2, hS p hp⟩
  let Ψ₀ := Ψ.toOpenPartialHomeomorph.restrOpen U hU
  let Ψ₁ := ((OpenPartialHomeomorph.refl ℝ).prod Ψ₀).symm
  have hsrc : ∀ {q : ℝ × N}, q ∈ Ψ₁.source → q.2 ∈ Ψ.target ∧ Ψ.invFun q.2 ∈ U ∧
      Ψ.invFun q.2 ∈ Ψ.source ∧ f (Ψ.invFun q.2) = q.2 := by
    intro q hq
    have h1 : q.2 ∈ Ψ₀.target := hq.2
    have h2 : q.2 ∈ Ψ.target := h1.1
    have h3 := Ψ.map_target' h2
    exact ⟨h2, h1.2, h3, (heq h3).trans (Ψ.right_inv' h2)⟩
  refine ⟨Ψ₁.trans Φ, ?_, ?_, ?_, fun q hq => ?_⟩
  · have hfp : f p.2 = Ψ p.2 := heq hpΨ
    have h1 : p.2 ∈ Ψ₀.source := ⟨hpΨ, hS p hp⟩
    refine ⟨⟨trivial, ?_⟩, ?_⟩
    · rw [Prod.map_snd, hfp]
      exact Ψ₀.map_source h1
    · show ((p.1, Ψ₀.symm (f p.2)) : ℝ × M) ∈ Φ.source
      rw [hfp, show Ψ p.2 = Ψ₀ p.2 from rfl, Ψ₀.left_inv h1]
      exact hpΦ
  · refine hΦ.comp (f := fun q : ℝ × N => (q.1, Ψ.invFun q.2)) ?_ fun q hq => hq.2
    exact contMDiff_fst.contMDiffOn.prodMk (Ψ.contMDiffOn_invFun.comp contMDiff_snd.contMDiffOn
      fun q hq => (hsrc hq.1).1)
  · refine ContMDiffOn.comp (g := fun q : ℝ × M => (q.1, Ψ.toFun q.2))
      (t := univ ×ˢ Ψ.source) ?_ (hΦs.mono inter_subset_left) fun v hv => ?_
    · exact contMDiff_fst.contMDiffOn.prodMk (Ψ.contMDiffOn_toFun.comp contMDiff_snd.contMDiffOn
        fun q hq => hq.2)
    · exact ⟨trivial, hv.2.2.1⟩
  · obtain ⟨-, hU', hs, hfq⟩ := hsrc hq.1
    show q ∈ Prod.map id f '' S ↔ (Φ (q.1, Ψ.invFun q.2)).2 = 0
    rw [← hval (q.1, Ψ.invFun q.2) hq.2]
    constructor
    · rintro ⟨b, hb, rfl⟩
      have : Ψ.invFun (f b.2) = b.2 := hinj hU' (hS b hb) hfq
      show ((b.1, Ψ.invFun (f b.2)) : ℝ × M) ∈ S
      rw [this]
      exact hb
    · exact fun hb => ⟨_, hb, Prod.ext rfl hfq⟩

end CircleCylinder
