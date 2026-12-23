/-
A gradient-like field on a slab beside a punctured half space.
-/
import Canon.EulerStructure.RelativeVectorField
import Canon.Lemmas.Topology.SphereDegree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# A slab beside a punctured half space

On the slab `|x₀| < 3/2` of `ℝ³` a field has a source at `-e₀`, a sink at `e₀` and the axis
between them as a trajectory; both zeros are linear in explicit charts.  Beside it, on the half
space `2 < x₀` without the point `4 e₀`, the field points away from that point.  A level function
increases along it and vanishes on the plane `x₀ = 0` of the slab and on the unit sphere about the
hole.  A field along which some function increases, with that sphere as a level between a smaller
side within and a larger one beyond, points out of the sphere, so its opposite is not homologous
to it.

## Main definitions

* `FurtherTheory.SlabHole.space`, `FurtherTheory.SlabHole.field`, `FurtherTheory.SlabHole.level`.
* `FurtherTheory.SlabHole.turnedField`: the field changed in the ball of radius `5/4`.

## Main results

* `FurtherTheory.SlabHole.exists_linearising_chart`: the linearising charts.
* `FurtherTheory.SlabHole.not_homologous_of_inner_neg`: an inward field is not homologous to an
  outward one.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter TopologicalSpace Metric

noncomputable section

namespace FurtherTheory.SlabHole

/-- The space `ℝ³`. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 3)

/-- The point removed from the half space. -/
def hole : V := EuclideanSpace.single 0 4

/-- The slab and the punctured half space. -/
def space : Opens V :=
  ⟨{x | -(3 / 2) < x 0 ∧ x 0 < 3 / 2} ∪ {x | 2 < x 0 ∧ x ≠ hole},
    IsOpen.union
      ((isOpen_lt continuous_const (by fun_prop : Continuous fun x : V => x 0)).inter
        (isOpen_lt (by fun_prop : Continuous fun x : V => x 0) continuous_const))
      ((isOpen_lt continuous_const (by fun_prop : Continuous fun x : V => x 0)).inter isOpen_ne)⟩

/-- A point of the space is in the slab or in the half space. -/
theorem mem_cases (q : space) :
    (q.1 0 < 2 ∧ -(3 / 2) < q.1 0 ∧ q.1 0 < 3 / 2) ∨ (¬ q.1 0 < 2 ∧ q.1 ≠ hole) := by
  rcases (q.2 : q.1 ∈ {x : V | -(3 / 2) < x 0 ∧ x 0 < 3 / 2} ∪ {x : V | 2 < x 0 ∧ x ≠ hole}) with
    h | h
  · exact Or.inl ⟨by linarith [h.2], h.1, h.2⟩
  · exact Or.inr ⟨by linarith [h.1], h.2⟩

/-- The side of a point is constant near it. -/
theorem eventually_side_iff (q : space) : ∀ᶠ x in 𝓝 q.1, (x 0 < 2 ↔ q.1 0 < 2) := by
  rcases mem_cases q with ⟨h, -⟩ | ⟨h, -⟩
  · filter_upwards [(isOpen_lt (by fun_prop : Continuous fun x : V => x 0) continuous_const
      ).mem_nhds h] with x hx
    exact iff_of_true hx h
  · have h2 : 2 < q.1 0 := by
      rcases (q.2 : q.1 ∈ {x : V | -(3 / 2) < x 0 ∧ x 0 < 3 / 2} ∪ {x : V | 2 < x 0 ∧ x ≠ hole})
        with h' | h'
      · exact absurd (show q.1 0 < 2 by linarith [h'.2]) h
      · exact h'.1
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun x : V => x 0)
      ).mem_nhds h2] with x hx
    exact iff_of_false (not_lt.2 (le_of_lt hx)) h

/-- The side is locally constant on the space. -/
theorem isLocallyConstant_side : IsLocallyConstant fun q : space => decide (q.1 0 < 2) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun q => by
    filter_upwards [(continuous_subtype_val.tendsto q).eventually (eventually_side_iff q)] with x hx
    exact decide_eq_decide.2 hx

/-! ### The field and the level -/

/-- The field on the slab. -/
def slabFun (x : V) : V := !₂[(1 - x 0 ^ 2) / 2, -(x 0 * x 1), -(x 0 * x 2)]

/-- The function increasing along the field on the slab. -/
def slabLevel (x : V) : ℝ := (x 0 - x 0 ^ 3 / 3) / (1 + x 1 ^ 2 + x 2 ^ 2)

/-- The field on both pieces. -/
def fieldFun (x : V) : V := if x 0 < 2 then slabFun x else x - hole

/-- The vector of `ℝ³` of a tangent vector of the space. -/
def vec {q : space} (X : TangentSpace (𝓡 3) q) : V := X

/-- The field. -/
def field (q : space) : TangentSpace (𝓡 3) q := fieldFun q.1

/-- The function increasing along the field on both pieces. -/
def levelFun (x : V) : ℝ := if x 0 < 2 then slabLevel x else ‖x - hole‖ ^ 2 - 1

/-- The level. -/
def level (q : space) : ℝ := levelFun q.1

/-- The part below the level zero. -/
def lowerPiece : Set space := {q | level q ≤ 0}

/-- The part above the level zero. -/
def upperPiece : Set space := {q | 0 ≤ level q}

/-- The origin, on the level zero of the slab. -/
def basepoint : space := ⟨0, Or.inl ⟨by norm_num, by norm_num⟩⟩

/-- The zero of the slab at `-s e₀`. -/
def critical (s : ℝ) (hs : s = 1 ∨ s = -1) : space :=
  ⟨EuclideanSpace.single 0 (-s), Or.inl (by rcases hs with rfl | rfl <;> norm_num)⟩

/-- The source. -/
def source : space := critical 1 (Or.inl rfl)

/-- The sink. -/
def sink : space := critical (-1) (Or.inr rfl)

/-- The level is negative at the source and positive at the sink. -/
theorem level_source_sink : level source < 0 ∧ 0 < level sink := by
  constructor <;>
    norm_num [level, levelFun, slabLevel, source, sink, critical, Fin.ext_iff]

/-- The field vanishes at the source and the sink only. -/
theorem field_eq_zero_iff (q : space) : field q = 0 ↔ q = source ∨ q = sink := by
  constructor
  · intro h
    have h' : fieldFun q.1 = 0 := h
    rcases mem_cases q with ⟨h2, -⟩ | ⟨h2, hne⟩
    · rw [fieldFun, if_pos h2] at h'
      have e0 := congrArg (fun v : V => v 0) h'
      have e1 := congrArg (fun v : V => v 1) h'
      have e2 := congrArg (fun v : V => v 2) h'
      simp [slabFun] at e0 e1 e2
      have hx : q.1 0 = 1 ∨ q.1 0 = -1 := by
        have : (q.1 0 - 1) * (q.1 0 + 1) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hx0 : q.1 0 ≠ 0 := by rcases hx with h | h <;> rw [h] <;> norm_num
      have hy := e1.resolve_left hx0
      have hz := e2.resolve_left hx0
      rcases hx with hx | hx
      · refine Or.inr (Subtype.ext ?_)
        ext i
        fin_cases i <;> simp [sink, critical, hx, hy, hz]
      · refine Or.inl (Subtype.ext ?_)
        ext i
        fin_cases i <;> simp [source, critical, hx, hy, hz]
    · rw [fieldFun, if_neg h2, sub_eq_zero] at h'
      exact absurd h' hne
  · rintro (rfl | rfl) <;> refine (?_ : fieldFun _ = (0 : V)) <;> ext i <;> fin_cases i <;>
      norm_num [fieldFun, slabFun, source, sink, critical, Fin.ext_iff]

/-- The inclusion has derivative the identity. -/
theorem hasMFDerivAt_val (q : space) :
    HasMFDerivAt (𝓡 3) (𝓡 3) (Subtype.val : space → V) q (ContinuousLinearMap.id ℝ V) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, mfld_simps]
  refine ((hasFDerivAt_id _).congr_of_eventuallyEq ?_).hasFDerivWithinAt
  filter_upwards [(chartAt V q).open_target.mem_nhds (mem_chart_target V q)] with x hx
  exact (chartAt V q).right_inv hx

/-- A field is continuous when its vector is. -/
theorem continuous_section {u : ∀ q : space, TangentSpace (𝓡 3) q}
    (h : Continuous fun q : space => (vec (u q))) :
    Continuous fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) space) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, h.continuousAt.congr ?_⟩
  filter_upwards [(chartAt V p).open_source.mem_nhds (mem_chart_source V p)] with q hqs
  have hb : q ∈ (trivializationAt V (TangentSpace (𝓡 3)) p).baseSet := hqs
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb,
    TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hqs]
  show _ = (show V from mfderiv (𝓡 3) (𝓡 3) (Subtype.val : space → V) q (u q))
  rw [(hasMFDerivAt_val q).mfderiv]
  rfl

/-- The vector of the slab is smooth. -/
theorem contDiff_slabFun : ContDiff ℝ ∞ slabFun := by
  refine contDiff_euclidean.2 fun i => ?_
  have h : ∀ j, ContDiff ℝ ∞ fun x : V => x j :=
    fun j => (EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff
  fin_cases i
  exacts [(contDiff_const.sub ((h 0).pow 2)).div_const _, ((h 0).mul (h 1)).neg,
    ((h 0).mul (h 2)).neg]

/-- The field is smooth. -/
theorem contMDiff_field :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, field q⟩ : TangentBundle (𝓡 3) space)) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  obtain ⟨G, hG, hGe⟩ : ∃ G : V → V, ContDiff ℝ ∞ G ∧ ∀ᶠ x in 𝓝 p.1, fieldFun x = G x := by
    rcases mem_cases p with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨slabFun, contDiff_slabFun, (eventually_side_iff p).mono fun x hx =>
        if_pos (hx.2 h)⟩
    · exact ⟨fun x => x - hole, contDiff_id.sub contDiff_const,
        (eventually_side_iff p).mono fun x hx => if_neg fun hx' => h (hx.1 hx')⟩
  have hc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun q : space => G q.1) p :=
    hG.contMDiff.comp contMDiff_subtype_val p
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_subtype_val.tendsto p).eventually hGe,
    (chartAt V p).open_source.mem_nhds (mem_chart_source V p)] with q hq hqs
  have hb : q ∈ (trivializationAt V (TangentSpace (𝓡 3)) p).baseSet := hqs
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hb,
    TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓡 3) hqs]
  show (show V from mfderiv (𝓡 3) (𝓡 3) (Subtype.val : space → V) q (field q)) = _
  rw [(hasMFDerivAt_val q).mfderiv]
  exact hq

/-- The slab function is smooth. -/
theorem contDiff_slabLevel : ContDiff ℝ ∞ slabLevel := by
  have h : ∀ j, ContDiff ℝ ∞ fun x : V => x j :=
    fun j => (EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff
  exact ((h 0).sub (((h 0).pow 3).div_const _)).div
    ((contDiff_const.add ((h 1).pow 2)).add ((h 2).pow 2)) fun x => by positivity

/-- Near a point the level is the function of one piece. -/
theorem exists_level_eventuallyEq (p : space) : ∃ G : V → ℝ, ContDiff ℝ ∞ G ∧
    (∀ᶠ x in 𝓝 p.1, levelFun x = G x) ∧
    ((p.1 0 < 2 ∧ G = slabLevel) ∨ (¬ p.1 0 < 2 ∧ G = fun x => ‖x - hole‖ ^ 2 - 1)) := by
  rcases mem_cases p with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨slabLevel, contDiff_slabLevel, (eventually_side_iff p).mono fun x hx => if_pos (hx.2 h),
      Or.inl ⟨h, rfl⟩⟩
  · exact ⟨_, ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const,
      (eventually_side_iff p).mono fun x hx => if_neg fun hx' => h (hx.1 hx'), Or.inr ⟨h, rfl⟩⟩

/-- The level is smooth. -/
theorem contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ level := fun p => by
  obtain ⟨G, hG, hGe, -⟩ := exists_level_eventuallyEq p
  exact (hG.contMDiff.comp contMDiff_subtype_val p).congr_of_eventuallyEq
    ((continuous_subtype_val.tendsto p).eventually hGe)

/-- The level increases along the field away from its zeros. -/
theorem level_increases (q : space) (hq : field q ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) level q (field q)) := by
  obtain ⟨G, hG, hGe, hcase⟩ := exists_level_eventuallyEq q
  have hd := (hG.differentiable (by simp) q.1).hasFDerivAt
  have he : level =ᶠ[𝓝 q] G ∘ Subtype.val :=
    (continuous_subtype_val.tendsto q).eventually hGe
  rw [((hd.hasMFDerivAt.comp q (hasMFDerivAt_val q)).congr_of_eventuallyEq he).mfderiv]
  show 0 < fderiv ℝ G q.1 (fieldFun q.1)
  have hl : HasDerivAt (fun t : ℝ => q.1 + t • fieldFun q.1) (fieldFun q.1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fieldFun q.1)).const_add q.1
  have hline : HasDerivAt (fun t : ℝ => G (q.1 + t • fieldFun q.1))
      (fderiv ℝ G q.1 (fieldFun q.1)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ hl
    simpa using hd
  rcases hcase with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  · obtain ⟨-, hlo, hhi⟩ := (mem_cases q).resolve_right fun h => h.1 h2
    set x := q.1 0
    set y := q.1 1
    set z := q.1 2
    have hv : fieldFun q.1 = slabFun q.1 := if_pos h2
    have hc : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b =>
      (hasDerivAt_mul_const b).const_add a
    have hx := hc x ((1 - x ^ 2) / 2)
    have hy := hc y (-(x * y))
    have hz := hc z (-(x * z))
    have hdir := (hx.sub ((hx.pow 3).div_const 3)).div
      (((hy.pow 2).const_add 1).add (hz.pow 2))
      (show 1 + (y + 0 * -(x * y)) ^ 2 + (z + 0 * -(x * z)) ^ 2 ≠ 0 by positivity)
    have heq : (fun t : ℝ => slabLevel (q.1 + t • fieldFun q.1)) =ᶠ[𝓝 0] fun t =>
        ((x + t * ((1 - x ^ 2) / 2)) - (x + t * ((1 - x ^ 2) / 2)) ^ 3 / 3) /
          (1 + (y + t * -(x * y)) ^ 2 + (z + t * -(x * z)) ^ 2) :=
      Eventually.of_forall fun t => by simp [slabLevel, hv, slabFun, x, y, z]
    rw [hline.unique (hdir.congr_of_eventuallyEq heq)]
    have hA : 0 < 1 + y ^ 2 + z ^ 2 := by positivity
    have hx3 : x ^ 2 < 3 := by nlinarith
    have h1 : 0 ≤ (1 - x ^ 2) ^ 2 * (1 + y ^ 2 + z ^ 2) := by positivity
    have h3 : 0 ≤ x ^ 2 * (3 - x ^ 2) * (y ^ 2 + z ^ 2) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
    have hne : ¬ ((1 - x ^ 2) ^ 2 * (1 + y ^ 2 + z ^ 2) = 0 ∧
        x ^ 2 * (3 - x ^ 2) * (y ^ 2 + z ^ 2) = 0) := by
      rintro ⟨e1, e2⟩
      have hx1 : 1 - x ^ 2 = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 e1).resolve_right hA.ne')
      have hyz : y ^ 2 + z ^ 2 = 0 := by
        refine (mul_eq_zero.1 e2).resolve_left ?_
        exact mul_ne_zero (by linarith) (by linarith)
      have hy0 : y = 0 := by nlinarith
      have hz0 : z = 0 := by nlinarith
      refine hq (show fieldFun q.1 = (0 : V) from ?_)
      rw [hv]
      ext i
      fin_cases i <;> simp [slabFun, x, y, z] at hy0 hz0 hx1 ⊢ <;> simp [*]
    simp only [zero_mul, add_zero, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat,
      Nat.reduceSub, pow_one]
    refine div_pos ?_ (by positivity)
    rcases h1.lt_or_eq with h | h
    · nlinarith
    · rcases h3.lt_or_eq with h' | h'
      · nlinarith
      · exact absurd ⟨h.symm, h'.symm⟩ hne
  · have hv : fieldFun q.1 = q.1 - hole := if_neg h2
    have hdir : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * ‖q.1 - hole‖ ^ 2 - 1)
        (2 * ‖q.1 - hole‖ ^ 2) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const (‖q.1 - hole‖ ^ 2)).sub_const
        1
      simpa using this
    have heq : (fun t : ℝ => ‖q.1 + t • fieldFun q.1 - hole‖ ^ 2 - 1) =ᶠ[𝓝 0] fun t =>
        (1 + t) ^ 2 * ‖q.1 - hole‖ ^ 2 - 1 :=
      Eventually.of_forall fun t => by
        show ‖q.1 + t • fieldFun q.1 - hole‖ ^ 2 - 1 = _
        rw [show q.1 + t • fieldFun q.1 - hole = (1 + t) • (q.1 - hole) by rw [hv]; module,
          norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hline.unique (hdir.congr_of_eventuallyEq heq)]
    have := norm_pos_iff.2 (sub_ne_zero.2 ((mem_cases q).resolve_left fun h => h2 h.1).2)
    positivity

/-! ### The linearising charts -/

/-- The coordinates in which the field is linear about `-s e₀`. -/
def linearise (s : ℝ) (x : V) : V :=
  !₂[(1 + s * x 0) / (1 - s * x 0), x 1 / (1 - s * x 0) ^ 2, x 2 / (1 - s * x 0) ^ 2]

/-- The point with given linearising coordinates. -/
def unlinearise (s : ℝ) (u : V) : V :=
  !₂[s * ((u 0 - 1) / (u 0 + 1)), u 1 * (2 / (u 0 + 1)) ^ 2, u 2 * (2 / (u 0 + 1)) ^ 2]

/-- The coordinates and the points correspond. -/
theorem linearise_inverse {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (∀ x : V, -(3 / 2) < s * x 0 → s * x 0 < 1 →
      -(1 / 5) < linearise s x 0 ∧ unlinearise s (linearise s x) = x) ∧
    ∀ u : V, -(1 / 5) < u 0 →
      (-(3 / 2) < s * unlinearise s u 0 ∧ s * unlinearise s u 0 < 1) ∧
        linearise s (unlinearise s u) = u := by
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  constructor
  · intro x hl hu
    have hd : 0 < 1 - s * x 0 := by linarith
    have h0 : linearise s x 0 = (1 + s * x 0) / (1 - s * x 0) := by simp [linearise]
    refine ⟨by rw [h0, lt_div_iff₀ hd]; linarith, ?_⟩
    have e : (1 + s * x 0) / (1 - s * x 0) + 1 = 2 / (1 - s * x 0) := by field_simp; ring
    have e' : (1 + s * x 0) / (1 - s * x 0) - 1 = 2 * (s * x 0) / (1 - s * x 0) := by
      field_simp; ring
    ext i
    fin_cases i
    · show s * ((linearise s x 0 - 1) / (linearise s x 0 + 1)) = x 0
      rw [h0, e, e', div_div_div_cancel_right₀ hd.ne', mul_div_cancel_left₀ _ two_ne_zero,
        ← mul_assoc, hss, one_mul]
    all_goals
      simp [unlinearise, linearise]
      rw [e]
      field_simp
  · intro u hu
    have hd : 0 < u 0 + 1 := by linarith
    have h0 : s * unlinearise s u 0 = (u 0 - 1) / (u 0 + 1) := by
      simp only [unlinearise]
      simp [← mul_assoc, hss]
    have e : 1 - (u 0 - 1) / (u 0 + 1) = 2 / (u 0 + 1) := by field_simp; ring
    have e' : 1 + (u 0 - 1) / (u 0 + 1) = 2 * u 0 / (u 0 + 1) := by field_simp; ring
    refine ⟨⟨by rw [h0, lt_div_iff₀ hd]; linarith, by rw [h0, div_lt_one hd]; linarith⟩, ?_⟩
    ext i
    fin_cases i
    · show (1 + s * unlinearise s u 0) / (1 - s * unlinearise s u 0) = u 0
      rw [h0, e, e', div_div_div_cancel_right₀ hd.ne', mul_div_cancel_left₀ _ two_ne_zero]
    · show u 1 * (2 / (u 0 + 1)) ^ 2 / (1 - s * unlinearise s u 0) ^ 2 = u 1
      rw [h0, e]
      field_simp
    · show u 2 * (2 / (u 0 + 1)) ^ 2 / (1 - s * unlinearise s u 0) ^ 2 = u 2
      rw [h0, e]
      field_simp

/-- About the zero at `-s e₀` the field is `s` times the identity in the linearising chart. -/
theorem exists_linearising_chart (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ space, critical s hs ∈ e.source ∧
      e (critical s hs) = 0 ∧
      ∀ q ∈ e.source, (show V from mfderiv (𝓡 3) (𝓡 3) e q (field q)) = s • e q := by
  classical
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hf, hb⟩ := linearise_inverse hs
  set S : Set space := {q | q.1 0 < 2 ∧ s * q.1 0 < 1}
  have hSmem : ∀ q ∈ S, -(3 / 2) < s * q.1 0 := fun q hq => by
    obtain ⟨-, hlo, hhi⟩ := (mem_cases q).resolve_right fun h => h.1 hq.1
    rcases hs with rfl | rfl <;> linarith
  have hT : ∀ u : V, -(1 / 5) < u 0 → unlinearise s u ∈ space ∧ unlinearise s u 0 < 2 := by
    intro u hu
    obtain ⟨⟨hl, hh⟩, -⟩ := hb u hu
    have : -(3 / 2) < unlinearise s u 0 ∧ unlinearise s u 0 < 3 / 2 := by
      rcases hs with rfl | rfl <;> constructor <;> linarith
    exact ⟨Or.inl this, by linarith [this.2]⟩
  have hproj : ∀ j, ContDiff ℝ ∞ fun x : V => x j :=
    fun j => (EuclideanSpace.proj j : V →L[ℝ] ℝ).contDiff
  have hlin : ∀ x : V, s * x 0 < 1 → ContDiffAt ℝ ∞ (linearise s) x := by
    intro x hx
    have hd : ContDiff ℝ ∞ fun x : V => 1 - s * x 0 :=
      contDiff_const.sub (contDiff_const.mul (hproj 0))
    refine contDiffAt_euclidean.2 fun i => ?_
    have h0 : 1 - s * x 0 ≠ 0 := by linarith
    fin_cases i
    exacts [((contDiff_const.add (contDiff_const.mul (hproj 0))).contDiffAt).div hd.contDiffAt h0,
      (hproj 1).contDiffAt.div (hd.contDiffAt.pow 2) (pow_ne_zero 2 h0),
      (hproj 2).contDiffAt.div (hd.contDiffAt.pow 2) (pow_ne_zero 2 h0)]
  have hun : ∀ u : V, -(1 / 5) < u 0 → ContDiffAt ℝ ∞ (unlinearise s) u := by
    intro u hu
    have hd : ContDiff ℝ ∞ fun u : V => u 0 + 1 := (hproj 0).add contDiff_const
    refine contDiffAt_euclidean.2 fun i => ?_
    have h0 : u 0 + 1 ≠ 0 := by linarith
    fin_cases i
    exacts [contDiffAt_const.mul (((hproj 0).sub contDiff_const).contDiffAt.div hd.contDiffAt h0),
      (hproj 1).contDiffAt.mul ((contDiffAt_const.div hd.contDiffAt h0).pow 2),
      (hproj 2).contDiffAt.mul ((contDiffAt_const.div hd.contDiffAt h0).pow 2)]
  let inv : V → space := fun u =>
    if h : -(1 / 5) < u 0 then ⟨unlinearise s u, (hT u h).1⟩ else basepoint
  let e : OpenPartialHomeomorph space V :=
    { toFun := fun q => linearise s q.1
      invFun := inv
      source := S
      target := {u | -(1 / 5) < u 0}
      map_source' := fun q hq => (hf q.1 (hSmem q hq) hq.2).1
      map_target' := fun u hu => by
        have hu' : -(1 / 5) < u 0 := hu
        simp only [inv, dif_pos hu']
        exact ⟨(hT u hu').2, (hb u hu').1.2⟩
      left_inv' := fun q hq => by
        simp only [inv, dif_pos (hf q.1 (hSmem q hq) hq.2).1]
        exact Subtype.ext (hf q.1 (hSmem q hq) hq.2).2
      right_inv' := fun u hu => by
        have hu' : -(1 / 5) < u 0 := hu
        simp only [inv, dif_pos hu']
        exact (hb u hu').2
      open_source := (isOpen_lt (by fun_prop : Continuous fun q : space => q.1 0)
        continuous_const).inter
          (isOpen_lt (by fun_prop : Continuous fun q : space => s * q.1 0) continuous_const)
      open_target := isOpen_lt continuous_const (by fun_prop)
      continuousOn_toFun := fun q hq =>
        ((hlin q.1 hq.2).continuousAt.comp continuous_subtype_val.continuousAt).continuousWithinAt
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict,
          Topology.IsEmbedding.subtypeVal.continuous_iff]
        refine (continuous_iff_continuousAt.2 fun u => ?_ :
          Continuous fun u : ({u | -(1 / 5) < u 0} : Set V) => unlinearise s u.1).congr fun u => ?_
        · exact (hun u.1 u.2).continuousAt.comp continuous_subtype_val.continuousAt
        · show unlinearise s u.1 = ((inv u.1 : space) : V)
          simp only [inv, dif_pos (show -(1 / 5) < u.1 0 from u.2)] }
  have hcrit : critical s hs ∈ S := by
    rcases hs with rfl | rfl <;> norm_num [S, critical]
  refine ⟨e, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (fun q hq => ?_)
    (fun u hu => ?_), hcrit, ?_, fun q hq => ?_⟩
  · exact ((hlin q.1 hq.2).contMDiffAt.comp q contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt
  · have hu' : -(1 / 5) < u 0 := hu
    rw [contMDiffWithinAt_iff_target]
    refine ⟨(e.continuousAt_symm hu).continuousWithinAt, ?_⟩
    refine (hun u hu').contMDiffAt.contMDiffWithinAt.congr (fun y hy => ?_) ?_
    · have hy' : -(1 / 5) < y 0 := hy
      show ((inv y : space) : V) = _
      simp only [inv, dif_pos hy']
    · show ((inv u : space) : V) = _
      simp only [inv, dif_pos hu']
  · show linearise s (critical s hs).1 = 0
    ext i
    fin_cases i <;> simp [linearise, critical, hss]
  · have hq2 : s * q.1 0 < 1 := hq.2
    have hd0 : 1 - s * q.1 0 ≠ 0 := by linarith
    have hd := ((hlin q.1 hq2).differentiableAt (by simp)).hasFDerivAt
    show (show V from mfderiv (𝓡 3) (𝓡 3) (linearise s ∘ (Subtype.val : space → V)) q (field q)) =
      s • linearise s q.1
    rw [(hd.hasMFDerivAt.comp q (hasMFDerivAt_val q)).mfderiv]
    show fderiv ℝ (linearise s) q.1 (fieldFun q.1) = s • linearise s q.1
    rw [show fieldFun q.1 = slabFun q.1 from if_pos hq.1]
    set x := q.1 0
    have hl : HasDerivAt (fun t : ℝ => q.1 + t • slabFun q.1) (slabFun q.1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (slabFun q.1)).const_add q.1
    have hline := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (l := linearise s) (by simpa using hd) hl
    have hcoord := fun i : Fin 3 =>
      (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    have hsx : HasDerivAt (fun t : ℝ => s * (x + t * ((1 - x ^ 2) / 2)))
        (s * ((1 - x ^ 2) / 2)) 0 :=
      ((hasDerivAt_mul_const _).const_add x).const_mul s
    have hden := hsx.const_sub 1
    have hd1 : 1 - s * (x + 0 * ((1 - x ^ 2) / 2)) ≠ 0 := by simpa using hd0
    ext i
    fin_cases i
    · have h := (hsx.const_add 1).div hden hd1
      refine ((hcoord 0).unique
        (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))).trans ?_
      · simp [linearise, slabFun, x]
      · simp [linearise, x]
        have hd2 : 1 - s * q.1 0 ≠ 0 := hd0
        have hd3 : 1 - q.1 0 * s ≠ 0 := mul_comm s (q.1 0) ▸ hd2
        field_simp
        rcases hs with rfl | rfl <;> ring
    · have h := (((hasDerivAt_mul_const (-(x * q.1 1))).const_add (q.1 1))).div (hden.pow 2)
        (pow_ne_zero 2 hd1)
      refine ((hcoord 1).unique
        (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))).trans ?_
      · simp [linearise, slabFun, x]
      · simp [linearise, x]
        have hd2 : 1 - s * q.1 0 ≠ 0 := hd0
        have hd3 : 1 - q.1 0 * s ≠ 0 := mul_comm s (q.1 0) ▸ hd2
        field_simp
        rcases hs with rfl | rfl <;> ring
    · have h := (((hasDerivAt_mul_const (-(x * q.1 2))).const_add (q.1 2))).div (hden.pow 2)
        (pow_ne_zero 2 hd1)
      refine ((hcoord 2).unique
        (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))).trans ?_
      · simp [linearise, slabFun, x]
      · simp [linearise, x]
        have hd2 : 1 - s * q.1 0 ≠ 0 := hd0
        have hd3 : 1 - q.1 0 * s ≠ 0 := mul_comm s (q.1 0) ▸ hd2
        field_simp
        rcases hs with rfl | rfl <;> ring

/-! ### The trajectory and the ball -/

/-- The point of the axis at time `t`. -/
def axisPoint (t : ℝ) : V := EuclideanSpace.single 0 ((Real.exp t - 1) / (Real.exp t + 1))

/-- The axis stays between the zeros. -/
theorem abs_axis_lt (t : ℝ) : |(Real.exp t - 1) / (Real.exp t + 1)| < 1 := by
  have := Real.exp_pos t
  rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_one (by linarith)]
  constructor <;> linarith

/-- The trajectory through the origin. -/
def axisCurve (t : ℝ) : space :=
  ⟨axisPoint t, Or.inl (by
    have h := abs_lt.1 (abs_axis_lt t)
    simp [axisPoint]
    constructor <;> linarith)⟩

/-- The trajectory is at the origin at time zero. -/
theorem axisCurve_zero : axisCurve 0 = basepoint :=
  Subtype.ext (by simp [axisCurve, axisPoint, basepoint])

/-- It is a trajectory. -/
theorem isMIntegralCurve_axisCurve : IsMIntegralCurve axisCurve field := fun t => by
  have he := Real.exp_pos t
  have hd : HasDerivAt (fun t => (Real.exp t - 1) / (Real.exp t + 1))
      (2 * Real.exp t / (Real.exp t + 1) ^ 2) t := by
    refine (((Real.hasDerivAt_exp t).sub_const 1).div ((Real.hasDerivAt_exp t).add_const 1)
      (by linarith)).congr_deriv ?_
    ring
  have hs : HasDerivAt axisPoint (slabFun (axisPoint t)) t := by
    have e : axisPoint = fun t =>
        ((Real.exp t - 1) / (Real.exp t + 1)) • EuclideanSpace.single 0 (1 : ℝ) := by
      funext t
      ext i
      fin_cases i <;> simp [axisPoint]
    rw [e]
    refine (hd.smul_const _).congr_deriv ?_
    ext i
    fin_cases i <;> simp [slabFun]
    field_simp
    ring
  have hf : fieldFun (axisPoint t) = slabFun (axisPoint t) := by
    have h := abs_lt.1 (abs_axis_lt t)
    refine if_pos ?_
    simp [axisPoint]
    linarith
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ axisPoint := by
    refine ContDiff.contMDiff ?_
    have e : axisPoint = fun t =>
        ((Real.exp t - 1) / (Real.exp t + 1)) • EuclideanSpace.single 0 (1 : ℝ) := by
      funext t
      ext i
      fin_cases i <;> simp [axisPoint]
    rw [e]
    exact ((Real.contDiff_exp.sub contDiff_const).div (Real.contDiff_exp.add contDiff_const)
      fun t => by positivity).smul contDiff_const
  have hd' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) axisCurve t :=
    (show ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ axisCurve t from contMDiffAt_iff_target.2
      ⟨(hc.continuous.subtype_mk _).continuousAt,
        hc.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)⟩).mdifferentiableAt
      (by simp)
  refine hd'.hasMFDerivAt.congr_mfderiv ?_
  have h1 := ((hasMFDerivAt_val (axisCurve t)).comp t hd'.hasMFDerivAt).mfderiv
  rw [show (Subtype.val : space → V) ∘ axisCurve = axisPoint from rfl,
    hs.hasFDerivAt.hasMFDerivAt.mfderiv] at h1
  refine ContinuousLinearMap.ext_ring ?_
  have h2 : slabFun (axisPoint t) =
      vec (show TangentSpace (𝓡 3) (axisCurve t) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) axisCurve t (1 : ℝ)) := by
    have h3 := congrArg (fun A => A (1 : ℝ)) h1
    exact (one_smul ℝ _).symm.trans h3
  have h4 : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (fieldFun (axisPoint t))) 1 =
      slabFun (axisPoint t) := by simp [hf]
  exact h2.symm.trans h4.symm

/-- The closed ball of radius `5/4` about the origin. -/
def ball₀ : Set space := {q | ‖q.1‖ ≤ 5 / 4}

/-- Its points are in the slab. -/
theorem closedBall_subset : closedBall (0 : V) (5 / 4) ⊆ (space : Set V) := fun x hx => by
  have h := (PiLp.norm_apply_le x 0).trans (mem_closedBall_zero_iff.1 hx)
  rw [Real.norm_eq_abs, abs_le] at h
  exact Or.inl ⟨by linarith, by linarith⟩

/-- The ball is closed in a chart. -/
theorem exists_chart_ball₀ : ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ space,
    closedBall (0 : V) (5 / 4) ⊆ e.target ∧ ball₀ = e.symm '' closedBall (0 : V) (5 / 4) := by
  have hne : Nonempty space := ⟨basepoint⟩
  set e := space.openPartialHomeomorphSubtypeCoe hne
  have ht : e.target = (space : Set V) := by simp [e]
  have hz : ∀ y ∈ e.target, ((e.symm y : space) : V) = y := fun y hy => e.right_inv hy
  refine ⟨e, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_,
    ht ▸ closedBall_subset, ?_⟩
  · exact contMDiff_subtype_val.contMDiffOn.congr fun q _ => rfl
  · intro u hu
    rw [contMDiffWithinAt_iff_target]
    exact ⟨(e.continuousAt_symm hu).continuousWithinAt,
      contMDiff_id.contMDiffAt.contMDiffWithinAt.congr hz (hz u hu)⟩
  · ext q
    constructor
    · exact fun hq => ⟨q.1, mem_closedBall_zero_iff.2 hq, e.left_inv (by simp [e])⟩
    · rintro ⟨y, hy, rfl⟩
      show ‖((e.symm y : space) : V)‖ ≤ 5 / 4
      rw [hz y (ht ▸ closedBall_subset hy)]
      exact mem_closedBall_zero_iff.1 hy

/-- The trajectory lies inside the ball. -/
theorem closure_axisCurve_subset : closure (range axisCurve) ⊆ interior ball₀ := by
  have hn : Continuous fun q : space => ‖q.1‖ := continuous_norm.comp continuous_subtype_val
  have h : closure (range axisCurve) ⊆ {q : space | ‖q.1‖ ≤ 1} := by
    refine closure_minimal ?_ (isClosed_le hn continuous_const)
    rintro _ ⟨t, rfl⟩
    show ‖axisPoint t‖ ≤ 1
    rw [axisPoint, PiLp.norm_single, Real.norm_eq_abs]
    exact (abs_axis_lt t).le
  have h2 : {q : space | ‖q.1‖ < 5 / 4} ⊆ interior ball₀ :=
    interior_maximal (fun q (hq : ‖q.1‖ < 5 / 4) => hq.le) (isOpen_lt hn continuous_const)
  exact fun q hq => h2 (show ‖q.1‖ < 5 / 4 by linarith [show ‖q.1‖ ≤ 1 from h hq])

/-! ### The field without zeros -/

/-- The weight of the change: one up to radius `9/8`, zero from radius `5/4`. -/
def weight (x : V) : ℝ := max 0 (min 1 ((5 / 4 - ‖x‖) * 8))

/-- The field changed in the ball. -/
def turnedField (q : space) : TangentSpace (𝓡 3) q :=
  if q.1 0 < 2 then slabFun q.1 + weight q.1 • !₂[-1, -(q.1 2), q.1 1] else fieldFun q.1

/-- Off the ball it is the field. -/
theorem turnedField_eq (q : space) (hq : q ∉ ball₀) : turnedField q = field q := by
  have hw : weight q.1 = 0 := by
    have : 5 / 4 < ‖q.1‖ := not_le.1 hq
    refine max_eq_left ((min_le_right _ _).trans ?_)
    nlinarith
  show (if q.1 0 < 2 then slabFun q.1 + weight q.1 • (!₂[-1, -(q.1 2), q.1 1] : V)
    else fieldFun q.1) = fieldFun q.1
  split_ifs with h2
  · rw [hw, zero_smul, add_zero, fieldFun, if_pos h2]
  · rfl

/-- It is continuous and has no zero. -/
theorem isRelativeVectorField_turnedField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) turnedField := by
  refine ⟨continuous_section (continuous_iff_continuousAt.2 fun p => ?_), fun q h => ?_,
    fun q hq => ?_⟩
  · have h1 : Continuous fun q : space =>
        slabFun q.1 + weight q.1 • (!₂[-1, -(q.1 2), q.1 1] : V) := by
      have hw : Continuous weight := by unfold weight; fun_prop
      have hs := contDiff_slabFun.continuous
      fun_prop
    have h2 : Continuous fun q : space => q.1 - hole := by fun_prop
    rcases mem_cases p with ⟨hp, -⟩ | ⟨hp, -⟩
    · refine h1.continuousAt.congr ?_
      filter_upwards [(continuous_subtype_val.tendsto p).eventually (eventually_side_iff p)]
        with q hq
      exact (if_pos (hq.2 hp)).symm
    · refine h2.continuousAt.congr ?_
      filter_upwards [(continuous_subtype_val.tendsto p).eventually (eventually_side_iff p)]
        with q hq
      show q.1 - hole = turnedField q
      have : ¬ q.1 0 < 2 := fun h => hp (hq.1 h)
      simp [turnedField, fieldFun, this]
  · rcases mem_cases q with ⟨h2, -⟩ | ⟨h2, hne⟩
    · have h' : slabFun q.1 + weight q.1 • (!₂[-1, -(q.1 2), q.1 1] : V) = 0 := by
        have e : turnedField q = (slabFun q.1 + weight q.1 • (!₂[-1, -(q.1 2), q.1 1] : V) : V) :=
          if_pos h2
        exact e.symm.trans h
      set x := q.1 0
      set y := q.1 1
      set z := q.1 2
      set φ := weight q.1
      have e0 := congrArg (fun v : V => v 0) h'
      have e1 := congrArg (fun v : V => v 1) h'
      have e2 := congrArg (fun v : V => v 2) h'
      simp [slabFun] at e0 e1 e2
      change (1 - x ^ 2) / 2 + -φ = 0 at e0
      change -(x * y) + -(φ * z) = 0 at e1
      change -(x * z) + φ * y = 0 at e2
      have hφ0 : 0 ≤ φ := le_max_left _ _
      have hy : (x ^ 2 + φ ^ 2) * y = 0 := by linear_combination -x * e1 + φ * e2
      have hz : (x ^ 2 + φ ^ 2) * z = 0 := by linear_combination -x * e2 - φ * e1
      rcases eq_or_ne (x ^ 2 + φ ^ 2) 0 with h0 | h0
      · have hx : x = 0 := by nlinarith
        have hp : φ = 0 := by nlinarith
        rw [hx, hp] at e0
        norm_num at e0
      · have hy0 := (mul_eq_zero.1 hy).resolve_left h0
        have hz0 := (mul_eq_zero.1 hz).resolve_left h0
        have hn : ‖q.1‖ = |x| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
          simp only [y, z] at hy0 hz0
          simp [hy0, hz0, Real.sqrt_sq_eq_abs, x]
        rcases le_or_gt |x| (9 / 8) with hx | hx
        · have : φ = 1 := by
            show max 0 (min 1 ((5 / 4 - ‖q.1‖) * 8)) = 1
            rw [hn, min_eq_left (by linarith), max_eq_right zero_le_one]
          rw [this] at e0
          nlinarith
        · have : 81 / 64 < x ^ 2 := by
            have := mul_lt_mul'' hx hx (by norm_num) (by norm_num)
            rw [abs_mul_abs_self] at this
            nlinarith
          nlinarith
    · have h' : q.1 - hole = (0 : V) := by
        have e : turnedField q = (q.1 - hole : V) := (if_neg h2).trans (if_neg h2)
        exact e.symm.trans h
      exact hne (sub_eq_zero.1 h')
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)

/-- The opposite field is continuous and has no zero. -/
theorem isRelativeVectorField_neg_turnedField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) fun q => -turnedField q := by
  obtain ⟨h, h0, -⟩ := isRelativeVectorField_turnedField
  have hc : Continuous fun q : space => vec (turnedField q) :=
    ((continuous_snd.comp (Homeomorph.continuous (tangentBundleModelSpaceHomeomorph (𝓡 3)))).comp
      (((contMDiff_subtype_val (I := 𝓡 3) (U := space) (n := ∞)).continuous_tangentMap
        (by simp)).comp h)).congr fun q => by
      show (show V from mfderiv (𝓡 3) (𝓡 3) (Subtype.val : space → V) q (turnedField q)) = _
      rw [(hasMFDerivAt_val q).mfderiv]
      rfl
  refine ⟨continuous_section hc.neg, fun q => neg_ne_zero.2 (h0 q), fun q hq => ?_⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
  exact absurd hq (notMem_empty q)

/-! ### The sphere about the hole -/

/-- The point of the space over `hole + r • u`, for a unit vector `u` and `r` in `[1/2, 3/2]`. -/
theorem mem_of_shell {u : V} (hu : ‖u‖ = 1) {r : ℝ} (h1 : 1 / 2 ≤ r) (h2 : r ≤ 3 / 2) :
    hole + r • u ∈ space ∧ ¬ (hole + r • u) 0 < 2 := by
  have h := PiLp.norm_apply_le u 0
  rw [hu, Real.norm_eq_abs, abs_le] at h
  have h0 : 2 < (hole + r • u) 0 := by
    simp [hole]
    nlinarith
  refine ⟨Or.inr ⟨h0, fun e => ?_⟩, not_lt.2 h0.le⟩
  have : r • u = 0 := by simpa using e
  rcases smul_eq_zero.1 this with h | h
  · linarith
  · simp [h] at hu

/-- On the unit sphere about the hole the changed field is the outward unit normal. -/
theorem vec_turnedField_of_sphere {q : space} (hq : ‖q.1 - hole‖ = 1) :
    vec (turnedField q) = q.1 - hole := by
  have h2 := (mem_of_shell (u := q.1 - hole) hq (r := 1) (by norm_num) (by norm_num)).2
  simp only [one_smul, add_sub_cancel] at h2
  exact (if_neg h2).trans (if_neg h2)

/-- A connected set with the origin misses the unit sphere about the hole. -/
theorem sphere_notMem {B : Set space} (hB : IsPreconnected B) (h0 : basepoint ∈ B) {q : space}
    (hq : ‖q.1 - hole‖ = 1) : q ∉ B := fun hm => by
  have h := isLocallyConstant_side.apply_eq_of_isPreconnected hB h0 hm
  have h2 := (mem_of_shell (u := q.1 - hole) hq (r := 1) (by norm_num) (by norm_num)).2
  simp only [one_smul, add_sub_cancel] at h2
  simp [basepoint, h2] at h

/-- A field along which a function increases points out of the unit sphere about the hole, when
the function is constant there, smaller within and larger beyond. -/
theorem inner_pos_of_increasing {w : ∀ q : space, TangentSpace (𝓡 3) q} {f : space → ℝ} {c : ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hpos : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)))
    (hlevel : (∀ q ∈ lowerPiece ∩ upperPiece, f q = c) ∧
      (∀ q ∈ lowerPiece \ upperPiece, f q < c) ∧ ∀ q ∈ upperPiece \ lowerPiece, c < f q)
    (hne : ∀ q ∈ lowerPiece ∩ upperPiece, w q ≠ 0) {q : space} (hq : ‖q.1 - hole‖ = 1) :
    0 < ⟪q.1 - hole, (vec (w q))⟫_ℝ := by
  classical
  set u : V := q.1 - hole with hu
  have hqu : q.1 = hole + u := by rw [hu, add_sub_cancel]
  have hq2 : ¬ q.1 0 < 2 := by
    simpa [hqu] using (mem_of_shell hq (r := 1) (by norm_num) (by norm_num)).2
  set F : V → ℝ := fun x => if h : x ∈ space then f ⟨x, h⟩ else 0 with hF
  have hFq : ∀ p : space, F p.1 = f p := fun p => dif_pos p.2
  have hne0 : Nonempty space := ⟨q⟩
  have hFd : DifferentiableAt ℝ F q.1 := by
    obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph space V,
        e = space.openPartialHomeomorphSubtypeCoe hne0 := ⟨_, rfl⟩
    have hes : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.symm q.1 := by
      rw [contMDiffAt_iff_target]
      have hqt : q.1 ∈ e.target := by simp [he]
      refine ⟨e.continuousAt_symm hqt, ?_⟩
      refine contMDiff_id.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hqt] with x hx
      have : ((e.symm x : space) : V) = x := by
        have := e.right_inv hx
        simpa [he] using this
      exact this
    have hcomp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f ∘ e.symm) q.1 := hf.contMDiffAt.comp q.1 hes
    refine ((contMDiffAt_iff_contDiffAt.1 hcomp).differentiableAt
      (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [space.isOpen.mem_nhds q.2] with x hx
    have : ((e.symm x : space) : V) = x := by
      have := e.right_inv (by simpa [he] using hx : x ∈ e.target)
      simpa [he] using this
    rw [Function.comp_apply, ← hFq, this]
  have hD : ∀ v : V, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q v) = fderiv ℝ F q.1 v := fun v => by
    rw [show f = F ∘ (Subtype.val : space → V) from funext fun p => (hFq p).symm,
      (hFd.hasFDerivAt.hasMFDerivAt.comp q (hasMFDerivAt_val q)).mfderiv]
    rfl
  have hlev : ∀ p : space, ¬ p.1 0 < 2 → level p = ‖p.1 - hole‖ ^ 2 - 1 := fun p hp => if_neg hp
  have hshell : ∀ (a : V), ‖a‖ = 1 → ∀ r : ℝ, 1 ≤ r → r ≤ 3 / 2 →
      c ≤ F (hole + r • a) ∧ (r = 1 → F (hole + r • a) = c) := by
    intro a ha r h1 h2
    obtain ⟨hm, hside⟩ := mem_of_shell ha (show 1 / 2 ≤ r by linarith) h2
    have hl : level ⟨_, hm⟩ = r ^ 2 - 1 := by
      rw [hlev _ hside]
      simp [norm_smul, ha, sq_abs]
    rw [show F (hole + r • a) = f ⟨_, hm⟩ from hFq ⟨_, hm⟩]
    rcases h1.eq_or_lt with h | h
    · have hz : level ⟨_, hm⟩ = 0 := by rw [hl, ← h]; ring
      have := hlevel.1 ⟨_, hm⟩ ⟨hz.le, hz.ge⟩
      exact ⟨this.ge, fun _ => this⟩
    · have hp : 0 < level ⟨_, hm⟩ := by rw [hl]; nlinarith
      exact ⟨(hlevel.2.2 _ ⟨hp.le, fun hn => not_le.2 hp hn⟩).le, fun e => absurd e h.ne'⟩
  -- the derivative along the sphere vanishes
  have htan : ∀ t : V, ⟪u, t⟫_ℝ = 0 → fderiv ℝ F q.1 t = 0 := by
    intro t ht
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
    have hn : ∀ s : ℝ, ‖u + s • t‖ ≠ 0 := fun s h => by
      have : ⟪u, u + s • t⟫_ℝ = 1 := by rw [inner_add_right, inner_smul_right, ht, huu]; ring
      rw [norm_eq_zero.1 h, inner_zero_right] at this
      norm_num at this
    have hline : HasDerivAt (fun s : ℝ => u + s • t) t 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const t).const_add u
    have hnorm : HasDerivAt (fun s : ℝ => ‖u + s • t‖) 0 0 := by
      have h2 := hline.norm_sq
      simp only [zero_smul, add_zero, ht, mul_zero] at h2
      have h3 := h2.sqrt (by simp [hq])
      simpa [Real.sqrt_sq (norm_nonneg _)] using h3
    have hc : HasDerivAt (fun s : ℝ => hole + ‖u + s • t‖⁻¹ • (u + s • t)) t 0 := by
      have := ((hnorm.inv (hn 0)).smul hline).const_add hole
      simpa [hq] using this
    have hcomp : HasDerivAt (fun s : ℝ => F (hole + ‖u + s • t‖⁻¹ • (u + s • t)))
        (fderiv ℝ F q.1 t) 0 := by
      have hd : HasFDerivAt F (fderiv ℝ F q.1)
          (hole + ‖u + (0 : ℝ) • t‖⁻¹ • (u + (0 : ℝ) • t)) := by
        rw [zero_smul, add_zero, hq, inv_one, one_smul, ← hqu]
        exact hFd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd hc
    refine hcomp.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_))
    have := (hshell (‖u + s • t‖⁻¹ • (u + s • t))
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn s)]) 1 le_rfl (by norm_num)).2 rfl
    simpa using this
  -- the derivative outwards is not negative
  have hrad : 0 ≤ fderiv ℝ F q.1 u := by
    have hc : HasDerivAt (fun s : ℝ => hole + (1 + s) • u) u 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const u).const_add hole
    have hcomp : HasDerivAt (fun s : ℝ => F (hole + (1 + s) • u)) (fderiv ℝ F q.1 u) 0 := by
      have hd : HasFDerivAt F (fderiv ℝ F q.1) (hole + (1 + (0 : ℝ)) • u) := by
        rw [add_zero, one_smul, ← hqu]
        exact hFd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hd hc
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hcomp).mono_left
      (nhdsWithin_mono _ (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    have h1 := (hshell u hq (1 + 0) (by norm_num) (by norm_num)).2 (add_zero 1)
    have h2 := (hshell u hq (1 + s) (by linarith [hs.1]) (by linarith [hs.2])).1
    rw [slope_def_field, sub_zero, h1]
    exact div_nonneg (by linarith) hs.1.le
  have hz0 : level q = 0 := by rw [hlev q hq2, ← hu, hq]; ring
  have hw : 0 < fderiv ℝ F q.1 (vec (w q)) :=
    lt_of_lt_of_eq (hpos q (hne q ⟨hz0.le, hz0.ge⟩)) (hD (vec (w q)))
  set W : V := vec (w q)
  have hsplit : fderiv ℝ F q.1 W = ⟪u, W⟫_ℝ * fderiv ℝ F q.1 u := by
    have h0 := htan (W - ⟪u, W⟫_ℝ • u) (by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hq]
      ring)
    rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
  rw [hsplit] at hw
  exact pos_of_mul_pos_left hw hrad

/-- A field pointing into the unit sphere about the hole is not homologous to one pointing out. -/
theorem not_homologous_of_inner_neg {v u : ∀ q : space, TangentSpace (𝓡 3) q}
    (hv : ∀ q : space, ‖q.1 - hole‖ = 1 → ⟪q.1 - hole, (vec (v q))⟫_ℝ < 0)
    (hu : ∀ q : space, ‖q.1 - hole‖ = 1 → 0 < ⟪q.1 - hole, (vec (u q))⟫_ℝ) :
    ¬ SmoothEulerStructure.Homologous (𝓡 3) v u := by
  classical
  intro h
  set e₀ : V := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  obtain ⟨hm, -⟩ := mem_of_shell he₀ (show 1 / 2 ≤ (3 / 2 : ℝ) by norm_num) le_rfl
  set x : space := ⟨hole + (3 / 2 : ℝ) • e₀, hm⟩
  obtain ⟨F, hF, hne, hend⟩ := h x
  let ψ : ↥(sphere (0 : V) 1) → space := fun a =>
    ⟨hole + (a : V), by
      simpa using (mem_of_shell (mem_sphere_zero_iff_norm.1 a.2) (r := 1) (by norm_num)
        (by norm_num)).1⟩
  have hψ1 : ∀ a, ‖(ψ a).1 - hole‖ = 1 := fun a => by simp [ψ]
  have hmem : ∀ a, ψ a ∈ connectedComponent x \ {x} := by
    intro a
    refine ⟨?_, fun e => ?_⟩
    · let R : ↥(sphere (0 : V) 1) × ↥(Icc (1 : ℝ) (3 / 2)) → space := fun p =>
        ⟨hole + (p.2 : ℝ) • (p.1 : V), (mem_of_shell (mem_sphere_zero_iff_norm.1 p.1.2)
          (by linarith [p.2.2.1]) p.2.2.2).1⟩
      have hs : PreconnectedSpace ↥(sphere (0 : V) 1) := Subtype.preconnectedSpace
        (isPreconnected_sphere (by
          rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
          norm_num) 0 1)
      have hI : PreconnectedSpace ↥(Icc (1 : ℝ) (3 / 2)) :=
        Subtype.preconnectedSpace isPreconnected_Icc
      have hR : IsPreconnected (range R) := isPreconnected_range (Continuous.subtype_mk
        (continuous_const.add ((continuous_subtype_val.comp continuous_snd).smul
          (continuous_subtype_val.comp continuous_fst))) _)
      refine hR.subset_connectedComponent
        (⟨(⟨e₀, mem_sphere_zero_iff_norm.2 he₀⟩, ⟨3 / 2, by norm_num⟩), rfl⟩)
        ⟨(a, ⟨1, by norm_num⟩), ?_⟩
      simp [R, ψ]
    · have : ‖(ψ a).1 - hole‖ = ‖x.1 - hole‖ := by rw [mem_singleton_iff.1 e]
      rw [hψ1] at this
      norm_num [x, norm_smul, he₀] at this
  -- the vectors of the homotopy on the sphere
  have hψc : Continuous ψ := Continuous.subtype_mk (by fun_prop) _
  have hq : Continuous fun p : unitInterval × ↥(sphere (0 : V) 1) => ((p.1 : ℝ), ψ p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (hψc.comp continuous_snd)
  have hFc : Continuous fun p : unitInterval × ↥(sphere (0 : V) 1) =>
      vec (F p.1 (ψ p.2)) := by
    have h1 := hF.comp_continuous hq fun p => ⟨p.1.2, hmem p.2⟩
    have h2 := (Continuous.comp (continuous_snd.comp (Homeomorph.continuous
      (tangentBundleModelSpaceHomeomorph (𝓡 3))))
      ((contMDiff_subtype_val (I := 𝓡 3) (U := space) (n := ∞)).continuous_tangentMap
        (by simp))).comp h1
    refine h2.congr fun p => ?_
    show (show V from mfderiv (𝓡 3) (𝓡 3) (Subtype.val : space → V) (ψ p.2) (F p.1 (ψ p.2))) = _
    rw [(hasMFDerivAt_val (ψ p.2)).mfderiv]
    rfl
  -- to the identity through `u`, and to the antipodal map through `v`
  let c : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let G : unitInterval × ↥(sphere (0 : V) 1) → V := fun p =>
    max 0 (1 - 3 * (p.1 : ℝ)) • (p.2 : V) +
      (1 - max 0 (1 - 3 * (p.1 : ℝ)) - max 0 (3 * (p.1 : ℝ) - 2)) •
        vec (F (c (2 - 3 * p.1)) (ψ p.2)) +
      max 0 (3 * (p.1 : ℝ) - 2) • -(p.2 : V)
  have hG : Continuous G := by
    have h3 : Continuous fun p : unitInterval × ↥(sphere (0 : V) 1) =>
        vec (F (c (2 - 3 * p.1)) (ψ p.2)) :=
      hFc.comp (((continuous_projIcc (h := zero_le_one' ℝ)).comp
        (by fun_prop : Continuous fun p : unitInterval × ↥(sphere (0 : V) 1) =>
          (2 : ℝ) - 3 * (p.1 : ℝ))).prodMk continuous_snd)
    fun_prop
  have hc0 : ∀ r ≤ (0 : ℝ), (c r : ℝ) = 0 := fun r hr => by
    simp [c, projIcc, max_def, min_def]; grind
  have hc1 : ∀ r, (1 : ℝ) ≤ r → (c r : ℝ) = 1 := fun r hr => by
    simp [c, projIcc, max_def, min_def]; grind
  have hR := SphereDegree.det_eq_one_of_homotopy (LinearIsometryEquiv.neg ℝ) G hG (fun p => ?_)
    (fun a => ?_) (fun a => ?_)
  · have hd : LinearMap.det (((LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V)).toLinearEquiv :
        V →ₗ[ℝ] V) = -1 := by
      rw [show (((LinearIsometryEquiv.neg ℝ : V ≃ₗᵢ[ℝ] V)).toLinearEquiv : V →ₗ[ℝ] V) =
        (-1 : ℝ) • LinearMap.id from LinearMap.ext fun x => by simp, LinearMap.det_smul,
        LinearMap.det_id, finrank_euclideanSpace_fin]
      norm_num
    rw [hd] at hR
    norm_num at hR
  · intro hz
    simp only [G] at hz
    have hin := hv (ψ p.2) (hψ1 p.2)
    have hout := hu (ψ p.2) (hψ1 p.2)
    simp only [ψ, add_sub_cancel_left] at hin hout
    have h0 := congrArg (fun y : V => ⟪(p.2 : V), y⟫_ℝ) hz
    simp only [inner_add_right, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 p.2.2, inner_zero_right] at h0
    rcases le_total (p.1 : ℝ) (1 / 3) with h1 | h1
    · rw [hc1 _ (by linarith), (hend _ (hmem p.2)).2,
        max_eq_right (by linarith : 0 ≤ 1 - 3 * (p.1 : ℝ)),
        max_eq_left (by linarith : 3 * (p.1 : ℝ) - 2 ≤ 0)] at h0
      rcases p.1.2.1.lt_or_eq with ht | ht
      · nlinarith [mul_pos ht hout]
      · rw [← ht] at h0
        norm_num at h0
    rcases le_total (p.1 : ℝ) (2 / 3) with h2 | h2
    · rw [max_eq_left (by linarith : 1 - 3 * (p.1 : ℝ) ≤ 0),
        max_eq_left (by linarith : 3 * (p.1 : ℝ) - 2 ≤ 0), zero_smul, zero_smul, zero_add, add_zero,
        sub_zero, sub_zero, one_smul] at hz
      exact (hne _ (c _).2 _ (hmem p.2)).1 hz
    · rw [hc0 _ (by linarith), (hend _ (hmem p.2)).1,
        max_eq_left (by linarith : 1 - 3 * (p.1 : ℝ) ≤ 0),
        max_eq_right (by linarith : 0 ≤ 3 * (p.1 : ℝ) - 2)] at h0
      rcases p.1.2.2.lt_or_eq with ht | ht
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 ht) hin]
      · rw [ht] at h0
        norm_num at h0
  · simp only [G, Icc.coe_zero]
    norm_num
  · simp only [G, Icc.coe_one]
    norm_num

end FurtherTheory.SlabHole

end
