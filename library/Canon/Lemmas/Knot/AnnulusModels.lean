/-
Model maps of an annulus into a normed space that cross a knot.
-/
import Canon.Knot.Standard

/-!
# Maps of an annulus that cross a knot: models

A map of the circle times the interval of times `[1, 2]` into a normed space is given by a
function of two real variables.  This file has the differential of such a map within the strip
of the times `[1, 2]`, and one explicit model: the round circle of the plane `y = 0` that is
pushed along the `x`-axis until it links the plane circle (`Knot.hopfPush`).  The annulus swept
by the circle crosses the plane circle in exactly one point, transversally.  The model is also
given in a space of dimension four (`Knot.hopfPushLift`, `Knot.unknotLift`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

section NormedSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The strip of the times `[1, 2]` in the plane has unique derivatives. -/
theorem uniqueDiffOn_strip : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (1 : ℝ) 2) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by norm_num))

/-- For a map of the plane into a normed space that is differentiable at a point of the strip of
the times `[1, 2]`, the differential within the strip is the derivative. -/
theorem mfderivWithin_strip_of_hasFDerivAt {f : ℝ × ℝ → V} {f' : ℝ × ℝ →L[ℝ] V} {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (1 : ℝ) 2) (hf : HasFDerivAt f f' p) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) f (univ ×ˢ Icc 1 2) p = f' := by
  rw [mfderivWithin_eq_fderivWithin]
  exact hf.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_strip p ⟨mem_univ _, hp⟩)

/-- The differential of a curve in a normed space sends the number `c` to `c` times the
velocity. -/
theorem mfderiv_apply_of_hasDerivAt {γ : ℝ → V} {γ' : V} {θ : ℝ} (h : HasDerivAt γ γ' θ)
    (c : ℝ) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ θ c = c • γ' := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ θ = ContinuousLinearMap.toSpanSingleton ℝ γ' := by
    rw [mfderiv_eq_fderiv]
    exact h.hasFDerivAt.fderiv
  rw [h1]
  exact ContinuousLinearMap.toSpanSingleton_apply ℝ γ' c

/-- The transversality of a map of the annulus into a normed space with a curve, at one point,
from the derivatives: if `f' a + c • γ' = v`, the vector `v` is the sum of a vector in the image
of the differential of `f`, taken within the strip of the times `[1, 2]`, and a vector in the
image of the differential of `γ`. -/
theorem mfderivWithin_strip_add_mfderiv {f : ℝ × ℝ → V} {f' : ℝ × ℝ →L[ℝ] V} {p : ℝ × ℝ}
    {γ : ℝ → V} {γ' : V} {θ : ℝ} (hp : p.2 ∈ Icc (1 : ℝ) 2) (hf : HasFDerivAt f f' p)
    (hγ : HasDerivAt γ γ' θ) {v : V} {a : ℝ × ℝ} {c : ℝ} (h : f' a + c • γ' = v) :
    (show V from mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) f (univ ×ˢ Icc 1 2) p a) +
      (show V from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ θ c) = v := by
  have e1 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, V) f (univ ×ˢ Icc 1 2) p a = f' a :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] V => L a) (mfderivWithin_strip_of_hasFDerivAt hp hf)
  have e2 := mfderiv_apply_of_hasDerivAt hγ c
  rw [← h]
  exact congrArg₂ (fun u w : V => u + w) e1 e2

end NormedSpace

/-! ### The circle pushed into the plane circle -/

/-- The unit circle of the plane `y = 0` with centre `(7 - 3 t, 0, 0)` at the time `t`: at the
time `1` its centre is `(4, 0, 0)` and the circle is far from the plane circle, at the time `2`
its centre is `(1, 0, 0)` and the two circles form the Hopf link. -/
def hopfPush (x t : ℝ) : EuclideanSpace ℝ (Fin 3) := xzCircle (7 - 3 * t) x

/-- The first coordinate of `hopfPush x t` is `7 - 3 * t + cos x`. -/
theorem hopfPush_apply_zero (x t : ℝ) : hopfPush x t 0 = 7 - 3 * t + Real.cos x := rfl

/-- The second coordinate of `hopfPush x t` is zero. -/
theorem hopfPush_apply_one (x t : ℝ) : hopfPush x t 1 = 0 := rfl

/-- The third coordinate of `hopfPush x t` is `sin x`. -/
theorem hopfPush_apply_two (x t : ℝ) : hopfPush x t 2 = Real.sin x := rfl

/-- The pushed circle is a smooth map of the plane. -/
theorem contDiff_hopfPush : ContDiff ℝ ∞ fun p : ℝ × ℝ => hopfPush p.1 p.2 := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.sub (contDiff_const.mul contDiff_snd)).add
      (Real.contDiff_cos.comp contDiff_fst)
  · exact contDiff_const
  · exact Real.contDiff_sin.comp contDiff_fst

/-- The pushed circle has period `2π` in the first variable. -/
theorem hopfPush_add_two_pi (x t : ℝ) : hopfPush (x + 2 * Real.pi) t = hopfPush x t :=
  periodic_xzCircle _ x

/-- The pushed circle is the circle of the plane `y = 0` about the origin, translated along the
`x`-axis. -/
theorem hopfPush_eq (x t : ℝ) :
    hopfPush x t = xzCircle 0 x + (7 - 3 * t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [hopfPush, xzCircle]
  ring

/-- The derivative of the pushed circle: the first variable moves a point along the circle, the
second moves the circle along the `x`-axis with velocity `-3`. -/
theorem hasFDerivAt_hopfPush (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => hopfPush q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (!₂[-Real.sin p.1, 0, Real.cos p.1] : EuclideanSpace ℝ (Fin 3)) +
        ((-3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => xzCircle 0 q.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (!₂[-Real.sin p.1, 0, Real.cos p.1] : EuclideanSpace ℝ (Fin 3))) p := by
    have h := (hasDerivAt_xzCircle 0 p.1).hasFDerivAt.comp p
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
    refine h.congr_fderiv ?_
    ext <;> simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (7 - 3 * q.2) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (((-3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) p := by
    have h : HasFDerivAt (fun q : ℝ × ℝ => 7 - 3 * q.2)
        ((-3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have h' := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).const_mul
        (3 : ℝ)).const_sub (7 : ℝ)
      refine h'.congr_fderiv ?_
      ext <;> simp
    exact h.smul_const _
  have h3 := h1.add h2
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  exact hopfPush_eq q.1 q.2

/-- At a time of `[1, 2]`, a point of the pushed circle lies on the plane circle exactly when
it is the point `(1, 0, 0)`: the point of parameter `π` (where the cosine is `-1`) at the time
`5 / 3`. -/
theorem hopfPush_mem_range_unknotCurve_iff {x t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    hopfPush x t ∈ range unknotCurve ↔ Real.cos x = -1 ∧ t = 5 / 3 := by
  constructor
  · rintro ⟨θ, hθ⟩
    have h0 : Real.cos θ = 7 - 3 * t + Real.cos x := congrFun (congrArg (⇑) hθ) 0
    have h1 : Real.sin θ = 0 := congrFun (congrArg (⇑) hθ) 1
    have h2 : (0 : ℝ) = Real.sin x := congrFun (congrArg (⇑) hθ) 2
    rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with hc | hc <;>
      rcases Real.sin_eq_zero_iff_cos_eq.1 h2.symm with hx | hx
    · exfalso; linarith [ht.2]
    · exact ⟨hx, by linarith⟩
    · exfalso; linarith [ht.2]
    · exfalso; linarith [ht.2]
  · rintro ⟨hx, rfl⟩
    have hs : Real.sin x = 0 := by
      have h := Real.sin_sq_add_cos_sq x
      rw [hx] at h
      have h' : Real.sin x ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h'
    refine ⟨0, ?_⟩
    ext i
    fin_cases i
    · show Real.cos 0 = 7 - 3 * (5 / 3 : ℝ) + Real.cos x
      rw [Real.cos_zero, hx]
      norm_num
    · show Real.sin 0 = 0
      exact Real.sin_zero
    · show (0 : ℝ) = Real.sin x
      exact hs.symm

/-- Where the pushed circle meets the plane circle, the parameter of the plane circle has
cosine `1` and sine `0`. -/
theorem cos_eq_one_of_hopfPush_eq {x t θ : ℝ} (ht : t ∈ Icc (1 : ℝ) 2)
    (h : hopfPush x t = unknotCurve θ) : Real.cos θ = 1 ∧ Real.sin θ = 0 := by
  obtain ⟨hx, rfl⟩ := (hopfPush_mem_range_unknotCurve_iff ht).1 ⟨θ, h.symm⟩
  have h0 : 7 - 3 * (5 / 3 : ℝ) + Real.cos x = Real.cos θ := congrFun (congrArg (⇑) h) 0
  have h1 : (0 : ℝ) = Real.sin θ := congrFun (congrArg (⇑) h) 1
  exact ⟨by rw [← h0, hx]; norm_num, h1.symm⟩

/-- The points of the annulus `[0, 2π) × [1, 2]` that the pushed circle sends to the plane
circle: the single point `(π, 5 / 3)`. -/
theorem mem_singleton_pi_iff (p : ℝ × ℝ) :
    p ∈ ({(Real.pi, 5 / 3)} : Finset (ℝ × ℝ)) ↔ p.1 ∈ Ico 0 (2 * Real.pi) ∧
      p.2 ∈ Icc (1 : ℝ) 2 ∧ hopfPush p.1 p.2 ∈ range unknotCurve := by
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    have hπ := Real.pi_pos
    refine ⟨⟨hπ.le, by linarith⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact (hopfPush_mem_range_unknotCurve_iff ⟨by norm_num, by norm_num⟩).2
      ⟨Real.cos_pi, rfl⟩
  · rintro ⟨hx, ht, hm⟩
    obtain ⟨hc, h5⟩ := (hopfPush_mem_range_unknotCurve_iff ht).1 hm
    have hπ := Real.pi_pos
    have h1 : Real.cos (p.1 - Real.pi) = 1 := by rw [Real.cos_sub_pi, hc]; norm_num
    have h2 : p.1 - Real.pi = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hx.1]) (by linarith [hx.2])).1 h1
    exact Prod.ext (by linarith) h5

/-- The circle of the plane `y = 0` with centre `(4, 0, 0)` does not meet the plane circle. -/
theorem xzCircle_four_ne_unknotCurve (x θ : ℝ) : xzCircle 4 x ≠ unknotCurve θ := by
  intro h
  have h0 : 4 + Real.cos x = Real.cos θ := congrFun (congrArg (⇑) h) 0
  linarith [Real.cos_le_one θ, Real.neg_one_le_cos x]

/-- At the times `1` and `2` the pushed circle does not meet the plane circle. -/
theorem hopfPush_notMem_range_unknotCurve {x t : ℝ} (ht : t = 1 ∨ t = 2) :
    hopfPush x t ∉ range unknotCurve := by
  intro h
  have hI : t ∈ Icc (1 : ℝ) 2 := by
    rcases ht with rfl | rfl
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
  have h5 := ((hopfPush_mem_range_unknotCurve_iff hI).1 h).2
  rcases ht with rfl | rfl <;> norm_num at h5

/-! ### The same model in dimension four -/

/-- The plane circle in the space `ℝ³ × ℝ` of dimension four: `θ ↦ ((cos θ, sin θ, 0), 0)`. -/
def unknotLift : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 3) × ℝ) 1 :=
  Link.ofContDiff (fun _ θ => (unknotCurve θ, (0 : ℝ)))
    (fun _ => contDiff_unknotCurve.prodMk contDiff_const)
    (fun _ θ => by
      show (unknotCurve (θ + 2 * Real.pi), (0 : ℝ)) = (unknotCurve θ, 0)
      rw [periodic_unknotCurve θ])
    (fun _ θ => by
      have h : HasDerivAt (fun θ : ℝ => (unknotCurve θ, (0 : ℝ)))
          ((!₂[-Real.sin θ, Real.cos θ, 0] : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) θ :=
        (hasDerivAt_unknotCurve θ).prodMk (hasDerivAt_const θ (0 : ℝ))
      rw [h.deriv]
      intro h0
      have h1 := deriv_unknotCurve_ne_zero θ
      rw [(hasDerivAt_unknotCurve θ).deriv] at h1
      exact h1 (congrArg Prod.fst h0))
    (fun i j s t h => ⟨Subsingleton.elim i j, unknotCurve_injective (congrArg Prod.fst h)⟩)

/-- The only component of `unknotLift` sends `θ` to the point `(unknotCurve θ, 0)`. -/
theorem unknotLift_apply (θ : ℝ) : unknotLift 0 θ = (unknotCurve θ, (0 : ℝ)) := rfl

/-- The pushed circle in the space `ℝ³ × ℝ` of dimension four. -/
def hopfPushLift (x t : ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ := (hopfPush x t, 0)

/-- The pushed circle in dimension four is a smooth map of the plane. -/
theorem contDiff_hopfPushLift : ContDiff ℝ ∞ fun p : ℝ × ℝ => hopfPushLift p.1 p.2 :=
  contDiff_hopfPush.prodMk contDiff_const

/-- The space `ℝ³ × ℝ` has dimension four. -/
theorem finrank_euclidean_three_prod : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) = 4 := by
  simp [Module.finrank_prod]

/-- In dimension four, too, the pushed circle sends exactly the point `(π, 5 / 3)` of the
annulus to the plane circle. -/
theorem mem_singleton_pi_iff_lift (p : ℝ × ℝ) :
    p ∈ ({(Real.pi, 5 / 3)} : Finset (ℝ × ℝ)) ↔ p.1 ∈ Ico 0 (2 * Real.pi) ∧
      p.2 ∈ Icc (1 : ℝ) 2 ∧ hopfPushLift p.1 p.2 ∈ range (unknotLift 0) := by
  rw [mem_singleton_pi_iff]
  have e : hopfPushLift p.1 p.2 ∈ range (unknotLift 0) ↔
      hopfPush p.1 p.2 ∈ range unknotCurve := by
    constructor
    · rintro ⟨θ, hθ⟩
      exact ⟨θ, congrArg Prod.fst hθ⟩
    · rintro ⟨θ, hθ⟩
      exact ⟨θ, by rw [unknotLift_apply, hθ]; rfl⟩
  rw [e]

end Knot

end
