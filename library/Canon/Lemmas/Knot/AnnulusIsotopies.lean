/-
Model isotopies of knots that sweep an annulus, in dimensions two, three and four.
-/
import Canon.Knot.KnotIsotopy
import Canon.Lemmas.Knot.AnnulusModels
import Canon.Lemmas.Knot.IsotopyModels

/-!
# Isotopies of knots that sweep an annulus: models

An isotopy between two knots sweeps an annulus in the ambient manifold.  This file has model
isotopies, in the sense of `Knot.IsKnotIsotopy`, for testing how such an annulus meets a third
knot.

* `Knot.contMDiffOn_self_of_contMDiffOn_prod`, `Knot.contMDiffOn_prod_of_contMDiffOn_self`:
  the plane of the two parameters as a product and as a normed space.
* `Knot.isKnotIsotopy_const_range`: the isotopy that does not move a knot.
* `Knot.forall_exists_add_eq_iff_linearIndependent`: in dimension three a plane and a line span
  the space exactly when their three spanning vectors are linearly independent.
* `Knot.isKnotIsotopy_hopfPushLift`: the pushed circle in the space `ℝ³ × ℝ` of dimension four;
  lifted off the hyperplane `ℝ³` it misses the plane circle.
* `Knot.hopfPushLate`: the pushed circle, run from the time at which it touches the plane
  circle.  Its first curve meets the plane circle, in one point, and there the annulus crosses
  the plane circle transversally.
* `Knot.originGrow`: the circles about the origin of the plane `ℝ × ℝ` that grow from the radius
  `1 / 2` to the radius `3 / 2`.  Every path from the first to the last of them crosses the unit
  circle (`Knot.exists_mem_range_originUnknot`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Knot

/-- A set that the curves of a map of the annulus at the times `1` and `2` do not meet is
disjoint from the union of the images of these two curves. -/
theorem disjoint_range_union_range {M : Type*} {K : Set M} {F : ℝ → ℝ → M}
    (h : ∀ x t, t = 1 ∨ t = 2 → F x t ∉ K) :
    Disjoint K (range (fun x => F x 1) ∪ range fun x => F x 2) := by
  rw [Set.disjoint_left]
  rintro p hp (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact h x 1 (Or.inl rfl) hp
  · exact h x 2 (Or.inr rfl) hp

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map of the plane of two real parameters to a manifold that is smooth on a set for the
product structure of the plane is smooth there when the plane is taken as a normed space. -/
theorem contMDiffOn_self_of_contMDiffOn_prod {f : ℝ × ℝ → M} {s : Set (ℝ × ℝ)}
    (h : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ f s) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f s := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h

/-- A map of the plane of two real parameters to a manifold that is smooth on a set when the
plane is taken as a normed space is smooth there for the product structure of the plane. -/
theorem contMDiffOn_prod_of_contMDiffOn_self {f : ℝ × ℝ → M} {s : Set (ℝ × ℝ)}
    (h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ f s) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I ∞ f s := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact h

/-- The isotopy that does not move a knot joins the knot to itself. -/
theorem isKnotIsotopy_const_range (L : Link I M 1) :
    IsKnotIsotopy I (range (L 0)) (range (L 0)) fun x _ => L 0 x :=
  ⟨((L.contMDiff 0).comp contMDiff_fst).contMDiffOn, fun _ _ => ⟨L, rfl⟩, rfl, rfl⟩

/-- **Transversality of a surface and a curve in dimension three.**  In a space `E` of
dimension three, the image of a linear map `A` of the plane and the image of a linear map `B`
of the line span `E` exactly when the images `A (1, 0)`, `A (0, 1)` of the two basis vectors of
the plane and the image `B 1` are linearly independent. -/
theorem forall_exists_add_eq_iff_linearIndependent [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 3) (A : ℝ × ℝ →L[ℝ] E) (B : ℝ →L[ℝ] E) :
    (∀ v : E, ∃ (a : ℝ × ℝ) (c : ℝ), A a + B c = v) ↔
      LinearIndependent ℝ ![A (1, 0), A (0, 1), B 1] := by
  let L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] E := LinearMap.coprod A.toLinearMap B.toLinearMap
  have hL : ∀ a b c : ℝ, L ((a, b), c) = a • A (1, 0) + b • A (0, 1) + c • B 1 := by
    intro a b c
    have h1 : A (a, b) = a • A (1, 0) + b • A (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    have h2 : B c = c • B 1 := by
      rw [← map_smul]
      simp
    show A (a, b) + B c = _
    rw [h1, h2]
  have hfin : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ E := by
    rw [hdim]
    simp [Module.finrank_prod]
  have hsurj : (∀ v : E, ∃ (a : ℝ × ℝ) (c : ℝ), A a + B c = v) ↔ Function.Surjective L := by
    constructor
    · intro h v
      obtain ⟨a, c, hac⟩ := h v
      exact ⟨(a, c), hac⟩
    · intro h v
      obtain ⟨⟨a, c⟩, hac⟩ := h v
      exact ⟨a, c, hac⟩
  rw [hsurj, ← LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin,
    Fintype.linearIndependent_iff]
  constructor
  · intro hinj g hg i
    have h0 : L ((g 0, g 1), g 2) = 0 := by
      rw [hL]
      simpa [Fin.sum_univ_three] using hg
    have h1 := hinj (h0.trans (map_zero L).symm)
    have e0 : g 0 = 0 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) h1
    have e1 : g 1 = 0 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) h1
    have e2 : g 2 = 0 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) h1
    fin_cases i <;> assumption
  · intro hli
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, c⟩ h0
    rw [hL] at h0
    have h := hli ![a, b, c] (by simpa [Fin.sum_univ_three] using h0)
    have e0 : a = 0 := h 0
    have e1 : b = 0 := h 1
    have e2 : c = 0 := h 2
    rw [e0, e1, e2]
    rfl

end General

/-! ### Vertical circles in dimensions three and four -/

/-- The unit circle of the plane `y = 0` with centre `(c, 0, 0)` is a knot. -/
theorem exists_link_xzCircle (c : ℝ) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L 0 = fun x => xzCircle c x :=
  ⟨Link.ofContDiff (fun _ => xzCircle c) (fun _ => contDiff_xzCircle c)
    (fun _ => periodic_xzCircle c) (fun _ => deriv_xzCircle_ne_zero c)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, xzCircle_injective h⟩), rfl⟩

/-- The same circle at the height `0` of the space `ℝ³ × ℝ` of dimension four is a knot. -/
theorem exists_link_xzCircle_lift (c : ℝ) :
    ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (EuclideanSpace ℝ (Fin 3) × ℝ) 1,
      L 0 = fun x => (xzCircle c x, (0 : ℝ)) := by
  refine ⟨Link.ofContDiff (fun _ x => (xzCircle c x, (0 : ℝ)))
    (fun _ => (contDiff_xzCircle c).prodMk contDiff_const)
    (fun _ x => ?_) (fun _ x => ?_)
    (fun i j s t h => ⟨Subsingleton.elim i j, xzCircle_injective (congrArg Prod.fst h)⟩), rfl⟩
  · show (xzCircle c (x + 2 * Real.pi), (0 : ℝ)) = (xzCircle c x, 0)
    rw [periodic_xzCircle c x]
  · have h : HasDerivAt (fun x : ℝ => (xzCircle c x, (0 : ℝ)))
        ((!₂[-Real.sin x, 0, Real.cos x] : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) x :=
      (hasDerivAt_xzCircle c x).prodMk (hasDerivAt_const x (0 : ℝ))
    rw [h.deriv]
    intro h0
    have h1 := deriv_xzCircle_ne_zero c x
    rw [(hasDerivAt_xzCircle c x).deriv] at h1
    exact h1 (congrArg Prod.fst h0)

/-- The pushed circle is an isotopy from its first to its last curve. -/
theorem isKnotIsotopy_hopfPush_range :
    IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (range fun x => hopfPush x 1)
      (range fun x => hopfPush x 2) hopfPush :=
  ⟨contMDiffOn_prod_of_contDiff contDiff_hopfPush _, fun t _ => exists_link_xzCircle (7 - 3 * t),
    rfl, rfl⟩

/-- The plane circle is disjoint from the first and from the last curve of the pushed circle. -/
theorem disjoint_range_unknot_hopfPush :
    Disjoint (range (unknot 0))
      (range (fun x => hopfPush x 1) ∪ range fun x => hopfPush x 2) :=
  disjoint_range_union_range fun _ _ ht => hopfPush_notMem_range_unknotCurve ht

/-- The pushed circle in dimension four is an isotopy from its first to its last curve. -/
theorem isKnotIsotopy_hopfPushLift :
    IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (range fun x => hopfPushLift x 1)
      (range fun x => hopfPushLift x 2) hopfPushLift :=
  ⟨contMDiffOn_prod_of_contDiff contDiff_hopfPushLift _,
    fun t _ => exists_link_xzCircle_lift (7 - 3 * t), rfl, rfl⟩

/-- In dimension four the plane circle is disjoint from the first and from the last curve of
the pushed circle. -/
theorem disjoint_range_unknotLift_hopfPushLift :
    Disjoint (range (unknotLift 0))
      (range (fun x => hopfPushLift x 1) ∪ range fun x => hopfPushLift x 2) :=
  disjoint_range_union_range fun _ _ ht ⟨θ, hθ⟩ =>
    hopfPush_notMem_range_unknotCurve ht ⟨θ, congrArg Prod.fst hθ⟩

/-- The pushed circle lifted off the hyperplane `ℝ³` of the space `ℝ³ × ℝ`, to the height
`(t - 1) (2 - t)` at the time `t`, misses the plane circle at every time of `[1, 2]`. -/
theorem hopfPush_lifted_notMem_range_unknotLift (x t : ℝ) :
    ((hopfPush x t, (t - 1) * (2 - t)) : EuclideanSpace ℝ (Fin 3) × ℝ) ∉
      range (unknotLift 0) := by
  rintro ⟨θ, hθ⟩
  rw [unknotLift_apply] at hθ
  have h2 : (0 : ℝ) = (t - 1) * (2 - t) := congrArg Prod.snd hθ
  have ht : t = 1 ∨ t = 2 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  exact hopfPush_notMem_range_unknotCurve ht ⟨θ, congrArg Prod.fst hθ⟩

/-! ### The pushed circle from the time at which it touches the plane circle -/

/-- The pushed circle run from the time at which it touches the plane circle: the unit circle of
the plane `y = 0` with centre `(3 - t, 0, 0)` at the time `t`.  At the time `1` its centre is
`(2, 0, 0)` and it passes through the point `(1, 0, 0)` of the plane circle; at the time `2` its
centre is `(1, 0, 0)` and the two circles form the Hopf link. -/
def hopfPushLate (x t : ℝ) : EuclideanSpace ℝ (Fin 3) := hopfPush x ((t + 4) / 3)

/-- The late pushed circle is a smooth map of the plane. -/
theorem contDiff_hopfPushLate : ContDiff ℝ ∞ fun p : ℝ × ℝ => hopfPushLate p.1 p.2 :=
  contDiff_hopfPush.comp (contDiff_fst.prodMk ((contDiff_snd.add contDiff_const).div_const 3))

/-- The late pushed circle has period `2π` in the first variable. -/
theorem hopfPushLate_add_two_pi (x t : ℝ) :
    hopfPushLate (x + 2 * Real.pi) t = hopfPushLate x t :=
  hopfPush_add_two_pi x _

/-- The times `[1, 2]` of the late pushed circle are times of `[1, 2]` of the pushed circle. -/
theorem add_four_div_three_mem_Icc {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    (t + 4) / 3 ∈ Icc (1 : ℝ) 2 :=
  ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The late pushed circle is an isotopy from its first to its last curve. -/
theorem isKnotIsotopy_hopfPushLate :
    IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (range fun x => hopfPushLate x 1)
      (range fun x => hopfPushLate x 2) hopfPushLate :=
  ⟨contMDiffOn_prod_of_contDiff contDiff_hopfPushLate _,
    fun t _ => exists_link_xzCircle (7 - 3 * ((t + 4) / 3)), rfl, rfl⟩

/-- The first curve of the late pushed circle meets the plane circle: its point of parameter
`π` is the point `(1, 0, 0)`. -/
theorem hopfPushLate_pi_one_mem : hopfPushLate Real.pi 1 ∈ range unknotCurve := by
  have e : ((1 : ℝ) + 4) / 3 = 5 / 3 := by norm_num
  rw [hopfPushLate, e]
  exact (hopfPush_mem_range_unknotCurve_iff ⟨by norm_num, by norm_num⟩).2 ⟨Real.cos_pi, rfl⟩

/-- The points of the annulus `[0, 2π) × [1, 2]` that the late pushed circle sends to the plane
circle: the single point `(π, 1)`, on the first boundary circle. -/
theorem mem_singleton_pi_late_iff (p : ℝ × ℝ) :
    p ∈ ({(Real.pi, 1)} : Finset (ℝ × ℝ)) ↔ p.1 ∈ Ico 0 (2 * Real.pi) ∧
      p.2 ∈ Icc (1 : ℝ) 2 ∧ hopfPushLate p.1 p.2 ∈ range unknotCurve := by
  have h := mem_singleton_pi_iff (p.1, (p.2 + 4) / 3)
  rw [Finset.mem_singleton] at h ⊢
  constructor
  · rintro rfl
    have h' := h.1 (Prod.ext rfl (by norm_num))
    exact ⟨h'.1, ⟨le_rfl, by norm_num⟩, h'.2.2⟩
  · rintro ⟨hx, ht, hm⟩
    have h' := h.2 ⟨hx, add_four_div_three_mem_Icc ht, hm⟩
    have h1 : p.1 = Real.pi := congrArg Prod.fst h'
    have h2 : (p.2 + 4) / 3 = 5 / 3 := congrArg Prod.snd h'
    exact Prod.ext h1 (by linarith)

/-- The derivative of the late pushed circle: the first variable moves a point along the
circle, the second moves the circle along the `x`-axis with velocity `-1`. -/
theorem hasFDerivAt_hopfPushLate (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => hopfPushLate q.1 q.2)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (!₂[-Real.sin p.1, 0, Real.cos p.1] : EuclideanSpace ℝ (Fin 3)) +
        ((-1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) p := by
  have hφ : HasFDerivAt (fun q : ℝ × ℝ => (q.1, (q.2 + 4) / 3))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    refine (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).prodMk ?_
    have e : (fun q : ℝ × ℝ => (q.2 + 4) / 3) = fun q => (1 / 3 : ℝ) * (q.2 + 4) := by
      funext q
      ring
    rw [e]
    exact ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add_const (4 : ℝ)).const_mul
      (1 / 3 : ℝ)
  have h := (hasFDerivAt_hopfPush (p.1, (p.2 + 4) / 3)).comp p hφ
  refine h.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
  ext i
  fin_cases i <;> simp

/-- Where the late pushed circle meets the plane circle, the annulus that it sweeps and the
plane circle are transversal: every vector is the sum of a vector in the image of the
differential of the annulus, taken within the strip of the times `[1, 2]`, and a vector tangent
to the plane circle. -/
theorem hopfPushLate_transversal {x t θ : ℝ} (ht : t ∈ Icc (1 : ℝ) 2)
    (h : hopfPushLate x t = unknotCurve θ) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ (a : ℝ × ℝ) (c : ℝ),
      (show EuclideanSpace ℝ (Fin 3) from
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun p : ℝ × ℝ => hopfPushLate p.1 p.2) (univ ×ˢ Icc 1 2) (x, t) a) +
        (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) unknotCurve θ c) = v := by
  have ht' := add_four_div_three_mem_Icc ht
  obtain ⟨hc, hs⟩ := cos_eq_one_of_hopfPush_eq ht' h
  obtain ⟨hx, -⟩ := (hopfPush_mem_range_unknotCurve_iff ht').1 ⟨θ, h.symm⟩
  have hsx : Real.sin x = 0 := by
    have h := Real.sin_sq_add_cos_sq x
    rw [hx] at h
    have h' : Real.sin x ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h'
  refine ⟨(-(v 2), -(v 0)), v 1, ?_⟩
  refine mfderivWithin_strip_add_mfderiv (p := (x, t)) ht (hasFDerivAt_hopfPushLate (x, t))
    (hasDerivAt_unknotCurve θ) ?_
  ext i
  fin_cases i <;> simp [hc, hs, hx, hsx]

/-! ### Circles about the origin of the plane -/

/-- The circle of radius `|r|` about the origin of the plane `ℝ × ℝ`. -/
def originCircle (r : ℝ) (x : ℝ) : ℝ × ℝ := (r * Real.cos x, r * Real.sin x)

/-- A point of the circle of radius `|r|` lies at the distance `|r|` from the origin. -/
theorem originCircle_sq_add_sq (r x : ℝ) :
    (originCircle r x).1 ^ 2 + (originCircle r x).2 ^ 2 = r ^ 2 := by
  have h := Real.sin_sq_add_cos_sq x
  show (r * Real.cos x) ^ 2 + (r * Real.sin x) ^ 2 = r ^ 2
  nlinarith

/-- A circle about the origin is a smooth curve. -/
theorem contDiff_originCircle (r : ℝ) : ContDiff ℝ ∞ (originCircle r) :=
  (contDiff_const.mul Real.contDiff_cos).prodMk (contDiff_const.mul Real.contDiff_sin)

/-- A circle about the origin has period `2π`. -/
theorem periodic_originCircle (r : ℝ) : Function.Periodic (originCircle r) (2 * Real.pi) := by
  intro x
  simp only [originCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of a circle about the origin. -/
theorem hasDerivAt_originCircle (r x : ℝ) :
    HasDerivAt (originCircle r) (r * -Real.sin x, r * Real.cos x) x :=
  ((Real.hasDerivAt_cos x).const_mul r).prodMk ((Real.hasDerivAt_sin x).const_mul r)

/-- The velocity of a circle of nonzero radius vanishes nowhere. -/
theorem deriv_originCircle_ne_zero {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    deriv (originCircle r) x ≠ 0 := by
  rw [(hasDerivAt_originCircle r x).deriv]
  intro h
  have h1 : r * -Real.sin x = 0 := congrArg Prod.fst h
  have h2 : r * Real.cos x = 0 := congrArg Prod.snd h
  have hs : Real.sin x = 0 := by simpa [hr] using h1
  have hc : Real.cos x = 0 := by simpa [hr] using h2
  have h3 := Real.sin_sq_add_cos_sq x
  rw [hs, hc] at h3
  norm_num at h3

/-- A circle of nonzero radius is injective modulo its period. -/
theorem originCircle_injective {r : ℝ} (hr : r ≠ 0) {s t : ℝ}
    (h : originCircle r s = originCircle r t) : ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hr (congrArg Prod.fst h))
    (mul_left_cancel₀ hr (congrArg Prod.snd h))

/-- The circle of radius `|r|` about the origin of the plane, `r ≠ 0`, as a knot in the plane. -/
def originKnot (r : ℝ) (hr : r ≠ 0) : Link 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 :=
  Link.ofContDiff (fun _ => originCircle r) (fun _ => contDiff_originCircle r)
    (fun _ => periodic_originCircle r) (fun _ => deriv_originCircle_ne_zero hr)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, originCircle_injective hr h⟩)

/-- The unit circle of the plane, as a knot in the plane. -/
def originUnknot : Link 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 1 := originKnot 1 one_ne_zero

/-- The only component of `originUnknot` sends `θ` to the point `(cos θ, sin θ)`. -/
theorem originUnknot_apply (θ : ℝ) : originUnknot 0 θ = originCircle 1 θ := rfl

/-- The unit circle of the plane consists of the points at the distance `1` from the origin. -/
theorem mem_range_originUnknot_iff (p : ℝ × ℝ) :
    p ∈ range (originUnknot 0) ↔ p.1 ^ 2 + p.2 ^ 2 = 1 := by
  constructor
  · rintro ⟨θ, rfl⟩
    rw [originUnknot_apply, originCircle_sq_add_sq]
    norm_num
  · intro h
    obtain ⟨θ, hc, hs⟩ := exists_cos_eq_sin_eq h
    refine ⟨θ, Prod.ext ?_ ?_⟩
    · show 1 * Real.cos θ = p.1
      rw [hc, one_mul]
    · show 1 * Real.sin θ = p.2
      rw [hs, one_mul]

/-- The circles about the origin of the plane that grow from the radius `1 / 2` at the time `1`
to the radius `3 / 2` at the time `2`. -/
def originGrow (x t : ℝ) : ℝ × ℝ := originCircle (t - 1 / 2) x

/-- The growing circles are a smooth map of the plane of the parameters. -/
theorem contDiff_originGrow : ContDiff ℝ ∞ fun p : ℝ × ℝ => originGrow p.1 p.2 :=
  ((contDiff_snd.sub contDiff_const).mul (Real.contDiff_cos.comp contDiff_fst)).prodMk
    ((contDiff_snd.sub contDiff_const).mul (Real.contDiff_sin.comp contDiff_fst))

/-- The growing circles have period `2π` in the first variable. -/
theorem originGrow_add_two_pi (x t : ℝ) : originGrow (x + 2 * Real.pi) t = originGrow x t :=
  periodic_originCircle _ x

/-- A point of the growing circle at the time `t` lies at the distance `|t - 1 / 2|` from the
origin. -/
theorem originGrow_sq_add_sq (x t : ℝ) :
    (originGrow x t).1 ^ 2 + (originGrow x t).2 ^ 2 = (t - 1 / 2) ^ 2 :=
  originCircle_sq_add_sq _ x

/-- The growing circles are an isotopy from the circle of radius `1 / 2` to the circle of radius
`3 / 2`. -/
theorem isKnotIsotopy_originGrow :
    IsKnotIsotopy 𝓘(ℝ, ℝ × ℝ) (range fun x => originGrow x 1) (range fun x => originGrow x 2)
      originGrow :=
  ⟨contMDiffOn_prod_of_contDiff contDiff_originGrow _,
    fun t ht => ⟨originKnot (t - 1 / 2) (by linarith [ht.1]), rfl⟩, rfl, rfl⟩

/-- The growing circle at the time `1` does not meet the unit circle. -/
theorem originGrow_one_notMem (x : ℝ) : originGrow x 1 ∉ range (originUnknot 0) := by
  rw [mem_range_originUnknot_iff, originGrow_sq_add_sq]
  norm_num

/-- The unit circle is disjoint from the first and from the last of the growing circles. -/
theorem disjoint_range_originUnknot_originGrow :
    Disjoint (range (originUnknot 0))
      (range (fun x => originGrow x 1) ∪ range fun x => originGrow x 2) :=
  disjoint_range_union_range fun x t ht => by
    rw [mem_range_originUnknot_iff, originGrow_sq_add_sq]
    rcases ht with rfl | rfl <;> norm_num

/-- **A circle separates the plane.**  A path in the plane, over the times `[1, 2]`, from a
point inside the unit circle to a point outside crosses the unit circle. -/
theorem exists_mem_range_originUnknot {γ : ℝ → ℝ × ℝ} (hγ : ContinuousOn γ (Icc 1 2))
    (h1 : (γ 1).1 ^ 2 + (γ 1).2 ^ 2 < 1) (h2 : 1 < (γ 2).1 ^ 2 + (γ 2).2 ^ 2) :
    ∃ t ∈ Icc (1 : ℝ) 2, γ t ∈ range (originUnknot 0) := by
  have hc : ContinuousOn (fun t => (γ t).1 ^ 2 + (γ t).2 ^ 2) (Icc 1 2) :=
    ((continuous_fst.comp_continuousOn hγ).pow 2).add
      ((continuous_snd.comp_continuousOn hγ).pow 2)
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc
    (show (1 : ℝ) ∈ Icc _ _ from ⟨h1.le, h2.le⟩)
  exact ⟨t, ht, (mem_range_originUnknot_iff _).2 h⟩

end Knot

end
