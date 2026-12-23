/-
The Chern pairing of a class of triangles from the pass numbers of its first edge.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.FirstEdge
import Canon.Lemmas.FurtherNotions.TriangleChern.ChernFormula
import Canon.Lemmas.FurtherNotions.TriangleChern.PathJump
import Canon.Lemmas.FurtherNotions.TriangleChern.PushCrossing

/-!
# The Chern pairing from the pass numbers of the first edge

The first edge of a triangle is a path of tuples on the first family of circles.  The Chern pairing
of the class of the triangle with a triply periodic domain is read from the values of the domain at
the start of the edge and from the number of times that the edge, pushed to the right, passes
through the circles of the third family.

## Main results

* `FloerAnalysis.TriangleSpinClass.exists_chern_formula_of_first_edge`: the formula by pushes.
* `FloerAnalysis.TriangleSpinClass.eventually_tupleSum_push_sub`: the values beside a vertex.
* `FloerAnalysis.TriangleSpinClass.eventually_chern_eq_passNumber`: the formula by pass numbers.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField FloerTheory.NegativeDefinite FurtherNotions.TriangleChern
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- **Full turns against arcs are pass numbers**, from base points off the curves of the arcs. -/
theorem turnBox_eq_neg_sum_passNumber {m n : ℕ} {f : S → S} (hf : Continuous f)
    {e : Fin m → Circle → S} (he : ∀ k, Continuous (e k)) {g : Fin n → Circle → S}
    (hg : ∀ l, Continuous (g l)) {α : Fin n → ℝ → ℝ} (hα : ∀ l, Continuous (α l)) {x₀ : Fin m → ℝ}
    (hbase : ∀ k l w, f (g l w) ≠ e k (Circle.exp (x₀ k)))
    (h₀ : ∀ k l w, f (g l (Circle.exp (α l 0))) ≠ e k w)
    (h₁ : ∀ k l w, f (g l (Circle.exp (α l 1))) ≠ e k w) (j : Fin m → ℤ) :
    turnBox f e g j x₀ (fun l => α l 0) (fun l => α l 1) =
      -(((∑ k, j k * passNumber
        (fun x => SymmetricProductSpace.mk fun l => f (g l (Circle.exp (α l x))))
        (fun _ => loopAt (e k) 0) : ℤ) : ℂ) * (2 * π * Complex.I)) := by
  set p : Fin n → ℝ → S := fun l x => f (g l (Circle.exp (α l x))) with hp
  have hpc : ∀ l, Continuous (p l) := fun l =>
    hf.comp ((hg l).comp (Circle.exp.continuous.comp (hα l)))
  have hk : ∀ k, ((passNumber (fun x => SymmetricProductSpace.mk fun l => p l x)
      (fun _ => loopAt (e k) 0) : ℤ) : ℂ) * (2 * π * Complex.I) =
        -∑ l, pairIncrement (e k ∘ Circle.exp) ((f ∘ g l) ∘ Circle.exp) (x₀ k) (x₀ k + 2 * π)
          (α l 0) (α l 1) := fun k => by
    have hloop : ContinuousOn (fun z : ℝ × ℝ => loopAt (e k) 0 z.2) (Icc 0 1 ×ˢ Icc 0 1) :=
      ((continuous_loopAt (he k) 0).comp continuous_snd).continuousOn
    have e₃ : passNumber (fun x => SymmetricProductSpace.mk fun l => p l x)
        (fun _ => loopAt (e k) 0) =
        ∑ l, passNumber (fun x => single (p l x)) fun _ => loopAt (e k) (x₀ k) := by
      rw [passNumber_mk (fun l => (hpc l).continuousOn) hloop (fun _ _ => loopAt_zero_eq _ 0)
        (fun l t _ e' => h₀ k l _ e'.symm) fun l t _ e' => h₁ k l _ e'.symm]
      exact Finset.sum_congr rfl fun l _ => passNumber_loopAt (he k)
        (IND.continuous_single (hpc l)).continuousOn
        (fun w hw => h₀ k l w (mem_points_single.1 hw).symm)
        (fun w hw => h₁ k l w (mem_points_single.1 hw).symm) 0 (x₀ k)
    rw [e₃, Int.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [passNumber_single_mul (hpc l) (he k) (fun x => hbase k l _) (h₀ k l) (h₁ k l)]
    have hγ : Continuous ((f ∘ g l) ∘ Circle.exp) := (hf.comp (hg l)).comp Circle.exp.continuous
    have hδ : Continuous (e k ∘ Circle.exp) := (he k).comp Circle.exp.continuous
    have hturn : e k (Circle.exp (x₀ k + 2 * π)) = e k (Circle.exp (x₀ k)) := by
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    have e₄ := pairIncrement_comp (a := 0) (b := 1) (c := x₀ k) (d' := x₀ k + 2 * π) hγ hδ
      (hα l) (β := id) continuous_id (fun x => ⟨hbase k l _, fun e => hbase k l _ (e.trans hturn)⟩)
      fun t => ⟨h₀ k l _, h₁ k l _⟩
    rw [Function.comp_id] at e₄
    refine e₄.trans (pairIncrement_swap hδ hγ ?_)
    rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
    exacts [(h₀ k l _).symm, (h₁ k l _).symm, (hbase k l _).symm,
      fun e => hbase k l _ (e.symm.trans hturn)]
  rw [turnBox, Int.cast_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hk k
  push_cast at this ⊢
  linear_combination (j k : ℂ) * this

variable {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z : S}

/-- **The Chern pairing by pushes of the first edge**: the value of the domain at the pushes of the
start of the edge and the full turns of the third family against the pushed edge. -/
theorem exists_chern_formula_of_first_edge (h : IsPointedTriple a b c z) {V σ : S → ℂ}
    (hV : IsContinuousField V) {sa sb sc : Fin d → ℝ} (hPa : PointsTo a sa V)
    (hPb : PointsTo b sb V) (hPc : PointsTo c sc V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {va : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) :
    ∃ x₀ : Fin d → ℝ, (∀ k, c k (Circle.exp (x₀ k)) ∈ points v) ∧
      ∃ ε > 0, ∀ s : ℝ, s ≠ 0 → |s| < ε → ∀ (P : S → ℤ) (ja jb jc : Fin d → ℤ),
      HasPeriodicBoundary a b c z P ja jb jc → ∀ l : ℤ,
      HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l →
      ((4 * l : ℤ) : ℂ) * (2 * π * Complex.I) =
        ((4 * ∑ k, pushedValue Φ s P (a k (Circle.exp (va k (-(π / 2))))) : ℤ) : ℂ) *
          (2 * π * Complex.I) -
        4 * (turnBox (Φ s) c a jc x₀ (fun k => va k (-(π / 2))) (fun k => va k (π / 2)) +
          turnBox (Φ (-s)) c a jc x₀ (fun k => va k (-(π / 2))) fun k => va k (π / 2)) +
        eulerValue a b c V σ Z sgn P ja jb jc := by
  have hI : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hstart : Complex.arg (vertexShiftFun (vertexShiftFun
      (Complex.exp ((π / 2 : ℝ) * Complex.I)))) = -(π / 2) := by
    rw [hI, vertexShiftFun_vertices.1, vertexShiftFun_vertices.2.1, Complex.arg_neg_I]
  have hend : Complex.arg (vertexShiftFun (vertexShiftFun (Complex.exp (π * Complex.I)))) =
      π / 2 := by
    rw [Complex.exp_pi_mul_I, vertexShiftFun_vertices.2.1, vertexShiftFun_vertices.2.2,
      Complex.arg_I]
  have hoff : offTriple b c a = offTriple a b c := (offTriple_rotate b c a).symm
  have hu' := hu.rotate.rotate
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := b) (b := c) (c := a) hu'
  obtain ⟨vc, hvc⟩ : ∃ vc, IsBoundaryLift c (rotateTriangle (rotateTriangle u)) π (3 * π / 2) vc :=
    exists_isBoundaryLift h.2.2.2.1.isCurveFamily (hedge 2 (by omega))
  obtain ⟨ε, hε, H⟩ := exists_chern_formula (isPointedTriple_rotate h) hV hPb hPc hPa hΦ hσ hzero
    hsgn (fun q hq => hoff ▸ hZoff q hq) hu' hvc (isBoundaryLift_rotateTriangle hva)
  refine ⟨fun k => vc k π, fun k => ?_, ε, hε, fun s hs hsε P ja jb jc hP l hl => ?_⟩
  · have e := hvc.2 π (left_mem_Icc.2 (by linarith [Real.pi_pos]))
    rw [Complex.exp_pi_mul_I, (diskExtension_vertices hu').2.1] at e
    exact e ▸ mem_points_mk.2 ⟨k, rfl⟩
  · have H' := H s hs hsε P jb jc ja (FloerTheory.AbsoluteGrading.hasPeriodicBoundary_comm₂₃
      (FloerTheory.AbsoluteGrading.hasPeriodicBoundary_comm₁₂ hP)) l
      (hasTriangleChernPairing_rotateClass (isPointedTriple_rotate (isPointedTriple_rotate h))
        (hasTriangleChernPairing_rotateClass h hl))
    rw [hstart, hend] at H'
    refine H'.trans ?_
    simp only [eulerValue]
    ring

/-- **Pushing the curve or the tuples**: a path of tuples passes through a circle pushed forwards as
often as the path, pushed backwards, passes through the circle. -/
theorem eventually_passNumber_comp_push_eq {g : Fin d → Circle → S} (hg : IsCurveFamily g)
    {V : S → ℂ} {Φ : ℝ → S → S} (hΦ : IsPush Φ V) {sg : Fin d → ℝ} (hPg : PointsTo g sg V) {n : ℕ}
    {T : ℝ → SymmetricProductSpace S n} (hT : Continuous T) : ∀ᶠ r in 𝓝[≠] (0 : ℝ), ∀ k,
      passNumber T (fun _ => loopAt (Φ r ∘ g k) 0) =
        passNumber (fun x => map (Φ (-r)) (T x)) fun _ => loopAt (g k) 0 := by
  have hpt : ∀ A : SymmetricProductSpace S n, ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ points A,
      PushApart Φ {p} (⋃ k, range (g k)) r := fun A =>
    (eventually_all_finite (points A).finite_toSet).2 fun p _ =>
      eventually_pushApart_point hΦ hg hPg p
  filter_upwards [nhdsWithin_le_nhds (hpt (T 0)), nhdsWithin_le_nhds (hpt (T 1)),
    self_mem_nhdsWithin] with r h₀ h₁ hr k
  have hr0 : r ≠ 0 := hr
  have hoff : ∀ {A : SymmetricProductSpace S n}, (∀ p ∈ points A,
      PushApart Φ {p} (⋃ k, range (g k)) r) → ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ u,
      Φ ((1 - ρ) * r) (g k u) ∉ points (map (Φ (-(ρ * r))) A) := by
    intro A hA ρ hρ u hu
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 (points_map (Φ (-(ρ * r))) A ▸ hu)
    refine hA p hp _ _ ?_ ?_ ?_ (fun h => hr0 (by linarith [h.1, h.2])) p rfl _
      (mem_iUnion.2 ⟨k, mem_range_self u⟩) e
    · rw [abs_neg, abs_mul, abs_of_nonneg hρ.1]
      exact mul_le_of_le_one_left (abs_nonneg r) hρ.2
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hρ.2)]
      exact mul_le_of_le_one_left (abs_nonneg r) (by linarith [hρ.1])
    · nlinarith [mul_nonneg hρ.1 (sub_nonneg.2 hρ.2), mul_self_nonneg r]
  have hfam : IsClosedFamily (Icc 0 1 ×ˢ Icc 0 1) (fun z : ℝ × ℝ => map (Φ (-(z.2 * r))) (T z.1))
      fun z => loopAt (Φ ((1 - z.2) * r) ∘ g k) 0 :=
    ⟨((continuous_map_push hΦ).comp (f := fun z : ℝ × ℝ => (-(z.2 * r), T z.1))
        (by fun_prop)).continuousOn,
      (hΦ.continuous.comp (f := fun a : (ℝ × ℝ) × ℝ => ((1 - a.1.2) * r,
        loopAt (g k) 0 a.2)) (((continuous_const.sub (continuous_snd.comp continuous_fst)).mul
          continuous_const).prodMk ((continuous_loopAt (hg.continuous k) 0).comp
            continuous_snd))).continuousOn, fun _ _ => loopAt_zero_eq _ 0⟩
  have key := passNumber_eq_of_homotopy hfam (fun ρ hρ t _ => hoff h₀ ρ hρ _)
    fun ρ hρ t _ => hoff h₁ ρ hρ _
  have h0 : ∀ A : SymmetricProductSpace S n, map (Φ 0) A = A := fun A =>
    (map_congr fun p _ => hΦ.apply_zero p).trans (map_id' A)
  have h0' : Φ 0 ∘ g k = g k := funext fun u => hΦ.apply_zero _
  simpa [h0, h0'] using key

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The ends of the first edge of a triangle lie on the tori of the families that meet there. -/
theorem mem_torus_of_isWhitneyTriangle
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u) :
    (x ∈ torus (range ∘ a) ∧ x ∈ torus (range ∘ b)) ∧
      v ∈ torus (range ∘ a) ∧ v ∈ torus (range ∘ c) := by
  obtain ⟨hfx, -, hfv⟩ := diskExtension_vertices hu
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  have eA : ∀ t ∈ Icc (-(π / 2)) (π / 2), diskExtension u (Complex.exp (t * Complex.I)) ∈
    torus (range ∘ a) := hedge 0 (by omega)
  have eC : ∀ t ∈ Icc (π / 2) π, diskExtension u (Complex.exp (t * Complex.I)) ∈
    torus (range ∘ c) := hedge 1 (by omega)
  have eB : ∀ t ∈ Icc π (3 * π / 2), diskExtension u (Complex.exp (t * Complex.I)) ∈
    torus (range ∘ b) := hedge 2 (by omega)
  have hpi := Real.pi_pos
  have e₁ := eA _ (left_mem_Icc.2 (by linarith))
  have e₂ := eA _ (right_mem_Icc.2 (by linarith))
  have e₃ := eB _ (right_mem_Icc.2 (by linarith))
  have e₄ := eC _ (left_mem_Icc.2 (by linarith))
  rw [ModelDisk.exp_neg_pi_div_two_mul_I, hfx] at e₁
  rw [ModelDisk.exp_pi_div_two_mul_I', hfv] at e₂ e₄
  rw [ModelDisk.exp_three_pi_div_two_mul_I, hfx] at e₃
  exact ⟨⟨e₁, e₃⟩, e₂, e₄⟩

omit [Nonempty S] in
/-- The points of a tuple on the first two families of a pointed triple are off the third. -/
theorem ne_of_mem_points (h : IsPointedTriple a b c z) (hxa : x ∈ torus (range ∘ a))
    (hxb : x ∈ torus (range ∘ b)) : ∀ p ∈ points x, ∀ k w, c k w ≠ p := fun p hp k w e => by
  obtain ⟨q, hq, rfl⟩ := hxa
  obtain ⟨q', hq', e'⟩ := hxb
  obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
  obtain ⟨j, hj⟩ := mem_points_mk.1 (e' ▸ hp)
  exact (h.2.2.2.2.2.2.2.subset ⟨⟨mem_iUnion.2 ⟨i, hq i⟩, mem_iUnion.2 ⟨j, hj ▸ hq' j⟩⟩,
    mem_iUnion.2 ⟨k, w, e⟩⟩ : q i ∈ (∅ : Set S))

/-- **The values of a domain on both sides of a vertex**: from the right to the left of the first
vertex of a triangle they increase by the boundary of the domain on the first two families. -/
theorem eventually_tupleSum_push_sub (h : IsPointedTriple a b c z) {V : S → ℂ}
    (hPa : PointsTo a (fun _ => 1) V) (hPb : PointsTo b (fun _ => 1) V)
    (hPc : PointsTo c (fun _ => 1) V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hxa : x ∈ torus (range ∘ a)) (hxb : x ∈ torus (range ∘ b)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (P : S → ℤ) (ja jb jc : Fin d → ℤ),
      HasPeriodicBoundary a b c z P ja jb jc →
      tupleSum P (map (Φ s) x) - tupleSum P (map (Φ (-s)) x) = ∑ k, ja k + ∑ k, jb k := by
  have ha := h.2.1.isCurveFamily
  have hb := h.2.2.1.isCurveFamily
  have hc := h.2.2.2.1.isCurveFamily
  have hleft : ∀ {e : Fin d → Circle → S}, PointsTo e (fun _ => 1) V →
      ∀ k t, 0 < (conj (velocity (e k) t) * V (e k t)).im := fun he k t => by simpa using he k t
  have hfin := (points x).finite_toSet
  obtain ⟨ε, hε, hsmall⟩ := exists_isSmallTime hΦ ha hb hc hPa hPb hPc hfin
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε), self_mem_nhdsWithin]
    with s hsε hs P ja jb jc hP
  have hs0 : (0 : ℝ) < s := hs
  have habs : |s| = s := abs_of_pos hs0
  have hsm := hsmall s hs0.ne' (by simpa using hsε)
  have hoff : ∀ r, r ≠ 0 → |r| ≤ s → ∀ p ∈ points (map (Φ r) x), p ∈ offTriple a b c := by
    intro r hr0 hr p hp hp'
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 (points_map (Φ r) x ▸ hp)
    have hp'' : Φ r q ∈ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) :=
      union_assoc (⋃ k, range (a k)) _ _ ▸ hp'
    exact hsm.points.symm.ne hΦ.apply_zero hr0 (habs.symm ▸ hr) hp'' hq rfl
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, |(2 * t - 1) * s| ≤ s := fun t ht => by
    rw [abs_mul, habs]
    exact mul_le_of_le_one_left hs0.le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  set L : ℝ → SymmetricProductSpace S d := fun t => map (Φ ((2 * t - 1) * s)) x with hL
  have hLc : Continuous L := (continuous_map_push hΦ).comp (f := fun t : ℝ => ((2 * t - 1) * s, x))
    (by fun_prop)
  have hL₀ : L 0 = map (Φ (-s)) x := by simp [hL]
  have hL₁ : L 1 = map (Φ s) x := by norm_num [hL]
  let Q : Path (map (Φ (-s)) x) (map (Φ s) x) :=
    { toFun := fun t => L t, continuous_toFun := hLc.comp continuous_subtype_val,
      source' := hL₀, target' := hL₁ }
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1, Q.extend t = L t := fun t ht => Q.extend_apply ht
  have hne₀ : ∀ p ∈ points (map (Φ (-s)) x), p ∈ offTriple a b c :=
    hoff _ (neg_ne_zero.2 hs0.ne') (by rw [abs_neg, habs])
  have hne₁ : ∀ p ∈ points (map (Φ s) x), p ∈ offTriple a b c := hoff _ hs0.ne' habs.le
  have key := sum_passNumber_eq_tupleSum_sub h hu hP Q hne₀ hne₁
  have hcongr : ∀ {g : Circle → S}, Continuous g → (∀ p ∈ offTriple a b c, ∀ w, g w ≠ p) →
      passNumber Q.extend (fun _ => loopAt g 0) = passNumber L fun _ => loopAt g 0 := by
    intro g hg hgoff
    refine passNumber_congr ⟨hLc.continuousOn,
      ((continuous_loopAt hg 0).comp continuous_snd).continuousOn, fun _ _ => loopAt_zero_eq _ 0⟩
      (fun t _ ht => ?_) (fun t _ ht => ?_) hQ fun _ _ _ _ => rfl
    · exact hgoff _ (hne₀ _ (hL₀ ▸ ht)) _ rfl
    · exact hgoff _ (hne₁ _ (hL₁ ▸ ht)) _ rfl
  have hpa : ∀ k, passNumber Q.extend (fun _ => loopAt (a k) 0) = 1 := fun k =>
    (hcongr (ha.continuous k) fun p hp w e => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, w, e⟩)))).trans
      (passNumber_lines ha hΦ (hleft hPa) hs0 hsm.first hxa k)
  have hpb : ∀ k, passNumber Q.extend (fun _ => loopAt (b k) 0) = 1 := fun k =>
    (hcongr (hb.continuous k) fun p hp w e => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, w, e⟩)))).trans
      (passNumber_lines hb hΦ (hleft hPb) hs0 hsm.second hxb k)
  have hxc := ne_of_mem_points h hxa hxb
  have hpc : ∀ k, passNumber Q.extend (fun _ => loopAt (c k) 0) = 0 := fun k => by
    rw [hcongr (hc.continuous k) fun p hp w e => hp (Or.inr (mem_iUnion.2 ⟨k, w, e⟩))]
    refine passNumber_eq_zero ⟨hLc.continuousOn,
      ((continuous_loopAt (hc.continuous k) 0).comp continuous_snd).continuousOn,
      fun _ _ => loopAt_zero_eq _ 0⟩ fun t ht w _ hw => ?_
    obtain h' | h' := eq_or_ne ((2 * t - 1) * s) 0
    · rw [hL] at hw
      simp only [h'] at hw
      rw [(map_congr fun p _ => hΦ.apply_zero p).trans (map_id' x)] at hw
      exact hxc _ hw k _ rfl
    · exact hoff _ h' (hline t ht) _ hw (Or.inr (mem_iUnion.2 ⟨k, _, rfl⟩))
  simp only [hpa, hpb, hpc, mul_one, mul_zero, Finset.sum_const_zero, add_zero] at key
  exact key.symm

/-- **The Chern pairing from the pass numbers of the first edge.**  The first edge of a triangle is
a path of tuples.  Four times the Chern pairing is the Euler term of the domain plus four times the
sum of its boundary on the first two families, of twice its values at the start of the edge pushed
to the right, and of its boundary on the third family times one more than twice the number of times
that the edge, pushed to the right, passes through the circles. -/
theorem eventually_chern_eq_passNumber (h : IsPointedTriple a b c z) {V σ : S → ℂ}
    (hV : IsContinuousField V) (hPa : PointsTo a (fun _ => 1) V) (hPb : PointsTo b (fun _ => 1) V)
    (hPc : PointsTo c (fun _ => 1) V) {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {va : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (P : S → ℤ) (ja jb jc : Fin d → ℤ),
      HasPeriodicBoundary a b c z P ja jb jc → ∀ l : ℤ,
      HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l →
      ((4 * l : ℤ) : ℂ) * (2 * π * Complex.I) = eulerValue a b c V σ Z sgn P ja jb jc +
        ((4 * (2 * ∑ k, P (Φ (-s) (a k (Circle.exp (va k (-(π / 2)))))) + ∑ k, ja k + ∑ k, jb k +
          ∑ k, jc k * (2 * passNumber (fun t => SymmetricProductSpace.mk fun l =>
            a l (Circle.exp (va l (π * t - π / 2)))) (fun _ => loopAt (Φ s ∘ c k) 0) + 1)) : ℤ) :
              ℂ) * (2 * π * Complex.I) := by
  have ha := h.2.1.isCurveFamily
  have hb := h.2.2.1.isCurveFamily
  have hc := h.2.2.2.1.isCurveFamily
  have hVc : ∀ k t, 0 < (conj (velocity (c k) t) * V (c k t)).im := fun k t => by
    simpa using hPc k t
  -- the edge
  have h01 : -(π / 2) ≤ π / 2 := ModelDisk.neg_pi_div_two_le_pi_div_two
  set α : Fin d → ℝ → ℝ := fun l t =>
    IccExtend h01 (fun t : Icc (-(π / 2)) (π / 2) => va l t) (π * t - π / 2) with hα
  have hαc : ∀ l, Continuous (α l) := fun l =>
    ((hva.1 l).domRestrict.Icc_extend').comp (by fun_prop)
  have hαe : ∀ l, ∀ t ∈ Icc (0 : ℝ) 1, α l t = va l (π * t - π / 2) := fun l t ht =>
    IccExtend_of_mem _ _ ⟨by nlinarith [ht.1, Real.pi_pos], by nlinarith [ht.2, Real.pi_pos]⟩
  have hα₀ : ∀ l, α l 0 = va l (-(π / 2)) := fun l => by rw [hαe l 0 (by simp)]; simp
  have hα₁ : ∀ l, α l 1 = va l (π / 2) := fun l => by
    rw [hαe l 1 (by simp), mul_one, sub_half]
  set T : ℝ → SymmetricProductSpace S d := fun t =>
    SymmetricProductSpace.mk fun k => a k (Circle.exp (α k t)) with hT
  have hTc : Continuous T := SymmetricProductSpace.mk.continuous.comp (continuous_pi fun k =>
    (ha.continuous k).comp (Circle.exp.continuous.comp (hαc k)))
  obtain ⟨hfx, -, hfv⟩ := diskExtension_vertices hu
  have hT₀ : T 0 = x := by
    have e := hva.2 _ (left_mem_Icc.2 h01)
    rw [ModelDisk.exp_neg_pi_div_two_mul_I, hfx] at e
    simpa only [hT, hα₀] using e
  have hT₁ : T 1 = v := by
    have e := hva.2 _ (right_mem_Icc.2 h01)
    rw [ModelDisk.exp_pi_div_two_mul_I', hfv] at e
    simpa only [hT, hα₁] using e
  obtain ⟨⟨hxa, hxb⟩, hva', hvc⟩ := mem_torus_of_isWhitneyTriangle hu
  have hxc : ∀ p ∈ points (T 0), ∀ k w, c k w ≠ p := by
    rw [hT₀]
    exact ne_of_mem_points h hxa hxb
  obtain ⟨x₀, hx₀, ε, hε, hform⟩ := exists_chern_formula_of_first_edge h hV hPa hPb hPc hΦ hσ hzero
    hsgn hZoff hu hva
  have hfin : {p | p ∈ points x ∨ p ∈ points v}.Finite :=
    (points x).finite_toSet.union (points v).finite_toSet
  obtain ⟨ε', hε', hsmall⟩ := exists_isSmallTime hΦ ha hb hc hPa hPb hPc hfin
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε),
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hε'), self_mem_nhdsWithin,
    eventually_tupleSum_push_sub h hPa hPb hPc hΦ hu hxa hxb,
    eventually_passNumber_push_eq hc hΦ hVc hTc hxc (hT₁ ▸ hvc),
    nhdsWithin_mono 0 (fun r (hr : 0 < r) => hr.ne')
      (eventually_passNumber_comp_push_eq hc hΦ hPc hTc)]
    with s hsε hsε' hs hsum hpass hloop P ja jb jc hP l hl
  have hs0 : (0 : ℝ) < s := hs
  have hsm := hsmall s hs0.ne' (by simpa using hsε')
  have hbox : ∀ r, r ≠ 0 → |r| = |s| →
      turnBox (Φ r) c a jc x₀ (fun k => va k (-(π / 2))) (fun k => va k (π / 2)) =
        -(((∑ k, jc k * passNumber (fun t => map (Φ r) (T t)) (fun _ => loopAt (c k) 0) : ℤ) : ℂ) *
          (2 * π * Complex.I)) := by
    intro r hr0 hr
    have e := turnBox_eq_neg_sum_passNumber (f := Φ r)
      (hΦ.continuous.comp (Continuous.prodMk_right r)) hc.continuous ha.continuous hαc (x₀ := x₀)
      (fun k l w e => ?_) (fun k l w e => ?_) (fun k l w e => ?_) jc
    · simp only [hα₀, hα₁] at e
      rw [e]
      simp only [hT, map_mk]
      rfl
    · obtain ⟨q, hq, rfl⟩ := hva'
      obtain ⟨i, hi⟩ := mem_points_mk.1 (hx₀ k)
      exact hsm.first.ne hΦ.apply_zero hr0 hr.le (mem_iUnion.2 ⟨i, hi ▸ hq i⟩)
        (mem_iUnion.2 ⟨l, mem_range_self w⟩) e.symm
    · exact hsm.points.symm.ne hΦ.apply_zero hr0 hr.le
        (Or.inr (Or.inr (mem_iUnion.2 ⟨k, mem_range_self w⟩)))
        (Or.inl (hT₀ ▸ mem_points_mk.2 ⟨l, rfl⟩)) e.symm
    · exact hsm.points.symm.ne hΦ.apply_zero hr0 hr.le
        (Or.inr (Or.inr (mem_iUnion.2 ⟨k, mem_range_self w⟩)))
        (Or.inr (hT₁ ▸ mem_points_mk.2 ⟨l, rfl⟩)) e.symm
  have hoff : ∀ {A : SymmetricProductSpace S d}, A = x ∨ A = v → ∀ k w, Φ s (c k w) ∉ points A :=
    fun hA k w hw => hsm.points.ne hΦ.apply_zero hs0.ne' le_rfl
      (by rcases hA with rfl | rfl; exacts [Or.inl hw, Or.inr hw])
      (Or.inr (Or.inr (mem_iUnion.2 ⟨k, mem_range_self w⟩))) rfl
  have hcongr : ∀ k, passNumber (fun t => SymmetricProductSpace.mk fun l =>
      a l (Circle.exp (va l (π * t - π / 2)))) (fun _ => loopAt (Φ s ∘ c k) 0) =
      passNumber (fun t => map (Φ (-s)) (T t)) fun _ => loopAt (c k) 0 := fun k => by
    refine (passNumber_congr (Δ := fun _ => loopAt (Φ s ∘ c k) 0) ⟨hTc.continuousOn,
        ((continuous_loopAt ((hΦ.continuous.comp (Continuous.prodMk_right s)).comp
          (hc.continuous k)) 0).comp continuous_snd).continuousOn,
        fun _ _ => loopAt_zero_eq _ 0⟩ (fun t _ => hoff (Or.inl hT₀) k _)
      (fun t _ => hoff (Or.inr hT₁) k _) (fun t ht => ?_) fun _ _ _ _ => rfl).trans (hloop k)
    simp only [hT, hαe _ t ht]
  have hpush : ∑ k, pushedValue Φ s P (a k (Circle.exp (va k (-(π / 2))))) =
      tupleSum P (map (Φ s) (T 0)) + ∑ k, P (Φ (-s) (a k (Circle.exp (va k (-(π / 2)))))) := by
    simp only [hT, map_mk, tupleSum_mk, pushedValue, Finset.sum_add_distrib, hα₀, Function.comp_def]
  rw [hform s hs0.ne' (by simpa using hsε) P ja jb jc hP l hl, hbox s hs0.ne' rfl,
    hbox (-s) (neg_ne_zero.2 hs0.ne') (abs_neg s), hpush]
  have e := hsum P ja jb jc hP
  have e' : tupleSum P (map (Φ (-s)) x) =
      ∑ k, P (Φ (-s) (a k (Circle.exp (va k (-(π / 2)))))) := by
    simp only [← hT₀, hT, map_mk, tupleSum_mk, hα₀, Function.comp_def]
  rw [hT₀, show tupleSum P (map (Φ s) x) = ∑ k, P (Φ (-s) (a k (Circle.exp (va k (-(π / 2)))))) +
    (∑ k, ja k + ∑ k, jb k) by rw [← e']; linarith]
  simp only [hcongr, hpass]
  have e₁ : ∀ N : Fin d → ℤ, ∑ k, jc k * (2 * N k + 1) =
      ∑ k, jc k * (N k + 1) + ∑ k, jc k * N k := fun N => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e₁]
  push_cast
  ring

end FloerAnalysis.TriangleSpinClass

end
