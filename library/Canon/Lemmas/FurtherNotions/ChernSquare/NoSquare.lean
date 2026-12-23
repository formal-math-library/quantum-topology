/-
Classes of triangles of the unknot with the framing zero, with and without a square of the first
Chern class.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.TorusTranslate
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.FurtherNotions.ChernSquare.BigonLoop
import Canon.Lemmas.FurtherNotions.ChernSquare.EndLoop

/-!
# A class of triangles without a square of the first Chern class

On the torus of two angles the circles `y = 0` and `x = π / 2` with the wave `y = sin x` are the
triple of the unknot with the framing zero.  The circle and the wave bound two bigons, whose
difference `P` generates the periodic domains and has the square zero.

With the basepoint in the lower bigon the first Chern class of every class of triangles has the
value `-2` on `P`, so it is not torsion on the end `(a, c)`, and it has no square.  With the
basepoint outside both bigons the value is `0` and the square is `0`.

## Main results

* `FurtherNotions.ChernSquare.isTwoHandleTriple_iff`: the triple has one component.
* `FurtherNotions.ChernSquare.nonempty_triangleClass`: half of the upper bigon is a class of triangles.
* `FurtherNotions.ChernSquare.exists_generator`: the domain and the values of the first Chern class.
* `FurtherNotions.ChernSquare.not_hasTriangleChernSquare_inside`,
  `FurtherNotions.ChernSquare.hasTriangleChernSquare_point`: the square.
-/

open scoped Manifold Real Topology
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.TorusTranslate
open FloerAnalysis.FramedUnknot FloerAnalysis.TorusCircles

noncomputable section

namespace FurtherNotions.ChernSquare

/-- The points off the circles. -/
theorem mem_offTriple {p : AngleTorus} : p ∈ offTriple curveA dual wave ↔
    p ∉ range (curveA 0) ∧ p ∉ range (dual 0) ∧ p ∉ range (wave 0) := by
  simp only [offTriple, circleSet_fin_one, mem_compl_iff, mem_union, not_or, and_assoc]

/-- **The circles are a pointed triple**, with any basepoint off them. -/
theorem isPointedTriple {z : AngleTorus} (hz : z ∈ offTriple curveA dual wave) :
    IsPointedTriple curveA dual wave z := by
  obtain ⟨h, ha, hb, hc, h'⟩ := TorusTranslate.isPointedTriple.swap
  simp only [offTriple, mem_compl_iff, mem_union, not_or] at hz
  exact ⟨h, ⟨ha.1, ha.2.1, ha.2.2.1, hz.1.1⟩, ⟨hb.1, hb.2.1, hb.2.2.1, hz.1.2⟩,
    ⟨hc.1, hc.2.1, hc.2.2.1, hz.2⟩, h'⟩

/-- The wave meets the line `x = π / 2` in one point. -/
theorem inter_dual_wave :
    range (dual 0) ∩ range (wave 0) = {AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp 1)} := by
  ext p
  rw [mem_inter_iff, dual, mem_range_longitudeCurve, mem_singleton_iff]
  have h : ∀ q : AngleTorus, q ∈ range (wave 0) ↔ q.2 = Circle.exp (q.1 : ℂ).im := fun q =>
    mem_range_graphCurve
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩
    refine Prod.ext h1 (h2.trans ?_)
    rw [h1, wave_exp, Real.sin_pi_div_two]
    rfl
  · rintro rfl
    refine ⟨rfl, ?_⟩
    show Circle.exp 1 = Circle.exp ((Circle.exp (π / 2) : Circle) : ℂ).im
    rw [wave_exp, Real.sin_pi_div_two]

/-- **The triple has one component**, and no other number. -/
theorem isTwoHandleTriple_iff {z : AngleTorus} (hz : z ∈ offTriple curveA dual wave) (n : ℕ) :
    IsTwoHandleTriple curveA dual wave z n ↔ n = 1 := by
  have hcard : (range (dual 0) ∩ range (wave 0)).ncard = 1 := by
    rw [inter_dual_wave, ncard_singleton]
  constructor
  · rintro ⟨-, σ, L, rfl, -, -, hnot⟩
    have h0 : (0 : Fin 1) ∈ L := by
      by_contra h
      have h2 := (hnot 0 h).1
      rw [Subsingleton.elim (σ 0) 0, hcard] at h2
      omega
    rw [show L = Finset.univ from Finset.eq_univ_of_forall fun i => Subsingleton.elim 0 i ▸ h0]
    rfl
  · rintro rfl
    exact ⟨isPointedTriple hz, 1, Finset.univ, rfl, fun i j hj => absurd (Subsingleton.elim _ _) hj,
      fun i _ => Subsingleton.elim 0 i ▸ hcard, fun i hi => absurd (Finset.mem_univ i) hi⟩

/-- The line `x = 3 π / 2` does not meet the line `x = π / 2`. -/
theorem mk_notMem_dual (u : Circle) :
    AngleTorus.mk (Circle.exp (3 * π / 2)) u ∉ range (dual 0) := fun h => by
  have h' : Circle.exp (3 * π / 2) = Circle.exp (π / 2) := mem_range_longitudeCurve.1 h
  rw [show 3 * π / 2 = π / 2 + π by ring, Circle.exp_add, mul_eq_left] at h'
  exact exp_pi_ne_one h'

/-- The point between the circle and the wave is off the circles. -/
theorem inside_mem_offTriple : inside ∈ offTriple curveA dual wave := by
  have hπ := Real.pi_gt_three
  refine mem_offTriple.2 ⟨fun h => ?_, mk_notMem_dual _, mk_notMem_wave (by norm_num) ?_⟩
  · have := eq_zero_of_exp_eq_one (by norm_num [abs_lt]; linarith) (mem_range_meridianCurve.1 h)
    norm_num at this
  · norm_num [abs_lt]
    linarith

/-- The point `(π, π)` is off the circles. -/
theorem point_mem_offTriple : point ∈ offTriple curveA dual wave := by
  obtain ⟨-, ha, hb, hc, -⟩ := TorusTranslate.isPointedTriple
  rintro ((h | h) | h)
  exacts [hb.2.2.2 h, ha.2.2.2 h, hc.2.2.2 h]

/-- The unordered family of one point with given angles. -/
def single (s t : ℝ) : SymmetricProductSpace AngleTorus 1 :=
  SymmetricProductSpace.mk fun _ => AngleTorus.mk (Circle.exp s) (Circle.exp t)

/-- A point of the torus of the circle `y = 0`. -/
theorem mk_curveA (t : ℝ) :
    SymmetricProductSpace.mk (fun k => curveA k (Circle.exp t)) = single t 0 :=
  congrArg _ (funext fun _ => by simp [curveA, meridianCurve])

/-- A point of the torus of the wave. -/
theorem mk_wave (t : ℝ) :
    SymmetricProductSpace.mk (fun k => wave k (Circle.exp t)) = single t (Real.sin t) :=
  congrArg _ (funext fun _ => Prod.ext rfl (wave_exp t))

/-- **Half of the upper bigon is a class of triangles.** -/
theorem nonempty_triangleClass : Nonempty (TriangleClass (torus (range ∘ curveA))
    (torus (range ∘ dual)) (torus (range ∘ wave)) (single (π / 2) 0) (single (π / 2) 1)
    (single 0 0)) := by
  obtain ⟨-, ha, hb, hc, -⟩ := isPointedTriple point_mem_offTriple
  refine (Surgery.exists_triangleClass_of_arcs (S := AngleTorus) (x := single (π / 2) 0)
    (y := single (π / 2) 1) (v := single 0 0) Surface.isOfType_torus (Or.inr ⟨rfl, le_rfl⟩)
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1)
    (sa := fun _ => π / 2) (ea := fun _ => 0)
    (sb := fun _ => 1) (eb := fun _ => 0) (sc := fun _ => 0) (ec := fun _ => π / 2) (mk_curveA _)
    (mk_curveA _) ((mk_wave 0).trans (by rw [Real.sin_zero]))
    ((mk_wave _).trans (by rw [Real.sin_pi_div_two])) rfl rfl
    fun g Ha Hb Hc hHa hHb hHc => ?_).elim fun ψ _ => ⟨ψ⟩
  -- a lift of the map to the plane
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (g.comp ⟨AngleTorus.proj, AngleTorus.continuous_proj⟩) 0 _ (Circle.exp_arg _)
  have hlift : ∀ (c : Circle → AngleTorus) {p : ℝ → ℂ}, Continuous p →
      (∀ t, AngleTorus.proj (p t) = c (Circle.exp t)) →
      Surgery.IsCircleLift g c fun t => G (p t) := fun c _ hp h =>
    ⟨G.continuous.comp hp, fun t => (congrFun hG _).trans (congrArg g (h t))⟩
  have ea := (hHa 0).sub_eq_sub (hlift (curveA 0) (p := fun t => t) (by fun_prop) fun t => by
    simp [AngleTorus.proj, curveA, meridianCurve]) (π / 2) 0
  have eb := (hHb 0).sub_eq_sub (hlift (dual 0) (p := fun t => (π / 2 : ℝ) + t * Complex.I)
    (by fun_prop) fun t => by simp [AngleTorus.proj, dual, longitudeCurve]) 1 0
  have ec := (hHc 0).sub_eq_sub (hlift (wave 0) (p := fun t => t + (Real.sin t : ℝ) * Complex.I)
    (by fun_prop) fun t => Prod.ext (by simp [AngleTorus.proj, AngleTorus.mk, wave, graphCurve])
      ((by simp [AngleTorus.proj, AngleTorus.mk, -Complex.ofReal_sin] : _ = _).trans
        (wave_exp t).symm)) 0 (π / 2)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  simp at ea eb ec
  linarith

/-- The corner `(0, 0)` lies on the tori of the circle and the wave. -/
theorem single_zero_mem : single 0 0 ∈ torus (range ∘ curveA) ∩ torus (range ∘ wave) :=
  ⟨⟨_, fun _ => mem_range_self _, mk_curveA 0⟩,
    _, fun _ => mem_range_self _, (mk_wave 0).trans (by rw [Real.sin_zero])⟩

/-- **The generator of the periodic domains** is the difference `f` of the two bigons, less its
value at the basepoint `z`.  It has the square zero and the first Chern class the value `-2 f z` on
it. -/
theorem exists_generator : ∃ f : AngleTorus → ℤ, f inside = 1 ∧ f point = 0 ∧
    ∀ z ∈ offTriple curveA dual wave,
      HasPeriodicBoundary curveA dual wave z (fun p => f p - f z) (fun _ => -1) 0 (fun _ => 1) ∧
      HasIntersectionPairing curveA dual wave z (fun p => f p - f z) (fun p => f p - f z) 0 ∧
      ∀ (x θ : SymmetricProductSpace AngleTorus 1) (ψ : TriangleClass (torus (range ∘ curveA))
        (torus (range ∘ dual)) (torus (range ∘ wave)) x θ (single 0 0)) (l : ℤ),
        HasTriangleChernPairing z ψ (fun p => f p - f z) l ↔ l = -2 * f z := by
  obtain ⟨γ, f, hf, hμ, h1, h0, hj, hj'⟩ := exists_loop single_zero_mem.1 single_zero_mem.2
  refine ⟨f, h1, h0, fun z hz => ?_⟩
  have hT := isPointedTriple hz
  obtain ⟨ja, jc, hP⟩ := exists_hasPeriodicBoundary_of_loop (b := dual) (z := z)
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1) hf
  have hjump : ∀ {c : Circle → AngleTorus} {T : Set AngleTorus} {t : ℝ} {k m : ℤ},
      HasCircleJump (fun p => f p - f z) T c k → c (Circle.exp t) ∉ T → HasJump f c t m → k = m :=
    fun {c T t k m} h ht h' => by
      refine HasJump.unique (f := f) (c := c) (θ := t) ?_ h'
      filter_upwards [h _ ht] with r hr
      simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg,
        sub_sub_sub_cancel_right] using hr
  have hπ := Real.pi_gt_three
  have h2 : curveA 0 (Circle.exp (3 * π / 2)) ∉ range (wave 0) := fun h =>
    mk_notMem_wave (y := 0) (by norm_num) (by rw [zero_add, abs_one]; linarith)
      (by rwa [Circle.exp_zero])
  have h3 : wave 0 (Circle.exp (3 * π / 2)) ∉ range (curveA 0) := fun h => by
    have h' : Circle.exp ((Circle.exp (3 * π / 2) : Circle) : ℂ).im = 1 :=
      mem_range_meridianCurve.1 h
    rw [wave_exp, show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two] at h'
    have := eq_zero_of_exp_eq_one (by rw [abs_neg, abs_one]; linarith) h'
    norm_num at this
  have hA : ja = fun _ => -1 := funext fun i => by
    obtain rfl := Subsingleton.elim 0 i
    refine hjump (hP.2.2.1 0) ?_ (hj _ h2)
    rw [otherCircles_fin_one, circleSet_fin_one, circleSet_fin_one]
    exact fun h => h.elim (mk_notMem_dual _) h2
  have hC : jc = fun _ => 1 := funext fun i => by
    obtain rfl := Subsingleton.elim 0 i
    refine hjump (hP.2.2.2.2 0) ?_ (hj' _ h3)
    rw [otherCircles_fin_one, circleSet_fin_one, circleSet_fin_one]
    exact fun h => h.elim h3 (mk_notMem_dual _)
  subst hA hC
  refine ⟨hP, ⟨_, _, _, _, _, _, hP, hP, by simp⟩, fun x θ ψ l => ?_⟩
  rw [hasTriangleChernPairing_iff_of_loop hT one_pos hf hμ]
  ring_nf

variable {x θ : SymmetricProductSpace AngleTorus 1} {ψ : TriangleClass (torus (range ∘ curveA))
  (torus (range ∘ dual)) (torus (range ∘ wave)) x θ (single 0 0)}

/-- **No square**: with the basepoint between the circle and the wave no number is the square of
the first Chern class. -/
theorem not_hasTriangleChernSquare_inside (q : ℚ) : ¬ HasTriangleChernSquare inside ψ q := by
  obtain ⟨γ, f, hf, hμ, h1, -⟩ := exists_loop single_zero_mem.1 single_zero_mem.2
  exact not_hasTriangleChernSquare_of_loop (isPointedTriple inside_mem_offTriple) one_pos hf hμ
    (by rw [h1]; decide) q

/-- The circle `y = 0` crosses the line `x = π / 2` once. -/
theorem algebraicIntersection_curveA_dual : algebraicIntersection (curveA 0) (dual 0) = 1 := by
  have hset : {p : Circle × Circle | curveA 0 p.1 = dual 0 p.2} = {(Circle.exp (π / 2), 1)} := by
    ext p
    constructor
    · intro h
      have h1 : p.1 = Circle.exp (π / 2) :=
        congrArg Prod.fst (show curveA 0 p.1 = dual 0 p.2 from h)
      have h2 : (1 : Circle) = p.2 := congrArg Prod.snd (show curveA 0 p.1 = dual 0 p.2 from h)
      exact Prod.ext h1 h2.symm
    · rintro rfl
      rfl
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign, curveA, dual,
    velocity_longitudeCurve, velocity_meridianCurve]
  simp

/-- The line `x = π / 2` crosses the wave once. -/
theorem algebraicIntersection_dual_wave : algebraicIntersection (dual 0) (wave 0) = -1 := by
  have hset : {p : Circle × Circle | dual 0 p.1 = wave 0 p.2} =
      {(Circle.exp 1, Circle.exp (π / 2))} := by
    have hw : Circle.exp ((Circle.exp (π / 2) : Circle) : ℂ).im = Circle.exp 1 := by
      rw [wave_exp, Real.sin_pi_div_two]
    ext p
    constructor
    · intro h
      have h1 : Circle.exp (π / 2) = p.2 := congrArg Prod.fst (show dual 0 p.1 = wave 0 p.2 from h)
      have h2 : p.1 = Circle.exp (p.2 : ℂ).im :=
        congrArg Prod.snd (show dual 0 p.1 = wave 0 p.2 from h)
      exact Prod.ext (by rw [h2, ← h1, hw]) h1.symm
    · rintro rfl
      exact Prod.ext rfl hw.symm
  rw [algebraicIntersection, hset, finsum_mem_singleton, crossingSign, velocity_wave, dual,
    velocity_longitudeCurve]
  simp

/-- **The square is zero**, and no other number, with the basepoint outside the bigons. -/
theorem hasTriangleChernSquare_point (q : ℚ) : HasTriangleChernSquare point ψ q ↔ q = 0 := by
  obtain ⟨f, -, h0, hf⟩ := exists_generator
  obtain ⟨hP, hPP, hl⟩ := hf point point_mem_offTriple
  have hT := isPointedTriple point_mem_offTriple
  have hQ := FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos (x := x) (y := θ) (v := single 0 0)
    one_pos hT
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
  suffices h : HasTriangleChernSquare point ψ 0 from ⟨fun h' => h'.unique hT h, fun e => e ▸ h⟩
  refine ⟨_, 1, 0, one_pos, hPP, fun R pR => ?_, by simp⟩
  obtain ⟨ja, jb, jc, hR⟩ := pR
  -- the domain is a multiple of the generator
  have hd := hR.combination 1 (-jc 0) hP
  have e₁ := hT.sum_boundary_left hd 0
  have e₂ := hT.sum_boundary_middle hd 0
  simp only [Fin.sum_univ_one, algebraicIntersection_swap (curveA 0) (dual 0),
    algebraicIntersection_curveA_dual, algebraicIntersection_dual_wave,
    TorusTranslate.algebraicIntersection_eq_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at e₁ e₂
  have hz : HasPeriodicBoundary curveA dual wave point
      ((1 : ℤ) • R + (-jc 0) • fun p => f p - f point) 0 0 0 := by
    convert hd using 1 <;> funext i <;> obtain rfl := Subsingleton.elim 0 i <;> simp <;> linarith
  have e₃ := hQ.mul_pairing (m := 1) (r := jc 0) ((hL R ⟨_, _, _, hR⟩ _).2 rfl)
    ((hl x θ ψ _).2 rfl) ⟨_, _, _, hR⟩ ⟨_, _, _, hP⟩ fun p hp => by
      have := hT.eq_zero_of_boundary_zero hz p hp
      simp at this ⊢
      linarith
  rw [h0, mul_zero, mul_zero, one_mul] at e₃
  exact ⟨0, e₃ ▸ (hL R ⟨_, _, _, hR⟩ _).2 rfl, _, _, _, _, _, _, hP, hR, by simp⟩

end FurtherNotions.ChernSquare

end
