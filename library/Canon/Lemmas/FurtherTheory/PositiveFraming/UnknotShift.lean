/-
The number of a class of triangles of the surgery on the unknot with the framing one.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.UnknotShift
import Canon.Lemmas.FurtherTheory.PositiveFraming.ChernSquare
import Canon.Lemmas.FurtherTheory.PositiveFraming.ReversedTriangle

/-!
# The triangles of the unknot with the framing one

Two triangles between the circles `y = 0`, `x = 0` and `y = x + π / 2` of the torus of two angles
have the same corners, avoid the basepoint and cover the plane with the opposite orientation, so
that `μ - 2 n_z` is `-1` for both.  They differ by the generator of the periodic domains, of square
`1`.  Hence the first Chern class takes the value `-1` on it, its square is `1`, and the number
`(c₁² - 2 χ - 3 σ) / 4` of the cobordism with the signature `1` is `-1`.

## Main results

* `FloerAnalysis.HasTurnedLifts.exists_isTranslatedBy`: the turns of the edges give the domain by
  which two triangles differ.
* `FloerAnalysis.HasQuadraticIndex.hasTriangleChernPairing`: the value of the first Chern class from
  the indices of two triangles.
* `FloerAnalysis.FramedUnknot.hasTriangleChernSquare_unit`: the square.
* `FloerAnalysis.FramedUnknot.hasTriangleShift_unit`: the number `(c₁² - 2 χ - 3 σ) / 4`.
-/

open scoped Real
open Set HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  HeegaardFloer.PlaneModel

noncomputable section

namespace FloerAnalysis

section General

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

/-- **The turns of the edges are the boundary of the difference** of two triangles. -/
theorem HasTurnedLifts.exists_isTranslatedBy (hT : IsPointedTriple a b c z)
    {u u' : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hu' : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u')
    {va vc vb va' vc' vb' : Fin d → ℝ → ℝ} {ma mb mc : Fin d → ℤ}
    (H : HasTurnedLifts a b c u u' va vc vb va' vc' vb' ma mb mc) :
    ∃ R, HasPeriodicBoundary a b c z R ma mb mc ∧
      IsTranslatedBy (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
        (torus (range ∘ c)) x y v) (Quot.mk _ ⟨u', hu'⟩) R := by
  have ha : IsCurveFamily a := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hb : IsCurveFamily b := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hc : IsCurveFamily c :=
    Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  have hab : Crosses a b := fun i j s t e h0 =>
    hT.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  have hac : Crosses a c := fun i j s t e h0 =>
    hT.2.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  have hbc : Crosses b c := fun i j s t e h0 =>
    hT.2.2.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  obtain ⟨R, ⟨ja, jb, jc, hR⟩, k₀, hk⟩ :=
    FloerTheory.NegativeDefinite.exists_isTranslatedBy_of_vertices ha hb hc z
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
        (torus (range ∘ c)) x y v) (Quot.mk _ ⟨u', hu'⟩)
  obtain ⟨f, hf, -⟩ := HS.exists_isTriangleDomain ha hb hc hu
  obtain ⟨f', hf', -⟩ := HS.exists_isTriangleDomain ha hb hc hu'
  have hoff : ∀ q ∈ offTriple a b c, q ∉ Manifold3.circleSet a ∧
      q ∉ Manifold3.circleSet b ∧ q ∉ Manifold3.circleSet c := fun q hq => by
    simpa [offTriple, and_assoc] using hq
  have hfam : ∀ {g : Fin d → Circle → S} {q}, q ∉ Manifold3.circleSet g →
      ∀ i, q ∉ (range ∘ g) i := fun hq i hi => hq (mem_iUnion.2 ⟨i, hi⟩)
  have hff' : ∀ q ∈ offTriple a b c, f' q = f q + R q + k₀ := by
    intro q hq
    obtain ⟨q1, q2, q3⟩ := hoff q hq
    obtain ⟨n, hn, hn'⟩ := hk q hq
    have e1 : n = f q :=
      (existsUnique_isTriangleMultiplicity (hfam q1) (hfam q2) (hfam q3) _).unique hn
        ((isTriangleMultiplicity_mk_iff (hfam q1) (hfam q2) (hfam q3) hu).2 (hf q q1 q2 q3))
    have e2 : n + R q + k₀ = f' q :=
      (existsUnique_isTriangleMultiplicity (hfam q1) (hfam q2) (hfam q3) _).unique
        hn' ((isTriangleMultiplicity_mk_iff (hfam q1) (hfam q2) (hfam q3) hu').2 (hf' q q1 q2 q3))
    rw [← e2, e1]
  have hset : ∀ {g : Fin d → Circle → S} {q}, (∀ i t, g i t ≠ q) →
      q ∉ Manifold3.circleSet g := fun h hq => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hq
    exact h i t ht
  obtain ⟨rfl, rfl, rfl⟩ := H.eq_jumps ha hb hc hab hbc hac
    (fun q h1 h2 h3 => hf q (hset h1) (hset h2) (hset h3))
    (fun q h1 h2 h3 => hf' q (hset h1) (hset h2) (hset h3)) hR hff'
  exact ⟨R, hR, k₀, hk⟩

/-- **The value of the first Chern class** on the domain of square `k` by which two triangles
differ. -/
theorem HasQuadraticIndex.hasTriangleChernPairing (hQ : HasQuadraticIndex a b c z x y v)
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {P : S → ℤ} {k F F' : ℤ} (h : IsTranslatedBy ψ ψ' P) (hk : HasIntersectionPairing a b c z P P k)
    (hF : HasShiftedIndex z ψ F) (hF' : HasShiftedIndex z ψ' F') :
    HasTriangleChernPairing z ψ P (F' - F - k) := by
  have hP := hk.isTriplyPeriodicDomain.1
  have hk' : HasIntersectionPairing a b c z (-P) (-P) k := by
    obtain ⟨_, _, _, _, _, _, h₁, h₂, rfl⟩ := hk
    have h₁' := h₁.combination (-1) 0 h₁
    have h₂' := h₂.combination (-1) 0 h₂
    rw [show (-1 : ℤ) • P + (0 : ℤ) • P = -P by simp] at h₁' h₂'
    exact ⟨_, _, _, _, _, _, h₁', h₂', by simp⟩
  obtain ⟨ψ₂, t₂⟩ := hQ.exists_translate ψ _ hP.neg
  obtain ⟨F₂, f₂⟩ := hQ.exists_index ψ₂
  obtain ⟨L, hadd, -, hL⟩ := hQ.quadratic ψ
  have e₁ := hL _ _ _ _ _ hP h hk hF hF'
  have e₂ := hL _ _ _ _ _ hP.neg t₂ hk' hF f₂
  have e₃ := hadd _ _ hP hP.neg
  have e₄ := hadd _ _ (hP.add hP.neg) (hP.add hP.neg)
  rw [add_neg_cancel] at e₃
  rw [add_neg_cancel, add_zero] at e₄
  exact ⟨ψ', ψ₂, _, _, h, t₂, hF', f₂, by omega⟩

end General

namespace FramedUnknot

open TriangleModel PlaneTriangle StraightTriangle

/-- **The triangles of the unknot with the framing one**, with the corners on the circles `x = 0`
and `y = 0` in the other order. -/
theorem isStraightTriangle_unit (k : ℤ) :
    IsStraightTriangle (range (curveB 0)) (range (curveA 0)) (range (curveC 1 0)) (proj 0)
      (proj (-(π / 2 : ℝ))) (proj ((π / 2 : ℝ) * Complex.I)) 0 (height k * Complex.I)
      (-height k : ℝ) where
  first t := proj_mem_curveB.2 (by simp)
  second t := proj_mem_curveA.2 (by simp)
  third t := proj_mem_curveC.2 (Circle.exp_eq_one.2 ⟨k, by
    simp
    rw [height]
    ring⟩)
  proj_left := rfl
  proj_top := Prod.ext (Circle.exp_eq_exp.2 ⟨-k, by
    simp [height]
    ring⟩) (by simp [proj, AngleTorus.mk])
  proj_right := Prod.ext (by simp [proj, AngleTorus.mk]) (by simp [proj, AngleTorus.mk, exp_height])
  pos := by
    have h := height_ne_zero k
    have e : ((starRingEnd ℂ) (height k * Complex.I) * ((-height k : ℝ) : ℂ)).im =
        height k ^ 2 := by
      simp
      ring
    rw [e]
    positivity

/-- The class of the `k`-th triangle. -/
def unitTriangle (k : ℤ) :
    TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC 1))
      (SymmetricProductSpace.mk fun _ => proj 0)
      (SymmetricProductSpace.mk fun _ => proj ((π / 2 : ℝ) * Complex.I))
      (SymmetricProductSpace.mk fun _ => proj (-(π / 2 : ℝ))) :=
  (isStraightTriangle_unit k).reversedClass

/-- The number `μ - 2 n_z` of the two smallest triangles is `-1`. -/
theorem hasShiftedIndex_unit {k : ℤ} (hk : k = 0 ∨ k = -1) :
    HasShiftedIndex point (unitTriangle k) (-1) := by
  have hπ := Real.pi_pos
  refine ⟨-1, 0, (isStraightTriangle_unit k).isTriangleIndex_reversedClass,
    (isStraightTriangle_unit k).isTriangleMultiplicity_reversedClass fun a h₁ h₂ h₃ h => ?_, rfl⟩
  have e₁ : Circle.exp (-(a.re * height k)) = Circle.exp π := by
    have := congrArg Prod.fst h
    simpa [proj, AngleTorus.mk, point, framePoint] using this
  have e₂ : Circle.exp (a.im * height k) = Circle.exp π := by
    have := congrArg Prod.snd h
    simpa [proj, AngleTorus.mk, point, framePoint] using this
  obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 e₁
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 e₂
  have hi' : a.re * (4 * k + 1) = -(2 + 4 * i) :=
    mul_right_cancel₀ hπ.ne' (by rw [height] at hi; linear_combination -2 * hi)
  have hj' : a.im * (4 * k + 1) = 2 + 4 * j :=
    mul_right_cancel₀ hπ.ne' (by rw [height] at hj; linear_combination 2 * hj)
  rcases hk with rfl | rfl
  · have h₄ : (0 : ℝ) ≤ 2 + 4 * j ∧ (2 + 4 * j : ℝ) ≤ 1 := by
      norm_num at hj'
      constructor <;> linarith
    have h₅ : 0 ≤ 2 + 4 * j ∧ 2 + 4 * j ≤ 1 := by exact_mod_cast h₄
    omega
  · have h₄ : (0 : ℝ) ≤ 2 + 4 * i ∧ (2 + 4 * j : ℝ) ≤ 0 ∧ (4 * i - 4 * j : ℝ) ≤ 3 := by
      norm_num at hi' hj'
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    have h₅ : 0 ≤ 2 + 4 * i ∧ 2 + 4 * j ≤ 0 ∧ 4 * i - 4 * j ≤ 3 := by exact_mod_cast h₄
    omega

/-- The `k`-th triangle as a disk of the first symmetric product. -/
def unitDisk (k : ℤ) : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
  (torusSym.toHomeomorph : C(Fin 1 → AngleTorus, SymmetricProductSpace AngleTorus 1)).comp
    (disk 0 (-height k : ℝ) (height k * Complex.I))

/-- The angles of the edges of the `k`-th triangle, up to whole turns. -/
theorem isBoundaryLift_unitDisk (k m n : ℤ) :
    IsBoundaryLift curveA (unitDisk k) (-(π / 2)) (π / 2)
      (fun _ t => (triangleDisk (circlePt t)).re * -height k) ∧
    IsBoundaryLift (curveC 1) (unitDisk k) (π / 2) π
      (fun _ t => (triangleDisk (circlePt t)).re * -height k + m * (2 * π)) ∧
    IsBoundaryLift curveB (unitDisk k) π (3 * π / 2)
      (fun _ t => (triangleDisk (circlePt t)).im * height k + n * (2 * π)) := by
  have hπ := Real.pi_pos
  have h := isStraightTriangle_unit k
  have hc : Continuous fun t : ℝ => triangleDisk (circlePt t) :=
    triangleDisk.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  set q : ℝ → AngleTorus := fun t => disk 0 (-height k : ℝ) (height k * Complex.I) (circlePt t) 0
  have hq : ∀ t : ℝ, diskExtension (unitDisk k) (Complex.exp (t * Complex.I)) =
      SymmetricProductSpace.mk fun _ => q t := fun t => VietaModel.diskExtension_exp_eq _ t
  have hq1 : ∀ t, (q t).1 = Circle.exp ((triangleDisk (circlePt t)).re * -height k) :=
    fun t => congrArg Circle.exp (by simp [framePoint, triangleDisk_apply])
  have hq2 : ∀ t, (q t).2 = Circle.exp ((triangleDisk (circlePt t)).im * height k) :=
    fun t => congrArg Circle.exp (by simp [framePoint, triangleDisk_apply])
  have edge := fun t => disk_mem_lines 0 (-height k : ℝ) (height k * Complex.I) (circlePt t)
    (norm_circlePt t)
  have hturn : ∀ (x : ℝ) (j : ℤ), Circle.exp (x + j * (2 * π)) = Circle.exp x := fun x j =>
    Circle.exp_eq_exp.2 ⟨j, rfl⟩
  refine ⟨⟨fun _ => ?_, fun t ht => ?_⟩, ⟨fun _ => ?_, fun t ht => ?_⟩, fun _ => ?_,
    fun t ht => ?_⟩
  · exact ((Complex.continuous_re.comp hc).mul continuous_const).continuousOn
  · obtain ⟨s, hs⟩ := (edge t).1 (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
    have hA : q t ∈ range (curveA 0) := (show q t = _ from hs) ▸ h.second s
    rw [hq]
    refine congrArg _ (funext fun _ => Prod.ext (hq1 t).symm ?_)
    exact (TorusCircles.mem_range_meridianCurve.1 hA).symm
  · exact (((Complex.continuous_re.comp hc).mul continuous_const).add
      continuous_const).continuousOn
  · obtain ⟨s, hs⟩ := (edge t).2.1
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2]⟩)
      (by rw [im_circlePt]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
    have hC : q t ∈ range (curveC 1 0) := (show q t = _ from hs) ▸ h.third_swap s
    rw [hq]
    refine congrArg _ (funext fun i => ?_)
    rw [hturn, ← hq1]
    exact Prod.ext rfl (TorusCircles.mem_range_graphCurve.1 hC).symm
  · exact (((Complex.continuous_im.comp hc).mul continuous_const).add
      continuous_const).continuousOn
  · obtain ⟨s, hs⟩ := (edge t).2.2
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1], ht.2⟩)
      (by rw [im_circlePt, show Real.sin t = -Real.sin (t - π) by simp [Real.sin_sub_pi]]
          exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
            (by linarith [ht.2])))
    have hB : q t ∈ range (curveB 0) := (show q t = _ from hs) ▸ h.first s
    rw [hq]
    refine congrArg _ (funext fun i => ?_)
    rw [hturn, ← hq2]
    exact Prod.ext (TorusCircles.mem_range_longitudeCurve.1 hB).symm rfl

/-- The angles of the edges of the second triangle start as those of the first and end one turn
later on the first and the last edge and one turn earlier on the edge between them. -/
theorem hasTurnedLifts_unit :
    HasTurnedLifts curveA curveB (curveC 1) (unitDisk 0) (unitDisk (-1))
      (fun _ t => (triangleDisk (circlePt t)).re * -height 0)
      (fun _ t => (triangleDisk (circlePt t)).re * -height 0 + (0 : ℤ) * (2 * π))
      (fun _ t => (triangleDisk (circlePt t)).im * height 0 + (0 : ℤ) * (2 * π))
      (fun _ t => (triangleDisk (circlePt t)).re * -height (-1))
      (fun _ t => (triangleDisk (circlePt t)).re * -height (-1) + (-1 : ℤ) * (2 * π))
      (fun _ t => (triangleDisk (circlePt t)).im * height (-1) + (1 : ℤ) * (2 * π))
      (fun _ => 1) (fun _ => 1) (fun _ => -1) := by
  obtain ⟨a1, c1, b1⟩ := isBoundaryLift_unitDisk 0 0 0
  obtain ⟨a2, c2, b2⟩ := isBoundaryLift_unitDisk (-1) (-1) 1
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  have e0 : triangleDisk (circlePt (-(π / 2))) = 0 := by
    rw [triangleDisk_apply, coe_circlePt, exp_neg_pi_div_two_mul_I, h0]
  have e0' : triangleDisk (circlePt (3 * π / 2)) = 0 := by
    rw [triangleDisk_apply, coe_circlePt, exp_three_pi_div_two_mul_I, h0]
  have e1 : triangleDisk (circlePt (π / 2)) = 1 := by
    rw [triangleDisk_apply, coe_circlePt_pi_div_two, h1]
  have eI : triangleDisk (circlePt π) = Complex.I := by
    rw [triangleDisk_apply, coe_circlePt, Complex.exp_pi_mul_I, hI]
  refine ⟨a1, c1, b1, a2, c2, b2, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun _ => ?_⟩
  · simp [e0]
  · simp [e1, height]
    ring
  · simp [eI, height]
    ring
  · simp [e1, height]
    ring
  · simp [eI]
  · simp [e0']

/-- **The value of the first Chern class** of the smaller triangle on a generator `R` of the
periodic domains, of square one. -/
theorem exists_hasTriangleChernPairing_unit : ∃ R : AngleTorus → ℤ,
    HasIntersectionPairing curveA curveB (curveC 1) point R R 1 ∧
    (∀ T, IsTriplyPeriodicDomain curveA curveB (curveC 1) point T → ∃ r : ℤ,
      ∀ p ∈ offTriple curveA curveB (curveC 1), T p = r * R p) ∧
    HasTriangleChernPairing point (unitTriangle 0) R (-1) := by
  obtain ⟨R, hR, ht⟩ := hasTurnedLifts_unit.exists_isTranslatedBy (isPointedTriple 1)
    (isStraightTriangle_unit 0).isWhitneyTriangle_reversed
    (isStraightTriangle_unit (-1)).isWhitneyTriangle_reversed
  have h1 : HasIntersectionPairing curveA curveB (curveC 1) point R R 1 :=
    ⟨_, _, _, _, _, _, hR, hR, by simp [algebraicIntersection_curveB_curveC]⟩
  refine ⟨R, h1, fun T hT => ?_, (hasQuadraticIndex 1 _ _ _).hasTriangleChernPairing ht h1
    (hasShiftedIndex_unit (Or.inl rfl)) (hasShiftedIndex_unit (Or.inr rfl))⟩
  obtain ⟨ja, jb, jc, h⟩ := hT
  exact ⟨-jc 0, fun p hp => by simp [eq_mul_domain h p hp, eq_mul_domain hR p hp]⟩

/-- **The square of the first Chern class** of the smaller triangle is `1`. -/
theorem hasTriangleChernSquare_unit (q : ℚ) :
    HasTriangleChernSquare point (unitTriangle 0) q ↔ q = 1 := by
  obtain ⟨R, h1, hspan, hl⟩ := exists_hasTriangleChernPairing_unit
  simpa using (isPointedTriple 1).hasTriangleChernSquare_iff one_pos h1 one_ne_zero
    (fun T hT => (hspan T hT).elim fun r hr => ⟨1, r, one_ne_zero, fun p hp => by
      rw [one_mul, hr p hp]⟩) hl q

/-- **The number `(c₁² - 2 χ - 3 σ) / 4`** of the smaller triangle of the unknot with the framing
one is `-1`. -/
theorem hasTriangleShift_unit (r : ℚ) :
    HasTriangleShift point 1 (unitTriangle 0) r ↔ r = -1 := by
  constructor
  · rintro ⟨-, q, σ, hq, hσ, rfl⟩
    rw [(hasTriangleChernSquare_unit q).1 hq, (isTripleSignature_iff 1 σ).1 hσ]
    norm_num
  · rintro rfl
    exact ⟨(isTwoHandleTriple_iff 1 1).2 rfl, 1, 1, (hasTriangleChernSquare_unit 1).2 rfl,
      (isTripleSignature_iff 1 1).2 rfl, by norm_num⟩

end FramedUnknot

end FloerAnalysis
