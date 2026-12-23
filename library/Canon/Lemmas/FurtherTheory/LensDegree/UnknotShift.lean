/-
The numbers of the classes of triangles of the surgeries on the unknot with a negative framing.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.UnknotTriangle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.RankOneShift
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.TranslatePair
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TurnJumps

/-!
# The numbers of the triangles of a negatively framed unknot

The next triangle with the same corners is the translate of the `k`-th by minus the periodic
domain, as its edges run one turn further.  From the multiplicities of both at the basepoint the
Chern class takes the value `l = 2 k + (p mod 2)` on the domain, up to sign, so that the number
`(c₁² - 2 χ - 3 σ) / 4` of the class is `(p - l²) / (4 p)`.

## Main results

* `FloerAnalysis.FramedUnknot.isTranslatedBy_next`: the next triangle is a translate.
* `FloerAnalysis.FramedUnknot.hasShiftedIndex_zero`: the number `μ - 2 n_z` of the first triangles.
* `FloerAnalysis.FramedUnknot.hasTriangleShift_lens`: the number `(c₁² - 2 χ - 3 σ) / 4`.
-/

open scoped Real
open Set HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  HeegaardFloer.PlaneModel

noncomputable section

namespace FloerAnalysis.FramedUnknot

open TriangleModel PlaneTriangle StraightTriangle

variable {p : ℕ}

/-- The class of the `k`-th triangle. -/
def lensTriangle (hp : 0 < p) (k : ℤ) :
    TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC (-p)))
      (SymmetricProductSpace.mk fun _ => proj 0)
      (SymmetricProductSpace.mk fun _ => proj ((π / 2 : ℝ) * Complex.I))
      (SymmetricProductSpace.mk fun _ => lensPoint p k) :=
  (isStraightTriangle hp k).triangleClass

/-- The class of the next triangle with the same corners. -/
def nextTriangle (hp : 0 < p) (k : ℤ) :
    TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC (-p)))
      (SymmetricProductSpace.mk fun _ => proj 0)
      (SymmetricProductSpace.mk fun _ => proj ((π / 2 : ℝ) * Complex.I))
      (SymmetricProductSpace.mk fun _ => lensPoint p k) :=
  (isStraightTriangle_next hp k).triangleClass

/-- The number `μ - 2 n_z` of the first triangles is zero. -/
theorem hasShiftedIndex_zero (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p) :
    HasShiftedIndex point (lensTriangle hp k) 0 :=
  ⟨0, 0, (isStraightTriangle hp k).isTriangleIndex_zero, isTriangleMultiplicity_zero hp h₁ h₂, rfl⟩

/-- The number `μ - 2 n_z` of the next triangles. -/
theorem hasShiftedIndex_next (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p) :
    HasShiftedIndex point (nextTriangle hp k) (-2 * ((2 * k + p + 1) / 2)) :=
  ⟨0, _, (isStraightTriangle_next hp k).isTriangleIndex_zero, isTriangleMultiplicity_next hp h₁ h₂,
    by ring⟩

/-- The height grows by `2 π p` from a triangle to the next with the same corners. -/
theorem height_add (k : ℤ) (p : ℕ) : height (k + p) = height k + p * (2 * π) := by
  simp only [height]
  push_cast
  ring

/-- The `k`-th triangle as a disk of the first symmetric product. -/
def lensDisk (p : ℕ) (k : ℤ) :
    C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
  (torusSym.toHomeomorph : C(Fin 1 → AngleTorus, SymmetricProductSpace AngleTorus 1)).comp
    (disk 0 (height k / p : ℝ) (height k * Complex.I))

/-- The angles of the edges of the `k`-th triangle, up to whole turns. -/
theorem isBoundaryLift_lensDisk (hp : 0 < p) (k m n : ℤ) :
    IsBoundaryLift curveA (lensDisk p k) (-(π / 2)) (π / 2)
      (fun _ t => (triangleDisk (circlePt t)).re * (height k / p)) ∧
    IsBoundaryLift (curveC (-p)) (lensDisk p k) (π / 2) π
      (fun _ t => (triangleDisk (circlePt t)).re * (height k / p) + m * (2 * π)) ∧
    IsBoundaryLift curveB (lensDisk p k) π (3 * π / 2)
      (fun _ t => (triangleDisk (circlePt t)).im * height k + n * (2 * π)) := by
  have hπ := Real.pi_pos
  have h := isStraightTriangle hp k
  have hc : Continuous fun t : ℝ => triangleDisk (circlePt t) :=
    triangleDisk.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  set q : ℝ → AngleTorus := fun t => disk 0 (height k / p : ℝ) (height k * Complex.I) (circlePt t) 0
  have hq : ∀ t : ℝ, diskExtension (lensDisk p k) (Complex.exp (t * Complex.I)) =
      SymmetricProductSpace.mk fun _ => q t := fun t => VietaModel.diskExtension_exp_eq _ t
  have hq1 : ∀ t, (q t).1 = Circle.exp ((triangleDisk (circlePt t)).re * (height k / p)) :=
    fun t => congrArg Circle.exp (by simp [framePoint, triangleDisk_apply])
  have hq2 : ∀ t, (q t).2 = Circle.exp ((triangleDisk (circlePt t)).im * height k) :=
    fun t => congrArg Circle.exp (by simp [framePoint, triangleDisk_apply])
  have edge := fun t => disk_mem_lines 0 (height k / p : ℝ) (height k * Complex.I) (circlePt t)
    (norm_circlePt t)
  have hturn : ∀ (x : ℝ) (j : ℤ), Circle.exp (x + j * (2 * π)) = Circle.exp x := fun x j =>
    Circle.exp_eq_exp.2 ⟨j, rfl⟩
  refine ⟨⟨fun _ => ?_, fun t ht => ?_⟩, ⟨fun _ => ?_, fun t ht => ?_⟩, fun _ => ?_,
    fun t ht => ?_⟩
  · exact ((Complex.continuous_re.comp hc).mul continuous_const).continuousOn
  · obtain ⟨s, hs⟩ := (edge t).1 (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
    have hA : q t ∈ range (curveA 0) := (show q t = _ from hs) ▸ h.first s
    rw [hq]
    refine congrArg _ (funext fun _ => Prod.ext (hq1 t).symm ?_)
    exact (TorusCircles.mem_range_meridianCurve.1 hA).symm
  · exact (((Complex.continuous_re.comp hc).mul continuous_const).add
      continuous_const).continuousOn
  · obtain ⟨s, hs⟩ := (edge t).2.1
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2]⟩)
      (by rw [im_circlePt]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
    have hC : q t ∈ range (curveC (-p) 0) := (show q t = _ from hs) ▸ h.third s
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
    have hB : q t ∈ range (curveB 0) := (show q t = _ from hs) ▸ h.second s
    rw [hq]
    refine congrArg _ (funext fun i => ?_)
    rw [hturn, ← hq2]
    exact Prod.ext (TorusCircles.mem_range_longitudeCurve.1 hB).symm rfl

/-- The angles of the edges of the next triangle start as those of the `k`-th and end one turn
later on the first edge, `p` turns earlier on the second and one turn earlier on the third. -/
theorem hasTurnedLifts (hp : 0 < p) (k : ℤ) :
    HasTurnedLifts curveA curveB (curveC (-p)) (lensDisk p k) (lensDisk p (k + p))
      (fun _ t => (triangleDisk (circlePt t)).re * (height k / p))
      (fun _ t => (triangleDisk (circlePt t)).re * (height k / p) + (0 : ℤ) * (2 * π))
      (fun _ t => (triangleDisk (circlePt t)).im * height k + (0 : ℤ) * (2 * π))
      (fun _ t => (triangleDisk (circlePt t)).re * (height (k + p) / p))
      (fun _ t => (triangleDisk (circlePt t)).re * (height (k + p) / p) + (-1 : ℤ) * (2 * π))
      (fun _ t => (triangleDisk (circlePt t)).im * height (k + p) + (-p : ℤ) * (2 * π))
      (fun _ => 1) (fun _ => -p) (fun _ => -1) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  obtain ⟨a1, c1, b1⟩ := isBoundaryLift_lensDisk hp k 0 0
  obtain ⟨a2, c2, b2⟩ := isBoundaryLift_lensDisk hp (k + p) (-1) (-p)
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
  · simp [e1, height_add]
    field_simp
    ring
  · simp [eI, height_add]
  · simp [e1, height_add]
    field_simp
  · simp [eI]
  · simp [e0']

/-- Transverse families cross. -/
private theorem crosses_of_isTransversePair {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d : ℕ} {g g' : Fin d → Circle → S} (h : IsTransversePair g g') : Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

/-- **The next triangle is the translate** of the `k`-th by minus the periodic domain. -/
theorem isTranslatedBy_next (hp : 0 < p) (k : ℤ) :
    IsTranslatedBy (lensTriangle hp k) (nextTriangle hp k) (-domain (-p)) := by
  have hT := isPointedTriple (-p)
  have ha := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.1.1 hT.2.1.2.1
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  have hu := (isStraightTriangle hp k).isWhitneyTriangle
  have hu' := (isStraightTriangle_next hp k).isWhitneyTriangle
  obtain ⟨R, ⟨ja, jb, jc, hR⟩, k₀, hk⟩ :=
    FloerTheory.NegativeDefinite.exists_isTranslatedBy_of_vertices ha hb hc point
      (lensTriangle hp k) (nextTriangle hp k)
  obtain ⟨f, hf, -⟩ := HS.exists_isTriangleDomain ha hb hc hu
  obtain ⟨f', hf', -⟩ := HS.exists_isTriangleDomain ha hb hc hu'
  have hoff : ∀ q ∈ offTriple curveA curveB (curveC (-p)), q ∉ Manifold3.circleSet curveA ∧
      q ∉ Manifold3.circleSet curveB ∧ q ∉ Manifold3.circleSet (curveC (-p)) := fun q hq => by
    simpa [offTriple, and_assoc] using hq
  have hfam : ∀ {g : Fin 1 → Circle → AngleTorus} {q}, q ∉ Manifold3.circleSet g →
      ∀ i, q ∉ (range ∘ g) i := fun hq i hi => hq (mem_iUnion.2 ⟨i, hi⟩)
  have hff' : ∀ q ∈ offTriple curveA curveB (curveC (-p)), f' q = f q + R q + k₀ := by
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
  have hset : ∀ {g : Fin 1 → Circle → AngleTorus} {q}, (∀ i t, g i t ≠ q) →
      q ∉ Manifold3.circleSet g := fun h hq => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hq
    exact h i t ht
  obtain ⟨-, -, hj⟩ := (hasTurnedLifts hp k).eq_jumps ha hb hc
    (crosses_of_isTransversePair hT.2.2.2.2.1)
    (crosses_of_isTransversePair hT.2.2.2.2.2.2.1) (crosses_of_isTransversePair hT.2.2.2.2.2.1)
    (fun q h1 h2 h3 => hf q (hset h1) (hset h2) (hset h3))
    (fun q h1 h2 h3 => hf' q (hset h1) (hset h2) (hset h3)) hR hff'
  refine ⟨k₀, fun q hq => ?_⟩
  obtain ⟨n, hn, hn'⟩ := hk q hq
  refine ⟨n, hn, ?_⟩
  rwa [eq_mul_domain hR q hq, ← hj, neg_one_mul] at hn'

/-- The index of the triangles is quadratic in the domains. -/
theorem hasQuadraticIndex (m : ℤ) (x y v : SymmetricProductSpace AngleTorus 1) :
    HasQuadraticIndex curveA curveB (curveC m) point x y v :=
  FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos one_pos (isPointedTriple m)

/-- The boundary of minus the periodic domain. -/
theorem hasPeriodicBoundary_neg_domain (m : ℤ) :
    HasPeriodicBoundary curveA curveB (curveC m) point (-domain m) (fun _ => 1) (fun _ => m)
      (fun _ => -1) := by
  have h := (hasPeriodicBoundary_domain m).combination (-1) 0 (hasPeriodicBoundary_domain m)
  convert h using 1 <;> funext i <;> simp

/-- **The value of the Chern class** of the `k`-th triangle on minus the periodic domain. -/
theorem hasTriangleChernPairing_lens (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k)
    (h₂ : 2 * k ≤ p) :
    HasTriangleChernPairing point (lensTriangle hp k) (-domain (-p)) (-(2 * k + p % 2)) := by
  have hQ := hasQuadraticIndex (-p) (SymmetricProductSpace.mk fun _ => proj 0)
    (SymmetricProductSpace.mk fun _ => proj ((π / 2 : ℝ) * Complex.I))
    (SymmetricProductSpace.mk fun _ => lensPoint p k)
  have hb := hasPeriodicBoundary_neg_domain (-p)
  have hb' := hasPeriodicBoundary_domain (-p)
  have hP : IsTriplyPeriodicDomain curveA curveB (curveC (-p)) point (-domain (-p)) := ⟨_, _, _, hb⟩
  have hq : HasIntersectionPairing curveA curveB (curveC (-p)) point (-domain (-p))
      (-domain (-p)) (-p) :=
    ⟨_, _, _, _, _, _, hb, hb, by simp [algebraicIntersection_curveB_curveC]⟩
  have hq' : HasIntersectionPairing curveA curveB (curveC (-p)) point (- -domain (-p))
      (- -domain (-p)) (-p) := by
    rw [neg_neg]
    exact hasIntersectionPairing_domain (-p)
  obtain ⟨ψ₂, t₂⟩ := hQ.exists_translate (lensTriangle hp k) _ hP.neg
  obtain ⟨F₂, f₂⟩ := hQ.exists_index ψ₂
  obtain ⟨L, hadd, -, hL⟩ := hQ.quadratic (lensTriangle hp k)
  have e₁ := hL _ _ _ _ _ hP (isTranslatedBy_next hp k) hq (hasShiftedIndex_zero hp h₁ h₂)
    (hasShiftedIndex_next hp h₁ h₂)
  have e₂ := hL _ _ _ _ _ hP.neg t₂ hq' (hasShiftedIndex_zero hp h₁ h₂) f₂
  have e₃ := hadd _ _ hP hP.neg
  have e₄ := hadd _ _ (hP.add hP.neg) (hP.add hP.neg)
  rw [add_neg_cancel] at e₃
  rw [add_neg_cancel, add_zero] at e₄
  refine ⟨_, ψ₂, _, F₂, isTranslatedBy_next hp k, t₂, hasShiftedIndex_next hp h₁ h₂, f₂, ?_⟩
  omega

/-- **The number `(c₁² - 2 χ - 3 σ) / 4`** of the `k`-th triangle. -/
theorem hasTriangleShift_lens (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p) :
    HasTriangleShift point 1 (lensTriangle hp k) ((p - (2 * k + p % 2 : ℤ) ^ 2) / (4 * p)) := by
  have hp' : (p : ℚ) ≠ 0 := by positivity
  have hT := isPointedTriple (-p)
  have hQ := hasQuadraticIndex (-p) (SymmetricProductSpace.mk fun _ => proj 0)
    (SymmetricProductSpace.mk fun _ => proj ((π / 2 : ℝ) * Complex.I))
    (SymmetricProductSpace.mk fun _ => lensPoint p k)
  have hb := hasPeriodicBoundary_neg_domain (-p)
  have hq : HasIntersectionPairing curveA curveB (curveC (-p)) point (-domain (-p))
      (-domain (-p)) (-p) :=
    ⟨_, _, _, _, _, _, hb, hb, by simp [algebraicIntersection_curveB_curveC]⟩
  have h := FloerTheory.NegativeDefinite.hasTriangleShift_of_null ((isTwoHandleTriple_iff _ _).2 rfl)
    hQ (FloerTheory.AbsoluteGrading.hasFreeSides_of_isPointedTriple hT)
    ((isTripleSignature_iff _ _).2 (by rw [Int.sign_neg, Int.sign_natCast_of_ne_zero hp.ne'])) hq
    (by simpa using hp)
    (hasTriangleChernPairing_lens hp h₁ h₂) fun T hT' => ?_
  · convert h using 1
    push_cast
    field_simp
    ring
  · obtain ⟨ja, jb, jc, hj⟩ := id hT'
    have hD := hj.combination 1 (jc 0) hb
    have hz : ∀ q ∈ offTriple curveA curveB (curveC (-p)),
        ((1 : ℤ) • T - (-jc 0) • (-domain (-p))) q = 0 := fun q hq => by
      simp [eq_mul_domain hj q hq]
    have hDe : (1 : ℤ) • T - (-jc 0) • (-domain (-p)) = (1 : ℤ) • T + jc 0 • (-domain (-p)) := by
      rw [neg_smul, sub_neg_eq_add]
    refine ⟨1, -jc 0, one_ne_zero, ?_, ?_⟩
    · obtain ⟨L, hadd, hcongr, hL⟩ := hQ.exists_pairing (lensTriangle hp k)
      have hDp : IsTriplyPeriodicDomain curveA curveB (curveC (-p)) point
          ((1 : ℤ) • T - (-jc 0) • (-domain (-p))) := hDe ▸ ⟨_, _, _, hD⟩
      have h0 : IsTriplyPeriodicDomain curveA curveB (curveC (-p)) point 0 := by
        simpa using hT'.combination 0 0 hT'
      have e := hadd 0 0 h0 h0
      rw [add_zero] at e
      exact (hL _ hDp 0).2 (by rw [hcongr _ _ hDp h0 hz]; omega)
    · rw [hDe]
      refine ⟨_, _, _, _, _, _, hb, hD, ?_⟩
      simp

end FloerAnalysis.FramedUnknot
