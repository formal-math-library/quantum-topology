/-
Torsion between two systems with a non-singular intersection matrix.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Shift
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Proofs.Torsion
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopTorsion
import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle
import Canon.Lemmas.FloerAnalysis.CLS.Domain

/-!
# Torsion at the far vertex of a dual step

Let `b` and `c` be dual and let the intersection matrix of `a` against `c` be non-singular.  A
periodic domain of the triple without boundary on `b` is zero, so splicing a disc of the pair
`(a, c)` moves a class of triangles by a multiple of the surface alone and the disc has
`μ = 2 n_z`, in every positive genus.  If the matrix of `a` against `b` is non-singular and the
discs of `(a, c)` at the far vertex have `μ = 2 n_z`, the square of the Chern class exists,
whatever the matrix of `a` against `c`.

## Main results

* `FloerTheory.AbsoluteGrading.eq_zero_of_no_middle_jump`: the domains.
* `FloerTheory.AbsoluteGrading.isTorsionAt_of_dual`: the generators of `(a, c)` have torsion.
* `FloerTheory.AbsoluteGrading.exists_chernSquare_of_far`: the square.
-/

open scoped Manifold ContDiff Matrix
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
  FloerTheory.NegativeDefinite

noncomputable section

namespace FloerTheory.AbsoluteGrading

open GradingAgreement (IsDualPair)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- The first two families of a triple may be interchanged. -/
theorem isPointedTriple_comm₁₂ (h : IsPointedTriple a b c z) : IsPointedTriple b a c z := by
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, ht⟩ := h
  refine ⟨hS, hb, ha, hc, fun i j s t e he => hab j i t s e.symm ?_, hbc, hac,
    by rwa [inter_comm (Manifold3.circleSet b) (Manifold3.circleSet a)]⟩
  rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap, he, neg_zero]

/-- **A periodic domain without boundary on the middle family is zero**, when the last family is
dual to it and has non-singular intersection matrix with the first. -/
theorem eq_zero_of_no_middle_jump (hT : IsPointedTriple a b c z) (h : IsDualPair b c)
    (hac : (intersectionMatrix a c).det ≠ 0) {P : S → ℤ} {ja jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja 0 jc) : ja = 0 ∧ jc = 0 := by
  classical
  have := hT.1.compactSpace
  have hs := sum_smul_degree_eq_zero hT hP
  obtain ⟨hS, ha, hb, hc, hab, hac', hbc, -⟩ := id hT
  have hself : ∀ {j : Fin d} {w : C(S, Circle)}, IsDualClass (c j) (cls w) →
      Bruschlinsky.degree (circleMap (hc.1 j)) (cls w) = 0 →
      ∀ l, Circle.degree (w.comp ⟨c l, hc.isCurveFamily.continuous l⟩) = 0 := by
    intro j w hu hu0 l
    rcases eq_or_ne l j with rfl | hlj
    · exact hu0
    · have hdis := hc.isCurveFamily.disjoint hlj
      refine (hu (c l) (hc.1 l) fun s t e => ?_).trans
        (algebraicIntersection_eq_zero_of_disjoint hdis.symm)
      exact absurd ⟨s, e⟩ (disjoint_left.1 hdis (mem_range_self t))
  -- the first family
  have hja : (intersectionMatrix a c)ᵀ *ᵥ ja = 0 := funext fun j => by
    obtain ⟨u, hu, hu0⟩ := exists_isDualClass (hc.1 j)
    obtain ⟨w, rfl⟩ := cls_surjective u
    have h0 := LinearMap.congr_fun hs (cls w)
    simp only [LinearMap.add_apply, circleSum_cls, LinearMap.zero_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero] at h0
    have e : ∀ k, Circle.degree (w.comp ⟨a k, ha.isCurveFamily.continuous k⟩) =
        -algebraicIntersection (a k) (c j) := fun k => by
      refine (hu (a k) (ha.1 k) fun s t e h => hac' k j t s e.symm ?_).trans
        (algebraicIntersection_swap _ _)
      rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap, h, neg_zero]
    simp only [e, hself hu hu0, mul_neg, mul_zero,
      Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero, neg_eq_zero] at h0
    simpa [Matrix.mulVec, dotProduct, intersectionMatrix, mul_comm] using h0
  have ha0 : ja = 0 := by
    refine Matrix.eq_zero_of_mulVec_eq_zero ?_ hja
    rwa [Matrix.det_transpose]
  subst ha0
  refine ⟨rfl, funext fun j => ?_⟩
  -- the last family
  obtain ⟨ε, hε, hI⟩ := h.exists_signs hb.isCurveFamily hc.isCurveFamily
  obtain ⟨u, hu, -⟩ := exists_isDualClass (hb.1 j)
  obtain ⟨w, rfl⟩ := cls_surjective u
  have h0 := LinearMap.congr_fun hs (cls w)
  simp only [LinearMap.add_apply, circleSum_cls, LinearMap.zero_apply, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add] at h0
  have e : ∀ l, Circle.degree (w.comp ⟨c l, hc.isCurveFamily.continuous l⟩) =
      if j = l then ε j else 0 := fun l => (hu (c l) (hc.1 l) (hbc j l)).trans (hI j l)
  simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h0
  exact (mul_eq_zero.1 h0).resolve_right (left_ne_zero_of_mul_eq_one (hε j))

variable [Nonempty S] {x θ y : SymmetricProductSpace S d}

/-- **The discs at the far vertex.** -/
theorem eq_two_mul_of_dual (hT : IsPointedTriple a b c z) (hd : 0 < d) (h : IsDualPair b c)
    (hac : (intersectionMatrix a c).det ≠ 0)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) {μ m : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) φ μ)
    (hm : IsClassMultiplicity (range ∘ a) (range ∘ c) z φ m) : μ = 2 * m := by
  have := hT.1.compactSpace
  have ha := hT.2.1.isCurveFamily
  have hb := hT.2.2.1.isCurveFamily
  have hc := hT.2.2.2.1.isCurveFamily
  have hzT : z ∈ offTriple a b c := by
    rintro ((h | h) | h)
    exacts [hT.2.1.2.2.2 h, hT.2.2.1.2.2.2 h, hT.2.2.2.1.2.2.2 h]
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hzT
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hoff : ∀ {p}, p ∈ offTriple a b c → p ∈ offCurves (range ∘ a) (range ∘ c) :=
    fun hp hm' => hm'.elim (fun e => hp (Or.inl (Or.inl e))) fun e => hp (Or.inr e)
  obtain ⟨R, ⟨ja, jb, jc, hR⟩, k, hk⟩ :=
    exists_isTranslatedBy_of_vertices ha hb hc z ψ (spliceThird ψ φ)
  have key : ∀ p ∈ offTriple a b c, R p + k = f p := fun p hp => by
    obtain ⟨l, hl, hl'⟩ := hk p hp
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    have e := (existsUnique_isTriangleMultiplicity hpa hpb hpc (spliceThird ψ φ)).unique hl'
      (isTriangleMultiplicity_spliceThird hpa hpb hpc hl ((hf p (hoff hp) _).2 rfl))
    linarith
  have hswap : offTriple b a c = offTriple a b c := by
    simp only [offTriple, union_comm (Manifold3.circleSet b) (Manifold3.circleSet a)]
  obtain rfl : jb = 0 := funext fun i => eq_zero_of_hasCircleJump_first (isPointedTriple_comm₁₂ hT)
    (fun p hp q hq => hf.eq_of_mem_connectedComponentIn ha.isClosed_range hc.isClosed_range hp hq)
    (fun p hp => key p (hswap ▸ hp)) (hR.2.2.2.1 i)
  obtain ⟨rfl, rfl⟩ := eq_zero_of_no_middle_jump hT h hac hR
  -- the translate is by the zero domain
  have hzero : IsTriplyPeriodicDomain a b c z 0 := by
    exact ⟨0, 0, 0, by simpa using hR.combination 0 0 hR⟩
  have hQ : HasQuadraticIndex a b c z x θ y := hasQuadraticIndex_of_pos hd hT
  obtain ⟨L, hadd, -, hL⟩ := hQ.quadratic ψ
  have htr : IsTranslatedBy ψ (spliceThird ψ φ) 0 := ⟨k, fun p hp => by
    simpa [hT.eq_zero_of_boundary_zero hR p hp] using hk p hp⟩
  have hq : HasIntersectionPairing a b c z 0 0 0 := by
    have h0 : HasPeriodicBoundary a b c z 0 0 0 0 := by simpa using hR.combination 0 0 hR
    exact ⟨_, _, _, _, _, _, h0, h0, by simp⟩
  obtain ⟨F, hF⟩ := hQ.exists_index ψ
  have hF' : HasShiftedIndex z (spliceThird ψ φ) (F + (μ - 2 * m)) := by
    obtain ⟨ν, l, hν, hl, rfl⟩ := hF
    exact ⟨ν + μ, l + m, Polygon.isTriangleIndex_spliceThird ha hb hc hT.2.2.2.2.1.crosses
      hT.2.2.2.2.2.2.1.crosses hT.2.2.2.2.2.1.crosses hν hμ,
      isTriangleMultiplicity_spliceThird hza hzb hzc hl hm, by ring⟩
  have e := hL _ _ _ F _ hzero htr hq hF hF'
  have h00 := hadd 0 0 hzero hzero
  rw [add_zero] at h00
  linarith

/-- **Torsion at the far vertex of a dual step.** -/
theorem isTorsionAt_of_dual {E : PointedDiagram} (hk : E.k = 1)
    {c : Fin E.d → Circle → E.Surface} (hc : Isotopy.IsDiagramFamily E c)
    (hx : CurveFamily.Crosses E.lower c) {m : Fin E.k}
    (hT : IsPointedTriple E.lower E.upper c (E.w m)) (h : IsDualPair E.upper c)
    (hac : (intersectionMatrix E.lower c).det ≠ 0)
    (y : (Isotopy.withCircles (Isotopy.isDiagramFamily_lower E) hc hx).Generator)
    {u θ : SymmetricProductSpace E.Surface E.d}
    (ψ : TriangleClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (torus (range ∘ c))
      u θ y.1) :
    IsTorsionAt (Isotopy.withCircles (Isotopy.isDiagramFamily_lower E) hc hx) y := by
  have : Subsingleton (Fin E.k) := hk ▸ inferInstance
  rintro e ⟨φ, μ, nw, hμ, hn, rfl⟩
  have he := eq_two_mul_of_dual hT E.d_pos h hac ψ φ hμ (hn m)
  rw [maslovDifference, Fintype.sum_subsingleton _ m, he, sub_self]

/-- **A periodic domain without boundary on the middle family has Chern value zero** when the
discs at the third vertex have index twice their multiplicity at the basepoint. -/
theorem hasTriangleChernPairing_zero_of_no_middle_jump (hT : IsPointedTriple a b c z)
    (hd : 0 < d) (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    {P : S → ℤ} {ja jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja 0 jc) :
    HasTriangleChernPairing z ψ P 0 := by
  have := hT.1.compactSpace
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, htri⟩ := id hT
  have hA := ha.isCurveFamily
  have hB := hb.isCurveFamily
  have hC := hc.isCurveFamily
  have hzT : z ∈ offTriple a b c := fun h =>
    h.elim (fun h => h.elim ha.2.2.2 hb.2.2.2) hc.2.2.2
  obtain ⟨hza, hzb, hzc⟩ := notMem_of_mem_offTriple hzT
  have hT' : IsPointedTriple a c b z := ⟨hT.1, ha, hc, hb, hac, hab,
    fun i j s t e he => hbc j i t s e.symm (by
      rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap, he, neg_zero]),
    by rwa [inter_right_comm]⟩
  have hoff : offTriple a c b = offTriple a b c := by simp only [offTriple, union_right_comm]
  obtain ⟨-, μ, n, hμ, hn, -⟩ := (hasQuadraticIndex_of_pos hd hT).exists_index ψ
  have key : ∀ {Q : S → ℤ} {ka kc : Fin d → ℤ}, HasPeriodicBoundary a b c z Q ka 0 kc →
      ∃ ψ', IsTranslatedBy ψ ψ' Q ∧ HasShiftedIndex z ψ' (μ - 2 * n) := by
    intro Q ka kc hQ
    obtain ⟨φ, f, k, hφ, hf⟩ :=
      exists_isDomain_of_no_third_jump hT' hd hy (hasPeriodicBoundary_comm₂₃ hQ)
    have hm : ∀ p ∈ offTriple a b c, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a)
        (range ∘ c) p φ (Q p + k) := fun p hp => by
      have h := (hφ p (fun h => hp (h.elim (fun h => Or.inl (Or.inl h)) Or.inr)) _).2 rfl
      rwa [hf p (hoff ▸ hp)] at h
    obtain ⟨ν, hν, -⟩ :=
      DiagramClasses.existsUnique_hasClassMaslovIndex hA hC hac.crosses φ
    have h2 := h0 φ ν _ hν (hm z hzT)
    refine ⟨spliceThird ψ φ, ⟨k, fun p hp => ?_⟩, μ + ν, n + (Q z + k),
      Polygon.isTriangleIndex_spliceThird hA hB hC hab.crosses hbc.crosses hac.crosses hμ hν,
      isTriangleMultiplicity_spliceThird hza hzb hzc hn (hm z hzT), by rw [h2]; ring⟩
    obtain ⟨hpa, hpb, hpc⟩ := notMem_of_mem_offTriple hp
    obtain ⟨l, hl⟩ := exists_isTriangleMultiplicity hpa hpb hpc ψ
    refine ⟨l, hl, ?_⟩
    have := isTriangleMultiplicity_spliceThird hpa hpb hpc hl (hm p hp)
    rwa [← add_assoc] at this
  obtain ⟨ψ₁, t₁, f₁⟩ := key hP
  obtain ⟨ψ₂, t₂, f₂⟩ := key (show HasPeriodicBoundary a b c z (-P) (-ja) 0 (-jc) by
    simpa using hP.combination (-1) 0 hP)
  exact ⟨ψ₁, ψ₂, _, _, t₁, t₂, f₁, f₂, by ring⟩

/-- **The square of the Chern class from the far vertex**: when `a` has non-singular intersection
matrix with `b` and the discs at the third vertex have index twice their multiplicity. -/
theorem exists_chernSquare_of_far (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (h : IsDualPair b c) (hab : (intersectionMatrix a b).det ≠ 0)
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y) :
    ∃ q, HasTriangleChernSquare z ψ q := by
  classical
  have := hT.1.compactSpace
  obtain ⟨hS, ha, hb, hc, -, -, -, -⟩ := id hT
  have hT' : IsPointedTriple a c b z := ⟨hS, ha, hc, hb, hT.2.2.2.2.2.1, hT.2.2.2.2.1,
    h.symm.transverse, by rw [inter_right_comm]; exact hT.2.2.2.2.2.2.2⟩
  have hoff : offTriple a c b = offTriple a b c := by simp only [offTriple, union_right_comm]
  obtain ⟨ε, P, M, hε, hP', hspan, hM, rfl, hker⟩ := h.symm.exists_periodic_matrix hT' fun k => by
    obtain ⟨n, m, hnm⟩ := h.exists_degree_eq_sum hS hb hc ⟨a k, ha.isCurveFamily.continuous k⟩
    obtain ⟨P, -, hP, -⟩ := exists_periodicBoundary_translate hT hd ψ
      (ja := Pi.single k 1) (jb := -n) (jc := -m) (LinearMap.ext fun u => by
        obtain ⟨w, rfl⟩ := Bruschlinsky.cls_surjective u
        simp [circleSum_cls, Pi.single_apply, ite_mul, Finset.sum_neg_distrib, hnm w])
    exact ⟨P, _, _, hasPeriodicBoundary_comm₂₃ hP⟩
  set C := intersectionMatrix a c
  set B := intersectionMatrix a b
  have hP : ∀ k, IsTriplyPeriodicDomain a b c z (P k) := fun k => by
    obtain ⟨ja, jc, jb, hk⟩ := hP' k
    exact ⟨_, _, _, hasPeriodicBoundary_comm₂₃ hk⟩
  -- the pairing in the order of the triple
  have hN : ∀ k l, HasIntersectionPairing a b c z (P k) (P l)
      ((B * Matrix.diagonal ε * Cᵀ) k l) := fun k l => by
    obtain ⟨ja, jc, jb, ja', jc', jb', hk, hl, e⟩ := hM k l
    refine HasIntersectionPairing.symm hT ⟨_, _, _, _, _, _, hasPeriodicBoundary_comm₂₃ hl,
      hasPeriodicBoundary_comm₂₃ hk, ?_⟩
    rw [Matrix.neg_apply, neg_eq_iff_eq_neg] at e
    rw [e, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [algebraicIntersection_swap (b i) (c j)]
    ring
  have hspan' : ∀ R, IsTriplyPeriodicDomain a b c z R →
      ∃ r : Fin d → ℤ, ∀ p ∈ offTriple a b c, R p = ∑ k, r k * P k p := fun R ⟨_, _, _, hR⟩ => by
    obtain ⟨r, hr⟩ := hspan R ⟨_, _, _, hasPeriodicBoundary_comm₂₃ hR⟩
    exact ⟨r, fun p hp => hr p (hoff ▸ hp)⟩
  have hQ : HasQuadraticIndex a b c z x θ y := hasQuadraticIndex_of_pos hd hT
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
  set l : Fin d → ℤ := fun i => L (P i)
  have hl : ∀ i, HasTriangleChernPairing z ψ (P i) (l i) := fun i => (hL _ (hP i) _).2 rfl
  obtain ⟨m, u, hm, hu⟩ := exists_mulVec_eq_smul_of_dotProduct_eq_zero C l fun r hr => by
    obtain ⟨jc, hb'⟩ := hker r hr
    have hR := hasPeriodicBoundary_comm₂₃ hb'
    have hR' : IsTriplyPeriodicDomain a b c z fun p => ∑ k, r k * P k p := ⟨_, _, _, hR⟩
    exact ((hL _ hR' _).1 (GradingAgreement.hasTriangleChernPairing_sum hQ hP hl r)).trans
      ((hL _ hR' _).1 (hasTriangleChernPairing_zero_of_no_middle_jump hT hd hy h0 ψ hR)).symm
  refine GradingAgreement.exists_chernSquare_of_mulVec hQ (hasFreeSides_of_isPointedTriple hT) hP
    hspan' hN (w := B.det • (Bᵀ.adjugate *ᵥ fun i => ε i * u i)) hl
    (mul_pos (mul_self_pos.2 hab) hm) ?_
  rw [Matrix.mulVec_smul, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ Bᵀ, Matrix.mul_adjugate, Matrix.det_transpose, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_smul,
    show Matrix.diagonal ε *ᵥ (fun i => ε i * u i) = u from funext fun i => by
      rw [Matrix.mulVec_diagonal, ← mul_assoc, hε, one_mul],
    Matrix.mulVec_smul, hu]
  simp only [smul_smul, mul_assoc]

end FloerTheory.AbsoluteGrading
