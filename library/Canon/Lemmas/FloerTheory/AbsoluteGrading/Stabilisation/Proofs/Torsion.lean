/-
The square of the Chern class of a dual triple at a generator with torsion.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.TripleSignature
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.Discs
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle

/-!
# The Chern square of a dual triple

Let `c` be dual to `b` and let the intersection matrix of `a` against `c` be non-singular, that of
`a` against `b` being arbitrary.  The periodic domains of the triple are one for each circle of
`a`, and those with no boundary on `c` are periodic domains of the pair `(a, b)`.  At a point `x`
with torsion splicing their discs keeps `μ - 2 n_z`, so their Chern values are zero and the values
of all domains lie in the image of the intersection form: the square exists, in every positive
genus.

## Main results

* `FloerTheory.AbsoluteGrading.hasTriangleChernPairing_zero_of_no_third_jump`: the vanishing values.
* `FloerTheory.AbsoluteGrading.exists_chernSquare_of_dual`: the square.
* `FloerTheory.AbsoluteGrading.exists_chernSquare_of_isTorsionAt`: at a generator of a diagram.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.AbsoluteGrading

open GradingAgreement (IsDualPair)

/-- **An integral vector orthogonal to the left kernel of a matrix has a positive multiple in the
image.** -/
theorem exists_mulVec_eq_smul_of_dotProduct_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (l : Fin n → ℤ) (h : ∀ r : Fin n → ℤ, Aᵀ *ᵥ r = 0 → r ⬝ᵥ l = 0) :
    ∃ (m : ℤ) (u : Fin n → ℤ), 0 < m ∧ A *ᵥ u = m • l := by
  classical
  have clear : ∀ v : Fin n → ℚ, ∃ (m : ℤ) (j : Fin n → ℤ), 0 < m ∧
      ∀ i, (j i : ℚ) = (m : ℚ) * v i := fun v =>
    ⟨∏ k, ((v k).den : ℤ), fun i => (v i).num * ∏ k ∈ Finset.univ.erase i, ((v k).den : ℤ),
      Finset.prod_pos fun k _ => by exact_mod_cast (v k).den_pos, fun i => by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        push_cast
        rw [← Rat.mul_den_eq_num]
        ring⟩
  set l' : Fin n → ℚ := fun i => (l i : ℚ)
  by_cases hl : l' ∈ LinearMap.range (A.map (Int.cast : ℤ → ℚ)).mulVecLin
  · obtain ⟨v, hv⟩ := hl
    obtain ⟨m, j, hm, hj⟩ := clear v
    refine ⟨m, j, hm, funext fun i => ?_⟩
    have hi := congrFun hv i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, l'] at hi
    apply Int.cast_injective (α := ℚ)
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      hj, ← hi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  · exfalso
    obtain ⟨f, hfl, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hl inferInstance
    obtain ⟨m, j, hm, hj⟩ := clear fun i => f (Pi.single i 1)
    have hf' : ∀ v : Fin n → ℚ, f v = ∑ i, v i * f (Pi.single i 1) := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp [map_sum]
    have h0 : Aᵀ *ᵥ j = 0 := funext fun k => by
      have hk : f ((A.map (Int.cast : ℤ → ℚ)).mulVecLin (Pi.single k 1)) = 0 := by
        have := Submodule.mem_map_of_mem (f := f)
          (LinearMap.mem_range_self (A.map (Int.cast : ℤ → ℚ)).mulVecLin (Pi.single k 1))
        rwa [hf, Submodule.mem_bot] at this
      rw [hf'] at hk
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
        Matrix.map_apply] at hk
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul, hj,
        Pi.zero_apply, Int.cast_zero]
      rw [← mul_zero (m : ℚ), ← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    apply hfl
    have h1 := congrArg (Int.cast : ℤ → ℚ) (h j h0)
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, hj, Int.cast_zero, mul_assoc,
      ← Finset.mul_sum] at h1
    rw [hf' l']
    refine Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _) ?_
    exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hm.ne')

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x θ y : SymmetricProductSpace S d}

/-- **A periodic domain without boundary on the last family has Chern value zero** when the
periodic discs at the first corner have index twice their multiplicity at the basepoint. -/
theorem hasTriangleChernPairing_zero_of_no_third_jump (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y)
    {P : S → ℤ} {ja jb : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb 0) :
    HasTriangleChernPairing z ψ P 0 := by
  obtain ⟨-, -, hb, hc, -, -, hbc, -⟩ := id hT
  refine hasTriangleChernPairing_zero_of_discs hT hd hx h0 ψ hP fun n hn => ?_
  obtain rfl : n = 0 := by simpa using hn
  refine ⟨_, 0, 0, fun p hp m => ?_, MaslovSplice.maslovIndex_refl hb.isCurveFamily
    hc.isCurveFamily hbc.crosses hθ, rfl, fun k t _ => hasJump_const 0,
    fun k t _ => hasJump_const 0⟩
  have h₁ : ∀ k, p ∉ range (b k) := fun k hk => hp (Or.inl (mem_iUnion.2 ⟨k, hk⟩))
  have h₂ : ∀ k, p ∉ range (c k) := fun k hk => hp (Or.inr (mem_iUnion.2 ⟨k, hk⟩))
  have h := hasClassMultiplicity_refl (a := range ∘ b) (b := range ∘ c)
    (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p')) h₁ hθ
    (φ := (WhitneyPath.classEquiv hθ hθ).symm (Path.Homotopic.Quotient.refl _))
    (Equiv.apply_symm_apply _ _)
  exact ⟨fun hm => (CLS.existsUnique_hasClassMultiplicity h₁ h₂ _).unique hm h,
    fun hm => hm ▸ h⟩

/-- **The square of the Chern class of a dual triple** whose first and last families have
non-singular intersection matrix, when the periodic discs at the first corner have index twice
their multiplicity at the basepoint. -/
theorem exists_chernSquare_of_dual (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (h : IsDualPair b c) (hac : (intersectionMatrix a c).det ≠ 0)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (h0 : ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z γ n → μ = 2 * n)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y) :
    ∃ q, HasTriangleChernSquare z ψ q := by
  classical
  have := hT.1.compactSpace
  obtain ⟨hS, ha, hb, hc, -, -, -, -⟩ := id hT
  obtain ⟨ε, P, M, hε, hP, hspan, hM, rfl, hker⟩ := h.exists_periodic_matrix hT fun k => by
    obtain ⟨n, m, hnm⟩ := h.exists_degree_eq_sum hS hb hc ⟨a k, ha.isCurveFamily.continuous k⟩
    obtain ⟨P, -, hP, -⟩ := exists_periodicBoundary_translate hT hd ψ
      (ja := Pi.single k 1) (jb := -n) (jc := -m) (LinearMap.ext fun u => by
        obtain ⟨w, rfl⟩ := Bruschlinsky.cls_surjective u
        simp [circleSum_cls, Pi.single_apply, ite_mul, Finset.sum_neg_distrib, hnm w])
    exact ⟨P, _, _, hP⟩
  have hQ : HasQuadraticIndex a b c z x θ y := hasQuadraticIndex_of_pos hd hT
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
  set l : Fin d → ℤ := fun i => L (P i)
  have hl : ∀ i, HasTriangleChernPairing z ψ (P i) (l i) := fun i => (hL _ (hP i) _).2 rfl
  obtain ⟨m, u, hm, hu⟩ := exists_mulVec_eq_smul_of_dotProduct_eq_zero (intersectionMatrix a b) l
    fun r hr => by
      obtain ⟨jb, hb'⟩ := hker r hr
      have hR : IsTriplyPeriodicDomain a b c z fun p => ∑ k, r k * P k p := ⟨_, _, _, hb'⟩
      exact ((hL _ hR _).1 (GradingAgreement.hasTriangleChernPairing_sum hQ hP hl r)).trans
        ((hL _ hR _).1 (hasTriangleChernPairing_zero_of_no_third_jump hT hd hx hθ h0 ψ hb')).symm
  set C := intersectionMatrix a c
  set v : Fin d → ℤ := fun i => -(ε i * u i)
  refine GradingAgreement.exists_chernSquare_of_mulVec hQ (hasFreeSides_of_isPointedTriple hT) hP
    hspan hM (w := C.det • (Cᵀ.adjugate *ᵥ v)) hl (mul_pos (mul_self_pos.2 hac) hm) ?_
  rw [Matrix.mulVec_smul, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.neg_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ Cᵀ,
    Matrix.mul_adjugate, Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_smul, show Matrix.diagonal ε *ᵥ v = -u from funext fun i => by
      simp only [Matrix.mulVec_diagonal, v, Pi.neg_apply]
      linear_combination (-u i) * hε i,
    Matrix.mulVec_smul, Matrix.mulVec_neg, hu]
  simp only [smul_neg, neg_neg, smul_smul, mul_assoc]

/-- **The square at a generator with torsion** of the diagram of the first two families. -/
theorem exists_chernSquare_of_isTorsionAt {E : PointedDiagram}
    {c : Fin E.d → Circle → E.Surface} {m : Fin E.k} (hk : E.k = 1) (hd : 0 < E.d)
    (hT : IsPointedTriple E.lower E.upper c (E.w m)) (h : IsDualPair E.upper c)
    (hac : (intersectionMatrix E.lower c).det ≠ 0) {x : E.Generator} (hx : IsTorsionAt E x)
    {θ y : SymmetricProductSpace E.Surface E.d}
    (hθ : θ ∈ torus (range ∘ E.upper) ∩ torus (range ∘ c))
    (ψ : TriangleClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (torus (range ∘ c))
      x.1 θ y) :
    ∃ q, HasTriangleChernSquare (E.w m) ψ q := by
  have : Nonempty E.Surface := ⟨E.w m⟩
  have : Subsingleton (Fin E.k) := hk ▸ inferInstance
  refine exists_chernSquare_of_dual hT hd h hac x.2 hθ (fun γ μ n hμ hn => ?_) ψ
  have h := hx (μ - 2 * n) ⟨γ, μ, fun _ => n, hμ, fun i => by
    rwa [Subsingleton.elim i m], by simp [maslovDifference, hk]⟩
  omega

end FloerTheory.AbsoluteGrading

end
