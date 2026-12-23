/-
The Chern pairing of a class of triangles by the Euler measure and the dual spider number.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FurtherNotions.TriangleChern.ChernFormula
import Canon.Lemmas.FurtherNotions.TriangleChern.EulerMeasure
import Canon.Lemmas.FurtherNotions.TriangleChern.SpiderExistence
import Canon.Lemmas.FurtherNotions.TriangleChern.SpiderPush

/-!
# The Chern pairing of a class of triangles

The value of the first Chern class of the `Spin^c` structure of a class of triangles on the class of
a triply periodic domain `P` is defined by the change of the index under the addition of `P`.  It is
the Euler measure of `P`, plus the number of the circles in its boundary, less twice its
multiplicity at the basepoint, plus twice the dual spider number of any triangle of the class.

## Main results

* `FurtherNotions.TriangleChern.hasTriangleChernPairing_iff`: the formula, with the Euler measure by
  regions.
* `FurtherNotions.TriangleChern.exists_hasTriangleChernPairing_iff`: it applies to every class.
* `FurtherNotions.TriangleChern.hasTriangleChernPairing_iff_of_isEulerNumber`: the formula with the
  relative Euler number of a surface that represents the domain.
-/

noncomputable section

open Set Metric Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  SymmetricProductSpace FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherNotions.TriangleChern

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z : S}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {P : S → ℤ} {ja jb jc : Fin d → ℤ}

/-- **The Chern pairing from a field and a section.**  Four times the Chern pairing is the Euler
term plus four times the number of the circles in the boundary plus eight times the dual spider
number. -/
theorem IsDualSpiderNumber.four_mul_chern_eq (h : IsPointedTriple a b c z) {V τ : S → ℂ}
    (hV : IsContinuousField V) (hPa : PointsTo a (fun _ => 1) V) (hPb : PointsTo b (fun _ => 1) V)
    (hPc : PointsTo c (fun _ => 1) V)
    (hτ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent τ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, τ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent τ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {D : DualSpider} {σ : ℤ}
    (hσ : IsDualSpiderNumber a b c u D P ja jb jc σ) {l : ℤ}
    (hl : HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
      (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l) :
    ((4 * l : ℤ) : ℂ) * (2 * π * Complex.I) = eulerValue a b c V τ Z sgn P ja jb jc +
      ((4 * (∑ k, ja k + ∑ k, jb k + ∑ k, jc k + 2 * σ) : ℤ) : ℂ) * (2 * π * Complex.I) := by
  have hcompact : CompactSpace S := h.1.compactSpace
  obtain ⟨Φ, hΦ⟩ := exists_push_of_hasCompactSupport hV (HasCompactSupport.of_compactSpace V)
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  obtain ⟨vc, hvc⟩ := exists_isBoundaryLift
    (Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1) (hedge 1 (by omega))
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift
    (Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1) (hedge 2 (by omega))
  obtain ⟨ε, hε, hform⟩ := exists_chern_formula h hV hPa hPb hPc hΦ hτ hzero hsgn hZoff hu hvb hvc
  have hleft : ∀ {e : Fin d → Circle → S}, PointsTo e (fun _ => 1) V →
      ∀ k t, 0 < (conj (velocity (e k) t) * V (e k t)).im := fun he k t => by simpa using he k t
  obtain ⟨s, ⟨⟨e₁, e₂⟩, hsε⟩, hs⟩ := (((hσ.eventually_eq_push h hΦ (hleft hPa) (hleft hPb)
    (hleft hPc) hu hvb hvc hP).and (eventually_nhdsWithin_of_eventually_nhds
      (Metric.ball_mem_nhds (0 : ℝ) hε))).and self_mem_nhdsWithin).exists
  rw [Real.dist_eq, sub_zero] at hsε
  rw [hform s hs.ne' hsε P ja jb jc hP l hl]
  simp only [pushedValue, Finset.sum_add_distrib]
  push_cast at e₁ e₂ ⊢
  linear_combination -4 * e₁ - 4 * e₂

omit [Nonempty S] in
/-- A pointed triple has a field that points to the left of all circles and a quartic section with
simple zeros off the circles. -/
theorem exists_field_section (h : IsPointedTriple a b c z) :
    ∃ (V τ : S → ℂ) (Z : Finset S) (sgn : S → ℤ), IsContinuousField V ∧
      PointsTo a (fun _ => 1) V ∧ PointsTo b (fun _ => 1) V ∧ PointsTo c (fun _ => 1) V ∧
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent τ φ) φ.source) ∧
      (∀ p, τ p = 0 ↔ p ∈ Z) ∧
      (∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun w => quarticComponent τ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
          (chartAt ℂ q q) ∧ 0 < sgn q * L.det) ∧
      ∀ q ∈ Z, q ∈ offTriple a b c := by
  have hcompact : CompactSpace S := h.1.compactSpace
  have hconn : ConnectedSpace S := h.1.connectedSpace
  obtain ⟨V, hV, hPa, hPb, hPc⟩ := exists_pointsTo_left h
  obtain ⟨τ, Z, sgn, hτ, hzero, hsgn, hZ, -⟩ := exists_quarticSection_off
    (C := (offTriple a b c)ᶜ) (by rw [compl_compl]; exact dense_offTriple h)
  exact ⟨V, τ, Z, sgn, hV, hPa, hPb, hPc, hτ, hzero, hsgn, fun q hq => not_notMem.1 (hZ q hq)⟩

/-- The Chern pairing with a triply periodic domain has a value. -/
theorem exists_hasTriangleChernPairing (h : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) : ∃ l, HasTriangleChernPairing z ψ P l := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hmult : ∀ p : S, ∃ n, IsTriangleMultiplicity p ψ n := fun p =>
      exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b) (c := range ∘ c) finZeroElim
        finZeroElim finZeroElim ψ
    have hP0 : ∀ p ∈ offTriple a b c, P p = 0 := h.eq_zero_of_boundary_zero (by
      rwa [Subsingleton.elim ja 0, Subsingleton.elim jb 0, Subsingleton.elim jc 0] at hP)
    obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex
      (Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1)
      (Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1)
      (Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) ψ
    obtain ⟨n, hn⟩ := hmult z
    refine ⟨0, ψ, ψ, μ - 2 * n, μ - 2 * n, ⟨0, fun p hp => ?_⟩, ⟨0, fun p hp => ?_⟩,
      ⟨μ, n, hμ, hn, rfl⟩, ⟨μ, n, hμ, hn, rfl⟩, by simp⟩
    all_goals
      obtain ⟨m, hm⟩ := hmult p
      exact ⟨m, hm, by simpa [hP0 p hp] using hm⟩
  · obtain ⟨L, -, -, hL⟩ :=
      (FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos hd h).exists_pairing ψ
    exact ⟨_, (hL P ⟨ja, jb, jc, hP⟩ _).2 rfl⟩

/-- **The Chern pairing of a class of triangles.**  The value `l = ⟨c₁(s_z(ψ)), H(P)⟩`, defined by
the change of the index, is the Euler measure of the triply periodic domain `P`, plus the number of
the circles in its boundary, counted with their coefficients, less twice its multiplicity at the
basepoint, plus twice the dual spider number of any triangle of the class and `P`. -/
theorem hasTriangleChernPairing_iff (h : IsPointedTriple a b c z)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {D : DualSpider} {σ : ℤ}
    (hσ : IsDualSpiderNumber a b c u D P ja jb jc σ) (l : ℤ) :
    HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l ↔
      (l : ℚ) = tripleEulerMeasure (range ∘ a) (range ∘ b) (range ∘ c) P +
        (∑ k, ja k + ∑ k, jb k + ∑ k, jc k) - 2 * P z + 2 * σ := by
  have key : ∀ l : ℤ, HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass
      (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l →
      (l : ℚ) = tripleEulerMeasure (range ∘ a) (range ∘ b) (range ∘ c) P +
        (∑ k, ja k + ∑ k, jb k + ∑ k, jc k) - 2 * P z + 2 * σ := fun l hl => by
    obtain ⟨V, τ, Z, sgn, hV, hPa, hPb, hPc, hτ, hzero, hsgn, hZ⟩ := exists_field_section h
    have e := hσ.four_mul_chern_eq h hV hPa hPb hPc hτ hzero hsgn hZ hu hP hl
    rw [eulerValue_eq_tripleEulerMeasure h hV hPa hPb hPc hτ hzero hsgn hZ hP, ← add_mul] at e
    have e' := mul_right_cancel₀ Complex.two_pi_I_ne_zero e
    have e'' : (4 * l : ℚ) = 4 * tripleEulerMeasure (range ∘ a) (range ∘ b) (range ∘ c) P +
        4 * (∑ k, ja k + ∑ k, jb k + ∑ k, jc k + 2 * σ) := by exact_mod_cast e'
    rw [hP.2.1]
    push_cast at e'' ⊢
    linarith
  refine ⟨key l, fun hl => ?_⟩
  obtain ⟨l', hl'⟩ := exists_hasTriangleChernPairing h (Quot.mk _ ⟨u, hu⟩ : TriangleClass
    (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) hP
  obtain rfl : l = l' := by exact_mod_cast hl.trans (key l' hl').symm
  exact hl'

/-- **Every class of triangles** has a triangle with a dual spider number for the domain, and this
number gives its Chern pairing. -/
theorem exists_hasTriangleChernPairing_iff (h : IsPointedTriple a b c z)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
      (σ : ℤ), Quot.mk _ ⟨u, hu⟩ = ψ ∧ IsDualSpiderNumber a b c u straightSpider P ja jb jc σ ∧
        ∀ l : ℤ, HasTriangleChernPairing z ψ P l ↔
          (l : ℚ) = tripleEulerMeasure (range ∘ a) (range ∘ b) (range ∘ c) P +
            (∑ k, ja k + ∑ k, jb k + ∑ k, jc k) - 2 * P z + 2 * σ := by
  obtain ⟨u, hu, σ, rfl, hσ⟩ := exists_representative_isDualSpiderNumber h ψ P ja jb jc
  exact ⟨u, hu, σ, rfl, hσ, hasTriangleChernPairing_iff h hu hP hσ⟩

section EulerNumber

variable {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {m : ℕ} {F : Set T}
  {e : Fin m → Circle → T} {Φ : T → S} {n : ℤ}

/-- **The Chern pairing with the relative Euler number** of a surface that represents the domain. -/
theorem hasTriangleChernPairing_iff_of_isEulerNumber (h : IsPointedTriple a b c z)
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (hR : IsRepresentative a b c P F e Φ)
    (hn : IsEulerNumber F e Φ n) {D : DualSpider} {σ : ℤ}
    (hσ : IsDualSpiderNumber a b c u D P ja jb jc σ) (l : ℤ) :
    HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l ↔
      l = n + (∑ k, ja k + ∑ k, jb k + ∑ k, jc k) - 2 * P z + 2 * σ := by
  rw [hasTriangleChernPairing_iff h hu hP hσ,
    (hR.isEulerNumber_iff_tripleEulerMeasure h ⟨ja, jb, jc, hP⟩).1 hn]
  exact_mod_cast Iff.rfl

end EulerNumber

end FurtherNotions.TriangleChern

end
