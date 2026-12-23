/-
The Chern pairing of a class of triangles from its edge on the first family.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.PermutedBoundary
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.ChernValue
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedLevels

/-!
# The Chern pairing from the first edge of a triangle

The Chern pairing of a class of triangles with a triply periodic domain does not change when the
vertices are permuted cyclically.  So it has the closed formula of
`FloerTheory.NegativeDefinite.exists_chern_value` for the arcs of the triangle on the first family
too, which run from `x` to `v`.

## Main results

* `FloerTheory.NegativeDefinite.hasTriangleChernPairing_rotateClass`: the rotated class.
* `FloerTheory.NegativeDefinite.exists_chern_value_of_first_edge`: the formula.
-/

open Complex Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z : S}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The points off the three families, in another order. -/
theorem offTriple_rotate (a b c : Fin d → Circle → S) : offTriple c a b = offTriple a b c := by
  simp only [offTriple, union_comm (Manifold3.circleSet c), union_assoc]

/-- **The rotated class has the same Chern pairing.** -/
theorem hasTriangleChernPairing_rotateClass (h : IsPointedTriple a b c z)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {P : S → ℤ} {l : ℤ} (hl : HasTriangleChernPairing z ψ P l) :
    HasTriangleChernPairing z (rotateClass ψ) P l := by
  have ha := h.2.1.isCurveFamily
  have hb := h.2.2.1.isCurveFamily
  have hc := h.2.2.2.1.isCurveFamily
  have key : ∀ {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x y v} {Q : S → ℤ}, IsTranslatedBy ψ ψ' Q →
      IsTranslatedBy (rotateClass ψ) (rotateClass ψ') Q := by
    rintro ψ' Q ⟨k, hk⟩
    refine ⟨k, fun p hp => ?_⟩
    obtain ⟨n, h₁, h₂⟩ := hk p (offTriple_rotate a b c ▸ hp)
    exact ⟨n, isTriangleMultiplicity_rotateClass_iff.2 h₁,
      isTriangleMultiplicity_rotateClass_iff.2 h₂⟩
  have key' : ∀ {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x y v} {F : ℤ}, HasShiftedIndex z ψ' F → HasShiftedIndex z (rotateClass ψ') F := by
    rintro ψ' F ⟨μ, n, hμ, hn, e⟩
    exact ⟨μ, n, (isTriangleIndex_rotateClass_iff ha hb hc h.2.2.2.2.1.crosses
      h.2.2.2.2.2.1.crosses h.2.2.2.2.2.2.1.crosses).2 hμ,
      isTriangleMultiplicity_rotateClass_iff.2 hn, e⟩
  obtain ⟨ψ₁, ψ₂, F₁, F₂, t₁, t₂, f₁, f₂, e⟩ := hl
  exact ⟨_, _, F₁, F₂, key t₁, key t₂, key' f₁, key' f₂, e⟩

omit [Nonempty S] in
/-- A pointed triple with the families permuted cyclically. -/
theorem isPointedTriple_rotate (h : IsPointedTriple a b c z) : IsPointedTriple b c a z := by
  obtain ⟨hS, ha, hb, hc, hab, hac, hbc, ht⟩ := h
  have key : ∀ {g g' : Fin d → Circle → S}, IsTransversePair g g' → IsTransversePair g' g :=
    fun h i j s t e => by
      rw [Reflection.crossingSign_swap]
      simpa using h j i t s e.symm
  exact ⟨hS, hb, hc, ha, hbc, key hab, key hac, by rwa [inter_comm, ← inter_assoc]⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The arcs of a triangle on its first edge are those of the triangle rotated twice on its third
edge. -/
theorem isBoundaryLift_rotateTriangle {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {va : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) :
    IsBoundaryLift a (rotateTriangle (rotateTriangle u)) (π / 2) π fun k θ =>
      va k (arg (vertexShiftFun (vertexShiftFun (exp (θ * I))))) := by
  have hn : ∀ θ : ℝ, ‖exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I
  have hn' : ∀ θ : ℝ, ‖vertexShiftFun (exp (θ * I))‖ = 1 := fun θ =>
    (vertexShiftFun_circle (hn θ)).1
  have hre : ∀ θ ∈ Icc (π / 2) π, 0 ≤ (vertexShiftFun (vertexShiftFun (exp (θ * I)))).re := by
    intro θ hθ
    have h₁ : (exp (θ * I)).re ≤ 0 := by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have h₂ : 0 ≤ (exp (θ * I)).im := by
      rw [exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1, Real.pi_pos]) hθ.2
    obtain ⟨h₃, h₄⟩ := (vertexShiftFun_arcs (hn θ)).2.2 h₁ h₂
    exact (vertexShiftFun_arcs (hn' θ)).2.1 h₃ h₄
  have hn'' : ∀ θ : ℝ, ‖vertexShiftFun (vertexShiftFun (exp (θ * I)))‖ = 1 := fun θ =>
    (vertexShiftFun_circle (hn' θ)).1
  have hmem : ∀ θ ∈ Icc (π / 2) π, arg (vertexShiftFun (vertexShiftFun (exp (θ * I)))) ∈
      Icc (-(π / 2)) (π / 2) := fun θ hθ => abs_le.1 (abs_arg_le_pi_div_two_iff.2 (hre θ hθ))
  refine ⟨fun k => (hva.1 k).comp (fun θ hθ => ?_) hmem, fun θ hθ => ?_⟩
  · have h₀ : Continuous fun θ : ℝ => (vertexShift (vertexShift
        ⟨exp (θ * I), mem_closedBall_zero_iff.2 (hn θ).le⟩) : ℂ) :=
      continuous_subtype_val.comp (vertexShift.continuous.comp (vertexShift.continuous.comp
        (by fun_prop)))
    refine ((continuousAt_arg ?_).comp h₀.continuousAt).continuousWithinAt
    refine mem_slitPlane_iff.2 ((hre θ hθ).lt_or_eq.imp id fun h him => ?_)
    have := hn'' θ
    rw [← Complex.re_add_im (vertexShiftFun _), ← h] at this
    simp [show (vertexShiftFun (vertexShiftFun (exp (θ * I)))).im = 0 from him] at this
  · refine (hva.2 _ (hmem θ hθ)).trans ?_
    have h₁ : exp (arg (vertexShiftFun (vertexShiftFun (exp (θ * I)))) * I) =
        vertexShiftFun (vertexShiftFun (exp (θ * I))) := by
      have := norm_mul_exp_arg_mul_I (vertexShiftFun (vertexShiftFun (exp (θ * I))))
      rwa [hn'' θ, ofReal_one, one_mul] at this
    rw [h₁, diskExtension, dif_pos (mem_closedBall_zero_iff.2 (hn'' θ).le), diskExtension,
      dif_pos (mem_closedBall_zero_iff.2 (hn θ).le)]
    rfl

/-- **The closed formula for the Chern pairing on the first edge.** -/
theorem exists_chern_value_of_first_edge (h : IsPointedTriple a b c z) {V σ : S → ℂ}
    (hV : IsContinuousField V)
    {sa sb sc : Fin d → ℝ} (hPa : PointsTo a sa V)
    (hPb : PointsTo b sb V) (hPc : PointsTo c sc V)
    {Φ : ℝ → S → S} (hΦ : IsPush Φ V)
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm w)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hZoff : ∀ q ∈ Z, q ∈ offTriple a b c)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {va : Fin d → ℝ → ℝ} (hva : IsBoundaryLift a u (-(π / 2)) (π / 2) va) {w : Fin d → ℝ}
    (hwc : ∀ l, ∀ t ∈ uIcc (va l (-(π / 2))) (w l), a l (Circle.exp t) ∉ Manifold3.circleSet c)
    (hwb : ∀ l, ∀ t ∈ uIcc (w l) (va l (π / 2)), a l (Circle.exp t) ∉ Manifold3.circleSet b) :
    ∃ ε > 0, ∀ s : ℝ, s ≠ 0 → |s| < ε → ∀ (P : S → ℤ) (ja jb jc : Fin d → ℤ),
      HasPeriodicBoundary a b c z P ja jb jc → ∀ l : ℤ,
      HasTriangleChernPairing z (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) P l →
      ((4 * l : ℤ) : ℂ) * (2 * π * I) =
        ((4 * ∑ k, (pushedValue Φ s P (a k (Circle.exp (va k (-(π / 2))))) +
          pushedValue Φ s P (a k (Circle.exp (va k (π / 2)))) -
          pushedValue Φ s P (a k (Circle.exp (w k)))) : ℤ) : ℂ) * (2 * π * I) +
        eulerValue a b c V σ Z sgn P ja jb jc := by
  have hI : exp ((π / 2 : ℝ) * I) = I := by
    rw [ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
  have hstart : arg (vertexShiftFun (vertexShiftFun (exp ((π / 2 : ℝ) * I)))) = -(π / 2) := by
    rw [hI, vertexShiftFun_vertices.1, vertexShiftFun_vertices.2.1, arg_neg_I]
  have hend : arg (vertexShiftFun (vertexShiftFun (exp (π * I)))) = π / 2 := by
    rw [exp_pi_mul_I, vertexShiftFun_vertices.2.1, vertexShiftFun_vertices.2.2, arg_I]
  have hoff : offTriple b c a = offTriple a b c := (offTriple_rotate b c a).symm
  obtain ⟨ε, hε, H⟩ := exists_chern_value (isPointedTriple_rotate h) hV hPb hPc hPa hΦ hσ hzero hsgn
    (fun q hq => hoff ▸ hZoff q hq) hu.rotate.rotate (isBoundaryLift_rotateTriangle hva) (w := w)
    (by simpa only [hstart] using hwc) (by simpa only [hend] using hwb)
  refine ⟨ε, hε, fun s hs hsε P ja jb jc hP l hl => ?_⟩
  have H' := H s hs hsε P jb jc ja (AbsoluteGrading.hasPeriodicBoundary_comm₂₃
    (AbsoluteGrading.hasPeriodicBoundary_comm₁₂ hP)) l
    (hasTriangleChernPairing_rotateClass (isPointedTriple_rotate (isPointedTriple_rotate h))
      (hasTriangleChernPairing_rotateClass h hl))
  rw [hstart, hend] at H'
  refine H'.trans ?_
  simp only [eulerValue]
  ring

end FloerTheory.NegativeDefinite
