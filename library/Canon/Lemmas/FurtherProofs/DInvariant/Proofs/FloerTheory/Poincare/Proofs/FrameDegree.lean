import Canon.Lemmas.FloerTheory.NegativeDefinite.Step.Proofs.FrameTriple
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameDegree
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.FrameSign
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.NullDomains

/-!
# The degree of the triangles from the larger pair

When the numbers of structures of the middle and the longitude filling add to that of the filling
by the meridian, the triple of a frame is negative definite too.  So a rigid triangle at the top
raises the absolute degree by at most one quarter and twice its multiplicity.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Poincare.crossing_mul_det_mul_det_pos`: the sign.
* `FurtherProofs.DInvariant.FloerTheory.Poincare.deg_sub_le_of_frame`: the bound on the degree.
-/

open scoped Manifold ContDiff Matrix

open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Matrix FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Winding
  FloerTheory.GradingAgreement FloerTheory.NegativeDefinite
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}
  {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃}

omit [CompactSpace M₀] [CompactSpace M₁] in
/-- **The sign**, the filling by the meridian having the most structures. -/
theorem crossing_mul_det_mul_det_pos {A₀ B₀ : Set M₀} {ι₀ : S → M₀} {w₀ : Fin 1 → M₀}
    {A₁ B₁ : Set M₁} {ι₁ : S → M₁} {w₁ : Fin 1 → M₁}
    {A₃ B₃ : Set M₃} {ι₃ : S → M₃} {w₃ : Fin 1 → M₃}
    (hs : F.IsSmall Q K circ lo hi ch q hε hε')
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (d₀ : IsComplexHeegaardDiagram o₀ (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ F.lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ F.meridianSystem k) w₀ ι₀)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)
    (d₁ : IsComplexHeegaardDiagram o₁ (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ F.lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ F.middleSystem hε hε' k) w₁ ι₁)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁)
    (d₃ : IsComplexHeegaardDiagram o₃ (t + 1) 1 A₃ B₃
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ F.lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ F.longitudeSystem ε k) w₃ ι₃)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M₁) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃)) :
    0 < algebraicIntersection (F.meridianSystem (Fin.last t))
        (F.middleSystem hε hε' (Fin.last t)) *
      (intersectionMatrix F.lower (F.middleSystem hε hε')).det *
      (intersectionMatrix F.lower F.meridianSystem).det := by
  classical
  have hlt := hs.lt_half
  have hr := hs.le_radius
  obtain ⟨n₀, n₁, n₂, n₃⟩ := hs.base_notMem
  have t₁ := isTransversePair_families hs (i := 0) (j := 1) (by decide)
  have t₂ := isTransversePair_families hs (i := 0) (j := 2) (by decide)
  have t₃ := isTransversePair_families hs (i := 0) (j := 3) (by decide)
  have ha : IsAttachingFamily F.lower F.base :=
    ⟨F.lower_isSmoothEmbedding, F.lower_disjoint, F.lower_isPreconnected, n₀⟩
  have hb : IsAttachingFamily F.meridianSystem F.base :=
    ⟨F.isSmoothEmbedding_meridianSystem, F.disjoint_meridianSystem, hc 1 (by decide), n₁⟩
  have hc' : IsAttachingFamily (F.middleSystem hε hε') F.base :=
    ⟨F.isSmoothEmbedding_middleSystem hε (by linarith) hr,
      F.disjoint_middleSystem hε (by linarith) hr, hc 2 (by decide), n₂⟩
  have he : IsAttachingFamily (F.longitudeSystem ε) F.base :=
    ⟨F.isSmoothEmbedding_longitudeSystem hε hlt, F.disjoint_longitudeSystem hε hlt,
      hc 3 (by decide), n₃⟩
  have hne₁ := det_ne_zero_of_isRationalHomologySphere ha hc' t₂ d₁ hM₁
  have := hM₀.2.2.1
  have := hM₁.2.2.1
  have := hM₃.2.2.1
  rw [(finite_and_natCard_vectorFieldClass o₁ hM₁).2,
    (finite_and_natCard_vectorFieldClass o₀ hM₀).2,
    (finite_and_natCard_vectorFieldClass o₃ hM₃).2,
    ← natAbs_det_eq_firstHomologyOrder ha hb t₁ d₀,
    ← natAbs_det_eq_firstHomologyOrder ha hc' t₂ d₁,
    ← natAbs_det_eq_firstHomologyOrder ha he t₃ d₃] at hcard
  set A := intersectionMatrix F.lower F.meridianSystem
  set B := intersectionMatrix F.lower (F.middleSystem hε hε')
  set C := intersectionMatrix F.lower (F.longitudeSystem ε)
  change A.det.natAbs = B.det.natAbs + C.det.natAbs at hcard
  change B.det ≠ 0 at hne₁
  have hB : B = A.updateCol (Fin.last t) fun i => B i (Fin.last t) := by
    ext i j
    rcases eq_or_ne j (Fin.last t) with rfl | hj
    · rw [updateCol_self]
    · rw [updateCol_ne hj]
      exact algebraicIntersection_lower_middle hs i j hj
  have hC : C = A.updateCol (Fin.last t)
      ((fun i => B i (Fin.last t)) + fun i => A i (Fin.last t)) := by
    ext i j
    rcases eq_or_ne j (Fin.last t) with rfl | hj
    · rw [updateCol_self]
      exact (algebraicIntersection_middle_last_add F hε hlt hr F.lower_isSmoothEmbedding t₁ t₂ t₃
        i).symm
    · rw [updateCol_ne hj]
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
      exact algebraicIntersection_longitude_castSucc F hε hlt F.lower_isSmoothEmbedding t₁ t₃ i j
  have hsum : C.det = B.det + A.det := by
    rw [hC, det_updateCol_add, updateCol_eq_self, ← hB]
  rw [hsum] at hcard
  rw [show algebraicIntersection (F.meridianSystem (Fin.last t))
    (F.middleSystem hε hε' (Fin.last t)) = -1 from algebraicIntersection_last F hε hlt hr]
  rcases lt_or_gt_of_ne hne₁ with h | h
  · have : 0 < A.det := by omega
    nlinarith
  · have : A.det < 0 := by omega
    nlinarith

variable [Nonempty S] {a : ℕ} {w : ℝ}
  {hS : _root_.Surface.IsOfType S (t + 1) 0 0}

/-- **The degree of a rigid triangle at the top**, the first pair having the most structures: it
is at most one quarter and twice the multiplicity. -/
theorem deg_sub_le_of_frame (h : IsPush F a w) (ha : 0 < a) {m : ℕ} (hm : m ≤ a) (ht : 0 < t)
    {hs : (h.frame ha hm).IsSmall Q K circ lo hi ch q hε hε'}
    {hc : ∀ k, k ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' k))ᶜ}
    (hεw : 4 * ε ≤ w)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
      (3 / 10)))
    {Δ : MultiAnalyticData ((h.frame ha hm).quadruple hs hS hc)}
    {hz : pushPoint F w a m ∈ Δ.marked}
    {A₀ B₀ : Set M₀} {ι₀ : S → M₀} {A₁ B₁ : Set M₁} {ι₁ : S → M₁} {A₃ B₃ : Set M₃} {ι₃ : S → M₃}
    {d₀ : IsComplexHeegaardDiagram o₀ (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1 k)
      (fun _ => ι₀ (pushPoint F w a m)) ι₀}
    {hs₀ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 1) → ∀ z, u z = u 0}
    {d₁ : IsComplexHeegaardDiagram o₁ (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2 k)
      (fun _ => ι₁ (pushPoint F w a m)) ι₁}
    {hs₁ : ∀ u v : ℂ → SymmetricProductSpace S (t + 1),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0) ∩
        torus (range ∘ ((h.frame ha hm).quadruple hs hS hc).curve 2) → ∀ z, u z = u 0}
    (d₃ : IsComplexHeegaardDiagram o₃ (t + 1) 1 A₃ B₃
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 0 k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ ((h.frame ha hm).quadruple hs hS hc).curve 3 k)
      (fun _ => ι₃ (pushPoint F w a m)) ι₃)
    {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M₁) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    {x : (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀).Generator}
    {y : (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁).Generator}
    (ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε'))
      x.1 ((h.frame ha hm).topFirst ε) y.1)
    {n : ℤ}
    (hμ : IsTriangleIndex (range ∘ (h.frame ha hm).lower) (range ∘ (h.frame ha hm).meridianSystem)
      (range ∘ (h.frame ha hm).middleSystem hε hε') ψ 0)
    (hn : IsTriangleMultiplicity (pushPoint F w a m) ψ n) :
    deg (pairDiagramAt Δ 2 (Fin.succ_ne_zero (1 : Fin 3)).symm hz d₁ hs₁) y -
        deg (pairDiagramAt Δ 1 zero_ne_one hz d₀ hs₀) x ≤ 1 / 4 + 2 * n := by
  set G := h.frame ha hm
  have hw := h.pos
  have hle := h.le_radius
  have hr := F.radius_lt
  obtain ⟨hT, -, hT', hθ⟩ := frame_triples (rfl : G.lower = G.lower)
    (by first | exact rfl | assumption | (intros; rfl) | linarith | done)
    (by first | exact rfl | assumption | (intros; rfl) | linarith | done)
    (by first | exact rfl | assumption | (intros; rfl) | linarith | done)
    hs
    (by first | exact rfl | assumption | (intros; rfl) | linarith | done)
    (show ε ≤ w / 2 by linarith)
    (by first | exact rfl | assumption | (intros; rfl) | linarith | done)
    hc
  have hlike := algebraicIntersection_lower_middle hs
  have hbc := fun i j => algebraicIntersection_meridian_middle_eq_zero G hε hs.lt_half
    hs.le_radius (i := i) (j := j)
  have hpos := crossing_mul_det_mul_det_pos hs hc d₀ hM₀ d₁ hM₁ d₃ hM₃ hcard
  obtain ⟨P, qP, hqP, hne⟩ := exists_frame_periodic hs hS hc d₀ hM₀ d₁ hM₁ ψ
  have hneg := square_neg_of_pos hT hlike hbc hpos hqP hne
  obtain ⟨_, _, _, _, _, _, hP, -, -⟩ := id hqP
  obtain ⟨L, -, -, hL⟩ := (hT.hasQuadraticIndex (by omega)).exists_pairing ψ
  have hl := (hL P ⟨_, _, _, hP⟩ (L P)).2 rfl
  rw [deg_sub_at_pushPoint h ha hm hm ht (by linarith) hg hdeg hM₀ hM₁ hT hT'
    (isTripleSignature_neg_one hT hlike hbc hpos hqP hne) hqP hneg hθ hl
    (fun R ra rb rc hR hl0 => hasTriangleChernPairing_frame_null hs (by linarith)
      (show ε ≤ w / 2 by linarith) hS hc (right_ne_zero_of_mul hpos.ne') hqP hne ψ hR hl0) hμ hn]
  have : (((L P - 2 * P (pushPoint F w a m) : ℤ) : ℚ)) ^ 2 / qP ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by exact_mod_cast hneg.le)
  linarith

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
