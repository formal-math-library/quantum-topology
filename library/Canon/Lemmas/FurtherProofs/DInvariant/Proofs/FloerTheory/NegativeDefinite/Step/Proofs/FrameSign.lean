import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Proofs.SpinClassCard
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.FrameSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.TripleRankOne

/-!
# The sign of the two-handle at a frame

With the lower circles the meridian system, the middle family and the longitude family give the
manifolds `M`, `N` and `Y`, and the last column of the middle matrix is that of the longitude less
that of the meridian.  So the determinant of `N` is that of `Y` less that of `M`, and when the
orders of the first homology groups of `M` and `Y` add to that of `N` it has the sign opposite to
that of `M`.  As the last meridian and middle circles cross negatively, the intersection form is
negative of rank one; its domain takes at the basepoints of a pushed frame values in arithmetic
progression with a nonzero step (Ozsváth and Szabó, Section 9 of *Holomorphic disks and
three-manifold invariants: properties and applications*, and Lemma 2.19).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.algebraicIntersection_lower_middle`: next
  to the lower circles the middle family is the meridian system off the torus.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.crossing_mul_det_mul_det_pos`: the sign.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_frame_negative`: the domain and the
  signature. -/

open scoped Manifold ContDiff Matrix

open Set Function Topology Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Matrix
  FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Winding
  FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {ε : ℝ} {hε : 0 < ε}
  {hε' : ε ≤ 1}

/-- Two families of a small frame are transverse. -/
theorem isTransversePair_families (hs : F.IsSmall Q K circ lo hi ch q hε hε') {i j : Fin 4}
    (hij : i ≠ j) : IsTransversePair (F.families hε hε' i) (F.families hε hε' j) :=
  fun k l s u e => by
    have h0 := hs.crosses i j hij k l s u e
    rw [crossingSign]
    rcases lt_or_gt_of_ne h0 with h' | h'
    · rw [sign_neg h']; decide
    · rw [sign_pos h']; decide

/-- **Off the torus the middle family meets the lower circles as the meridian system does.** -/
theorem algebraicIntersection_lower_middle (hs : F.IsSmall Q K circ lo hi ch q hε hε')
    (i j : Fin (t + 1)) (hj : j ≠ Fin.last t) :
    algebraicIntersection (F.lower i) (F.middleSystem hε hε' j) =
      algebraicIntersection (F.lower i) (F.meridianSystem j) := by
  obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
  exact algebraicIntersection_middle_castSucc F hε hs.lt_half hs.le_radius F.lower_isSmoothEmbedding
    (isTransversePair_families hs (i := 0) (j := 1) (by decide))
    (isTransversePair_families hs (i := 0) (j := 2) (by decide)) i j

variable [Nonempty S] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀] [IsManifold (𝓡 3) ∞ M₀]
  {o₀ : Manifold.Orientation (𝓡 3) M₀} {A₀ B₀ : Set M₀} {ι₀ : S → M₀} {w₀ : Fin 1 → M₀}
  {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁]
  {o₁ : Manifold.Orientation (𝓡 3) M₁} {A₁ B₁ : Set M₁} {ι₁ : S → M₁} {w₁ : Fin 1 → M₁}
  {M₃ : Type} [TopologicalSpace M₃] [T2Space M₃]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₃] [IsManifold (𝓡 3) ∞ M₃]
  {o₃ : Manifold.Orientation (𝓡 3) M₃} {A₃ B₃ : Set M₃} {ι₃ : S → M₃} {w₃ : Fin 1 → M₃}

omit [Nonempty S] in
/-- **The sign of the two-handle.**  If the numbers of structures of the fillings by the meridian
and by the longitude add to that of the middle one, the crossing of the last circles times the two
determinants is positive. -/
theorem crossing_mul_det_mul_det_pos (hs : F.IsSmall Q K circ lo hi ch q hε hε')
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
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) M₁) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀) +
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
  have e₀ := natAbs_det_eq_firstHomologyOrder ha hb t₁ d₀
  have e₁ := natAbs_det_eq_firstHomologyOrder ha hc' t₂ d₁
  have e₃ := natAbs_det_eq_firstHomologyOrder ha he t₃ d₃
  have hne := det_ne_zero_of_isRationalHomologySphere ha hb t₁ d₀ hM₀
  have := hM₀.2.2.1
  have := hM₁.2.2.1
  have := hM₃.2.2.1
  rw [(finite_and_natCard_vectorFieldClass o₁ hM₁).2,
    (finite_and_natCard_vectorFieldClass o₀ hM₀).2,
    (finite_and_natCard_vectorFieldClass o₃ hM₃).2, ← e₀, ← e₁, ← e₃] at hcard
  set A := intersectionMatrix F.lower F.meridianSystem
  set B := intersectionMatrix F.lower (F.middleSystem hε hε')
  set C := intersectionMatrix F.lower (F.longitudeSystem ε)
  change B.det.natAbs = A.det.natAbs + C.det.natAbs at hcard
  change A.det ≠ 0 at hne
  -- the determinants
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
  rw [show algebraicIntersection (F.meridianSystem (Fin.last t))
    (F.middleSystem hε hε' (Fin.last t)) = -1 from algebraicIntersection_last F hε hlt hr]
  have h' : ((B.det.natAbs : ℕ) : ℤ) = A.det.natAbs + C.det.natAbs := by exact_mod_cast hcard
  push_cast [Int.natCast_natAbs, hsum] at h'
  have hneg : B.det * A.det < 0 := by
    rcases lt_or_gt_of_ne hne with ha' | ha' <;> rcases le_or_gt 0 B.det with hb' | hb'
    · rcases eq_or_lt_of_le hb' with hb0 | hb0
      · rw [← hb0, abs_zero] at h'
        linarith [abs_pos.2 hne, abs_nonneg ((0 : ℤ) + A.det)]
      · exact mul_neg_of_pos_of_neg hb0 ha'
    · rw [abs_of_neg ha', abs_of_neg hb', abs_of_neg (by linarith : B.det + A.det < 0)] at h'
      linarith
    · rw [abs_of_pos ha', abs_of_nonneg hb', abs_of_pos (by linarith : 0 < B.det + A.det)] at h'
      linarith
    · exact mul_neg_of_neg_of_pos hb' ha'
  linarith

/-- **The domain of the two-handle at a pushed frame.**  When the numbers of structures of the
fillings by the meridian and by the longitude add to that of the middle one, some periodic domain
of the triple of the frame at `m` turns has negative square and grows by one nonzero step from
each basepoint of the annulus to the next, and the triple has signature `-1`. -/
theorem exists_frame_negative {F : TriangleFrame S t} {a : ℕ} {w : ℝ} (h : IsPush F a w)
    (ha : 0 < a) {m : ℕ} (hm : m ≤ a) (hs : (h.frame ha hm).IsSmall Q K circ lo hi ch q hε hε')
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet ((h.frame ha hm).families hε hε' i))ᶜ)
    (hg : IsFlatGraph F w (diagonalHeight (η := 1 / 8) (by norm_num) (by norm_num) hε hε'
      (3 / 10)))
    (d₀ : IsComplexHeegaardDiagram o₀ (t + 1) 1 A₀ B₀
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (h.frame ha hm).lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₀ ∘ (h.frame ha hm).meridianSystem k) w₀ ι₀)
    (hM₀ : Manifold3.IsRationalHomologySphere (𝓡 3) M₀)
    (d₁ : IsComplexHeegaardDiagram o₁ (t + 1) 1 A₁ B₁
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ (h.frame ha hm).lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₁ ∘ (h.frame ha hm).middleSystem hε hε' k) w₁ ι₁)
    (hM₁ : Manifold3.IsRationalHomologySphere (𝓡 3) M₁)
    (d₃ : IsComplexHeegaardDiagram o₃ (t + 1) 1 A₃ B₃
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).lower k)
      (fun k : Fin (t + 1 + 1 - 1) => ι₃ ∘ (h.frame ha hm).longitudeSystem ε k) w₃ ι₃)
    (hM₃ : Manifold3.IsRationalHomologySphere (𝓡 3) M₃)
    (hcard : Nat.card (Manifold.VectorFieldClass (𝓡 3) M₁) =
      Nat.card (Manifold.VectorFieldClass (𝓡 3) M₀) +
        Nat.card (Manifold.VectorFieldClass (𝓡 3) M₃))
    {x y v : SymmetricProductSpace S (t + 1)}
    (ψ : TriangleClass (torus (range ∘ (h.frame ha hm).lower))
      (torus (range ∘ (h.frame ha hm).meridianSystem))
      (torus (range ∘ (h.frame ha hm).middleSystem hε hε')) x y v) :
    ∃ (P : S → ℤ) (u qP : ℤ),
      IsTriplyPeriodicDomain (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) P ∧
        HasIntersectionPairing (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) P P qP ∧
        qP < 0 ∧ u ≠ 0 ∧
        (∀ i ≤ a, P (pushPoint F w a i) - P (pushPoint F w a m) = u * ((i : ℤ) - m)) ∧
        IsTripleSignature (h.frame ha hm).lower (h.frame ha hm).meridianSystem
          ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a m) (-1) := by
  set G := h.frame ha hm
  have hlt := hs.lt_half
  have hr := hs.le_radius
  have hT : IsPointedTriple G.lower G.meridianSystem (G.middleSystem hε hε')
      (pushPoint F w a m) := isPointedTriple_frame hs hS hc
  have hlike := algebraicIntersection_lower_middle hs
  have hbc := fun i j => algebraicIntersection_meridian_middle_eq_zero G hε hlt hr (i := i) (j := j)
  have hpos := crossing_mul_det_mul_det_pos hs hc d₀ hM₀ d₁ hM₁ d₃ hM₃ hcard
  obtain ⟨P, qP, hqP, hne⟩ := exists_frame_periodic hs hS hc d₀ hM₀ d₁ hM₁ ψ
  obtain ⟨pa, pb, pc, _, _, _, hP, -, -⟩ := id hqP
  have hu : pc (Fin.last t) ≠ 0 := fun h0 => by
    have e := pairing_mul_det hT hlike hbc hqP hP hP
    rw [h0, mul_zero, mul_eq_zero] at e
    exact e.elim hne (right_ne_zero_of_mul hpos.ne')
  refine ⟨P, pc (Fin.last t), qP, ⟨pa, pb, pc, hP⟩, hqP,
    square_neg_of_pos hT hlike hbc hpos hqP hne, hu, fun i hi => ?_,
    isTripleSignature_neg_one hT hlike hbc hpos hqP hne⟩
  have hother : ∀ k, ∀ x ∈ cross F.radius,
      F.torus x ∉ range (G.middleSystem hε hε' (Fin.castSucc k)) := by
    rintro k x hx ⟨z, hz⟩
    simp only [G, IsPush.frame, TriangleFrame.middleSystem, Fin.snoc_castSucc, graphCircle,
      circleDescent] at hz
    exact F.band_ne_torus k _ (abs_middleGraph_lt hε (by linarith) _) x hx hz
  have e := h.domain_sub_eq ha (c := G.middleSystem hε hε')
    (Diag.isCurveFamily_of_isSmoothEmbedding
      (G.isSmoothEmbedding_middleSystem hε (by linarith) hr)
      (G.disjoint_middleSystem hε (by linarith) hr)) hg
    (by simp [G, IsPush.frame, TriangleFrame.middleSystem]; rfl)
    hother (jc := pc) (by exact hP) hm hi
  rw [e, mul_comm]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
