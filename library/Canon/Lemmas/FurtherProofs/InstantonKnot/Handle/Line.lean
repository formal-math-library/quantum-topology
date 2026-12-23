/-
Dual lines on a manifold with a handle.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Gluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairLine

/-!
# Dual lines on a manifold with a handle

A manifold gets a handle in two balls off a curve.  A dual line of the curve is also one of the
curve in the new manifold, if it is changed near the handle.

## Main result

* `FurtherProofs.InstantonKnot.Handle.IsHandle.exists_isLineOf`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

open Official

variable {Y K : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace K] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K]
  {b : Bool → EuclideanSpace ℝ (Fin 3) → Y} {q : Y → K} {w : Set Y} {w' : Set K}
  {P : Y → Matrix (Fin 2) (Fin 2) ℂ}

/-- The images of closed balls in the charts of a handle are closed. -/
theorem IsHandle.isClosed_iUnion_image (h : IsHandle b q) (r : ℝ) :
    IsClosed (⋃ s, b s '' closedBall 0 r) :=
  isClosed_iUnion_of_finite fun s =>
    ((isCompact_closedBall 0 r).image (h.isOpenEmbedding s).continuous).isClosed

/-- A dual line which is constant near the handle goes over to the manifold with a handle. -/
theorem IsHandle.exists_isLineOf_of_eq (h : IsHandle b q) (hw : ∀ y ∈ outside b, q y ∈ w' ↔ y ∈ w)
    (hP : IsLineOf (𝓡 3) w P) {p : Matrix (Fin 2) (Fin 2) ℂ}
    (hp : ∀ s, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 2, P (b s z) = p) :
    ∃ P' : K → Matrix (Fin 2) (Fin 2) ℂ, IsLineOf (𝓡 3) w' P' ∧
      ∀ y ∈ outside b, P' (q y) = P y := by
  choose g hg using fun k => h.image_outside.ge (mem_univ k)
  have h1 (y : Y) (hy : y ∈ outside b) : P (g (q y)) = P y := by
    rcases (h.eq_iff _ (hg _).1 _ hy).1 (hg _).2 with h1 | ⟨s, z, hz, h1, h2⟩
    · rw [h1]
    · have h3 : 0 < ‖z‖ := one_half_pos.trans hz.1
      rw [h1, h2, hp s z (mem_ball_zero_iff.2 hz.2), hp (!s) _ (mem_ball_zero_iff.2 ?_)]
      rw [← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right,
        div_lt_iff₀ h3]
      linarith [hz.1]
  have h2 (i j : Fin 2) (y : Y) (hy : y ∈ outside b) :
      (fun k => P (g k) i j) ∘ q =ᶠ[𝓝 y] fun y => P y i j :=
    mem_of_superset ((h.isClosed_iUnion_image _).isOpen_compl.mem_nhds hy) fun x hx =>
      congrFun (congrFun (h1 x hx) i) j
  have h3 (i j : Fin 2) (y : Y) (hy : y ∈ outside b) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun k => P (g k) i j) (q y) :=
    (h.isLocalDiffeomorphOn ⟨y, hy⟩).contMDiffAt_comp_iff.1
      ((hP.contMDiff i j y).congr_of_eventuallyEq (h2 i j y hy))
  refine ⟨fun k => P (g k), ⟨⟨fun i j k => (hg k).2 ▸ h3 i j _ (hg k).1, fun k =>
    hP.exists_projectsOnto _⟩, fun k => ?_, fun k hk => ?_⟩, h1⟩
  · rw [hP.eq_zero_iff, ← hw _ (hg k).1, (hg k).2]
  · obtain ⟨y, hy, rfl⟩ := h.image_outside.ge (mem_univ k)
    have h4 := hP.surjective_mfderiv y ((hw y hy).1 hk)
    rw [← (h2 0 1 y hy).mfderiv_eq, mfderiv_comp y ((h3 0 1 y hy).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorphOn ⟨y, hy⟩).mdifferentiableAt (by simp))] at h4
    exact Surjective.of_comp h4

/-- **A dual line goes over to the manifold with a handle.** -/
theorem IsHandle.exists_isLineOf (h : IsHandle b q) (hb : ∀ s x, b s x ∉ w)
    (hw : ∀ y ∈ outside b, q y ∈ w' ↔ y ∈ w) (hP : IsLineOf (𝓡 3) w P) :
    ∃ P' : K → Matrix (Fin 2) (Fin 2) ℂ, IsLineOf (𝓡 3) w' P' ∧
      ∀ y, (∀ s x, b s x ≠ y) → P' (q y) = P y := by
  let β (p : Bool × EuclideanSpace ℝ (Fin 3)) : Y := b p.1 p.2
  have hβ : Injective β := by
    rintro ⟨s, z⟩ ⟨s', z'⟩ (hz : b s z = b s' z')
    cases s <;> cases s'
    · exact congrArg _ ((h.isOpenEmbedding _).injective hz)
    · exact (disjoint_left.1 h.disjoint ⟨z, rfl⟩ ⟨z', hz.symm⟩).elim
    · exact (disjoint_left.1 h.disjoint ⟨z', rfl⟩ ⟨z, hz⟩).elim
    · exact congrArg _ ((h.isOpenEmbedding _).injective hz)
  let ρ (z : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.smoothTransition (‖z‖ ^ 2 - 4)
  let f (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : ℂ := ρ z * (P (b s z) 1 0 / P (b s z) 0 0)
  let L : Y → Matrix (Fin 2) (Fin 2) ℂ := extend β (fun p => pairLine (1, f p.1 p.2)) P
  have hL (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : L (b s z) = pairLine (1, f s z) :=
    hβ.extend_apply _ _ (s, z)
  have hL' (y : Y) (hy : ∀ s x, b s x ≠ y) : L y = P y :=
    extend_apply' _ _ _ fun ⟨p, hp⟩ => hy _ _ hp
  have h0 (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : P (b s z) 0 0 ≠ 0 := fun h =>
    hb s z ((hP.eq_zero_iff _).1 h)
  have hf (s : Bool) : ContDiff ℝ ∞ (f s) := by
    have h1 (i j : Fin 2) : ContDiff ℝ ∞ fun z => P (b s z) i j :=
      ((hP.contMDiff i j).comp (h.isLocalDiffeomorph s).contMDiff).contDiff
    exact (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_norm_sq ℝ).sub contDiff_const))).mul ((h1 1 0).mul ((h1 0 0).inv (h0 s)))
  have hc (y : Y) : (∃ s z, b s z = y) ∨ ∀ s z, b s z ≠ y :=
    or_iff_not_imp_left.2 fun h s z hz => h ⟨s, z, hz⟩
  have h1 (y : Y) (hy : ∀ s x, b s x ≠ y) : L =ᶠ[𝓝 y] P := by
    have h2 : y ∉ ⋃ s, b s '' closedBall 0 3 := fun h2 => by
      obtain ⟨s, z, -, h2⟩ := mem_iUnion.1 h2
      exact hy s z h2
    filter_upwards [(h.isClosed_iUnion_image 3).isOpen_compl.mem_nhds h2] with x hx
    obtain ⟨s, z, rfl⟩ | h3 := hc x
    · have h4 : 3 < ‖z‖ := not_le.1 fun h4 =>
        hx (mem_iUnion.2 ⟨s, z, mem_closedBall_zero_iff.2 h4, rfl⟩)
      obtain ⟨u, hu⟩ := hP.exists_projectsOnto (b s z)
      have h5 : ρ z = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
      rw [hL, eq_pairLine_slope hu (h0 s z)]
      simp only [f, h5, Complex.ofReal_one, one_mul]
    · exact hL' x h3
  have hv (z : ℂ) : ((1, z) : ℂ × ℂ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have h2 : IsLineOf (𝓡 3) w L := by
    refine ⟨⟨fun i j y => ?_, fun y => ?_⟩, fun y => ?_, fun y hy => ?_⟩
    · obtain ⟨s, z, rfl⟩ | hy := hc y
      · refine (h.isLocalDiffeomorph s z).contMDiffAt_comp_iff.1 ?_
        exact (((contDiff_pairLine_right i j).comp (hf s)).contMDiff.congr fun z =>
          congrFun (congrFun (hL s z) i) j) z
      · exact (hP.contMDiff i j y).congr_of_eventuallyEq
          ((h1 y hy).mono fun x hx => congrFun (congrFun hx i) j)
    · obtain ⟨s, z, rfl⟩ | hy := hc y
      · exact ⟨_, hL s z ▸ projectsOnto_pairLine (hv _)⟩
      · exact hL' y hy ▸ hP.exists_projectsOnto y
    · obtain ⟨s, z, rfl⟩ | hy := hc y
      · simp [hL, pairLine_apply, hb s z, (lengthSq_pos (hv _)).ne']
      · rw [hL' y hy, hP.eq_zero_iff]
    · have h3 : (fun y => L y 0 1) =ᶠ[𝓝 y] fun y => P y 0 1 :=
        (h1 y fun s z h => hb s z (h ▸ hy)).mono fun x hx => congrFun (congrFun hx 0) 1
      rw [h3.mfderiv_eq]
      exact hP.surjective_mfderiv y hy
  obtain ⟨P', h3, h4⟩ := h.exists_isLineOf_of_eq hw h2 (p := pairLine (1, 0)) fun s z hz => by
    have h5 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
    have h6 : ρ z = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg z])
    simp only [hL, f, h6, Complex.ofReal_zero, zero_mul]
  refine ⟨P', h3, fun y hy => (h4 y fun h5 => ?_).trans (hL' y hy)⟩
  obtain ⟨s, z, -, h5⟩ := mem_iUnion.1 h5
  exact hy s z h5

end FurtherProofs.InstantonKnot.Handle

end
