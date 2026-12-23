/-
The genus of a surface that is folded along a circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Foldings
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.TypeUnion

/-!
# The genus of a double

A surface that is folded along a circle to a surface of genus `g` has the genus `2 g`.

## Main results

* `FurtherProofs.FloerNaturality.IsFolding.isOfType`.
-/

noncomputable section

open Set Function Metric Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

variable {F D : BasedSurface} {q : D → F} {A B : Set D} {d : EuclideanSpace ℝ (Fin 2) → F} {r : ℝ}

/-- The points of a surface are planar. -/
private theorem isPlanarAt (x : F) : Surface.IsPlanarAt x :=
  ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩

/-- A half of a folded surface has one boundary circle. -/
private theorem IsFolding.isOfType_left (h : IsFolding q A B d r) (hd : IsOpenEmbedding d)
    (hr : 0 < r) {g : ℕ} (hF : Surface.IsOfType F g 0 0) : Surface.IsOfType A g 1 0 := by
  have h1 := hF.compl_image_ball (hd.comp (Homeomorph.smulOfNeZero r hr.ne').isOpenEmbedding)
    fun v => isPlanarAt _
  have h2 : (d ∘ Homeomorph.smulOfNeZero r hr.ne') '' ball 0 1 = d '' ball 0 r := by
    rw [image_comp]
    congr 1
    show (r • ·) '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1 = _
    rw [image_smul, _root_.smul_ball hr.ne', smul_zero, mul_one, Real.norm_of_nonneg hr.le]
  rw [h2, ← h.image_left] at h1
  have : CompactSpace A := isCompact_iff_compactSpace.1 h.isClosed_left.isCompact
  have h3 : Continuous (h.injOn_left.bijOn_image.equiv q) :=
    (h.continuous.comp continuous_subtype_val).subtype_mk _
  exact h1.of_homeomorph h3.homeoOfEquivCompactToT2.symm

/-- **The genus of a double.** -/
theorem IsFolding.isOfType (h : IsFolding q A B d r) (hd : IsOpenEmbedding d) (hr : 0 < r) {g : ℕ}
    (hF : Surface.IsOfType F g 0 0) : Surface.IsOfType D (g + g) 0 0 := by
  obtain ⟨u, hu⟩ := h.exists_isHalf hd.continuous
  have hA := h.isOfType_left hd hr hF
  have hB := h.symm.isOfType_left hd hr hF
  let κ : Circle → EuclideanSpace ℝ (Fin 2) := fun z => r • Complex.orthonormalBasisOneI.repr z
  have hκ : ∀ z, κ z ∈ sphere 0 r := fun z => by
    rw [mem_sphere_zero_iff_norm, norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg hr.le]
  have hκi : Injective κ := fun z w hzw => Subtype.ext
    (Complex.orthonormalBasisOneI.repr.injective (smul_right_injective _ hr.ne' hzw))
  have hκd : ∀ z, d (κ z) ∉ d '' ball 0 r := fun z => by
    rw [hd.injective.mem_set_image, mem_ball]
    exact (hκ z).not_lt
  let γ : Circle → D := fun z => u (d (κ z))
  have hγ : Continuous γ := hu.continuousOn.comp_continuous (hd.continuous.comp
    ((Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).const_smul r)) hκd
  have hγi : Injective γ := fun z w hzw => hκi (hd.injective (by
    rw [← hu.apply_eq _ (hκd z), ← hu.apply_eq _ (hκd w)]
    exact congrArg q hzw))
  have hAB : A ∩ B = range γ := by
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, hwy⟩ := h.inter_eq.le hy
      obtain ⟨x, hx, rfl⟩ := hu.image_eq.ge hy.1
      rw [hu.apply_eq x hx] at hwy
      refine ⟨⟨Complex.orthonormalBasisOneI.repr.symm (r⁻¹ • w), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [LinearIsometryEquiv.norm_map, norm_smul, mem_sphere_zero_iff_norm.1 hw, norm_inv,
          Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
      · simp only [γ, κ, LinearIsometryEquiv.apply_symm_apply, smul_inv_smul₀ hr.ne', hwy]
    · rintro ⟨z, rfl⟩
      refine h.inter_eq.ge ?_
      rw [mem_preimage, hu.apply_eq _ (hκd z)]
      exact ⟨κ z, hκ z, rfl⟩
  have hpl : ∀ {P Q : Set D}, P ∪ Q = univ → P ∩ Q = range γ → IsClosed Q →
      Surface.IsOfType P g 1 0 → ∀ x : P, (x : D) ∈ range γ → ¬Surface.IsPlanarAt x := by
    rintro P Q hPQ hPQ' hQ hP ⟨_, hx⟩ ⟨z, rfl⟩
    refine hP.not_isPlanarAt_of_isOpen_diff isPlanarAt hγ hγi (hPQ' ▸ inter_subset_left) ?_ z
    have : P \ range γ = Qᶜ := by
      rw [← hPQ']
      ext y
      exact ⟨fun h h' => h.2 ⟨h.1, h'⟩, fun h =>
        ⟨(hPQ.ge (mem_univ y)).resolve_right h, fun h' => h h'.2⟩⟩
    rw [this]
    exact hQ.isOpen_compl
  have h1 := hA.union_of_inter_eq_range (n₁ := 0) (n₂ := 0) hB hγ hγi hAB
    (hpl h.union_eq hAB h.isClosed_right hA)
    (hpl ((union_comm _ _).trans h.union_eq) ((inter_comm _ _).trans hAB) h.isClosed_left hB)
  rw [h.union_eq] at h1
  exact h1.of_homeomorph (Homeomorph.Set.univ D)

end FurtherProofs.FloerNaturality

end
