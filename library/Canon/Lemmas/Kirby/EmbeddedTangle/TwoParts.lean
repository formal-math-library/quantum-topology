/-
Kirby tangles in the cube that consist of two parts.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.PartMoves

/-!
# Two parts of a Kirby tangle in the cube

Isotopies of two disjoint parts of the cube are one isotopy of the cube.  When a Kirby tangle
consists of two parts, so do its half planes.

## Main results

* `Kirby.CubeTangle.exists_isSupportedFamily_parts`: isotopies of two parts.
* `Kirby.CubeTangle.halfPlanes_eq_of_hasPart`: the half planes of two parts.
-/

open Filter Function Set TangleB Manifold Topology

noncomputable section

namespace Kirby.CubeTangle

/-- **Isotopies of two parts** of the box are one isotopy of the box. -/
theorem exists_isSupportedFamily_parts {φ₁ φ₂ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h₁ : IsPartMap φ₁)
    (h₂ : IsPartMap φ₂) {S : Set (ℝ × ℝ × ℝ)} (hS : openBox 1 1 ⊆ S)
    (h₁₂ : ∀ q ∈ S, φ₁ q ∉ φ₂ '' openBox 1 1) (h₂₁ : ∀ q ∈ S, φ₂ q ∉ φ₁ '' openBox 1 1)
    {Θ₁ Θ₂ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (H₁ : IsSupportedFamily (openBox 1 1) Θ₁)
    (H₂ : IsSupportedFamily (openBox 1 1) Θ₂) : ∃ Θ, IsSupportedFamily (openBox 1 1) Θ ∧
      (∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∈ S →
        pushPair (Θ 1) (pushPair φ₁ q) = pushPair φ₁ (pushPair (Θ₁ 1) q)) ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1 ∈ S →
        pushPair (Θ 1) (pushPair φ₂ q) = pushPair φ₂ (pushPair (Θ₂ 1) q) := by
  obtain ⟨R₁, hR₁, e₁⟩ := h₁.isSupportedFamily H₁
  obtain ⟨R₂, hR₂, e₂⟩ := h₂.isSupportedFamily H₂
  have hm {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsPartMap φ) : φ '' openBox 1 1 ⊆ openBox 1 1 :=
    image_subset_iff.2 h.1
  have hd {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsPartMap φ) : Differentiable ℝ φ :=
    h.exists_inverse.1.differentiable (by simp)
  have key {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : IsPartMap φ) {O : Set (ℝ × ℝ × ℝ)}
      {Θ R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : IsSupportedFamily (openBox 1 1) Θ)
      (hR : IsSupportedFamily O R) (e : ∀ t q, R t (φ q) = φ (Θ t q))
      (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
      pushPair (R 1) (pushPair φ q) = pushPair φ (pushPair (Θ 1) q) := by
    have h1 := congrFun (pushPair_comp (hd h) ((hR.contDiff 1).differentiable (by simp))) q
    have h2 := congrFun (pushPair_comp ((hΘ.contDiff 1).differentiable (by simp)) (hd h)) q
    rw [comp_apply] at h1 h2
    rw [← h1, ← h2, show R 1 ∘ φ = φ ∘ Θ 1 from funext (e 1)]
  refine ⟨fun t p => R₂ t (R₁ t p), (hR₂.mono (hm h₂)).comp (hR₁.mono (hm h₁)), fun q hq => ?_,
    fun q hq => ?_⟩
  · rw [← key h₁ H₁ hR₁ e₁]
    have h3 : R₁ 1 (φ₁ q.1) ∉ φ₂ '' openBox 1 1 := by
      rw [e₁]
      refine h₁₂ _ ?_
      by_cases h : q.1 ∈ openBox 1 1
      · exact hS (H₁.mapsTo 1 h)
      · rwa [H₁.eq_of_notMem 1 h]
    have h4 : (fun p => R₂ 1 (R₁ 1 p)) =ᶠ[𝓝 (φ₁ q.1)] R₁ 1 :=
      ((hR₁.contDiff 1).continuous.tendsto _).eventually (hR₂.eventually_eq 1 h3)
    simp only [pushPair, h4.eq_of_nhds, h4.fderiv_eq]
  · rw [← key h₂ H₂ hR₂ e₂]
    have h4 : (fun p => R₂ 1 (R₁ 1 p)) =ᶠ[𝓝 (φ₂ q.1)] R₂ 1 :=
      (hR₁.eventually_eq 1 (h₂₁ _ hq)).mono fun p hp => congrArg _ hp
    simp only [pushPair, h4.eq_of_nhds, h4.fderiv_eq]

variable {X Y Z X₁ Y₁ X₂ Y₂ : Finset ℝ} {φ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {L : CubeTangle X₁ Y₁}
  {M : CubeTangle X₂ Y₂} {K : CubeTangle X Y} {C : Set (ℝ × ℝ × ℝ)} {𝒞 𝒞' : Set (Set (ℝ × ℝ × ℝ))}

/-- The half planes of the whole at the points of a part are those of the part. -/
theorem HasPart.mem_image_halfPlanes (h : HasPart φ L K C 𝒞) (hφ : IsPartMap φ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ halfPlanes K.toKirbyTangle.toFramedTangleB)
    (hp : q.1 ∈ φ '' L.undotted) :
    q ∈ pushPair φ '' halfPlanes L.toKirbyTangle.toFramedTangleB := by
  obtain ⟨p, hp, e⟩ := hp
  have hu := mem_halfPlanes_of_isBlackboard L.toKirbyTangle.isBlackboard hp
  have hu' := h.mem_halfPlanes hφ hu
  obtain ⟨j, hj, rfl⟩ := L.toKirbyTangle.carrier_eq_image_jets.subset hp
  obtain ⟨l, w, hw, hl⟩ := h.exists_mem_jets hφ hj
  have hv := L.toKirbyTangle.jets_subset_orientedCarrier hj
  have hl0 : l ≠ 0 := by
    rintro rfl
    obtain ⟨a, b, ha, hb, hd⟩ := hφ.exists_fderiv_eq j.1
    rw [hd, zero_smul, Prod.mk_eq_zero, Prod.mk_eq_zero, mul_eq_zero, mul_eq_zero] at hl
    exact L.toKirbyTangle.snd_ne_zero_of_mem_orientedCarrier hv (Prod.ext
      (hl.1.resolve_left ha) (Prod.ext hl.2.1 (hl.2.2.resolve_left hb)))
  obtain ⟨s, r, hs, e'⟩ := (mem_halfPlanes_iff hu'
    (K.toKirbyTangle.jets_subset_orientedCarrier hw)).1 (show (φ j.1, q.2) ∈ _ by rwa [e])
  refine ⟨(j.1, s • (0, -1, 0) + (r * l⁻¹) • j.2), (mem_halfPlanes_iff hu hv).2
    ⟨s, r * l⁻¹, hs, rfl⟩, Prod.ext e ?_⟩
  rw [pushPair, e', map_add, map_smul, map_smul, hl, smul_smul, mul_assoc, inv_mul_cancel₀ hl0,
    mul_one]

/-- The half planes of a Kirby tangle that consists of two parts. -/
theorem halfPlanes_eq_of_hasPart (hφ : IsPartMap φ) (hψ : IsPartMap ψ)
    (h : HasPart φ L K (ψ '' M.undotted) 𝒞) (h' : HasPart ψ M K (φ '' L.undotted) 𝒞') :
    halfPlanes K.toKirbyTangle.toFramedTangleB =
      pushPair φ '' halfPlanes L.toKirbyTangle.toFramedTangleB ∪
        pushPair ψ '' halfPlanes M.toKirbyTangle.toFramedTangleB := by
  refine Subset.antisymm (fun q hq => ?_) (union_subset ?_ ?_)
  · have h1 : q.1 ∈ K.undotted := (image_fst_halfPlanes _).subset (mem_image_of_mem _ hq)
    rw [h.undotted_eq] at h1
    exact h1.imp (h.mem_image_halfPlanes hφ hq) (h'.mem_image_halfPlanes hψ hq)
  · rintro _ ⟨q, hq, rfl⟩
    exact h.mem_halfPlanes hφ hq
  · rintro _ ⟨q, hq, rfl⟩
    exact h'.mem_halfPlanes hψ hq

end Kirby.CubeTangle

end
