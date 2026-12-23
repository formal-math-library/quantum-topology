/-
Stabilisations of Heegaard splittings, smooth and with corners.
-/
import Canon.Bridge.Proofs.Heegaard.Stabilise
import Canon.Lemmas.Links2.Proofs.Casson.RoundedHandle
import Canon.Lemmas.Links2.Proofs.Casson.SideChart
import Canon.Lemmas.Manifold.BallChart
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Retraction

/-!
# Stabilisations of Heegaard splittings

A stabilisation of a smooth Heegaard splitting adds to the first handlebody a tube with rounded
corners in a smooth chart.  The proofs about splittings of homology spheres add half a solid torus
with corners in a topological chart.  Every smooth stabilisation is one of these, and each of these
becomes a smooth stabilisation under a homeomorphism of the manifold that keeps both handlebodies of
the given splitting.

## Main results

* `Published2.Links.CassonStabilisation.isStabilisation`: smooth stabilisations are stabilisations
  in the sense of the proofs.
* `Published2.Links.CassonStabilisation.isStabilisation_iff`: the comparison.
-/

open Set Filter Topology Function Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CassonStabilisation

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Canon.CassonHeegaard (unknottedHandle isCompact_unknottedHandle)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {H₁ H₂ K₁ K₂ : Set M}

/-- The second piece of a splitting is the closure of the complement of the first. -/
theorem closure_compl_fst (h : IsSmoothHeegaardSplitting g H₁ H₂) : closure H₁ᶜ = H₂ := by
  rw [closure_eq_self_union_frontier, frontier_compl, ← h.inter_eq_frontier_fst]
  ext x
  have := h.union_eq_univ.ge (mem_univ x)
  simp only [mem_union, mem_compl_iff, mem_inter_iff] at this ⊢
  tauto

omit [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
/-- The closure of what is left when a closed set is added to the first piece. -/
theorem closure_compl_union (h : closure H₁ᶜ = H₂) {W : Set M} (hW : IsClosed W) :
    closure (H₁ ∪ W)ᶜ = closure (H₂ \ W) := by
  refine (closure_mono ?_).antisymm (closure_minimal ?_ isClosed_closure)
  · rw [compl_union]
    exact inter_subset_inter_left _ (h ▸ subset_closure)
  · rw [sdiff_eq, inter_comm, ← h, compl_union, inter_comm H₁ᶜ]
    exact hW.isOpen_compl.inter_closure

omit [IsManifold (𝓡 3) ∞ M] in
/-- The rounded handle in a smooth chart is the handle with corners in a topological one. -/
theorem exists_chart (h : closure H₁ᶜ = H₂) {φ : E3 → M} {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hanti : Antitone χ) (hz : ∀ s, 1 / 16 ≤ s → χ s = 0) (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) (h₁ : φ ⁻¹' H₁ = {q | q 2 ≤ 0}) (h₂ : φ ⁻¹' H₂ = {q | 0 ≤ q 2}) :
    ∃ ψ : E3 → M, IsOpenEmbedding ψ ∧ ψ 0 = φ 0 ∧ ψ ⁻¹' H₁ = {v | v 2 ≤ 0} ∧
      ψ ⁻¹' H₂ = {v | 0 ≤ v 2} ∧ H₁ ∪ φ '' stabilisationModel χ = H₁ ∪ ψ '' unknottedHandle ∧
      closure (H₁ ∪ φ '' stabilisationModel χ)ᶜ = closure (H₂ \ ψ '' unknottedHandle) := by
  obtain ⟨G, hG0, hG₁, hG₂, hG⟩ := RoundedHandle.exists_homeomorph_handle hχ hanti hz
  have hemb : IsOpenEmbedding φ := .of_continuous_injective_isOpenMap hφ.contMDiff.continuous hinj
    hφ.isLocalHomeomorph.isOpenMap
  have hψ : IsOpenEmbedding (φ ∘ G.symm) := hemb.comp G.symm.isOpenEmbedding
  have hside : ∀ q, φ q ∈ H₁ ↔ q 2 ≤ 0 := fun q => Set.ext_iff.1 h₁ q
  have hside' : ∀ q, φ q ∈ H₂ ↔ 0 ≤ q 2 := fun q => Set.ext_iff.1 h₂ q
  have e : H₁ ∪ φ '' stabilisationModel χ = H₁ ∪ (φ ∘ G.symm) '' unknottedHandle := by
    ext x
    refine or_congr_right' fun hx => ?_
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨G q, (hG q (not_le.1 (mt (hside q).2 hx))).2 hq, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨G.symm v, (hG _ (not_le.1 (mt (hside _).2 hx))).1 (by simpa using hv), rfl⟩
  refine ⟨φ ∘ G.symm, hψ, ?_, Set.ext fun v => ?_, Set.ext fun v => ?_, e, ?_⟩
  · rw [comp_apply, show G.symm 0 = 0 from G.symm_apply_eq.2 hG0.symm]
  · exact (hside _).trans (by rw [← hG₁, G.apply_symm_apply]; rfl)
  · exact (hside' _).trans (by rw [← hG₂, G.apply_symm_apply]; rfl)
  · rw [e, closure_compl_union h (isCompact_unknottedHandle.image hψ.continuous).isClosed]

/-- **Smooth stabilisations are stabilisations in the sense of the proofs.** -/
theorem isStabilisation (h : IsSmoothHeegaardSplitting g H₁ H₂)
    (hs : Manifold3.IsStabilisation H₁ H₂ K₁ K₂) :
    Canon.CassonHeegaard.IsStabilisation H₁ H₂ K₁ K₂ := by
  obtain ⟨φ, χ, hχ, hanti, -, hz, hφ, hinj, h₁, h₂, rfl, rfl⟩ := hs
  obtain ⟨ψ, hψ, -, hψ₁, hψ₂, e, e'⟩ :=
    exists_chart (closure_compl_fst h) hχ.continuous hanti hz hφ hinj h₁ h₂
  exact ⟨ψ, hψ, hψ₁, hψ₂, e, e'⟩

/-- A smooth chart about a point of the surface in which the pieces are the half-spaces. -/
theorem exists_smooth_chart (h : IsSmoothHeegaardSplitting g H₁ H₂) {x : M} (hx : x ∈ H₁ ∩ H₂) :
    ∃ φ : E3 → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Injective φ ∧ φ 0 = x ∧
      φ ⁻¹' H₁ = {q | q 2 ≤ 0} ∧ φ ⁻¹' H₂ = {q | 0 ≤ q 2} := by
  obtain ⟨u, hu⟩ := Bridge.exists_isSideBicollar_of_isSmoothHandlebody h.isSmoothHandlebody_fst
  obtain ⟨p, rfl⟩ : ∃ p, u (p, 0) = x := by
    rw [h.inter_eq_frontier_fst, hu.frontier_eq] at hx
    exact hx
  obtain ⟨a, ha, hai, rfl⟩ := Manifold.exists_ballChart (E := E2) p
  set φ : E3 → M := fun q => u (Prod.map a id (Bridge.planeTimesLine q))
  have h1 : ∀ q, φ q ∈ H₁ ↔ q 2 ≤ 0 := fun q => hu.mem_iff _ _
  have h12 : ∀ q, φ q ∈ H₁ ∩ H₂ ↔ q 2 = 0 := fun q => by
    rw [h.inter_eq_frontier_fst, hu.frontier_eq]
    refine ⟨fun ⟨s, hs⟩ => (congrArg Prod.snd (hu.injective hs)).symm,
      fun hq => ⟨a !₂[q 0, q 1], ?_⟩⟩
    show u (a !₂[q 0, q 1], 0) = u (a !₂[q 0, q 1], q 2)
    rw [hq]
  refine ⟨φ, fun q => ((Bridge.planeTimesLine.isLocalDiffeomorph q).comp _ _
      ((ha.prodMap (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph) _)).comp _ _
      (hu.isLocalDiffeomorph _),
    hu.injective.comp ((hai.prodMap injective_id).comp Bridge.planeTimesLine.injective), ?_,
    Set.ext h1, Set.ext fun q => ?_⟩
  · have : (!₂[(0 : ℝ), 0] : E2) = 0 := by ext i; fin_cases i <;> rfl
    show u (a !₂[(0 : ℝ), 0], 0) = _
    rw [this]
  · refine ⟨fun hq => not_lt.1 fun hlt => hlt.ne ((h12 q).1 ⟨(h1 q).2 hlt.le, hq⟩), fun hq => ?_⟩
    rcases (show 0 ≤ q 2 from hq).eq_or_lt with heq | hlt
    · exact ((h12 q).2 heq.symm).2
    · exact (h.union_eq_univ.ge (mem_univ _)).resolve_left (mt (h1 q).1 hlt.not_ge)

/-- The coordinates of space with the first two as a complex number. -/
def sideCoords : ℂ × ℝ ≃ₜ E3 where
  toFun p := !₂[p.1.re, p.1.im, p.2]
  invFun q := (⟨q 0, q 1⟩, q 2)
  left_inv p := by simp
  right_inv q := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have : (fun q : E3 => ((⟨q 0, q 1⟩ : ℂ), q 2)) =
        fun q => ((q 0 : ℂ) + q 1 * Complex.I, q 2) := by
      funext q
      simp [Complex.mk_eq_add_mul_I]
    rw [this]
    fun_prop

/-- **Stabilisations with corners are smooth ones up to homeomorphism.**  A pair of sets is a
stabilisation of a smooth Heegaard splitting in the sense of the proofs exactly when some
homeomorphism of the manifold that keeps both pieces of the splitting takes it to a smooth
stabilisation. -/
theorem isStabilisation_iff (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    Canon.CassonHeegaard.IsStabilisation H₁ H₂ K₁ K₂ ↔
      ∃ Λ : M ≃ₜ M, Λ '' H₁ = H₁ ∧ Λ '' H₂ = H₂ ∧
        Manifold3.IsStabilisation H₁ H₂ (Λ '' K₁) (Λ '' K₂) := by
  have hcl := closure_compl_fst h
  constructor
  · rintro ⟨φ₀, hφ₀, h₀₁, h₀₂, rfl, rfl⟩
    have hs₁ : ∀ q, φ₀ q ∈ H₁ ↔ q 2 ≤ 0 := fun q => Set.ext_iff.1 h₀₁ q
    have hs₂ : ∀ q, φ₀ q ∈ H₂ ↔ 0 ≤ q 2 := fun q => Set.ext_iff.1 h₀₂ q
    -- a smooth stabilisation about the same point
    obtain ⟨φ, hφ, hinj, hφ0, h₁, h₂⟩ :=
      exists_smooth_chart h ⟨(hs₁ 0).2 (by simp), (hs₂ 0).2 (by simp)⟩
    obtain ⟨hχ, hanti, hpos, hz⟩ := Bridge.HeegaardStable.standardProfile_spec
    obtain ⟨ψ, hψ, hψ0, hψ₁, hψ₂, e, e'⟩ := exists_chart hcl hχ.continuous hanti hz hφ hinj h₁ h₂
    obtain ⟨u, hu⟩ := Bridge.exists_isSideBicollar_of_isSmoothHandlebody h.isSmoothHandlebody_fst
    have hα : SideChart.IsSideChart H₁ H₂ (φ₀ ∘ sideCoords) :=
      ⟨hφ₀.comp sideCoords.isOpenEmbedding, fun p => hs₁ _, fun p => hs₂ _⟩
    have hβ : SideChart.IsSideChart H₁ H₂ (ψ ∘ sideCoords) :=
      ⟨hψ.comp sideCoords.isOpenEmbedding, fun p => Set.ext_iff.1 hψ₁ _,
        fun p => Set.ext_iff.1 hψ₂ _⟩
    have h0 : sideCoords 0 = 0 := by ext i; fin_cases i <;> rfl
    obtain ⟨Λ, hΛ, him⟩ := hα.exists_image_eq hβ hu.isClosed (hcl ▸ isClosed_closure)
      h.union_eq_univ (by rw [comp_apply, comp_apply, h0, hψ0, hφ0])
      (W := sideCoords ⁻¹' unknottedHandle)
      (sideCoords.isCompact_preimage.2 isCompact_unknottedHandle).isBounded fun p hp => by
        simpa [sideCoords, unknottedHandle] using hp
    rw [image_comp, image_comp, sideCoords.image_preimage] at him
    have hΛ₁ : Λ '' H₁ = H₁ := by
      ext x
      rw [← Λ.apply_symm_apply x, Λ.injective.mem_set_image, (hΛ _).1]
    have hΛ₂ : Λ '' H₂ = H₂ := by
      ext x
      rw [← Λ.apply_symm_apply x, Λ.injective.mem_set_image, (hΛ _).2]
    refine ⟨Λ, hΛ₁, hΛ₂, φ, _, hχ, hanti, hpos, hz, hφ, hinj, h₁, h₂, ?_, ?_⟩
    · rw [image_union, hΛ₁, him, e]
    · rw [image_union, hΛ₁, him, Λ.image_closure, image_sdiff Λ.injective, hΛ₂, him, ← e', e]
  · rintro ⟨Λ, hΛ₁, hΛ₂, hs⟩
    obtain ⟨ψ, hψ, hψ₁, hψ₂, e, e'⟩ := isStabilisation h hs
    have hW : Λ '' ((Λ.symm ∘ ψ) '' unknottedHandle) = ψ '' unknottedHandle := by
      rw [← image_comp]
      congr 1
      ext v
      simp
    refine ⟨Λ.symm ∘ ψ, Λ.symm.isOpenEmbedding.comp hψ, ?_, ?_, ?_, ?_⟩
    · rw [← hψ₁, preimage_comp, ← Λ.image_eq_preimage_symm, hΛ₁]
    · rw [← hψ₂, preimage_comp, ← Λ.image_eq_preimage_symm, hΛ₂]
    · refine Λ.injective.image_injective ?_
      rw [e, image_union, hΛ₁, hW]
    · refine Λ.injective.image_injective ?_
      rw [e', Λ.image_closure, image_sdiff Λ.injective, hΛ₂, hW]

end Published2.Links.CassonStabilisation

end
