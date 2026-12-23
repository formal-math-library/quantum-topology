/-
Injective maps between surfaces that are given by positive parametrizations.
-/
import Canon.Lemmas.Links3.Knot.TimeHessian
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# Injective maps between oriented surfaces

A continuous injective map between two surfaces, each oriented by its positive parametrizations,
preserves or reverses orientation at each point, in the sense of the local degree.  Both happen on
open sets, so only one of them happens on a connected piece of the surface.

## Main results

* `Knot.PreservesSurfaceOrientationAt`: the map is of local degree one in positive
  parametrizations; `Knot.PreservesSurfaceOrientationAt.isOrientationPreservingAt`: then it is in
  all of them.
* `Knot.PreservesSurfaceOrientationAt.of_isPreconnected`: on a connected piece of the surface one
  point decides.
-/

open Set Filter Topology Module
open scoped ContDiff

namespace Knot

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {S : Set E} {S' : Set E'} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)}
  {c' : E' → (E' →L[ℝ] ℝ) × (E' →L[ℝ] ℝ)} {F : E → E'} {V V₁ V' V₁' : Set (ℝ × ℝ)}
  {φ φ₁ : ℝ × ℝ → E} {φ' φ₁' : ℝ × ℝ → E'} {q q₁ q' : ℝ × ℝ} {g g₁ : ℝ × ℝ → ℝ × ℝ}

/-- The map `F` from the surface `S` to the surface `S'`, oriented by the pairs of forms `c` and
`c'`, preserves orientation at the point `p`: in some positive parametrizations of the two surfaces
it is a map `g` of the plane of local degree one. -/
def PreservesSurfaceOrientationAt (S : Set E) (c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (S' : Set E')
    (c' : E' → (E' →L[ℝ] ℝ) × (E' →L[ℝ] ℝ)) (F : E → E') (p : E) : Prop :=
  ∃ (V V' : Set (ℝ × ℝ)) (φ : ℝ × ℝ → E) (φ' : ℝ × ℝ → E') (q : ℝ × ℝ) (g : ℝ × ℝ → ℝ × ℝ),
    IsPositiveChart S c V φ ∧ IsPositiveChart S' c' V' φ' ∧ q ∈ V ∧ φ q = p ∧
      (∀ᶠ r in 𝓝 q, g r ∈ V' ∧ φ' (g r) = F (φ r)) ∧ IsOrientationPreservingAt g q

/-- Two positive parametrizations of a surface through one point differ, near it, by a map of the
plane of local degree one. -/
theorem IsPositiveChart.exists_transition_preserving (h : IsPositiveChart S c V φ)
    (h₁ : IsPositiveChart S c V₁ φ₁) (hq : q ∈ V) (hq₁ : q₁ ∈ V₁) (hqq : φ₁ q₁ = φ q) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ψ q₁ = q ∧ φ₁ =ᶠ[𝓝 q₁] φ ∘ ψ ∧ IsOrientationPreservingAt ψ q₁ := by
  obtain ⟨ψ, hψ, hψq, hψφ, -⟩ := h.exists_transition h₁ hq hq₁ hqq
  refine ⟨ψ, hψq, hψφ, isOrientationPreservingAt_of_hasFDerivAt
    (hψ.differentiableAt (by simp)).hasFDerivAt ?_ ?_⟩
  · exact ((hψ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono
      fun r hr => hr.continuousAt
  · have h1 : fderiv ℝ φ₁ q₁ = (fderiv ℝ φ q).comp (fderiv ℝ ψ q₁) := by
      rw [hψφ.fderiv_eq, ← hψq]
      exact fderiv_comp q₁ (hψq ▸ h.differentiableAt hq) (hψ.differentiableAt (by simp))
    have h2 := h₁.wedge_pos hq₁
    have h3 := h.wedge_pos hq
    have hdet : (fderiv ℝ ψ q₁).det = (fderiv ℝ ψ q₁ (1, 0)).1 * (fderiv ℝ ψ q₁ (0, 1)).2 -
        (fderiv ℝ ψ q₁ (0, 1)).1 * (fderiv ℝ ψ q₁ (1, 0)).2 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Basis.finTwoProd ℝ),
        Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply]
    rw [h1, hqq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h2
    have h4 (v : ℝ × ℝ) : fderiv ℝ φ q v = v.1 • fderiv ℝ φ q (1, 0) + v.2 • fderiv ℝ φ q (0, 1) :=
      continuousLinearMap_apply_prodMk _ v.1 v.2
    have h5 : wedge (c (φ q)) (fderiv ℝ φ q (fderiv ℝ ψ q₁ (1, 0)))
        (fderiv ℝ φ q (fderiv ℝ ψ q₁ (0, 1))) = (fderiv ℝ ψ q₁).det *
          wedge (c (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
      rw [hdet, h4 (fderiv ℝ ψ q₁ (1, 0)), h4 (fderiv ℝ ψ q₁ (0, 1))]
      simp only [wedge, map_add, map_smul, smul_eq_mul]
      ring
    rw [h5] at h2
    exact pos_of_mul_pos_left h2 h3.le

/-- Whether a map preserves orientation does not depend on the positive parametrizations. -/
theorem PreservesSurfaceOrientationAt.isOrientationPreservingAt {p : E}
    (h : PreservesSurfaceOrientationAt S c S' c' F p) (hφ : IsPositiveChart S c V φ)
    (hφ' : IsPositiveChart S' c' V' φ') (hq : q ∈ V) (hqp : φ q = p)
    (hg : ∀ᶠ r in 𝓝 q, g r ∈ V' ∧ φ' (g r) = F (φ r)) : IsOrientationPreservingAt g q := by
  obtain ⟨V₁, V₁', φ₁, φ₁', q₁, g₁, h₁, h₁', hq₁, hq₁p, hg₁, ho⟩ := h
  obtain ⟨hgq, hgq'⟩ := hg.self_of_nhds
  obtain ⟨hgq₁, hgq₁'⟩ := hg₁.self_of_nhds
  obtain ⟨ψ, hψq, hψφ, hψ⟩ := h₁.exists_transition_preserving hφ hq₁ hq (hqp.trans hq₁p.symm)
  obtain ⟨χ, hχq, hχφ, hχ⟩ := hφ'.exists_transition_preserving h₁' hgq hgq₁
    (by rw [hgq₁', hgq', hqp, hq₁p])
  have h2 : IsOrientationPreservingAt (χ ∘ g₁ ∘ ψ) q := by
    refine IsOrientationPreservingAt.comp ?_ (IsOrientationPreservingAt.comp ?_ hψ)
    · simpa [hψq] using hχ
    · simpa [hψq] using ho
  have hψc : Tendsto ψ (𝓝 q) (𝓝 q₁) := by
    have := hψ.1.tendsto
    rwa [hψq] at this
  have hgψ : Tendsto (g₁ ∘ ψ) (𝓝 q) (𝓝 (g₁ q₁)) := ho.1.tendsto.comp hψc
  have hχgψ : Tendsto (χ ∘ g₁ ∘ ψ) (𝓝 q) (𝓝 (g q)) := by
    have := hχ.1.tendsto.comp hgψ
    rwa [hχq] at this
  refine h2.congr ?_
  filter_upwards [hg, hψφ, hψc.eventually hg₁, hgψ.eventually hχφ,
    hχgψ.eventually (hφ'.isOpen.mem_nhds hgq)] with r hr1 hr2 hr3 hr4 hr5
  refine hφ'.injOn hr5 hr1.1 ?_
  rw [hr1.2, hr2]
  exact hr4.symm.trans hr3.2

/-- A continuous map between two surfaces is near a point, in positive parametrizations, a
continuous map of the plane. -/
theorem IsPositiveChart.exists_local_map (hF : ContinuousOn F S) (hFS : MapsTo F S S')
    (hφ : IsPositiveChart S c V φ) (hφ' : IsPositiveChart S' c' V' φ') (hq : q ∈ V) (hq' : q' ∈ V')
    (hqq : F (φ q) = φ' q') :
    ∃ (W : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ × ℝ), IsOpen W ∧ W ⊆ V ∧ q ∈ W ∧ ContinuousOn g W ∧
      ∀ r ∈ W, g r ∈ V' ∧ φ' (g r) = F (φ r) := by
  obtain ⟨U, hU, hUeq⟩ := hφ'.exists_isOpen_image subset_rfl hφ'.isOpen
  have hFφ : ContinuousOn (F ∘ φ) V := hF.comp hφ.contDiffOn.continuousOn hφ.mapsTo
  have hmem : ∀ r ∈ V ∩ (F ∘ φ) ⁻¹' U, F (φ r) ∈ φ' '' V' := fun r hr => by
    rw [hUeq]
    exact ⟨hFS (hφ.mapsTo hr.1), hr.2⟩
  have hg : ∀ r ∈ V ∩ (F ∘ φ) ⁻¹' U, Function.invFunOn φ' V' (F (φ r)) ∈ V' ∧
      φ' (Function.invFunOn φ' V' (F (φ r))) = F (φ r) := fun r hr =>
    ⟨Function.invFunOn_mem (hmem r hr), Function.invFunOn_eq (hmem r hr)⟩
  refine ⟨V ∩ (F ∘ φ) ⁻¹' U, fun r => Function.invFunOn φ' V' (F (φ r)),
    hFφ.isOpen_inter_preimage hφ.isOpen hU, inter_subset_left, ⟨hq, ?_⟩, fun r hr => ?_, hg⟩
  · have : φ' q' ∈ S' ∩ U := hUeq ▸ mem_image_of_mem φ' hq'
    show F (φ q) ∈ U
    rw [hqq]
    exact this.2
  · refine fun O hO => mem_map.2 ?_
    obtain ⟨O', hO', hO'o, hrO'⟩ := mem_nhds_iff.1 hO
    obtain ⟨U', hU', hU'eq⟩ := hφ'.exists_isOpen_image (V' := V' ∩ O') inter_subset_left
      (hφ'.isOpen.inter hO'o)
    have hr' : F (φ r) ∈ U' := by
      have : φ' (Function.invFunOn φ' V' (F (φ r))) ∈ S' ∩ U' :=
        hU'eq ▸ mem_image_of_mem φ' ⟨(hg r hr).1, hrO'⟩
      rw [(hg r hr).2] at this
      exact this.2
    filter_upwards [self_mem_nhdsWithin, (hFφ.mono inter_subset_left r hr).preimage_mem_nhdsWithin
      (hU'.mem_nhds hr')] with x hx hxU
    obtain ⟨y, hy, hyx⟩ := hU'eq.superset ⟨hFS (hφ.mapsTo hx.1), hxU⟩
    rw [hφ'.injOn hy.1 (hg x hx).1 (hyx.trans (hg x hx).2.symm)] at hy
    exact hO' hy.2

/-- **On a connected piece of a surface one point decides.**  Let `F` be a continuous injective map
from a surface `S` to a surface `S'`, both covered by positive parametrizations.  If `F` preserves
orientation at one point of a connected subset of `S`, it does so at each of its points. -/
theorem PreservesSurfaceOrientationAt.of_isPreconnected (hF : ContinuousOn F S)
    (hi : InjOn F S) (hFS : MapsTo F S S')
    (hS : ∀ p ∈ S, ∃ V φ, IsPositiveChart S c V φ ∧ p ∈ φ '' V)
    (hS' : ∀ p ∈ S', ∃ V φ, IsPositiveChart S' c' V φ ∧ p ∈ φ '' V) {T : Set E}
    (hT : IsPreconnected T) (hTS : T ⊆ S) {p p' : E} (hp : p ∈ T) (hp' : p' ∈ T)
    (h : PreservesSurfaceOrientationAt S c S' c' F p) :
    PreservesSurfaceOrientationAt S c S' c' F p' := by
  classical
  let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hL : LinearMap.det (L.toLinearEquiv : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) < 0 := by
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, L]
  -- near each point of the surface the map preserves orientation, or nowhere does
  have key : ∀ x ∈ S, ∃ b : Bool, ∀ᶠ y in 𝓝[S] x,
      decide (PreservesSurfaceOrientationAt S c S' c' F y) = b := by
    intro x hx
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hS x hx
    obtain ⟨V', φ', hφ', q', hq', hqq⟩ := hS' _ (hFS hx)
    obtain ⟨W, g, hW, hWV, hqW, hgc, hg⟩ := hφ.exists_local_map hF hFS hφ' hq hq' hqq.symm
    have hgi : InjOn g W := fun r hr r' hr' e => hφ.injOn (hWV hr) (hWV hr')
      (hi (hφ.mapsTo (hWV hr)) (hφ.mapsTo (hWV hr')) (by rw [← (hg r hr).2, ← (hg r' hr').2, e]))
    have hiff : ∀ r ∈ W, PreservesSurfaceOrientationAt S c S' c' F (φ r) ↔
        IsOrientationPreservingAt g r := fun r hr => by
      have he : ∀ᶠ r' in 𝓝 r, g r' ∈ V' ∧ φ' (g r') = F (φ r') :=
        eventually_of_mem (hW.mem_nhds hr) hg
      exact ⟨fun h => h.isOrientationPreservingAt hφ hφ' (hWV hr) rfl he,
        fun h => ⟨V, V', φ, φ', r, g, hφ, hφ', hWV hr, rfl, he, h⟩⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ᶠ r in 𝓝 q,
        decide (PreservesSurfaceOrientationAt S c S' c' F (φ r)) = b := by
      by_cases h0 : IsOrientationPreservingAt g q
      · refine ⟨true, ?_⟩
        filter_upwards [hW.mem_nhds hqW,
          LocalDegree.eventually_isOrientationPreservingAt' hW hgc hgi hqW h0] with r hr hr'
        exact decide_eq_true ((hiff r hr).2 hr')
      · have h1 := (LocalDegree.isOrientationPreservingAt_or_comp_of_det_neg (by simp) hW hgc hgi
          hqW L hL).resolve_left h0
        refine ⟨false, ?_⟩
        filter_upwards [hW.mem_nhds hqW, LocalDegree.eventually_isOrientationPreservingAt' hW
          (L.continuous.comp_continuousOn hgc) (L.injective.comp_injOn hgi) hqW h1] with r hr hr'
        exact decide_eq_false fun h => LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg hW
          hgc hgi hr L hL ((hiff r hr).1 h) hr'
    obtain ⟨O, hO, hOo, hqO⟩ := mem_nhds_iff.1 hb
    obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image (V' := V ∩ O) inter_subset_left
      (hφ.isOpen.inter hOo)
    have hqU : φ q ∈ U := (hUeq.subset (mem_image_of_mem φ ⟨hq, hqO⟩)).2
    refine ⟨b, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hqU)] with y hy hyU
    obtain ⟨r, hr, rfl⟩ := hUeq.superset ⟨hy, hyU⟩
    exact hO hr.2
  have hcont : ContinuousOn (fun y => decide (PreservesSurfaceOrientationAt S c S' c' F y)) T := by
    intro x hx
    obtain ⟨b, hb⟩ := key x (hTS hx)
    exact (continuousWithinAt_const (b := b)).congr_of_eventuallyEq
      (hb.filter_mono (nhdsWithin_mono _ hTS)) (hb.self_of_nhdsWithin (hTS hx))
  have := hT.constant hcont hp hp'
  rw [decide_eq_true h] at this
  exact of_decide_eq_true this.symm

end Knot
