/-
Extension over the image of a manifold embedded up to part of its boundary.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Extends
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Extension through an embedded 4-manifold

Let `κ : W' → W` be injective and a local diffeomorphism away from a part of the boundary of `W'`
outside a compact set `K` of it. A diffeomorphism of the boundary of `W'` which is the identity
off `K` and extends over `W'` is carried to a diffeomorphism of the boundary of `W` which extends
over `W`: an extension which is a product near the boundary is the identity near the bad part.

## Main results

* `HandleCalculus.extends_of_transplant`
-/

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace HandleCalculus

/-- Two maps which carried by an injection are inverse stay inverse when extended by the
identity. -/
theorem extend_comp_extend {α β : Type*} {κ : α → β} (hκ : Injective κ) {e e' : α → α}
    (h : ∀ p, e (e' p) = p) (w : β) :
    extend κ (κ ∘ e) id (extend κ (κ ∘ e') id w) = w := by
  by_cases hw : ∃ p, κ p = w
  · obtain ⟨p, rfl⟩ := hw
    rw [hκ.extend_apply, comp_apply, hκ.extend_apply, comp_apply, h]
  · rw [extend_apply' _ _ _ hw, id, extend_apply' _ _ _ hw, id]

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {j : M → W}
  {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] [T2Space W'] [CompactSpace W']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] [CompactSpace M'] {j' : M' → W'}
  {κ : W' → W} {K : Set M'}

omit [IsManifold (𝓡∂ 4) ∞ W] [IsManifold (𝓡∂ 4) ∞ W'] [T2Space W'] in
/-- Extending by the identity a smooth bijection which is the identity on an open set `O`
containing the bad points gives a smooth map. -/
theorem contMDiff_extend_of_eqOn_open (hκ : Injective κ) {O : Set W'} (hO : IsOpen O)
    (hloc : ∀ p, p ∉ O → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ κ p) {e : W' → W'}
    (he : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ e) (hei : Injective e) (heO : ∀ p ∈ O, e p = p) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (extend κ (κ ∘ e) id) := by
  intro w
  by_cases hw : w ∈ κ '' Oᶜ
  · obtain ⟨p, hp, rfl⟩ := hw
    have hep : e p ∉ O := fun h => hp (by rwa [hei (heO _ h)] at h)
    have hl := hloc p hp
    have h1 : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (e ∘ hl.localInverse) (κ p) :=
      he.contMDiffAt.comp (κ p) hl.localInverse_contMDiffAt
    have h2 : (e ∘ hl.localInverse) (κ p) = e p :=
      congrArg e (hl.localInverse_left_inv hl.localInverse_mem_target)
    have h3 : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (κ ∘ e ∘ hl.localInverse) (κ p) := by
      refine ContMDiffAt.comp (κ p) ?_ h1
      rw [h2]
      exact (hloc _ hep).contMDiffAt
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with w' hw'
    have h4 : κ (hl.localInverse w') = w' := hl.localInverse_right_inv hw'
    conv_lhs => rw [← h4]
    rw [hκ.extend_apply]
    rfl
  · have hC : IsClosed (κ '' Oᶜ) := ((hO.isClosed_compl.isCompact).image_of_continuousOn
      fun p hp => (hloc p hp).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    refine contMDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hw] with w' hw'
    by_cases h : ∃ p, κ p = w'
    · obtain ⟨p, rfl⟩ := h
      rw [hκ.extend_apply, comp_apply, heO p (not_not.1 fun hp => hw' (mem_image_of_mem κ hp))]
      rfl
    · rw [extend_apply' _ _ _ h]

/-- **Extension through an embedded 4-manifold.** Let `κ` be injective, and a local diffeomorphism
at all points other than the `j' y` with `y ∉ K`. If `ψ'` is the identity off `K` and extends over
`W'`, and `ψ` corresponds to `ψ'` on `κ ∘ j'` and is the identity elsewhere, then `ψ` extends
over `W`. -/
theorem extends_of_transplant (hj : IsBoundaryMap j) (hj' : IsBoundaryMap j')
    (hκ : Injective κ) (hK : IsCompact K)
    (hloc : ∀ p, (∀ y, y ∉ K → j' y ≠ p) → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ κ p)
    {ψ' : M' ≃ₘ⟮𝓡 3, 𝓡 3⟯ M'} (hψK : ∀ y, y ∉ K → ψ' y = y) (hψ' : Extends j' ψ')
    {ψ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hψa : ∀ x y, j x = κ (j' y) → j (ψ x) = κ (j' (ψ' y)))
    (hψb : ∀ x, j x ∉ κ '' (j' '' K) → ψ x = x) : Extends j ψ := by
  have : T2Space M' := hj'.t2Space
  obtain ⟨c, hc, hci, hc0⟩ := hj'.exists_collar
  obtain ⟨Φ, ε, hε, hΦ⟩ := hψ'.exists_product_extension hj' hc hci hc0
  set O : Set W' := c '' {q | halfLineCoord q.1 < ε ∧ q.2 ∉ K}
  have hO : IsOpen O := hc.isOpenMap _
    ((isOpen_lt ((contMDiff_halfLineCoord (n := ∞)).continuous.comp continuous_fst)
      continuous_const).inter
      (hK.isClosed.isOpen_compl.preimage continuous_snd))
  have hOid : ∀ p ∈ O, Φ p = p := by
    rintro p ⟨q, ⟨hq, hqK⟩, rfl⟩
    rw [hΦ q hq, hψK _ hqK]
  have hOid' : ∀ p ∈ O, Φ.symm p = p := fun p hp => by
    conv_lhs => rw [← hOid p hp]
    exact Φ.symm_apply_apply p
  have hlocO : ∀ p, p ∉ O → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ κ p := fun p hp =>
    hloc p fun y hy hyp => hp ⟨(halfLineMk 0, y), ⟨by simpa using hε, hy⟩, (hc0 y).trans hyp⟩
  refine ⟨⟨⟨extend κ (κ ∘ Φ) id, extend κ (κ ∘ Φ.symm) id,
    extend_comp_extend hκ Φ.symm_apply_apply, extend_comp_extend hκ Φ.apply_symm_apply⟩,
    contMDiff_extend_of_eqOn_open hκ hO hlocO Φ.contMDiff Φ.injective hOid,
    contMDiff_extend_of_eqOn_open hκ hO hlocO Φ.symm.contMDiff Φ.symm.injective hOid'⟩,
    fun x => ?_⟩
  change extend κ (κ ∘ Φ) id (j x) = j (ψ x)
  by_cases h : ∃ p, κ p = j x
  · obtain ⟨p, hp⟩ := h
    have hpj : ∃ y, j' y = p := by
      by_contra hnp
      have hnb : p ∉ (𝓡∂ 4).boundary W' := fun hb => hnp (by rwa [← hj'.range_eq] at hb)
      have hon : IsLocalDiffeomorphOn (𝓡∂ 4) (𝓡∂ 4) ∞ κ {p} := fun z => by
        obtain ⟨z, rfl⟩ := z
        exact hloc z fun y _ hy => hnp ⟨y, hy⟩
      have h1 : p ∈ κ ⁻¹' (𝓡∂ 4).boundary W ∩ {p} := ⟨by
        change κ p ∈ (𝓡∂ 4).boundary W
        rw [hp]
        exact hj.isBoundaryPoint x, rfl⟩
      rw [hon.preimage_boundary_inter (by simp)] at h1
      exact hnb h1.1
    obtain ⟨y, rfl⟩ := hpj
    rw [← hp, hκ.extend_apply, comp_apply, hψa x y hp.symm]
    congr 1
    have h1 := hΦ (halfLineMk 0, y) (by simpa using hε)
    rw [hc0, hc0] at h1
    exact h1
  · rw [extend_apply' _ _ _ h, id, hψb x fun ⟨p, _, hp⟩ => h ⟨p, hp⟩]

end HandleCalculus
