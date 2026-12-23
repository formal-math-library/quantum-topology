/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Surface
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TileIsotopy

/-!
# Other tiles of a surface

Two families of disjoint tiles of a surface, with the same middles, signs and tangent directions,
are matched by an isotopy.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_isotopy_isTile`: the isotopy.
-/

open Set Function Filter Topology Clasper Manifold HQFT Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

/-- Two isomorphisms of the plane to a surface that carry the same orientation to the same one, and
agree on a ray, are joined by a segment of isomorphisms. -/
theorem eq_zero_of_carriesOrientation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : _root_.Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))}
    {o' : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {A B : ℝ × ℝ →L[ℝ] E}
    (hA : CarriesOrientation o o' A) (hB : CarriesOrientation o o' B) {l : ℝ} (hl : 0 < l)
    (h : B (0, 1) = l • A (0, 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {w : ℝ × ℝ}
    (hw : A w + s • (B w - A w) = 0) : w = 0 := by
  obtain ⟨A', hA', hA⟩ := hA
  obtain ⟨B', hB', hB⟩ := hB
  let L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ := B'.trans A'.symm
  have hL : ∀ v, A' (L v) = B' v := fun v => A'.apply_symm_apply _
  have hdet : 0 < LinearMap.det (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    refine (Orientation.PreservesAt.reindex_map_eq_self_iff L L.finrank_eq o).1 ?_
    have h₁ := Orientation.PreservesAt.reindex_map_trans L A' L.finrank_eq A'.finrank_eq
      B'.finrank_eq o
    rw [show L.trans A' = B' from LinearEquiv.ext hL, hB, ← hA] at h₁
    exact ((_root_.Orientation.map _ A').injective
      ((_root_.Orientation.reindex ℝ _ (finCongr A'.finrank_eq)).injective h₁)).symm
  have hL₁ : L (0, 1) = (0, l) := A'.injective (by
    rw [hL, hB', h, ← hA', ← map_smul]
    simp)
  have hL₀ : L w = (w.1 * (L (1, 0)).1, w.1 * (L (1, 0)).2 + w.2 * l) := by
    have h₁ : w = w.1 • (1, 0) + w.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [h₁, map_add, map_smul, map_smul, hL₁]
    ext <;> simp
  rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two] at hdet
  simp only [LinearMap.toMatrix_apply, Basis.finTwoProd_zero, Basis.finTwoProd_one,
    LinearEquiv.coe_coe, hL₁] at hdet
  simp at hdet
  have ha : 0 < (L (1, 0)).1 := pos_of_mul_pos_left hdet hl.le
  have hw' : w + s • (L w - w) = 0 := A'.injective (by
    rw [map_add, map_smul, map_sub, hL, hA', hB', hw, map_zero])
  have hpos : ∀ a : ℝ, 0 < a → 0 < 1 - s + s * a := fun a ha => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h ha)
  obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 hw'
  simp only [hL₀, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at h₀ h₁
  have hw₀ : w.1 = 0 := (mul_eq_zero.1 (show w.1 * (1 - s + s * (L (1, 0)).1) = 0 by
    linear_combination h₀)).resolve_right (hpos _ ha).ne'
  rw [hw₀] at h₁
  exact Prod.ext hw₀ ((mul_eq_zero.1 (show w.2 * (1 - s + s * l) = 0 by
    linear_combination h₁)).resolve_right (hpos _ hl).ne')

variable {M : PointedClosedManifold.{0} 2} {ι : Type*} [Finite ι] {σ : ι → Bool}
  {T T' : ι → ℝ × ℝ → M.M} {F : Set M.M}

theorem isCompact_unitTile : IsCompact unitTile :=
  isCompact_Icc.prod isCompact_Icc

/-- Disjoint tiles are parametrised parts of the surface with disjoint images. -/
theorem exists_isPatch_isTile (hT : ∀ j, IsTile M (σ j) (T j))
    (hd : Pairwise fun i j => Disjoint (T i '' unitTile) (T j '' unitTile)) (hF : IsClosed F)
    (hTF : ∀ j, Disjoint (T j '' unitTile) F) :
    ∃ U : ι → Set (ℝ × ℝ), (∀ j, IsPatch (𝓡 2) (T j) (U j)) ∧ (∀ j, unitTile ⊆ U j) ∧
      (Pairwise fun i j => Disjoint (T i '' U i) (T j '' U j)) ∧ ∀ j, Disjoint (T j '' U j) F := by
  choose V hV hV₁ hs hi ho using hT
  have hc : ∀ j, IsCompact (T j '' unitTile) := fun j =>
    isCompact_unitTile.image_of_continuousOn ((hs j).continuousOn.mono (hV₁ j))
  obtain ⟨O, hO, hOd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun j => 𝓝ˢ (T j '' unitTile))
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hc i) (hc j) (hd hij))
  have hO' : ∀ j, IsOpen (interior (O j) ∩ Fᶜ) := fun j => isOpen_interior.inter hF.isOpen_compl
  refine ⟨fun j => V j ∩ T j ⁻¹' (interior (O j) ∩ Fᶜ), fun j =>
    ⟨(hs j).continuousOn.isOpen_inter_preimage (hV j) (hO' j), (hs j).mono inter_subset_left,
      (hi j).mono inter_subset_left, fun q hq => ?_⟩, fun j q hq => ⟨hV₁ j hq,
        subset_interior_iff_mem_nhdsSet.2 (hO j) (mem_image_of_mem _ hq),
          disjoint_left.1 (hTF j) (mem_image_of_mem _ hq)⟩, fun i j hij => ?_, fun j => ?_⟩
  · obtain ⟨A, hA, -⟩ := ho j q hq.1
    rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T j) q) = A from funext fun v => (hA v).symm]
    exact A.bijective
  · refine (hOd hij).mono ?_ ?_ <;> rintro _ ⟨q, hq, rfl⟩ <;> exact interior_subset hq.2.1
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hq.2.2

/-- **Families of disjoint tiles** with the same middles, signs and tangent directions `d` are
matched by an isotopy of the surface.  It keeps the middles with their directions, and the points of
a closed set off the tiles. -/
theorem exists_isotopy_isTile (hT : ∀ j, IsTile M (σ j) (T j)) (hT' : ∀ j, IsTile M (σ j) (T' j))
    (hm : ∀ j, T j (1 / 2, 0) = T' j (1 / 2, 0)) {d : ι → EuclideanSpace ℝ (Fin 2)}
    (hd₀ : ∀ j, d j ≠ 0)
    (hv : ∀ j, SameRay ℝ (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T j) (1 / 2, 0) ((0, 1) : ℝ × ℝ)) (d j))
    (hv' : ∀ j, SameRay ℝ (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T' j) (1 / 2, 0) ((0, 1) : ℝ × ℝ)) (d j))
    (hd : Pairwise fun i j => Disjoint (T i '' unitTile) (T j '' unitTile))
    (hd' : Pairwise fun i j => Disjoint (T' i '' unitTile) (T' j '' unitTile)) (hF : IsClosed F)
    (hTF : ∀ j, Disjoint (T j '' unitTile) F) (hTF' : ∀ j, Disjoint (T' j '' unitTile) F) :
    ∃ ψ : SupportedIsotopy (𝓡 2) M.M, (∀ j, ∀ᶠ q in 𝓝ˢ unitTile, ψ.toFun 1 (T j q) = T' j q) ∧
      (∀ j t, KeepsRay (𝓡 2) (ψ.toFun t) (T j (1 / 2, 0)) (d j)) ∧
      ∀ t, ∀ m ∈ F, ψ.toFun t m = m := by
  have hc : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  obtain ⟨U, hQ, hU, hQd, hQF⟩ := exists_isPatch_isTile hT hd hF hTF
  obtain ⟨V, hR, hV, hRd, hRF⟩ := exists_isPatch_isTile hT' hd' hF hTF'
  let A : ι → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun j =>
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T j) (1 / 2, 0)
  let B : ι → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun j =>
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T' j) (1 / 2, 0)
  have hA : ∀ j, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T j) (1 / 2, 0) (A j) := fun j =>
    (((hQ j).contMDiffOn.contMDiffAt ((hQ j).isOpen.mem_nhds (hU j hc))).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hB : ∀ j, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (T' j) (1 / 2, 0) (B j) := fun j =>
    (((hR j).contMDiffOn.contMDiffAt ((hR j).isOpen.mem_nhds (hV j hc))).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h₁ : ((0, 1) : ℝ × ℝ) ≠ 0 := by simp
  have hA₁ : ∀ j, ∃ l > (0 : ℝ), A j (0, 1) = l • d j := fun j => (hv j).exists_pos_right
    ((map_ne_zero_iff (A j) ((hQ j).bijective _ (hU j hc)).1).2 h₁) (hd₀ j)
  have hB₁ : ∀ j, ∃ l > (0 : ℝ), B j (0, 1) = l • d j := fun j => (hv' j).exists_pos_right
    ((map_ne_zero_iff (B j) ((hR j).bijective _ (hV j hc)).1).2 h₁) (hd₀ j)
  have hl : ∀ j, ∃ l > (0 : ℝ), B j (0, 1) = l • A j (0, 1) := fun j => by
    obtain ⟨l, hl, h⟩ := hA₁ j
    obtain ⟨l', hl', h'⟩ := hB₁ j
    exact ⟨l' / l, div_pos hl' hl, by rw [h, h', smul_smul, div_mul_cancel₀ _ hl.ne']⟩
  let o : ι → M.M → _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) := fun j =>
    (bif σ j then -M.orientation.toOrientation else M.orientation.toOrientation).toFun
  have ho : ∀ j, CarriesOrientation planeOrientation (o j (T j (1 / 2, 0))) (A j) := fun j => by
    obtain ⟨U, -, hU, -, -, ho⟩ := hT j
    exact ho _ (hU hc)
  have ho' : ∀ j, CarriesOrientation planeOrientation (o j (T j (1 / 2, 0))) (B j) := fun j => by
    obtain ⟨U, -, hU, -, -, ho⟩ := hT' j
    rw [hm]
    exact ho _ (hU hc)
  obtain ⟨r, hr₀, hrUV⟩ := isCompact_unitTile.exists_cthickening_subset_open
    (isOpen_iInter_of_finite fun j => (hQ j).isOpen.inter (hR j).isOpen)
    (subset_iInter fun j => subset_inter (hU j) (hV j))
  have hrUV : ∀ j, Metric.cthickening r unitTile ⊆ U j ∩ V j := subset_iInter_iff.1 hrUV
  have hrt : unitTile ⊆ Metric.cthickening r unitTile := Metric.self_subset_cthickening unitTile
  have hconv : Convex ℝ unitTile := (convex_Icc 0 1).prod (convex_Icc (-1) 1)
  obtain ⟨ψ, hψ, hψr, hψF⟩ := exists_isotopy_match hQ hR (fun j => (hrUV j).trans inter_subset_left)
    (fun j => (hrUV j).trans inter_subset_right) hQd hRd isCompact_unitTile.cthickening
    ((hconv.cthickening r).starConvex (hrt hc)) (hrt hc) hm hA hB
    (fun j s hs w hw => by
      obtain ⟨l, hl, h⟩ := hl j
      exact eq_zero_of_carriesOrientation (ho j) (ho' j) hl h hs hw) hl
  refine ⟨ψ, fun j => mem_of_superset (Metric.cthickening_mem_nhdsSet unitTile hr₀) (hψ j),
    fun j t => ?_, fun t m hm => hψF t m (fun j => disjoint_right.1 (hQF j) hm)
      fun j => disjoint_right.1 (hRF j) hm⟩
  obtain ⟨l, hl, h⟩ := hA₁ j
  exact .of_smul hl.ne' (h ▸ hψr j t)

end FurtherTheorems.GraphHQFT.Thickening

end
