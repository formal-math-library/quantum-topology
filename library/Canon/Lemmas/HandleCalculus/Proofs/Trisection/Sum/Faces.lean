/-
Faces of connected sums.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Adapted
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Smooth

/-!
# Faces of connected sums

At adapted charts the maps of two faces are capped pieces, so their smooth sum is a map of the
model of the face of the connected sum, whose genus is the sum of the genera.

## Main results

* `HandleCalculus.IsSumData.exists_isFaceMap`: the map of a face of the sum.
-/

open Set Function Filter Metric Manifold Module EuclideanGeometry Topology
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HandleCalculus

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)




/-- Sets which agree near a point have their frontiers there alike. -/
theorem mem_frontier_congr {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}
    (h : ∀ᶠ z in 𝓝 x, z ∈ A ↔ z ∈ B) : x ∈ frontier A ↔ x ∈ frontier B := by
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently,
    mem_compl_iff]
  exact and_congr (frequently_congr h) (frequently_congr (h.mono fun _ hz => not_congr hz))

variable {M N : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [TopologicalSpace N] [T2Space N] [ChartedSpace E4 N]
  [IsManifold (𝓡 4) ∞ N]

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- At a half chart which is the ray the map of a face is a capped piece. -/
theorem IsPieceFaceMap.exists_cappedPiece {g : ℕ} {T : Fin 3 → Set M} {c : Fin 3} {h : E3 → M}
    {U : Set E3} (hh : IsPieceFaceMap g T c h U) {φ : E4 → M} (hφ : IsTrisectionChart T φ)
    {a : E3 → E3}
    (ha : IsHalfChart (innerSL ℝ (EuclideanSpace.single 2 1)) (Manifold3.smoothHandlebody g) a)
    (he : ∀ x, 0 ≤ x 2 → h (a x) = φ (rayMap c x)) {R : Set E3}
    (hR : IsStandardCap (EuclideanSpace.single 2 1) (Manifold3.smoothHandlebody g) R) :
    ∃ G, IsCappedPiece (EuclideanSpace.single 2 1) (rayMap c) φ h (Manifold3.smoothHandlebody g) R
      a G := by
  obtain ⟨G, hG, hcap⟩ := hR.exists_capped (by simp) ha
  exact ⟨G,
    { isHalfChart := ha
      isCapDomain := hR.isCapDomain
      image_eq := hG
      cap_eq := hcap
      continuousOn := hh.contMDiffOn.continuousOn.mono hh.subset
      injOn := hh.injOn
      apply_eq := fun x hx => he x (by rwa [inner_single_one] at hx)
      exists_of_mem := fun v hv => by
        rw [hh.image_eq] at hv
        obtain ⟨y, hy, e⟩ := (mem_rayBlock_iff c v).1
          ⟨(Set.ext_iff.1 (hφ.2.2 _) v).1 hv.1, (Set.ext_iff.1 (hφ.2.2 _) v).1 hv.2⟩
        exact ⟨y, by rwa [inner_single_one], e⟩
      injective := hφ.injective
      injOn_K := (rayMap_injective c).injOn
      map_zero := map_zero _
      map_inversion := fun x _ _ => by
        rw [inversion_zero_one_eq, inversion_zero_one_eq, map_smul, norm_rayMap] }⟩

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- The map of a face is an immersion on the model. -/
theorem IsPieceFaceMap.isImmersedAt {g : ℕ} {T : Fin 3 → Set M} {c : Fin 3} {h : E3 → M}
    {U : Set E3}
    (hh : IsPieceFaceMap g T c h U) {x : E3} (hx : x ∈ Manifold3.smoothHandlebody g) :
    IsImmersedAt h x :=
  ⟨eventually_of_mem (hh.isOpen.mem_nhds (hh.subset hx)) fun z hz =>
    (hh.contMDiffOn z hz).contMDiffAt (hh.isOpen.mem_nhds hz), hh.injective_mfderiv x hx⟩

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- On the model the frontier is what goes to the surface. -/
theorem IsPieceFaceMap.apply_mem_iInter_iff {g : ℕ} {T : Fin 3 → Set M} {c : Fin 3} {h : E3 → M}
    {U : Set E3} (hh : IsPieceFaceMap g T c h U) {x : E3} (hx : x ∈ Manifold3.smoothHandlebody g) :
    h x ∈ ⋂ d, T d ↔ x ∈ frontier (Manifold3.smoothHandlebody g) := by
  rw [← hh.image_frontier]
  refine ⟨fun ⟨z, hz, e⟩ => ?_, mem_image_of_mem h⟩
  exact hh.injOn ((Manifold3.isClosed_smoothHandlebody g).frontier_subset hz) hx e ▸ hz

variable {o : Manifold.Orientation (𝓡 4) M} {oN : Manifold.Orientation (𝓡 4) N}
  {T T' : Fin 3 → Set M} {T₀ : Fin 3 → Set N} {g g₀ : ℕ} {k k₀ : Fin 3 → ℕ} {φ : E4 → M}
  {ψ : E4 → N} {j : M → M} {j₀ : N → M}

/-- **A face of the sum.** -/
theorem IsSumData.exists_isFaceMap (hd : IsSumData o oN T T₀ T' φ ψ j j₀)
    (hφ : IsSumChart g k T φ) (hψ : IsSumChart g₀ k₀ T₀ ψ) (c : Fin 3) :
    ∃ h U, IsPieceFaceMap (g + g₀) T' c h U := by
  obtain ⟨f, U, a, hf, ha, hfa⟩ := hφ.exists_face c
  obtain ⟨f₀, U₀, a₀, hf₀, ha₀, hfa₀⟩ := hψ.exists_face c
  obtain ⟨R, R₀, hR, hR₀, Ψ, hΨ⟩ := exists_capSum_smoothHandlebody g g₀
  obtain ⟨G, hG⟩ := hf.exists_cappedPiece hd.left ha hfa hR
  obtain ⟨G₀, hG₀⟩ := hf₀.exists_cappedPiece hd.right ha₀ hfa₀ hR₀
  set e : E3 := EuclideanSpace.single 2 1
  have he : ‖e‖ = 1 := by simp [e]
  have hinner : ∀ x : E3, ⟪e, x⟫ = x 2 := inner_single_one 2
  set σ := sumMap e j j₀ f f₀ G G₀ with hσ
  set P := capSum e R R₀ with hP
  set S := Manifold3.smoothHandlebody (g + g₀) with hS
  obtain ⟨gS, hgS, himm⟩ := hG.exists_smooth_sumMap hG₀ hd.isGluing he hd.left.1 hd.left.2.1
    hd.right.1 hd.right.2.1 hd.smooth hd.smooth₀ (Z := ∅)
    (fun y hy _ _ => hf.isImmersedAt (hG.symm_mem hy))
    (fun y hy _ _ => hf₀.isImmersedAt (hG₀.symm_mem hy))
  obtain ⟨-, hinj, himg⟩ := hG.sumMap_spec hG₀ hd.isGluing he hR.isClosed hR₀.isClosed
  set F : E3 → M := gS ∘ Ψ with hF
  have hmem : ∀ x ∈ S, Ψ x ∈ P := fun x hx => hΨ ▸ mem_image_of_mem Ψ hx
  have hFσ : ∀ x ∈ S, F x = σ (Ψ x) := fun x hx => hgS (hmem x hx)
  have hFimm : ∀ x ∈ S, IsImmersedAt F x := fun x hx =>
    IsImmersedAt.comp_diffeomorph (himm _ (hmem x hx) (notMem_empty _))
  -- the image is the face of the sum
  have hface : σ '' P = T' (c + 2) ∩ T' c := by
    rw [himg, hf.image_eq, hf₀.image_eq]
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ (⟨x, ⟨hx, hne⟩, rfl⟩ | ⟨y, ⟨hy, hne⟩, rfl⟩)
      · exact ⟨(hd.apply_mem_iff hne _).2 hx.1, (hd.apply_mem_iff hne _).2 hx.2⟩
      · exact ⟨(hd.apply₀_mem_iff hne _).2 hy.1, (hd.apply₀_mem_iff hne _).2 hy.2⟩
    · rcases hd.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨x, ⟨⟨(hd.apply_mem_iff hx _).1 hz.1, (hd.apply_mem_iff hx _).1 hz.2⟩, hx⟩,
          rfl⟩
      · exact Or.inr ⟨y, ⟨⟨(hd.apply₀_mem_iff hy _).1 hz.1, (hd.apply₀_mem_iff hy _).1 hz.2⟩, hy⟩,
          rfl⟩
  -- the surface is what goes to the frontier
  have hi : Continuous fun y : E3 => ⟪e, y⟫ := continuous_const.inner continuous_id
  have hsurface : ∀ y ∈ P, σ y ∈ ⋂ d, T' d ↔ y ∈ frontier P := by
    intro y hy
    rcases lt_trichotomy ⟪e, y⟫ 0 with hlt | h0 | hgt
    · have hyR : equatorReflection e y ∈ R₀ := hy.elim (fun h => by linarith [h.2]) fun h => h.1
      have hne : f₀ (G₀.symm (equatorReflection e y)) ≠ ψ 0 := hG₀.apply_symm_ne he hyR
        (ne_neg_of_inner_nonneg he (by rw [inner_equatorReflection he]; linarith))
      have hev : ∀ᶠ z in 𝓝 y, z ∈ P ↔ z ∈ equatorReflection e ⁻¹' R₀ := by
        filter_upwards [(hi.tendsto y).eventually (eventually_lt_nhds hlt)] with z hz
        exact ⟨fun h => h.elim (fun h => by linarith [h.2]) fun h => h.1,
          fun h => Or.inr ⟨h, hz.le⟩⟩
      rw [mem_frontier_congr hev, show frontier (equatorReflection e ⁻¹' R₀) =
        equatorReflection e ⁻¹' frontier R₀ from
          ((equatorReflection e).toHomeomorph.preimage_frontier R₀).symm, mem_preimage,
        ← hG₀.image_eq, show frontier (G₀ '' Manifold3.smoothHandlebody g₀) =
          G₀ '' frontier (Manifold3.smoothHandlebody g₀) from
            (G₀.toHomeomorph.image_frontier _).symm]
      rw [hσ, sumMap, if_neg (not_le.2 hlt), mem_iInter]
      simp only [hd.apply₀_mem_iff hne]
      rw [← mem_iInter, hf₀.apply_mem_iInter_iff (hG₀.symm_mem hyR)]
      constructor
      · exact fun h => ⟨_, h, G₀.apply_symm_apply _⟩
      · rintro ⟨z, hz, ez⟩
        rwa [← ez, G₀.symm_apply_apply]
    · have hball : ∀ z, |⟪e, z⟫| ≤ 1 / 4 → (z ∈ P ↔ ‖z‖ ≤ 1) := fun z hz => by
        have h1 := hR.isCapDomain.mem_iff z ((abs_le.1 hz).2.trans (by norm_num))
        have h2 := hR₀.isCapDomain.mem_iff (equatorReflection e z) (by
          rw [inner_equatorReflection he]; linarith [(abs_le.1 hz).1])
        rw [LinearIsometryEquiv.norm_map] at h2
        rcases le_total 0 ⟪e, z⟫ with h | h
        · refine ⟨fun hz' => ?_, fun hn => Or.inl ⟨h1.2 hn, h⟩⟩
          exact hz'.elim (fun h' => h1.1 h'.1) fun h' => h2.1 h'.1
        · refine ⟨fun hz' => ?_, fun hn => Or.inr ⟨h2.2 hn, h⟩⟩
          exact hz'.elim (fun h' => h1.1 h'.1) fun h' => h2.1 h'.1
      have hsmall : |⟪e, y⟫| < 1 / 4 := by rw [h0]; norm_num
      have hyR : y ∈ R := (hR.isCapDomain.mem_iff y (by rw [h0]; norm_num)).2
        ((hball y hsmall.le).1 hy)
      have hev : ∀ᶠ z in 𝓝 y, z ∈ P ↔ z ∈ closedBall (0 : E3) 1 := by
        filter_upwards [(hi.abs.tendsto y).eventually (eventually_lt_nhds hsmall)] with z hz
        rw [hball z hz.le, mem_closedBall_zero_iff]
      rw [mem_frontier_congr hev, frontier_closedBall (0 : E3) one_ne_zero,
        mem_sphere_zero_iff_norm]
      obtain ⟨x, hx, hn, hxy, -, hfx⟩ := hG.exists_of_abs_inner_le he hyR hsmall.le
      have hx0 : x ≠ 0 := fun h => by norm_num [h] at hn
      have hne : φ (rayMap c x) ≠ φ 0 := fun h =>
        hx0 (rayMap_injective c ((hd.left.injective h).trans (map_zero _).symm))
      rw [hσ, sumMap, if_pos h0.ge, hfx, mem_iInter]
      simp only [hd.apply_mem_iff hne]
      have hblk : (∀ d, φ (rayMap c x) ∈ T d) ↔ ∀ d, rayMap c x ∈ sectorBlock d :=
        forall_congr' fun d => Set.ext_iff.1 (hd.left.2.2 d) _
      have hp : x ≠ -e := ne_neg_of_inner_nonneg he hx
      rw [hblk, forall_mem_sectorBlock_iff, ← hxy, ← pow_eq_one_iff_of_nonneg (norm_nonneg _)
        two_ne_zero, norm_cap_sq he hp, sub_eq_self, div_eq_zero_iff,
        or_iff_left (norm_add_sq_pos hp).ne', mul_eq_zero, or_iff_right four_ne_zero, hinner]
      simp [splitPlane, rayMap_apply]
      refine ⟨?_, fun h => ⟨Or.inl h, Or.inl h⟩⟩
      rintro ⟨h | hc, h' | hs⟩ <;> try assumption
      have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * ((c : ℕ) : ℝ) / 3)
      simp [hc, hs] at hsc
    · have hyR : y ∈ R := hy.elim (fun h => h.1) fun h => by linarith [h.2]
      have hne : f (G.symm y) ≠ φ 0 :=
        hG.apply_symm_ne he hyR (ne_neg_of_inner_nonneg he hgt.le)
      have hev : ∀ᶠ z in 𝓝 y, z ∈ P ↔ z ∈ R := by
        filter_upwards [(hi.tendsto y).eventually (eventually_gt_nhds hgt)] with z hz
        exact ⟨fun h => h.elim (fun h => h.1) fun h => by linarith [h.2],
          fun h => Or.inl ⟨h, hz.le⟩⟩
      rw [mem_frontier_congr hev, ← hG.image_eq,
        show frontier (G '' Manifold3.smoothHandlebody g) =
          G '' frontier (Manifold3.smoothHandlebody g) from
            (G.toHomeomorph.image_frontier _).symm]
      rw [hσ, sumMap, if_pos hgt.le, mem_iInter]
      simp only [hd.apply_mem_iff hne]
      rw [← mem_iInter, hf.apply_mem_iInter_iff (hG.symm_mem hyR)]
      constructor
      · exact fun h => ⟨_, h, G.apply_symm_apply _⟩
      · rintro ⟨z, hz, ez⟩
        rwa [← ez, G.symm_apply_apply]
  have hSc : IsClosed S := Manifold3.isClosed_smoothHandlebody _
  have hfr : Ψ '' frontier S = frontier P := by
    rw [← hΨ]
    exact Ψ.toHomeomorph.image_frontier S
  have hPc : IsClosed P := hΨ ▸ Ψ.toHomeomorph.isClosedMap _ hSc
  refine ⟨F, interior {z | ContMDiffAt (𝓡 3) (𝓡 4) ∞ F z},
    { isOpen := isOpen_interior
      subset := fun x hx => mem_interior_iff_mem_nhds.2 (hFimm x hx).1
      contMDiffOn := fun x hx => (show ContMDiffAt (𝓡 3) (𝓡 4) ∞ F x from
        interior_subset hx).contMDiffWithinAt
      injective_mfderiv := fun x hx => (hFimm x hx).2
      injOn := fun x hx x' hx' h => Ψ.injective
        (hinj (hmem x hx) (hmem x' hx') ((hFσ x hx).symm.trans (h.trans (hFσ x' hx'))))
      image_eq := ?_
      image_frontier := ?_ }⟩
  · rw [image_congr hFσ, ← image_image σ Ψ, hΨ, hface]
  · rw [image_congr fun x hx => hFσ x (hSc.frontier_subset hx), ← image_image σ Ψ, hfr]
    refine Subset.antisymm (image_subset_iff.2 fun y hy => ?_) fun z hz => ?_
    · exact (hsurface y (hPc.frontier_subset hy)).2 hy
    · obtain ⟨y, hy, rfl⟩ := hface.ge ⟨mem_iInter.1 hz _, mem_iInter.1 hz _⟩
      exact ⟨y, (hsurface y hy).1 hz, rfl⟩

end HandleCalculus

end
