/-
Taut foliations of the spaces that are made of the pieces of a tree.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeAction
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeGroup
import Canon.Lemmas.FurtherProofs.GraphManifold.CollarFoliation
import Canon.Lemmas.FurtherProofs.GraphManifold.PantsFoliation
import Canon.Lemmas.FurtherProofs.GraphManifold.SolidHeights

/-!
# Taut foliations of trees of pieces

If the groups of the pieces of a tree act on the line, and the actions agree on the tori, then the
foliations of the pieces can be made to agree on the tori, too.  They make up a taut foliation of
the spaces that are made of the pieces of the tree.

## Main results

* `GraphManifold.Code.Realises.exists_isTautFoliation`: the foliation of a space bounded by a torus.
* `GraphManifold.ClosedCode.Realises.exists_isTautFoliation`: the foliation of a closed space.
-/

open Topology Set Function Manifold3 Metric

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The plane is its image under a gluing. -/
theorem Gluing.surjective_plane (A : Gluing) : Surjective A.plane := by
  refine Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 ?_)
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, A.2]
  simp

/-- **The foliation of a space bounded by a torus.** -/
theorem Code.Realises.exists_isTautFoliation {c : Code} {M : Type u} [TopologicalSpace M]
    {φ : Circle × Circle → M} (h : c.Realises M φ) {ρ : Lattice →* (ℝ ≃o ℝ)} {x : ℝ}
    (hρ : c.Acts ρ x) :
    ∃ (H : M → M → ℝ) (v : Fin 2 → ℤ) (f : (Fin 2 → ℝ) → ℝ), IsTorusFunction ρ v f ∧ x ∈ range f ∧
      IsTautFoliation H (range φ) ∧ IsProductNear H φ (torusHeights f) ∅ := by
  induction c generalizing M φ ρ with
  | solid =>
    obtain ⟨e, he⟩ := h
    obtain ⟨H, v, f, hf, hx, hH, hφ⟩ := exists_isTautFoliation_solid hρ.1 hρ.2
    replace hH := hH.homeomorph e
    replace hφ := hφ.homeomorph e
    have h1 : e ∘ (fun y : Circle × Circle => (⟨y.1, by simp [y.1.norm_coe]⟩, y.2)) = φ :=
      funext fun y => (he y.1 y.2).symm
    rw [← range_comp, h1] at hH
    rw [h1, image_empty] at hφ
    exact ⟨_, v, f, hf, hx, hH, hφ⟩
  | node A s B t ihs iht =>
    obtain ⟨j, K, L, f, g, hj, hK, hs, hL, ht, hKL, hcov, rfl⟩ := h
    obtain ⟨p, rfl, hx, hs', ht'⟩ := hρ
    obtain ⟨HK, vK, fK, hfK, hxK, hHK, hφK⟩ := ihs hs hs'
    obtain ⟨HL, vL, fL, hfL, hxL, hHL, hφL⟩ := iht ht ht'
    obtain ⟨H, v, F, hH, hF⟩ := exists_isTautFoliation_pants p hx
    have hr : ∀ (C : Gluing) i, x ∈ range (F i ∘ C.plane) := fun C i => by
      rw [C.surjective_plane.range_comp]
      exact (hF i).2.1
    obtain ⟨HK, hHK, hφK⟩ := hs.exists_isTautFoliation_of_range hHK hfK hφK
      ((hF 1).1.comp_gluing A) ⟨x, hxK, hr A 1⟩
    obtain ⟨HL, hHL, hφL⟩ := ht.exists_isTautFoliation_of_range hHL hfL hφL
      ((hF 2).1.comp_gluing B) ⟨x, hxL, hr B 2⟩
    obtain ⟨X, i, i', hi, h₁, h₂⟩ : ∃ (X : Set M) (i : holedAnnulus 1 × Circle → X) (i' : K → X),
        (∀ q, (i q : M) = j q) ∧ IsGluedAlong i i' (pantsTorus 1 ∘ A.homeo) f ∧
          IsGluedAlong ((↑) : X → M) ((↑) : L → M) (i ∘ pantsTorus 2 ∘ B.homeo) g := by
      obtain ⟨h₁, h₂⟩ := IsGluedAlong.split (j := ⟨j, hj.continuous⟩)
        (k := ⟨Subtype.val, continuous_subtype_val⟩)
        (isGluedAlong_of_isAttached hj hK hL hKL hcov)
      exact ⟨_, _, _, fun _ => rfl, h₁, h₂⟩
    have hC : ∀ (C : Gluing) k, range (pantsTorus k ∘ C.homeo) = range (pantsTorus k) := fun C k =>
      C.homeo.surjective.range_comp _
    have hE : range (pantsTorus 1 ∘ A.homeo) ∪ (range (pantsTorus 2) ∪ range (pantsTorus 0)) =
        ⋃ i, range (pantsTorus i) := by
      rw [hC]
      ext q
      rw [mem_iUnion]
      constructor
      · rintro (h | h | h)
        exacts [⟨1, h⟩, ⟨2, h⟩, ⟨0, h⟩]
      · rintro ⟨i, h⟩
        fin_cases i
        exacts [.inr (.inr h), .inl h, .inr (.inl h)]
    have hsub : ∀ k l m : Fin 3, k ≠ m → l ≠ m → range (pantsTorus k) ∪ range (pantsTorus l) ⊆
        ⋃ k ∈ ({m} : Set (Fin 3))ᶜ, range (pantsTorus k) := fun k l m hk hl =>
      union_subset (subset_biUnion_of_mem (u := fun k => range (pantsTorus k)) hk)
        (subset_biUnion_of_mem (u := fun k => range (pantsTorus k)) hl)
    -- the first subtree
    obtain ⟨H₁, hH₁, hor₁⟩ := h₁.exists_isTautFoliation ((hF 1).1.comp_gluing A).isFoliatedAt
      ((hF 1).1.comp_gluing A).isTautAt (hE ▸ hH) hHK
      (((hF 1).2.2.mono (hsub 2 0 1 (by decide) (by decide))).comp_gluing (hF 1).1 A) hφK
    have h0 := h₁.isProductNear (E := range (pantsTorus 2)) hor₁
      ((hF 0).2.2.mono ((hC A 1).symm ▸ hsub 1 2 0 (by decide) (by decide)))
    have h2 := h₁.isProductNear (E := range (pantsTorus 0)) hor₁
      ((hF 2).2.2.mono ((hC A 1).symm ▸ hsub 1 0 2 (by decide) (by decide)))
    -- the second subtree
    have hi2 : range (i ∘ pantsTorus 2 ∘ B.homeo) = i '' range (pantsTorus 2) := by
      rw [range_comp, hC]
    obtain ⟨H₂, hH₂, hor₂⟩ := h₂.exists_isTautFoliation ((hF 2).1.comp_gluing B).isFoliatedAt
      ((hF 2).1.comp_gluing B).isTautAt (E := i '' range (pantsTorus 0))
      (by rwa [hi2, ← image_union]) hHL (h2.comp_gluing (hF 2).1 B) hφL
    have h3 := h₂.isProductNear (E := ∅) hor₂ (h0.mono (by rw [hi2, union_empty]))
    have h4 : ((↑) : X → M) ∘ i ∘ pantsTorus 0 = j ∘ pantsTorus 0 := funext fun _ => hi _
    rw [h4, image_empty] at h3
    rw [← range_comp, ← range_comp, h4] at hH₂
    exact ⟨H₂, v 0, F 0, (hF 0).1, (hF 0).2.1, hH₂, h3⟩

/-- **The foliation of a closed space.** -/
theorem ClosedCode.Realises.exists_isTautFoliation {c : ClosedCode} {Y : Type u}
    [TopologicalSpace Y] (h : c.Realises Y) {ρ : Lattice →* (ℝ ≃o ℝ)} {x : ℝ}
    (h₁ : c.left.Acts ρ x) (h₂ : c.right.Acts (ρ.comp c.gluing.hom) x) :
    ∃ H : Y → Y → ℝ, IsTautFoliation H ∅ := by
  obtain ⟨K, L, f, g, hK, hL, hf, hg, hcov, hKL, hfg⟩ := h
  have h := isGluedAlong_of_closedCode hK hL hcov hKL hfg
  obtain ⟨HK, vK, fK, hfK, hxK, hHK, hφK⟩ := hf.exists_isTautFoliation h₁
  obtain ⟨HL, vL, fL, hfL, hxL, hHL, hφL⟩ := hg.exists_isTautFoliation h₂
  obtain ⟨HL, hHL, hφL⟩ := hg.exists_isTautFoliation_of_range hHL hfL hφL
    (hfK.comp_gluing c.gluing) ⟨x, hxL, by rwa [c.gluing.surjective_plane.range_comp]⟩
  obtain ⟨H, hH, -⟩ := h.exists_isTautFoliation (hfK.comp_gluing c.gluing).isFoliatedAt
    (hfK.comp_gluing c.gluing).isTautAt (E := ∅)
    (by rwa [union_empty, c.gluing.homeo.surjective.range_comp]) hHL
    (hφK.comp_gluing hfK c.gluing) hφL
  exact ⟨H, image_empty ((↑) : K → Y) ▸ hH⟩

end FurtherProofs.GraphManifold
