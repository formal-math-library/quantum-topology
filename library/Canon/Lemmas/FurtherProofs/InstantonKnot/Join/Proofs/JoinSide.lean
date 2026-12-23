/-
A part of the three-manifold in the join of the cylinder.
-/
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.RoundTubes

/-!
# Parts of the join of the cylinder

## Main results

* `FurtherProofs.InstantonKnot.Join.IsCylinderJoin.exists_side`: the cylinder over a part of the
  three-manifold which contains one of the two collars, without a round tube, lies in the join.
-/

open scoped Manifold ContDiff
open Set Manifold Function
open Manifold3 (realLine)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}

/-- A part of the three-manifold which contains one of the two collars, in the join. -/
theorem IsCylinderJoin.exists_side [CompactSpace S] [T2Space Y] (hΨ : IsCrossing oS o o' u v Ψ)
    (h : IsCylinderJoin o oZ u i r t) {Y₀ : Type} [TopologicalSpace Y₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀] [IsManifold (𝓡 3) ∞ Y₀] [Nonempty Y₀]
    {o₀ : Manifold.Orientation (𝓡 3) Y₀} {σ : Y₀ → Y} (hσ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ)
    (hσi : Injective σ) (hσo : o₀.Preserves o σ) {u₀ : S × ℝ → Y₀} {b : Bool}
    (hu : ∀ s x, u (copy b s, x) = σ (u₀ (s, x))) (hu' : ∀ s x, u (copy (!b) s, x) ∉ range σ) :
    ∃ j : OpenPartialHomeomorph (ℝ × Y₀) Z, j.source = (collarTube u₀ '' {x | ‖x.2‖ ≤ 1})ᶜ ∧
      j.target = i '' {q ∈ i.source | q.2 ∈ range σ} ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ j j.source ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ j.symm j.target ∧
      (∀ q ∈ j.source, (realLine.prod o₀).PreservesAt oZ j q) ∧
      (∀ q, far ≤ |q.1| → j q = i (q.1, σ q.2)) ∧
      (∀ s w, 1 < ‖w‖ → ‖w‖ < Real.exp (2 * Real.pi) →
        j (collarTube u₀ (s, w)) = r (s, bif b then w else -w⁻¹)) ∧
      ∀ q ∈ j.source, ∃ q' ∈ i.source, j q = i q' ∧
        (q'.2 = σ q.2 ∨ ∃ p x x', σ q.2 = u (p, x) ∧ q'.2 = u (p, x')) := by
  obtain ⟨j, hs, ht, hj, hj', hjo, hj1, hj2, hj3⟩ := h.exists_round hΨ
  have hloc : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id σ : ℝ × Y₀ → ℝ × Y) := fun q =>
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph q.1).prodMap (hσ q.2)
  obtain ⟨e, he, he', hef, hes, hes'⟩ := exists_openPartialHomeomorph_of_injOn isOpen_univ
    (injective_id.prodMap hσi).injOn fun x _ => hloc x
  have hp {p : S ⊕ S} {x : ℝ} (h : u (p, x) ∈ range σ) : ∃ s, p = copy b s := by
    obtain ⟨s, rfl | rfl⟩ : ∃ s, p = copy b s ∨ p = copy (!b) s := by
      cases b <;> rcases p with s | s <;> exact ⟨s, by simp [copy]⟩
    · exact ⟨s, rfl⟩
    · exact absurd h (hu' s x)
  have hu₀ (p : S × ℂ) : e (collarTube u₀ p) = collarTube u (copy b p.1, p.2) := by
    rw [hef]
    exact Prod.ext rfl (hu _ _).symm
  have hi {p : S ⊕ S} {x : ℝ} (h : u (p, x) ∈ range σ) (x' : ℝ) : u (p, x') ∈ range σ := by
    obtain ⟨s, rfl⟩ := hp h
    exact ⟨_, (hu s x').symm⟩
  have hsrc : (e.trans j).source = (collarTube u₀ '' {x | ‖x.2‖ ≤ 1})ᶜ := by
    rw [OpenPartialHomeomorph.trans_source, he, univ_inter, hs, preimage_compl, compl_inj_iff]
    ext q
    constructor
    · rintro ⟨⟨p, w⟩, hw, hq⟩
      obtain ⟨s, rfl⟩ := hp (p := p) (x := w.re) ⟨q.2, congrArg Prod.snd (hef ▸ hq.symm)⟩
      exact ⟨(s, w), hw, e.injOn (he ▸ mem_univ _) (he ▸ mem_univ _) ((hu₀ _).trans hq)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, (hu₀ p).symm⟩
  have hsj {q : ℝ × Y₀} (hq : q ∈ (e.trans j).source) : e q ∈ j.source := hq.2
  refine ⟨e.trans j, hsrc, ?_, hj.comp (hes.mono inter_subset_left) fun q => hsj,
    hes'.comp (hj'.mono inter_subset_left) fun z hz => hz.2, fun q hq => ?_, fun q hq => ?_,
    fun s w hw hw' => ?_, fun q hq => ?_⟩
  · rw [← OpenPartialHomeomorph.image_source_eq_target]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨q', hq', h1, h2⟩ := hj3 _ (hsj hq)
      refine ⟨q', ⟨hq', ?_⟩, h1.symm⟩
      rw [hef] at h2
      obtain h2 | ⟨p, x, x', h2, h3⟩ := h2
      · exact ⟨q.2, h2.symm⟩
      · exact h3 ▸ hi ⟨q.2, h2⟩ x'
    · rintro _ ⟨q', ⟨hq', hσ'⟩, rfl⟩
      have h0 : i q' ∈ j.target := ht ▸ i.map_source hq'
      obtain ⟨q'', hq'', h1, h2⟩ := hj3 _ (j.map_target h0)
      rw [j.right_inv h0] at h1
      obtain rfl := i.injOn hq' hq'' h1
      have h3 : (j.symm (i q')).2 ∈ range σ := by
        obtain h2 | ⟨p, x, x', h2, h3⟩ := h2
        · exact h2 ▸ hσ'
        · exact h2 ▸ hi (h3 ▸ hσ') x
      obtain ⟨y, hy⟩ := h3
      have h4 : e ((j.symm (i q')).1, y) = j.symm (i q') := by
        rw [hef]
        exact Prod.ext rfl hy
      refine ⟨((j.symm (i q')).1, y), ?_, (congrArg j h4).trans (j.right_inv h0)⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨he ▸ mem_univ _, mem_preimage.2 (h4.symm ▸ j.map_target h0)⟩
  · have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) j (e q) :=
      (hj.contMDiffAt (j.open_source.mem_nhds (hsj hq))).mdifferentiableAt (by simp)
    have h2 : (realLine.prod o₀).PreservesAt (realLine.prod o) (Prod.map id σ) q :=
      .prodMap (Orientation.preservesAt_id _ _) (hσo q.2) mdifferentiableAt_id
        ((hσ q.2).mdifferentiableAt (by simp))
    exact (hjo _ (hsj hq)).comp (hef ▸ h2) h1 (hef ▸ (hloc q).mdifferentiableAt (by simp))
  · exact (hj2 (e q) (by rw [hef]; exact hq)).trans (by rw [hef]; rfl)
  · refine (congrArg j (hu₀ (s, w))).trans ?_
    cases b
    · exact (hj1 s w hw hw').2
    · exact (hj1 s w hw hw').1
  · obtain ⟨q', hq', h1, h2⟩ := hj3 _ (hsj hq)
    rw [hef] at h2
    exact ⟨q', hq', h1, h2⟩

end FurtherProofs.InstantonKnot.Join
