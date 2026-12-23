/-
Twisted fields over an open handlebody.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.TwistedSheet
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Fields

/-!
# Twisted fields over an open handlebody

Let an open handlebody lie in a closed three-manifold, with a vector field that is a positive normal
of the complex tangencies deep in the handlebody.  For every map of the boundary surface to the
circle there is a field, changed deep in the handlebody only, whose sheet has at the surface the
lift of the given one times this map.

## Main result

* `FloerAnalysis.TripleManifold.exists_twisted_handlebody`: the field and the sheet.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology PoleDegree FloerAnalysis.SpinClass

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3 TriangleSpinClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {J : AlmostComplexPair oX}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {w : ∀ q : M, TangentSpace (𝓡 3) q} {g : ℕ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {S V : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [CompactSpace S]
  [TopologicalSpace V] [T2Space V] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) V]
  [IsManifold (𝓡 3) ∞ V] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {oV : Manifold.Orientation (𝓡 3) V}
  {d : ℕ} {a : Fin d → Circle → S} {k : S × ℝ → V} {v : V → M}

/-- **Twisting a field over an open handlebody** of a closed three-manifold. -/
theorem exists_twisted_handlebody (hV : IsOpenHandlebody oS oV a k) (hv : IsOpenEmbedding v)
    (ho : IsRightHanded o he) {j : M → X} (hj : IsBoundaryPiece j) (G : LowerFlow w g)
    (hG : G.below = v '' (k '' (univ ×ˢ Ioi 0))ᶜ) {f : M → ℝ × ℂ} (hf : Continuous f)
    (hf0 : ∀ x, f x ≠ 0) (hfJ : ∀ y ∈ deepPart k,
      IsPositiveNormalAt o j J.J (v y) (frameVector e (v y) (f (v y)))) (u : C(S, Circle)) :
    ∃ (f' : M → ℝ × ℂ) (n n' : v '' (k '' (univ ×ˢ Ioi 0))ᶜ → ℝ × ℂ)
      (s s' : v '' (k '' (univ ×ˢ Ioi 0))ᶜ → ℂ × ℂ), Continuous f' ∧ (∀ x, f' x ≠ 0) ∧
      (∀ x ∉ v '' deepPart k, f' x = f x) ∧
      IsSheet J (fun a : v '' (k '' (univ ×ˢ Ioi 0))ᶜ => j a) (fun a => sheetFrame e j a) n s ∧
      (∀ J' : AlmostComplexPair oX,
        (∀ y ∈ (k '' (univ ×ˢ Ioi 0))ᶜ, f' (v y) = f (v y) → J'.J (j (v y)) = J.J (j (v y))) →
        (∀ y ∈ deepPart k,
          IsPositiveNormalAt o j J'.J (v y) (frameVector e (v y) (f' (v y)))) →
        IsSheet J' (fun a : v '' (k '' (univ ×ˢ Ioi 0))ᶜ => j a)
          (fun a => sheetFrame e j a) n' s') ∧
      ∀ (a : v '' (k '' (univ ×ˢ Ioi 0))ᶜ) (p : S), (a : M) = v (k (p, 0)) →
        n' a = n a ∧ s' a = (u p * (s a).1, u p * (s a).2) := by
  have h0 : Real.artanh (-3 / 4) ≤ 0 := Real.artanh_nonpos (by norm_num)
  obtain ⟨t₁, ht₁⟩ := exists_lt (Real.artanh (-3 / 4))
  obtain ⟨t₂, ht₂⟩ := exists_lt t₁
  have hk := hV.isOpenEmbedding
  have hvk : IsOpenEmbedding (v ∘ k) := hv.comp hk
  have hmem (I : Set ℝ) (q : S × ℝ) : k q ∈ k '' (univ ×ˢ I) ↔ q.2 ∈ I := by
    rw [hk.injective.mem_set_image]
    simp
  have hsub {I I' : Set ℝ} (h : I ⊆ I') : (k '' (univ ×ˢ I'))ᶜ ⊆ (k '' (univ ×ˢ I))ᶜ :=
    compl_subset_compl.2 (image_mono (prod_mono_right h))
  have hcl (t : ℝ) (ht : t ≤ 0) : IsClosed (v '' (k '' (univ ×ˢ Ioi t))ᶜ) :=
    ((hV.isCompact.of_isClosed_subset (hk.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)).isClosed_compl
      (hsub (Ioi_subset_Ioi ht))).image hv.continuous).isClosed
  let U : M → Circle := extend (v ∘ k) (fun q => u q.1) 1
  have hU (q : S × ℝ) : U (v (k q)) = u q.1 := hvk.injective.extend_apply _ _ q
  have hUc : ContinuousOn U (range (v ∘ k)) := by
    rintro _ ⟨q, rfl⟩
    refine (hvk.continuousAt_iff.1 (Continuous.continuousAt ?_)).continuousWithinAt
    exact (u.continuous.comp continuous_fst).congr fun q => (hU q).symm
  have hLH : k '' (univ ×ˢ Icc t₂ 0) ⊆ (k '' (univ ×ˢ Ioi 0))ᶜ := by
    rintro _ ⟨q, hq, rfl⟩ h
    exact ((hmem _ q).1 h).not_ge hq.2.2
  have hWL : v '' (k '' (univ ×ˢ Ici t₁))ᶜ ∩ (v '' (k '' (univ ×ˢ Ioi t₂))ᶜ)ᶜ ⊆
      v '' (k '' (univ ×ˢ Icc t₂ 0)) := by
    rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
    obtain ⟨q, hq, rfl⟩ : y ∈ k '' (univ ×ˢ Ioi t₂) := not_not.1 fun h => hy' ⟨y, h, rfl⟩
    have h1 : q.2 < t₁ := not_le.1 fun h => hy ((hmem _ q).2 h)
    exact ⟨_, ⟨q, ⟨trivial, hq.2.le, by linarith⟩, rfl⟩, rfl⟩
  have hH : v '' (k '' (univ ×ˢ Ioi 0))ᶜ ⊆
      v '' (k '' (univ ×ˢ Ici t₁))ᶜ ∪ v '' (k '' (univ ×ˢ Icc t₂ 0)) := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases h : y ∈ k '' (univ ×ˢ Ici t₁)
    · obtain ⟨q, hq, rfl⟩ := h
      exact .inr ⟨_, ⟨q, ⟨trivial, ht₂.le.trans hq.2, not_lt.1 fun h => hy ((hmem _ q).2 h)⟩, rfl⟩,
        rfl⟩
    · exact .inl ⟨y, h, rfl⟩
  obtain ⟨f', n, n', s, s', h1, h2, h3, h4, h5, h6, h7⟩ := exists_twisted_sheet ho hj G hG
    (hv.isOpenMap _ (hV.isClosed_image_Ici t₁).isOpen_compl) (hcl t₂ (by linarith)).isOpen_compl
    (by
      rw [union_comm, ← compl_subset_iff_union, compl_compl]
      exact image_mono (hsub fun t ht => ht₂.trans_le ht))
    (hcl t₁ (by linarith)) (image_mono (hsub Ioi_subset_Ici_self))
    (((isCompact_univ.prod isCompact_Icc).image hk.continuous).image hv.continuous).isClosed
    (image_mono hLH) hWL hH hf hf0 (S := J) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hfJ y (hsub (fun t ht => ht₁.trans_le ht) hy)) (hUc.mono (by
        rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
        exact ⟨q, rfl⟩))
  refine ⟨f', n, n', s, s', h1, h2, fun x hx => h3 fun hx' => hx ?_, h5, fun J' hJ hJ' =>
    h6 J' ?_ ?_, fun a p ha => ?_⟩
  · exact image_mono (hsub fun t ht => ht₁.le.trans ht) hx'
  · rintro _ ⟨y, hy, rfl⟩
    exact hJ y (hLH hy) (h4 ⟨y, hy, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    exact hJ' y (hsub (fun t ht => ht₁.le.trans ht) hy)
  · rw [← hU (p, 0), ← ha]
    exact h7 a (ha ▸ ⟨_, ⟨(p, 0), ⟨trivial, by constructor <;> linarith⟩, rfl⟩, rfl⟩)

end FloerAnalysis.TripleManifold
