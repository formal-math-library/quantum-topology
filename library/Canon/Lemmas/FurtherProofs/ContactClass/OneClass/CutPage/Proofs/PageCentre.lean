/-
Moving the points of a page off its strips.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.PageDisc

/-!
# The page off the strips is homogeneous

The page off the strips of a page cut is an open disc.  So a diffeomorphism of the page that fixes
the binding and the strips carries a given point of it to another one.

## Main results

* `FurtherProofs.ContactClass.exists_diffeomorph_page`: the diffeomorphism.
-/

open Set Function Metric Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **Points of a page off the strips of a page cut** are moved to each other by diffeomorphisms of
the page that fix the strips. -/
theorem exists_diffeomorph_page (o : Manifold.Orientation (𝓡 3) M) (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {d : ℕ}
    {F : Fin d → ℝ × ℝ → M} {δ : ℝ} {Q : ℂ → M} {a : Fin d × Bool → ℝ → ℂ}
    (hF : IsStripSystem π T δ F)
    (hQ : IsPageCut (⋃ i, range (L i)) π Q a fun i σ => F i ((σ + 1) / 2, 0)) {η : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    [IsManifold (𝓡∂ 2) ∞ P] [T2Space P] {j : P → M} (hj : IsEmbedding j)
    (hjr : range j = (⋃ i, range (L i)) ∪ {q | π q = -1})
    (hjb : (𝓡∂ 2).boundary P = j ⁻¹' ⋃ i, range (L i)) {p q : P}
    (hp : j p ∉ (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η))
    (hq : j q ∉ (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η)) :
    ∃ Ψ : P ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ P, Ψ p = q ∧
      (∀ x, j x ∈ (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η) → Ψ x = x) ∧
      ∀ o : Manifold.Orientation (𝓡∂ 2) P, o.Preserves o Ψ := by
  set A := (⋃ i, range (L i)) ∪ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-η) η) with hA
  have hAc : IsClosed A := by
    refine L.isClosed_carrier.union (isClosed_iUnion_of_finite fun i => ?_)
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((hF.continuousOn i).mono
      (prod_mono_right (Icc_subset_Icc (by linarith [hη.2]) hη.2.le)))).isClosed
  have hπp : π (j p) = -1 := (hjr.subset (mem_range_self p)).resolve_left fun h => hp (Or.inl h)
  obtain ⟨G, hGc, -, -, hGb, -, -⟩ := exists_pageDisc o hn hsm hπ hF hQ hη hπp hp
  have hGj : ∀ z ∈ ball (0 : ℂ) 1, ∃ x, j x = G z := fun z hz => by
    rw [← mem_range, hjr]
    exact (hGb.subset (mem_image_of_mem G hz)).1
  have : Nonempty P := ⟨p⟩
  have hW : j ⁻¹' Aᶜ = (fun z => invFun j (G z)) '' ball 0 1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := hGb.superset ⟨hjr.subset (mem_range_self x), hx⟩
      exact ⟨z, hz, hj.injective ((invFun_eq (hGj z hz)).trans hzx)⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_preimage, invFun_eq (hGj z hz)]
      exact (hGb.subset (mem_image_of_mem G hz)).2
  obtain ⟨Ψ, h1, h2, h3, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡∂ 2)
    (hAc.isOpen_compl.preimage hj.continuous) (by
      rw [hW]
      exact (convex_ball _ _).isPreconnected.image _ (hj.continuousOn_iff.2
        ((hGc.mono ball_subset_closedBall).congr fun z hz => invFun_eq (hGj z hz))))
    (fun x hx => by
      by_contra h0
      exact hx (Or.inl (hjb.subset (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).2 h0))))
    hp hq
  exact ⟨Ψ, h1, fun x hx => h2 x (not_not.2 hx), h3⟩

end FurtherProofs.ContactClass
