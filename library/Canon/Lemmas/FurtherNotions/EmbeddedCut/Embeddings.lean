import Canon.Lemmas.ComparisonTheorems.CobordismCategory.Ends
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.RegularCut

/-!
# Embeddings of manifolds with boundary in a vector space

Compact manifolds with boundary, embedded in a finite-dimensional vector space or in `V × [0, 1]`.

## Main results

* `FurtherNotions.EmbeddedCut.isSmoothEmbedding_of_injective_mfderiv`: the embedding criterion.
* `FurtherNotions.EmbeddedCut.exists_emb_affine_comp`: restrictions and affine images of a family of
  embeddings.
* `FurtherNotions.EmbeddedCut.range_mem_properSubmanifolds`: images that lie in `Sub(V)`.
* `FurtherNotions.EmbeddedCut.exists_manifold_sublevel`: the part of a manifold below a regular level.
-/

open Set Function Topology Filter Manifold ComparisonTheorems.CobordismCategory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.EmbeddedCut

section Embeddings

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth embedding in a vector space followed by a linear equivalence. -/
theorem isSmoothEmbedding_linearEquiv_comp [IsManifold I ∞ M] {f : M → E}
    (hf : IsSmoothEmbedding I 𝓘(ℝ, E) ∞ f) (L : E ≃L[ℝ] E') :
    IsSmoothEmbedding I 𝓘(ℝ, E') ∞ (L ∘ f) := by
  obtain ⟨C, _, _, hC⟩ := hf.isImmersion
  refine ⟨IsImmersionOfComplement.isImmersion (F := C) fun x => ?_,
    L.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
  have h := hC x
  have h1 := contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_maximalAtlas
    h.codChart_mem_maximalAtlas)
  have h2 := contMDiffOn_iff_contDiffOn.1 (contMDiffOn_symm_of_mem_maximalAtlas
    h.codChart_mem_maximalAtlas)
  let c : OpenPartialHomeomorph E' E' := L.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    h.codChart ≫ₕ L.toHomeomorph.toOpenPartialHomeomorph
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') ∞ E' := by
    refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_ <;>
      rw [contMDiffOn_iff_contDiffOn]
    · exact L.contDiff.comp_contDiffOn (h1.comp L.symm.contDiff.contDiffOn fun y hy => by
        simpa [c] using hy)
    · exact L.contDiff.comp_contDiffOn (h2.comp L.symm.contDiff.contDiffOn fun y hy => by
        simpa [c] using hy)
  refine IsImmersionAtOfComplement.mk_of_continuousAt
    (L.continuous.comp hf.isEmbedding.continuous).continuousAt (h.equiv.trans L) h.domChart c
    h.mem_domChart_source (by simpa [c] using h.mem_codChart_source) h.domChart_mem_maximalAtlas
    hc ?_
  exact fun z hz => by simpa [c] using h.writtenInCharts hz

/-- **Embedding criterion.** An injective smooth map with injective differentials from a compact
manifold with boundary to a vector space is a smooth embedding. -/
theorem isSmoothEmbedding_of_injective_mfderiv {n : ℕ} [NeZero n] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (𝓡∂ n) ∞ M] {f : M → E} (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, E) ∞ f) (hi : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, E) f x)) :
    IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, E) ∞ f := by
  cases isEmpty_or_nonempty M
  · exact ⟨IsImmersionOfComplement.isImmersion (F := Unit) isEmptyElim, .of_subsingleton f⟩
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  have hL (x : M) : mfderiv (𝓡∂ n) (𝓡 _) (L ∘ f) x =
      L.toContinuousLinearMap.comp (mfderiv (𝓡∂ n) 𝓘(ℝ, E) f x) :=
    (L.hasFDerivAt.hasMFDerivAt.comp x (hf.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have hn : n ≤ Module.finrank ℝ E := by
    obtain ⟨x⟩ := ‹Nonempty M›
    let A : EuclideanSpace ℝ (Fin n) →L[ℝ] E := mfderiv (𝓡∂ n) 𝓘(ℝ, E) f x
    simpa using LinearMap.finrank_le_finrank_of_injective (f := A.toLinearMap) (hd x)
  have h := isSmoothEmbedding_linearEquiv_comp (HalfSpace.isSmoothEmbedding_of_injective_mfderiv
    (f := L ∘ f) (by simpa using hn) (L.contDiff.contMDiff.comp hf) (L.injective.comp hi)
    fun x => by
      rw [hL]
      exact L.injective.comp (hd x)) L.symm
  rwa [← Function.comp_assoc, show L.symm ∘ L = id from funext L.symm_apply_apply] at h

end Embeddings

section Families

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {n : ℕ} [NeZero n]
  {M Q : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [TopologicalSpace Q] [CompactSpace Q]
  [ChartedSpace (EuclideanHalfSpace n) Q] [IsManifold (𝓡∂ n) ∞ Q] {T : Type*} [TopologicalSpace T]

/-- A family of embeddings, restricted along an injective immersion of a compact manifold and
followed by injective affine maps. -/
theorem exists_emb_affine_comp {i : Q → M} (hi : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ i) (hi' : Injective i)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ n) (𝓡∂ n) i x)) {f : T → Emb E (𝓡∂ n) M}
    (hf : Continuous f) {A : T → E →L[ℝ] E'} (hA : Continuous A) (hA' : ∀ t, Injective (A t))
    {c : T → E'} (hc : Continuous c) :
    ∃ g : T → Emb E' (𝓡∂ n) Q, Continuous g ∧ ∀ t x, (g t).1 x = A t ((f t).1 (i x)) + c t := by
  have hr (t : T) : IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, E) ∞ ((f t).1 ∘ i) :=
    isSmoothEmbedding_of_injective_mfderiv ((f t).1.contMDiff.comp hi)
      ((f t).2.isEmbedding.injective.comp hi') fun x => by
        rw [mfderiv_comp x ((f t).1.contMDiff.mdifferentiableAt (by simp))
          (hi.mdifferentiableAt (by simp))]
        exact (injective_mfderiv_emb (f t) (i x)).comp (hd x)
  let r : T → Emb E (𝓡∂ n) Q := fun t => ⟨⟨_, (hr t).contMDiff⟩, hr t⟩
  have hg (t : T) : IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, E') ∞ fun x => A t ((r t).1 x) + c t :=
    isSmoothEmbedding_of_injective_mfderiv (contMDiff_affine (r t) (A t) (c t))
      ((add_left_injective _).comp ((hA' t).comp (r t).2.isEmbedding.injective))
      (injective_mfderiv_affine (r t) (hA' t) (c t))
  exact ⟨fun t => ⟨⟨_, (hg t).contMDiff⟩, hg t⟩,
    continuous_emb_affine (continuous_emb_comp hf hi fun _ _ => rfl : Continuous r) hA hc
      fun _ _ => rfl, fun _ _ => rfl⟩

end Families

section Pieces

universe u v

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} [NeZero n]
  {M : Type v} [TopologicalSpace M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M]

/-- The image of a compact manifold that is embedded in `V × [0, 1]` and meets the two ends exactly
in its boundary lies in `Sub(V)`. -/
theorem range_mem_properSubmanifolds {f : M → V × ℝ}
    (hf : IsSmoothEmbedding (𝓡∂ n) 𝓘(ℝ, V × ℝ) ∞ f) (h01 : ∀ x, (f x).2 ∈ Icc 0 1)
    (hb : f ⁻¹' {p | p.2 = 0 ∨ p.2 = 1} = (𝓡∂ n).boundary M) :
    range f ∈ properSubmanifolds V n := by
  let e : range f ≃ₜ M := hf.isEmbedding.toHomeomorph.symm
  let _ := e.chartedSpacePullback (H := EuclideanHalfSpace n)
  have := e.isManifold_pullback (𝓡∂ n) ∞
  let Φ := e.diffeomorphPullback (𝓡∂ n) ∞
  have hΦ (x : range f) : f (Φ x) = x := congrArg Subtype.val (e.symm_apply_apply x)
  refine ⟨isCompact_range hf.contMDiff.continuous, range_subset_iff.2 h01, _, this, ?_, ?_⟩
  · rw [show (Subtype.val : range f → V × ℝ) = f ∘ Φ from funext fun x => (hΦ x).symm]
    exact hf.comp_diffeomorph Φ
  · rw [← Φ.preimage_boundary (by simp), ← hb, ← preimage_comp,
      show f ∘ Φ = Subtype.val from funext hΦ, Subtype.image_preimage_val]

omit [CompactSpace M] in
/-- The part of a manifold below a regular level in its interior is a manifold, whose boundary
consists of the level and of the part of the boundary below it. -/
theorem exists_manifold_sublevel {h : M → ℝ} (hh : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ h) {b : ℝ}
    (hb : ∀ x, h x = b →
      (𝓡∂ n).IsInteriorPoint x ∧ mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) h x ≠ 0) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace n) {x | h x ≤ b})
      (_ : IsManifold (𝓡∂ n) ∞ {x | h x ≤ b}),
      ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (Subtype.val : {x | h x ≤ b} → M) ∧
      (∀ x, Injective (mfderiv (𝓡∂ n) (𝓡∂ n) (Subtype.val : {x | h x ≤ b} → M) x)) ∧
      ∀ x : {x | h x ≤ b}, (𝓡∂ n).IsBoundaryPoint x ↔
        (𝓡∂ n).IsBoundaryPoint (x : M) ∨ h x = b := by
  have hd (x : M) : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, ℝ) h x := hh.mdifferentiableAt (by simp)
  have hlt {x : M} (hx : h x < b) : {x | h x ≤ b} ∈ 𝓝 x :=
    (hh.continuous.continuousAt.eventually_lt_const hx).mono fun y hy => hy.le
  obtain ⟨c, hc, h1, h2, h3, -⟩ := exists_manifold_cut (K := {x | h x ≤ b}) fun x hx => by
    rcases (show h x ≤ b from hx).lt_or_eq with hx | hx
    · exact .inl (hlt hx)
    · refine .inr ⟨(hb x hx).1, fun y => b - h y, univ, univ_mem,
        (contMDiff_const.sub hh).contMDiffOn, sub_eq_zero.2 hx.symm, fun h0 => (hb x hx).2 ?_,
        fun y _ => (sub_nonneg (a := b) (b := h y)).symm⟩
      have h4 := ((hasMFDerivAt_const b x).sub (hd x).hasMFDerivAt).mfderiv
      exact (sub_eq_zero.1 (h4.symm.trans h0)).symm
  refine ⟨c, hc, h1, fun x => (h2 x).1, fun x => (h3 x).trans (or_congr_right ⟨fun hx => ?_, ?_⟩)⟩
  · exact (show h x ≤ b from x.2).lt_or_eq.resolve_left fun h4 => hx (hlt h4)
  · intro hx hK
    refine (hb x hx).2 (HalfSpace.mfderiv_eq_zero_of_isLocalExtr (hb x hx).1 (hd x) (.inr ?_))
    filter_upwards [hK] with y hy
    rwa [hx]

end Pieces

end FurtherNotions.EmbeddedCut
