/-
Bifolds are pulled back along open embeddings.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso

/-!
# The restriction of a bifold

Let `ι : N → M` be an injective local diffeomorphism.  A bifold structure on `M` with the singular
set `S` restricts to one on `N` with the singular set `ι ⁻¹' S`, and `ι` is an isomorphism of the
bifolds near every point.

## Main result

* `FoamBifolds.exists_restrict`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {n : ℕ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {S : Set M}
  (A : BifoldAtlas n I M S) {ι : N → M} (hι : IsLocalDiffeomorph I' I ∞ ι)
  (hi : Function.Injective ι)

include hι hi in
/-- The inverse of an injective local diffeomorphism is one. -/
private theorem isLocalDiffeomorphAt_invFun [Nonempty N] (p : N) :
    IsLocalDiffeomorphAt I I' ∞ (Function.invFun ι) (ι p) := by
  obtain ⟨Φ, hp, e⟩ := hι p
  refine ⟨Φ.symm, e hp ▸ Φ.map_source hp, fun q hq => ?_⟩
  have h : ι (Φ.symm q) = q := (e (Φ.map_target hq)).trans (Φ.right_inv hq)
  rw [← h, Function.leftInverse_invFun hi, h]

/-- The restriction of a bifold to the source of an injective local diffeomorphism. -/
private def restrict [Nonempty N] : BifoldAtlas n I' N (ι ⁻¹' S) where
  Index := A.Index
  axes := A.axes
  card_axes := A.card_axes
  domain i := A.domain i ∩ A.chart i ⁻¹' range ι
  isOpen_domain i := (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i)
    hι.isOpen_range
  stable_domain i s hs x hx := ⟨A.stable_domain i s hs hx.1, by
    rw [mem_preimage, ← (A.chart_eq_iff i x hx.1 _ (A.stable_domain i s hs hx.1)).2 ⟨s, hs, rfl⟩]
    exact hx.2⟩
  chart i := Function.invFun ι ∘ A.chart i
  continuousOn_chart i x hx := by
    obtain ⟨hx, p, hp⟩ := hx
    refine ContinuousAt.continuousWithinAt (ContinuousAt.comp ?_ (A.continuousAt_chart hx))
    rw [← hp]
    exact (isLocalDiffeomorphAt_invFun hι hi p).contMDiffAt.continuousAt
  isOpen_image i U hU hUD := by
    have h : Function.invFun ι ∘ A.chart i '' U = ι ⁻¹' (A.chart i '' U) := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (Function.invFun_eq (hUD hx).2).symm⟩
      · rintro ⟨x, hx, e⟩
        exact ⟨x, hx, (congrArg _ e).trans (Function.leftInverse_invFun hi p)⟩
    rw [h]
    exact (A.isOpen_image i U hU (hUD.trans inter_subset_left)).preimage hι.contMDiff.continuous
  chart_eq_iff i x hx y hy := by
    rw [← A.chart_eq_iff i x hx.1 y hy.1, ← hi.eq_iff]
    simp only [Function.comp_apply]
    rw [Function.invFun_eq hx.2, Function.invFun_eq hy.2]
  chart_mem_iff i x hx := by
    rw [← A.chart_mem_iff i x hx.1, mem_preimage, Function.comp_apply, Function.invFun_eq hx.2]
  exists_chart p := by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart (ι p)
    exact ⟨i, x, ⟨hx, p, e.symm⟩, (congrArg _ e).trans (Function.leftInverse_invFun hi p)⟩
  contMDiffAt_chart i x hx hf := by
    obtain ⟨hx, p, hp⟩ := hx
    refine ContMDiffAt.comp x ?_ (A.contMDiffAt_chart i x hx hf)
    rw [← hp]
    exact (isLocalDiffeomorphAt_invFun hι hi p).contMDiffAt
  bijective_mfderiv i x hx hf := by
    obtain ⟨hx, p, hp⟩ := hx
    have h := isLocalDiffeomorphAt_invFun hι hi p
    rw [hp] at h
    rw [mfderiv_comp x (h.mdifferentiableAt (by simp))
      ((A.contMDiffAt_chart i x hx hf).mdifferentiableAt (by simp)),
      ← h.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (A.bijective_mfderiv i x hx hf)
  exists_lift i j x hx y hy e := by
    obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := A.exists_lift i j x hx.1 y hy.1
      ((Function.invFun_eq hx.2).symm.trans ((congrArg ι e).trans (Function.invFun_eq hy.2)))
    refine ⟨U ∩ A.chart i ⁻¹' range ι, ψ, ?_, ⟨hxU, hx.2⟩, inter_subset_inter_left _ hUd, hψx,
      fun r hr => ⟨hm hr.1, ?_⟩, hψ.mono inter_subset_left, fun r hr => congrArg _ (hc r hr.1)⟩
    · exact ((A.continuousOn_chart i).mono hUd).isOpen_inter_preimage hU hι.isOpen_range
    · rw [mem_preimage, hc r hr.1]
      exact hr.2

include hι hi in
/-- **Bifolds are pulled back along injective local diffeomorphisms.** -/
theorem exists_restrict : ∃ B : BifoldAtlas n I' N (ι ⁻¹' S),
    ∀ x, B.IsIsoAt A ι x ∧ (A.IsConicalAt (ι x) → B.IsConicalAt x) := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨⟨Empty, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun,
      isEmptyElim, nofun, nofun, nofun⟩, isEmptyElim⟩
  refine ⟨restrict A hι hi, fun p => ⟨?_, ?_⟩⟩
  · obtain ⟨i, x, hx, e⟩ := (restrict A hι hi).exists_chart p
    refine ⟨i, i, id, x, hx, e, hx.1, (Diffeomorph.refl _ _ _).isLocalDiffeomorph x, ?_⟩
    filter_upwards [((restrict A hι hi).isOpen_domain i).mem_nhds hx] with y hy
    exact (Function.invFun_eq hy.2).symm
  · rintro ⟨i, φ, ψ, q, hφ0, e, hφ, hψ, hq, hc⟩
    have h0 : q 0 = 0 := by
      have h1 : stretch {k ∈ A.axes i | φ 0 k = 0} 0 (0 : Coord n) = 0 := by
        ext k
        simp [stretch]
      simpa [h1] using hq.2.2.1 0
    have h1 : ψ 0 = ι p := by rw [← e, hc.self_of_nhds, h0]
    have h2 := isLocalDiffeomorphAt_invFun hι hi p
    rw [← h1] at h2
    exact ⟨i, φ, Function.invFun ι ∘ ψ, q, ⟨hφ0, p, e.symm⟩,
      (congrArg _ e).trans (Function.leftInverse_invFun hi p), hφ,
      hψ.comp (g := Function.invFun ι) _ _ h2, hq,
      hc.mono fun v hv => congrArg (Function.invFun ι) hv⟩

end FoamBifolds
