/-
Bifolds in normal coordinates over the line are products.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FamilyProduct
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Restrict
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Unique
import Canon.Lemmas.StatementNotions.ConicalBifold.CylinderData

/-!
# Bifolds in normal coordinates over the line

Isomorphisms of bifolds are ones of their products with the line.

Let a bifold over the product of the line and a manifold have normal coordinates along the line
times `K`.  If it is a product at early and at late times, up to an isotopy of the manifold, then it
is a product at all times.

## Main results

* `InstantonWeb.BifoldAtlas.IsIsoAt.prodMap`
* `FurtherProofs.ConicalBifolds.exists_isIsoAt_atlas`
-/

open scoped Manifold ContDiff Topology
open Set Manifold InstantonWeb
open GaugeAnalysis.WebProductCylinder (atlas spaceProj_joinTime)

noncomputable section

open InstantonWeb.CylinderModel InstantonWeb.FlatModel StatementNotions.ConicalBifold in
/-- Isomorphisms of bifolds are ones of their products with the line. -/
theorem InstantonWeb.BifoldAtlas.IsIsoAt.prodMap {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] {S : Set M} {S' : Set M'} {A : BifoldAtlas 3 I M S}
    {A' : BifoldAtlas 3 I' M' S'} {f : M → M'} {q : ℝ × M} (h : A.IsIsoAt A' f q.2) :
    (atlas A).IsIsoAt (atlas A') (Prod.map id f) q := by
  obtain ⟨i, j, ψ, x, hx, e, hψx, hψ, hc⟩ := h
  have h1 : spaceProj (joinTime q.1 x) = x := spaceProj_joinTime _ _
  refine ⟨(none, i), (none, j), overTime ψ, joinTime q.1 x, ⟨trivial, h1.symm ▸ hx⟩,
    Prod.ext rfl ((congrArg (A.chart i) h1).trans e), ⟨trivial, ?_⟩, ?_, ?_⟩
  · rwa [overTime, h1, spaceProj_joinTime]
  · have h2 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) ∞
        (Prod.map id ψ) (timeEquiv.symm (joinTime q.1 x)) :=
      ((Diffeomorph.refl _ _ _).isLocalDiffeomorph _).prodMap (h1.symm ▸ hψ)
    exact ((isLocalDiffeomorph_timeEquiv_symm _).comp _ _ h2).comp _ _
      (isLocalDiffeomorph_timeEquiv _)
  · filter_upwards [(spaceProj.continuous.tendsto' _ _ h1).eventually hc] with y hy
    exact Prod.ext rfl ((congrArg (A'.chart j) (spaceProj_joinTime _ _)).trans hy)

namespace FurtherProofs.ConicalBifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {K N w : Set M}

/-- **Bifolds over the line with given ends** are products, up to the end of an isotopy and the
family `h`.  The isotopy keeps the points at early and late times, off the neighbourhood `N` of `K`,
and over `K` and `w`. -/
theorem exists_isIsoAt_atlas {A : BifoldAtlas 3 I M K}
    {B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) (univ ×ˢ K)} (hN : IsCompact N)
    (hKN : K ⊆ interior N)
    (hS : ∀ p ∈ K, ∃ v : M → ℂ,
      (∀ᶠ x in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v x ∧ (v x = 0 ↔ x ∈ K) ∧ (x ∈ w → (v x).im = 0)) ∧
        Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) v p))
    (hA : ∀ p ∈ K, A.IsConicalAt p) (hB : ∀ q, q.2 ∈ K → B.IsConicalAt q)
    {h : ℝ → M ≃ₘ⟮I, I⟯ M} (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × M => h q.1 q.2)
    (hKw : ∀ t, ∀ p ∈ K ∪ w, h t p = p)
    (he : ∀ q, 1 < |q.1| → q.2 ∈ K → B.IsIsoAt (atlas A) (fun q => (q.1, h q.1 q.2)) q) :
    ∃ (G : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M))
      (ψ : ℝ → (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)),
      IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod I) ψ ∧
        (∀ t q, 2 ≤ |q.1| ∨ q.2 ∉ N ∨ q.2 ∈ K ∪ w → ψ t q = q) ∧
        (∀ q, G q = ((ψ 1 q).1, h (ψ 1 q).1 (ψ 1 q).2)) ∧ ∀ q, B.IsIsoAt (atlas A) G q := by
  obtain ⟨F, hF⟩ := FurtherNotions.KirbyIsotopy.exists_diffeomorph_prod h hh
  have hFK : F ⁻¹' (univ ×ˢ K) = univ ×ˢ K := by
    ext q
    simp only [mem_preimage, hF, mem_prod, mem_univ, true_and]
    refine ⟨fun hq => ?_, fun hq => by rwa [hKw _ _ (.inl hq)]⟩
    rwa [← (h q.1).injective (hKw q.1 _ (.inl hq))]
  obtain ⟨A', hA'⟩ : ∃ A' : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) (univ ×ˢ K),
      ∀ q, A'.IsIsoAt (atlas A) F q ∧ ((atlas A).IsConicalAt (F q) → A'.IsConicalAt q) := by
    have h1 := FoamBifolds.exists_restrict (atlas A) F.isLocalDiffeomorph F.injective
    rwa [hFK] at h1
  let C : Set (ℝ × M) := {q | 3 / 2 ≤ |q.1|} ∪ Prod.snd ⁻¹' (interior N)ᶜ
  have hC : IsClosed C := (isClosed_le (by fun_prop) (by fun_prop)).union
    (isOpen_interior.isClosed_compl.preimage continuous_snd)
  have hCc : IsCompact (closure Cᶜ) := by
    refine ((isCompact_Icc (a := -(3 / 2 : ℝ)) (b := 3 / 2)).prod hN).closure_of_subset
      fun q hq => ?_
    have h1 := not_or.1 hq
    exact ⟨abs_le.1 (not_le.1 h1.1).le, interior_subset (not_not.1 h1.2)⟩
  have hid {q : ℝ × M} (hq : q.2 ∈ K ∪ w) : F q = q := by rw [hF, hKw _ _ hq]
  have hBA (q) (hq : q ∈ C) : B.IsIsoAt A' id q := by
    by_cases hqK : q.2 ∈ K
    · have h1 : (3 / 2 : ℝ) ≤ |q.1| := hq.resolve_right fun h => h (hKN hqK)
      have h2 : B.IsIsoAt (atlas A) F q :=
        (he q (h1.trans_lt' (by norm_num)) hqK).congr (.of_forall hF)
      exact (h2.trans ((hA' q).1.symm (.of_forall F.symm_apply_apply))).congr
        (.of_forall fun q => (F.symm_apply_apply q).symm)
    · exact (BifoldAtlas.isIsoAt_iff_of_notMem (fun h => hqK h.2) fun h => hqK h.2).2
        ((Diffeomorph.refl _ _ _).isLocalDiffeomorph q)
  have hS' (q : ℝ × M) (hq : q.2 ∈ K) : ∃ v : ℝ × M → ℂ,
      (∀ᶠ x in 𝓝 q, ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ v x ∧ (v x = 0 ↔ x ∈ univ ×ˢ K) ∧
        (x ∈ univ ×ˢ w → (v x).im = 0)) ∧
          Function.Surjective (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) v q) := by
    obtain ⟨v, hv, hv'⟩ := hS q.2 hq
    refine ⟨v ∘ Prod.snd, (continuousAt_snd.eventually hv).mono fun x hx =>
      ⟨hx.1.comp x contMDiffAt_snd, hx.2.1.trans (and_iff_right trivial).symm,
        fun h => hx.2.2 h.2⟩, ?_⟩
    rw [mfderiv_comp q (hv.self_of_nhds.1.mdifferentiableAt (by simp)) mdifferentiableAt_snd,
      mfderiv_snd]
    exact hv'.comp fun c => ⟨(0, c), rfl⟩
  obtain ⟨ψ, hψc, hψC, hψ⟩ := BifoldAtlas.exists_isotopy_isIsoAt (O := univ) (w := univ ×ˢ w)
    (fun q hq => hS' q hq.1.2) (fun q hq => hB q hq.1.2)
    (fun q hq => (hA' q).2 (StatementNotions.ConicalBifold.isConicalAt_atlas
      (hA _ (by rw [hid (.inl hq.1.2)]; exact hq.1.2)))) hC isOpen_univ (subset_univ _) hCc hBA
  refine ⟨(ψ 1).trans F, ψ, hψc, fun t q hq => hψC t q ?_, fun q => hF _, fun q =>
    (hψ q).trans (hA' (ψ 1 q)).1⟩
  obtain hq | hq | hq | hq := hq
  exacts [.inl (.inl (.inl (.inl ((by norm_num : (3 / 2 : ℝ) ≤ 2).trans hq)))),
    .inl (.inl (.inl (.inr fun h => hq (interior_subset h)))), .inl (.inl (.inr ⟨trivial, hq⟩)),
    .inr ⟨trivial, hq⟩]

end FurtherProofs.ConicalBifolds
