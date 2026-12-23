/-
Families of moving curves have the same map on the groups of links.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.MovingLinks

/-!
# Families of moving curves

The zeros of a path of functions on a plane move by an isotopy, if they are simple and stand still
outside a compact set.  So two surfaces over the plane of a chart which are joined by a path of
functions have the same map on the groups of links.

## Main results

* `FurtherProofs.SingularCube.exists_diffeomorph_of_graphs`: the isotopy of curves with heights.
* `FurtherProofs.SingularCube.exists_diffeomorph_of_family`: the isotopy of curves in a plane.
* `FurtherProofs.SingularCube.LinkGroups.exists_eq_of_family`: the map.
-/

open Set Function Manifold
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  {U L₀ : Set Y} {κ : ℂ × ℝ → Y}

/-- **Families of moving graphs** over curves in a chart are isotopic: the zeros of a path of
functions, with the heights `h`, move by an isotopy, if they are simple and stand still outside a
compact set. -/
theorem exists_diffeomorph_of_graphs (hκ : IsChartOff U κ) {a b : ℝ} (hab : a < b)
    {F : ℝ → ℝ × ℂ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hF0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℂ, p.1 ∈ Icc a b → F s p = 0 → fderiv ℝ (F s) p ≠ 0)
    {h : ℝ → ℂ → ℝ} (hh : ContDiff ℝ ∞ (uncurry h)) {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKab : K ⊆ Ioo a b ×ˢ univ) (hFK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, F s p = 0 ↔ F 0 p = 0)
    (hhK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, F 0 p = 0 → h s p.2 = h 0 p.2) {D D' : Set (ℝ × Y)}
    (hD : ∀ t ∈ Icc a b, ∀ q : ℂ × ℝ, (t, κ q) ∈ D ↔ F 0 (t, q.1) = 0 ∧ q.2 = h 0 q.1)
    (hD' : ∀ t ∈ Icc a b, ∀ q : ℂ × ℝ, (t, κ q) ∈ D' ↔ F 1 (t, q.1) = 0 ∧ q.2 = h 1 q.1)
    (hDD' : ∀ t ∈ Icc a b, ∀ y ∉ range κ, (t, y) ∈ D ↔ (t, y) ∈ D') :
    ∃ j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y),
      (∀ p, p.1 ∉ Ioo a b ∨ p.2 ∈ U → j p = p) ∧ ∀ p, p.1 ∈ Icc a b → (p ∈ D ↔ j p ∈ D') := by
  have h0 (s) (p : ℝ × (ℂ × ℝ)) : (⟨F s (p.1, p.2.1), p.2.2 - h s p.2.1⟩ : ℂ) = 0 ↔
      F s (p.1, p.2.1) = 0 ∧ p.2.2 = h s p.2.1 :=
    Complex.ext_iff.trans (and_congr_right' sub_eq_zero)
  have hhc := hh.continuous
  refine exists_diffeomorph_of_path hκ hab
    (F := fun s p => ⟨F s (p.1, p.2.1), p.2.2 - h s p.2.1⟩)
    (K := (fun q : ℝ × (ℝ × ℂ) => (q.2.1, q.2.2, uncurry h (q.1, q.2.2))) '' (Icc 0 1 ×ˢ K))
    (Complex.equivRealProdCLM.symm.contDiff.comp ((hF.comp (contDiff_fst.prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.comp (contDiff_snd.comp
        contDiff_snd))))).prodMk ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).sub
          (hh.comp (contDiff_fst.prodMk (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))))))
    (fun s hs p hp hp0 w => ?_) ((isCompact_Icc.prod hK).image (by fun_prop)) ?_
    (fun s hs p hp => ?_) (fun t ht q => (hD t ht q).trans (h0 0 (t, q)).symm)
    (fun t ht q => (hD' t ht q).trans (h0 1 (t, q)).symm) hDD'
  · let A : ℝ × (ℂ × ℝ) →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap (.fst ℝ ℂ ℝ)
    have h1 : HasFDerivAt (fun p : ℝ × (ℂ × ℝ) => F s (p.1, p.2.1))
        ((fderiv ℝ (F s) (p.1, p.2.1)).comp A) p :=
      ((hF.comp (contDiff_prodMk_right s)).differentiable (by simp) (A p)).hasFDerivAt.comp p
        A.hasFDerivAt
    have h2 : HasFDerivAt (fun p : ℝ × (ℂ × ℝ) => p.2.2 - h s p.2.1) _ p :=
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ))).hasFDerivAt.sub
        (((hh.comp (contDiff_prodMk_right s)).differentiable (by simp) p.2.1).hasFDerivAt.comp p
          ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp (.snd ℝ ℝ (ℂ × ℝ))).hasFDerivAt)
    have h3 := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp p (h1.prodMk h2)
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hF0 s hs (p.1, p.2.1) hp ((h0 s p).1 hp0).1)
    set c := fderiv ℝ (F s) (p.1, p.2.1) v
    refine ⟨((w.re / c) • v.1, (w.re / c) • v.2, w.im + fderiv ℝ (h s) p.2.1 ((w.re / c) • v.2)),
      (congrArg (fun L : ℝ × (ℂ × ℝ) →L[ℝ] ℂ => L _) h3.fderiv).trans
        (Complex.ext ?_ (add_sub_cancel_right _ _))⟩
    show fderiv ℝ (F s) (p.1, p.2.1) ((w.re / c) • v) = w.re
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hKab hp.2).1, mem_univ _⟩
  · have h1 {s} (hs : s ∈ Icc (0 : ℝ) 1) (h2 : p.2.2 = h s p.2.1) : (p.1, p.2.1) ∉ K :=
      fun h1 => hp ⟨(s, p.1, p.2.1), ⟨hs, h1⟩, Prod.ext rfl (Prod.ext rfl h2.symm)⟩
    rw [h0, h0]
    constructor
    · rintro ⟨h2, h3⟩
      have h4 := (hFK s hs _ (h1 hs h3)).1 h2
      exact ⟨h4, h3.trans (hhK s hs _ (h1 hs h3) h4)⟩
    · rintro ⟨h2, h3⟩
      have h4 := h1 (left_mem_Icc.2 zero_le_one) h3
      exact ⟨(hFK s hs _ h4).2 h2, h3.trans (hhK s hs _ h4 h2).symm⟩

/-- **Families of moving curves** in a chart are isotopic: the zeros of a path of functions move by
an isotopy, if they are simple and stand still outside a compact set. -/
theorem exists_diffeomorph_of_family (hκ : IsChartOff U κ) {a b : ℝ} (hab : a < b)
    {F : ℝ → ℝ × ℂ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hF0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℂ, p.1 ∈ Icc a b → F s p = 0 → fderiv ℝ (F s) p ≠ 0)
    {K : Set (ℝ × ℂ)} (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ)
    (hFK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, F s p = 0 ↔ F 0 p = 0) {D D' : Set (ℝ × Y)}
    (hD : ∀ t ∈ Icc a b, ∀ q : ℂ × ℝ, (t, κ q) ∈ D ↔ F 0 (t, q.1) = 0 ∧ q.2 = 0)
    (hD' : ∀ t ∈ Icc a b, ∀ q : ℂ × ℝ, (t, κ q) ∈ D' ↔ F 1 (t, q.1) = 0 ∧ q.2 = 0)
    (hDD' : ∀ t ∈ Icc a b, ∀ y ∉ range κ, (t, y) ∈ D ↔ (t, y) ∈ D') :
    ∃ j : (ℝ × Y) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y),
      (∀ p, p.1 ∉ Ioo a b ∨ p.2 ∈ U → j p = p) ∧ ∀ p, p.1 ∈ Icc a b → (p ∈ D ↔ j p ∈ D') :=
  exists_diffeomorph_of_graphs hκ hab hF hF0 (h := fun _ _ => 0) contDiff_const hK hKab hFK
    (fun _ _ _ _ _ => rfl) hD hD' hDD'

/-- **Families of moving curves** in a chart have the same map. -/
theorem LinkGroups.exists_eq_of_family (T : LinkGroups U L₀) (hκ : IsChartOff U κ) {a b : ℝ}
    {F : ℝ → ℝ × ℂ → ℝ} (hF : ContDiff ℝ ∞ (uncurry F))
    (hF0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℂ, p.1 ∈ Icc a b → F s p = 0 → fderiv ℝ (F s) p ≠ 0)
    {K : Set (ℝ × ℂ)} (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ)
    (hFK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ K, F s p = 0 ↔ F 0 p = 0) {D D' : Set (ℝ × Y)}
    (hD : ∀ t ∈ Icc a b, ∀ q : ℂ × ℝ, (t, κ q) ∈ D ↔ F 0 (t, q.1) = 0 ∧ q.2 = 0)
    (hD' : ∀ t ∈ Icc a b, ∀ q : ℂ × ℝ, (t, κ q) ∈ D' ↔ F 1 (t, q.1) = 0 ∧ q.2 = 0)
    (hDD' : ∀ t ∈ Icc a b, ∀ y ∉ range κ, (t, y) ∈ D ↔ (t, y) ∈ D') {L L' : Set Y}
    {m m' : T.Group L →+ T.Group L'} (h : T.IsMap D a b L L' m) (h' : T.IsMap D' a b L L' m') :
    ∃ s : ℤˣ, ∀ x, m' x = s • m x := by
  obtain ⟨j, hj, hjD⟩ :=
    exists_diffeomorph_of_family hκ (T.isSurface h).lt hF hF0 hK hKab hFK hD hD' hDD'
  exact T.exists_eq_of_diffeomorph j h h' hj hjD

end FurtherProofs.SingularCube
