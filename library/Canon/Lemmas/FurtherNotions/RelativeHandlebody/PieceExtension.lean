/-
Isotopy extension for finitely many overlapping pieces.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.StatementNotions.Tubes.Chart

/-!
# Isotopy extension for pieces

A compact subset of a vector space is covered by finitely many parametrised pieces, which may
overlap: closed tubes, for example, are given by periodic maps.  When the pieces move and their
overlaps are kept, the motion is the restriction of an isotopy of the space.

## Main results

* `FurtherNotions.exists_supportedFamily_of_pieces`
-/

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Finite ι]

omit [FiniteDimensional ℝ E] in
/-- A smooth map has a smooth local inverse where its differential is bijective. -/
theorem exists_localInverse_of_bijective_fderiv {f : X → E} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    (hb : Bijective (fderiv ℝ f x)) :
    ∃ g : E → X, ContDiffAt ℝ ∞ g (f x) ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      ∀ᶠ y in 𝓝 (f x), f (g y) = y := by
  have : CompleteSpace X := FiniteDimensional.complete ℝ X
  let L : X ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hb).toContinuousLinearEquiv
  have hd : HasFDerivAt f (L : X →L[ℝ] E) x := (hf.differentiableAt (by simp)).hasFDerivAt
  have hs := hf.hasStrictFDerivAt' hd (by simp)
  exact ⟨_, hf.to_localInverse hd (by simp), hs.eventually_left_inverse,
    hs.eventually_right_inverse⟩

/-- **Isotopy extension for pieces.**  Let `e u i`, `i ∈ ι`, be finitely many maps that depend
smoothly on the time `u`, and let their differentials be bijective on compact sets `K i`.  Suppose
that points of these sets with different values at the time `0` have different values at all times,
and that near two points with equal values the equality of two values does not depend on the time.
Then a family of diffeomorphisms carries the pieces along. -/
theorem exists_supportedFamily_of_pieces {e : ℝ → ι → X → E}
    (he : ∀ i, ContDiff ℝ ∞ fun p : ℝ × X => e p.1 i p.2) {K : ι → Set X}
    (hK : ∀ i, IsCompact (K i))
    (hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ x ∈ K i, Bijective (fderiv ℝ (e u i) x))
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ x ∈ K i, ∀ y ∈ K j, e u i x = e u j y →
      e 0 i x = e 0 j y)
    (hloc : ∀ i j, ∀ x ∈ K i, ∀ y ∈ K j, e 0 i x = e 0 j y →
      ∀ᶠ p in 𝓝 (x, y), e 0 i p.1 = e 0 j p.2 → ∀ u, e u i p.1 = e u j p.2)
    {O : Set E} (hO : IsOpen O)
    (hmaps : ∀ i, ∀ x ∈ K i, (∀ u ∈ Icc (0 : ℝ) 1, e u i x ∈ O) ∨
      ∀ᶠ y in 𝓝 x, ∀ u, e u i y = e 0 i y) :
    ∃ Θ : ℝ → E → E, Manifold.IsSupportedFamily O Θ ∧
      ∀ i, ∀ᶠ x in 𝓝ˢ (K i), Θ 1 (e 0 i x) = e 1 i x := by
  classical
  have hu : ∀ u i, ContDiff ℝ ∞ (e u i) := fun u i =>
    (he i).comp (contDiff_const.prodMk contDiff_id)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- neighbourhoods of the compact sets on which the overlaps are kept
  have h1 : ∀ i j, ∀ᶠ p in 𝓝ˢ (K i) ×ˢ 𝓝ˢ (K j),
      e 0 i p.1 = e 0 j p.2 → ∀ u, e u i p.1 = e u j p.2 := fun i j => by
    rw [← (hK i).nhdsSet_prod_eq (hK j)]
    refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
    by_cases h : e 0 i p.1 = e 0 j p.2
    · exact hloc i j p.1 hp.1 p.2 hp.2 h
    · have hc : IsClosed {q : X × X | e 0 i q.1 = e 0 j q.2} :=
        isClosed_eq ((hu 0 i).continuous.comp continuous_fst)
          ((hu 0 j).continuous.comp continuous_snd)
      filter_upwards [hc.isOpen_compl.mem_nhds h] with q hq hq' using (hq hq').elim
  choose pa hpa pb hpb hp using fun i j => eventually_prod_iff.1 (h1 i j)
  have h2 : ∀ i, ∀ᶠ x in 𝓝ˢ (K i),
      (∀ j, pa i j x) ∧ (∀ j, pb j i x) ∧ Bijective (fderiv ℝ (e 0 i) x) := fun i =>
    (eventually_all.2 (hpa i)).and ((eventually_all.2 fun j => hpb j i).and
      (eventually_nhdsSet_iff_forall.2 fun x hx => StatementNotions.Tubes.eventually_bijective_fderiv
        (Eventually.of_forall fun y => (hu 0 i).contDiffAt) (hder 0 h0 i x hx)))
  choose U hUo hKU hU using fun i => eventually_nhdsSet_iff_exists.1 (h2 i)
  have hcomp : ∀ i, ∀ x ∈ U i, ∀ j, ∀ y ∈ U j, e 0 i x = e 0 j y → ∀ u, e u i x = e u j y :=
    fun i x hx j y hy => hp i j ((hU i x hx).1 j) ((hU j y hy).2.1 i)
  -- the motion of the union of the pieces
  let f : ℝ → E → E := fun u y =>
    if h : ∃ i, ∃ x ∈ U i, e 0 i x = y then e u h.choose h.choose_spec.choose else y
  have hf : ∀ u i, ∀ x ∈ U i, f u (e 0 i x) = e u i x := fun u i x hx => by
    have h : ∃ j, ∃ y ∈ U j, e 0 j y = e 0 i x := ⟨i, x, hx, rfl⟩
    simp only [f, dif_pos h]
    exact hcomp _ _ h.choose_spec.choose_spec.1 i x hx h.choose_spec.choose_spec.2 u
  have hloc : ∀ i, ∀ x ∈ U i, ∃ g : E → X, ContDiffAt ℝ ∞ g (e 0 i x) ∧ g (e 0 i x) = x ∧
      ∀ᶠ y in 𝓝 (e 0 i x), e 0 i (g y) = y ∧ g y ∈ U i := fun i x hx => by
    obtain ⟨g, hg, hgx, hgy⟩ :=
      exists_localInverse_of_bijective_fderiv (hu 0 i).contDiffAt (hU i x hx).2.2
    exact ⟨g, hg, hgx.self_of_nhds, hgy.and (hg.continuousAt.eventually
      ((hUo i).mem_nhds (by rwa [hgx.self_of_nhds])))⟩
  let W : Set E := ⋃ i, e 0 i '' U i
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨g, -, -, hg⟩ := hloc i x hx
    filter_upwards [hg] with y hy
    exact mem_iUnion.2 ⟨i, g y, hy.2, hy.1⟩
  have hKW : ⋃ i, e 0 i '' K i ⊆ W := iUnion_mono fun i => image_mono (hKU i)
  have hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := by
    rintro ⟨u, y⟩ ⟨-, hy⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨g, hg, -, hgy⟩ := hloc i x hx
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × E => e p.1 i (g p.2)) (u, e 0 i x) :=
      (he i).contDiffAt.comp (u, e 0 i x)
        (contDiffAt_fst.prodMk (ContDiffAt.comp (u, e 0 i x) hg contDiffAt_snd))
    refine (h3.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [continuous_snd.continuousAt.eventually hgy] with p hp
    show f p.1 p.2 = _
    conv_lhs => rw [← hp.1]
    exact hf p.1 i _ hp.2
  have hfd : ∀ u i, ∀ x ∈ U i, DifferentiableAt ℝ (f u) (e 0 i x) := fun u i x hx => by
    have h3 : ContDiffAt ℝ ∞ (uncurry f) (u, e 0 i x) :=
      hfs.contDiffAt ((isOpen_univ.prod hW).mem_nhds
        ⟨mem_univ _, mem_iUnion.2 ⟨i, mem_image_of_mem _ hx⟩⟩)
    exact (h3.comp (e 0 i x) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (K := ⋃ i, e 0 i '' K i) (W := W) (f := f) (O := O) (V := interior {y | ∀ u, f u y = y})
    (isCompact_iUnion fun i => (hK i).image (hu 0 i).continuous) hW hKW hfs
    (fun y hy => by
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      exact hf 0 i x hx)
    hO isOpen_interior (fun s y hy => interior_subset hy.1 s)
    (fun s hs y hy y' hy' h => by
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨j, x', hx', rfl⟩ := mem_iUnion.1 hy'
      rw [hf s i x (hKU i hx), hf s j x' (hKU j hx')] at h
      exact hinj s hs i j x hx x' hx' h)
    (fun s hs y hy => by
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      have h3 : e s i =ᶠ[𝓝 x] f s ∘ e 0 i := by
        filter_upwards [(hUo i).mem_nhds (hKU i hx)] with z hz using (hf s i z hz).symm
      have h4 := hder s hs i x hx
      rw [h3.fderiv_eq, fderiv_comp x (hfd s i x (hKU i hx))
        ((hu 0 i).differentiable (by simp) x)] at h4
      exact (Bijective.of_comp_iff _ (hder 0 h0 i x hx)).1 h4)
    (fun s hs y hy => by
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
      refine (hmaps i x hx).imp (fun h => ?_) fun h => ?_
      · rw [hf s i x (hKU i hx)]
        exact h s hs
      · obtain ⟨g, hg, hgx, hgy⟩ := hloc i x (hKU i hx)
        refine mem_interior_iff_mem_nhds.2 ?_
        filter_upwards [hgy, hg.continuousAt.eventually (by rwa [hgx])] with y hy hy' u
        rw [← hy.1, hf u i _ hy.2, hy' u])
  refine ⟨Θ, hΘ, fun i => ?_⟩
  have h3 : ∀ᶠ x in 𝓝ˢ (K i), ∀ t, Θ t (e 0 i x) = f (τ t) (e 0 i x) :=
    eventually_nhdsSet_iff_forall.2 fun x hx => (hu 0 i).continuous.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.1 hev _ (mem_iUnion.2 ⟨i, mem_image_of_mem _ hx⟩))
  filter_upwards [h3, (hUo i).mem_nhdsSet.2 (hKU i)] with x hx hxU
  rw [hx, hτ, hf 1 i x hxU]

end FurtherNotions

end
