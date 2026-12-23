/-
Maps that are regular in barycentric weights are the official nondegenerate maps.
-/
import Canon.Lemmas.Checks.SmoothTriangulation
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.ClosedFace
import Canon.Lemmas.Links2.Proofs.BarycentricWeights.OpenStar
import Canon.Lemmas.Links2.Proofs.SmoothComplex.Mesh
import Canon.Published2.SmoothComplex.Pointwise
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Regular

/-!
# Regular maps of triangulated spaces

On a space with barycentric weights the proofs call a map to `ℝ³` regular at a point when on each
closed tetrahedron at the point it is, near it, a smooth function of the weights whose differential
is injective on the directions of the tetrahedron.  In the triangulated spaces where every simplex
lies in a tetrahedron these are the official nondegenerate maps of class `C^∞`,
`Published2.SmoothComplex.IsNondegenerateAt`: by Seeley's theorem a map that is smooth within a
closed simplex is a smooth function of the weights of all points of the space.

## Main result

* `Published2.Links.BarycentricWeights.isRegularAt_iff`.
-/

open Filter Function Set Topology Manifold3
open Geometry (SimplicialComplex)
open scoped ContDiff Manifold

namespace Published2.Links.BarycentricWeights

open Published2.SmoothComplex

variable {M : Type*} [TopologicalSpace M] {V : Type*} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {W : Weights M V} {K : SimplicialComplex ℝ E} {e : V → E} {f : K.space → M}

/-- The barycentric coordinates of a simplex extend to a linear map of the space and a number. -/
private theorem exists_leftInverse (h : IsCoordinates W K e f) {t : Finset V} (ht : t ∈ W.faces) :
    ∃ R : E × ℝ →L[ℝ] (t → ℝ), ∀ c : t → ℝ, R (∑ u, c u • e u, ∑ u, c u) = c := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset E, (T : Set E) = e '' t := ⟨t.image e, by simp⟩
  have hi : InjOn e t := h.injOn.mono fun v hv =>
    W.mono t ht _ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  let φ : t ↪ T := ⟨fun u => ⟨e u, Finset.mem_coe.1 (hT ▸ mem_image_of_mem e u.2)⟩, fun u v huv =>
    Subtype.ext (hi u.2 v.2 (congrArg Subtype.val huv))⟩
  have hind : AffineIndependent ℝ fun u : t => e u :=
    (K.indep ((h.mem_faces_iff T).2 ⟨t, ht, hT⟩)).comp_embedding φ
  let Λ : (t → ℝ) →ₗ[ℝ] E × ℝ := Fintype.linearCombination ℝ fun u => (e u, (1 : ℝ))
  have hΛ' : ∀ c, Λ c = (∑ u, c u • e u, ∑ u, c u) := fun c => by
    rw [Fintype.linearCombination_apply]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  have hΛ : Function.Injective Λ := (injective_iff_map_eq_zero Λ).2 fun c hc => funext fun u => by
    rw [hΛ'] at hc
    exact affineIndependent_iff.1 hind Finset.univ c (congrArg Prod.snd hc) (congrArg Prod.fst hc) u
      (Finset.mem_univ u)
  let Λ' := LinearEquiv.ofInjective Λ hΛ
  obtain ⟨R, hR⟩ := ContinuousLinearMap.exist_extension_of_finiteDimensional_range
    (LinearMap.toContinuousLinearMap (Λ'.symm : LinearMap.range Λ →ₗ[ℝ] t → ℝ))
  refine ⟨R, fun c => ?_⟩
  rw [← hΛ']
  exact (DFunLike.congr_fun hR (Λ' c)).symm.trans (Λ'.symm_apply_apply c)

/-- The condition of nondegeneracy at a point for one closed simplex. -/
private def IsNondegenerateIn (F : E → EuclideanSpace ℝ (Fin 3)) (T : Finset E) (x : E) : Prop :=
  (∃ U ∈ 𝓝 x, ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ F (convexHull ℝ (T : Set E) ∩ U)) ∧
    ∀ L, HasMFDerivWithinAt 𝓘(ℝ, E) (𝓡 3) F (convexHull ℝ (T : Set E)) x L →
      ∀ v ∈ vectorSpan ℝ (T : Set E), L v = 0 → v = 0

/-- The condition for a simplex implies that for its faces. -/
private theorem IsNondegenerateIn.mono {F : E → EuclideanSpace ℝ (Fin 3)} {S T : Finset E} {x : E}
    (h : IsNondegenerateIn F T x) (hST : S ⊆ T) (hx : x ∈ convexHull ℝ (S : Set E)) :
    IsNondegenerateIn F S x := by
  have hST' : convexHull ℝ (S : Set E) ⊆ convexHull ℝ (T : Set E) :=
    convexHull_mono (Finset.coe_subset.2 hST)
  obtain ⟨⟨U, hU, hF⟩, hinj⟩ := h
  refine ⟨⟨U, hU, hF.mono (inter_subset_inter_left U hST')⟩, fun L hL v hv h0 => ?_⟩
  have hd : MDifferentiableWithinAt 𝓘(ℝ, E) (𝓡 3) F (convexHull ℝ (T : Set E)) x :=
    ((hF x ⟨hST' hx, mem_of_mem_nhds hU⟩).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hU))
  refine hinj _ hd.hasMFDerivWithinAt v (vectorSpan_mono ℝ (Finset.coe_subset.2 hST) hv) ?_
  exact (SmoothComplex.mfderiv_eq_of_mem_vectorSpan hx (hd.hasMFDerivWithinAt.mono hST') hL
    hv).trans h0

/-- The condition of the proofs for a simplex is the official one. -/
private theorem isNondegenerateIn_iff (h : IsCoordinates W K e f) {g : M → EuclideanSpace ℝ (Fin 3)}
    {F : E → EuclideanSpace ℝ (Fin 3)} (hF : ∀ x : K.space, F x = g (f x)) {t : Finset V}
    (ht : t ∈ W.faces) {T : Finset E} (hT : (T : Set E) = e '' t) {x : K.space}
    (hx : W.carrier (f x) ⊆ t) :
    (∃ G : (t → ℝ) → EuclideanSpace ℝ (Fin 3), (∀ᶠ c in 𝓝 (W.wt t (f x)), ContDiffAt ℝ ∞ G c) ∧
      (∀ d : t → ℝ, ∑ u, d u = 0 → fderiv ℝ G (W.wt t (f x)) d = 0 → d = 0) ∧
      ∀ᶠ q in 𝓝[W.closedFace t] f x, g q = G (W.wt t q)) ↔ IsNondegenerateIn F T x := by
  classical
  obtain ⟨R, hR⟩ := exists_leftInverse h ht
  set S := convexHull ℝ (T : Set E) with hS
  set b := W.wt t (f x) with hb
  -- the points with given weights and the weights of a point
  let σ : (t → ℝ) →L[ℝ] E := ∑ u : t, (ContinuousLinearMap.proj u).smulRight (e u)
  have hσ : ∀ c, σ c = ∑ u, c u • e u := fun c => by simp [σ]
  let γ : E → t → ℝ := fun y => R (y, 1)
  have hγ : ContDiff ℝ ∞ γ := R.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hTK : T ∈ K.faces := (h.mem_faces_iff T).2 ⟨t, ht, hT⟩
  have hSK : S ⊆ K.space := K.convexHull_subset_space hTK
  have hmem : ∀ y : K.space, f y ∈ W.closedFace t ↔ (y : E) ∈ S := fun y => by
    rw [closedFace_eq_image h ht, h.injective.mem_set_image, mem_ofPred_eq, hS, hT]
  have hval : ∀ y : K.space, f y ∈ W.closedFace t → σ (W.wt t (f y)) = y := fun y hy => by
    rw [← h.sum_eq y, hσ, Finset.sum_subset hy fun v _ hv => by
      rw [Weights.weight_eq_zero hv, zero_smul]]
    exact Finset.sum_coe_sort t fun v => W.weight v (f y) • e v
  have hγσ : ∀ c : t → ℝ, ∑ u, c u = 1 → γ (σ c) = c := fun c hc => by
    have := hR c
    rwa [← hσ, hc] at this
  have hwt : ∀ y : K.space, f y ∈ W.closedFace t → γ y = W.wt t (f y) := fun y hy => by
    rw [← hγσ _ (Weights.sum_wt hy), hval y hy]
  have hxS : (x : E) ∈ S := (hmem x).1 hx
  have hγx : γ x = b := hwt x hx
  -- functions of the weights near the point, on the simplex of the space and of the complex
  have hgerm (G : (t → ℝ) → EuclideanSpace ℝ (Fin 3)) :
      (∀ᶠ q in 𝓝[W.closedFace t] f x, g q = G (W.wt t q)) ↔
        ∀ᶠ y in 𝓝[S] (x : E), F y = G (γ y) := by
    constructor
    · intro hG
      let f' : E → M := fun y => if hy : y ∈ K.space then f ⟨y, hy⟩ else f x
      have hf' : ∀ y (hy : y ∈ K.space), f' y = f ⟨y, hy⟩ := fun y hy => dif_pos hy
      have hlim : Tendsto f' (𝓝[S] (x : E)) (𝓝[W.closedFace t] f x) := by
        refine Weights.tendsto_of_wt ht hx (eventually_nhdsWithin_of_forall fun y hy => ?_)
          ((hγx ▸ (hγ.continuous.tendsto (x : E)).mono_left nhdsWithin_le_nhds).congr'
            (eventually_nhdsWithin_of_forall fun y hy => ?_))
        · exact hf' y (hSK hy) ▸ (hmem _).2 hy
        · exact (hwt ⟨y, hSK hy⟩ ((hmem _).2 hy)).trans
            (congrArg (W.wt t) (hf' y (hSK hy)).symm)
      filter_upwards [hlim.eventually hG, self_mem_nhdsWithin] with y hy hyS
      rw [hf' y (hSK hyS), ← hwt ⟨y, hSK hyS⟩ ((hmem _).2 hyS)] at hy
      exact (hF ⟨y, hSK hyS⟩).trans hy
    · intro hG
      have hlim : Tendsto (fun q => σ (W.wt t q)) (𝓝[W.closedFace t] f x) (𝓝[S] (x : E)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun q hq => ?_⟩
        · exact hval x hx ▸ ((σ.continuous.comp (Weights.continuous_wt t)).tendsto (f x)).mono_left
            nhdsWithin_le_nhds
        · obtain ⟨y, rfl⟩ := h.surjective q
          exact (hval y hq).symm ▸ (hmem y).1 hq
      filter_upwards [hlim.eventually hG, self_mem_nhdsWithin] with q hq hqt
      obtain ⟨y, rfl⟩ := h.surjective q
      rwa [hγσ _ (Weights.sum_wt hqt), hval y hqt, hF] at hq
  -- the differentials in the weights and in the space
  have hspan : ∀ v, v ∈ vectorSpan ℝ (T : Set E) ↔ ∃ d : t → ℝ, ∑ u, d u = 0 ∧ σ d = v := by
    intro v
    rw [hT, image_eq_range]
    constructor
    · intro hv
      obtain ⟨s, w, hw, rfl⟩ := (mem_vectorSpan_iff_eq_weightedVSub ℝ).1 hv
      have hw' := (Finset.sum_indicator_subset w s.subset_univ).trans hw
      refine ⟨_, hw', ?_⟩
      rw [hσ, Finset.weightedVSub_indicator_subset _ _ s.subset_univ,
        Finset.univ.weightedVSub_eq_linear_combination hw']
      rfl
    · rintro ⟨d, hd, rfl⟩
      rw [hσ, ← Finset.univ.weightedVSub_eq_linear_combination hd]
      exact weightedVSub_mem_vectorSpan hd _
  have hRσ : ∀ d : t → ℝ, ∑ u, d u = 0 → R (σ d, 0) = d := fun d hd => by
    have := hR d
    rwa [← hσ, hd] at this
  have hderiv (G : (t → ℝ) → EuclideanSpace ℝ (Fin 3)) (hG : DifferentiableAt ℝ G b)
      (hFG : ∀ᶠ y in 𝓝[S] (x : E), F y = G (γ y)) :
      (∀ d : t → ℝ, ∑ u, d u = 0 → fderiv ℝ G b d = 0 → d = 0) ↔
        ∀ L, HasMFDerivWithinAt 𝓘(ℝ, E) (𝓡 3) F S x L → ∀ v ∈ vectorSpan ℝ (T : Set E),
          L v = 0 → v = 0 := by
    let D : E →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (fderiv ℝ G b).comp (R.comp (ContinuousLinearMap.inl ℝ E ℝ))
    have hD : HasMFDerivWithinAt 𝓘(ℝ, E) (𝓡 3) F S x D := by
      have h1 : HasFDerivAt γ (R.comp (ContinuousLinearMap.inl ℝ E ℝ)) x :=
        R.hasFDerivAt.comp (x : E) ((hasFDerivAt_id (x : E)).prodMk (hasFDerivAt_const (1 : ℝ) _))
      have h2 : HasFDerivAt (G ∘ γ) D x := HasFDerivAt.comp (x : E) (by
        rw [hγx]
        exact hG.hasFDerivAt) h1
      exact (h2.hasFDerivWithinAt.congr_of_eventuallyEq hFG
        (hFG.self_of_nhdsWithin hxS)).hasMFDerivWithinAt
    constructor
    · intro hinj L hL v hv h0
      obtain ⟨d, hd, rfl⟩ := (hspan v).1 hv
      rw [hinj d hd, map_zero]
      refine Eq.trans (congrArg (fderiv ℝ G b) (hRσ d hd).symm) ?_
      exact (SmoothComplex.mfderiv_eq_of_mem_vectorSpan hxS hD hL hv).trans h0
    · intro hL d hd h0
      have h1 := hL D hD (σ d) ((hspan _).2 ⟨d, hd, rfl⟩)
        ((congrArg (fderiv ℝ G b) (hRσ d hd)).trans h0)
      rw [← hRσ d hd, h1]
      exact map_zero R
  constructor
  · rintro ⟨G, hG, hinj, hgG⟩
    rw [hgerm] at hgG
    refine ⟨⟨{y | (y ∈ S → F y = G (γ y)) ∧ ContDiffAt ℝ ∞ G (γ y)},
      (eventually_nhdsWithin_iff.1 hgG).and (hγ.continuous.continuousAt.eventually
        (hγx.symm ▸ hG)), ?_⟩, (hderiv G (hG.self_of_nhds.differentiableAt (by simp)) hgG).1 hinj⟩
    refine contMDiffOn_iff_contDiffOn.2 fun y hy => ?_
    exact ((hy.2.2.comp y hγ.contDiffAt).contDiffWithinAt).congr (fun z hz => hz.2.1 hz.1)
      (hy.2.1 hy.1)
  · rintro ⟨⟨U, hU, hFU⟩, hL⟩
    let ε : t ≃ Fin t.card := t.equivFin
    let ρ : (Fin t.card → ℝ) →L[ℝ] (t → ℝ) := .pi fun u => .proj (ε u)
    let ρ' : (t → ℝ) →L[ℝ] (Fin t.card → ℝ) := .pi fun i => .proj (ε.symm i)
    have hρ : ∀ c, ρ (ρ' c) = c := fun c => funext fun u => congrArg c (ε.symm_apply_apply u)
    have hs : AbstractSimplicialComplex.closedFace Finset.univ = stdSimplex ℝ (Fin t.card) := by
      simp [AbstractSimplicialComplex.closedFace]
    have hρs : ∀ y : K.space, (y : E) ∈ S → ρ' (γ y) ∈ stdSimplex ℝ (Fin t.card) := by
      intro y hy
      rw [hwt y ((hmem y).2 hy)]
      exact ⟨fun i => W.weight_nonneg _ _,
        (Equiv.sum_comp ε.symm (W.wt t (f y))).trans (Weights.sum_wt ((hmem y).2 hy))⟩
    have hσS : ∀ c ∈ stdSimplex ℝ (Fin t.card), σ (ρ c) ∈ S := fun c hc => by
      rw [hσ, hS, hT]
      exact (convex_convexHull ℝ _).sum_mem (fun u _ => hc.1 (ε u))
        ((Equiv.sum_comp ε c).trans hc.2) fun u _ => subset_convexHull ℝ _ (mem_image_of_mem e u.2)
    have hσγ : ∀ y ∈ S, σ (ρ (ρ' (γ y))) = y := fun y hy => by
      rw [hρ, hwt ⟨y, hSK hy⟩ ((hmem _).2 hy), hval _ ((hmem _).2 hy)]
    obtain ⟨k, hk, hkF⟩ := Checks.exists_contDiff_extension_closedFace (hs ▸ hρs x hxS)
      (U := (σ.comp ρ) ⁻¹' U) (G := F ∘ σ.comp ρ)
      ((σ.comp ρ).continuous.continuousAt.preimage_mem_nhds ((hσγ x hxS).symm ▸ hU))
      ((contMDiffOn_iff_contDiffOn.1 hFU).comp (σ.comp ρ).contDiff.contDiffOn fun c hc =>
        ⟨hσS c (hs ▸ hc.1), hc.2⟩)
    have hkF' : ∀ᶠ y in 𝓝[S] (x : E), F y = (k ∘ ρ') (γ y) := by
      filter_upwards [((ρ'.continuous.comp hγ.continuous).continuousAt.eventually hkF).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyS
      exact ((hy (hs ▸ hρs ⟨y, hSK hyS⟩ hyS)).trans (congrArg F (hσγ y hyS))).symm
    have hk' : ContDiff ℝ ∞ (k ∘ ρ') := hk.comp ρ'.contDiff
    exact ⟨k ∘ ρ', .of_forall fun c => hk'.contDiffAt,
      (hderiv _ (hk'.differentiable (by simp) b) hkF').2 hL, (hgerm _).2 hkF'⟩

/-- **Regular maps are nondegenerate maps.**  Let the weights `W` be the barycentric coordinates of
a complex, and let every simplex at the point `x` lie in a tetrahedron, as in a triangulated
3-manifold.  A map to space is regular at `x` in the sense of the proofs if and only if it is, as a
map of the complex, nondegenerate of class `C^∞` at `x`. -/
theorem isRegularAt_iff (h : IsCoordinates W K e f) {g : M → EuclideanSpace ℝ (Fin 3)}
    {F : E → EuclideanSpace ℝ (Fin 3)} (hF : ∀ x : K.space, F x = g (f x)) {x : K.space}
    (hx : ∀ s ∈ W.faces, W.carrier (f x) ⊆ s → ∃ t ∈ W.faces, s ⊆ t ∧ t.card = 4) :
    W.IsRegularAt g (f x) ↔ IsNondegenerateAt (𝓡 3) ∞ K F x := by
  classical
  have hmem : ∀ s ∈ W.faces, W.carrier (f x) ⊆ s ↔ (x : E) ∈ convexHull ℝ (e '' (s : Set V)) :=
    fun s hs => by
      rw [← Weights.mem_closedFace, closedFace_eq_image h hs, h.injective.mem_set_image,
        mem_ofPred_eq]
  constructor
  · refine fun hg => ⟨by simp, fun S hS hxS => ?_⟩
    obtain ⟨s, hs, hSs⟩ := (h.mem_faces_iff S).1 hS
    have hxs := (hmem s hs).2 (hSs ▸ hxS)
    obtain ⟨t, ht, hst, hcard⟩ := hx s hs hxs
    exact ((isNondegenerateIn_iff h hF ht (T := t.image e) (by simp) (hxs.trans hst)).1
      (hg t ht hcard (hxs.trans hst))).mono (Finset.coe_subset.1 (by
        rw [hSs, Finset.coe_image]
        exact image_mono (Finset.coe_subset.2 hst))) hxS
  · refine fun hg t ht _ hxt => (isNondegenerateIn_iff h hF ht (T := t.image e) (by simp) hxt).2 ?_
    exact hg.2 _ ((h.mem_faces_iff _).2 ⟨t, ht, by simp⟩) (by simpa using (hmem t ht).1 hxt)

end Published2.Links.BarycentricWeights
