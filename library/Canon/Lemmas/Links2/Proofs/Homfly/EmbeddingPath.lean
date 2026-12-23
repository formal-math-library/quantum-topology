/-
Paths of embeddings of thickened surfaces as isotopies of embeddings.
-/
import Canon.Lemmas.Homfly.EmbeddingPath
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Published.Geometry.EmbeddingIsotopy

/-!
# Paths of embeddings of thickened surfaces are isotopies of embeddings

`Homfly.IsEmbeddingPath F F' H` says that the maps `H i u` of three-space embed, at each time `u` of
the unit interval, several copies of the part over the interior of `F` into the part over the
interior of `F'`.  The official notion is that of an isotopy of embeddings of a manifold in another.

## Main definitions

* `Published2.Links.Homfly.overInterior F`: the part of three-space over the interior of `F`, as an
  open manifold.

## Main results

* `Published2.Links.Homfly.isEmbeddingPath_iff`: a path is a family of official isotopies that is
  smooth for all real times and whose maps preserve the orientation, have disjoint images and run
  over `F'`.
* `Published2.Links.Homfly.exists_isEmbeddingPath`: the smoothness for all times is no restriction:
  every such family of official isotopies is a path in another time.
-/

noncomputable section

namespace Published2.Links.Homfly

open Set Function Manifold TopologicalSpace _root_.Homfly
open scoped ContDiff Topology

/-- An injective smooth map of an open part of three-space whose differentials are injective is a
smooth embedding. -/
theorem isSmoothEmbedding_of_injOn {U : Opens (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hf : ContDiffOn ℝ ∞ f U)
    (hd : ∀ p ∈ U, Injective (fderiv ℝ f p)) (hi : InjOn f U) :
    IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ fun x : U => f x := by
  have hf' : ∀ x : U, ContDiffAt ℝ ∞ f x := fun x => hf.contDiffAt (U.2.mem_nhds x.2)
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : U => f x := fun x =>
    contMDiffAt_subtype_iff.2 (hf' x).contMDiffAt
  refine ⟨isImmersion_of_injective_mfderiv (by simp) hs fun x => ?_,
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hs.continuous
      (fun x y h => Subtype.ext (hi x.2 y.2 h)) (isOpenMap_iff_nhds_le.2 fun x => ?_)).isEmbedding⟩
  · have h := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓡 3) (f := (Subtype.val : U → _))
      (g := f) x ((hf' x).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    show Injective (mfderiv (𝓡 3) (𝓡 3) (f ∘ (Subtype.val : U → _)) x)
    rw [h, mfderiv_eq_fderiv]
    exact (hd x x.2).comp
      ((IsSmoothEmbedding.of_opens (n := ∞) U).isImmersion.injective_mfderiv (by simp) x)
  · have h := (hf' x).hasStrictFDerivAt (by simp)
    have hr : (fderiv ℝ f x).range = ⊤ := LinearMap.range_eq_top.2
      (LinearMap.surjective_of_injective (f := (fderiv ℝ f x).toLinearMap) (hd x x.2))
    rw [← h.map_nhds_eq_of_surj hr, ← U.2.isOpenEmbedding_subtypeVal.map_nhds_eq x, Filter.map_map]
    rfl

/-- The part of three-space over the interior of a set of the plane, as an open manifold. -/
def overInterior (F : Set ℂ) : Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨thickening F, isOpen_thickening F⟩

variable {F F' : Set ℂ} {k : ℕ}

/-- **Paths of embeddings are isotopies of embeddings.**  Maps `H i u` of three-space form a path of
embeddings of `k` copies of the part over `F` exactly when they are smooth for all real times `u`,
each `H i` is an isotopy of embeddings of this part, and at the times of the unit interval the maps
preserve the orientation, have disjoint images and run over the interior of `F'`. -/
theorem isEmbeddingPath_iff
    {H : Fin k → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} :
    IsEmbeddingPath F F' H ↔
      (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => H i p.1 p.2)
        (univ ×ˢ thickening F)) ∧
      (∀ i, Published.Geometry.IsEmbeddingIsotopy (𝓡 3) (𝓡 3)
        fun p : overInterior F × unitInterval => H i p.2 p.1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        (∀ i, ∀ p ∈ thickening F, (Manifold.Orientation.euclidean 3).PreservesAt
          (Manifold.Orientation.euclidean 3) (H i u) p) ∧
        (Pairwise fun i j => Disjoint (H i u '' thickening F) (H j u '' thickening F)) ∧
        ∀ i, MapsTo (H i u) (thickening F) (thickening F') := by
  constructor
  · intro h
    refine ⟨h.smooth, fun i => ⟨?_, fun t => ?_⟩, fun u hu => ⟨fun i => ?_, fun i j hij => ?_, ?_⟩⟩
    · have hg : ContMDiff ((𝓡 3).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ∞
          fun p : overInterior F × unitInterval => ((p.2 : ℝ), (p.1 : EuclideanSpace ℝ (Fin 3))) :=
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk_space
          (contMDiff_subtype_val.comp contMDiff_fst)
      exact fun p => ((h.smooth i).contDiffAt
        (x := ((p.2 : ℝ), (p.1 : EuclideanSpace ℝ (Fin 3))))
        ((isOpen_univ.prod (isOpen_thickening F)).mem_nhds ⟨mem_univ _, p.1.2⟩)).contMDiffAt.comp p
          (hg p)
    · have ht := h.isEmbeddingFamily t t.2
      refine isSmoothEmbedding_of_injOn (ht.contDiffOn i) (fun p hp => ?_)
        fun p hp q hq e => (ht.eq_imp i i p hp q hq e).2
      obtain ⟨A, hA, -⟩ := ht.preservesAt i p hp
      have hA' : ∀ v, A v = fderiv ℝ (H i t) p v := fun v =>
        (hA v).trans (DFunLike.congr_fun mfderiv_eq_fderiv v)
      exact fun v w e => A.injective ((hA' v).trans (e.trans (hA' w).symm))
    · exact (h.isEmbeddingFamily u hu).preservesAt i
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      exact hij ((h.isEmbeddingFamily u hu).eq_imp i j p hp q hq e.symm).1
    · exact (h.isEmbeddingFamily u hu).mapsTo
  · rintro ⟨hs, hi, h⟩
    refine ⟨hs, fun u hu => ⟨fun i => ?_, (h u hu).1, fun i j p hp q hq e => ?_, (h u hu).2.2⟩⟩
    · exact (hs i).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨mem_univ _, hp⟩
    · have hij : i = j := by
        by_contra hij
        exact Set.disjoint_left.1 ((h u hu).2.1 hij) ⟨p, hp, rfl⟩ ⟨q, hq, e.symm⟩
      subst hij
      exact ⟨rfl, congrArg Subtype.val (((hi i).isSmoothEmbedding ⟨u, hu⟩).isEmbedding.injective
        (a₁ := (⟨p, hp⟩ : overInterior F)) (a₂ := ⟨q, hq⟩) e)⟩

/-- **Every family of isotopies of embeddings is a path of embeddings in another time.**  For
official isotopies `G i` of embeddings of the part over `F` that preserve the orientation, have
disjoint images at each time and run over the interior of `F'`, there is a path whose maps at the
time `u` are those of the isotopies at a time `τ u`, with `τ 0 = 0` and `τ 1 = 1`. -/
theorem exists_isEmbeddingPath
    {G : Fin k → overInterior F × unitInterval → EuclideanSpace ℝ (Fin 3)}
    (hG : ∀ i, Published.Geometry.IsEmbeddingIsotopy (𝓡 3) (𝓡 3) (G i))
    (ho : ∀ i t, ((Manifold.Orientation.euclidean 3).restrictOpens (overInterior F)).Preserves
      (Manifold.Orientation.euclidean 3) fun p => G i (p, t))
    (hd : ∀ t, Pairwise fun i j => ∀ p q, G i (p, t) ≠ G j (q, t))
    (hm : ∀ i p, G i p ∈ overInterior F') :
    ∃ (τ : ℝ → unitInterval) (H : Fin k → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      τ 0 = 0 ∧ τ 1 = 1 ∧ IsEmbeddingPath F F' H ∧
        ∀ i u (p : overInterior F), H i u p = G i (p, τ u) := by
  classical
  let τ : ℝ → unitInterval := fun u => projIcc 0 1 zero_le_one (Real.smoothTransition u)
  have hτ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ τ := contMDiffOn_projIcc.comp_contMDiff
    Real.smoothTransition.contDiff.contMDiff fun u =>
      ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let H : Fin k → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun i u p =>
    if h : p ∈ overInterior F then G i (⟨p, h⟩, τ u) else 0
  have hH : ∀ i u (p : overInterior F), H i u p = G i (p, τ u) := fun i u p => dif_pos p.2
  refine ⟨τ, H, by simp [τ], by simp [τ], ⟨fun i => ?_, fun u _ => ⟨fun i => ?_, fun i p hp => ?_,
    fun i j p hp q hq e => ?_, fun i p hp => (hH i u ⟨p, hp⟩).symm ▸ hm i _⟩⟩, hH⟩
  · let W : Opens (ℝ × EuclideanSpace ℝ (Fin 3)) :=
      ⟨univ ×ˢ thickening F, isOpen_univ.prod (isOpen_thickening F)⟩
    let e : W → overInterior F × unitInterval := fun q => (⟨q.1.2, q.2.2⟩, τ q.1.1)
    have he : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) ((𝓡 3).prod (𝓡∂ 1)) ∞ e :=
      (contMDiff_opens_iff.2 (contDiff_snd.contMDiff.comp contMDiff_subtype_val)).prodMk
        (hτ.comp (contDiff_fst.contMDiff.comp contMDiff_subtype_val))
    exact fun q hq => (contMDiffAt_of_eq_on_opens ((hG i).contMDiff.comp he)
      (fun y => hH i y.1.1 ⟨y.1.2, y.2.2⟩) (⟨q, hq⟩ : W)).contDiffAt.contDiffWithinAt
  · exact fun p hp => (contMDiffAt_of_eq_on_opens ((hG i).isSmoothEmbedding (τ u)).contMDiff
      (hH i u) ⟨p, hp⟩).contDiffAt.contDiffWithinAt
  · exact Orientation.preservesAt_of_eq_on_opens
      ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _) (ho i (τ u))
      (((hG i).isSmoothEmbedding (τ u)).contMDiff.of_le (by simp)) (hH i u) ⟨p, hp⟩
  · have e' := (hH i u ⟨p, hp⟩).symm.trans (e.trans (hH j u ⟨q, hq⟩))
    obtain rfl : i = j := by
      by_contra hij
      exact hd (τ u) hij _ _ e'
    exact ⟨rfl, congrArg Subtype.val (((hG i).isSmoothEmbedding (τ u)).isEmbedding.injective e')⟩

end Published2.Links.Homfly
