import Canon.Other.Proofs.Floer.Heegaard.Diagram
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.ReplaceCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler

/-!
# One more circle of a disc system

A smooth circle of the boundary of a handlebody may be added to circles that bound a disc system:
the system leaves balls, and a circle on the boundary of one of them bounds a disc in it.
-/

noncomputable section

open Set Function Metric Topology Canon Canon.Floer.Heegaard
open scoped Manifold ContDiff

namespace Published3.Links.HeegaardDiscs

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A smooth circle of an oriented surface off a closed set is the middle of a band off this set. -/
theorem exists_band {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] (o : ManifoldOrientation (𝓡 2) S) {f : Circle → S}
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f) {K : Set S} (hK : IsClosed K)
    (hfK : Disjoint (range f) K) :
    ∃ b : Circle × ℝ → S, IsOpenEmbedding b ∧ (∀ z, b (z, 0) = f z) ∧ Disjoint (range b) K := by
  obtain ⟨e, he, hcore, heK⟩ := (SimpleClosedCurve.ofCircle f hf).exists_band_subset o
    hK.isOpen_compl (by
      rw [SimpleClosedCurve.range_ofCircle]
      exact subset_compl_iff_disjoint_right.2 hfK)
  obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
  have hz : ∀ z : Circle, ∃ x : ℝ, Circle.exp (2 * Real.pi * x) = z := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * Real.pi), by field_simp⟩
  refine ⟨b, hb, fun z => ?_, disjoint_left.2 ?_⟩
  · obtain ⟨x, rfl⟩ := hz z
    rw [hbe, hcore, SimpleClosedCurve.ofCircle_apply]
  · rintro _ ⟨⟨z, t⟩, rfl⟩
    obtain ⟨x, rfl⟩ := hz z
    exact hbe x t ▸ heK (mem_range_self _)

/-- The point of the circle group of a unit vector of the plane. -/
def toCircle (u : E2) : Circle :=
  if hu : ‖u‖ = 1 then ⟨Complex.orthonormalBasisOneI.repr.symm u,
    mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ u).trans hu)⟩
  else 1

theorem coe_toCircle {u : E2} (hu : u ∈ sphere (0 : E2) 1) :
    (toCircle u : ℂ) = Complex.orthonormalBasisOneI.repr.symm u :=
  congrArg Subtype.val (dif_pos (mem_sphere_zero_iff_norm.1 hu))

theorem continuousOn_toCircle : ContinuousOn toCircle (sphere 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (show IsEmbedding fun z : Circle => (z : ℂ) from IsEmbedding.subtypeVal).continuous_iff.2
    ((Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).congr
      fun u => (coe_toCircle u.2).symm)

theorem injOn_toCircle : InjOn toCircle (sphere 0 1) := fun _ hu _ hv h =>
  Complex.orthonormalBasisOneI.repr.symm.injective
    ((coe_toCircle hu).symm.trans ((congrArg Subtype.val h).trans (coe_toCircle hv)))

theorem image_toCircle : toCircle '' sphere 0 1 = univ := by
  refine eq_univ_of_forall fun z => ⟨Complex.orthonormalBasisOneI.repr (z : ℂ), ?_, ?_⟩
  · exact mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans z.norm_coe)
  · refine Subtype.ext ((coe_toCircle ?_).trans ?_)
    · exact mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans z.norm_coe)
    · exact LinearIsometryEquiv.symm_apply_apply _ _

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **One more circle.**  A smooth circle of the surface may be added to circles that bound a disc
system. -/
theorem boundsDiscSystem_cons {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace E2 S]
    [IsManifold (𝓡 2) ∞ S] (o : ManifoldOrientation (𝓡 2) S) {V F : Set M} {ι : S → M}
    (hι : IsEmbedding ι) (hr : range ι = F) (hVm : IsTopologicalManifoldWithBoundary 3 V)
    (hVc : IsCompact V) (hVb : Subtype.val '' manifoldBoundary 3 V = F) {m : ℕ}
    {c : Fin m → Set S} (hV : BoundsDiscSystem V F fun i => ι '' c i) (hc : ∀ i, IsClosed (c i))
    {f : Circle → S} (hf : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f)
    (hd : ∀ i, Disjoint (range f) (c i)) :
    BoundsDiscSystem V F fun i => ι '' (Fin.cons (range f) c : Fin (m + 1) → Set S) i := by
  obtain ⟨b, hb, hbf, hbK⟩ := exists_band o hf (isClosed_iUnion_of_finite hc)
    (disjoint_iUnion_right.2 hd)
  obtain ⟨e, he, hdisj, hball⟩ := hV
  have h : SlabsInBody e V F :=
    ⟨hVm, hVc, hVb, fun i => (he i).1, fun i => (he i).2.1, fun i => (he i).2.2.1, hdisj⟩
  let a : E2 × ℝ → M := fun q => ι (b (toCircle q.1, q.2))
  have ha : ContinuousOn a (sphere (0 : E2) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (hι.continuous.comp hb.continuous).comp_continuousOn
      ((continuousOn_toCircle.comp continuousOn_fst fun q hq => hq.1).prodMk continuousOn_snd)
  obtain ⟨e', h', hball', hrim, hthin⟩ := h.exists_thin hball (fun i => (he i).2.2.2)
    (((isCompact_sphere _ _).prod isCompact_Icc).image_of_continuousOn ha) fun i =>
      disjoint_left.2 <| by
        rintro _ ⟨q, -, rfl⟩ ⟨x, hx, hxq⟩
        exact disjoint_left.1 hbK (mem_range_self _) (mem_iUnion_of_mem i (hι.injective hxq ▸ hx))
  obtain ⟨s, hs, hsa, hsball⟩ := h'.exists_insert hball' ha
    (fun q hq q' hq' hqq => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hb.injective (hι.injective hqq))
      exact Prod.ext (injOn_toCircle hq.1 hq'.1 h1) h2)
    (fun q _ => hr ▸ mem_range_self _) fun q hq l w hw hqw => hthin l w hw ⟨q, hq, hqw⟩
  refine ⟨_, fun i => ⟨hs.isEmbedding i, hs.range_subset i, hs.mem_iff i, ?_⟩, hs.disjoint, hsball⟩
  cases i using Fin.cases with
  | zero =>
    refine (image_middleRim_eq hsa).trans ?_
    show _ = ι '' range f
    rw [← image_univ, ← image_toCircle, image_image, image_image]
    exact image_congr fun u _ => congrArg ι (hbf _)
  | succ i => simpa using hrim i

end Published3.Links.HeegaardDiscs
