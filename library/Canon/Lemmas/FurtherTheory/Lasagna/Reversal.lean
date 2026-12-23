/-
Lasagna fillings with the opposite orientation.
-/
import Canon.Lemmas.FiniteGauge.Amplitude
import Canon.Lemmas.FurtherTheory.Lasagna.RelativeClass
import Canon.Lemmas.HomologyOrientation.Positive
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Lasagna.FrameCombination
import Canon.Lemmas.Vassiliev.Cube

/-!
# The reversed filling

If the orientation of the surface of a lasagna filling is reversed, and with it the direction of
all the links, the result is a filling again, and its class is the negative.

## Main definitions

* `Lasagna.OrientedFramedLink.reverse`, `Lasagna.Surface.reverse`, `Lasagna.Filling.reverse`.

## Main results

* `Lasagna.Filling.HasClass.neg`, `Lasagna.Filling.HasRelativeClass.neg`.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module Function Metric Set

noncomputable section

namespace Lasagna

section Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The opposite of a tangent vector. -/
def negVector (v : TangentBundle I M) : TangentBundle I M := ⟨v.proj, -v.2⟩

omit [IsManifold I ∞ M] in
theorem negVector_negVector (v : TangentBundle I M) : negVector (negVector v) = v :=
  congrArg (fun w => (⟨v.proj, w⟩ : TangentBundle I M)) (neg_neg v.2)

/-- The link with all its components reversed and with the same framing field. -/
def OrientedFramedLink.reverse (K : OrientedFramedLink I M) : OrientedFramedLink I M where
  tangents := negVector ⁻¹' K.tangents
  framing := K.framing
  exists_parametrization' := by
    obtain ⟨n, L, ν, hν, hper, hproj, hne, htan, hfr⟩ := K.exists_parametrization'
    have hd : ∀ i t, mfderiv 𝓘(ℝ, ℝ) I (L.reverse i) t (1 : ℝ) =
        -(mfderiv 𝓘(ℝ, ℝ) I (L i) (-t) (1 : ℝ)) := fun i t =>
      Knot.mfderiv_comp_neg_apply_one (((L.contMDiff i).mdifferentiable (by simp)) _)
    have hv : ∀ i t (a : ℝ),
        (⟨L.reverse i t, a • mfderiv 𝓘(ℝ, ℝ) I (L.reverse i) t (1 : ℝ)⟩ : TangentBundle I M) =
          negVector ⟨L i (-t), a • mfderiv 𝓘(ℝ, ℝ) I (L i) (-t) (1 : ℝ)⟩ := fun i t a =>
      congrArg (fun w => (⟨L i (-t), w⟩ : TangentBundle I M))
        ((congrArg (a • ·) (hd i t)).trans (smul_neg a _))
    refine ⟨n, L.reverse, fun i t => ν i (-t), fun i => (hν i).comp contDiff_neg.contMDiff,
      fun i t => ?_, fun i t => hproj i (-t), fun i t c h => hne i (-t) (-c) (h.trans ?_), ?_, ?_⟩
    · show ν i (-(t + 2 * Real.pi)) = ν i (-t)
      rw [neg_add, ← sub_eq_add_neg]
      exact (hper i).sub_eq (-t)
    · exact (hv i t c).trans (congrArg (fun w => (⟨L i (-t), w⟩ : TangentBundle I M))
        (neg_smul c _).symm)
    · rw [htan]
      ext v
      constructor
      · rintro ⟨i, t, a, ha, h⟩
        obtain ⟨s, rfl⟩ : ∃ s, t = -s := ⟨-t, (neg_neg t).symm⟩
        exact ⟨i, s, a, ha, (negVector_negVector v).symm.trans
          ((congrArg negVector h).trans (hv i s a).symm)⟩
      · rintro ⟨i, t, a, ha, rfl⟩
        exact ⟨i, -t, a, ha, (congrArg negVector (hv i t a)).trans (negVector_negVector _)⟩
    · rw [hfr]
      ext v
      exact ⟨fun ⟨i, t, h⟩ => ⟨i, -t, h.trans (congrArg (ν i) (neg_neg t).symm)⟩,
        fun ⟨i, t, h⟩ => ⟨i, -t, h⟩⟩

/-- A link and its reverse have the same points. -/
theorem OrientedFramedLink.carrier_reverse (K : OrientedFramedLink I M) :
    K.reverse.carrier = K.carrier := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨negVector v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨negVector v, show negVector (negVector v) ∈ K.tangents by rwa [negVector_negVector], rfl⟩

/-- The empty link is its own reverse. -/
theorem OrientedFramedLink.reverse_empty [T2Space M] :
    (OrientedFramedLink.empty I M).reverse = OrientedFramedLink.empty I M := rfl

end Link

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]

/-- Exchanging the two vectors of a basis of a tangent plane exchanges the orientations. -/
theorem orientation_eq_neg_iff {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (oS : Manifold.Orientation (𝓡∂ 2) S) (s : S) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)) :
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) ((-oS).toFun s) ↔
      (b.reindex (Equiv.swap 0 1)).orientation =
        _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) := by
  rw [HomologyOrientation.orientation_reindex_swap b zero_ne_one,
    show (-oS).toFun s = -oS.toFun s from rfl, _root_.Orientation.reindex_neg]
  exact neg_eq_iff_eq_neg (G := _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2)).symm

/-- The surface with the opposite orientation and the same framing field. -/
def Surface.reverse (S : Surface I W) : Surface I W where
  carrier := S.carrier
  boundary := S.boundary
  frames := Prod.swap ⁻¹' S.frames
  normal := S.normal
  exists_parametrization' := by
    obtain ⟨T, i1, i2, i3, i4, i5, oT, j, ν, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
      S.exists_parametrization'
    refine ⟨T, i1, i2, i3, i4, i5, -oT, j, ν, h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
    rw [h9]
    ext p
    constructor
    · rintro ⟨s, b, hb, hp⟩
      refine ⟨s, b.reindex (Equiv.swap 0 1), (orientation_eq_neg_iff oT s _).2 ?_, ?_⟩
      · rw [← hb]
        congr 1
        ext k
        simp
      · exact (Prod.swap_swap p).symm.trans ((congrArg Prod.swap hp).trans (by simp))
    · rintro ⟨s, b, hb, rfl⟩
      exact ⟨s, b.reindex (Equiv.swap 0 1), (orientation_eq_neg_iff oT s b).1 hb, by simp⟩

/-- If `(p, -w)` is a positive frame of a surface, then `(p, w)` is one of the reversed surface. -/
theorem Surface.mem_frames_reverse_of_neg (S : Surface I W) {x : W} {p w : TangentSpace I x}
    (h : ((⟨x, p⟩ : TangentBundle I W), (⟨x, -w⟩ : TangentBundle I W)) ∈ S.frames) :
    ((⟨x, p⟩ : TangentBundle I W), (⟨x, w⟩ : TangentBundle I W)) ∈ S.reverse.frames := by
  have h' := S.mem_frames_of_combination h (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num)
  show ((⟨x, w⟩ : TangentBundle I W), (⟨x, p⟩ : TangentBundle I W)) ∈ S.frames
  simpa using h'

variable {o : Manifold.Orientation I W}

/-- If a surface crosses a sphere along a link, then the reversed surface does along the reversed
link. -/
theorem Surface.Crosses.reverse {S : Surface I W} {φ : Ball o} {K : SphereLink}
    (h : S.Crosses φ K) : S.reverse.Crosses φ K.reverse := by
  refine ⟨by rw [K.carrier_reverse]; exact h.1, fun v hv => ?_, h.2.2⟩
  obtain ⟨a, ha, hfr⟩ := h.2.1 _ hv
  refine ⟨a, ha, S.mem_frames_reverse_of_neg ?_⟩
  exact map_neg (mfderiv (𝓡 3) I φ.sphereMap v.proj) v.2 ▸ hfr

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {bd : OrientedFramedLink I W}

/-- The filling with the opposite orientation of its surface and of all its links. -/
def Filling.reverse (F : Filling o bd L) : Filling o bd.reverse fun i => (L i).reverse where
  ball := F.ball
  surface := F.surface.reverse
  disjoint' := F.disjoint'
  inter_image' i := by
    rw [(L i).carrier_reverse]
    exact F.inter_image' i
  crosses' i := (F.crosses' i).reverse
  inter_boundary' := F.inter_boundary'.trans bd.carrier_reverse.symm
  crosses_boundary' v hv := by
    obtain ⟨a, ha, hfr⟩ := F.crosses_boundary' _ hv
    exact ⟨a, ha, F.surface.mem_frames_reverse_of_neg hfr⟩
  framing_boundary' := F.framing_boundary'
  boundary_eq' := by
    simp only [OrientedFramedLink.carrier_reverse]
    exact F.boundary_eq'

end Surface

section Class

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {ι : Type} [Finite ι]
  {L : ι → SphereLink} {bd : OrientedFramedLink I W}

/-- The chains of the reversed filling are the negatives of those of the filling. -/
theorem Filling.ExistsChain.reverse {F : Filling o bd L} {P Q : singularChain W 2 → Prop}
    (h : F.ExistsChain P) (hPQ : ∀ y, P y → Q (-y)) : F.reverse.ExistsChain Q := by
  obtain ⟨S, i1, i2, i3, i4, i5, oS, j, z, c, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨S, i1, i2, i3, i4, i5, -oS, j, -z, -c, h1, h2, h3, fun s b hb => ?_,
    Manifold.IsFundamentalCycle.neg h5, Submodule.neg_mem _ h6, ?_⟩
  · have h := h4 s _ ((orientation_eq_neg_iff oS s b).1 hb)
    rw [Basis.reindex_apply, Basis.reindex_apply, Equiv.symm_swap, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at h
    exact h
  · rw [map_neg, ← neg_add]
    exact hPQ _ h7

/-- **Reversal.**  The reversed filling represents the opposite class. -/
theorem Filling.HasClass.neg {F : Filling o (OrientedFramedLink.empty I W) L}
    {x : (singularHomologyB ℤ 2).obj (TopCat.of W)} (h : F.HasClass x) :
    F.reverse.HasClass (-x) := by
  refine Filling.ExistsChain.reverse h ?_
  rintro y ⟨hy, rfl⟩
  refine ⟨by rw [map_neg, hy, neg_zero], ?_⟩
  rw [complexChain_eq, complexChain_eq, map_neg]
  exact (cycleClass_neg ℤ 2 _ (isCycle_singularChainLinearEquivFinsupp_symm _ hy)).symm

omit [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- The opposite of a relative cycle goes to the opposite class, and to the same one relative to a
bigger set. -/
theorem neg_map_relativeClass {S S' : Set W} (hS : S ⊆ S') {y : singularChain W 2}
    (hy : singularChainBoundary W 2 y ∈ singularChainsIn W S 1) :
    -(relativeHomology.map ℤ (ContinuousMap.id W) (subset_univ S) (subset_univ S')
      (mapsTo_univ _ _) hS 2).hom (relativeClass S y) = relativeClass S' (-y) := by
  have h := relativeHomology.map_cycleClass ℤ (subset_univ S) 2 (ContinuousMap.id W)
    (subset_univ S') (mapsTo_univ _ _) hS
    (((singularChainMap ℤ (toUniv W)).f 2).hom ((singularChainLinearEquivFinsupp ℤ W 2).symm y))
    (isCycle_toRelativeChain hy)
  rw [restrictPair_id, singularChainMap_id] at h
  rw [relativeClass_eq, relativeClass_eq]
  refine (congrArg Neg.neg h).trans ?_
  unfold relChainClass
  rw [map_neg]
  exact (cycleClass_neg ℤ 2 _ (isCycle_toRelativeChain (singularChainsIn_mono hS _ hy))).symm

/-- **Reversal.**  The reversed filling represents the opposite class relative to the reversed
link, which has the same points. -/
theorem Filling.HasRelativeClass.neg {F : Filling o bd L}
    {x : relativeHomology ℤ (univ : Set W) bd.carrier (subset_univ _) 2}
    (h : F.HasRelativeClass x) :
    F.reverse.HasRelativeClass (-(relativeHomology.map ℤ (ContinuousMap.id W) (subset_univ _)
      (subset_univ _) (mapsTo_univ _ _) bd.carrier_reverse.symm.subset 2).hom x) := by
  refine Filling.ExistsChain.reverse h ?_
  rintro y ⟨hy, rfl⟩
  refine ⟨?_, neg_map_relativeClass _ hy⟩
  rw [map_neg, bd.carrier_reverse]
  exact Submodule.neg_mem _ hy

end Class

end Lasagna

end
