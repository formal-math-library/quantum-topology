/-
Cylinders and ends of Riemannian orbifolds as products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Products
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Global

/-!
# Cylinders and ends as products

The cylinder over a closed orbifold is a product in the sense of
`FurtherProofs.Orbifold.MetricFrame.IsProduct`, and so are its images under identifications and
the parts given by an interval of times.  In particular the ends of an orbifold are products.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isProduct_cylinder`: cylinders.
* `FurtherProofs.Orbifold.MetricFrame.IsProduct.image`: images under identifications.
* `FurtherProofs.Orbifold.MetricFrame.End.isProduct`: ends.
* `FurtherProofs.Orbifold.IsEndSystem.isProductSystem`: an orbifold is covered by its ends and the
  part of small times.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I' Y]

namespace MetricFrame

/-- The derivatives of the time on a cylinder. -/
theorem frameDeriv_fst (T : MetricFrame I' Y n) (i : Fin (n + 1)) (p : ℝ × Y) :
    T.cylinder.frameDeriv i Prod.fst p = if i = 0 then 1 else 0 :=
  InstantonKnot.MetricFrame.frameDeriv_fst T.cover i _

/-- **The cylinder over a closed orbifold** is a product. -/
theorem isProduct_cylinder [CompactSpace Y] (T : MetricFrame I' Y n) :
    T.cylinder.IsProduct Prod.fst univ univ := by
  refine ⟨isOpen_univ, contMDiff_fst.contMDiffOn, fun p _ => ⟨0, by simp [T.frameDeriv_fst 0 p]⟩,
    isOpen_univ, ordConnected_univ, mapsTo_univ _ _, fun K hK _ => ?_⟩
  rw [univ_inter, ← prod_univ]
  exact hK.prod isCompact_univ

variable {T : MetricFrame I X n} {T' : MetricFrame I' Y n} {t : Y → ℝ} {N : Set Y} {J : Set ℝ}

/-- Part of a product, given by an interval of times. -/
theorem IsProduct.inter_preimage (h : T'.IsProduct t N J) {J' : Set ℝ} (hJ : IsOpen J')
    (hc : J'.OrdConnected) (hJJ' : J' ⊆ J) : T'.IsProduct t (N ∩ t ⁻¹' J') J' where
  isOpen := h.continuousOn.isOpen_inter_preimage h.isOpen hJ
  contMDiffOn := h.contMDiffOn.mono (preimage_mono inter_subset_left)
  exists_ne_zero x hx := h.exists_ne_zero x hx.1
  isOpen_times := hJ
  ordConnected := hc
  mapsTo _ hx := hx.2
  isCompact_inter K hK hKJ := by
    rw [inter_assoc, ← preimage_inter, inter_eq_right.2 hKJ]
    exact h.isCompact_inter K hK (hKJ.trans hJJ')

/-- The time of a product is smooth. -/
theorem IsProduct.isSmoothFunctionAt (h : T'.IsProduct t N J) {x : Y} (hx : x ∈ N) :
    IsSmoothFunctionAt I' t x :=
  h.contMDiffOn.contMDiffAt ((h.isOpen.preimage continuous_proj).mem_nhds
    (by rwa [mem_preimage, proj_lift]))

/-- **The image of a product** under an identification. -/
theorem IsProduct.image [I.Boundaryless] (h : T'.IsProduct t N J) {j : OpenPartialHomeomorph Y X}
    (hj : T'.IsIdentification T j) (hN : N ⊆ j.source) :
    T.IsProduct (t ∘ j.symm) (j '' N) J := by
  refine ⟨j.isOpen_image_of_subset_source h.isOpen hN, fun y hy => ?_, ?_, h.isOpen_times,
    h.ordConnected, ?_, fun K hK hKJ => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := hy
    obtain ⟨e, he⟩ := hj x (hN hx)
    refine (MetricBundle.isSmoothAt_proj (F := MetricBundle.trivial T ℝ) (f := t ∘ j.symm)).1
      ?_ |>.contMDiffWithinAt
    rw [← hxy]
    have h1 := he.symm
    exact ((h.isSmoothFunctionAt hx).comp_of_eq (h1.contMDiffAt h1.lift_mem_source)
      (h1.apply_lift.trans (congrArg lift (j.left_inv (hN hx))))).congr_of_eventuallyEq
        (h1.comp_eventuallyEq t h1.lift_mem_source)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := h.exists_ne_zero x hx
    refine ⟨i, ?_⟩
    rw [hj.symm.frameDeriv_comp (j.map_source (hN hx)), j.left_inv (hN hx)]
    · exact hi
    · rw [j.left_inv (hN hx)]
      exact (h.isSmoothFunctionAt hx).of_le (by simp)
  · rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, j.left_inv (hN hx)]
    exact h.mapsTo hx
  · have h1 : j '' N ∩ t ∘ j.symm ⁻¹' K = j '' (N ∩ t ⁻¹' K) := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hxK⟩
        rw [mem_preimage, Function.comp_apply, j.left_inv (hN hx)] at hxK
        exact ⟨x, ⟨hx, hxK⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxK⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by rwa [mem_preimage, Function.comp_apply, j.left_inv (hN hx)]⟩
    rw [h1]
    exact (h.isCompact_inter K hK hKJ).image_of_continuousOn
      (j.continuousOn.mono (inter_subset_left.trans hN))

/-- **The ends of an orbifold** are products. -/
theorem End.isProduct [I.Boundaryless] {T : MetricFrame I X (n + 1)} (e : T.End I') :
    T.IsProduct (fun x => (e.map.symm x).1) e.map.target {s | 0 < e.sign * s} := by
  have h1 : e.map.source = univ ∩ Prod.fst ⁻¹' {s | 0 < e.sign * s} := by
    ext p
    simpa using e.mem_source_map p
  rw [← e.map.image_source_eq_target, h1]
  refine (e.frame.isProduct_cylinder.inter_preimage
    (isOpen_lt continuous_const (continuous_const.mul continuous_id))
    (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul e.sign) 0).ordConnected
    (subset_univ _)).image e.isIdentification h1.superset

/-- The parts of an end with connected slices given by an interval of times are connected. -/
theorem End.isPreconnected_inter {T : MetricFrame I X (n + 1)} (e : T.End I')
    [PreconnectedSpace e.Slice] {O : Set ℝ} (hO : O.OrdConnected) (hJ : O ⊆ {s | 0 < e.sign * s}) :
    IsPreconnected (e.map.target ∩ (fun x => (e.map.symm x).1) ⁻¹' O) := by
  have h1 : O ×ˢ univ ⊆ e.map.source := fun p hp => (e.mem_source_map p).2 (hJ hp.1)
  have h2 : e.map.target ∩ (fun x => (e.map.symm x).1) ⁻¹' O = e.map '' O ×ˢ univ := by
    ext x
    constructor
    · exact fun hx => ⟨_, ⟨hx.2, mem_univ _⟩, e.map.right_inv hx.1⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e.map.map_source (h1 hp), by rw [mem_preimage, e.map.left_inv (h1 hp)]; exact hp.1⟩
  rw [h2]
  exact (hO.isPreconnected.prod isPreconnected_univ).image _ (e.map.continuousOn.mono h1)

end MetricFrame

/-- **An orbifold with ends** is covered by the part up to the time `δ` on the ends and by the ends,
which are products. -/
theorem IsEndSystem.isProductSystem [I.Boundaryless] {T : MetricFrame I X (n + 1)} {τ : X → ℝ}
    {κ : Type*} {Φ : κ → T.End I'} (h : IsEndSystem τ Φ) [∀ k, PreconnectedSpace (Φ k).Slice]
    {δ : ℝ} (hδ : 0 < δ) : T.IsProductSystem {x | τ x < δ} (fun k x => ((Φ k).map.symm x).1)
      (fun k => (Φ k).map.target) fun k => {s | 0 < (Φ k).sign * s} where
  isOpen := isOpen_lt h.contMDiff.continuous continuous_const
  isProduct k := (Φ k).isProduct
  mem_or_exists_mem x := by
    refine or_iff_not_imp_left.2 fun hx => mem_iUnion.1 (h.iUnion_target.superset ?_)
    exact hδ.trans_le (not_lt.1 hx)
  eq_of_mem k l x hk hl := by_contra fun hkl => disjoint_left.1 (h.disjoint hkl) hk hl
  exists_inter_eq k := ⟨{s | (Φ k).sign * s < δ},
    isOpen_lt (continuous_const.mul continuous_id) continuous_const, by
      ext x
      refine and_congr_right fun hx => ?_
      have h1 := h.apply_map k _ ((Φ k).map.map_target hx)
      rw [(Φ k).map.right_inv hx] at h1
      exact (congrArg (· < δ) h1).to_iff⟩
  isPreconnected k _ _ hO hJ := (Φ k).isPreconnected_inter hO hJ

end FurtherProofs.Orbifold
