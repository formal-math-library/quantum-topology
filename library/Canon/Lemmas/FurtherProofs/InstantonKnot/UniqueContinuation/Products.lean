/-
Cylinders and ends of Riemannian manifolds as products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Global

/-!
# Cylinders and ends as products

The cylinder over a closed manifold is a product in the sense of
`FurtherProofs.InstantonKnot.MetricFrame.IsProduct`, and so are its images under identifications
and the parts given by an interval of times.  In particular the ends of a manifold are products.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isProduct_cylinder`: cylinders.
* `FurtherProofs.InstantonKnot.MetricFrame.IsProduct.image`: images under identifications.
* `FurtherProofs.InstantonKnot.MetricFrame.End.isProduct`: ends.
* `FurtherProofs.InstantonKnot.IsEndSystem.isProductSystem`: a manifold is covered by its ends and
  the part of small times.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Trivial bundles over identified open sets are identified. -/
theorem MetricBundle.isIdentification_trivial {T : MetricFrame I M n} {T' : MetricFrame I' N n}
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] {j : OpenPartialHomeomorph N M}
    (hj : T'.IsIdentification T j) :
    (trivial T' V).IsIdentification (trivial T V) j where
  toIsIdentification := hj
  contMDiffAt_transition _ _ _ := contMDiffAt_const (c := ContinuousLinearMap.id ℝ V)
  transition_form {k l x} i p _ _ _ := by
    have h : frameDeriv T'.frame i ((trivial T' V).transition (trivial T V) j k l) x = 0 :=
      frameDeriv_fun_const _ _ (ContinuousLinearMap.id ℝ V) _
    rw [h]
    simp [trivial]

namespace MetricFrame

/-- The derivatives of the time on a cylinder. -/
theorem frameDeriv_fst (T : MetricFrame I' N n) (i : Fin (n + 1)) (p : ℝ × N) :
    frameDeriv T.cylinder.frame i Prod.fst p = if i = 0 then 1 else 0 := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) (Prod.fst : ℝ × N → ℝ) p :=
    mdifferentiableAt_fst
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (frameDeriv_cylinderFrame_zero h1).trans (deriv_id _)
  · exact (frameDeriv_cylinderFrame_succ h1 i).trans (frameDeriv_fun_const _ _ _ _)

/-- **The cylinder over a closed manifold** is a product. -/
theorem isProduct_cylinder [BoundarylessManifold I' N] [CompactSpace N] (T : MetricFrame I' N n) :
    T.cylinder.IsProduct Prod.fst univ univ := by
  refine ⟨isOpen_univ, contMDiff_fst.contMDiffOn, fun p _ => ⟨0, by simp [T.frameDeriv_fst 0 p]⟩,
    isOpen_univ, ordConnected_univ, mapsTo_univ _ _, fun K hK _ => ?_⟩
  rw [univ_inter, ← prod_univ]
  exact hK.prod isCompact_univ

variable {T : MetricFrame I M n} {T' : MetricFrame I' N n} {t : N → ℝ} {N₀ : Set N} {J : Set ℝ}

/-- Part of a product, given by an interval of times. -/
theorem IsProduct.inter_preimage (h : T'.IsProduct t N₀ J) {J' : Set ℝ} (hJ : IsOpen J')
    (hc : J'.OrdConnected) (hJJ' : J' ⊆ J) : T'.IsProduct t (N₀ ∩ t ⁻¹' J') J' where
  isOpen := h.contMDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hJ
  contMDiffOn := h.contMDiffOn.mono inter_subset_left
  exists_ne_zero x hx := h.exists_ne_zero x hx.1
  isOpen_times := hJ
  ordConnected := hc
  mapsTo _ hx := hx.2
  isCompact_inter K hK hKJ := by
    rw [inter_assoc, ← preimage_inter, inter_eq_right.2 hKJ]
    exact h.isCompact_inter K hK (hKJ.trans hJJ')

/-- **The image of a product** under an identification. -/
theorem IsProduct.image (h : T'.IsProduct t N₀ J) {j : OpenPartialHomeomorph N M}
    (hj : T'.IsIdentification T j) (hN : N₀ ⊆ j.source) :
    T.IsProduct (t ∘ j.symm) (j '' N₀) J := by
  have ho := j.isOpen_image_of_subset_source h.isOpen hN
  have hs : ContMDiffOn I 𝓘(ℝ) ∞ (t ∘ j.symm) (j '' N₀) := by
    refine h.contMDiffOn.comp (hj.contMDiffOn_symm.mono ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact j.map_source (hN hx)
    · rintro _ ⟨x, hx, rfl⟩
      rwa [mem_preimage, j.left_inv (hN hx)]
  refine ⟨ho, hs, ?_, h.isOpen_times, h.ordConnected, ?_, fun K hK hKJ => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := h.exists_ne_zero x hx
    refine ⟨i, fun h0 => hi ?_⟩
    have h1 : (t ∘ j.symm) ∘ j =ᶠ[𝓝 x] t := by
      filter_upwards [j.open_source.mem_nhds (hN hx)] with y hy using congrArg t (j.left_inv hy)
    rw [← hj.frameDeriv_comp (hN hx) i ((hs.contMDiffAt (ho.mem_nhds
      (mem_image_of_mem j hx))).mdifferentiableAt (by simp)), frameDeriv, h1.mfderiv_eq] at h0
    exact h0
  · rintro _ ⟨x, hx, rfl⟩
    rw [Function.comp_apply, j.left_inv (hN hx)]
    exact h.mapsTo hx
  · have h1 : j '' N₀ ∩ t ∘ j.symm ⁻¹' K = j '' (N₀ ∩ t ⁻¹' K) := by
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

/-- **The ends of a manifold** are products. -/
theorem End.isProduct [I'.Boundaryless] {T : MetricFrame I M (n + 1)} (e : T.End I') :
    T.IsProduct (fun x => (e.map.symm x).1) e.map.target {s | 0 < e.sign * s} := by
  have h1 : e.map.source = univ ∩ Prod.fst ⁻¹' {s | 0 < e.sign * s} := by
    ext p
    simpa using e.mem_source_map p
  rw [← e.map.image_source_eq_target, h1]
  refine (e.frame.isProduct_cylinder.inter_preimage
    (isOpen_lt continuous_const (continuous_const.mul continuous_id))
    (convex_halfSpace_gt (IsLinearMap.isLinearMap_smul e.sign) 0).ordConnected
    (subset_univ _)).image e.isIdentification h1.superset

/-- The derivatives of the time on an end. -/
theorem End.frameDeriv_time [I'.Boundaryless] {T : MetricFrame I M (n + 1)} (e : T.End I')
    (i : Fin (n + 1)) {x : M} (hx : x ∈ e.map.target) :
    frameDeriv T.frame i (fun x => (e.map.symm x).1) x = if i = 0 then 1 else 0 := by
  obtain ⟨p, hp, rfl⟩ := e.map.image_source_eq_target.superset hx
  have h1 : (fun x => (e.map.symm x).1) ∘ e.map =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [e.map.open_source.mem_nhds hp] with q hq using congrArg Prod.fst
      (e.map.left_inv hq)
  rw [← e.isIdentification.frameDeriv_comp hp i ((e.isProduct.contMDiffOn.contMDiffAt
    (e.map.open_target.mem_nhds hx)).mdifferentiableAt (by simp)), ← e.frame.frameDeriv_fst i p,
    frameDeriv, h1.mfderiv_eq]
  rfl

/-- The parts of an end with connected slices given by an interval of times are connected. -/
theorem End.isPreconnected_inter {T : MetricFrame I M (n + 1)} (e : T.End I')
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

/-- **A manifold with ends** is covered by the part up to the time `δ` on the ends and by the ends,
which are products. -/
theorem IsEndSystem.isProductSystem [I'.Boundaryless] {T : MetricFrame I M (n + 1)} {τ : M → ℝ}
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

end FurtherProofs.InstantonKnot
