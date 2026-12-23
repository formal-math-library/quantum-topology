/-
Homeomorphisms of closed four-manifolds made standard over finitely many points.
-/
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.OrientedHomeomorphic
import Mathlib.Topology.UrysohnsLemma

/-!
# Homeomorphisms made standard over finitely many points

An orientation-preserving homeomorphism of closed four-manifolds is deformed, near every point, to
an affine isomorphism of charts, and only the point itself is sent to its image on the way.  If the
deformation is carried out completely near the point and less and less away from it, the result is a
continuous map, as close to the homeomorphism as desired, which is standard over the image of the
point.

## Main results

* `HandleCalculus.Gompf.exists_homotopy_isStandardAt`: standard over one point.
* `HandleCalculus.Gompf.exists_homotopy_isStandardOver_finite`: standard over a finite set.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour}

/-- A map which near `x` is an affine isomorphism of charts, carrying the one orientation to the
other, is a positive local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_affine {f : M.carrier → N.carrier} {x : M.carrier} {q : N.carrier}
    (hq : f x = q) (A : TangentSpace (𝓡∂ 4) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) q)
    (hA : _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 4) q) (finCongr A.finrank_eq)
      (_root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))))) A
        (M.orientation.toFun x)) = N.orientation.toFun q)
    (hf : ∀ᶠ z in 𝓝 x, f z ∈ (extChartAt (𝓡∂ 4) q).source ∧
      extChartAt (𝓡∂ 4) q (f z) - extChartAt (𝓡∂ 4) q q =
        A (extChartAt (𝓡∂ 4) x z - extChartAt (𝓡∂ 4) x x)) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f x ∧ M.orientation.PreservesAt N.orientation f x := by
  subst hq
  let E := EuclideanSpace ℝ (Fin (3 + 1))
  let φ := extChartAt (𝓡∂ 4) x
  let ψ := extChartAt (𝓡∂ 4) (f x)
  let A₀ : E ≃ₗ[ℝ] E := A
  let A' : E →L[ℝ] E := LinearMap.toContinuousLinearMap (A₀ : E →ₗ[ℝ] E)
  have hφi : φ x ∈ interior φ.target :=
    (𝓡∂ 4).isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint
  have hψi : ψ (f x) ∈ interior ψ.target :=
    (𝓡∂ 4).isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint
  have hψ : ∀ᶠ z in 𝓝 x, f z = ψ.symm (ψ (f x) + A' (φ z - φ x)) := by
    filter_upwards [hf] with z hz
    have h1 : A' (φ z - φ x) = ψ (f z) - ψ (f x) := hz.2.symm
    rw [h1, add_sub_cancel, ψ.left_inv hz.1]
  -- the points where the affine map stays in the chart
  have hcont : ContinuousAt (fun z => ψ (f x) + A' (φ z - φ x)) x :=
    continuousAt_const.add (A'.continuous.continuousAt.comp
      ((continuousAt_extChartAt x).sub continuousAt_const))
  have hin : ∀ᶠ z in 𝓝 x, ψ (f x) + A' (φ z - φ x) ∈ interior ψ.target :=
    hcont.eventually_mem (isOpen_interior.mem_nhds (by simpa using hψi))
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    ((hψ.and hin).and (extChartAt_source_mem_nhds (I := 𝓡∂ 4) x))
  have hs : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f U := by
    have h1 : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, E) ∞ (fun z => ψ (f x) + A' (φ z - φ x)) U :=
      contMDiffOn_const.add (A'.contMDiff.comp_contMDiffOn
        ((contMDiffOn_extChartAt.mono fun z hz => by
          rw [← extChartAt_source (𝓡∂ 4)]
          exact (hU z hz).2).sub contMDiffOn_const))
    have h2 : ∀ z ∈ U, ψ (f x) + A' (φ z - φ x) ∈ ψ.target := fun z hz =>
      interior_subset (hU z hz).1.2
    exact ((contMDiffOn_extChartAt_symm (f x)).comp h1 h2).congr fun z hz => (hU z hz).1.1
  have hc : ContinuousAt f x := (hs.continuousOn).continuousAt (hUo.mem_nhds hxU)
  have hd : HasMFDerivAt (𝓡∂ 4) (𝓡∂ 4) f x A' := by
    refine ⟨hc, HasFDerivAt.hasFDerivWithinAt ?_⟩
    have h1 : HasFDerivAt (fun p : E => ψ (f x) + A' (p - φ x)) A' (φ x) :=
      (A'.hasFDerivAt.comp (φ x) ((hasFDerivAt_id (𝕜 := ℝ) (φ x)).sub_const (φ x))).const_add _
    refine h1.congr_of_eventuallyEq ?_
    have h2 : Tendsto φ.symm (𝓝 (φ x)) (𝓝 x) := by
      have := continuousAt_extChartAt_symm (I := 𝓡∂ 4) x
      rwa [ContinuousAt, extChartAt_to_inv] at this
    filter_upwards [h2.eventually hf, mem_interior_iff_mem_nhds.1 hφi] with p hp hpt
    have h3 : ψ (f (φ.symm p)) - ψ (f x) = A' (φ (φ.symm p) - φ x) := hp.2
    show ψ (f (φ.symm p)) = _
    rw [← sub_eq_iff_eq_add', h3, φ.right_inv hpt]
  have hm : mfderiv (𝓡∂ 4) (𝓡∂ 4) f x = A' := hd.mfderiv
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (eventually_of_mem (hUo.mem_nhds hxU) fun z hz =>
      hs.contMDiffAt (hUo.mem_nhds hz)) (by rw [hm]; exact A₀.bijective), A, fun v => ?_, hA⟩
  rw [hm]
  rfl

/-- **Standard over a point.**  A map which agrees near `x` with an orientation-preserving
homeomorphism `h`, and sends only `x` to `h x`, is homotopic to one that is standard over `h x`.
Only points that are sent near to `h x` are moved, and they stay near to it. -/
theorem exists_homotopy_isStandardAt {h : M.carrier ≃ₜ N.carrier}
    (hh : M.orientation.HomeomorphPreserves N.orientation h) (x : M.carrier)
    {f : C(M.carrier, N.carrier)} (hf : ∀ᶠ y in 𝓝 x, f y = h y) (hfx : ∀ y, f y = h x → y = x)
    {W : Set N.carrier} (hW : W ∈ 𝓝 (h x)) :
    ∃ (g : C(M.carrier, N.carrier)) (F : f.Homotopy g),
      (∀ p : unitInterval × M.carrier, F p = f p.2 ∨ f p.2 ∈ W ∧ F p ∈ W) ∧
        IsStandardAt g (h x) := by
  classical
  obtain ⟨A, U, G, hA, hU, -, hUψ, hG, hv⟩ := hh x BoundarylessManifold.isInteriorPoint
  let φ := extChartAt (𝓡∂ 4) x
  let ψ := extChartAt (𝓡∂ 4) (h x)
  have hxU : x ∈ U := mem_of_mem_nhds hU
  have hψi : ψ (h x) ∈ interior ψ.target :=
    (𝓡∂ 4).isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint
  -- near `x` the deformation stays in the chart and near to `h x`
  let T : Set (EuclideanSpace ℝ (Fin 4)) := interior ψ.target ∩ ψ.symm ⁻¹' W
  have hT : T ∈ 𝓝 (ψ (h x)) := by
    refine inter_mem (isOpen_interior.mem_nhds hψi) ?_
    have := continuousAt_extChartAt_symm (I := 𝓡∂ 4) (h x)
    exact this.preimage_mem_nhds (by rwa [extChartAt_to_inv])
  have hev : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (0 : ℝ) 1, y ∈ U → s ∈ Icc (0 : ℝ) 1 → G (y, s) ∈ T := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h1 : G (x, s) = ψ (h x) := ((hv x hxU).2.2 s hs).2 rfl
    have h2 := (hG (x, s) ⟨hxU, hs⟩).eventually_mem (h1 ▸ hT)
    filter_upwards [eventually_nhdsWithin_iff.1 h2] with z hz hzU hzI using hz ⟨hzU, hzI⟩
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (((hev.and hU).and hf).and
    (f.continuous.continuousAt.eventually_mem (hf.self_of_nhds.symm ▸ hW)))
  obtain ⟨K, hK, hKc, hKV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hxV)
  obtain ⟨K', hK', hKc', hKK'⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hK)
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hKc' (disjoint_compl_left_iff_subset.2 hKK')
  have hGT : ∀ y ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, G (y, s) ∈ T := fun y hy s hs =>
    (hV y hy).1.1.1 s hs (hV y hy).1.1.2 hs
  have hmul : ∀ (t : unitInterval) y, (t : ℝ) * lam y ∈ Icc (0 : ℝ) 1 := fun t y =>
    ⟨mul_nonneg t.2.1 (hlam y).1, mul_le_one₀ t.2.2 (hlam y).1 (hlam y).2⟩
  let F₀ : unitInterval × M.carrier → N.carrier := fun p => ψ.symm (G (p.2, p.1 * lam p.2))
  let F : unitInterval × M.carrier → N.carrier := fun p => if p.2 ∈ V then F₀ p else f p.2
  have hF0 : ∀ y ∈ V, ψ.symm (G (y, 0)) = f y := fun y hy => by
    rw [((hv y (hV y hy).1.1.2).1), (hV y hy).1.2]
    exact ψ.left_inv (hUψ (hV y hy).1.1.2)
  have hFK : ∀ p : unitInterval × M.carrier, p.2 ∉ K → F p = f p.2 := fun p hp => by
    by_cases h : p.2 ∈ V
    · have h0 : lam p.2 = 0 := hlam0 fun h' => hp (interior_subset h')
      show (if p.2 ∈ V then F₀ p else f p.2) = _
      rw [if_pos h]
      show ψ.symm (G (p.2, p.1 * lam p.2)) = _
      rw [h0, mul_zero, hF0 _ h]
    · exact if_neg h
  have hF₀ : ContinuousOn F₀ {p | p.2 ∈ V} := by
    refine (continuousOn_extChartAt_symm (h x)).comp (hG.comp
      (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨(hV _ hp).1.1.2, hmul _ _⟩)
      fun p hp => interior_subset (hGT _ hp _ (hmul _ _)).1
  have hF : Continuous F := continuous_iff_continuousAt.2 fun p => by
    by_cases h : p.2 ∈ V
    · have ho : {p : unitInterval × M.carrier | p.2 ∈ V} ∈ 𝓝 p :=
        (hVo.preimage continuous_snd).mem_nhds h
      refine (hF₀.continuousAt ho).congr ?_
      filter_upwards [ho] with q hq using (if_pos hq).symm
    · refine (f.continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(hKc.isOpen_compl.preimage continuous_snd).mem_nhds
        (show p.2 ∉ K from fun h' => h (hKV h'))] with q hq using (hFK q hq).symm
  have hgx : ∀ y, F (1, y) = h x → y = x := fun y hy => by
    by_cases h' : y ∈ V
    · have h1 : ψ.symm (G (y, (1 : unitInterval) * lam y)) = h x := (if_pos h').symm.trans hy
      have h2 := congrArg ψ h1
      rw [ψ.right_inv (interior_subset (hGT y h' _ (hmul 1 y)).1)] at h2
      exact ((hv y (hV y h').1.1.2).2.2 _ (hmul 1 y)).1 h2
    · exact hfx y ((if_neg h').symm.trans hy)
  have hxx : F (1, x) = h x := by
    refine (if_pos hxV).trans ?_
    show ψ.symm (G (x, (1 : unitInterval) * lam x)) = _
    rw [((hv x hxU).2.2 _ (hmul 1 x)).2 rfl]
    exact ψ.left_inv (mem_extChartAt_source (h x))
  refine ⟨⟨fun y => F (1, y), hF.comp (by fun_prop)⟩, ⟨⟨F, hF⟩, fun y => ?_, fun _ => rfl⟩,
    fun p => ?_, x, Subset.antisymm (fun y hy => hgx y hy) (singleton_subset_iff.2 hxx),
    isLocalDiffeomorphAt_of_affine hxx A hA ?_⟩
  · by_cases h' : y ∈ V
    · refine (if_pos h').trans ?_
      show ψ.symm (G (y, (0 : unitInterval) * lam y)) = _
      rw [Icc.coe_zero, zero_mul, hF0 y h']
    · exact if_neg h'
  · by_cases h' : p.2 ∈ V
    · refine .inr ⟨(hV _ h').2, ?_⟩
      show (if p.2 ∈ V then F₀ p else f p.2) ∈ W
      rw [if_pos h']
      exact (hGT _ h' _ (hmul _ _)).2
    · exact .inl (if_neg h')
  · filter_upwards [hK', hVo.mem_nhds hxV] with y hyK hyV
    have h1 : F (1, y) = ψ.symm (G (y, 1)) := by
      refine (if_pos hyV).trans ?_
      show ψ.symm (G (y, (1 : unitInterval) * lam y)) = _
      rw [hlam1 hyK, Icc.coe_one, Pi.one_apply, one_mul]
    have h2 := interior_subset (hGT y hyV 1 (by simp)).1
    refine ⟨?_, ?_⟩
    · show F (1, y) ∈ _
      rw [h1]
      exact ψ.map_target h2
    · show ψ (F (1, y)) - _ = _
      rw [h1, ψ.right_inv h2]
      exact (hv y (hV y hyV).1.1.2).2.1

/-- **Standard over finitely many points.**  An orientation-preserving homeomorphism of closed
four-manifolds is homotopic, through maps that are as close to it as desired, to a map which is
standard over finitely many given points. -/
theorem exists_homotopy_isStandardOver_finite {h : M.carrier ≃ₜ N.carrier}
    (hh : M.orientation.HomeomorphPreserves N.orientation h) {S : Set N.carrier} (hS : S.Finite)
    {O : Set (N.carrier × N.carrier)} (hO : IsOpen O) (hOd : ∀ q, (q, q) ∈ O) :
    ∃ (g : C(M.carrier, N.carrier)) (F : (h : C(M.carrier, N.carrier)).Homotopy g),
      (∀ p : unitInterval × M.carrier, (h p.2, F p) ∈ O) ∧ IsStandardOver g S := by
  obtain ⟨U, hU, hUd⟩ := hS.t2_separation
  have hW : ∀ q, ∃ W, IsOpen W ∧ q ∈ W ∧ W ⊆ U q ∧ W ×ˢ W ⊆ O := fun q => by
    obtain ⟨V, hVo, hqV, hV⟩ := exists_nhds_square (hO.mem_nhds (hOd q))
    exact ⟨V ∩ U q, hVo.inter (hU q).2, ⟨hqV, (hU q).1⟩, inter_subset_right,
      (prod_mono inter_subset_left inter_subset_left).trans hV⟩
  choose W hWo hqW hWU hWO using hW
  have hdis : ∀ q ∈ S, ∀ q' ∈ S, ∀ r ∈ W q, r ∈ W q' → q = q' := fun q hq q' hq' r hr hr' =>
    by_contra fun h => disjoint_left.1 (hUd hq hq' h) (hWU q hr) (hWU q' hr')
  have key : ∀ s ⊆ S, ∃ (g : C(M.carrier, N.carrier))
      (F : (h : C(M.carrier, N.carrier)).Homotopy g), (∀ p : unitInterval × M.carrier,
        F p = h p.2 ∨ ∃ q ∈ s, h p.2 ∈ W q ∧ F p ∈ W q) ∧ IsStandardOver g s := fun s hs => by
    induction s, hS.subset hs using Set.Finite.induction_on with
    | empty => exact ⟨h, .refl _, fun p => .inl rfl, fun q hq => hq.elim⟩
    | @insert q s hqs _ ih =>
      obtain ⟨g, F, hF, hg⟩ := ih ((subset_insert q s).trans hs)
      have hq : q ∈ S := hs (mem_insert q s)
      have hgF : ∀ y, g y = h y ∨ ∃ q ∈ s, h y ∈ W q ∧ g y ∈ W q := fun y => by
        have h1 := hF (1, y)
        rwa [F.apply_one] at h1
      have hout : ∀ q' ∈ s, ∀ r ∈ W q, r ∉ W q' := fun q' hq' r hr hr' =>
        hqs (hdis q hq q' (hs (.inr hq')) r hr hr' ▸ hq')
      obtain ⟨g', F', hF', hg'⟩ := exists_homotopy_isStandardAt hh (h.symm q) (f := g) (W := W q)
        (by
          filter_upwards [h.continuous.continuousAt.eventually_mem
            ((hWo q).mem_nhds (by rw [h.apply_symm_apply]; exact hqW q))] with y hy
          exact (hgF y).resolve_right fun ⟨q', hq', h1, _⟩ => hout q' hq' _ hy h1)
        (fun y hy => by
          rw [h.apply_symm_apply] at hy
          refine h.injective ?_
          rw [h.apply_symm_apply, ← hy]
          exact ((hgF y).resolve_right fun ⟨q', hq', _, h1⟩ =>
            hout q' hq' _ (hqW q) (hy ▸ h1)).symm)
        (by rw [h.apply_symm_apply]; exact (hWo q).mem_nhds (hqW q))
      rw [h.apply_symm_apply] at hg'
      have hF₁ : ∀ p : unitInterval × M.carrier, F' p = h p.2 ∨
          ∃ q' ∈ insert q s, h p.2 ∈ W q' ∧ F' p ∈ W q' := fun p => by
        rcases hgF p.2 with h1 | ⟨q', hq', h1, h2⟩
        · rcases hF' p with h3 | ⟨h3, h4⟩
          · exact .inl (h3.trans h1)
          · exact .inr ⟨q, mem_insert q s, h1 ▸ h3, h4⟩
        · rcases hF' p with h3 | ⟨h3, -⟩
          · exact .inr ⟨q', .inr hq', h1, h3 ▸ h2⟩
          · exact (hout q' hq' _ h3 h2).elim
      have hg'F : ∀ y, g' y = g y ∨ g y ∈ W q ∧ g' y ∈ W q := fun y => by
        have h1 := hF' (1, y)
        rwa [F'.apply_one] at h1
      refine ⟨g', F.trans F', fun p => ?_, fun q' hq' => hq'.elim (fun h1 => h1 ▸ hg') fun hq' =>
        (hg q' hq').congr (fun y hy => ?_) fun y hy => ?_⟩
      · rw [← Prod.mk.eta (p := p), ContinuousMap.Homotopy.trans_apply]
        split_ifs with ht
        · rcases hF (⟨2 * p.1, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨p.1.2.1, ht⟩⟩, p.2)
            with h1 | ⟨q', hq', h1⟩
          exacts [.inl h1, .inr ⟨q', .inr hq', h1⟩]
        · exact hF₁ _
      · filter_upwards [g.continuous.continuousAt.eventually_mem
          ((hWo q').mem_nhds (hy ▸ hqW q'))] with z hz
        exact (hg'F z).resolve_right fun h1 => hout q' hq' _ h1.1 hz
      · rcases hg'F y with h1 | ⟨-, h1⟩
        exacts [h1 ▸ hy, (hout q' hq' _ (hy ▸ h1) (hqW q')).elim]
  obtain ⟨g, F, hF, hg⟩ := key S subset_rfl
  refine ⟨g, F, fun p => ?_, hg⟩
  rcases hF p with hp | ⟨q, -, h1, h2⟩
  · exact hp ▸ hOd _
  · exact hWO q ⟨h1, h2⟩

end HandleCalculus.Gompf

end
