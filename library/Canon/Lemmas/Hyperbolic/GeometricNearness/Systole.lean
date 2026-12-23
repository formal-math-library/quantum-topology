/-
Geometric nearness keeps a lower bound for the lengths of the loops of compact manifolds.
-/
import Canon.Lemmas.Hyperbolic.GeometricNearness.CircleNearness
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Loops of manifolds near a compact manifold

A map that moves nearby points apart by at most the factor `C` multiplies the lengths of paths by
at most `C`. So a manifold of dimension 1 that is near a compact manifold without short loops is
compact without short loops, and the classes of these manifolds form an open set.

## Main results

* `eVariationOn_univ_le_mul_of_eventually`: the length of an image path.
* `Hyperbolic.ManifoldStructure.IsNear.compactSpace_and_thickPart_eq_univ`: near a compact
  manifold without short loops.
* `Hyperbolic.CompleteFiniteVolumeManifold.isOpen_setOf_no_short_loop`: the open set.
-/

open Set Topology Filter unitInterval
open scoped ENNReal

noncomputable section

/-- Let `f` and `g` be maps of the unit interval, `g` continuous, such that near each parameter `t`
the values of `g` are at most `C` times as far from `g t` as those of `f` from `f t`. Then the
total variation of `g` is at most `C` times that of `f`. -/
theorem eVariationOn_univ_le_mul_of_eventually {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : I → X} {g : I → Y} (hg : Continuous g) {C : ℝ≥0∞}
    (h : ∀ t, ∀ᶠ s in 𝓝 t, edist (g t) (g s) ≤ C * edist (f t) (f s)) :
    eVariationOn g univ ≤ C * eVariationOn f univ := by
  have key : ∀ a b : I, a ≤ b → edist (g a) (g b) ≤ C * eVariationOn f (Icc a b) := by
    intro a b hab
    by_contra hne
    set S : Set I := {t | t ∈ Icc a b ∧ edist (g a) (g t) ≤ C * eVariationOn f (Icc a t)}
    have haS : a ∈ S := ⟨left_mem_Icc.2 hab, by simp⟩
    set m := sSup S
    have ham : a ≤ m := le_sSup haS
    have hmb : m ≤ b := sSup_le fun t ht => ht.1.2
    -- the bound passes to the supremum
    have hm : m ∈ S := by
      refine ⟨⟨ham, hmb⟩, ?_⟩
      have hclosed : IsClosed {t | edist (g a) (g t) ≤ C * eVariationOn f (Icc a m)} :=
        isClosed_le (continuous_const.edist hg) continuous_const
      refine hclosed.closure_subset_iff.2 (fun t ht => ?_) (sSup_mem_closure ⟨a, haS⟩)
      exact ht.2.trans (mul_le_mul' le_rfl
        (eVariationOn.mono f (Icc_subset_Icc le_rfl (le_sSup ht))))
    rcases hmb.eq_or_lt with hmb' | hmb'
    · exact hne (hmb' ▸ hm.2)
    have : (𝓝[>] m).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hmb'⟩
    have hev : ∀ᶠ s in 𝓝[>] m, edist (g m) (g s) ≤ C * edist (f m) (f s) ∧ s ∈ Ioc m b :=
      Filter.Eventually.and (nhdsWithin_le_nhds (h m)) (Ioc_mem_nhdsGT hmb')
    obtain ⟨s, hs, hsmb⟩ := hev.exists
    have hsS : s ∈ S := by
      refine ⟨⟨ham.trans hsmb.1.le, hsmb.2⟩, ?_⟩
      have hsplit := eVariationOn.Icc_add_Icc f (s := univ) ham hsmb.1.le (mem_univ m)
      simp only [univ_inter] at hsplit
      rw [← hsplit, mul_add]
      refine (edist_triangle _ (g m) _).trans (add_le_add hm.2 (hs.trans ?_))
      exact mul_le_mul' le_rfl (eVariationOn.edist_le f (left_mem_Icc.2 hsmb.1.le)
        (right_mem_Icc.2 hsmb.1.le))
    exact absurd (le_sSup hsS) (not_le.2 hsmb.1)
  refine iSup_le ?_
  rintro ⟨k, u, hu, -⟩
  calc ∑ i ∈ Finset.range k, edist (g (u (i + 1))) (g (u i))
      ≤ ∑ i ∈ Finset.range k, C * eVariationOn f (Icc (u i) (u (i + 1))) :=
        Finset.sum_le_sum fun i _ => (edist_comm _ _).trans_le (key _ _ (hu (Nat.le_succ i)))
    _ = C * ∑ i ∈ Finset.range k, eVariationOn f (Icc (u i) (u (i + 1))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C * eVariationOn f univ := by
        refine mul_le_mul' le_rfl ?_
        have := eVariationOn.sum' f (E := X) hu (n := k)
        rw [this]
        exact eVariationOn.mono f (subset_univ _)

namespace Hyperbolic

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A connected manifold of dimension 1 that is `(ε, K)`-near a compact one without loops shorter
than `c`, for `ε ≤ c`, is compact and has no loops shorter than `c / K'` for `K' > K`. -/
theorem ManifoldStructure.IsNear.compactSpace_and_thickPart_eq_univ [ConnectedSpace M]
    [Nonempty N] [CompactSpace N] {S : ManifoldStructure 1 M} {T : ManifoldStructure 1 N}
    {ε K K' c : ℝ} (H : ManifoldStructure.IsNear ε K S T) (hK : 0 < K) (hK' : K < K')
    (hc : T.thickPart c = univ) (hεc : ε ≤ c) :
    CompactSpace M ∧ S.thickPart (c / K') = univ := by
  obtain ⟨e, hsrc, himg, -, -, hbl⟩ := H
  have := S.t2Space
  have hεu : T.thickPart ε = univ := by
    refine univ_subset_iff.1 (hc.symm.subset.trans ?_)
    exact fun x hx γ hγ => (ENNReal.ofReal_le_ofReal hεc).trans (hx γ hγ)
  rw [hεu] at himg
  have ht : e.target = univ := univ_subset_iff.1 fun y hy => by
    obtain ⟨x, hx, rfl⟩ := himg.symm.subset hy
    exact e.map_source (hsrc hx)
  have hthick : S.thickPart ε = e.source := hsrc.antisymm fun x hx => by
    obtain ⟨x', hx', he⟩ := himg.symm.subset (mem_univ (e x))
    rwa [← e.injOn (hsrc hx') hx he]
  have hcpt : IsCompact e.source := by
    rw [← e.symm_image_target_eq_source, ht]
    exact isCompact_univ.image_of_continuousOn (ht ▸ e.continuousOn_symm)
  have hne : e.source.Nonempty := by
    obtain ⟨y⟩ := ‹Nonempty N›
    exact ⟨e.symm y, e.map_target (ht.symm ▸ mem_univ y)⟩
  have hs : e.source = univ := IsClopen.eq_univ ⟨hcpt.isClosed, e.open_source⟩ hne
  refine ⟨⟨hs ▸ hcpt⟩, eq_univ_of_forall fun x γ hγ => ?_⟩
  let h := e.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht
  have hK'0 : 0 < K' := hK.trans hK'
  have hγ' : ¬ (γ.map h.continuous).Homotopic (Path.refl _) := fun hc' => hγ <| by
    obtain ⟨F⟩ := hc'
    exact ⟨{
      toFun := fun p => h.symm (F p)
      continuous_toFun := h.symm.continuous.comp F.continuous
      map_zero_left := fun t => (congrArg h.symm (F.map_zero_left t)).trans (h.symm_apply_apply _)
      map_one_left := fun t => (congrArg h.symm (F.map_one_left t)).trans (h.symm_apply_apply _)
      prop' := fun s t ht => (congrArg h.symm (F.prop' s t ht)).trans (h.symm_apply_apply _) }⟩
  have hlen : T.pathLength (γ.map h.continuous) ≤ ENNReal.ofReal K' * S.pathLength γ := by
    refine eVariationOn_univ_le_mul_of_eventually ?_ fun t => ?_
    · refine continuous_iff_continuousAt.2 fun t => ?_
      unfold ContinuousAt
      rw [T.nhds_metrized_eq]
      exact (h.continuous.comp γ.continuous).tendsto t
    · exact (γ.continuous.tendsto t).eventually
        (((hbl (γ t) (hthick.symm ▸ hs.symm ▸ mem_univ _)).eventually_pathEDist_le
          (e.continuousAt (hs ▸ mem_univ _)) hK hK').mono fun y hy => hy.1)
  have hcl := ((hc.symm ▸ mem_univ _ : h x ∈ T.thickPart c) _ hγ').trans hlen
  rw [ENNReal.ofReal_div_of_pos hK'0]
  exact ENNReal.div_le_of_le_mul' hcl

namespace CompleteFiniteVolumeManifold

/-- In dimension 1 the classes of the compact manifolds in which the loops that are not
contractible are longer than a fixed bound form an open set. -/
theorem isOpen_setOf_no_short_loop {c : ℝ} (hc : 0 < c) :
    IsOpen {x | ∃ M : CompleteFiniteVolumeManifold 0, ClassUpToIsometry.mk M = x ∧
      CompactSpace M.Carrier ∧ ∃ c' > c, M.hyperbolicStructure.thickPart c' = univ} := by
  rintro N ⟨M, hMN, hM, c', hc', hthick⟩
  obtain ⟨f, hf⟩ := ClassUpToIsometry.mk_eq_mk.1 hMN
  have hN : CompactSpace N.Carrier := f.compactSpace
  have hthickN : N.hyperbolicStructure.thickPart c' = univ := by
    rw [← ManifoldStructure.image_thickPart hf, hthick, image_univ,
      f.surjective.range_eq]
  set q := c' / c
  have hq : 1 < q := (one_lt_div hc).2 hc'
  refine ⟨c', (1 + q) / 2, hc.trans hc', by linarith, ?_⟩
  rintro x ⟨P, rfl, ε, hε, hεc, -, H⟩
  have : ConnectedSpace N.Carrier := N.2.1
  have : ConnectedSpace P.Carrier := P.2.1
  obtain ⟨K', hK1, hK2⟩ := exists_between (show (1 + q) / 2 < q by linarith)
  have hKpos : 0 < K' := by linarith
  obtain ⟨hPc, hP⟩ :=
    H.compactSpace_and_thickPart_eq_univ (by linarith) hK1 hthickN hεc
  refine ⟨P, rfl, hPc, c' / K', ?_, hP⟩
  rw [gt_iff_lt, lt_div_iff₀ hKpos, mul_comm]
  exact (lt_div_iff₀ hc).1 hK2

end CompleteFiniteVolumeManifold

end Hyperbolic

end
