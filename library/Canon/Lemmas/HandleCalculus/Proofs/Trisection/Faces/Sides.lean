/-
The faces of a wall system over splittings of its levels.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Level
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Walls
import Canon.Other.Proofs.Lemmas.Manifold.Morse

/-!
# The faces of a wall system

If the side of a wall system is a splitting set in the level of the second wall, then the face
between the first two pieces is its closed side and the face between the third piece and the first
is the other side carried back along the flow to the first wall.  If the part above the first wall
is a splitting set in the level of the third wall, the last face is its closure.

## Main results

* `HandleCalculus.Trisect.IsWallSystem.exists_faces_zero_one`: the faces of the first piece;
* `HandleCalculus.Trisect.IsWallSystem.exists_face_two`: the face between the last two pieces;
* `HandleCalculus.Trisect.IsWallSystem.exists_faces`: all three, of one genus.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {N : ClosedOrientedManifold 3}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {W : WallTriple M}

omit [T2Space M] [IsManifold (𝓡 4) ∞ M] in
/-- On a level in which `a` is transverse, the closure and the frontier of the part below `a` are
the parts not above it and on it. -/
theorem closure_preimage_lt {κ : N.carrier → M} (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) {a b : M → ℝ}
    (ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a) (hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b)
    (hlev : ∀ q, b (κ q) = 0) (hab : ∀ q, a (κ q) = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) a (κ q), differential (𝓡 4) 𝓘(ℝ, ℝ) b (κ q)]) :
    closure {q | a (κ q) < 0} = {q | a (κ q) ≤ 0} ∧
      frontier {q | a (κ q) < 0} = {q | a (κ q) = 0} := by
  have hc : Continuous fun q => a (κ q) := ha.continuous.comp hκ.continuous
  have hcl : closure {q | a (κ q) < 0} = {q | a (κ q) ≤ 0} := by
    refine (closure_lt_subset_le hc continuous_const).antisymm fun q (hq : a (κ q) ≤ 0) => ?_
    rcases hq.lt_or_eq with h | h
    · exact subset_closure h
    by_contra hn
    have hmin : IsLocalMin (fun q => a (κ q)) q := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
      rw [h]
      exact not_lt.1 fun hy' => hy (subset_closure hy')
    set A := differential (𝓡 4) 𝓘(ℝ, ℝ) a (κ q)
    set B := differential (𝓡 4) 𝓘(ℝ, ℝ) b (κ q)
    set L := differential (𝓡 3) (𝓡 4) κ q
    have hA : A.comp L = 0 := by
      have h1 := mfderiv_comp q ((ha _).mdifferentiableAt (by simp))
        ((hκ q).mdifferentiableAt (by simp))
      exact h1.symm.trans (isCriticalPoint_of_isLocalExtr (ha.comp hκ)
        BoundarylessManifold.isInteriorPoint (Or.inl hmin)).2
    have hB : B.comp L = 0 := by
      have h1 := mfderiv_comp q ((hb _).mdifferentiableAt (by simp))
        ((hκ q).mdifferentiableAt (by simp))
      rw [show b ∘ κ = fun _ => (0 : ℝ) from funext hlev, mfderiv_const] at h1
      exact h1.symm
    obtain ⟨v, hv⟩ : ∃ v, B v ≠ 0 := by
      by_contra! h0
      have := LinearIndependent.pair_iff.1 (hab q h) 0 1 (by
        ext u; simpa [B] using h0 u)
      exact one_ne_zero this.2
    have hker : LinearMap.range L.toLinearMap = LinearMap.ker B.toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_le ?_ ?_
      · rintro _ ⟨u, rfl⟩
        exact DFunLike.congr_fun hB u
      · have h1 := LinearMap.finrank_range_of_inj (f := L.toLinearMap) (himm q)
        have hlt : LinearMap.ker B.toLinearMap < ⊤ := lt_top_iff_ne_top.2 fun e => hv
          (show v ∈ LinearMap.ker B.toLinearMap from e ▸ Submodule.mem_top)
        have h2 := Submodule.finrank_lt hlt.ne
        rw [h1, finrank_euclideanSpace_fin]
        rw [finrank_euclideanSpace_fin] at h2
        omega
    have key : ∀ u, A u = A v / B v * B u := fun u => by
      obtain ⟨w, hw⟩ : u - (B u / B v) • v ∈ LinearMap.range L.toLinearMap := by
        rw [hker]
        show B (u - (B u / B v) • v) = 0
        simp [hv]
      have h0 : A (u - (B u / B v) • v) = 0 := hw ▸ DFunLike.congr_fun hA w
      simp only [map_sub, map_smul, smul_eq_mul] at h0
      field_simp at h0 ⊢
      linarith
    have := LinearIndependent.pair_iff.1 (hab q h) 1 (-(A v / B v))
      (ContinuousLinearMap.ext fun u => by
        show (1 : ℝ) * A u + -(A v / B v) * B u = 0
        rw [key u]; ring)
    exact one_ne_zero this.1
  refine ⟨hcl, ?_⟩
  rw [(isOpen_lt hc continuous_const).frontier_eq, hcl]
  ext q
  exact ⟨fun h => h.1.antisymm (not_lt.1 h.2), fun h => ⟨h.le, fun h' => h'.ne h⟩⟩

variable [ConnectedSpace N.carrier] (h : IsWallSystem X φ W) {κ : N.carrier → M}
include h

omit [T2Space M] in
/-- Over a splitting of the level of the second wall by the side, the two faces of the first piece
are handlebodies of one genus bounded by the surface. -/
theorem IsWallSystem.exists_faces_zero_one (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ) (hinj : Injective κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) (hlev : range κ = {x | W.right x = 0})
    {f : N.carrier → ℝ} (hf : IsMorseFunction (𝓡 3) f)
    (hside : IsSplittingSet f {q | W.left (κ q) < 0}) :
    ∃ g, IsLevelHandlebody g W.left (W.piece 2 ∩ W.piece 0) W.surface ∧
      IsLevelHandlebody g W.right (W.piece 0 ∩ W.piece 1) W.surface := by
  have hreg := h.isRegular
  have hz : ∀ q, W.right (κ q) = 0 := fun q => (hlev.subset (mem_range_self q) :)
  have hsurj : ∀ x, W.right x = 0 → ∃ q, κ q = x := fun x hx => (hlev.symm.subset hx :)
  obtain ⟨hcl, hfr⟩ := closure_preimage_lt hκ himm hreg.contMDiff_left hreg.contMDiff_right hz
    fun q hq => hreg.indep_left_right _ hq (hz q)
  obtain ⟨g, h1, h2⟩ := exists_isLevelHandlebody hκ hinj himm hz hf hside
  rw [hcl, hfr] at h1
  rw [hfr] at h2
  have hS : κ '' {q | W.left (κ q) = 0} = W.surface := by
    ext x
    refine ⟨fun ⟨q, hq, e⟩ => e ▸ ⟨hq, hz q⟩, fun ⟨ha, hb⟩ => ?_⟩
    obtain ⟨q, rfl⟩ := hsurj x hb
    exact ⟨q, ha, rfl⟩
  have h01 : κ '' {q | W.left (κ q) ≤ 0} = W.piece 0 ∩ W.piece 1 := by
    rw [hreg.piece_zero_inter_one]
    ext x
    refine ⟨fun ⟨q, hq, e⟩ => e ▸ ⟨hz q, hq⟩, fun ⟨hb, ha⟩ => ?_⟩
    obtain ⟨q, rfl⟩ := hsurj x hb
    exact ⟨q, ha, rfl⟩
  rw [h01, hS] at h1
  rw [hS] at h2
  -- a zero is on one side of the first two walls
  have hsame : ∀ p, X p = 0 → (W.left p < 0 ↔ W.right p < 0) := fun p hp => by
    obtain ⟨i, hi⟩ := h.isLinearZero p hp
    rw [h.left_neg_iff p i hi, h.right_neg_iff p i hi]
  have hcont : ∀ {u : M → ℝ}, IsFlowCut X u → ∀ x, Continuous fun t => u (φ t x) := fun hu x =>
    hu.contMDiff.continuous.comp (h.isFlow.continuous.comp (continuous_id.prodMk continuous_const))
  -- the other side crosses the first wall below
  have hcross : κ '' {q | W.left (κ q) < 0}ᶜ ⊆ IsFlowCut.crossed φ W.left := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hlim⟩ := h.exists_tendsto_atBot (κ q)
    have hbp : W.right p < 0 := by
      refine (h.cut_right.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_right fun hpos => ?_
      obtain ⟨s, hs, hs0⟩ := ((((h.cut_right.contMDiff.continuous.tendsto p).comp hlim).eventually
        (eventually_gt_nhds hpos)).and (eventually_lt_atBot 0)).exists
      have := h.cut_right.pos_of_lt h.isFlow hs.le hs0
      rw [h.isFlow.map_zero, hz] at this
      exact lt_irrefl _ this
    obtain ⟨s, hs⟩ := (((h.cut_left.contMDiff.continuous.tendsto p).comp hlim).eventually
      (eventually_lt_nhds ((hsame p hp).2 hbp))).exists
    exact intermediate_value_univ s 0 (hcont h.cut_left (κ q))
      ⟨hs.le, by rw [h.isFlow.map_zero]; exact not_lt.1 hq⟩
  have h20 := h2.image_crossPoint h.isFlow h.cut_right h.cut_left hcross
  have hfix : ∀ x, W.left x = 0 → Cerf.crossPoint φ W.left x = x := fun x hx =>
    (Cerf.crossPoint_eq_of_flow_eq h.cut_left h.isFlow (h.isFlow.map_zero x) hx).2
  have himS : Cerf.crossPoint φ W.left '' W.surface = W.surface :=
    (image_congr fun x hx => hfix x hx.1).trans (image_id' _)
  have him : Cerf.crossPoint φ W.left '' (κ '' {q | W.left (κ q) < 0}ᶜ) =
      W.piece 2 ∩ W.piece 0 := by
    rw [hreg.piece_two_inter_zero]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Cerf.apply_crossPoint (hcross hx), ?_⟩
      obtain ⟨q, hq, rfl⟩ := hx
      have hz0 : W.left (Cerf.crossPoint φ W.left (κ q)) = 0 :=
        Cerf.apply_crossPoint (hcross ⟨q, hq, rfl⟩)
      have hτ : 0 ≤ IsFlowCut.crossTime φ W.left (κ q) := by
        by_contra hcon
        have := h.cut_left.pos_of_lt h.isFlow (x := κ q) (s := 0)
          (by rw [h.isFlow.map_zero]; exact not_lt.1 hq) (neg_pos.2 (not_le.1 hcon))
        exact this.ne' hz0
      rcases hτ.eq_or_lt with e | e
      · rw [Cerf.crossPoint, ← e, neg_zero, h.isFlow.map_zero, hz]
      · by_contra hcon
        have := h.cut_right.pos_of_lt h.isFlow (le_of_not_ge hcon) (neg_lt_zero.2 e)
        rw [h.isFlow.map_zero, hz] at this
        exact lt_irrefl _ this
    · rintro ⟨hza, hzb⟩
      obtain ⟨p, hp, hlim⟩ := h.exists_tendsto_atTop z
      have hap : 0 < W.left p := by
        refine (h.cut_left.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left fun hneg => ?_
        obtain ⟨t, ht, ht0⟩ := ((((h.cut_left.contMDiff.continuous.tendsto p).comp hlim).eventually
          (eventually_lt_nhds hneg)).and (eventually_gt_atTop 0)).exists
        have := h.cut_left.pos_of_lt h.isFlow (s := 0) (x := z)
          (by rw [h.isFlow.map_zero, hza]) ht0
        exact lt_irrefl _ (this.trans ht)
      have hbp : 0 < W.right p :=
        (h.cut_right.ne_zero_of_field_eq_zero hp).lt_or_gt.resolve_left
          fun hneg => hap.not_gt ((hsame p hp).2 hneg)
      obtain ⟨T, hT, hT0⟩ := ((((h.cut_right.contMDiff.continuous.tendsto p).comp hlim).eventually
        (eventually_gt_nhds hbp)).and (eventually_ge_atTop 0)).exists
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hT0 (hcont h.cut_right z).continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [h.isFlow.map_zero]; exact hzb, hT.le⟩)
      obtain ⟨q, hq⟩ := hsurj _ ht0
      refine ⟨κ q, ⟨q, ?_, rfl⟩, (Cerf.crossPoint_eq_of_flow_eq h.cut_left h.isFlow
        (t := -t) (by rw [hq, ← h.isFlow.map_add, neg_add_cancel, h.isFlow.map_zero]) hza).2⟩
      show ¬W.left (κ q) < 0
      rw [hq]
      rcases ht.1.eq_or_lt with e | e
      · rw [← e, h.isFlow.map_zero, hza]; exact lt_irrefl _
      · exact (h.cut_left.pos_of_lt h.isFlow (s := 0) (by rw [h.isFlow.map_zero, hza]) e).not_gt
  rw [him, himS] at h20
  exact ⟨g, h20, h1⟩

omit [T2Space M] in
/-- Over a splitting of the level of the third wall by the part above the first, the face
between the last two pieces is a handlebody bounded by the surface. -/
theorem IsWallSystem.exists_face_two (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ) (hinj : Injective κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) (hlev : range κ = {x | W.top x = 0})
    {f : N.carrier → ℝ} (hf : IsMorseFunction (𝓡 3) f)
    (hside : IsSplittingSet f {q | 0 < W.left (κ q)}) :
    ∃ g, IsLevelHandlebody g W.top (W.piece 1 ∩ W.piece 2) W.surface := by
  have hreg := h.isRegular
  have hz : ∀ q, W.top (κ q) = 0 := fun q => (hlev.subset (mem_range_self q) :)
  have hsurj : ∀ x, W.top x = 0 → ∃ q, κ q = x := fun x hx => (hlev.symm.subset hx :)
  obtain ⟨hcl, hfr⟩ := closure_preimage_lt (a := fun x => -W.left x) hκ himm
    hreg.contMDiff_left.neg hreg.contMDiff_top hz fun q hq => by
      replace hq : W.left (κ q) = 0 := neg_eq_zero.1 hq
      rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun x => -W.left x) (κ q) =
        -differential (𝓡 4) 𝓘(ℝ, ℝ) W.left (κ q) from mfderiv_neg]
      have hb : W.right (κ q) = 0 := (hreg.top_eq_zero_iff hq).1 (hz q)
      refine LinearIndependent.pair_iff.2 fun s t hst => ?_
      rw [smul_neg, ← neg_smul] at hst
      have hpos : ∀ {u : M → ℝ}, IsFlowCut X u → u (κ q) = 0 →
          0 < differential (𝓡 4) 𝓘(ℝ, ℝ) u (κ q) (X (κ q)) := fun hu h0 => hu.pos _ h0
      set A := differential (𝓡 4) 𝓘(ℝ, ℝ) W.left (κ q)
      set B := differential (𝓡 4) 𝓘(ℝ, ℝ) W.right (κ q)
      set C := differential (𝓡 4) 𝓘(ℝ, ℝ) W.top (κ q)
      -- on the kernel of `A` the other two are opposite
      have hrep : ∀ u, C u + B u = (C (X (κ q)) + B (X (κ q))) / A (X (κ q)) * A u := fun u => by
        have hA : (0 : ℝ) < A (X (κ q)) := hpos h.cut_left hq
        have := differential_add_eq_zero_of_eq_neg hreg.contMDiff_left hreg.contMDiff_right
          hreg.contMDiff_top (hreg.top_eq_near _ hq hb) hq hA.ne'
          (v := u - (A u / A (X (κ q))) • X (κ q)) (by
            show A (u - (A u / A (X (κ q))) • X (κ q)) = 0
            simp only [map_sub, map_smul, smul_eq_mul]
            field_simp
            ring)
        simp only [map_sub, map_smul, smul_eq_mul] at this
        field_simp at this ⊢
        linarith
      have key : ∀ u, -s * A u + t * C u = 0 := fun u => by
        simpa using DFunLike.congr_fun hst u
      set r := (C (X (κ q)) + B (X (κ q))) / A (X (κ q))
      obtain ⟨e1, e2⟩ :=
        LinearIndependent.pair_iff.1 (hreg.indep_left_right _ hq hb) (-s + t * r) (-t)
        (ContinuousLinearMap.ext fun u => by
          show (-s + t * r) * A u + -t * B u = 0
          linear_combination key u - t * hrep u)
      obtain rfl : t = 0 := by simpa using e2
      exact ⟨by simpa using e1, rfl⟩
  simp only [neg_lt_zero, neg_nonpos, neg_eq_zero] at hcl hfr
  obtain ⟨g, h1, -⟩ := exists_isLevelHandlebody hκ hinj himm hz hf hside
  rw [hcl, hfr] at h1
  refine ⟨g, ?_⟩
  have hS : κ '' {q | W.left (κ q) = 0} = W.surface := by
    ext x
    refine ⟨fun ⟨q, hq, e⟩ => e ▸ ⟨hq, (hreg.top_eq_zero_iff hq).1 (hz q)⟩, fun ⟨ha, hb⟩ => ?_⟩
    obtain ⟨q, rfl⟩ := hsurj x ((hreg.top_eq_zero_iff ha).2 hb)
    exact ⟨q, ha, rfl⟩
  have h12 : κ '' {q | 0 ≤ W.left (κ q)} = W.piece 1 ∩ W.piece 2 := by
    rw [hreg.piece_one_inter_two]
    ext x
    refine ⟨fun ⟨q, hq, e⟩ => e ▸ ⟨hz q, hq⟩, fun ⟨hc, ha⟩ => ?_⟩
    obtain ⟨q, rfl⟩ := hsurj x hc
    exact ⟨q, ha, rfl⟩
  rwa [h12, hS] at h1

/-- Over splittings of the levels of the last two walls the three faces are handlebodies of one
genus bounded by the surface. -/
theorem IsWallSystem.exists_faces {N' : ClosedOrientedManifold 3} [ConnectedSpace N'.carrier]
    {κ' : N'.carrier → M} (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ) (hinj : Injective κ)
    (himm : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ q)) (hlev : range κ = {x | W.right x = 0})
    {f : N.carrier → ℝ} (hf : IsMorseFunction (𝓡 3) f)
    (hside : IsSplittingSet f {q | W.left (κ q) < 0}) (hκ' : ContMDiff (𝓡 3) (𝓡 4) ∞ κ')
    (hinj' : Injective κ') (himm' : ∀ q, Injective (mfderiv (𝓡 3) (𝓡 4) κ' q))
    (hlev' : range κ' = {x | W.top x = 0}) {f' : N'.carrier → ℝ}
    (hf' : IsMorseFunction (𝓡 3) f') (hside' : IsSplittingSet f' {q | 0 < W.left (κ' q)}) :
    ∃ g, ∀ c : Fin 3, ∃ (e : EuclideanSpace ℝ (Fin 3) → M)
      (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U ∧ Manifold3.smoothHandlebody g ⊆ U ∧
        ContMDiffOn (𝓡 3) (𝓡 4) ∞ e U ∧
        (∀ x ∈ Manifold3.smoothHandlebody g, Injective (mfderiv (𝓡 3) (𝓡 4) e x)) ∧
        InjOn e (Manifold3.smoothHandlebody g) ∧
        e '' Manifold3.smoothHandlebody g = W.piece (c + 2) ∩ W.piece c ∧
        e '' frontier (Manifold3.smoothHandlebody g) = W.surface := by
  obtain ⟨g, h20, h01⟩ := h.exists_faces_zero_one hκ hinj himm hlev hf hside
  obtain ⟨g', h12⟩ := h.exists_face_two hκ' hinj' himm' hlev' hf' hside'
  obtain rfl := h12.genus_eq h01
  refine ⟨g', fun c => ?_⟩
  have key : ∀ {u : M → ℝ} {F : Set M}, IsLevelHandlebody g' u F W.surface →
      ∃ (e : EuclideanSpace ℝ (Fin 3) → M) (U : Set (EuclideanSpace ℝ (Fin 3))), IsOpen U ∧
        Manifold3.smoothHandlebody g' ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ e U ∧
        (∀ x ∈ Manifold3.smoothHandlebody g', Injective (mfderiv (𝓡 3) (𝓡 4) e x)) ∧
        InjOn e (Manifold3.smoothHandlebody g') ∧ e '' Manifold3.smoothHandlebody g' = F ∧
        e '' frontier (Manifold3.smoothHandlebody g') = W.surface :=
    fun ⟨e, U, a1, a2, a3, _, a5, a6, a7, a8⟩ => ⟨e, U, a1, a2, a3, a5, a6, a7, a8⟩
  fin_cases c
  exacts [key h20, key h01, key h12]

end HandleCalculus.Trisect

end
