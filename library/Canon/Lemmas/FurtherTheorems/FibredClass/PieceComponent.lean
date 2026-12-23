/-
The components of the preimage of a piece of a surface are simply connected.
-/
import Canon.Lemmas.Covering.Annulus
import Canon.Lemmas.Covering.PieceCover
import Canon.Lemmas.FurtherTheorems.FibredClass.PieceEnds
import Canon.Lemmas.FurtherTheorems.FibredClass.PiecePlace

/-!
# Components of the preimage of a piece

Let `q : E → S` be a covering with simply connected components, and cut `S` along curves no power of
which is null-homotopic.  The components of the preimage of an open piece are simply connected.

## Main results

* `FurtherTheorems.FibredClass.simplyConnectedSpace_connectedComponentIn`: the components of the
  preimage of an open set whose ends have no new null-homotopic loops are simply connected.
* `Surface.IsCircleCompletion.simplyConnectedSpace_connectedComponentIn`: so are the components of
  the preimage of an open piece with essential boundary circles.
-/

open Set Topology
open scoped NNReal

namespace FurtherTheorems.FibredClass

variable {E S Γ : Type*} [TopologicalSpace E] [TopologicalSpace S] [Group Γ] [MulAction Γ E]
  {q : E → S}

/-- Let `q` be a covering with simply connected components, and `P` open.  If the loops of `W ⊆ P`
which are null-homotopic in the whole space are so in `W`, and `P \ W` is closed, then the
components of the preimage of `P` are simply connected. -/
theorem simplyConnectedSpace_connectedComponentIn [LocallyPathConnectedSpace E] [ConnectedSpace S]
    (hq : IsQuotientCoveringMap q Γ) (hE : ∀ y : E, SimplyConnectedSpace (connectedComponent y))
    {P W : Set S} (hP : IsOpen P) (hWP : W ⊆ P) (hPW : IsClosed (P \ W))
    (hloop : ∀ (w : W) (q : Path w w),
      (q.map continuous_subtype_val).Homotopic (Path.refl (w : S)) → q.Homotopic (Path.refl w))
    {y : E} (hy : q y ∈ P) : SimplyConnectedSpace (connectedComponentIn (q ⁻¹' P) y) := by
  have := hE y
  have hU : IsOpen (connectedComponent y) := isOpen_connectedComponent
  have : LocallyPathConnectedSpace (connectedComponent y) := hU.locallyPathConnectedSpace
  have hC : connectedComponentIn (q ⁻¹' range (id : S → S)) y = connectedComponent y := by
    rw [range_id, preimage_univ, connectedComponentIn_univ]
  have hcov : IsCoveringMap fun z : connectedComponent y => q z :=
    hC ▸ (isQuotientCoveringMap_component hq .id ⟨_, rfl⟩ (π := fun w => q w)
      fun _ => rfl).isCoveringMap
  have h1 := hcov.simplyConnectedSpace_connectedComponentIn hP hWP hPW hloop
    (y := ⟨y, mem_connectedComponent⟩) hy
  have h2 : Subtype.val '' connectedComponentIn ((fun z : connectedComponent y => q z) ⁻¹' P)
      ⟨y, mem_connectedComponent⟩ = connectedComponentIn (q ⁻¹' P) y := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · refine (isPreconnected_connectedComponentIn.image _
        continuous_subtype_val.continuousOn).subset_connectedComponentIn
          ⟨_, mem_connectedComponentIn hy, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact connectedComponentIn_subset ((fun z : connectedComponent y => q z) ⁻¹' P) _ hz
    · have hsub : connectedComponentIn (q ⁻¹' P) y ⊆ connectedComponent y :=
        isPreconnected_connectedComponentIn.subset_connectedComponent (mem_connectedComponentIn hy)
      have h3 : IsPreconnected
          (Subtype.val ⁻¹' connectedComponentIn (q ⁻¹' P) y : Set (connectedComponent y)) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_right.2 hsub]
        exact isPreconnected_connectedComponentIn
      exact ⟨⟨z, hsub hz⟩, h3.subset_connectedComponentIn
        (mem_connectedComponentIn (F := q ⁻¹' P) hy)
        (fun w hw => connectedComponentIn_subset (q ⁻¹' P) y hw) hz, rfl⟩
  rw [← h2]
  exact (IsEmbedding.subtypeVal.homeomorphImage _).symm.toHomotopyEquiv.simplyConnectedSpace

/-- **The pieces of the universal cover are simply connected.**  A compact piece of `S` is the
completion of an open one by circles, and no power of these circles is null-homotopic in `S`.  Then
the components of the preimage of the open piece are simply connected. -/
theorem _root_.Surface.IsCircleCompletion.simplyConnectedSpace_connectedComponentIn
    {S' Q κ : Type*} [TopologicalSpace S'] [TopologicalSpace Q] [CompactSpace Q]
    [TopologicalSpace κ] [DiscreteTopology κ] [T2Space S] [LocallyPathConnectedSpace E]
    [ConnectedSpace S] {j : S' → Q} {c : κ × Circle × ℝ≥0 → Q} (hQ : Surface.IsCircleCompletion j c)
    {e : C(Q, S)} (he : Function.Injective e) (ho : IsOpen (range (e ∘ j)))
    (hess : ∀ (k : κ) (m : ℤ), m ≠ 0 → ¬ (⟨fun z => e (c (k, z ^ m, 0)),
      e.continuous.comp (hQ.collar.continuous.comp (by fun_prop))⟩ : C(Circle, S)).Nullhomotopic)
    (hq : IsQuotientCoveringMap q Γ) (hE : ∀ y : E, SimplyConnectedSpace (connectedComponent y))
    {y : E} (hy : q y ∈ range (e ∘ j)) :
    SimplyConnectedSpace (connectedComponentIn (q ⁻¹' range (e ∘ j)) y) := by
  have hemb := e.continuous.isClosedEmbedding he
  have hec : IsEmbedding (e ∘ c) := hemb.isEmbedding.comp hQ.collar.isEmbedding
  have hej := hQ.isOpenEmbedding_comp e.continuous he ho
  let U : κ → Set (κ × Circle × ℝ≥0) := fun k => {p | p.1 = k ∧ p.2.2 ∈ Ioo 0 1}
  let W : κ → Set S := fun k => e ∘ c '' U k
  have hWo : ∀ k, IsOpen (W k) := fun k => by
    have hU : IsOpen (U k) := ((isOpen_discrete {k}).preimage continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
    convert hej.isOpenMap _ ((hQ.collar.isOpenMap _ hU).preimage hQ.interior.continuous) using 1
    refine (image_comp e c _).trans ?_
    rw [image_comp, image_preimage_eq_inter_range, inter_eq_left.2]
    rintro _ ⟨p, hp, rfl⟩
    exact hQ.apply_mem_range_iff.2 hp.2.1.ne'
  have hWd : Pairwise (Function.onFun Disjoint W) := fun k k' hk =>
    (disjoint_image_iff hec.injective).2 <|
      disjoint_left.2 fun p hp hp' => hk (hp.1.symm.trans hp'.1)
  have half : (1 / 2 : ℝ≥0) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hcl : range (e ∘ j) \ ⋃ k, W k = e '' (c '' {p | p.2.2 < 1})ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨s, rfl⟩, hs⟩
      refine ⟨j s, ?_, rfl⟩
      rintro ⟨p, hp, hps⟩
      exact hs (mem_iUnion.2 ⟨p.1, p, ⟨rfl, pos_iff_ne_zero.2
        (hQ.apply_mem_range_iff.1 (hps ▸ mem_range_self s)), hp⟩, congrArg e hps⟩)
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨s, rfl⟩ := hQ.compl_image_subset one_pos hz
      refine ⟨⟨s, rfl⟩, fun h => ?_⟩
      obtain ⟨k, p, hp, hps⟩ := mem_iUnion.1 h
      exact hz ⟨p, hp.2.2, he hps⟩
  refine FibredClass.simplyConnectedSpace_connectedComponentIn hq hE ho (W := ⋃ k, W k) ?_ ?_
    (Separation.homotopic_refl_of_collars (W := W)
      (c := fun k t => e (c (k, Circle.exp (2 * Real.pi * t), 1 / 2))) hWo hWd ?_ ?_ ?_ ?_ ?_ ?_) hy
  · exact iUnion_subset fun k => by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨s, hs⟩ := hQ.apply_mem_range_iff.2 hp.2.1.ne'
      exact ⟨s, congrArg e hs⟩
  · rw [hcl]
    exact hemb.isClosedMap _ (hQ.collar.isOpenMap _ (isOpen_Iio.preimage
      (continuous_snd.comp continuous_snd))).isClosed_compl
  · exact fun k => hec.continuous.comp (by fun_prop)
  · intro k t
    simp only [mul_add, mul_one, Circle.periodic_exp _]
  · intro k t t' h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.mk.inj (Prod.mk.inj (hec.injective h)).2).1
    exact ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' (by rw [mul_add, hm]; push_cast; ring)⟩
  · rintro k _ ⟨t, rfl⟩
    exact ⟨_, ⟨rfl, half⟩, rfl⟩
  · intro k m hm γ hγ h
    let f : ℝ≥0 → C(Circle, S) := fun s => ⟨fun z => e (c (k, z ^ (m : ℤ), s)),
      e.continuous.comp (hQ.collar.continuous.comp (by fun_prop))⟩
    have hf : (f (1 / 2)).Nullhomotopic := by
      refine (FundamentalGroup.circleLoop_homotopic_refl_iff _).1
        (Path.Homotopic.of_forall_eq (fun t => .trans ?_ (hγ t).symm) (fun t => ?_) h)
      · show e (c (k, Circle.exp (2 * Real.pi * t) ^ (m : ℤ), 1 / 2)) = _
        rw [← Circle.exp_zsmul, zsmul_eq_mul, Int.cast_natCast, mul_left_comm]
      · simp [f]
    obtain ⟨x, hx⟩ := hf
    refine hess k m (Int.natCast_ne_zero.2 hm.ne') ⟨x, .trans ⟨{
      toFun := fun p => e (c (k, p.2 ^ (m : ℤ), unitInterval.toNNReal p.1 * (1 / 2)))
      continuous_toFun := e.continuous.comp (hQ.collar.continuous.comp (by fun_prop))
      map_zero_left := fun z => ?_
      map_one_left := fun z => ?_ }⟩ hx⟩
    · simp
    · simp [f]
  · intro k
    let ρ := hec.toHomeomorph.symm
    have hρ : ∀ w : W k, e (c (ρ ⟨w, image_subset_range _ _ w.2⟩)) = w := fun w =>
      congrArg Subtype.val (hec.toHomeomorph.apply_symm_apply _)
    have hρU : ∀ w : W k, ρ ⟨w, image_subset_range _ _ w.2⟩ ∈ U k := fun w => by
      obtain ⟨p, hp, hpw⟩ := w.2
      rwa [hec.injective ((hρ w).trans hpw.symm)]
    -- the height on the way to the middle circle
    let g : unitInterval × ℝ≥0 → ℝ≥0 := fun p =>
      unitInterval.toNNReal (unitInterval.symm p.1) * p.2 + unitInterval.toNNReal p.1 * (1 / 2)
    have hg : ∀ s t, t ∈ Ioo 0 1 → g (s, t) ∈ Ioo 0 1 := fun s t ht =>
      convex_Ioo (𝕜 := ℝ≥0) 0 1 ht half zero_le zero_le
        (unitInterval.toNNReal_symm_add_toNNReal s)
    have hρc : Continuous fun w : W k => ρ ⟨w, image_subset_range _ _ w.2⟩ :=
      ρ.continuous.comp (continuous_subtype_val.subtype_mk _)
    refine ⟨fun p => ⟨e (c (k, (ρ ⟨p.2, image_subset_range _ _ p.2.2⟩).2.1,
      g (p.1, (ρ ⟨p.2, image_subset_range _ _ p.2.2⟩).2.2))), _, ⟨rfl, hg _ _ (hρU p.2).2⟩, rfl⟩,
      (e.continuous.comp (hQ.collar.continuous.comp (by fun_prop))).subtype_mk _,
      fun w => Subtype.ext (Eq.trans ?_ (hρ w)), fun w => ?_⟩
    · have h1 : (ρ ⟨w, image_subset_range _ _ w.2⟩).1 = k := (hρU w).1
      simp [g, ← h1]
    · obtain ⟨t, ht⟩ := Circle.exp_surjective (ρ ⟨w, image_subset_range _ _ w.2⟩).2.1
      refine ⟨t / (2 * Real.pi), ?_⟩
      simp [g, mul_div_cancel₀ _ Real.two_pi_pos.ne', ht]

end FurtherTheorems.FibredClass
