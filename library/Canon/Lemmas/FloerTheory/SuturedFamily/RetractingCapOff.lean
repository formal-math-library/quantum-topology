/-
A capped surface that retracts onto the open surface it comes from.
-/
import Canon.Lemmas.Surface.CapOff.Connected

/-!
# Capping off with a retraction

A connected open Riemann surface has, around every compact set, an open part in a compact
connected Riemann surface with connected complement, such that a continuous map of the whole
compact surface back to the open one is the identity on the part.  The compact surface is the
component of the double of a regular sublevel set over the component of this set, and the map is
the projection of the double.  The complement is connected as it lies between the lower sheet
with the collar above the level of the part and the closure of this union.

## Main results

* `FarFloer.Sutured.exists_capOff_retraction`: the capped surface with its retraction.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace FarFloer.Sutured

open _root_.Surface.CapOff

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A regular point is no local maximum. -/
theorem frequently_lt_of_isRegularPoint {h : S → ℝ} {p : S} (hp : IsRegularPoint h p) :
    ∃ᶠ q in 𝓝 p, h p < h q := by
  refine fun hev => hp (IsLocalMax.fderiv_eq_zero ?_)
  have hsymm : (chartAt ℂ p).symm (chartAt ℂ p p) = p :=
    (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  refine IsLocalMax.comp_continuous (f := h) (g := (chartAt ℂ p).symm) ?_
    ((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p))
  rw [hsymm]
  exact hev.mono fun q hq => le_of_not_gt hq

variable [RiemannSurface S]

/-- **Capping off a connected open surface with a retraction.** -/
theorem exists_capOff_retraction [ConnectedSpace S] [NoncompactSpace S] [SigmaCompactSpace S]
    {K : Set S} (hK : IsCompact K) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : CompactSpace Y) (_ : ConnectedSpace Y) (ι : OpenPartialHomeomorph S Y) (r : C(Y, S)),
      IsCapOff K ι ∧ ∀ p ∈ ι.source, r (ι p) = p := by
  classical
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨h, hh, hproper, hlevels⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓘(ℝ, ℂ)) (F := S)
      fun x => BoundarylessManifold.isInteriorPoint' x
  obtain ⟨p₁⟩ : Nonempty S := inferInstance
  obtain ⟨K', hK', hKK', b, hb⟩ :=
    (hK.insert p₁).exists_isConnected_superset_bddAbove hh.continuous
  have hp₁ : p₁ ∈ K' := hKK' (mem_insert _ _)
  have hbK : ∀ p ∈ K', h p ≤ b := fun p hp => hb (mem_image_of_mem h hp)
  obtain ⟨c, hbc, hc⟩ := hlevels b
  have hregc : ∀ p, h p = c → IsRegularPoint h p := fun p hp =>
    isRegularPoint_of_mfderiv_ne_zero hh (hc p hp)
  -- the values between `a` and `c` are regular
  obtain ⟨a, hba, hac, hreg⟩ :
      ∃ a, b < a ∧ a < c ∧ ∀ p, a ≤ h p → h p ≤ c → IsRegularPoint h p := by
    have hopen : IsOpen {p | IsRegularPoint h p} := isOpen_iff_mem_nhds.2 fun p hp =>
      eventually_isRegularPoint hh hp
    have hcl : IsClosed (h '' (h ⁻¹' Iic c \ {p | IsRegularPoint h p})) :=
      (((hproper c).diff hopen).image hh.continuous).isClosed
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hcl.isOpen_compl.mem_nhds (by
      rintro ⟨p, hp, hpc⟩
      exact hp.2 (hregc p hpc) : c ∈ (h '' (h ⁻¹' Iic c \ {p | IsRegularPoint h p}))ᶜ))
      (exists_lt c)
    refine ⟨(max b l + c) / 2, by linarith [le_max_left b l, max_lt hbc hl],
      by linarith [max_lt hbc hl], fun p hap hpc => ?_⟩
    by_contra hn
    exact hsub ⟨by linarith [le_max_right b l, max_lt hbc hl], hpc⟩ ⟨p, ⟨hpc, hn⟩, rfl⟩
  obtain ⟨_, _, hRZ, ι, hsrc, htgt, hιeq, hιd, hιd'⟩ := exists_double hac hh hregc (hproper c)
    (p₀ := p₁) ((hbK p₁ hp₁).trans hbc.le)
  have : LocallyConnectedSpace (Double h c) := ChartedSpace.locallyConnectedSpace ℂ _
  have hK'src : K' ⊆ ι.source := fun p hp => by
    rw [hsrc]
    exact (hbK p hp).trans_lt hba
  -- the two sheets and the projection
  let π : Double h c → S := fun x => x.1.1
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have hπc : ∀ x, h (π x) ≤ c := fun x => by
    have := x.2
    nlinarith
  let up : ↥(h ⁻¹' Iic c) → Double h c := fun p =>
    ⟨(p.1, √(c - h p.1)), Real.sq_sqrt (sub_nonneg.2 p.2)⟩
  let low : ↥(h ⁻¹' Iic c) → Double h c := fun p =>
    ⟨(p.1, -√(c - h p.1)), by rw [neg_sq]; exact Real.sq_sqrt (sub_nonneg.2 p.2)⟩
  have hup : Continuous up := (continuous_subtype_val.prodMk
    (continuous_const.sub (hh.continuous.comp continuous_subtype_val)).sqrt).subtype_mk _
  have hlow : Continuous low := (continuous_subtype_val.prodMk
    (continuous_const.sub (hh.continuous.comp continuous_subtype_val)).sqrt.neg).subtype_mk _
  have habs : ∀ x : Double h c, √(c - h (π x)) = |x.1.2| := fun x => by
    rw [← x.2, Real.sqrt_sq_eq_abs]
  have hupx : ∀ x : Double h c, 0 ≤ x.1.2 → up ⟨π x, hπc x⟩ = x := fun x hx =>
    Subtype.ext (Prod.ext rfl ((habs x).trans (abs_of_nonneg hx)))
  have hlowx : ∀ x : Double h c, x.1.2 ≤ 0 → low ⟨π x, hπc x⟩ = x := fun x hx =>
    Subtype.ext (Prod.ext rfl (by
      show -√(c - h (π x)) = x.1.2
      rw [habs x, abs_of_nonpos hx, neg_neg]))
  have hedge : ∀ p : ↥(h ⁻¹' Iic c), h p.1 = c → up p = low p := fun p hp =>
    Subtype.ext (Prod.ext rfl (by simp [up, low, hp]))
  have hsheet : ∀ {f : ↥(h ⁻¹' Iic c) → Double h c}, Continuous f → ∀ {A : Set S},
      A ⊆ h ⁻¹' Iic c → IsPreconnected A → IsPreconnected (f '' (Subtype.val ⁻¹' A)) := by
    intro f hf A hA hAc
    refine IsPreconnected.image ?_ _ hf.continuousOn
    refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rwa [image_preimage_eq_inter_range, Subtype.range_val, inter_eq_left.2 hA]
  -- the component of the sublevel set reaches its edge
  set X : Set S := connectedComponentIn (h ⁻¹' Iic c) p₁
  have hp₁c : h p₁ < c := (hbK p₁ hp₁).trans_lt hbc
  have hp₁X : p₁ ∈ X := mem_connectedComponentIn hp₁c.le
  have hXc : X ⊆ h ⁻¹' Iic c := connectedComponentIn_subset _ _
  obtain ⟨q₀, hq₀, hq₀c⟩ : ∃ q ∈ X, h q = c := by
    by_contra! hne
    have hlt : X ⊆ h ⁻¹' Iio c := fun q hq => lt_of_le_of_ne (hXc hq) (hne q hq)
    have heq : X = connectedComponentIn (h ⁻¹' Iio c) p₁ :=
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hp₁X hlt).antisymm
        (connectedComponentIn_mono p₁ fun q (hq : h q < c) => hq.le)
    have hcl : IsClosed X := closure_subset_iff_isClosed.1
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hp₁X) (closure_minimal hXc (isClosed_Iic.preimage hh.continuous)))
    have huniv : X = univ := IsClopen.eq_univ
      ⟨hcl, heq ▸ (isOpen_Iio.preimage hh.continuous).connectedComponentIn⟩ ⟨p₁, hp₁X⟩
    exact NoncompactSpace.noncompact_univ
      (huniv ▸ (hproper c).of_isClosed_subset hcl hXc)
  set x₁ := ι p₁
  have hx₁ : π x₁ = p₁ := congrArg Prod.fst (hιeq p₁ (hK'src hp₁))
  set L : Set (Double h c) := low '' (Subtype.val ⁻¹' X)
  have hLpre : IsPreconnected L := hsheet hlow hXc isPreconnected_connectedComponentIn
  have hQ : connectedComponent x₁ = π ⁻¹' X := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · refine (isPreconnected_connectedComponent.image π hπ.continuousOn).subset_connectedComponentIn
        ⟨x₁, mem_connectedComponent, hx₁⟩ ?_ (mem_image_of_mem π hx)
      rintro _ ⟨y, -, rfl⟩
      exact hπc y
    · have hunion : π ⁻¹' X = up '' (Subtype.val ⁻¹' X) ∪ L := by
        refine Subset.antisymm (fun x hx => ?_) ?_
        · exact (le_total 0 x.1.2).imp (fun ht => ⟨⟨π x, hπc x⟩, hx, hupx x ht⟩)
            fun ht => ⟨⟨π x, hπc x⟩, hx, hlowx x ht⟩
        · rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) <;> exact hp
      refine IsPreconnected.subset_connectedComponent ?_ (show π x₁ ∈ X from hx₁ ▸ hp₁X)
      rw [hunion]
      exact IsPreconnected.union _ ⟨⟨q₀, hXc hq₀⟩, hq₀, rfl⟩
        ⟨⟨q₀, hXc hq₀⟩, hq₀, (hedge _ hq₀c).symm⟩
        (hsheet hup hXc isPreconnected_connectedComponentIn) hLpre
  set Q : Opens (Double h c) := ⟨connectedComponent x₁, isOpen_connectedComponent⟩
  have : CompactSpace Q :=
    isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := x₁)).isCompact
  have : ConnectedSpace Q := Subtype.connectedSpace isConnected_connectedComponent
  have hQne : Nonempty Q := ⟨⟨x₁, mem_connectedComponent⟩⟩
  -- the lower sheet with the collar, and its closure
  set E : Set (Double h c) := L ∪ {x | π x ∈ X ∧ a < h (π x) ∧ 0 < x.1.2}
  have hEsub : E ⊆ connectedComponent x₁ \ ι.target := by
    rw [hQ, htgt]
    rintro x (⟨p, hp, rfl⟩ | ⟨hx, hxa, -⟩)
    · exact ⟨hp, fun h' => absurd h'.2 (not_lt.2 (neg_nonpos.2 (Real.sqrt_nonneg _)))⟩
    · exact ⟨hx, fun h' => absurd h'.1 (not_lt.2 hxa.le)⟩
  have hEne : low ⟨q₀, hXc hq₀⟩ ∈ L := ⟨_, hq₀, rfl⟩
  have hEpre : IsPreconnected E := by
    refine isPreconnected_of_forall (low ⟨q₀, hXc hq₀⟩) fun x hx => ?_
    rcases hx with hx | ⟨hx, hxa, hxt⟩
    · exact ⟨L, subset_union_left, hEne, hx, hLpre⟩
    set C := connectedComponentIn (h ⁻¹' Ioc a c) (π x)
    have hxC : π x ∈ C := mem_connectedComponentIn ⟨hxa, hπc x⟩
    have hCsub : C ⊆ h ⁻¹' Ioc a c := connectedComponentIn_subset _ _
    have hCX : C ⊆ X := by
      rw [show X = connectedComponentIn (h ⁻¹' Iic c) (π x) from connectedComponentIn_eq hx]
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC
        fun q hq => (hCsub hq).2
    set C₁ := closure C ∩ h ⁻¹' Icc (h (π x)) c
    have hC₁ : C₁ ⊆ C := fun q hq => by
      refine ((isPreconnected_connectedComponentIn (F := h ⁻¹' Ioc a c) (x := π x)).subset_closure
        (subset_insert q C) (insert_subset hq.1 subset_closure)).subset_connectedComponentIn
        (mem_insert_of_mem _ hxC) ?_ (mem_insert _ _)
      exact insert_subset ⟨hxa.trans_le hq.2.1, hq.2.2⟩ hCsub
    obtain ⟨q, hq, hmax⟩ := ((hproper c).of_isClosed_subset
      (isClosed_closure.inter (isClosed_Icc.preimage hh.continuous)) fun q hq => hq.2.2)
      |>.exists_isMaxOn ⟨π x, subset_closure hxC, le_rfl, hπc x⟩ hh.continuous.continuousOn
    have hqc : h q = c := by
      by_contra hne
      have hlt : h q < c := lt_of_le_of_ne hq.2.2 hne
      have hqa : a < h q := hxa.trans_le hq.2.1
      refine frequently_lt_of_isRegularPoint (hreg q hqa.le hlt.le) ?_
      have hnhds : connectedComponentIn (h ⁻¹' Ioo a c) q ∈ 𝓝 q :=
        (isOpen_Ioo.preimage hh.continuous).connectedComponentIn.mem_nhds
          (mem_connectedComponentIn ⟨hqa, hlt⟩)
      filter_upwards [hnhds] with y hy hqy
      have hyC : y ∈ C := by
        rw [show C = connectedComponentIn (h ⁻¹' Ioc a c) q from connectedComponentIn_eq (hC₁ hq)]
        exact connectedComponentIn_mono q (preimage_mono Ioo_subset_Ioc_self) hy
      exact (not_le.2 hqy) (hmax ⟨subset_closure hyC, hq.2.1.trans hqy.le, (hCsub hyC).2⟩)
    refine ⟨L ∪ up '' (Subtype.val ⁻¹' C), union_subset subset_union_left ?_, Or.inl hEne,
      Or.inr ⟨⟨π x, hπc x⟩, hxC, hupx x hxt.le⟩,
      IsPreconnected.union _ ⟨⟨q, hq.2.2⟩, hCX (hC₁ hq), rfl⟩
        ⟨⟨q, hq.2.2⟩, hC₁ hq, hedge _ hqc⟩ hLpre
        (hsheet hup (fun p hp => (hCsub hp).2) isPreconnected_connectedComponentIn)⟩
    rintro _ ⟨p, hp, rfl⟩
    rcases (hCsub hp).2.eq_or_lt with hpc | hpc
    · exact Or.inl ⟨p, hCX hp, (hedge _ hpc).symm⟩
    · exact Or.inr ⟨hCX hp, (hCsub hp).1, Real.sqrt_pos.2 (sub_pos.2 hpc)⟩
  have hclosure : connectedComponent x₁ \ ι.target ⊆ closure E := by
    rw [hQ, htgt]
    rintro x ⟨hx, hxt⟩
    rcases le_or_gt x.1.2 0 with ht | ht
    · exact subset_closure (Or.inl ⟨⟨π x, hπc x⟩, hx, hlowx x ht⟩)
    have hax : a ≤ h (π x) := not_lt.1 fun hlt => hxt ⟨hlt, ht⟩
    rcases hax.lt_or_eq with hlt | heq
    · exact subset_closure (Or.inr ⟨hx, hlt, ht⟩)
    have hxc : h (π x) < c := heq ▸ hac
    refine mem_closure_iff.2 fun N hN hxN => ?_
    have hupN : ∀ᶠ p in 𝓝 (π x), ∀ hp : h p ≤ c, up ⟨p, hp⟩ ∈ N := by
      have hev := hup.continuousAt.eventually_mem
        (hN.mem_nhds ((hupx x ht.le).symm ▸ hxN : up ⟨π x, hπc x⟩ ∈ N))
      rw [nhds_subtype, eventually_comap] at hev
      exact hev.mono fun p hp hpc => hp ⟨p, hpc⟩ rfl
    have hXev : ∀ᶠ p in 𝓝 (π x), h p < c ∧ p ∈ X := by
      filter_upwards [(isOpen_Iio.preimage hh.continuous).connectedComponentIn.mem_nhds
        (mem_connectedComponentIn (show π x ∈ h ⁻¹' Iio c from hxc))] with p hp
      refine ⟨(connectedComponentIn_subset _ _ hp : p ∈ h ⁻¹' Iio c), ?_⟩
      rw [show X = connectedComponentIn (h ⁻¹' Iic c) (π x) from connectedComponentIn_eq hx]
      exact connectedComponentIn_mono _ (preimage_mono Iio_subset_Iic_self) hp
    obtain ⟨p, hp, hpN, hpc, hpX⟩ := ((frequently_lt_of_isRegularPoint
      (hreg _ hax hxc.le)).and_eventually (hupN.and hXev)).exists
    exact ⟨up ⟨p, hpc.le⟩, hpN hpc.le,
      Or.inr ⟨hpX, heq.symm ▸ hp, Real.sqrt_pos.2 (sub_pos.2 hpc)⟩⟩
  have hconn : IsPreconnected (connectedComponent x₁ \ ι.target) :=
    hEpre.subset_closure hEsub hclosure
  -- the map into the component
  set e₀ := Q.openPartialHomeomorphSubtypeCoe hQne
  have hval : ∀ p ∈ (ι ≫ₕ e₀.symm).source, ((ι ≫ₕ e₀.symm) p).1 = ι p := fun p hp =>
    e₀.right_inv hp.2
  have htgtQ : (ι ≫ₕ e₀.symm).target = Subtype.val ⁻¹' ι.target := by
    simp [e₀]
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ι ≫ₕ e₀.symm, ⟨fun y => π y.1, hπ.comp continuous_subtype_val⟩,
    ⟨fun p hp => ?_, ?_, fun p hp => ?_, fun y hy => ?_, ?_, ?_⟩,
    fun p hp => (congrArg π (hval p hp)).trans (congrArg Prod.fst (hιeq p hp.1))⟩
  · have hp' : p ∈ K' := hKK' (mem_insert_of_mem _ hp)
    refine ⟨hK'src hp', ?_⟩
    show ι p ∈ e₀.target
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact (hK'.isPreconnected.image ι (ι.continuousOn.mono hK'src)).subset_connectedComponent
      (mem_image_of_mem _ hp₁) (mem_image_of_mem _ hp')
  · refine (hproper a).of_isClosed_subset isClosed_closure
      (closure_minimal (fun p hp => ?_) (isClosed_Iic.preimage hh.continuous))
    exact le_of_lt (show h p < a from hsrc.subset hp.1)
  · refine (mdifferentiableAt_of_comp_val ?_).mdifferentiableWithinAt
    exact ((hιd p hp.1).mdifferentiableAt (ι.open_source.mem_nhds hp.1)).congr_of_eventuallyEq
      (eventually_of_mem ((ι ≫ₕ e₀.symm).open_source.mem_nhds hp) hval)
  · rw [htgtQ] at hy
    exact (((hιd' y.1 hy).mdifferentiableAt (ι.open_target.mem_nhds hy)).comp y
      ((contMDiff_subtype_val (I := 𝓘(ℂ)) (n := ω) y).mdifferentiableAt (by simp))
      :).mdifferentiableWithinAt
  · rw [htgtQ, ← preimage_compl]
    obtain ⟨hQ₀, ht₀⟩ := hEsub (Or.inl hEne)
    refine ⟨⟨⟨_, hQ₀⟩, ht₀⟩, IsInducing.subtypeVal.isPreconnected_image.1 ?_⟩
    change IsPreconnected
      ((Subtype.val : ↥(Q : Set (Double h c)) → Double h c) '' (Subtype.val ⁻¹' ι.targetᶜ))
    rw [Subtype.image_preimage_coe, ← Set.sdiff_eq]
    exact hconn
  · have hlow₁ : low ⟨p₁, hp₁c.le⟩ ∈ connectedComponent x₁ := (hEsub (Or.inl ⟨_, hp₁X, rfl⟩)).1
    refine ⟨⟨_, hlow₁⟩, mem_interior.2 ⟨{y : Q | y.1.1.2 < 0}, fun y hy => ?_,
      isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
        continuous_const, neg_neg_of_pos (Real.sqrt_pos.2 (sub_pos.2 hp₁c))⟩⟩
    rw [htgtQ, mem_compl_iff, mem_preimage, htgt]
    exact fun h' => absurd h'.2 (not_lt.2 (le_of_lt hy))

end FarFloer.Sutured

end
