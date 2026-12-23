/-
The height with one maximum on a superlevel set of a closed three-manifold.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.TopColumns
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.Superlevel

/-!
# The height of a superlevel

A function on a closed three-manifold with a gradient-like field gives a height with one maximum
on a regular superlevel if the critical points there are one maximum and saddles of two values.
The field of the height is the given one above a level, so the orbits which run into the saddles
are those of the given field.

## Main definitions

* `FloerTheory.BorderedSides.IsSplitHeight`: such a function.

## Main results

* `FloerTheory.BorderedSides.IsSplitHeight.exists_isTopHeight`
* `FloerTheory.BorderedSides.IsSplitHeight.connectedSpace`
* `FloerTheory.BorderedSides.exists_isCriticalPoint_tendsto_atBot_iff`,
  `exists_isCriticalPoint_tendsto_atTop_iff`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Canon

noncomputable section

namespace FloerTheory.BorderedSides

open BorderedFloer

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3}

/-- The function `g` rises along the field `X` off its critical points, and its critical points
in the superlevel `0 ≤ g` are one maximum and saddles of index one and value `low` and of index two
and value `high`, at which the field is linear in a Morse chart. -/
structure IsSplitHeight (g : M.carrier → ℝ) (X : M.carrier → EuclideanSpace ℝ (Fin 3))
    (low high : ℝ) (top : M.carrier) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
    fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier)
  /-- The lower value is positive. -/
  low_pos : 0 < low
  /-- The values are in order. -/
  low_lt : low < high
  /-- The maximum is above them. -/
  high_lt : high < g top
  /-- The maximum is below one. -/
  top_lt_one : g top < 1
  /-- The maximum is critical. -/
  critical_top : IsCriticalPoint (𝓡 3) g top
  /-- The field raises the function. -/
  differential_pos : ∀ x, ¬IsCriticalPoint (𝓡 3) g x →
    0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g x (X x)
  /-- The critical points in the superlevel. -/
  critical : ∀ x, IsCriticalPoint (𝓡 3) g x → 0 ≤ g x →
    ∃ i, ((i = 3 ∧ x = top) ∨ (i = 1 ∧ g x = low) ∨ (i = 2 ∧ g x = high ∧ x ≠ top)) ∧
      ∃ φ, IsMorseChart g x i φ ∧ ∀ y ∈ φ.source, ∀ l,
        differential (𝓡 3) (𝓡 3) φ y (X y) l = morseSign i l * φ y l

namespace IsSplitHeight

variable {g : M.carrier → ℝ} {X : M.carrier → EuclideanSpace ℝ (Fin 3)} {low high : ℝ}
  {top : M.carrier} (h : IsSplitHeight g X low high top)

include h

/-- The maximum is strict. -/
theorem lt_top {x : M.carrier} (hx : x ≠ top) : g x < g top := by
  have : Nonempty M.carrier := ⟨top⟩
  obtain ⟨m, -, hm'⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    h.contMDiff.continuous.continuousOn
  have hm : ∀ z, g z ≤ g m := fun z => hm' (mem_univ z)
  have key : ∀ y, (∀ z, g z ≤ g y) → y = top := fun y hy => by
    have hc := isCriticalPoint_of_isLocalExtr h.contMDiff BoundarylessManifold.isInteriorPoint
      (.inr (Eventually.of_forall hy) : IsLocalExtr g y)
    have ht := h.high_lt
    have hl := h.low_lt
    obtain ⟨i, hi | hi | hi, -⟩ :=
      h.critical y hc (le_trans (by linarith [h.low_pos]) (hy top))
    · exact hi.2
    · linarith [hy top, hi.2]
    · linarith [hy top, hi.2.1]
  refine lt_of_le_of_ne (key m hm ▸ hm x) fun e => hx (key x fun z => ?_)
  rw [e]
  exact key m hm ▸ hm z

/-- Zero is a regular value. -/
theorem not_isCriticalPoint {x : M.carrier} (hx : g x = 0) : ¬IsCriticalPoint (𝓡 3) g x :=
  fun hc => by
    obtain ⟨i, hi | hi | hi, -⟩ := h.critical x hc hx.ge
    · linarith [h.high_lt, h.low_lt, h.low_pos, congrArg g hi.2]
    · linarith [h.low_pos, hi.2]
    · linarith [h.low_pos, h.low_lt, hi.2.1]

variable {L N : BordismB.ClosedOrientedManifold 2} {W : BordismB L N} {j : W.carrier → M.carrier}
  {ε : ℝ} (hW : IsSuperlevel g W j ε)

include hW

/-- Off the level the critical points of the restriction are those of the function. -/
theorem isCriticalPoint_comp_iff {w : W.carrier} (hw : 0 < g (j w)) :
    IsCriticalPoint (𝓡∂ 3) (g ∘ j) w ↔ IsCriticalPoint (𝓡 3) g (j w) :=
  MorseTransfer.isCriticalPoint_comp_iff (hW.isLocalDiffeomorphAt w hw)
    (h.contMDiff.mdifferentiableAt (by simp))

/-- **The height of the superlevel.** -/
theorem exists_isTopHeight :
    ∃ (v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q) (δ a : ℝ) (t : W.carrier),
      j t = top ∧ δ ≤ a ∧ a < low ∧ IsTopHeight W (g ∘ j) v δ low high t ∧
      ∀ w, a ≤ g (j w) → differential (𝓡∂ 3) (𝓡 3) j w (v w) = X (j w) := by
  have hlow := h.low_pos
  obtain ⟨δ, hδ, hδε, hδlow⟩ : ∃ δ, 0 < δ ∧ 2 * δ < ε ∧ 2 * δ < low := by
    have hm := lt_min hW.width_pos hlow
    exact ⟨min ε low / 4, by positivity, by linarith [min_le_left ε low],
      by linarith [min_le_right ε low]⟩
  obtain ⟨κ, hκs, hκ01, hκ0, hκ1⟩ : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧
      (∀ s, κ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, s ≤ δ → κ s = 0) ∧ ∀ s, 2 * δ ≤ s → κ s = 1 :=
    ⟨fun s => Real.smoothTransition ((s - δ) / δ),
      Real.smoothTransition.contDiff.comp (by fun_prop),
      fun s => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      fun s hs => Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
      fun s hs => Real.smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ hδ]; linarith)⟩
  set Y : ∀ q : EuclideanHalfSpace 1 × L.carrier, TangentSpace ((𝓡∂ 1).prod (𝓡 2)) q := fun q =>
    ((EuclideanSpace.single 0 1, 0) : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) q)
  set C := Manifold.pushField ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) W.inCollar Y
  set P := VectorField.mpullback (𝓡∂ 3) (𝓡 3) j (fun z => (X z : TangentSpace (𝓡 3) z))
  set v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q := fun w =>
    κ (g (j w)) • P w + (1 - κ (g (j w))) • C w
  have hgj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (g ∘ j) := h.contMDiff.comp hW.contMDiff
  have hnonneg : ∀ w, 0 ≤ g (j w) := fun w => by
    have h' : j w ∈ {x | 0 ≤ g x} := hW.range_eq ▸ mem_range_self w
    exact h'
  have hC : ∀ w, g (j w) < ε → ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, C q⟩ : TangentBundle (𝓡∂ 3) W.carrier)) w := fun w hw => by
    obtain ⟨q, -, rfl⟩ := hW.exists_inCollar w hw
    exact (Manifold.contMDiffOn_pushField W.injective_inCollar W.isLocalDiffeomorph_inCollar
      isOpen_univ Manifold.contMDiff_halfLine_unitField.contMDiffOn).contMDiffAt
        ((W.isLocalDiffeomorph_inCollar.isOpenMap _ isOpen_univ).mem_nhds ⟨q, mem_univ _, rfl⟩)
  have hP : ∀ w, 0 < g (j w) → ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, P q⟩ : TangentBundle (𝓡∂ 3) W.carrier)) w := fun w hw => by
    have hl := hW.isLocalDiffeomorphAt w hw
    exact ContMDiffAt.mpullback_vectorField_preimage (h.contMDiff_field (j w)) hl.contMDiffAt
      ⟨hl.mfderivToContinuousLinearEquiv (by simp),
        hl.mfderivToContinuousLinearEquiv_coe (by simp)⟩ le_rfl
  have hjP : ∀ {w}, 0 < g (j w) →
      differential (𝓡∂ 3) (𝓡 3) j w (P w) = X (j w) := fun {w} hw => by
    have hl := hW.isLocalDiffeomorphAt w hw
    set A := hl.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    show mfderiv (𝓡∂ 3) (𝓡 3) j w ((mfderiv (𝓡∂ 3) (𝓡 3) j w).inverse (X (j w))) = _
    rw [← show (A : _ →L[ℝ] _) = mfderiv (𝓡∂ 3) (𝓡 3) j w from
      hl.mfderivToContinuousLinearEquiv_coe (by simp), ContinuousLinearMap.inverse_equiv]
    exact A.apply_symm_apply _
  have hvP : ∀ {w}, 2 * δ ≤ g (j w) → v w = P w := fun {w} hw => by simp [v, hκ1 _ hw]
  have hPdg : ∀ {w}, 0 < g (j w) → ¬IsCriticalPoint (𝓡∂ 3) (g ∘ j) w →
      0 < differential (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ j) w (P w) := fun {w} hw hwc => by
    have hl := hW.isLocalDiffeomorphAt w hw
    rw [show differential (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ j) w = (differential (𝓡 3) 𝓘(ℝ, ℝ) g (j w)).comp
        (differential (𝓡∂ 3) (𝓡 3) j w) from
      mfderiv_comp w (h.contMDiff.mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))]
    show 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) g (j w) (differential (𝓡∂ 3) (𝓡 3) j w (P w))
    rw [hjP hw]
    exact h.differential_pos _ fun hc => hwc ((h.isCriticalPoint_comp_iff hW hw).2 hc)
  have hCdg : ∀ {w}, g (j w) < ε →
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ j) w (C w)) = 1 := fun {w} hw => by
    obtain ⟨q, hq, rfl⟩ := hW.exists_inCollar w hw
    simp only [C, Manifold.pushField_apply W.injective_inCollar]
    refine Manifold.mfderiv_apply_mfderiv_unitField (a := 0) (σ := 1)
      ((W.isLocalDiffeomorph_inCollar q).contMDiffAt.mdifferentiableAt (by simp))
      (hgj.mdifferentiable (by simp) _) ?_
    filter_upwards [(isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const).mem_nhds (show q.1.1 0 < ε by rw [hq]; exact hw)] with q' hq'
    show g (j (W.inCollar q')) = 0 + 1 * q'.1.1 0
    rw [hW.apply_inCollar q' hq', zero_add, one_mul]
  have hcrit : ∀ {w}, IsCriticalPoint (𝓡∂ 3) (g ∘ j) w →
      2 * δ < g (j w) ∧ IsCriticalPoint (𝓡 3) g (j w) := fun {w} hw => by
    rcases (hnonneg w).eq_or_lt with h0 | h0
    · have h1 := hCdg (w := w) (h0 ▸ hW.width_pos)
      rw [hw.2] at h1
      exact absurd h1 (zero_lt_one' ℝ).ne
    have hc := (h.isCriticalPoint_comp_iff hW h0).1 hw
    refine ⟨?_, hc⟩
    obtain ⟨i, hi | hi | hi, -⟩ := h.critical _ hc (hnonneg w)
    · linarith [h.high_lt, h.low_lt, congrArg g hi.2]
    · linarith [hi.2]
    · linarith [h.low_lt, hi.2.1]
  obtain ⟨t, ht⟩ : top ∈ range j :=
    hW.range_eq ▸ (show 0 ≤ g top by linarith [h.high_lt, h.low_lt])
  refine ⟨v, δ, 2 * δ, t, ht, by linarith, hδlow, ⟨hδ, hgj, fun w => ?_,
    fun q hq => hW.apply_inCollar q (hq.trans (by linarith)),
    fun q hq => ?_, fun w hw => not_lt.1 fun hlt => hw ?_, by linarith, h.low_lt,
    (by rw [comp_apply, ht]; exact h.high_lt), (by rw [comp_apply, ht]; exact h.top_lt_one),
    fun w hw => ?_, ?_, fun w hw => ?_, fun w hw => ?_⟩, fun w hw => ?_⟩
  · show ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) W.carrier)) w
    by_cases hw0 : g (j w) < δ
    · refine (hC w (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hgj.continuous continuous_const).mem_nhds hw0] with y hy
      simp [v, hκ0 _ (le_of_lt (show g (j y) < δ from hy))]
    by_cases hwb : 2 * δ < g (j w)
    · refine (hP w (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const hgj.continuous).mem_nhds hwb] with y hy
      simp [hvP (le_of_lt (show 2 * δ < g (j y) from hy))]
    · exact (((hκs.contMDiff.comp hgj) w).smul_section
        (hP w (by linarith [not_lt.1 hw0]))).add_section
          (((contMDiff_const.sub (hκs.contMDiff.comp hgj)) w).smul_section
            (hC w (by linarith [not_lt.1 hwb])))
  · have e := hW.apply_inCollar q (hq.trans (by linarith))
    show κ _ • P _ + (1 - κ _) • C (W.inCollar q) = _
    rw [hκ0 _ (e.symm ▸ hq.le), zero_smul, sub_zero, one_smul, zero_add]
    exact Manifold.pushField_apply W.injective_inCollar Y q
  · have hlt' : g (j w) < δ := hlt
    obtain ⟨p, hp, hpw⟩ := hW.exists_inCollar w (hlt'.trans (by linarith))
    exact ⟨p, show p.1.1 0 < δ from hp ▸ hlt', hpw⟩
  · show g (j w) < g (j t)
    rw [ht]
    exact h.lt_top fun e => hw (hW.injective (e.trans ht.symm))
  · refine (h.isCriticalPoint_comp_iff hW ?_).2 (ht.symm ▸ h.critical_top)
    rw [ht]
    linarith [h.high_lt, h.low_lt]
  · simp only [v, map_add, map_smul]
    show 0 < κ (g (j w)) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ j) w (P w)) +
      (1 - κ (g (j w))) * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ j) w (C w))
    obtain ⟨h0, h1⟩ := hκ01 (g (j w))
    rcases lt_or_ge (g (j w)) (2 * δ) with hb | hb
    · rw [hCdg (hb.trans hδε)]
      rcases le_or_gt (g (j w)) δ with h4 | h4
      · rw [hκ0 _ h4]
        linarith
      · have hp : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ j) w (P w)) :=
          hPdg (hδ.trans h4) hw
        rcases h0.eq_or_lt with hk | hk
        · rw [← hk]
          linarith
        · nlinarith [mul_pos hk hp]
    · have hp : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (g ∘ j) w (P w)) :=
        hPdg (show 0 < g (j w) by linarith) hw
      rw [hκ1 _ hb]
      linarith
  · obtain ⟨hwa, hwc⟩ := hcrit hw
    have hw0 : 0 < g (j w) := by linarith
    have hl := hW.isLocalDiffeomorphAt w hw0
    refine ⟨(hW.pos_iff w).1 hw0, show δ < g (j w) by linarith, ?_⟩
    obtain ⟨i, hi, χ, hχ, hlin⟩ := h.critical _ hwc hw0.le
    set e := hl.localInverse.symm.toOpenPartialHomeomorph
    have hej : ∀ y ∈ e.source, e y = j y := fun y hy => by
      have h1 := hl.localInverse_right_inv (e.map_source hy)
      rwa [show hl.localInverse (e y) = y from e.left_inv hy, eq_comm] at h1
    set φ := (e.trans χ).restrOpen {y | 2 * δ < g (j y)}
      (isOpen_lt continuous_const hgj.continuous)
    refine ⟨i, ?_, φ, ⟨⟨hl.localInverse_mem_target, ?_⟩, hwa⟩, ?_, ?_, ?_,
      fun y hy => ⟨?_, fun l => ?_⟩⟩
    · exact hi.imp (And.imp_right fun e => hW.injective (e.trans ht.symm))
        (Or.imp id (And.imp_right (And.imp_right fun hne e => hne (e ▸ ht))))
    · show e w ∈ χ.source
      rw [hej w hl.localInverse_mem_target]
      exact hχ.2.1
    · show χ (e w) = 0
      rw [hej w hl.localInverse_mem_target]
      exact hχ.2.2.1
    · exact (contMDiffOn_of_mem_maximalAtlas hχ.1).comp
        (hl.localInverse.contMDiffOn_invFun.mono fun y hy => hy.1.1) fun y hy => hy.1.2
    · exact hl.localInverse.contMDiffOn_toFun.comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hχ.1).mono fun y hy => hy.1.1) fun y hy => hy.1.2
    · show g (j y) = g (j w) + ∑ l, morseSign i l * χ (e y) l ^ 2
      rw [← hej y hy.1.1]
      exact hχ.2.2.2 _ hy.1.2
    · have hyb : 2 * δ < g (j y) := hy.2
      have hy0 : 0 < g (j y) := by linarith
      have hyj : j y ∈ χ.source := hej y hy.1.1 ▸ hy.1.2
      have hφe : φ =ᶠ[𝓝 y] χ ∘ j := by
        filter_upwards [e.open_source.mem_nhds hy.1.1] with z hz
        show χ (e z) = χ (j z)
        rw [hej z hz]
      rw [hvP hyb.le, show differential (𝓡∂ 3) (𝓡 3) φ y =
        differential (𝓡∂ 3) (𝓡 3) (χ ∘ j) y from hφe.mfderiv_eq]
      have hχd := ((contMDiffOn_of_mem_maximalAtlas hχ.1).contMDiffAt
        (χ.open_source.mem_nhds hyj)).mdifferentiableAt (by simp)
      rw [show differential (𝓡∂ 3) (𝓡 3) (χ ∘ j) y = (differential (𝓡 3) (𝓡 3) χ (j y)).comp
          (differential (𝓡∂ 3) (𝓡 3) j y) from
        mfderiv_comp y hχd ((hW.isLocalDiffeomorphAt y hy0).mdifferentiableAt (by simp)),
        show φ y = χ (j y) from hφe.eq_of_nhds]
      show differential (𝓡 3) (𝓡 3) χ (j y) (differential (𝓡∂ 3) (𝓡 3) j y (P y)) l = _
      rw [hjP hy0]
      exact hlin _ hyj l
  · rw [hvP hw]
    exact hjP (by linarith)

/-- **The superlevel is connected**: every component contains the maximum. -/
theorem connectedSpace : ConnectedSpace W.carrier := by
  obtain ⟨t, ht⟩ : top ∈ range j :=
    hW.range_eq ▸ (show 0 ≤ g top by linarith [h.high_lt, h.low_lt, h.low_pos])
  have hgj : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (g ∘ j) := h.contMDiff.comp hW.contMDiff
  have key : ∀ K : Set W.carrier, IsClopen K → K.Nonempty → t ∈ K := fun K hK hne => by
    obtain ⟨w, hwK, hmax⟩ := hK.1.isCompact.exists_isMaxOn hne hgj.continuous.continuousOn
    have hloc : IsLocalMax (g ∘ j) w := mem_of_superset (hK.2.mem_nhds hwK) hmax
    have h0 : 0 < g (j w) := by
      have hnn : 0 ≤ g (j w) := by
        have h' : j w ∈ {x | 0 ≤ g x} := hW.range_eq ▸ mem_range_self w
        exact h'
      refine hnn.lt_of_ne fun h0 => ?_
      obtain ⟨⟨r, y⟩, hr, hry⟩ := hW.exists_inCollar w (h0 ▸ hW.width_pos)
      have hγ : Continuous fun s => W.inCollar (Manifold.halfLineMk s, y) :=
        W.continuous_inCollar.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)
      have hγ0 : W.inCollar (Manifold.halfLineMk 0, y) = w := by
        rw [← hry, show Manifold.halfLineMk 0 = r from
          (congrArg Manifold.halfLineMk (hr.trans h0.symm)).symm.trans
            (Manifold.halfLineMk_coord r)]
      obtain ⟨s, ⟨hsK, hsε⟩, hs⟩ := ((eventually_nhdsWithin_of_eventually_nhds
        ((hγ.continuousAt.eventually (hK.2.mem_nhds
          (show W.inCollar (Manifold.halfLineMk 0, y) ∈ K by rwa [hγ0]))).and
          (eventually_lt_nhds hW.width_pos))).and
        (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi 0)).exists
      have hc : (Manifold.halfLineMk s).1 0 = s :=
        Manifold.halfLineCoord_mk_of_nonneg (le_of_lt (mem_Ioi.1 hs))
      have h1 : g (j (W.inCollar (Manifold.halfLineMk s, y))) ≤ g (j w) := hmax hsK
      rw [hW.apply_inCollar _ (by rw [hc]; exact hsε), hc, ← h0] at h1
      exact (mem_Ioi.1 hs).not_ge h1
    have hc := (h.isCriticalPoint_comp_iff hW h0).1 (isCriticalPoint_of_isLocalExtr hgj
      ((hW.pos_iff w).1 h0) (.inr hloc))
    obtain ⟨i, hi, χ, hχ, -⟩ := h.critical _ hc h0.le
    have hl := hW.isLocalDiffeomorphAt w h0
    have hmax' : IsLocalMax g (j w) := by
      have h1 : Tendsto hl.localInverse (𝓝 (j w)) (𝓝 w) := by
        have := hl.localInverse_contMDiffAt.continuousAt.tendsto
        rwa [hl.localInverse_left_inv hl.localInverse_mem_target] at this
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source,
        h1.eventually hloc] with y hy hy'
      rwa [comp_apply, comp_apply, hl.localInverse_right_inv hy] at hy'
    rcases hi with ⟨-, hi⟩ | hi
    · exact hW.injective (hi.trans ht.symm) ▸ hwK
    have hi3 : i < 3 := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    -- a saddle is no local maximum
    set u : ℝ → E3 := fun s => EuclideanSpace.single ⟨i, hi3⟩ s
    have hu0 : u 0 = 0 := by simp [u]
    have hmem : (0 : E3) ∈ χ.target := hχ.2.2.1 ▸ χ.map_source hχ.2.1
    have hus : Continuous u := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_) |>.congr fun s => rfl
      by_cases hl : l = ⟨i, hi3⟩
      · subst hl; simpa using continuous_id'
      · simpa [hl] using continuous_const
    have h2 : Tendsto (fun s => χ.symm (u s)) (𝓝 0) (𝓝 (j w)) := by
      have := ((χ.continuousAt_symm (hu0.symm ▸ hmem)).comp (f := u) hus.continuousAt).tendsto
      rwa [comp_apply, hu0, ← hχ.2.2.1, χ.left_inv hχ.2.1] at this
    obtain ⟨s, ⟨hs1, hs2⟩, hs⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      ((h2.eventually hmax').and (hus.continuousAt.eventually
        (χ.open_target.mem_nhds (hu0.symm ▸ hmem))))).and
      (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi 0)).exists
    rw [hχ.2.2.2 _ (χ.map_target hs2), χ.right_inv hs2,
      Finset.sum_eq_single (⟨i, hi3⟩ : Fin 3) (fun l _ hl => by simp [u, hl]) (by simp)] at hs1
    simp [u, morseSign] at hs1
    nlinarith [show (0 : ℝ) < s from hs]
  have : Nonempty W.carrier := ⟨t⟩
  have : PreconnectedSpace W.carrier := preconnectedSpace_iff_clopen.2 fun K hK => by
    by_contra hne
    rw [not_or] at hne
    exact (key Kᶜ hK.compl (nonempty_compl.2 hne.2)) (key K hK (nonempty_iff_ne_empty.2 hne.1))
  exact ⟨inferInstance⟩

end IsSplitHeight

section Orbits

variable {g : M.carrier → ℝ} {X : M.carrier → EuclideanSpace ℝ (Fin 3)} {low high c a δ : ℝ}
  {L N : BordismB.ClosedOrientedManifold 2} {W : BordismB L N} {j : W.carrier → M.carrier}
  {ε : ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {top : W.carrier} {top' : M.carrier}
  {Θ : ℝ → W.carrier → W.carrier} {G : ℝ → M.carrier → M.carrier}
  (h : IsSplitHeight g X low high top') (hW : IsSuperlevel g W j ε)
  (F : IsMiddleFlow W (g ∘ j) v δ low high top c v' Θ) (hδa : δ ≤ a) (hal : a < low)
  (hX : ∀ w, a ≤ g (j w) → differential (𝓡∂ 3) (𝓡 3) j w (v w) = X (j w))
  (hG : IsFlowOf G X)

include h hW F hδa hX hG in
/-- While the height is at least `a` the orbits are those of the field of the manifold. -/
private theorem flow_eq (w : W.carrier) {l r : ℝ} (h0 : (0 : ℝ) ∈ Ioo l r)
    (ha : ∀ s ∈ Ioo l r, a ≤ g (j (Θ s w))) {s : ℝ} (hs : s ∈ Ioo l r) :
    j (Θ s w) = G s (j w) := by
  have hδ := F.height.pos
  have : IsManifold (𝓡 3) 1 M.carrier := .of_le (n := ∞) (by simp)
  have hγ : IsMIntegralCurveOn (I := 𝓡 3) (fun s => j (Θ s w))
      (fun y => (X y : TangentSpace (𝓡 3) y)) (Ioo l r) := fun t ht => by
    have hq := ha t ht
    have hc := (hW.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (F.flow.isMIntegralCurve w t)
    refine (hc.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
    show differential (𝓡∂ 3) (𝓡 3) j (Θ t w) ((1 : ℝ) • v' (Θ t w)) = (1 : ℝ) • X (j (Θ t w))
    rw [one_smul, one_smul, F.eq_field _ (show δ / 4 ≤ g (j (Θ t w)) by linarith), hX _ hq]
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0
    (h.contMDiff_field.of_le (by simp)) hγ ((hG.isIntegralCurve (j w)).isMIntegralCurveOn _)
    (by simp only [F.flow.map_zero, hG.map_zero]) hs

include h hG in
/-- The function is monotone along the orbits of the manifold. -/
private theorem monotone_height (x : M.carrier) : Monotone fun t => g (G t x) := by
  refine monotone_of_hasDerivAt_nonneg
    (fun t => hG.hasDerivAt_comp (h.contMDiff.mdifferentiable (by simp)) x t) fun t => ?_
  by_cases hc : IsCriticalPoint (𝓡 3) g (G t x)
  · have hz : differential (𝓡 3) 𝓘(ℝ, ℝ) g (G t x) = 0 := hc.2
    rw [hz]
    exact le_of_eq rfl
  · exact (h.differential_pos _ hc).le

include F in
/-- The height is monotone along the flow. -/
private theorem monotone_height_middle (w : W.carrier) :
    Monotone fun t => g (j (Θ t w)) := fun s t hst => by
  have h1 := F.flow.monotone_height w hst
  simpa using h1

include h hW in
/-- A critical point of positive value is the image of one. -/
private theorem exists_eq_of_isCriticalPoint {q : M.carrier} (hq : IsCriticalPoint (𝓡 3) g q)
    (hq0 : 0 < g q) : ∃ p, j p = q ∧ IsCriticalPoint (𝓡∂ 3) (g ∘ j) p := by
  obtain ⟨p, rfl⟩ : q ∈ range j := hW.range_eq ▸ hq0.le
  exact ⟨p, rfl, (h.isCriticalPoint_comp_iff hW hq0).2 hq⟩

include h hW F hδa hal hX hG

/-- **The points from the lower saddles** are the same for the two flows. -/
theorem exists_isCriticalPoint_tendsto_atBot_iff {w : W.carrier} (hw : g (j w) = c) :
    (∃ p, IsCriticalPoint (𝓡∂ 3) (g ∘ j) p ∧ g (j p) = low ∧
      Tendsto (fun t => Θ t w) atBot (𝓝 p)) ↔
    ∃ q, IsCriticalPoint (𝓡 3) g q ∧ g q = low ∧
      Tendsto (fun t => G t (j w)) atBot (𝓝 q) := by
  have hc := F.mem.1
  have hlow := h.low_pos
  have hmono := monotone_height_middle F w
  have hcont : Continuous fun t => g (j (Θ t w)) :=
    (h.contMDiff.comp hW.contMDiff).continuous.comp
      (F.flow.continuous_flow.comp (continuous_id.prodMk continuous_const))
  have hall : (∀ t, a ≤ g (j (Θ t w))) → ∀ t, j (Θ t w) = G t (j w) := fun hh t =>
    flow_eq h hW F hδa hX hG w (l := -|t| - 1) (r := |t| + 1)
      ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩ (fun s _ => hh s)
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  constructor
  · rintro ⟨p, hp, hpl, hpt⟩
    have hlim : Tendsto (fun t => g (j (Θ t w))) atBot (𝓝 low) :=
      hpl ▸ ((h.contMDiff.comp hW.contMDiff).continuous.tendsto p).comp hpt
    have heq := hall fun t => hal.le.trans (hmono.le_of_tendsto hlim t)
    exact ⟨j p, (h.isCriticalPoint_comp_iff hW (by linarith)).1 hp, hpl,
      ((hW.contMDiff.continuous.tendsto p).comp hpt).congr heq⟩
  · rintro ⟨q, hq, hql, hqt⟩
    have hlim : Tendsto (fun t => g (G t (j w))) atBot (𝓝 low) :=
      hql ▸ (h.contMDiff.continuous.tendsto q).comp hqt
    have habove : ∀ t, a ≤ g (j (Θ t w)) := fun t => not_lt.1 fun ht => by
      have h0 : g (j (Θ 0 w)) = c := by rw [F.flow.map_zero, hw]
      obtain ⟨s, -, hs : g (j (Θ s w)) = (a + low) / 2⟩ :=
        intermediate_value_uIcc (a := t) (b := (0 : ℝ)) hcont.continuousOn
        (show (a + low) / 2 ∈ uIcc (g (j (Θ t w))) (g (j (Θ 0 w))) by
          rw [h0]; exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩))
      obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually
        (eventually_gt_nhds (show a < g (j (Θ s w)) by rw [hs]; linarith)))
      have hs0 : s ≤ 0 := not_lt.1 fun hpos => by
        have h1 := hmono hpos.le
        simp only [F.flow.map_zero, hw] at h1
        linarith
      have h1 := flow_eq h hW F hδa hX hG w (l := s - η) (r := 1) ⟨by linarith, one_pos⟩
        (fun r hr => ?_) (s := s) ⟨by linarith, by linarith⟩
      · have h2 : low ≤ g (G s (j w)) := (monotone_height h hG (j w)).le_of_tendsto hlim s
        rw [← h1, hs] at h2
        linarith
      · rcases le_or_gt s r with hsr | hsr
        · refine le_trans ?_ (hmono hsr)
          show a ≤ g (j (Θ s w))
          linarith
        · refine (hnear ?_).le
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hr.1]
    obtain ⟨p, rfl, hp⟩ := exists_eq_of_isCriticalPoint h hW hq (hql ▸ hlow)
    refine ⟨p, hp, hql, (hW.contMDiff.continuous.isClosedEmbedding
      hW.injective).isEmbedding.tendsto_nhds_iff.2 ?_⟩
    exact hqt.congr fun t => (hall habove t).symm

/-- **The points into the upper saddles** are the same for the two flows. -/
theorem exists_isCriticalPoint_tendsto_atTop_iff {w : W.carrier} (hw : g (j w) = c) :
    (∃ p, IsCriticalPoint (𝓡∂ 3) (g ∘ j) p ∧ g (j p) = high ∧
      Tendsto (fun t => Θ t w) atTop (𝓝 p)) ↔
    ∃ q, IsCriticalPoint (𝓡 3) g q ∧ g q = high ∧
      Tendsto (fun t => G t (j w)) atTop (𝓝 q) := by
  have hc := F.mem.1
  have hh0 : 0 < high := h.low_pos.trans h.low_lt
  have hmono := monotone_height_middle F w
  have hcont : Continuous fun t => g (j (Θ t w)) :=
    (h.contMDiff.comp hW.contMDiff).continuous.comp
      (F.flow.continuous_flow.comp (continuous_id.prodMk continuous_const))
  obtain ⟨η, hη, hnear⟩ := Metric.eventually_nhds_iff.1 (hcont.continuousAt.eventually
    (eventually_gt_nhds (show a < g (j (Θ 0 w)) by rw [F.flow.map_zero, hw]; linarith)))
  have heq : ∀ᶠ t in atTop, j (Θ t w) = G t (j w) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine flow_eq h hW F hδa hX hG w (l := -η) (r := t + 1) ⟨by linarith, by linarith⟩
      (fun r hr => ?_) ⟨by linarith, by linarith⟩
    rcases le_or_gt 0 r with h0r | h0r
    · refine le_trans ?_ (hmono h0r)
      show a ≤ g (j (Θ 0 w))
      rw [F.flow.map_zero, hw]
      linarith
    · refine (hnear ?_).le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1]
  constructor
  · rintro ⟨p, hp, hph, hpt⟩
    exact ⟨j p, (h.isCriticalPoint_comp_iff hW (hph ▸ hh0)).1 hp, hph,
      ((hW.contMDiff.continuous.tendsto p).comp hpt).congr' heq⟩
  · rintro ⟨q, hq, hqh, hqt⟩
    obtain ⟨p, rfl, hp⟩ := exists_eq_of_isCriticalPoint h hW hq (hqh ▸ hh0)
    exact ⟨p, hp, hqh, (hW.contMDiff.continuous.isClosedEmbedding
      hW.injective).isEmbedding.tendsto_nhds_iff.2 (hqt.congr' (heq.mono fun t ht => ht.symm))⟩

end Orbits

end FloerTheory.BorderedSides

end
