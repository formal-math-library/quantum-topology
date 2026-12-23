/-
A four-manifold which contains another one without a point is a connected sum.
-/
import Canon.Lemmas.Bordism.GluckCriterion.SumExists
import Canon.Lemmas.Manifold.CapEnd
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.ClosedBordisms

/-!
# Splitting off a connected summand

Let the closed four-manifold `N` without a point be embedded in the closed four-manifold `M`.  The
rest of `M`, with the end of `N` at the point, is completed by a ball to a closed manifold `X`, and
`M` is the connected sum of `N` and `X`.

## Main results

* `HandleCalculus.Gompf.exists_isSumData`: the splitting along a point.
* `HandleCalculus.Gompf.exists_isSumData_of_injOn`: the splitting along a ball.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open FurtherTheorems.StableTheory (overEuclidean overEuclideanDiffeomorph
  preserves_overEuclideanDiffeomorph overHalf overHalfDiffeomorph preserves_overHalfDiffeomorph)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {i₁ : EuclideanSpace ℝ (Fin 4) → N.carrier}
  {j₁ : N.carrier → M.carrier}

/-- **A four-manifold which contains `N` without a point is a connected sum** of `N` with a closed
four-manifold. -/
theorem exists_isSumData (hi : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i₁) (hii : Injective i₁)
    (hio : (Manifold.Orientation.euclidean 4).Preserves N.orientation i₁)
    (hj : ∀ x, x ≠ i₁ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ x)
    (hjo : ∀ x, x ≠ i₁ 0 → N.orientation.PreservesAt M.orientation j₁ x)
    (hji : InjOn j₁ {i₁ 0}ᶜ) :
    ∃ (X : ClosedFour) (i₂ : EuclideanSpace ℝ (Fin 4) → X.carrier) (j₂ : X.carrier → M.carrier),
      BordismB.IsSumData BordismB.stdOrientation X N M i₁ i₂ j₁ j₂ := by
  let inv : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := EuclideanGeometry.inversion 0 1
  have hinv0 : ∀ {v}, v ≠ 0 → inv v ≠ 0 := fun hv h =>
    hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
  have hinv : ∀ v, inv (inv v) = v := EuclideanGeometry.inversion_inversion 0 one_ne_zero
  have hi0 : ∀ {v}, v ≠ 0 → i₁ v ≠ i₁ 0 := fun hv h => hv (hii h)
  let e := overEuclideanDiffeomorph M
  let κ : EuclideanSpace ℝ (Fin 4) → (overEuclidean M).carrier := fun x => e (j₁ (i₁ (inv x)))
  have hκd : ∀ x, x ≠ 0 → IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ κ x := fun x hx =>
    (((BordismB.isLocalDiffeomorphAt_inversion_zero hx).comp _ _ (hi _)).comp _ _
      (hj _ (hi0 (hinv0 hx)))).comp _ _ (e.isLocalDiffeomorph _)
  have hκi : InjOn κ {0}ᶜ := fun x hx y hy h => by
    rw [← hinv x, hii (hji (hi0 (hinv0 hx)) (hi0 (hinv0 hy)) (e.injective h)), hinv]
  -- the rest of `M`
  have hr : (range i₁)ᶜ ⊆ {i₁ 0}ᶜ := compl_subset_compl.2 (singleton_subset_iff.2 ⟨0, rfl⟩)
  have hjc : ContinuousOn j₁ {i₁ 0}ᶜ := fun x hx =>
    (hj x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hop : ∀ V : Set N.carrier, IsOpen V → V ⊆ {i₁ 0}ᶜ → IsOpen (j₁ '' V) := fun V hV hV0 => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hj x (hV0 hx)).map_nhds_eq']
    exact image_mem_map (hV.mem_nhds hx)
  have hcl : ∀ V : Set N.carrier, IsClosed V → V ⊆ {i₁ 0}ᶜ → IsClosed (j₁ '' V) := fun V hV hV0 =>
    (hV.isCompact.image_of_continuousOn (hjc.mono hV0)).isClosed
  let W : TopologicalSpace.Opens (overEuclidean M).carrier := ⟨e.symm ⁻¹' (j₁ '' (range i₁)ᶜ)ᶜ,
    (hcl _ hi.isOpen_range.isClosed_compl hr).isOpen_compl.preimage e.symm.continuous⟩
  have hκW : ∀ x, x ≠ 0 → κ x ∈ W := fun x hx => by
    show e.symm (e (j₁ (i₁ (inv x)))) ∉ j₁ '' (range i₁)ᶜ
    rw [e.symm_apply_apply]
    rintro ⟨y, hy, h⟩
    exact hy ⟨_, (hji (hr hy) (hi0 (hinv0 hx)) h).symm⟩
  -- the points of the end
  have hpW : ∀ p ∈ W, ∀ y, y ≠ i₁ 0 → e.symm p = j₁ y → ∃ v, v ≠ 0 ∧ i₁ v = y ∧ κ (inv v) = p := by
    intro p hp y hy h
    obtain ⟨v, rfl⟩ : y ∈ range i₁ := by_contra fun hc => hp ⟨y, hc, h.symm⟩
    exact ⟨v, fun h0 => hy (congrArg i₁ h0), rfl, by
      simp only [κ, hinv, ← h, e.apply_symm_apply]⟩
  have hn : ∀ v, ‖inv v‖ = 1 / ‖v‖ := BordismB.norm_inversion_zero
  have hball : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) 1 \ {0}, 1 < ‖inv x‖ := fun x hx => by
    rw [hn, lt_div_iff₀ (norm_pos_iff.2 hx.2), one_mul]
    exact mem_ball_zero_iff.1 hx.1
  have hend : closure (κ '' (ball 0 1 \ {0})) ∩ W ⊆ κ '' {0}ᶜ := by
    have h0 : (i₁ '' ball 0 1)ᶜ ⊆ {i₁ 0}ᶜ :=
      compl_subset_compl.2 (singleton_subset_iff.2 ⟨0, mem_ball_self one_pos, rfl⟩)
    have h1 : closure (κ '' (ball 0 1 \ {0})) ⊆ e.symm ⁻¹' (j₁ '' (i₁ '' ball 0 1)ᶜ) := by
      refine closure_minimal ?_ ((hcl _ (hi.isOpenMap _ isOpen_ball).isClosed_compl h0).preimage
        e.symm.continuous)
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨i₁ (inv x), ?_, (e.symm_apply_apply _).symm⟩
      rintro ⟨y, hy, h⟩
      exact (hball x hx).not_gt (hii h ▸ mem_ball_zero_iff.1 hy)
    rintro p ⟨hp, hpW'⟩
    obtain ⟨y, hy, h⟩ := h1 hp
    obtain ⟨v, hv, -, h2⟩ := hpW p hpW' y (h0 hy) h.symm
    exact ⟨inv v, hinv0 hv, h2⟩
  have hclosed : IsClosed ((W : Set (overEuclidean M).carrier) \ κ '' (ball 0 1 \ {0})) := by
    have h0 : (i₁ '' closedBall 0 1)ᶜ ⊆ {i₁ 0}ᶜ :=
      compl_subset_compl.2 (singleton_subset_iff.2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
    have h1 : (W : Set (overEuclidean M).carrier) \ κ '' (ball 0 1 \ {0}) =
        e.symm ⁻¹' (j₁ '' (i₁ '' closedBall 0 1)ᶜ)ᶜ := by
      ext p
      refine ⟨fun ⟨hp, hpκ⟩ ⟨y, hy, h⟩ => ?_, fun hp => ⟨fun ⟨y, hy, h⟩ => ?_, ?_⟩⟩
      · obtain ⟨v, hv, rfl, h2⟩ := hpW p hp y (h0 hy) h.symm
        refine hpκ ⟨inv v, ⟨?_, hinv0 hv⟩, h2⟩
        rw [mem_ball_zero_iff, hn, div_lt_one (norm_pos_iff.2 hv)]
        exact lt_of_not_ge fun h => hy ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
      · exact hp ⟨y, fun ⟨v, _, h⟩ => hy ⟨v, h⟩, h⟩
      · rintro ⟨x, hx, rfl⟩
        refine hp ⟨i₁ (inv x), ?_, (e.symm_apply_apply _).symm⟩
        rintro ⟨y, hy, h⟩
        exact (hball x hx).not_ge (hii h ▸ mem_closedBall_zero_iff.1 hy)
    rw [h1]
    exact (hop _ ((isCompact_closedBall _ _).image
      hi.contMDiff.continuous).isClosed.isOpen_compl h0).isClosed_compl.preimage e.symm.continuous
  obtain ⟨A, h1, h2, h3, i, j, h4, h5, -, hid, hii', hjd, hjj, hjW, hκ, hor⟩ :=
    Manifold.exists_capped_orientation (W := W) (κ := κ) (fun x => hκd x x.2) hκi hκW hend
      hclosed.isCompact
  -- the orientation
  have ho : Manifold.Orientation.euclidean 4 =
    Manifold.Orientation.ofModel (𝓡 4) BordismB.stdOrientation := rfl
  obtain ⟨oA, hio', hjo'⟩ := hor (-Manifold.Orientation.euclidean 4) (overEuclidean M).orientation
    fun x hx => by
      have h1 := hi0 (hinv0 hx)
      have h2 := ((hi (inv x)).comp _ _ (hj _ h1)).comp _ _ (e.isLocalDiffeomorph _)
      have h3 := Manifold.Orientation.preservesAt_neg_neg_iff.2
        (Manifold.Orientation.PreservesAt.comp_inversion hx
          ((preserves_overEuclideanDiffeomorph M _).comp ((hjo _ h1).comp (hio (inv x))
            ((hj _ h1).mdifferentiableAt (by simp)) ((hi _).mdifferentiableAt (by simp)))
            ((e.isLocalDiffeomorph _).mdifferentiableAt (by simp))
            (((hi (inv x)).comp _ _ (hj _ h1)).mdifferentiableAt (by simp)))
          (h2.mdifferentiableAt (by simp)))
      rwa [Manifold.Orientation.neg_neg] at h3
  let X : BordismB.ClosedOrientedManifold 4 := { carrier := A, orientation := oA }
  let h := overHalfDiffeomorph X
  have hh : ∀ y, y ≠ h (i 0) → h.symm y ≠ i 0 := fun y hy h0 => hy (by
    rw [← h0, h.apply_symm_apply])
  have hj₂ : (e.symm ∘ j ∘ h.symm) '' {h (i 0)}ᶜ = (j₁ '' (range i₁)ᶜ)ᶜ := by
    have h1 : h.symm '' {h (i 0)}ᶜ = {i 0}ᶜ := Subset.antisymm (image_subset_iff.2 hh)
      fun z hz => ⟨h z, fun h0 => hz (h.injective h0), h.symm_apply_apply z⟩
    have h2 : e.symm '' (W : Set (overEuclidean M).carrier) = (j₁ '' (range i₁)ᶜ)ᶜ :=
      image_preimage_eq _ e.symm.surjective
    rw [image_comp, image_comp, h1, hjW, h2]
  refine ⟨overHalf X, h ∘ i, e.symm ∘ j ∘ h.symm, ?_⟩
  exact
    { left := hi
      left_inj := hii
      right := fun x => (hid x).comp _ _ (h.isLocalDiffeomorph _)
      right_inj := h.injective.comp hii'
      preserves := hio
      reverses := fun x => by
        have h1 := Manifold.Orientation.preservesAt_neg_neg_iff.2
          ((preserves_overHalfDiffeomorph X _).comp (hio' x)
            ((h.isLocalDiffeomorph _).mdifferentiableAt (by simp))
            ((hid x).mdifferentiableAt (by simp)))
        rwa [Manifold.Orientation.neg_neg] at h1
      smooth₁ := fun x => hj x x.2
      injOn₁ := hji
      smooth₂ := fun y => ((h.symm.isLocalDiffeomorph _).comp _ _ (hjd ⟨_, hh y y.2⟩)).comp _ _
        (e.symm.isLocalDiffeomorph _)
      injOn₂ := fun x hx y hy hxy =>
        h.symm.injective (hjj (hh x hx) (hh y hy) (e.symm.injective hxy))
      preserves₁ := hjo
      preserves₂ := fun y hy => by
        have h1 := hjd ⟨_, hh y hy⟩
        have h2 := (h.symm.isLocalDiffeomorph y)
        exact ((preserves_overEuclideanDiffeomorph M).diffeomorph_symm _).comp
          ((hjo' _ (hh y hy)).comp ((preserves_overHalfDiffeomorph X).diffeomorph_symm y)
            (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)))
          ((e.symm.isLocalDiffeomorph _).mdifferentiableAt (by simp))
          ((h2.comp _ _ h1).mdifferentiableAt (by simp))
      cover := by
        rw [comp_apply, hj₂]
        refine eq_univ_of_forall fun p => or_iff_not_imp_right.2 fun hp => ?_
        exact image_mono hr (not_not.1 hp)
      inter := by
        rw [comp_apply, hj₂]
        ext p
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hp⟩
          obtain ⟨v, rfl⟩ : y ∈ range i₁ := by_contra fun hc => hp ⟨y, hc, rfl⟩
          exact ⟨_, ⟨v, fun h0 => hy (congrArg i₁ h0), rfl⟩, rfl⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          refine ⟨⟨_, hi0 hv, rfl⟩, fun ⟨y, hy, h⟩ => hy ?_⟩
          exact ⟨v, (hji (hr hy) (hi0 hv) h).symm⟩
      glue := fun x hx => by
        simp only [comp_apply, h.symm_apply_apply]
        rw [hκ _ (hinv0 hx)]
        simp only [κ, e.symm_apply_apply]
        exact congrArg (fun z => j₁ (i₁ z)) (hinv x).symm
      map_inEnd := isEmptyElim
      map_outEnd := isEmptyElim }

/-- A positive embedding of the four-space in a manifold carries an embedding of the complement of
the centre onto the complement of a ball, which moves only points near the ball. -/
theorem exists_expansion (hi : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i₁) (hii : Injective i₁)
    (hio : (Manifold.Orientation.euclidean 4).Preserves N.orientation i₁) :
    ∃ r : N.carrier → N.carrier,
      (∀ x, x ≠ i₁ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ r x) ∧
      (∀ x, x ≠ i₁ 0 → N.orientation.PreservesAt N.orientation r x) ∧ InjOn r {i₁ 0}ᶜ ∧
      r '' {i₁ 0}ᶜ = (i₁ '' closedBall 0 (1 / 2))ᶜ ∧ ∀ x ∉ i₁ '' ball 0 2, r x = x := by
  obtain ⟨-, ρ, -, -, -, -, -, hd, ho, hi', hr, hρ, -⟩ :=
    Manifold.exists_neckShrink (n := 3) (by norm_num)
  let r : N.carrier → N.carrier := extend i₁ (i₁ ∘ ρ) id
  have h1 : ∀ v, r (i₁ v) = i₁ (ρ v) := hii.extend_apply _ _
  have h0 : ∀ x ∉ range i₁, r x = x := fun x => extend_apply' _ _ x
  have h2 : ∀ x ∉ i₁ '' ball 0 2, r x = x := fun x hx => by
    by_cases h : x ∈ range i₁
    · obtain ⟨v, rfl⟩ := h
      rw [h1, hρ v (not_lt.1 fun h => hx ⟨v, mem_ball_zero_iff.2 h, rfl⟩)]
    · exact h0 x h
  have h3 : ∀ x, x ≠ i₁ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ r x ∧
      N.orientation.PreservesAt N.orientation r x := fun x hx => by
    by_cases h : x ∈ range i₁
    · obtain ⟨v, rfl⟩ := h
      have hv : v ≠ 0 := fun h => hx (congrArg i₁ h)
      have h4 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ r (i₁ v) :=
        Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hi v) ((hd v hv).comp _ _ (hi _))
          (.of_forall h1)
      refine ⟨h4, (hio v).of_comp_right ?_ (h4.mdifferentiableAt (by simp))
        ((hi v).mdifferentiableAt (by simp))⟩
      exact ((hio (ρ v)).comp (ho v hv) ((hi _).mdifferentiableAt (by simp))
        ((hd v hv).mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (.of_forall fun v => (h1 v).symm)
    · have h4 : id =ᶠ[𝓝 x] r := by
        filter_upwards [((isCompact_closedBall _ 2).image hi.contMDiff.continuous
          |>.isClosed.isOpen_compl.mem_nhds fun h' => h (image_subset_range _ _ h'))] with y hy
        exact (h2 y fun h => hy (image_mono ball_subset_closedBall h)).symm
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ 4) N.carrier ∞).isLocalDiffeomorph x) h4,
        (N.orientation.preservesAt_id x).congr_of_eventuallyEq h4⟩
  refine ⟨r, fun x hx => (h3 x hx).1, fun x hx => (h3 x hx).2, fun x hx y hy hxy => ?_, ?_, h2⟩
  · by_cases h : x ∈ range i₁ <;> by_cases h' : y ∈ range i₁
    · obtain ⟨v, rfl⟩ := h
      obtain ⟨w, rfl⟩ := h'
      rw [h1, h1] at hxy
      rw [hi' (fun h => hx (congrArg i₁ h)) (fun h => hy (congrArg i₁ h)) (hii hxy)]
    · obtain ⟨v, rfl⟩ := h
      exact absurd ⟨ρ v, (h1 v).symm.trans (hxy.trans (h0 y h'))⟩ h'
    · obtain ⟨w, rfl⟩ := h'
      exact absurd ⟨ρ w, (h1 w).symm.trans (hxy.symm.trans (h0 x h))⟩ h
    · rwa [h0 x h, h0 y h'] at hxy
  · ext y
    by_cases h : y ∈ range i₁
    · obtain ⟨w, rfl⟩ := h
      rw [mem_compl_iff, hii.mem_set_image, ← mem_compl_iff, ← hr]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨v, rfl⟩ : x ∈ range i₁ := by_contra fun hc => hc ⟨w, h.symm.trans (h0 x hc)⟩
        exact ⟨v, fun h => hx (congrArg i₁ h), hii ((h1 v).symm.trans h)⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨i₁ v, fun h => hv (hii h), h1 v⟩
    · exact iff_of_true ⟨y, fun h' => h ⟨0, h'.symm⟩, h0 y h⟩
        fun h' => h (image_subset_range _ _ h')

/-- **A four-manifold which contains `N` without a ball is a connected sum** of `N` with a closed
four-manifold, and the sum contains `N` away from the ball as before. -/
theorem exists_isSumData_of_injOn {s : N.carrier → M.carrier}
    (hi : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ i₁) (hii : Injective i₁)
    (hio : (Manifold.Orientation.euclidean 4).Preserves N.orientation i₁)
    (hs : ∀ x ∉ i₁ '' closedBall 0 (1 / 2), IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ s x)
    (hso : ∀ x ∉ i₁ '' closedBall 0 (1 / 2), N.orientation.PreservesAt M.orientation s x)
    (hsi : InjOn s (i₁ '' closedBall 0 (1 / 2))ᶜ) :
    ∃ (X : ClosedFour) (i₂ : EuclideanSpace ℝ (Fin 4) → X.carrier) (j₁ : N.carrier → M.carrier)
      (j₂ : X.carrier → M.carrier), BordismB.IsSumData BordismB.stdOrientation X N M i₁ i₂ j₁ j₂ ∧
        (∀ x ∉ i₁ '' ball 0 2, j₁ x = s x) ∧
        j₁ '' {i₁ 0}ᶜ = s '' (i₁ '' closedBall 0 (1 / 2))ᶜ := by
  obtain ⟨r, hd, ho, hri, hr, h⟩ := exists_expansion hi hii hio
  have hr' : ∀ x, x ≠ i₁ 0 → r x ∉ i₁ '' closedBall 0 (1 / 2) := fun x hx => by
    rw [← mem_compl_iff, ← hr]
    exact mem_image_of_mem r hx
  obtain ⟨X, i₂, j₂, hX⟩ := exists_isSumData hi hii hio (j₁ := s ∘ r)
    (fun x hx => (hd x hx).comp _ _ (hs _ (hr' x hx)))
    (fun x hx => (hso _ (hr' x hx)).comp (ho x hx) ((hs _ (hr' x hx)).mdifferentiableAt (by simp))
      ((hd x hx).mdifferentiableAt (by simp)))
    fun x hx y hy hxy => hri hx hy (hsi (hr' x hx) (hr' y hy) hxy)
  exact ⟨X, i₂, s ∘ r, j₂, hX, fun x hx => congrArg s (h x hx), by rw [image_comp, hr]⟩

end HandleCalculus.Gompf
