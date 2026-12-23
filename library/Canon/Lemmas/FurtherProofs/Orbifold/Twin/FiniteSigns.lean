/-
Signs of closed curves in a compact set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Signs

/-!
# Finitely many signs

Signs of the closed curves in an open part of a manifold are determined by finitely many loops, as
long as the curves stay in a compact set: such a curve is a product of these loops, up to homotopy.

## Main result

* `FurtherProofs.Orbifold.exists_isSign_eqOn`: among enough signs two agree.
-/

open scoped Manifold ContDiff Topology
open Set FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {R K : Set M}
  {χ : (ℝ → M) → ℝ} {S : Type*} [TopologicalSpace S] {x y z : S → M} {c d : S → ℝ → M}

/-- A continuous family of flat paths in `R` from `x s` to `y s`. -/
private structure IsFamily (R : Set M) (x y : S → M) (c : S → ℝ → M) : Prop where
  continuous : Continuous fun s : S × ℝ => c s.1 s.2
  isFlatPath s : IsFlatPath (x s) (y s) (c s)
  range_subset s : range (c s) ⊆ R

namespace IsFamily

private theorem trans (hc : IsFamily R x y c) (hd : IsFamily R y z d) :
    IsFamily R x z fun s => composite (c s) (d s) where
  continuous := by
    have h1 (r : ℝ) : Continuous fun s : S × ℝ => (s.1, 6 * s.2 - r) := by fun_prop
    refine (hc.continuous.comp (h1 2)).if_le (hd.continuous.comp (h1 3)) continuous_snd
      continuous_const fun s hs => ?_
    simp only [Function.comp_apply]
    rw [(hc.isFlatPath _).2.2 _ (by norm_num [hs]), (hd.isFlatPath _).2.1 _ (by norm_num [hs])]
  isFlatPath s := isFlatPath_composite (hc.isFlatPath s) (hd.isFlatPath s)
  range_subset s := (range_composite (hc.isFlatPath s) (hd.isFlatPath s)).trans_subset
    (union_subset (hc.range_subset s) (hd.range_subset s))

private theorem symm (hc : IsFamily R x y c) : IsFamily R y x fun s t => c s (1 - t) where
  continuous := hc.continuous.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))
  isFlatPath s := (hc.isFlatPath s).symm
  range_subset s := (range_comp_subset_range (fun t => 1 - t) (c s)).trans (hc.range_subset s)

/-- The beginnings of the paths. -/
private theorem stop (hc : IsFamily R x y c) {f : S → ℝ} (hf : Continuous f) :
    IsFamily R x (fun s => c s (f s)) fun s t => c s (f s * flatTime t) where
  continuous := hc.continuous.comp (continuous_fst.prodMk ((hf.comp continuous_fst).mul
    (contDiff_flatTime.continuous.comp continuous_snd)))
  isFlatPath s := ⟨(hc.isFlatPath s).1.comp (contDiff_const.mul contDiff_flatTime).contMDiff,
    fun t ht => by simp [flatTime_early ht, (hc.isFlatPath s).2.1 0 (by norm_num)],
    fun t ht => by simp [flatTime_late ht]⟩
  range_subset s := (range_comp_subset_range (fun t => f s * flatTime t) (c s)).trans
    (hc.range_subset s)

private theorem comp (hc : IsFamily R x y c) {S' : Type*} [TopologicalSpace S'] {f : S' → S}
    (hf : Continuous f) : IsFamily R (x ∘ f) (y ∘ f) (c ∘ f) where
  continuous := hc.continuous.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  isFlatPath s := hc.isFlatPath (f s)
  range_subset s := hc.range_subset (f s)

/-- Signs do not jump in continuous families of loops. -/
private theorem isLocallyConstant (hc : IsFamily R x x c) (hχ : IsSign R χ) :
    IsLocallyConstant fun s => χ (c s) := by
  let G : C(S × ℝ, M) := ⟨_, hc.continuous⟩
  have h1 (s : S) : G.curry s (2 * Real.pi) = G.curry s 0 :=
    ((hc.isFlatPath s).2.2 _ (by linarith [Real.pi_gt_three])).trans
      ((hc.isFlatPath s).2.1 0 (by norm_num)).symm
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
  filter_upwards [G.curry.continuous.tendsto s
    (hχ.eventually_eq (hc.isFlatPath s).1 (h1 s) (hc.range_subset s))] with r hr
  exact hr (hc.isFlatPath r).1 (h1 r)

private theorem flat (hc : IsFamily R x y c) : IsFamily R x y fun s t => c s (flatTime t) where
  continuous := hc.continuous.comp (continuous_fst.prodMk
    (contDiff_flatTime.continuous.comp continuous_snd))
  isFlatPath s := ⟨(hc.isFlatPath s).1.comp contDiff_flatTime.contMDiff,
    fun t ht => by simp [flatTime_early ht, (hc.isFlatPath s).2.1 0 (by norm_num)],
    fun t ht => by simp [flatTime_late ht, (hc.isFlatPath s).2.2 1 (by norm_num)]⟩
  range_subset s := (range_comp_subset_range flatTime (c s)).trans (hc.range_subset s)

end IsFamily

/-- One path. -/
private theorem isFamily_const {p q : M} {c : ℝ → M} (hc : IsFlatPath p q c) (hR : range c ⊆ R) :
    IsFamily R (fun _ : S => p) (fun _ => q) fun _ => c :=
  ⟨hc.1.continuous.comp continuous_snd, fun _ => hc, fun _ => hR⟩

/-- Loops which begin alike have the same sign if their other parts `r` and `r'` differ by a loop of
sign one. -/
private theorem apply_eq_apply (hχ : IsSign R χ) {a p : M} {c r r' : ℝ → M}
    (hc : IsFlatPath a p c) (hcR : range c ⊆ R) (hr : IsFlatPath p a r) (hrR : range r ⊆ R)
    (hr' : IsFlatPath p a r') (hrR' : range r' ⊆ R)
    (h : χ (composite (fun t => r (flatTime (1 - t))) fun t => r' (flatTime t)) = 1)
    (h' : χ (composite (fun t => r' (flatTime (1 - t))) fun t => r' (flatTime t)) = 1) :
    χ (composite c fun t => r (flatTime t)) = χ (composite c fun t => r' (flatTime t)) := by
  have key {r : ℝ → M} (hr : IsFlatPath p a r) (hrR : range r ⊆ R) :
      χ (composite (fun t => r (flatTime (1 - t))) fun t => r' (flatTime t)) *
        χ (composite c fun t => r (flatTime t)) = χ (composite (composite c fun _ => p)
          (composite (fun _ => p) fun t => r' (flatTime t))) := by
    have h1 := isFamily_const (S := unitInterval) hc hcR
    have h2 := isFamily_const (S := unitInterval) hr hrR
    have h3 := (isFamily_const (S := unitInterval) hr' hrR').flat
    have h4 := h2.stop continuous_subtype_val
    have h5 := (((h1.trans h4).trans (h4.symm.trans h3)).isLocallyConstant
      hχ).apply_eq_of_preconnectedSpace 1 0
    have h6 := (h1.trans h2.flat).isFlatPath 0
    have h7 := (h2.flat.symm.trans h3).isFlatPath 0
    simp only [Icc.coe_one, Icc.coe_zero, one_mul, zero_mul, hr.2.1 0 (by norm_num)] at h5
    rw [← h5, hχ.map_composite h6 h7 ((h1.trans h2.flat).range_subset 0)
      ((h2.flat.symm.trans h3).range_subset 0)]
  have h1 := key hr hrR
  rw [h, one_mul, ← key hr' hrR', h', one_mul] at h1
  exact h1

/-- A sign is trivial on a closed curve if it is so on the loops which run from the base point `b`
to a point of the curve and back, on two of the paths `r`. -/
private theorem apply_eq_one (hχ : IsSign R χ) {y : ℝ → M} (hy : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ y)
    (hy0 : y (2 * Real.pi) = y 0) (hyR : range y ⊆ R) {ι : Type*} {N : ι → Set M}
    (hN : ∀ t, ∃ i, y t ∈ interior (N i)) {r : ι → M → ℝ → M} {b : M}
    (hr : ∀ i, IsFamily R (fun t : y ⁻¹' N i => y t) (fun _ => b) fun t => r i (y t))
    (h : ∀ i j t, y t ∈ N i → y t ∈ N j → χ (composite (fun s => r i (y t) (flatTime (1 - s)))
      fun s => r j (y t) (flatTime s)) = 1) : χ y = 1 := by
  obtain ⟨i, hi⟩ := hN 0
  have hi := interior_subset hi
  have h0 := isFamily_const (S := unitInterval) ((hr i).isFlatPath ⟨0, hi⟩)
    ((hr i).range_subset ⟨0, hi⟩)
  have h1 : IsFamily R (fun _ : unitInterval => y 0) (fun s => y (2 * Real.pi * s))
      fun s t => y (2 * Real.pi * s * flatTime t) := by
    refine ⟨hy.continuous.comp (((continuous_const.mul continuous_subtype_val).comp
      continuous_fst).mul (contDiff_flatTime.continuous.comp continuous_snd)), fun s => ⟨hy.comp
        (contDiff_const.mul contDiff_flatTime).contMDiff, fun t ht => by simp [flatTime_early ht],
          fun t ht => by simp [flatTime_late ht]⟩,
            fun s => (range_comp_subset_range _ y).trans hyR⟩
  have h2 := h0.flat.symm.trans h1
  choose k hk using fun s : unitInterval => hN (2 * Real.pi * s)
  set f : unitInterval → ℝ := fun s => χ (composite (composite (fun t => r i (y 0)
    (flatTime (1 - t))) fun t => y (2 * Real.pi * s * flatTime t))
      fun t => r (k s) (y (2 * Real.pi * s)) (flatTime t))
  have h3 (s : unitInterval) {j : ι} (hj : y (2 * Real.pi * s) ∈ N j) :
      χ (composite (composite (fun t => r i (y 0) (flatTime (1 - t)))
        fun t => y (2 * Real.pi * s * flatTime t))
          fun t => r j (y (2 * Real.pi * s)) (flatTime t)) = f s := by
    have h4 := interior_subset (hk s)
    exact apply_eq_apply hχ (h2.isFlatPath s) (h2.range_subset s) ((hr j).isFlatPath ⟨_, hj⟩)
      ((hr j).range_subset ⟨_, hj⟩) ((hr _).isFlatPath ⟨_, h4⟩) ((hr _).range_subset ⟨_, h4⟩)
      (h _ _ _ hj h4) (h _ _ _ h4 h4)
  have h4 : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    have h5 : Continuous fun s : unitInterval => 2 * Real.pi * s :=
      continuous_const.mul continuous_subtype_val
    have hO : IsOpen {t : unitInterval | y (2 * Real.pi * t) ∈ interior (N (k s))} :=
      isOpen_interior.preimage (hy.continuous.comp h5)
    have h7 (t : {t : unitInterval // y (2 * Real.pi * t) ∈ interior (N (k s))}) :
        y (2 * Real.pi * t) ∈ N (k s) := interior_subset t.2
    have h6 : IsLocallyConstant fun t : {t : unitInterval // y (2 * Real.pi * t) ∈
        interior (N (k s))} => χ (composite (composite (fun u => r i (y 0) (flatTime (1 - u)))
          fun u => y (2 * Real.pi * t * flatTime u))
            fun u => r (k s) (y (2 * Real.pi * t)) (flatTime u)) :=
      ((h2.comp continuous_subtype_val).trans ((hr (k s)).comp
        ((h5.comp continuous_subtype_val).subtype_mk h7)).flat).isLocallyConstant hχ
    rw [← hO.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨s, hk s⟩, Filter.eventually_map]
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 h6 ⟨s, hk s⟩] with t ht
    rw [← h3 t (interior_subset t.2), ← h3 s (interior_subset (hk s))]
    exact ht
  have h5 := h4.apply_eq_of_preconnectedSpace 1 0
  have h6 {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ γ) (hγ0 : γ 0 = y 0)
      (hγ1 : γ (2 * Real.pi) = y 0) (hγR : range γ ⊆ R) :=
    hχ.eq_of_isFlatPath (h0.flat.symm.isFlatPath 0) (h0.flat.symm.range_subset 0) hγ hγ0 hγ1 hγR
      (contDiff_const.mul contDiff_flatTime) (fun t ht => by simp [flatTime_early ht])
      (φ := fun t => 2 * Real.pi * flatTime t) fun t ht => by simp [flatTime_late ht]
  have h7 : y (2 * Real.pi * (1 : unitInterval)) = y 0 := by simpa using hy0
  have h8 : y (2 * Real.pi * (0 : unitInterval)) = y 0 := by simp
  rw [← h3 1 (h7.symm ▸ hi), ← h3 0 (h8.symm ▸ hi)] at h5
  have h9 := h6 hy rfl hy0 hyR
  have h10 := h6 (γ := fun _ => y 0) contMDiff_const rfl rfl (by
    rintro _ ⟨t, rfl⟩
    exact hyR (mem_range_self 0))
  have h11 := hχ.map_composite (isFlatPath_const (y 0)) (isFlatPath_const (y 0))
    (by rintro _ ⟨t, rfl⟩; exact hyR (mem_range_self 0))
    (by rintro _ ⟨t, rfl⟩; exact hyR (mem_range_self 0))
  have h12 : composite (fun _ => y 0) (fun _ => y 0) = fun _ : ℝ => y 0 := by
    funext t
    simp [composite]
  simp only [Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, zero_mul, hy0] at h5
  simp only [sub_sub_cancel, Function.comp_def] at h9 h10
  rw [h12] at h11
  rw [← h9, h5, h10]
  rcases hχ.eq_one_or fun _ => y 0 with h | h <;> rw [h] at h11 ⊢
  norm_num at h11

variable [IsManifold (𝓡 3) ∞ M]

/-- Paths to the points near a point. -/
private theorem exists_isFamily (hR : IsOpen R) {p : M} (hp : p ∈ R) : ∃ O, IsOpen O ∧ p ∈ O ∧
    ∃ c : M → ℝ → M, IsFamily R (fun _ : O => p) (fun q => q) fun q => c q := by
  obtain ⟨Φ, hΦ, O', hO', hP⟩ := exists_radialPaths p
  set φ := extChartAt (𝓡 3) p
  have h1 : φ.symm ⁻¹' R ∈ 𝓝 (φ p) := (continuousAt_extChartAt_symm p).preimage_mem_nhds
    (by rw [φ.left_inv (mem_extChartAt_source p)]; exact hR.mem_nhds hp)
  obtain ⟨r, hr, hrR⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨O, hO, hO1, hpO⟩ := mem_nhds_iff.1 (Filter.inter_mem (Filter.inter_mem hO'
    (extChartAt_source_mem_nhds (I := 𝓡 3) p)) (continuousAt_extChartAt (I := 𝓡 3) p
      (Metric.ball_mem_nhds _ hr)))
  refine ⟨O, hO1, hpO, fun q t => Φ (t, φ q), hΦ.continuous.comp (continuous_snd.prodMk
    ((continuousOn_extChartAt p).comp_continuous (continuous_subtype_val.comp continuous_fst)
      fun q => (hO q.1.2).1.2)), fun q => (hP q (hO q.2).1.1).1, ?_⟩
  rintro q _ ⟨t, rfl⟩
  refine mem_of_eq_of_mem ((hP q (hO q.2).1.1).2 t) (hrR ?_)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt (mem_ball_iff_norm.1 (hO q.2).2)
  exact abs_le.2 ⟨le_trans (by norm_num) (Real.smoothTransition.nonneg _),
    Real.smoothTransition.le_one _⟩

/-- Paths between the points of a connected open set. -/
private theorem exists_path (hR : IsOpen R) (hR' : IsPreconnected R) {p q : M} (hp : p ∈ R)
    (hq : q ∈ R) : ∃ c, IsFlatPath p q c ∧ range c ⊆ R :=
  hR'.induction₂ (fun p q => ∃ c, IsFlatPath p q c ∧ range c ⊆ R)
    (fun p hp => nhdsWithin_le_nhds <| by
      obtain ⟨O, hO, hpO, c, hc⟩ := exists_isFamily hR hp
      exact Filter.eventually_of_mem (hO.mem_nhds hpO) fun q hq =>
        ⟨c q, hc.isFlatPath ⟨q, hq⟩, hc.range_subset ⟨q, hq⟩⟩)
    (fun _ _ _ _ _ _ ⟨_, hc, h⟩ ⟨_, hd, h'⟩ => ⟨_, isFlatPath_composite hc hd,
      (range_composite hc hd).trans_subset (union_subset h h')⟩)
    (fun _ _ _ _ ⟨c, hc, h⟩ => ⟨_, hc.symm, (range_comp_subset_range _ c).trans h⟩) hp hq

/-- Closed curves in a compact set are products of finitely many loops, as far as signs see it. -/
private theorem exists_finite [T2Space M] (hR : IsOpen R) (hK : IsCompact K) (hKR : K ⊆ R) :
    ∃ Λ : Set (ℝ → M), Λ.Finite ∧ ∀ χ, IsSign R χ → (∀ c ∈ Λ, χ c = 1) → ∀ y : ℝ → M,
      ContMDiff 𝓘(ℝ) (𝓡 3) ∞ y → y (2 * Real.pi) = y 0 → range y ⊆ K → χ y = 1 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  let b (q : M) : M := @Classical.epsilon M ⟨q⟩ (· ∈ connectedComponentIn R q)
  have hb {p q : M} (h : q ∈ connectedComponentIn R p) : b q = b p := by
    change @Classical.epsilon M ⟨q⟩ _ = @Classical.epsilon M ⟨p⟩ _
    rw [connectedComponentIn_eq h]
  have h1 : ∀ p ∈ R, ∃ O, IsOpen O ∧ p ∈ O ∧ ∃ r : M → ℝ → M,
      IsFamily R (fun q : O => (q : M)) (fun q => b q) fun q => r q := fun p hp => by
    have h2 : IsOpen (connectedComponentIn R p) := hR.connectedComponentIn
    have h3 := mem_connectedComponentIn hp
    have h4 := connectedComponentIn_subset R p
    obtain ⟨O, hO, hpO, c, hc⟩ := exists_isFamily h2 h3
    obtain ⟨d, hd, hdR⟩ := exists_path h2 isPreconnected_connectedComponentIn h3
      (Classical.epsilon_spec (p := (· ∈ connectedComponentIn R p)) ⟨p, h3⟩ : b p ∈ _)
    have h5 := hc.symm.trans (isFamily_const hd hdR)
    have h6 (q : O) : b q = b p := hb (by
      have h7 := hc.range_subset q (mem_range_self 1)
      rwa [(hc.isFlatPath q).2.2 1 (by norm_num)] at h7)
    exact ⟨O, hO, hpO, fun q => composite (fun t => c q (1 - t)) d, h5.continuous,
      fun q => (h6 q).symm ▸ h5.isFlatPath q, fun q => (h5.range_subset q).trans h4⟩
  choose! O hO hpO r hr using h1
  have h2 : ∀ p ∈ K, ∃ N ∈ 𝓝 p, N ⊆ O p ∧ IsCompact N := fun p hp =>
    local_compact_nhds ((hO p (hKR hp)).mem_nhds (hpO p (hKR hp)))
  choose! N hN hNO hNc using h2
  obtain ⟨T, hT, hKT⟩ := hK.elim_nhds_subcover (fun p => interior (N p)) fun p hp =>
    interior_mem_nhds.2 (hN p hp)
  have h3 : ∀ p ∈ T, ∀ p' ∈ T, ∃ Q : Finset M, (∀ q ∈ Q, q ∈ N p ∩ N p') ∧
      N p ∩ N p' ⊆ ⋃ q ∈ Q, connectedComponentIn (O p ∩ O p') q := fun p hp p' hp' =>
    ((hNc p (hT p hp)).inter (hNc p' (hT p' hp'))).elim_nhds_subcover _ fun q hq =>
      (((hO p (hKR (hT p hp))).inter (hO p' (hKR (hT p' hp')))).connectedComponentIn).mem_nhds
        (mem_connectedComponentIn ⟨hNO p (hT p hp) hq.1, hNO p' (hT p' hp') hq.2⟩)
  choose! Q hQ hNQ using h3
  obtain ⟨l, hl⟩ : ∃ l : M → M → M → ℝ → M, ∀ p p' q, l p p' q = composite
    (fun t => r p q (flatTime (1 - t))) fun t => r p' q (flatTime t) := ⟨_, fun _ _ _ => rfl⟩
  refine ⟨⋃ p ∈ (T : Set M), ⋃ p' ∈ (T : Set M), l p p' '' Q p p',
    T.finite_toSet.biUnion fun p _ => T.finite_toSet.biUnion fun p' _ =>
      (Q p p').finite_toSet.image _, fun χ hχ h y hy hy0 hyK => ?_⟩
  refine apply_eq_one hχ hy hy0 (hyK.trans hKR) (ι := T) (N := fun p => N p) (r := fun p => r p)
    (b := b (y 0)) (fun t => ?_) (fun p => ?_) fun p p' t hp hp' => ?_
  · obtain ⟨p, hp, h4⟩ := mem_iUnion₂.1 (hKT (hyK (mem_range_self t)))
    exact ⟨⟨p, hp⟩, h4⟩
  · have h4 (t : y ⁻¹' N p) : y t ∈ O p := hNO p (hT p p.2) t.2
    have h5 := (hr p (hKR (hT p p.2))).comp ((hy.continuous.comp continuous_subtype_val).subtype_mk
      h4)
    have h6 (t : ℝ) : b (y t) = b (y 0) :=
      hb ((isPreconnected_range hy.continuous).subset_connectedComponentIn (mem_range_self 0)
        (hyK.trans hKR) (mem_range_self t))
    exact ⟨h5.continuous, fun t => h6 t ▸ h5.isFlatPath t, h5.range_subset⟩
  · obtain ⟨q, hq, h4⟩ := mem_iUnion₂.1 (hNQ p p.2 p' p'.2 ⟨hp, hp'⟩)
    have h5 := connectedComponentIn_subset (O p ∩ O p') q
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_connectedComponentIn (F := O p ∩ O p') (x := q))
    have h6 := ((hr p (hKR (hT p p.2))).comp (continuous_inclusion fun z hz => (h5 hz).1)).flat
    have h7 := ((hr p' (hKR (hT p' p'.2))).comp (continuous_inclusion fun z hz => (h5 hz).2)).flat
    have h8 := ((h6.symm.trans h7).isLocallyConstant hχ).apply_eq_of_preconnectedSpace ⟨y t, h4⟩
      ⟨q, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, h4⟩)⟩
    have h9 := h _ (mem_iUnion₂.2 ⟨p, p.2, mem_iUnion₂.2 ⟨p', p'.2, mem_image_of_mem _ hq⟩⟩)
    rw [hl] at h9
    exact h8.trans h9

/-- **Finitely many signs**: among enough signs of the closed curves in `R` two agree on the curves
in the compact set `K`. -/
theorem exists_isSign_eqOn [T2Space M] (hR : IsOpen R) (hK : IsCompact K) (hKR : K ⊆ R) :
    ∃ m : ℕ, ∀ χ : Fin m → (ℝ → M) → ℝ, (∀ i, IsSign R (χ i)) → ∃ i j, i ≠ j ∧
      ∀ y : ℝ → M, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ y → y (2 * Real.pi) = y 0 → range y ⊆ K →
        χ i y = χ j y := by
  classical
  obtain ⟨Λ, hΛ, h⟩ := exists_finite hR hK hKR
  have := hΛ.fintype
  refine ⟨Fintype.card (Λ → Prop) + 1, fun χ hχ => ?_⟩
  obtain ⟨i, j, hij, h1⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i (c : Λ) => χ i c = 1) (by simp)
  have h2 (y : ℝ → M) : χ i y * χ j y = 1 ↔ (χ i y = 1 ↔ χ j y = 1) := by
    rcases (hχ i).eq_one_or y with h | h <;> rcases (hχ j).eq_one_or y with h' | h' <;>
      norm_num [h, h']
  refine ⟨i, j, hij, fun y hy hy0 hyK => ?_⟩
  have h3 := h _ ((hχ i).mul (hχ j)) (fun c hc => (h2 c).2 (iff_of_eq (congrFun h1 ⟨c, hc⟩)))
    y hy hy0 hyK
  rcases (hχ i).eq_one_or y with h | h <;> rcases (hχ j).eq_one_or y with h' | h' <;>
    simp_all

end FurtherProofs.Orbifold
