/-
The map between two flat covers near a regular point.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Place

/-!
# The limit of the comparing maps near a regular point

Two sequences of maps compare the two foliations of a flat cover `D` with those of `D'`.  A point
`x` corresponds to the point `p` to which its images converge for both distances.  Near a regular
point of `D'` four leaves of `D`, two of each foliation, bound a natural rectangle, and in it the
corresponding points depend on `x` by a linear map of the natural coordinates.

* `FurtherTheorems.PseudoAnosov.Corresponds`: corresponding points.
* `FurtherTheorems.PseudoAnosov.exists_local`: the local description.

This file contains lemmas and a helper definition only.
-/

open Complex Filter Topology Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D D' : FlatCover G X} {f : ℂ → X} {U : Set ℂ} {k k' : ℝ} {A B : ℕ → X → X}

/-- The images of `x` under the maps `B n` and `A n` converge to `p` for the vertical and for the
horizontal distance of `D`. -/
def Corresponds (D : FlatCover G X) (A B : ℕ → X → X) (x p : X) : Prop :=
  Tendsto (fun n => vdist D (B n x) p) atTop (𝓝 0) ∧
    Tendsto (fun n => vdist D.rotate (A n x) p) atTop (𝓝 0)

/-- In natural coordinates on a convex set the horizontal distance is at most the difference of the
real parts. -/
theorem vdist_rotate_le_of_isNatural (hf : IsNatural D.charts f U) (hU : Convex ℝ U) {z w : ℂ}
    (hz : z ∈ U) (hw : w ∈ U) : vdist D.rotate (f z) (f w) ≤ |z.re - w.re| := by
  have hI : ∀ z : ℂ, -I * (I * z) = z := fun z => by rw [← mul_assoc]; simp
  have h : IsNatural D.rotate.charts (fun z => f (-I * z)) ((I * ·) '' U) := by
    refine isNatural_turnChart.2 ?_
    simp only [image_image, hI, image_id']
    exact hf
  have := vdist_le_of_isNatural h (hU.linear_image (LinearMap.mulLeft ℝ I))
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hw)
  simpa [hI] using this

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A piece of a horizontal leaf between two of its points at a positive distance. -/
theorem exists_hseg_between (P : D.IsIrreducible) {l : ℝ → X} (hl : D.IsHSeg l univ) {x y : X}
    (hx : x ∈ range l) (hy : y ∈ range l) :
    ∃ g, D.IsHSeg g (Icc 0 (vdist D.rotate x y)) ∧ g 0 = x ∧ g (vdist D.rotate x y) = y := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  have hl' : D.rotate.IsVSeg l univ := isVSeg_rotate.2 hl
  rw [vdist_vseg P.rotate hl' ordConnected_univ (mem_univ _) (mem_univ _), abs_sub_comm]
  obtain ⟨g, hg, h0, h1⟩ := (hl'.mono (subset_univ (uIcc s t))).exists_normal
  exact ⟨g, isVSeg_rotate.1 hg, h0, h1⟩

/-- A piece of a vertical leaf between two of its points at a positive distance. -/
theorem exists_vseg_between (P : D.IsIrreducible) {l : ℝ → X} (hl : D.IsVSeg l univ) {x y : X}
    (hx : x ∈ range l) (hy : y ∈ range l) :
    ∃ g, D.IsVSeg g (Icc 0 (vdist D x y)) ∧ g 0 = x ∧ g (vdist D x y) = y := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  rw [vdist_vseg P hl ordConnected_univ (mem_univ _) (mem_univ _), abs_sub_comm]
  exact (hl.mono (subset_univ (uIcc s t))).exists_normal

/-- **The rectangle between four leaves.** Two vertical and two horizontal leaves, each of which
meets each of the other kind, bound a natural rectangle. -/
theorem exists_rectangle_of_leaves (P : D.IsIrreducible) {v₁ v₂ w₁ w₂ : ℝ → X}
    (hv₁ : D.IsVSeg v₁ univ) (hv₂ : D.IsVSeg v₂ univ) (hw₁ : D.IsHSeg w₁ univ)
    (hw₂ : D.IsHSeg w₂ univ) (h₁₁ : (range v₁ ∩ range w₁).Nonempty)
    (h₁₂ : (range v₁ ∩ range w₂).Nonempty) (h₂₁ : (range v₂ ∩ range w₁).Nonempty)
    (h₂₂ : (range v₂ ∩ range w₂).Nonempty) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hav : vdist D.rotate (v₁ 0) (v₂ 0) = a) (hbw : vdist D (w₁ 0) (w₂ 0) = b) :
    ∃ (σ : ℤˣ) (R : ℂ → X),
      IsNatural D.charts R (Icc 0 a ×ℂ uIcc 0 (((σ : ℤ) : ℝ) * b)) ∧
        R 0 ∈ range v₁ ∧ R 0 ∈ range w₁ ∧ R a ∈ range v₂ ∧
          R ((((σ : ℤ) : ℝ) * b : ℝ) * I) ∈ range w₂ := by
  obtain ⟨x, hx, hx'⟩ := h₁₁
  obtain ⟨y, hy, hy'⟩ := h₁₂
  obtain ⟨z, hz, hz'⟩ := h₂₁
  obtain ⟨u, hu, hu'⟩ := h₂₂
  have hv : ∀ p ∈ range v₁, ∀ q ∈ range v₂, vdist D.rotate p q = a := fun p hp q hq => by
    rw [← hav, vdist_leaf (isHSeg_rotate_univ.2 hv₂) p hq 0, vdist_comm,
      vdist_leaf (isHSeg_rotate_univ.2 hv₁) _ hp 0, vdist_comm]
  have hw : ∀ p ∈ range w₁, ∀ q ∈ range w₂, vdist D p q = b := fun p hp q hq => by
    rw [← hbw, vdist_leaf hw₂ p hq 0, vdist_comm, vdist_leaf hw₁ _ hp 0, vdist_comm]
  obtain ⟨g, hg, hg0, hg1⟩ := exists_hseg_between P hw₁ hx' hz'
  obtain ⟨g', hg', hg'0, hg'1⟩ := exists_hseg_between P hw₂ hy' hu'
  obtain ⟨m, hm, hm0, hm1⟩ := exists_vseg_between P hv₁ hx hy
  obtain ⟨m', hm', hm'0, hm'1⟩ := exists_vseg_between P hv₂ hz hu
  rw [hv x hx z hz] at hg hg1
  rw [hv y hy u hu] at hg' hg'1
  rw [hw x hx' y hy'] at hm hm1
  rw [hw z hz' u hu'] at hm' hm'1
  obtain ⟨-, -, c, R, hc, hR, -, hRg, -⟩ := exists_rectangle P ha hb ha hb hg hm' hm hg'
    (hg0.trans hm0.symm) (hg1.trans hm'0.symm) (hm1.trans hg'0.symm) (hg'1.trans hm'1.symm)
  obtain ⟨σ, rfl⟩ : ∃ σ : ℤˣ, ((σ : ℤ) : ℝ) * b = c := by
    rcases hc with rfl | rfl
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]
  refine ⟨σ, R, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← uIcc_of_le ha.le]
    exact hR
  · have := (hRg 0 ⟨le_rfl, ha.le⟩).1
    rw [ofReal_zero] at this
    rwa [this, hg0]
  · have := (hRg 0 ⟨le_rfl, ha.le⟩).1
    rw [ofReal_zero] at this
    rwa [this, hg0]
  · rwa [(hRg a ⟨ha.le, le_rfl⟩).1, hg1]
  · have := (hRg 0 ⟨le_rfl, ha.le⟩).2
    rw [ofReal_zero, zero_add] at this
    rwa [this, hg'0]

omit [T2Space X] [LocallyPathConnectedSpace X] in
/-- A sequence close to a second one has the same limits of distances. -/
theorem tendsto_vdist_of_tendsto {ξ ζ : ℕ → X} {p : X} {L : ℝ}
    (h : Tendsto (fun n => vdist D (ξ n) (ζ n)) atTop (𝓝 0))
    (h' : Tendsto (fun n => vdist D (ζ n) p) atTop (𝓝 L)) :
    Tendsto (fun n => vdist D (ξ n) p) atTop (𝓝 L) := by
  have h1 : Tendsto (fun n => vdist D (ξ n) p - vdist D (ζ n) p) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by
      rw [Real.norm_eq_abs, vdist_comm D _ p, vdist_comm D _ p]
      exact abs_vdist_sub_le D p _ _) h
  simpa using h1.add h'

/-- A complete leaf between two points separates, with a margin, all points near them. -/
theorem exists_leaf_margin (P : D.IsIrreducible) {x y : X} {ρ : ℝ} (hρ : 0 < ρ)
    (h : 4 * ρ < vdist D x y) : ∃ l U W, D.IsHSeg l univ ∧ IsSidePair (range l) U W ∧
      (∀ z, vdist D x z ≤ ρ → z ∈ U ∧ ρ ≤ vdist D (l 0) z) ∧
      ∀ z, vdist D y z ≤ ρ → z ∈ W ∧ ρ ≤ vdist D (l 0) z := by
  obtain ⟨l, U, W, hl, hs, hx, hy, h1, h2⟩ := exists_separating P (ρ := 2 * ρ) (by positivity)
    (by linarith)
  have key : ∀ {U W : Set X}, IsSidePair (range l) U W → ∀ x ∈ U, 2 * ρ < vdist D (l 0) x →
      ∀ z, vdist D x z ≤ ρ → z ∈ U ∧ ρ ≤ vdist D (l 0) z := fun hs x hx h1 z hz => by
    refine ⟨mem_side_of_vdist_lt hl hs hx (t := 0) (by rw [vdist_comm D x (l 0)]; linarith), ?_⟩
    have := vdist_triangle D (l 0) z x
    rw [vdist_comm D z x] at this
    linarith
  exact ⟨l, U, W, hl, hs, key hs x hx h1, key hs.symm y hy h2⟩

/-- **The local description.** Near a regular point of `D'` corresponding points exist and depend
linearly on the natural coordinates. -/
theorem exists_local (P : D.IsIrreducible) (hV : Approximates D D' B k)
    (hH : Approximates D.rotate D'.rotate A k') {x₀ : X} (hx₀ : ∀ q, D'.point q ≠ some x₀) :
    ∃ r > 0, ∃ (f F : ℂ → X) (σ : ℤˣ), IsNatural D'.charts f (Ioo (-r) r ×ℂ Ioo (-r) r) ∧
      f 0 = x₀ ∧ IsNatural D.charts F (Ioo (-(k' * r)) (k' * r) ×ℂ Ioo (-(k * r)) (k * r)) ∧
      ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, Corresponds D A B (f (x + y * I))
        (F ((k' * x : ℝ) + ((σ : ℤ) * (k * y) : ℝ) * I)) := by
  have hk := hV.pos
  have hk' := hH.pos
  obtain ⟨r, hr, f, hf, hf0, -⟩ := exists_square hx₀ univ_mem
  set J := Ioo (-r) r
  set Q := J ×ℂ J
  have hQo : IsOpen Q := IsOpen.reProdIm isOpen_Ioo isOpen_Ioo
  have hQ : ∀ s ∈ J, ∀ t ∈ J, (s : ℂ) + t * I ∈ Q := fun s hs t ht =>
    ⟨by simpa using hs, by simpa using ht⟩
  have hhor : ∀ t ∈ J, D'.IsHSeg (fun s : ℝ => f (s + t * I)) J := fun t ht => by
    simpa using isHSeg_comp hf 1 (t * I) (s := J) fun s hs => by simpa using hQ s hs t ht
  have hver : ∀ s ∈ J, D'.IsVSeg (fun t : ℝ => f (s + t * I)) J := fun s hs => by
    simpa [add_comm] using isVSeg_comp hf 1 (s : ℂ) (s := J) fun t ht => by
      simpa [add_comm] using hQ s hs t ht
  have h0J : (0 : ℝ) ∈ J := ⟨by linarith, hr⟩
  -- two complete vertical leaves of `D'`
  obtain ⟨s₁, hs₁, m₁, hm₁, hm₁0⟩ := (hhor 0 h0J).exists_complete
    (show -(r / 2) < -(r / 4) by linarith) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨s₂, hs₂, m₂, hm₂, hm₂0⟩ := (hhor 0 h0J).exists_complete
    (show r / 4 < r / 2 by linarith) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs₁J : s₁ ∈ J := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  have hs₂J : s₂ ∈ J := ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  have hshift : ∀ {s : ℝ} {m : ℝ → X}, s ∈ J → D'.IsVSeg m univ → m 0 = f (s + (0 : ℝ) * I) →
      ∀ t ∈ J, ∃ m', D'.IsVSeg m' univ ∧ m' 0 = f (s + t * I) := by
    intro s m hs hm hm0 t ht
    obtain ⟨u, hu⟩ := hm.image_subset_range (hver s hs) isPreconnected_Ioo h0J ⟨0, hm0⟩
      (mem_image_of_mem _ ht)
    exact ⟨fun x => m (x + u), hm.comp_add_const u (mapsTo_univ _ _), by simpa using hu⟩
  obtain ⟨t₁, ht₁⟩ : ∃ t, t ∈ Ioo (-(r / 2)) (-(r / 4)) := exists_between (by linarith)
  obtain ⟨t₂, ht₂⟩ : ∃ t, t ∈ Ioo (r / 4) (r / 2) := exists_between (by linarith)
  have ht₁J : t₁ ∈ J := ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  have ht₂J : t₂ ∈ J := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  obtain ⟨m₁₁, hm₁₁, e₁₁⟩ := hshift hs₁J hm₁ hm₁0 t₁ ht₁J
  obtain ⟨m₁₂, hm₁₂, e₁₂⟩ := hshift hs₁J hm₁ hm₁0 t₂ ht₂J
  obtain ⟨m₂₁, hm₂₁, e₂₁⟩ := hshift hs₂J hm₂ hm₂0 t₁ ht₁J
  obtain ⟨m₂₂, hm₂₂, e₂₂⟩ := hshift hs₂J hm₂ hm₂0 t₂ ht₂J
  -- leaves of `D` near the four crossings meet
  obtain ⟨δ₁₁, hδ₁₁, H₁₁⟩ := exists_forall_inter_nonempty hV hH hf (hQo.mem_nhds
    (hQ s₁ hs₁J t₁ ht₁J)) hm₁₁ e₁₁
  obtain ⟨δ₁₂, hδ₁₂, H₁₂⟩ := exists_forall_inter_nonempty hV hH hf (hQo.mem_nhds
    (hQ s₁ hs₁J t₂ ht₂J)) hm₁₂ e₁₂
  obtain ⟨δ₂₁, hδ₂₁, H₂₁⟩ := exists_forall_inter_nonempty hV hH hf (hQo.mem_nhds
    (hQ s₂ hs₂J t₁ ht₁J)) hm₂₁ e₂₁
  obtain ⟨δ₂₂, hδ₂₂, H₂₂⟩ := exists_forall_inter_nonempty hV hH hf (hQo.mem_nhds
    (hQ s₂ hs₂J t₂ ht₂J)) hm₂₂ e₂₂
  obtain ⟨η, hη, hηδ⟩ := exists_between (show 0 < min (min δ₁₁ δ₁₂) (min (min δ₂₁ δ₂₂) (r / 8)) by
    positivity)
  simp only [lt_min_iff] at hηδ
  obtain ⟨⟨g₁₁, g₁₂⟩, ⟨g₂₁, g₂₂⟩, hηr⟩ := hηδ
  set ρ := min k k' * η / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρk : 4 * ρ ≤ k * η := by
    have := mul_le_mul_of_nonneg_right (min_le_left k k') hη.le
    linarith
  have hρk' : 4 * ρ ≤ k' * η := by
    have := mul_le_mul_of_nonneg_right (min_le_right k k') hη.le
    linarith
  obtain ⟨N₁₁, G₁₁⟩ := H₁₁ η ⟨hη, g₁₁⟩ ρ hρ
  obtain ⟨N₁₂, G₁₂⟩ := H₁₂ η ⟨hη, g₁₂⟩ ρ hρ
  obtain ⟨N₂₁, G₂₁⟩ := H₂₁ η ⟨hη, g₂₁⟩ ρ hρ
  obtain ⟨N₂₂, G₂₂⟩ := H₂₂ η ⟨hη, g₂₂⟩ ρ hρ
  have hρ8 : 0 < ρ / 8 := by positivity
  obtain ⟨N₁, hN₁⟩ := hV.exists_vseg hρ8
  obtain ⟨N₂, hN₂⟩ := hV.exists_hseg hρ8
  obtain ⟨N₃, hN₃⟩ := hH.exists_vseg_rotate hρ8
  obtain ⟨N₄, hN₄⟩ := hH.exists_hseg_rotate hρ8
  obtain ⟨N₅, hN₅⟩ := hV.cauchy _ hρ8
  obtain ⟨N₆, hN₆⟩ := hH.cauchy _ hρ8
  obtain ⟨n, hn⟩ : ∃ n, N₁₁ ≤ n ∧ N₁₂ ≤ n ∧ N₂₁ ≤ n ∧ N₂₂ ≤ n ∧ N₁ ≤ n ∧ N₂ ≤ n ∧ N₃ ≤ n ∧
      N₄ ≤ n ∧ N₅ ≤ n ∧ N₆ ≤ n :=
    ⟨N₁₁ + N₁₂ + N₂₁ + N₂₂ + N₁ + N₂ + N₃ + N₄ + N₅ + N₆, by omega⟩
  obtain ⟨n₁₁, n₁₂, n₂₁, n₂₂, n₁, n₂, n₃, n₄, n₅, n₆⟩ := hn
  -- the vertical leaves of `D`
  have hv : ∀ s, s - η ∈ J → s + η ∈ J → ∃ v U W, D.IsVSeg v univ ∧ IsSidePair (range v) U W ∧
      ∀ t ∈ J, (A n (f ((s + η : ℝ) + t * I)) ∈ U ∧ A n (f ((s - η : ℝ) + t * I)) ∈ W) ∧
        ρ ≤ vdist D.rotate (v 0) (A n (f ((s + η : ℝ) + t * I))) ∧
          ρ ≤ vdist D.rotate (v 0) (A n (f ((s - η : ℝ) + t * I))) := by
    intro s hs hs'
    have h1 := hN₄ n n₄ _ _ ordConnected_Ioo (hhor 0 h0J) (s + η) hs' (s - η) hs
    rw [add_sub_sub_cancel, abs_of_pos (show 0 < η + η by linarith)] at h1
    obtain ⟨v, U, W, hv, hvs, hU, hW⟩ := exists_leaf_margin P.rotate hρ
      (x := A n (f ((s + η : ℝ) + (0 : ℝ) * I))) (y := A n (f ((s - η : ℝ) + (0 : ℝ) * I)))
      (by linarith [(abs_le.1 h1).2])
    refine ⟨v, U, W, isHSeg_rotate_univ.1 hv, hvs, fun t ht => ?_⟩
    have h2 := hU _ ((hN₃ n n₃ _ _ ordConnected_Ioo (hver _ hs') 0 h0J t ht).trans (by linarith))
    have h3 := hW _ ((hN₃ n n₃ _ _ ordConnected_Ioo (hver _ hs) 0 h0J t ht).trans (by linarith))
    exact ⟨⟨h2.1, h3.1⟩, h2.2, h3.2⟩
  have hw : ∀ t, t - η ∈ J → t + η ∈ J → ∃ w U W, D.IsHSeg w univ ∧ IsSidePair (range w) U W ∧
      ∀ s ∈ J, (B n (f (s + (t + η : ℝ) * I)) ∈ U ∧ B n (f (s + (t - η : ℝ) * I)) ∈ W) ∧
        ρ ≤ vdist D (w 0) (B n (f (s + (t + η : ℝ) * I))) ∧
          ρ ≤ vdist D (w 0) (B n (f (s + (t - η : ℝ) * I))) := by
    intro t ht ht'
    have h1 := hN₁ n n₁ _ _ ordConnected_Ioo (hver 0 h0J) (t + η) ht' (t - η) ht
    rw [add_sub_sub_cancel, abs_of_pos (show 0 < η + η by linarith)] at h1
    obtain ⟨w, U, W, hw, hws, hU, hW⟩ := exists_leaf_margin P hρ
      (x := B n (f ((0 : ℝ) + (t + η : ℝ) * I))) (y := B n (f ((0 : ℝ) + (t - η : ℝ) * I)))
      (by linarith [(abs_le.1 h1).2])
    refine ⟨w, U, W, hw, hws, fun s hs => ?_⟩
    have h2 := hU _ ((hN₂ n n₂ _ _ ordConnected_Ioo (hhor _ ht') 0 h0J s hs).trans (by linarith))
    have h3 := hW _ ((hN₂ n n₂ _ _ ordConnected_Ioo (hhor _ ht) 0 h0J s hs).trans (by linarith))
    exact ⟨⟨h2.1, h3.1⟩, h2.2, h3.2⟩
  obtain ⟨v₁, Uv₁, Wv₁, hv₁, hvs₁, hvA₁⟩ := hv s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
    ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  obtain ⟨v₂, Uv₂, Wv₂, hv₂, hvs₂, hvA₂⟩ := hv s₂ ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
    ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  obtain ⟨w₁, Uw₁, Ww₁, hw₁, hws₁, hwB₁⟩ := hw t₁ ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
    ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
  obtain ⟨w₂, Uw₂, Ww₂, hw₂, hws₂, hwB₂⟩ := hw t₂ ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have e₁ : ∀ s t : ℝ, (s : ℂ) + t * I + η = (s + η : ℝ) + t * I := fun s t => by push_cast; ring
  have e₂ : ∀ s t : ℝ, (s : ℂ) + t * I - η = (s - η : ℝ) + t * I := fun s t => by push_cast; ring
  have e₃ : ∀ s t : ℝ, (s : ℂ) + t * I + η * I = s + (t + η : ℝ) * I := fun s t => by
    push_cast; ring
  have e₄ : ∀ s t : ℝ, (s : ℂ) + t * I - η * I = s + (t - η : ℝ) * I := fun s t => by
    push_cast; ring
  simp only [e₁, e₂, e₃, e₄] at G₁₁ G₁₂ G₂₁ G₂₂
  have hmeet₁₁ := G₁₁ n n₁₁ v₁ _ _ w₁ _ _ hv₁ hvs₁ (hvA₁ t₁ ht₁J).1.1 (hvA₁ t₁ ht₁J).1.2
    (hvA₁ t₁ ht₁J).2.1 (hvA₁ t₁ ht₁J).2.2 hw₁ hws₁ (hwB₁ s₁ hs₁J).1.1 (hwB₁ s₁ hs₁J).1.2
    (hwB₁ s₁ hs₁J).2.1 (hwB₁ s₁ hs₁J).2.2
  have hmeet₁₂ := G₁₂ n n₁₂ v₁ _ _ w₂ _ _ hv₁ hvs₁ (hvA₁ t₂ ht₂J).1.1 (hvA₁ t₂ ht₂J).1.2
    (hvA₁ t₂ ht₂J).2.1 (hvA₁ t₂ ht₂J).2.2 hw₂ hws₂ (hwB₂ s₁ hs₁J).1.1 (hwB₂ s₁ hs₁J).1.2
    (hwB₂ s₁ hs₁J).2.1 (hwB₂ s₁ hs₁J).2.2
  have hmeet₂₁ := G₂₁ n n₂₁ v₂ _ _ w₁ _ _ hv₂ hvs₂ (hvA₂ t₁ ht₁J).1.1 (hvA₂ t₁ ht₁J).1.2
    (hvA₂ t₁ ht₁J).2.1 (hvA₂ t₁ ht₁J).2.2 hw₁ hws₁ (hwB₁ s₂ hs₂J).1.1 (hwB₁ s₂ hs₂J).1.2
    (hwB₁ s₂ hs₂J).2.1 (hwB₁ s₂ hs₂J).2.2
  have hmeet₂₂ := G₂₂ n n₂₂ v₂ _ _ w₂ _ _ hv₂ hvs₂ (hvA₂ t₂ ht₂J).1.1 (hvA₂ t₂ ht₂J).1.2
    (hvA₂ t₂ ht₂J).2.1 (hvA₂ t₂ ht₂J).2.2 hw₂ hws₂ (hwB₂ s₂ hs₂J).1.1 (hwB₂ s₂ hs₂J).1.2
    (hwB₂ s₂ hs₂J).2.1 (hwB₂ s₂ hs₂J).2.2
  -- the distances from the leaves converge
  have hJ : ∀ {a : ℝ}, a ∈ Ioo (-(r / 2)) (r / 2) → a - η ∈ J ∧ a + η ∈ J := fun ha =>
    ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, by linarith [ha.1], by linarith [ha.2]⟩
  obtain ⟨α, hα⟩ := exists_forall_tendsto hH ordConnected_Ioo (isVSeg_rotate.2 (hhor 0 h0J)) hη
    (s₁ := s₁) (s₂ := s₂) (ρ := ρ) (n := n) (hJ ⟨hs₁.1, by linarith [hs₁.2]⟩).1
    (hJ ⟨by linarith [hs₂.1], hs₂.2⟩).2 (by linarith [hs₁.2, hs₂.1]) hρ
    (fun j hj s hs t ht => hN₄ j (n₄.trans hj) _ _ ordConnected_Ioo (hhor 0 h0J) s hs t ht)
    (fun j hj x => hN₆ n n₆ j (n₆.trans hj) x) (isHSeg_rotate_univ.2 hv₁) hvs₁ (hvA₁ 0 h0J).1.1
    (hvA₁ 0 h0J).1.2 (hvA₁ 0 h0J).2.1 (hvA₁ 0 h0J).2.2 (isHSeg_rotate_univ.2 hv₂) hvs₂
    (hvA₂ 0 h0J).1.1 (hvA₂ 0 h0J).1.2 (hvA₂ 0 h0J).2.1 (hvA₂ 0 h0J).2.2
  obtain ⟨β, hβ⟩ := exists_forall_tendsto hV ordConnected_Ioo (hver 0 h0J) hη
    (s₁ := t₁) (s₂ := t₂) (ρ := ρ) (n := n) (hJ ⟨ht₁.1, by linarith [ht₁.2]⟩).1
    (hJ ⟨by linarith [ht₂.1], ht₂.2⟩).2 (by linarith [ht₁.2, ht₂.1]) hρ
    (fun j hj s hs t ht => hN₁ j (n₁.trans hj) _ _ ordConnected_Ioo (hver 0 h0J) s hs t ht)
    (fun j hj x => hN₅ n n₅ j (n₅.trans hj) x) hw₁ hws₁ (hwB₁ 0 h0J).1.1 (hwB₁ 0 h0J).1.2
    (hwB₁ 0 h0J).2.1 (hwB₁ 0 h0J).2.2 hw₂ hws₂ (hwB₂ 0 h0J).1.1 (hwB₂ 0 h0J).1.2
    (hwB₂ 0 h0J).2.1 (hwB₂ 0 h0J).2.2
  set a := vdist D.rotate (v₁ 0) (v₂ 0) with ha
  set b := vdist D (w₁ 0) (w₂ 0) with hb
  have hαs : ∀ s ∈ Icc (s₁ + η) (s₂ - η), k' * s + α ∈ Icc 0 a := fun s hs =>
    ⟨ge_of_tendsto' (hα s hs).1 fun _ => vdist_nonneg _ _ _,
      sub_nonneg.1 (ge_of_tendsto' (hα s hs).2 fun _ => vdist_nonneg _ _ _)⟩
  have hβt : ∀ t ∈ Icc (t₁ + η) (t₂ - η), k * t + β ∈ Icc 0 b := fun t ht =>
    ⟨ge_of_tendsto' (hβ t ht).1 fun _ => vdist_nonneg _ _ _,
      sub_nonneg.1 (ge_of_tendsto' (hβ t ht).2 fun _ => vdist_nonneg _ _ _)⟩
  have ha0 : 0 < a := by
    have g1 := (hαs (s₁ + η) ⟨le_rfl, by linarith [hs₁.2, hs₂.1]⟩).1
    have g2 := (hαs (s₂ - η) ⟨by linarith [hs₁.2, hs₂.1], le_rfl⟩).2
    have := mul_pos hk' (show 0 < s₂ - η - (s₁ + η) by linarith [hs₁.2, hs₂.1])
    linarith
  have hb0 : 0 < b := by
    have g1 := (hβt (t₁ + η) ⟨le_rfl, by linarith [ht₁.2, ht₂.1]⟩).1
    have g2 := (hβt (t₂ - η) ⟨by linarith [ht₁.2, ht₂.1], le_rfl⟩).2
    have := mul_pos hk (show 0 < t₂ - η - (t₁ + η) by linarith [ht₁.2, ht₂.1])
    linarith
  -- the natural rectangle of `D` between the four leaves
  obtain ⟨σ, R, hR, hRv₁, hRw₁, hRv₂, hRw₂⟩ := exists_rectangle_of_leaves P hv₁ hv₂ hw₁ hw₂ hmeet₁₁
    hmeet₁₂ hmeet₂₁ hmeet₂₂ ha0 hb0 rfl rfl
  have hσ : ∀ y, y ∈ Icc 0 b → ((σ : ℤ) : ℝ) * y ∈ uIcc 0 (((σ : ℤ) : ℝ) * b) := fun y hy => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa [uIcc_of_le hb0.le] using hy
    · rw [uIcc_of_ge (by simpa using hb0.le)]
      simpa [and_comm] using hy
  have hRc : Convex ℝ (Icc 0 a ×ℂ uIcc 0 (((σ : ℤ) : ℝ) * b)) :=
    convex_reProdIm (convex_Icc _ _) (convex_uIcc _ _)
  have hsmall : ∀ {x : ℝ}, x ∈ Ioo (-(r / 8)) (r / 8) → x ∈ J ∧ x ∈ Icc (s₁ + η) (s₂ - η) ∧
      x ∈ Icc (t₁ + η) (t₂ - η) := fun hx =>
    ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hx.1, hs₁.2], by linarith [hx.2, hs₂.1]⟩,
      by linarith [hx.1, ht₁.2], by linarith [hx.2, ht₂.1]⟩
  refine ⟨r / 8, by positivity, f, fun w => R (w + (α + (((σ : ℤ) : ℝ) * β : ℝ) * I)), σ,
    hf.mono fun z hz => ⟨(hsmall hz.1).1, (hsmall hz.2).1⟩, hf0, ?_, fun x hx y hy => ?_⟩
  · have := hR.comp_affine 1 (α + (((σ : ℤ) : ℝ) * β : ℝ) * I) (U := Ioo (-(k' * (r / 8)))
      (k' * (r / 8)) ×ℂ Ioo (-(k * (r / 8))) (k * (r / 8))) fun w hw => ?_
    · simpa using this
    have h1 : w.re / k' ∈ Ioo (-(r / 8)) (r / 8) :=
      ⟨by rw [lt_div_iff₀ hk']; linarith [hw.1.1], by rw [div_lt_iff₀ hk']; linarith [hw.1.2]⟩
    have h2 : ((σ : ℤ) : ℝ) * (w.im / k) ∈ Ioo (-(r / 8)) (r / 8) := by
      have : w.im / k ∈ Ioo (-(r / 8)) (r / 8) :=
        ⟨by rw [lt_div_iff₀ hk]; linarith [hw.2.1], by rw [div_lt_iff₀ hk]; linarith [hw.2.2]⟩
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa using this
      · simpa [and_comm, neg_lt] using this
    have h3 := hαs _ (hsmall h1).2.1
    have h4 := hσ _ (hβt _ (hsmall h2).2.2)
    rw [mul_div_cancel₀ _ hk'.ne'] at h3
    have h5 : ((σ : ℤ) : ℝ) * (k * (((σ : ℤ) : ℝ) * (w.im / k)) + β) =
        w.im + ((σ : ℤ) : ℝ) * β := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [mul_div_cancel₀ _ hk.ne'] <;> ring
    rw [h5] at h4
    exact ⟨by simpa using h3, by simpa using h4⟩
  have hp : ((k' * x : ℝ) : ℂ) + ((σ : ℤ) * (k * y) : ℝ) * I + (α + (((σ : ℤ) : ℝ) * β : ℝ) * I) =
      (k' * x + α : ℝ) + (((σ : ℤ) : ℝ) * (k * y + β) : ℝ) * I := by
    push_cast; ring
  beta_reduce
  rw [hp]
  have hxa := hαs x (hsmall hx).2.1
  have hyb := hβt y (hsmall hy).2.2
  have hpR : ((k' * x + α : ℝ) : ℂ) + (((σ : ℤ) : ℝ) * (k * y + β) : ℝ) * I ∈
      Icc 0 a ×ℂ uIcc 0 (((σ : ℤ) : ℝ) * b) :=
    ⟨by simpa using hxa, by simpa using hσ _ hyb⟩
  constructor
  · -- the vertical position
    have h1 := hV.tendsto_hseg ordConnected_Ioo (hhor y (hsmall hy).1) (hsmall hx).1 h0J
    have hm : D.IsVSeg (fun u : ℝ => R (((σ : ℤ) : ℂ) * (u * I) + 0)) (Icc 0 b) :=
      isVSeg_comp hR σ 0 fun u hu => ⟨by simpa using ha0.le, by simpa using hσ u hu⟩
    have h2 := tendsto_vdist_vseg P hyb hm (ξ := fun j => B j (f (x + y * I)))
      ((tendsto_vdist_of_tendsto h1 (hβ y (hsmall hy).2.2).1).congr fun j =>
        (vdist_leaf hw₁ _ (by simpa using hRw₁) 0).symm)
      ((tendsto_vdist_of_tendsto h1 (hβ y (hsmall hy).2.2).2).congr fun j =>
        (vdist_leaf hw₂ _ (by simpa [mul_assoc] using hRw₂) 0).symm)
    refine tendsto_vdist_of_tendsto h2 (tendsto_const_nhds.congr fun j => ?_)
    refine (vdist_nonneg D _ _).antisymm ((vdist_le_of_isNatural hR hRc
      ⟨by simpa using ha0.le, by simpa using hσ _ hyb⟩ hpR).trans_eq ?_)
    simp
  · -- the horizontal position
    have h1 := hH.tendsto_hseg (s := Neg.neg ⁻¹' J) (g := fun t : ℝ => f (x + (-t : ℝ) * I))
      (t := -y) (u := 0)
      (ordConnected_Ioo.preimage_anti fun a b => neg_le_neg)
      (isHSeg_rotate.2 (by simpa using hver x (hsmall hx).1)) (by simpa using (hsmall hy).1)
      (by simpa using h0J)
    have hm : D.rotate.IsVSeg (fun u : ℝ => R (((1 : ℤˣ) : ℤ) * u + 0)) (Icc 0 a) :=
      isVSeg_rotate.2 (isHSeg_comp hR 1 0 fun u hu => ⟨by simpa using hu, by simp⟩)
    simp only [neg_neg, neg_zero] at h1
    have h2 := tendsto_vdist_vseg P.rotate hxa hm (ξ := fun j => A j (f (x + y * I)))
      ((tendsto_vdist_of_tendsto h1 (hα x (hsmall hx).2.1).1).congr fun j =>
        (vdist_leaf (isHSeg_rotate_univ.2 hv₁) _ (by simpa using hRv₁) 0).symm)
      ((tendsto_vdist_of_tendsto h1 (hα x (hsmall hx).2.1).2).congr fun j =>
        (vdist_leaf (isHSeg_rotate_univ.2 hv₂) _ (by simpa using hRv₂) 0).symm)
    refine tendsto_vdist_of_tendsto h2 (tendsto_const_nhds.congr fun j => ?_)
    refine (vdist_nonneg D.rotate _ _).antisymm ((vdist_rotate_le_of_isNatural hR hRc
      ⟨by simpa using hxa, by simp⟩ hpR).trans_eq ?_)
    simp

end FurtherTheorems.PseudoAnosov
