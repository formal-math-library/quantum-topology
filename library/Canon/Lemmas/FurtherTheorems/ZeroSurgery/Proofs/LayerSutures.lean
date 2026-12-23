import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet

/-!
# The sutures of a layer

A sheet that is made of copies of `R₊` near the sutures cuts the piece into layers. Each suture of
the piece is moved into the sutures of each layer: along the band to a circle of the rim, off the
edge into the film of the sutures of thin cuts, and there to the given width. So a class that
vanishes on the sutures of one layer vanishes on those of the piece.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_cut_deformation`
* `FurtherTheorems.ZeroSurgery.hasLiftOn_sutures_of_layer`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} {ε δ : ℝ}

/-- The cut of a width deforms into that of a greater admissible width, the film in it into the
sutures of that cut. -/
theorem exists_cut_deformation (h : P.IsAdmissibleWidth φ ε) (hφ : P.IsSheet φ)
    (hδ : δ ∈ Ioo 0 ε) :
    ∃ K : ℝ × N → N, Continuous K ∧ (∀ x, K (0, x) = x) ∧
      (∀ x, 0 ≤ P.cutHeight φ ε x → K (1, x) = x) ∧
      ∀ x, 0 ≤ P.cutHeight φ δ x → (∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ P.cutHeight φ δ (K (t, x))) ∧
        0 ≤ P.cutHeight φ ε (K (1, x)) ∧
        (x ∈ P.sutureFilm φ ε → P.cutHeight φ ε (K (1, x)) = 0 ∧ P.cutSign φ (K (1, x)) = 0) := by
  classical
  set w : ℝ → ℝ := fun s => δ + (ε - δ) * s
  have hlt : 0 < ε - δ := sub_pos.2 hδ.2
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, w s ∈ Ioc 0 ε := fun s hs => by
    constructor <;> simp only [w] <;> nlinarith [hs.1, hs.2, hδ.1]
  obtain ⟨e, he, he', -, -, heS⟩ := hφ.isSheetFamily.exists_cutMotion (W := univ) isOpen_univ
    (subset_univ _) (w := w) (contDiff_const.add (contDiff_const.mul contDiff_id))
    fun s hs => h.mono (hw s hs)
  set u : N → ℝ := fun z => Piece.cutGauge φ z * P.height z
  have hu : Continuous u := ((Complex.continuous_normSq.comp
    (hφ.contMDiff.continuous.sub continuous_const)).mul P.continuous_height)
  set τ : N → ℝ := fun z => (min ε (u z) - δ) / (ε - δ)
  have hτc : Continuous τ := ((continuous_const.min hu).sub continuous_const).div_const _
  set r : ℝ × N → N := fun p => e (τ p.2 + p.1 * (1 - τ p.2)) ((e (τ p.2)).symm p.2)
  have hrc : Continuous r := he.comp (Continuous.prodMk (by fun_prop)
    (he'.comp ((hτc.comp continuous_snd).prodMk continuous_snd)))
  have hmem : ∀ c z, 0 ≤ P.cutHeight φ c z ↔ c ≤ u z := fun c z => sub_nonneg
  -- below the width a point moves along its motion to the width
  have hlow (z) (hδz : δ ≤ u z) (hzε : u z ≤ ε) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      u (r (t, z)) = u z + t * (ε - u z) ∧
        (P.cutSign φ (r (t, z)) = 0 ↔ P.cutSign φ z = 0) := by
    have hτ : τ z ∈ Icc (0 : ℝ) 1 := by
      simp only [τ, min_eq_right hzε]
      exact ⟨div_nonneg (sub_nonneg.2 hδz) hlt.le, (div_le_one hlt).2 (by linarith)⟩
    have hwτ : w (τ z) = u z := by
      simp only [τ, w, min_eq_right hzε]
      field_simp
      ring
    set x := (e (τ z)).symm z
    obtain ⟨-, h2, h3⟩ := heS (τ z) hτ x
    rw [show e (τ z) x = z from (e (τ z)).apply_symm_apply z] at h2 h3
    have hx0 := h2.1 (show u z - w (τ z) = 0 by rw [hwτ, sub_self])
    obtain ⟨-, g2, g3⟩ := heS (τ z + t * (1 - τ z))
      ⟨by nlinarith [hτ.1, hτ.2, ht.1], by nlinarith [hτ.1, hτ.2, ht.2]⟩ x
    refine ⟨(sub_eq_zero.1 (g2.2 hx0)).trans ?_, (g3 hx0).1.trans (h3 hx0).1.symm⟩
    rw [← hwτ]
    simp only [w]
    ring
  have hfix (z) (hz : u z = ε) (t : ℝ) : r (t, z) = z := by
    have hτ : τ z = 1 := by simp [τ, hz, div_self hlt.ne']
    show e (τ z + t * (1 - τ z)) ((e (τ z)).symm z) = z
    rw [hτ, sub_self, mul_zero, add_zero]
    exact (e 1).apply_symm_apply z
  have hr0 (z) : r (0, z) = z := by
    show e (τ z + 0 * (1 - τ z)) ((e (τ z)).symm z) = z
    rw [zero_mul, add_zero]
    exact (e _).apply_symm_apply z
  refine ⟨fun p => if ε ≤ u p.2 then p.2 else r p, Continuous.if (fun p hp => ?_)
    continuous_snd hrc, fun z => ?_, fun z hz => if_pos ((hmem ε z).1 hz), fun z hz =>
      ⟨fun t ht => ?_, ?_, fun hzf => ?_⟩⟩
  · exact (hfix p.2 (frontier_le_subset_eq continuous_const (hu.comp continuous_snd) hp).symm
      p.1).symm
  · simp [hr0]
  · have hz' := (hmem δ z).1 hz
    rw [hmem]
    simp only
    split_ifs with hle
    · exact hz'
    · rw [(hlow z hz' (le_of_not_ge hle) t ht).1]
      exact hz'.trans (le_add_of_nonneg_right (mul_nonneg ht.1 (by linarith)))
  · rw [hmem]
    simp only
    split_ifs with hle
    · exact hle
    · rw [(hlow z ((hmem δ z).1 hz) (le_of_not_ge hle) 1 ⟨zero_le_one, le_rfl⟩).1]
      linarith
  · obtain ⟨h1, h2⟩ := hlow z ((hmem δ z).1 hz) hzf.1.2 1 ⟨zero_le_one, le_rfl⟩
    simp only
    split_ifs with hle
    · exact ⟨sub_eq_zero.2 (le_antisymm hzf.1.2 hle), hzf.2⟩
    · exact ⟨sub_eq_zero.2 (h1.trans (by ring)), h2.2 hzf.2⟩

/-- A child contains what the cut has in a connected open set off the sheet that meets the child. -/
theorem inter_subset_child {Q : Piece N} (hQ : P.IsChildOfWidth φ ε Q) (hφ : P.IsSheet φ)
    {A : Set N} (hA : IsOpen A) (hAc : IsPreconnected A)
    (hAs : ∀ x ∈ A, 0 < P.height x ∧ φ x ≠ 1) {x : N} (hxA : x ∈ A) (hx : x ∈ Q.side) :
    A ∩ {y | 0 ≤ P.cutHeight φ ε y} ⊆ Q.side := by
  rintro y ⟨hyA, hy⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨γ, hγ⟩ := (hA.isConnected_iff_isPathConnected.1 ⟨⟨x, hxA⟩, hAc⟩).joinedIn x hxA y hyA
  set u : N → ℝ := fun z => Piece.cutGauge φ z * P.height z
  have hu : Continuous u := ((Complex.continuous_normSq.comp
    (hφ.contMDiff.continuous.sub continuous_const)).mul P.continuous_height)
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hu.comp γ.continuous).continuousOn
  have hc : 0 < u (γ t₀) := mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 (hAs _ (hγ t₀)).2))
    (hAs _ (hγ t₀)).1
  have hε := hQ.1.1
  obtain ⟨K, hK, -, hK1, hKm⟩ := exists_cut_deformation hQ.1 hφ (δ := min (u (γ t₀)) (ε / 2))
    ⟨lt_min hc (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε)⟩
  obtain ⟨x₀, -, hx₀⟩ := hQ.2.1
  have hxs := hx
  rw [hx₀] at hxs ⊢
  rw [connectedComponentIn_eq hxs]
  have hr := isPreconnected_range (hK.comp (continuous_const.prodMk γ.continuous) :
    Continuous fun t => K (1, γ t))
  refine hr.subset_connectedComponentIn ⟨0, ?_⟩ ?_ ⟨1, ?_⟩
  · exact (congrArg (fun z => K (1, z)) γ.source).trans (hK1 x (hQ.cutHeight_nonneg hx))
  · rintro _ ⟨t, rfl⟩
    exact (hKm (γ t) (sub_nonneg.2 ((min_le_left _ _).trans (ht₀ (mem_univ t))))).2.1
  · exact (congrArg (fun z => K (1, z)) γ.target).trans (hK1 y hy)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {Q Q₂ Q' : Piece M}
  {χ : M → ℂ} {u o : M → ℝ} {e : M × ℝ → M} {a b : ℝ → ℝ} {n : ℕ}

/-- **The sutures of a layer**: let a sheet climb `n` times at the sutures and let the layers of its
turns be connected. A class that vanishes on the sutures of one layer vanishes on those of the
piece. -/
theorem hasLiftOn_sutures_of_layer (hχ : Q.IsSheet χ) (hs : Q.HasSameSets Q₂)
    (he : Q₂.IsBandChart δ e) (hδ : δ ∈ Ioc (0 : ℝ) 1) (ho : Q₂.IsSideChoice δ o)
    (ha : IsProfile δ n a) (hb : IsProfile δ n b) (hu : ContinuousOn u Q.side)
    (hχu : ∀ x ∈ Q.side, χ x = -(Circle.exp (2 * π * u x) : ℂ))
    (hedge : ∀ x ∈ Q.edge, u x = (1 - o x) * a (Q₂.sign x) + o x * b (Q₂.sign x + δ))
    (hlayer : ∀ k : ℤ, IsPreconnected {x | 0 < Q.height x ∧ u x ∈ Ioo (k - 1 / 2 : ℝ) (k + 1 / 2)})
    (hmem : ∀ x ∈ Q.side, u x ∈ Ioo (-1 / 2 : ℝ) (n + 1 / 2))
    (hQ' : Q.IsChildOfWidth χ ε Q') {G : M → Circle} (hG : ContinuousOn G Q.side)
    (hl : HasLiftOn G Q'.sutures) : HasLiftOn G Q.sutures := by
  have hes : Q.edge ⊆ Q.side := Piece.edge_subset_side
  have hre (x) (hx : x ∈ Q.side) : (χ x).re = -Real.cos (2 * π * u x) := by
    rw [hχu x hx, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him (x) (hx : x ∈ Q.side) : (χ x).im = -Real.sin (2 * π * u x) := by
    rw [hχu x hx, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hone (x) (hx : x ∈ Q.side) (j : ℤ) (h : u x = j - 1 / 2) : χ x = 1 := by
    have h1 : 2 * π * u x = j * (2 * π) - π := by rw [h]; ring
    refine Complex.ext ?_ ?_
    · rw [hre x hx, h1, Real.cos_sub_pi, neg_neg, Real.cos_int_mul_two_pi, Complex.one_re]
    · rw [him x hx, h1, Real.sin_sub_pi, neg_neg, show (j : ℝ) * (2 * π) = (2 * j : ℤ) * π by
        push_cast; ring, Real.sin_int_mul_pi, Complex.one_im]
  have hne (x) (hx : x ∈ Q.side) (j : ℤ) (h : u x ∈ Ioo (j - 1 / 2 : ℝ) (j + 1 / 2)) : χ x ≠ 1 :=
    fun h1 => by
    have h2 := hre x hx
    have h3 := him x hx
    rw [h1, show 2 * π * u x = 2 * π * (u x - j) + j * (2 * π) by ring] at h2 h3
    rw [Real.cos_add_int_mul_two_pi, Complex.one_re] at h2
    rw [Real.sin_add_int_mul_two_pi, Complex.one_im] at h3
    have h4 : 2 * π * (u x - j) = 0 := (Real.sin_eq_zero_iff_of_lt_of_lt
      (by nlinarith [Real.pi_pos, h.1]) (by nlinarith [Real.pi_pos, h.2])).1 (by linarith)
    rw [h4, Real.cos_zero] at h2
    norm_num at h2
  obtain ⟨x₀, hx₀, hx₀s⟩ := hQ'.2.1
  have hx₀' : x₀ ∈ Q'.side := by
    rw [hx₀s]
    exact mem_connectedComponentIn hx₀
  have hcut (c) (hc : 0 < c) (x) (hx : 0 ≤ Q.cutHeight χ c x) : 0 < Q.height x ∧ χ x ≠ 1 := by
    have h1 : 0 < Piece.cutGauge χ x * Q.height x := hc.trans_le (sub_nonneg.1 hx)
    exact ⟨pos_of_mul_pos_right h1 (Complex.normSq_nonneg _), fun h => by
      rw [Piece.cutGauge, h, sub_self, map_zero, zero_mul] at h1
      exact h1.false⟩
  have hε := hQ'.1.1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, u x₀ ∈ Ioo (k - 1 / 2 : ℝ) (k + 1 / 2) := by
    have h1 := Int.floor_le (u x₀ + 1 / 2)
    refine ⟨⌊u x₀ + 1 / 2⌋, lt_of_le_of_ne (by linarith) fun h => (hcut ε hε x₀ hx₀).2
      (hone x₀ (hcut ε hε x₀ hx₀).1.le _ h.symm), ?_⟩
    linarith [Int.lt_floor_add_one (u x₀ + 1 / 2)]
  have hk0 : 0 ≤ k ∧ k ≤ n := by
    have h1 := hmem x₀ (hcut ε hε x₀ hx₀).1.le
    have h2 : (-1 : ℝ) < k := by linarith [h1.1, hk.2]
    have h3 : (k : ℝ) < n + 1 := by linarith [h1.2, hk.1]
    norm_cast at h2 h3
    omega
  -- connected sets off the sheet stay in the layer
  have hstay {S : Set M} (hS : IsPreconnected S) (hSs : S ⊆ Q.side) (hS1 : ∀ x ∈ S, χ x ≠ 1)
      {x y : M} (hx : x ∈ S) (hy : y ∈ S) (h : u x ∈ Ioo (k - 1 / 2 : ℝ) (k + 1 / 2)) :
      u y ∈ Ioo (k - 1 / 2 : ℝ) (k + 1 / 2) := by
    have h1 := (hS.image u (hu.mono hSs)).ordConnected
    refine ⟨lt_of_not_ge fun h' => ?_, lt_of_not_ge fun h' => ?_⟩
    · obtain ⟨z, hz, hzu⟩ := h1.out (mem_image_of_mem u hy) (mem_image_of_mem u hx) ⟨h', h.1.le⟩
      exact hS1 z hz (hone z (hSs hz) k hzu)
    · obtain ⟨z, hz, hzu⟩ := h1.out (mem_image_of_mem u hx) (mem_image_of_mem u hy) ⟨h.2.le, h'⟩
      exact hS1 z hz (hone z (hSs hz) (k + 1) (by rw [hzu]; push_cast; ring))
  -- the points of the fibres of the band that lie on the layer
  obtain ⟨α, hα, hα'⟩ : ∃ α ∈ Icc 0 δ, k = 0 ∧ α = 0 ∨ 0 < α ∧ a α = k - 1 / 2 := by
    rcases hk0.1.eq_or_lt with h | h
    · exact ⟨0, ⟨le_rfl, hδ.1.le⟩, .inl ⟨h.symm, rfl⟩⟩
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast h
    have h2 : (k : ℝ) ≤ n := by exact_mod_cast hk0.2
    obtain ⟨α, hα, hα'⟩ := intermediate_value_Icc hδ.1.le ha.contDiff.continuous.continuousOn
      (show (k - 1 / 2 : ℝ) ∈ Icc (a 0) (a δ) by
        rw [ha.eq_zero 0 le_rfl, ha.eq_natCast δ le_rfl]
        constructor <;> linarith)
    refine ⟨α, hα, .inr ⟨lt_of_le_of_ne hα.1 fun h => ?_, hα'⟩⟩
    rw [← h, ha.eq_zero 0 le_rfl] at hα'
    linarith
  obtain ⟨β, hβ, hβ'⟩ : ∃ β ∈ Icc (-δ) 0, k = n ∧ β = 0 ∨ β < 0 ∧ b (β + δ) = k + 1 / 2 := by
    rcases hk0.2.eq_or_lt with h | h
    · exact ⟨0, ⟨by linarith [hδ.1], le_rfl⟩, .inl ⟨h, rfl⟩⟩
    have h1 : (0 : ℝ) ≤ k := by exact_mod_cast hk0.1
    have h2 : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
    obtain ⟨β, hβ, hβ'⟩ := intermediate_value_Icc hδ.1.le hb.contDiff.continuous.continuousOn
      (show (k + 1 / 2 : ℝ) ∈ Icc (b 0) (b δ) by
        rw [hb.eq_zero 0 le_rfl, hb.eq_natCast δ le_rfl]
        constructor <;> linarith)
    refine ⟨β - δ, ⟨by linarith [hβ.1], by linarith [hβ.2]⟩, .inr ⟨?_, by rwa [sub_add_cancel]⟩⟩
    refine sub_neg.2 (lt_of_le_of_ne hβ.2 fun h => ?_)
    rw [h, hb.eq_natCast δ le_rfl] at hβ'
    linarith
  have hsut : Q₂.sutures = Q.sutures := hs.sutures_eq
  have h01 (x) (hx : x ∈ Q.sutures) : o x = 0 ∨ o x = 1 := by
    rw [← hsut] at hx
    exact ho.eq_zero_or_one hx.1 (by rw [hx.2, abs_zero]; exact hδ.1.le)
  set θ : M → ℝ := fun x => (1 - o x) * α + o x * β
  have hθ (x) : θ x ∈ Icc (-δ) δ := by
    have h1 := ho.mem_Icc x
    constructor <;> simp only [θ] <;> nlinarith [h1.1, h1.2, hα.1, hα.2, hβ.1, hβ.2]
  have hoe (x) (hx : x ∈ Q.sutures) (t) (ht : t ∈ Icc (-δ) δ) : o (e (x, t)) = o x := by
    rw [← hsut] at hx
    have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [hδ.1], hδ.1.le⟩
    have hS := he.isPreconnected_image (singleton_subset_iff.2 hx) subset_rfl
      isPreconnected_singleton isPreconnected_Icc
    have hcount : (o '' (e '' {x} ×ˢ Icc (-δ) δ)).Countable :=
      ((Set.toFinite ({0, 1} : Set ℝ)).countable).mono (by
        rintro _ ⟨_, ⟨⟨x, t⟩, ⟨rfl, ht⟩, rfl⟩, rfl⟩
        exact ho.eq_zero_or_one (he.mem_edge hx ht) (by
          rw [he.sign x hx t ht]
          exact abs_le.2 ht))
    have h1 := hcount.isTotallyDisconnected _ subset_rfl
      (hS.image _ ho.contMDiff.continuous.continuousOn)
      (mem_image_of_mem _ (mem_image_of_mem e (mk_mem_prod rfl ht)))
      (mem_image_of_mem _ (mem_image_of_mem e (mk_mem_prod rfl h0)))
    rw [h1, he.zero x hx]
  set f : M → M := fun x => e (x, θ x)
  have hfe (x) (hx : x ∈ Q.sutures) : f x ∈ Q.edge := by
    rw [← hsut] at hx
    rw [← hs.edge_eq]
    exact he.mem_edge hx (hθ x)
  have hf (x) (hx : x ∈ Q.sutures) : f x ∈ Q.sutures ∧ u (f x) = k ∨ f x ∈ Q.rim χ ∧
      (u (f x) = k - 1 / 2 ∧ 0 < Q.sign (f x) ∨ u (f x) = k + 1 / 2 ∧ Q.sign (f x) < 0) := by
    have hx' : x ∈ Q₂.sutures := hsut ▸ hx
    have h1 := hfe x hx
    have hsg : Q₂.sign (f x) = θ x := he.sign x hx' _ (hθ x)
    have h2 := hedge _ h1
    rw [hsg, hoe x hx _ (hθ x)] at h2
    rcases h01 x hx with h | h
    · have h3 : θ x = α := by simp [θ, h]
      rw [h, h3, sub_zero, one_mul, zero_mul, add_zero] at h2
      rcases hα' with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · refine .inl ⟨?_, by rw [h2, h5, ha.eq_zero 0 le_rfl, h4, Int.cast_zero]⟩
        rwa [show f x = x by simp only [f]; rw [h3, h5, he.zero x hx']]
      · exact .inr ⟨⟨h1, hone _ (hes h1) k (h2.trans h5)⟩,
          .inl ⟨h2.trans h5, (hs.sign_pos_iff h1).1 (by rwa [hsg, h3])⟩⟩
    · have h3 : θ x = β := by simp [θ, h]
      rw [h, h3, sub_self, one_mul, zero_mul, zero_add] at h2
      rcases hβ' with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · refine .inl ⟨?_, by rw [h2, h5, zero_add, hb.eq_natCast δ le_rfl, h4, Int.cast_natCast]⟩
        rwa [show f x = x by simp only [f]; rw [h3, h5, he.zero x hx']]
      · refine .inr ⟨⟨h1, hone _ (hes h1) (k + 1) (by rw [h2, h5]; push_cast; ring)⟩,
          .inr ⟨h2.trans h5, lt_of_not_ge fun h6 => ?_⟩⟩
        rcases h6.eq_or_lt with h6 | h6
        · have := (hs.sign_eq_zero_iff h1).2 h6.symm
          rw [hsg, h3] at this
          exact h4.ne this
        · have := (hs.sign_pos_iff h1).2 h6
          rw [hsg, h3] at this
          exact h4.not_gt this
  have hSc := Q.isCompact_sutures
  have hRc : IsCompact (Q.rim χ) := Q.isCompact_edge.inter_right
    (isClosed_singleton.preimage hχ.contMDiff.continuous)
  have hus (x) (hx : x ∈ Q.sutures) : u x = 0 ∨ u x = n := by
    have h1 := hedge x hx.1
    rw [(hs.sign_eq_zero_iff hx.1).2 hx.2, ha.eq_zero 0 le_rfl, zero_add,
      hb.eq_natCast δ le_rfl] at h1
    rcases h01 x hx with h | h <;> rw [h] at h1 <;> simp [h1]
  have hS1 (x) (hx : x ∈ Q.sutures) : χ x ≠ 1 := by
    rcases hus x hx with h | h
    · exact hne x (hes hx.1) 0 (by rw [h]; norm_num)
    · exact hne x (hes hx.1) n (by rw [h]; push_cast; constructor <;> linarith)
  obtain ⟨Φ, hΦ, hΦ0, O, -, hRO, τ₀, hτ₀, hpush⟩ := hχ.exists_push hSc subset_rfl hS1 hRc
    subset_rfl fun x hx h => hS1 x ⟨hx.1, h⟩ hx.2
  obtain ⟨τ, hτ, hτs, hτr⟩ : ∃ τ ∈ Ioc 0 τ₀, (∀ x ∈ Q.sutures ∪ Q.rim χ,
      Piece.cutGauge χ (Φ (τ, x)) * Q.height (Φ (τ, x)) < ε ∧
        (Φ (τ, x) ∈ Q.side → |u (Φ (τ, x)) - u x| < 1 / 2)) ∧
      ∀ x ∈ Q.rim χ, 0 < Q.sign (Φ (τ, x)) * Q.sign x := by
    have hΦt (y) : Tendsto Φ (𝓝 (0, y)) (𝓝 y) := by
      have := hΦ.tendsto (0, y)
      rwa [hΦ0] at this
    have h1 := (hSc.union hRc).eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t x => Piece.cutGauge χ (Φ (t, x)) * Q.height (Φ (t, x)) < ε ∧
        (x ∈ Q.side → Φ (t, x) ∈ Q.side → |u (Φ (t, x)) - u x| < 1 / 2)) fun y hy => by
      have hy0 : y ∈ Q.edge := hy.elim (fun h => h.1) fun h => h.1
      have hc : Continuous fun z => Piece.cutGauge χ z * Q.height z :=
        (Complex.continuous_normSq.comp (hχ.contMDiff.continuous.sub continuous_const)).mul
          Q.continuous_height
      have h2 := eventually_nhdsWithin_iff.1 ((hu y (hes hy0)).eventually
        (Metric.ball_mem_nhds (u y) (show (0 : ℝ) < 1 / 4 by norm_num)))
      filter_upwards [(hΦt y).eventually (hc.continuousAt.eventually (gt_mem_nhds
        (show Piece.cutGauge χ y * Q.height y < ε by
          rw [show Q.height y = 0 from hy0, mul_zero]
          exact hε))), (hΦt y).eventually h2, continuousAt_snd.eventually h2] with p h3 h4 h5
      refine ⟨h3, fun h6 h7 => ?_⟩
      have h8 := h4 h7
      have h9 := h5 h6
      rw [Real.dist_eq, abs_lt] at h8 h9
      exact abs_lt.2 ⟨by linarith [h8.1, h9.2], by linarith [h8.2, h9.1]⟩
    have h2 := hRc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun t x => 0 < Q.sign (Φ (t, x)) * Q.sign x) fun y hy => by
      have h3 : Q.sign y ≠ 0 := fun h => hS1 y ⟨hy.1, h⟩ hy.2
      refine (((Q.continuous_sign.comp hΦ).mul (Q.continuous_sign.comp
        continuous_snd)).continuousAt.eventually (lt_mem_nhds ?_) :)
      show 0 < Q.sign (Φ (0, y)) * Q.sign y
      rw [hΦ0]
      exact mul_self_pos.2 h3
    obtain ⟨τ, ⟨h3, h4⟩, h5⟩ :=
      (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT hτ₀)).exists
    exact ⟨τ, h5, fun x hx => ⟨(h3 x hx).1, (h3 x hx).2 (hes (hx.elim (fun h => h.1)
      fun h => h.1))⟩, h4⟩
  have hfk (x) (hx : x ∈ Q.sutures) : f x ∈ Q.sutures ∪ Q.rim χ := (hf x hx).imp And.left And.left
  -- the points pushed off the edge lie in the film of the layer
  have hz (x) (hx : x ∈ Q.sutures) : 0 < Q.height (Φ (τ, f x)) ∧
      Piece.cutGauge χ (Φ (τ, f x)) * Q.height (Φ (τ, f x)) < ε ∧
      Q.cutSign χ (Φ (τ, f x)) = 0 ∧ u (Φ (τ, f x)) ∈ Ioo (k - 1 / 2 : ℝ) (k + 1 / 2) := by
    obtain ⟨h1, h2, h3⟩ := hpush τ hτ (f x) (hes (hfe x hx))
    obtain ⟨h4, h5⟩ := hτs (f x) (hfk x hx)
    refine ⟨h1, h4, h2 (hfk x hx), ?_⟩
    have h6 := abs_lt.1 (h5 h1.le)
    rcases hf x hx with ⟨-, h7⟩ | ⟨h7, h8⟩
    · rw [h7] at h6
      exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
    have h9 := h3 (hRO h7) h7.1 (by rw [h7.2, Complex.one_im, mul_zero])
    have h10 := hτr (f x) h7
    rw [him _ h1.le] at h9
    have hπ := Real.pi_pos
    rcases h8 with ⟨h8, h11⟩ | ⟨h8, h11⟩ <;> rw [h8] at h6
    · have h12 := pos_of_mul_pos_left h10 h11.le
      refine ⟨lt_of_not_ge fun h => ?_, by linarith [h6.2]⟩
      have h13 := Real.sin_nonneg_of_nonneg_of_le_pi
        (show 0 ≤ 2 * π * (u (Φ (τ, f x)) - (k - 1)) by nlinarith [h6.1]) (by nlinarith)
      rw [show 2 * π * (u (Φ (τ, f x)) - (k - 1)) =
        2 * π * u (Φ (τ, f x)) - (k - 1 : ℤ) * (2 * π) by push_cast; ring,
        Real.sin_sub_int_mul_two_pi] at h13
      nlinarith
    · have h12 := neg_of_mul_pos_left h10 h11.le
      refine ⟨by linarith [h6.1], lt_of_not_ge fun h => ?_⟩
      have h13 := Real.sin_nonneg_of_nonneg_of_le_pi
        (show 0 ≤ 2 * π * (u (Φ (τ, f x)) - k) - π by nlinarith) (by nlinarith [h6.2])
      rw [Real.sin_sub_pi, show 2 * π * (u (Φ (τ, f x)) - k) =
        2 * π * u (Φ (τ, f x)) - k * (2 * π) by ring, Real.sin_sub_int_mul_two_pi] at h13
      nlinarith
  have hθc : Continuous θ := by
    have := ho.contMDiff.continuous
    fun_prop
  have hfc : ContinuousOn f Q.sutures := he.continuousOn.comp
    (continuous_id.prodMk hθc).continuousOn fun x hx => ⟨hsut ▸ hx, hθ x⟩
  have hzc : ContinuousOn (fun x => Φ (τ, f x)) Q.sutures :=
    hΦ.comp_continuousOn (continuousOn_const.prodMk hfc)
  have hgc : Continuous fun z => Piece.cutGauge χ z * Q.height z :=
    (Complex.continuous_normSq.comp (hχ.contMDiff.continuous.sub continuous_const)).mul
      Q.continuous_height
  obtain ⟨c, hc, hcz⟩ := hSc.exists_forall_le' (hgc.comp_continuousOn hzc) (a := 0) fun x hx =>
    mul_pos (Complex.normSq_pos.2 (sub_ne_zero.2 (hne _ (hz x hx).1.le k (hz x hx).2.2.2)))
      (hz x hx).1
  obtain ⟨K, hK, hK0, -, hKm⟩ := exists_cut_deformation hQ'.1 hχ (δ := min c (ε / 2))
    ⟨lt_min hc (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε)⟩
  have hcz' (x) (hx : x ∈ Q.sutures) : 0 ≤ Q.cutHeight χ (min c (ε / 2)) (Φ (τ, f x)) :=
    sub_nonneg.2 ((min_le_left _ _).trans (hcz x hx))
  have hmin : 0 < min c (ε / 2) := lt_min hc (half_pos hε)
  have hend (x) (hx : x ∈ Q.sutures) : K (1, Φ (τ, f x)) ∈ Q'.sutures := by
    obtain ⟨h1, h2, h3⟩ := hKm _ (hcz' x hx)
    obtain ⟨h4, h5, h6, h7⟩ := hz x hx
    obtain ⟨h8, h9⟩ := h3 ⟨⟨hmin.trans_le (sub_nonneg.1 (hcz' x hx)), h5.le⟩, h6⟩
    have h10 : u (K (1, Φ (τ, f x))) ∈ Ioo (k - 1 / 2 : ℝ) (k + 1 / 2) := by
      refine hstay (S := (fun t => K (t, Φ (τ, f x))) '' Icc 0 1)
        (isPreconnected_Icc.image _ (hK.comp (Continuous.prodMk_left _)).continuousOn) ?_ ?_
        ⟨0, ⟨le_rfl, zero_le_one⟩, hK0 _⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ h7
      · rintro _ ⟨t, ht, rfl⟩
        exact (hcut _ hmin _ (h1 t ht)).1.le
      · rintro _ ⟨t, ht, rfl⟩
        exact (hcut _ hmin _ (h1 t ht)).2
    rw [hQ'.sutures_eq, hQ'.edge_eq]
    refine ⟨⟨inter_subset_child hQ' hχ ?_ (hlayer k) (fun y hy => ⟨hy.1, hne y hy.1.le k hy.2⟩)
      ⟨(hcut ε hε x₀ hx₀).1, hk⟩ hx₀' ⟨⟨(hcut ε hε _ h2).1, h10⟩, h2⟩, h8⟩, h9⟩
    exact (hu.mono fun y (hy : 0 < Q.height y) => le_of_lt hy).isOpen_inter_preimage
      (isOpen_lt continuous_const Q.continuous_height) isOpen_Ioo
  have hI {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  have hK1 : HasLiftOn (fun x => G (K (1, Φ (τ, f x)))) Q.sutures := by
    obtain ⟨ξ, hξ, hξG⟩ := hl
    exact ⟨fun x => ξ (K (1, Φ (τ, f x))), hξ.comp (hK.comp_continuousOn
      (continuousOn_const.prodMk hzc)) hend, fun x hx => hξG _ (hend x hx)⟩
  have hK2 : HasLiftOn (fun x => G (Φ (τ, f x))) Q.sutures := by
    have h := hasLiftOn_of_homotopy (S := Q.sutures)
      (H := fun p => G (K (1 - p.1, Φ (τ, f p.2)))) (hG.comp (hK.comp_continuousOn
        ((by fun_prop : Continuous fun p : ℝ × M => 1 - p.1).continuousOn.prodMk
          (hzc.comp continuousOn_snd fun p hp => hp.2))) fun p hp =>
            (hcut _ hmin _ ((hKm _ (hcz' p.2 hp.2)).1 _ (hI hp.1))).1.le) (by simpa using hK1)
    simpa [hK0] using h
  have hK3 : HasLiftOn (fun x => G (f x)) Q.sutures := by
    have h := hasLiftOn_of_homotopy (S := Q.sutures)
      (H := fun p => G (Φ ((1 - p.1) * τ, f p.2))) (hG.comp (hΦ.comp_continuousOn
        ((by fun_prop : Continuous fun p : ℝ × M => (1 - p.1) * τ).continuousOn.prodMk
          (hfc.comp continuousOn_snd fun p hp => hp.2))) fun p hp => ?_) (by simpa using hK2)
    · simpa [hΦ0] using h
    have h1 := mul_nonneg (hI hp.1).1 hτ.1.le
    have h2 := hes (hfe p.2 hp.2)
    rcases h1.eq_or_lt with h3 | h3
    · show Φ ((1 - p.1) * τ, f p.2) ∈ Q.side
      rwa [← h3, hΦ0]
    · exact (hpush _ ⟨h3, (mul_le_of_le_one_left hτ.1.le (hI hp.1).2).trans hτ.2⟩ _ h2).1.le
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith [hδ.1], hδ.1.le⟩
  have hmaps : MapsTo (fun p : ℝ × M => (p.2, (1 - p.1) * θ p.2)) (Icc (0 : ℝ) 1 ×ˢ Q.sutures)
      (Q₂.sutures ×ˢ Icc (-δ) δ) := fun p hp => by
    have h1 := (convex_Icc (-δ) δ).smul_mem_of_zero_mem h0 (hθ p.2) (hI hp.1)
    exact ⟨hsut ▸ hp.2, h1⟩
  obtain ⟨ξ, hξ, hξG⟩ := hasLiftOn_of_homotopy (S := Q.sutures)
    (H := fun p => G (e (p.2, (1 - p.1) * θ p.2))) (hG.comp (he.continuousOn.comp
      (by fun_prop : Continuous fun p : ℝ × M => (p.2, (1 - p.1) * θ p.2)).continuousOn hmaps)
        fun p hp => hes (hs.edge_eq ▸ he.mem_edge (hmaps hp).1 (hmaps hp).2)) (by simpa using hK3)
  exact ⟨ξ, hξ, fun x hx => (hξG x hx).trans (by simp [he.zero x (hsut ▸ hx)])⟩

end FurtherTheorems.ZeroSurgery
