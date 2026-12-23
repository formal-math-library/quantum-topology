/-
Cusp data of a univalent equivariant map.
-/
import Canon.Lemmas.Kleinian.Gluing.Cusp
import Canon.Lemmas.Kleinian.Jordan.Component
import Canon.Lemmas.Kleinian.Jordan.CuspLimit
import Canon.Lemmas.Kleinian.Uniformisation.Unique.Marking

/-!
# Cusp data of an equivariant Riemann map

Let a group act on the upper half-plane by real matrices so that translates of a compact set and
of horodiscs at parabolic points cover it, and let a univalent map
carry the action to one by Möbius transformations.  The horodiscs and the limits of the map along
them form the cusp data of the map.  In the coordinates of a cusp the orbit of the base point is
below some height, so a power of the parabolic element moves it into a fixed rectangle.

## Main results

* `Kleinian.Gluing.bddAbove_im_smul`: in the coordinates of a cusp an orbit is bounded above.
* `Kleinian.Jordan.exists_hasCuspData`: the cusp data.
-/

open Filter Topology Set Hyperbolic Kleinian.Uniformisation
open UpperHalfPlane (ofComplex)
open scoped MatrixGroups OnePoint UpperHalfPlane

noncomputable section

namespace Kleinian.Gluing

/-- An element of a discrete group fixing the fixed point of a translation of the group does not
shrink heights. -/
theorem one_le_apply_zero_zero_sq {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] {k h : SL(2, ℝ)}
    (hk : k ∈ Γ) (hh : h ∈ Γ) (hk0 : k 1 0 = 0) (hkd : k 0 0 = k 1 1) (hb : k 0 1 ≠ 0)
    (hh0 : h 1 0 = 0) : 1 ≤ h 0 0 ^ 2 := by
  by_contra! hlt
  have hdet : h 0 0 * h 1 1 = 1 := by
    have := h.det_coe
    rwa [Matrix.det_fin_two, hh0, mul_zero, sub_zero] at this
  have ha : 0 < h 0 0 ^ 2 := by
    have : h 0 0 ≠ 0 := fun e => by simp [e] at hdet
    positivity
  have hconj : ∀ n : ℕ, h ^ n * k * (h ^ n)⁻¹ ∈ Γ ∧ (h ^ n * k * (h ^ n)⁻¹) 1 0 = 0 ∧
      (h ^ n * k * (h ^ n)⁻¹) 0 0 = (h ^ n * k * (h ^ n)⁻¹) 1 1 ∧
      (h ^ n * k * (h ^ n)⁻¹) 0 1 = (h 0 0 ^ 2) ^ n * k 0 1 := by
    intro n
    induction n with
    | zero => simp [hk, hk0, hkd]
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      have e : h ^ (n + 1) * k * (h ^ (n + 1))⁻¹ = h * (h ^ n * k * (h ^ n)⁻¹) * h⁻¹ := by
        rw [pow_succ']; group
      rw [e]
      set x := h ^ n * k * (h ^ n)⁻¹
      have e10 : (h * x * h⁻¹) 1 0 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h2, hh0]
      refine ⟨mul_mem (mul_mem hh h1) (inv_mem hh), e10, ?_, ?_⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h2, hh0, h3]
        ring
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, h2, hh0, h3]
        rw [pow_succ]
        linear_combination (h 0 0 ^ 2) * h4
  refine (Set.infinite_range_of_injective (f := fun n : ℕ => h ^ n * k * (h ^ n)⁻¹)
    fun m n e => ?_).mono ?_
    (finite_setOf_dist_le Γ UpperHalfPlane.I (dist UpperHalfPlane.I (k • UpperHalfPlane.I)))
  · have := congrArg (fun x : SL(2, ℝ) => x 0 1) e
    simp only [(hconj m).2.2.2, (hconj n).2.2.2] at this
    exact pow_right_injective₀ ha hlt.ne (mul_right_cancel₀ hb this)
  · rintro _ ⟨n, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hconj n
    refine ⟨h1, ?_⟩
    have e1 := sinh_half_dist_smul_of_eq_zero h2 h3 UpperHalfPlane.I
    have e2 := sinh_half_dist_smul_of_eq_zero hk0 hkd UpperHalfPlane.I
    rw [h4, abs_mul, abs_of_nonneg (pow_nonneg ha.le n)] at e1
    have hle : (h 0 0 ^ 2) ^ n * |k 0 1| ≤ |k 0 1| :=
      mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha.le hlt.le)
    have h5 : Real.sinh (dist UpperHalfPlane.I ((h ^ n * k * (h ^ n)⁻¹) • UpperHalfPlane.I) / 2) ≤
        Real.sinh (dist UpperHalfPlane.I (k • UpperHalfPlane.I) / 2) := by
      rw [e1, e2]; gcongr
    linarith [Real.sinh_le_sinh.1 h5]

/-- **The orbit below a horocycle.**  In coordinates in which a discrete group contains a
translation, the orbit of a point is below some height. -/
theorem bddAbove_im_smul {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] {k : SL(2, ℝ)}
    (hk : k ∈ Γ) (hk0 : k 1 0 = 0) (hkd : k 0 0 = k 1 1) (hb : k 0 1 ≠ 0) (z : ℍ) :
    BddAbove ((fun h : SL(2, ℝ) => (h • z).im) '' Γ) := by
  have hkt : (k 0 0 + k 1 1) ^ 2 = 4 := by
    have := k.det_coe
    rw [Matrix.det_fin_two, hk0, mul_zero, sub_zero, ← hkd] at this
    rw [← hkd]
    linear_combination 4 * this
  refine ⟨max z.im (|k 0 1| ^ 2 / z.im), ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  dsimp only
  have hz := z.im_pos
  have him : (h • z).im = z.im / ‖(h 1 0 : ℂ) * z + h 1 1‖ ^ 2 := by
    show ((h : GL (Fin 2) ℝ) • z).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
    simp [UpperHalfPlane.denom]
  rcases eq_or_ne (h 1 0) 0 with hc | hc
  · refine le_max_of_le_left ?_
    have hi : h⁻¹ 1 0 = 0 ∧ h⁻¹ 0 0 = h 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hc]
    have h1 := one_le_apply_zero_zero_sq hk (inv_mem hh) hk0 hkd hb hi.1
    rw [hi.2] at h1
    rw [him, hc, Complex.ofReal_zero, zero_mul, zero_add, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    exact div_le_self hz.le h1
  · refine le_max_of_le_right ?_
    have h1 := one_le_abs_mul_apply_one_zero hk hh hk0 hkt hb hc
    have h2 : |h 1 0| * z.im ≤ ‖(h 1 0 : ℂ) * z + h 1 1‖ := by
      have := Complex.abs_im_le_norm ((h 1 0 : ℂ) * z + h 1 1)
      simpa [abs_mul, abs_of_pos hz] using this
    have h3 : z.im ^ 2 ≤ |k 0 1| ^ 2 * ‖(h 1 0 : ℂ) * z + h 1 1‖ ^ 2 := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ hz.le ?_ 2
      calc z.im ≤ |k 0 1 * h 1 0| * z.im := le_mul_of_one_le_left hz.le h1
        _ = |k 0 1| * (|h 1 0| * z.im) := by rw [abs_mul, mul_assoc]
        _ ≤ _ := by gcongr
    have h4 : 0 < ‖(h 1 0 : ℂ) * z + h 1 1‖ :=
      lt_of_lt_of_le (mul_pos (abs_pos.2 hc) hz) h2
    rw [him, div_le_div_iff₀ (by positivity) hz]
    linarith

end Kleinian.Gluing

namespace Kleinian.Jordan

/-- A holomorphic injection of the half-plane has open image. -/
theorem isOpen_image_halfPlane {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im}) : IsOpen (h '' {z : ℂ | 0 < z.im}) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 ho z hz
  refine Filter.mem_of_superset (Metric.ball_mem_nhds _ ?_)
    ((Univalent.ball_subset_image (hd.mono hsub) (hi.mono hsub)).trans (image_mono hsub))
  have := StableMappingClass.Moduli.deriv_ne_zero_of_injOn ho hd hi hz
  positivity

variable {G : Type*} [Group G] {κ : Type*}

/-- A univalent map of the half-plane equivariant from an action by real matrices, whose
translates of a compact set and of horodiscs at parabolic points cover the half-plane, has cusp
data. -/
theorem exists_hasCuspData {a : G → SL(2, ℝ)} {B : G → SL(2, ℂ)}
    (ha : Tendsto (fun g => complexMatrix (a g)) cofinite (cocompact SL(2, ℂ)))
    (hB : Tendsto B cofinite (cocompact SL(2, ℂ)))
    (hamul : ∀ g g' (z : ℍ), a (g * g') • z = a g • a g' • z)
    (hBmul : ∀ g g' x,
      moebiusAtInfinity (B (g * g')) x = moebiusAtInfinity (B g) (moebiusAtInfinity (B g') x))
    {φ : OnePoint ℂ → OnePoint ℂ} {h : ℂ → ℂ} {m : SL(2, ℂ)}
    (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z)
    (hnt : (φ '' upperSphere)ᶜ.Nontrivial)
    (hequiv : ∀ g (z : ℍ), φ ((a g • z : ℍ) : ℂ) = moebiusAtInfinity (B g) (φ (z : ℂ)))
    {K : Set (OnePoint ℂ)} (hK : IsCompact K) (hKsub : K ⊆ upperSphere) (z₀ : ℍ)
    (M : κ → SL(2, ℝ)) (τ : κ → G) (hτ : ∀ j (z : ℍ), a (τ j) • M j • z = M j • ((1 : ℝ) +ᵥ z))
    {Y : κ → ℝ} (hY : ∀ j, 0 < Y j)
    (hbdd : ∀ j, BddAbove (range fun g => ((M j)⁻¹ • a g • z₀).im))
    (hcover : ∀ z : ℍ, ∃ g, ((z : ℂ) : OnePoint ℂ) ∈ moebiusAtInfinity (complexMatrix (a g)) '' K ∨
      ∃ j, ∃ u : ℍ, Y j ≤ u.im ∧ a g • M j • u = z) :
    ∃ (C : κ → Set (OnePoint ℂ)) (P : κ → OnePoint ℂ),
      HasCuspData (fun g => complexMatrix (a g)) B φ ((z₀ : ℂ) : OnePoint ℂ) K
        (fun j => horodisc (complexMatrix (M j)) (Y j)) C
        (fun j => moebiusAtInfinity (complexMatrix (M j)) ∞) P := by
  have hAmul : ∀ g g' x, moebiusAtInfinity (complexMatrix (a (g * g'))) x =
      moebiusAtInfinity (complexMatrix (a g)) (moebiusAtInfinity (complexMatrix (a g')) x) := by
    intro g g' x
    rw [← moebiusAtInfinity_mul, ← map_mul]
    exact moebiusAtInfinity_complexMatrix_congr (fun u => by rw [mul_smul, hamul]) x
  have htrans : ∀ (z : ℍ) (t : ℝ),
      (((t +ᵥ z : ℍ) : ℂ) : OnePoint ℂ) = (((z : ℂ) + t : ℂ) : OnePoint ℂ) := fun z t => by
    rw [UpperHalfPlane.coe_vadd, add_comm]
  -- the limits at the cusps
  have hlim : ∀ j, ∃ P, ∀ Y > 0, Tendsto φ (𝓝[horodisc (complexMatrix (M j)) Y]
      moebiusAtInfinity (complexMatrix (M j)) ∞) (𝓝 P) := fun j =>
    exists_tendsto_horodisc hd hi hφ hnt (image_complexMatrix_half (M j)).1
      (g := B (τ j)) fun z hz => by
      have h1 := moebiusAtInfinity_complexMatrix (M j) ⟨z, hz⟩
      have h2 := moebiusAtInfinity_complexMatrix (M j) ((1 : ℝ) +ᵥ ⟨z, hz⟩)
      rw [htrans, UpperHalfPlane.coe_mk, Complex.ofReal_one] at h2
      rw [UpperHalfPlane.coe_mk] at h1
      rw [h1, h2, ← hτ, hequiv]
  choose P hP using hlim
  have hMmem : ∀ j (u : ℍ), Y j ≤ u.im →
      (((M j • u : ℍ) : ℂ) : OnePoint ℂ) ∈ horodisc (complexMatrix (M j)) (Y j) :=
    fun j u hu => ⟨_, mem_image_of_mem _ hu, moebiusAtInfinity_complexMatrix (M j) u⟩
  -- the translates of the base point by powers
  have hpow : ∀ j (n : ℤ) (u : ℍ), a (τ j ^ n) • M j • u = M j • ((n : ℝ) +ᵥ u) := by
    intro j n
    induction n using Int.induction_on with
    | zero =>
      intro u
      have h1 := hamul 1 1 (M j • u)
      rw [mul_one, smul_left_cancel_iff] at h1
      simp [← h1]
    | succ k hk =>
      intro u
      rw [zpow_add_one, hamul, hτ, hk, vadd_vadd]
      norm_cast
    | pred k hk =>
      intro u
      have h1 := hamul (τ j ^ (-(k : ℤ) - 1)) (τ j) (M j • ((-1 : ℝ) +ᵥ u))
      rw [← zpow_add_one, sub_add_cancel, hτ, vadd_vadd, add_neg_cancel, zero_vadd, hk,
        vadd_vadd] at h1
      rw [← h1]
      push_cast
      ring_nf
  choose b hb using hbdd
  refine ⟨fun j => moebiusAtInfinity (complexMatrix (M j)) ''
      ((↑) '' (Icc (0 : ℝ) 1 ×ℂ Icc 0 (b j))), P,
    { tendsto_left := ha
      tendsto_right := hB
      mul_left := hAmul
      mul_right := hBmul
      mapsTo := fun g => mapsTo_complexMatrix_upper (a g)
      equivariant := ?_
      mem := coe_mem_upperSphere.2 z₀.im_pos
      continuousOn := ?_
      isOpen := ?_
      nontrivial := hnt
      isCompact := hK
      subset := hKsub
      cusp_subset := ?_
      closure_cusp := ?_
      cusp_mem := ?_
      isClosed_norm := fun j => ((((isCompact_Icc.reProdIm isCompact_Icc).image
        OnePoint.continuous_coe).image (continuous_moebiusAtInfinity _))).isClosed
      cusp_notMem := fun j => ?_
      tendsto_cusp := fun j => hP j (Y j) (hY j)
      cover := ?_
      exists_seq := ?_ }⟩
  · rintro g _ ⟨z, hz, rfl⟩
    have := moebiusAtInfinity_complexMatrix (a g) ⟨z, hz⟩
    rw [UpperHalfPlane.coe_mk] at this
    rw [this, hequiv]
  · refine ((continuous_moebiusAtInfinity m⁻¹).comp_continuousOn
      (f := fun x => moebiusAtInfinity m (φ x)) ?_).congr fun x _ =>
        (moebiusAtInfinity_inv_apply m (φ x)).symm
    refine continuousOn_of_forall_continuousAt ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [OnePoint.continuousAt_coe]
    have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    exact (OnePoint.continuous_coe.continuousAt.comp
      (hd.continuousOn.continuousAt (ho.mem_nhds hz))).congr
      (eventually_of_mem (ho.mem_nhds hz) fun w hw => (hφ w hw).symm)
  · have himg : moebiusHomeomorph m '' (φ '' upperSphere) =
        (↑) '' (h '' {z : ℂ | 0 < z.im}) := by
      simp only [upperSphere, image_image]
      exact image_congr fun z hz => hφ z hz
    rw [← (moebiusHomeomorph m).isOpen_image, himg]
    exact OnePoint.isOpen_image_coe.2 (isOpen_image_halfPlane hd hi)
  · rintro j _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact mapsTo_complexMatrix_upper _ (coe_mem_upperSphere.2 ((hY j).trans_le hz))
  · intro j
    rw [horodisc, ← moebiusHomeomorph_apply]
    refine (((moebiusHomeomorph _).image_closure _).symm.subset).trans ?_
    have hcl : closure ((↑) '' {z : ℂ | Y j ≤ z.im} : Set (OnePoint ℂ)) ⊆
        insert ∞ ((↑) '' {z : ℂ | Y j ≤ z.im}) := by
      intro x hx
      induction x using OnePoint.rec with
      | infty => exact mem_insert _ _
      | coe w =>
        refine Or.inr (mem_image_of_mem _ ?_)
        have hc : IsClosed {z : ℂ | Y j ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
        rw [← hc.closure_eq, OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]
        exact hx
    refine (image_mono hcl).trans ?_
    rw [image_insert_eq]
    refine insert_subset_insert ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact mapsTo_complexMatrix_upper _ (coe_mem_upperSphere.2 ((hY j).trans_le hz))
  · intro j
    rw [moebiusAtInfinity_infty]
    split_ifs
    · exact infty_mem_realCircle
    · simp [coe_mem_realCircle, complexMatrix, Complex.div_im]
  · rintro ⟨_, ⟨z, -, rfl⟩, e⟩
    exact OnePoint.coe_ne_infty z ((moebiusHomeomorph _).injective e)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, ⟨k, hk, e⟩ | ⟨j, u, hu, e⟩⟩ := hcover ⟨z, hz⟩
    · exact ⟨g, Or.inl ⟨k, hk, e⟩⟩
    have hg : ∀ w : ℍ, a g • a g⁻¹ • w = w := fun w => by
      have h1 := hamul 1 1 w
      rw [mul_one, smul_left_cancel_iff] at h1
      rw [← hamul, mul_inv_cancel, ← h1]
    set w := (M j)⁻¹ • a g⁻¹ • z₀
    set n : ℤ := ⌊w.re⌋
    have hwb : w.im ≤ b j := hb j ⟨g⁻¹, rfl⟩
    refine ⟨g * τ j ^ n, Or.inr ⟨j, _, hMmem j ((-(n : ℝ)) +ᵥ u) (by simpa using hu), ?_, ?_⟩⟩
    · rw [moebiusAtInfinity_complexMatrix, hamul, hpow, vadd_vadd, add_neg_cancel, zero_vadd, e]
    · have he : a (g * τ j ^ n)⁻¹ • z₀ = M j • ((-(n : ℝ)) +ᵥ w) := by
        rw [mul_inv_rev, ← zpow_neg, hamul, ← smul_inv_smul (M j) (a g⁻¹ • z₀), hpow]
        push_cast
        rfl
      show moebiusAtInfinity (complexMatrix (a (g * τ j ^ n)⁻¹)) _ ∈ _
      rw [moebiusAtInfinity_complexMatrix, he, ← moebiusAtInfinity_complexMatrix]
      refine mem_image_of_mem _ (mem_image_of_mem _ (Complex.mem_reProdIm.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩))
      · simp [n, Int.floor_le]
      · simp only [UpperHalfPlane.coe_re, UpperHalfPlane.vadd_re, n]
        linarith [Int.lt_floor_add_one w.re]
      · simpa using w.im_pos.le
      · simpa using hwb
  · intro j
    refine ⟨fun i => τ j ^ (i : ℤ), ?_⟩
    set w := (M j)⁻¹ • z₀
    have e : ∀ i : ℕ, moebiusAtInfinity (complexMatrix (a (τ j ^ (i : ℤ)))) ((z₀ : ℂ) : OnePoint ℂ) =
        moebiusAtInfinity (complexMatrix (M j)) (((w : ℂ) + i : ℂ) : OnePoint ℂ) := fun i => by
      rw [moebiusAtInfinity_complexMatrix, ← smul_inv_smul (M j) z₀, hpow,
        ← moebiusAtInfinity_complexMatrix, htrans]
      simp [w]
    have ht := tendsto_add_natCast_horodisc (complexMatrix (M j)) (le_refl (w : ℂ).im)
    simp only [e]
    refine ⟨tendsto_nhds_of_tendsto_nhdsWithin ht, ?_⟩
    refine ((hP j _ w.im_pos).comp ht).congr fun i => ?_
    rw [Function.comp_apply, ← e, moebiusAtInfinity_complexMatrix, hequiv]

end Kleinian.Jordan

end
