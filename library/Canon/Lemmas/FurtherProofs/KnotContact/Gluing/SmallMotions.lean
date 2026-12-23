/-
Small motions of the half plane, and how little they change a bounded map.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Equation
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Boxes
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies.EndField
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale

/-!
# Small motions

The motions of the punctures are translations and dilations near the punctures, and they move the
other points by little.  A map that is bounded at the scale changes by little along them.  Hence
discs that converge at all points are near their limit after each small motion that carries the
punctures of the limit to theirs.

## Main results

* `KnotContact.Gluing.endMotion_map_eq`, `KnotContact.Gluing.discMotion_map_eq`: the motions.
* `KnotContact.IsBoundedMap.exists_relDist_le`: bounded maps along small motions.
* `KnotContact.Gluing.exists_le_scale`: the scale near the punctures and far from them.
* `KnotContact.Compactness.TendstoDisc.exists_relDist_le`: discs near their limit after a motion.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace KnotContact.Gluing

open Compactness (TendstoDisc gradientSize punctured relDist relDist_le relDist_nonneg)
open ScaledHalfPlane (abs_scale_sub_le exists_norm_sub_le scale scale_le scale_pos)

section Motions

variable {k : ℕ} {x : Fin k → ℝ} {ρ R : ℝ} {z : ℂ}

/-- The motions near the points that they move. -/
theorem endMotion_map_eq (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|)
    (q : Fin k × Fin 2 → ℝ) {i : Fin k} (hz : ‖z - x i‖ ≤ ρ) :
    (endMotion x ρ).map q z = x i + ρ * q (i, 0) + (1 + q (i, 1)) * (z - x i) := by
  show z + ∑ j, q j • endField x ρ j z = _
  simp_rw [endField_eq hρ hx hz, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp
  ring

/-- The motions far from the points that they move. -/
theorem endMotion_map_of_le (hρ : 0 < ρ) (q : Fin k × Fin 2 → ℝ) (hz : ∀ i, 2 * ρ ≤ ‖z - x i‖) :
    (endMotion x ρ).map q z = z := by
  show z + ∑ j, q j • endField x ρ j z = _
  simp [endField_eq_zero hρ hz]

/-- The motions move points by little. -/
theorem norm_endMotion_map_sub_le (hρ : 0 < ρ) (q : Fin k × Fin 2 → ℝ) (z : ℂ) :
    ‖(endMotion x ρ).map q z - z‖ ≤ 2 * ρ * ∑ j, |q j| := by
  show ‖z + ∑ j, q j • endField x ρ j z - z‖ ≤ _
  rw [add_sub_cancel_left, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  by_cases hj : 2 * ρ ≤ ‖z - x j.1‖
  · rw [endField, bump_eq_zero hρ hj, zero_smul, norm_zero]
    positivity
  · rw [endField, norm_smul, Real.norm_of_nonneg bump_nonneg]
    refine (mul_le_of_le_one_left (norm_nonneg _) bump_le_one).trans ?_
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
      linarith
    · exact (not_le.1 hj).le

/-- The motions with dilations near infinity. -/
theorem discMotion_map_eq (q : Fin k × Fin 2 ⊕ Unit → ℝ) (z : ℂ) :
    (discMotion x ρ R).map q z =
      (endMotion x ρ).map (fun j => q (.inl j)) z + (q (.inr ()) * (1 - bump 0 R z) : ℝ) * z := by
  show z + ∑ j : Fin k × Fin 2 ⊕ Unit, _ • _ = z + _ + _
  rw [Fintype.sum_sum_type]
  simp [mul_assoc, add_assoc]

end Motions

/-- A map that is bounded at the scale moves little when the point moves little at the scale. -/
theorem _root_.KnotContact.IsBoundedMap.exists_relDist_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ {L : Set Phase} {X : Finset ℂ} {w : ℂ → Phase}, X.Nonempty → IsBoundedMap L X C w →
      ∀ z ∈ upperHalf \ X, ∀ y ∈ upperHalf, ‖y - z‖ ≤ η * scale X z →
        y ∉ X ∧ relDist (w y) (w z) ≤ ε := by
  refine ⟨min (1 / 2) (ε / (2 * (|C| + 1) * (1 + Real.exp |C|))), by positivity, ?_⟩
  intro L X w hX hw z hz y hy hyz
  have hr0 : 0 < scale X z := scale_pos hX hz.2
  set r := scale X z
  set s := upperHalf ∩ closedBall z (r / 2)
  have hs : Convex ℝ s := (convex_halfSpace_im_ge 0).inter (convex_closedBall _ _)
  have hsX : ∀ v ∈ s, v ∈ (X : Set ℂ)ᶜ ∩ upperHalf := fun v hv => ⟨fun hvX => by
    have h1 := scale_le (z := z) (Finset.mem_coe.1 hvX) fun h => hz.2 (h ▸ hvX)
    have h2 := mem_closedBall_iff_norm'.1 hv.2
    linarith, hv.1⟩
  have hzs : z ∈ s := ⟨hz.1, mem_closedBall_self (by positivity)⟩
  have hys : y ∈ s := ⟨hy, mem_closedBall_iff_norm.2 (hyz.trans ((mul_le_mul_of_nonneg_right
    (min_le_left _ _) hr0.le).trans_eq (by ring)))⟩
  have hC : C ≤ |C| := le_abs_self C
  have hG : ∀ v ∈ s, gradientSize upperHalf w v ≤ 2 * |C| / r := fun v hv => by
    have h1 := hw.gradient_le v ⟨hv.1, (hsX v hv).1⟩
    have h2 := (abs_sub_le_iff.1 (abs_scale_sub_le hX hz.2 (hsX v hv).1)).1
    have h3 := mem_closedBall_iff_norm'.1 hv.2
    have h4 : 0 ≤ gradientSize upperHalf w v := by
      unfold gradientSize
      positivity
    have h5 : r / 2 ≤ scale X v := by linarith
    rw [le_div_iff₀ hr0]
    nlinarith
  have hopen : IsOpen (X : Set ℂ)ᶜ := X.finite_toSet.isClosed.isOpen_compl
  have hsmooth : ContDiffOn ℝ ∞ w ((X : Set ℂ)ᶜ ∩ upperHalf) :=
    hw.contDiffOn.mono fun v hv => ⟨hv.2, hv.1⟩
  have hne : MapsTo w ((X : Set ℂ)ᶜ ∩ upperHalf) punctured :=
    fun v hv => hw.fibre_ne_zero v ⟨hv.2, hv.1⟩
  have key := fun {v : ℂ} (hv : v ∈ s) =>
    Compactness.norm_sub_le_of_gradientSize_le hsmooth hopen hne hs hsX hG hzs hv
  have hpz : 0 < ‖(w z).2‖ := norm_pos_iff.2 (hne (hsX z hzs))
  -- the covectors stay comparable
  have hexp : ∀ v ∈ s, ‖(w v).2‖ ≤ Real.exp |C| * ‖(w z).2‖ := fun v hv => by
    have h1 := (le_abs_self _).trans (key hv).2
    have h2 : 2 * |C| / r * ‖v - z‖ ≤ |C| := by
      have := mem_closedBall_iff_norm.1 hv.2
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      nlinarith [abs_nonneg C]
    have hpv : 0 < ‖(w v).2‖ := norm_pos_iff.2 (hne (hsX v hv))
    rw [← Real.exp_log hpv, ← Real.exp_log hpz, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hp : ‖(w y).2 - (w z).2‖ ≤ 2 * |C| / r * (Real.exp |C| * ‖(w z).2‖) * ‖y - z‖ := by
    refine hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun v => (w v).2)
      (f' := fun v => (ContinuousLinearMap.snd ℝ Space Space).comp (fderivWithin ℝ w upperHalf v))
      (fun v hv => (ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasFDerivWithinAt v
        ?_) (fun v hv => ?_) hzs hys
    · exact ((((hsmooth v (hsX v hv)).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
        (inter_comm upperHalf (X : Set ℂ)ᶜ ▸ inter_mem_nhdsWithin upperHalf
          (hopen.mem_nhds (hsX v hv).1))).hasFDerivWithinAt).mono fun v hv => hv.1
    · have hpv : 0 < ‖(w v).2‖ := norm_pos_iff.2 (hne (hsX v hv))
      have h1 : ‖(w v).2‖⁻¹ * ‖(ContinuousLinearMap.snd ℝ Space Space).comp
          (fderivWithin ℝ w upperHalf v)‖ ≤ 2 * |C| / r :=
        (le_add_of_nonneg_left (norm_nonneg _)).trans (hG v hv)
      rw [inv_mul_le_iff₀ hpv, mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hexp v hv) (by positivity))
  refine ⟨(hsX y hys).1, ?_⟩
  have h1 : ‖(w z).2‖⁻¹ * ‖(w y).2 - (w z).2‖ ≤ 2 * |C| / r * Real.exp |C| * ‖y - z‖ := by
    rw [inv_mul_le_iff₀ hpz]
    exact hp.trans_eq (by ring)
  have h2 : ‖y - z‖ / r ≤ ε / (2 * (|C| + 1) * (1 + Real.exp |C|)) := by
    rw [div_le_iff₀ hr0]
    exact hyz.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr0.le)
  calc relDist (w y) (w z) ≤ 2 * |C| / r * ‖y - z‖ + 2 * |C| / r * Real.exp |C| * ‖y - z‖ :=
        add_le_add (key hys).1 h1
    _ = 2 * |C| * (1 + Real.exp |C|) * (‖y - z‖ / r) := by ring
    _ ≤ 2 * (|C| + 1) * (1 + Real.exp |C|) * (ε / (2 * (|C| + 1) * (1 + Real.exp |C|))) := by
        have : 0 ≤ ‖y - z‖ / r := by positivity
        gcongr
        linarith
    _ = ε := by
        field_simp

/-- A lower bound of the distances to the marked points is one of the scale, up to a factor. -/
theorem exists_mul_le_scale {X : Finset ℂ} (hX : X.Nonempty) {c : ℝ} (hc : 0 < c) :
    ∃ m > 0, ∀ (z : ℂ) (l : ℝ), z ∉ X → (∀ x ∈ X, c * l ≤ ‖z - x‖) → m * l ≤ scale X z := by
  have hcard : 0 < √(X.card : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hX.card_pos)
  refine ⟨c / √X.card, div_pos hc hcard, fun z l hz h => ?_⟩
  obtain ⟨x, hx, hzx⟩ := exists_norm_sub_le hX hz
  rw [div_mul_eq_mul_div, div_le_iff₀ hcard, mul_comm (scale X z)]
  exact (h x hx).trans hzx

/-- The distance from a point grows at least like the norm where it is not small. -/
theorem exists_mul_le_norm_sub {t : ℝ} (ht : 0 < t) (x : ℂ) :
    ∃ c > 0, ∀ z : ℂ, t ≤ ‖z - x‖ → c * (1 + ‖z‖) ≤ ‖z - x‖ := by
  have h0 : 0 < t + 1 + ‖x‖ := by positivity
  refine ⟨t / (t + 1 + ‖x‖), by positivity, fun z hz => ?_⟩
  have h1 : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by simpa using norm_add_le (z - x) x
  rw [div_mul_eq_mul_div, div_le_iff₀ h0]
  nlinarith [norm_nonneg x]

/-- Near a puncture the scale is at least like the distance from it, and elsewhere like the norm. -/
theorem exists_le_scale {κ : Type*} [Finite κ] {b : κ → ℝ} (hb : Function.Injective b)
    {X : Finset ℂ} (hX : X.Nonempty) (hXb : ∀ x ∈ X, x.im < 0 ∨ ∃ i, x = b i) :
    ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ∃ m > 0,
      (∀ z ∈ upperHalf \ X, ∀ i, ‖z - b i‖ ≤ t → m * ‖z - b i‖ ≤ scale X z) ∧
      ∀ z ∈ upperHalf \ X, (∀ i, t < ‖z - b i‖) → m * (1 + ‖z‖) ≤ scale X z := by
  -- half discs of radius `t₂` about the punctures are apart
  obtain ⟨t₂, hsep, ht₂⟩ : ∃ t₂ : ℝ, (∀ i j, i ≠ j → 2 * t₂ ≤ |b i - b j|) ∧ 0 < t₂ := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 2 * t ≤ |b i - b j| := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · simp [hij]
      have h2 : 0 < |b i - b j| := abs_pos.2 (sub_ne_zero.2 (hb.ne hij))
      filter_upwards [Ioo_mem_nhdsGT (half_pos h2)] with t ht _
      linarith [ht.2]
    exact (h1.and self_mem_nhdsWithin).exists
  -- the other marked points are away from the half plane
  have hlow : ∀ x : ℂ, x.im < 0 → ∀ z ∈ upperHalf, -x.im ≤ ‖z - x‖ := fun x _ z hz => by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    have : 0 ≤ z.im := hz
    rw [Complex.sub_im]
    linarith
  obtain ⟨m, hmX, hm⟩ : ∃ m : ℝ, (∀ x ∈ X, x.im < 0 → ∀ z ∈ upperHalf, m ≤ ‖z - x‖) ∧ 0 < m := by
    have h1 : ∀ᶠ m : ℝ in 𝓝[>] 0, ∀ x ∈ X, x.im < 0 → ∀ z ∈ upperHalf, m ≤ ‖z - x‖ := by
      refine X.eventually_all.2 fun x _ => ?_
      by_cases hx : x.im < 0
      · filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hx)] with m hm _ z hz
        exact hm.2.le.trans (hlow x hx z hz)
      · exact .of_forall fun _ h => absurd h hx
    exact (h1.and self_mem_nhdsWithin).exists
  refine ⟨min 1 t₂, by positivity, fun t ⟨ht0, ht'⟩ => ?_⟩
  obtain ⟨ht1, ht2⟩ := le_min_iff.1 ht'
  have hm1 : 0 < min 1 m := by positivity
  obtain ⟨m₁, hm₁, hs₁⟩ := exists_mul_le_scale hX hm1
  obtain ⟨c, hcX, hc⟩ : ∃ c : ℝ, (∀ x ∈ X, ∀ z : ℂ, min t m ≤ ‖z - x‖ →
      c * (1 + ‖z‖) ≤ ‖z - x‖) ∧ 0 < c := by
    have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ x ∈ X, ∀ z : ℂ, min t m ≤ ‖z - x‖ →
        c * (1 + ‖z‖) ≤ ‖z - x‖ := X.eventually_all.2 fun x _ => by
      obtain ⟨c, hc, hcx⟩ := exists_mul_le_norm_sub (t := min t m) (by positivity) x
      filter_upwards [Ioo_mem_nhdsGT hc] with c' hc' z hz
      exact (mul_le_mul_of_nonneg_right hc'.2.le (by positivity)).trans (hcx z hz)
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨m₂, hm₂, hs₂⟩ := exists_mul_le_scale hX hc
  refine ⟨min m₁ m₂, by positivity, fun z hz i hzi => ?_, fun z hz hzt => ?_⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
      (hs₁ z _ hz.2 fun x hx => ?_)
    have h0 := norm_nonneg (z - b i)
    rcases hXb x hx with hxi | ⟨j, rfl⟩
    · refine le_trans ?_ (hmX x hx hxi z hz.1)
      nlinarith [min_le_right 1 m]
    · by_cases hij : i = j
      · subst hij
        exact mul_le_of_le_one_left h0 (min_le_left _ _)
      · refine (mul_le_of_le_one_left h0 (min_le_left _ _)).trans ?_
        have h1 := hsep i j hij
        have h2 : |b i - b j| ≤ ‖z - b j‖ + ‖z - b i‖ := by
          rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
            ← sub_sub_sub_cancel_left (b j : ℂ) (b i) z]
          exact norm_sub_le _ _
        linarith
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (hs₂ z _ hz.2 fun x hx => hcX x hx z ?_)
    rcases hXb x hx with hxi | ⟨j, rfl⟩
    · exact (min_le_right _ _).trans (hmX x hx hxi z hz.1)
    · exact (min_le_left _ _).trans (hzt j).le

/-- **Nearness after a motion.**  Discs that converge at all points are near their limit at points
that are moved by little at the scale, such that the punctures of the limit go to theirs. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.exists_relDist_le {κ : Type*} [Finite κ]
    {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ → ℝ} {w : ℂ → Phase}
    (h : TendstoDisc D a u b w) (hb : Function.Injective b) (hD : ∀ n, D n ⊆ upperHalf)
    {L : Set Phase} {X : Finset ℂ} {C : ℝ} (hX : X.Nonempty)
    (hXb : ∀ x ∈ X, x.im < 0 ∨ ∃ i, x = b i) (hw : IsBoundedMap L X C w) :
    ∃ t₀ > 0, ∀ t ∈ Ioc 0 t₀, ∀ ε > 0, ∃ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, ∀ y ∈ D n,
      (∀ i, ‖z - b i‖ ≤ t → ‖y - a n i - (z - b i)‖ ≤ η * ‖z - b i‖) →
      ((∀ i, t < ‖z - b i‖) → ‖y - z‖ ≤ η * (1 + ‖z‖)) → relDist (u n y) (w z) ≤ ε := by
  obtain ⟨t₁, ht₁, hpt⟩ := h.near_point
  obtain ⟨t₂, ht₂, hscale⟩ := exists_le_scale hb hX hXb
  refine ⟨min t₂ (t₁ / 2), by positivity, fun t ⟨ht0, ht'⟩ ε hε => ?_⟩
  obtain ⟨ht2, ht3⟩ := le_min_iff.1 ht'
  obtain ⟨m, hm, hnear, hfar⟩ := hscale t ⟨ht0, ht2⟩
  obtain ⟨c, hcb, hc⟩ : ∃ c : ℝ, (∀ i, ∀ z : ℂ, t ≤ ‖z - b i‖ → c * (1 + ‖z‖) ≤ ‖z - b i‖) ∧
      0 < c := by
    have h1 : ∀ᶠ c : ℝ in 𝓝[>] 0, ∀ i, ∀ z : ℂ, t ≤ ‖z - b i‖ → c * (1 + ‖z‖) ≤ ‖z - b i‖ :=
      eventually_all.2 fun i => by
        obtain ⟨c, hc, hcx⟩ := exists_mul_le_norm_sub ht0 (b i)
        filter_upwards [Ioo_mem_nhdsGT hc] with c' hc' z hz
        exact (mul_le_mul_of_nonneg_right hc'.2.le (by positivity)).trans (hcx z hz)
    exact (h1.and self_mem_nhdsWithin).exists
  -- the limit moves little
  have hε₁ : 0 < min 1 (ε / 3) := by positivity
  obtain ⟨η, hη, hη'⟩ := IsBoundedMap.exists_relDist_le C hε₁
  refine ⟨min (min 1 (η * m)) (c / 2), by positivity, ?_⟩
  set θ := min (min 1 (η * m)) (c / 2)
  have hθ1 : θ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hθ2 : θ ≤ η * m := (min_le_left _ _).trans (min_le_right _ _)
  have hθ3 : θ ≤ c / 2 := min_le_right _ _
  -- putting the two together
  have hsum {y z : ℂ} {x : Phase} (hz : z ∈ upperHalf \ X) (hy : y ∈ upperHalf)
      (hyz : ‖y - z‖ ≤ η * scale X z) (hx : relDist x (w y) ≤ min 1 (ε / 3)) :
      relDist x (w z) ≤ ε := by
    obtain ⟨hyX, h1⟩ := hη' hX hw z hz y hy hyz
    refine (relDist_le (hw.fibre_ne_zero y ⟨hy, hyX⟩) (hw.fibre_ne_zero z hz) x).trans ?_
    have h2 := relDist_nonneg x (w y)
    have h3 := relDist_nonneg (w y) (w z)
    have h4 := min_le_left 1 (ε / 3)
    have h5 := min_le_right 1 (ε / 3)
    nlinarith
  filter_upwards [h.near (t / 2) (by positivity) _ hε₁, hpt _ hε₁] with n hn hn' z hz y hy h1 h2
  have hyu : 0 ≤ y.im := hD n hy
  by_cases hzi : ∃ i, ‖z - b i‖ ≤ t
  · obtain ⟨i, hi⟩ := hzi
    have h3 := h1 i hi
    have h4 : ‖y - a n i‖ ≤ 2 * ‖z - b i‖ := by
      have := norm_le_norm_add_norm_sub' (y - a n i) (z - b i)
      nlinarith [norm_nonneg (z - b i)]
    refine hsum (y := y - a n i + b i) hz ?_ ?_ (hn' i y hy (by linarith))
    · change 0 ≤ (y - a n i + b i).im
      simpa using hyu
    · rw [show y - a n i + b i - z = y - a n i - (z - b i) by ring]
      refine h3.trans ((mul_le_mul_of_nonneg_right hθ2 (norm_nonneg _)).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hnear z hz i hi) hη.le
  · push Not at hzi
    have h3 := h2 hzi
    have h6 : 0 ≤ 1 + ‖z‖ := by positivity
    refine hsum hz hyu (h3.trans ?_) (hn y hy fun i => ?_)
    · refine (mul_le_mul_of_nonneg_right hθ2 h6).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hfar z hz hzi) hη.le
    · have h7 := norm_sub_norm_le (z - b i) (z - y)
      rw [sub_sub_sub_cancel_left, norm_sub_rev z y] at h7
      nlinarith [hcb i z (hzi i).le, hzi i]

end KnotContact.Gluing
