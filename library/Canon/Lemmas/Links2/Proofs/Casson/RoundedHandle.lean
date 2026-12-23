/-
A homeomorphism of space from the rounded standard handle to the handle with corners.
-/
import Canon.Manifold3.Stabilisation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.ThickSurface
import Mathlib.Topology.Semicontinuity.Basic

/-!
# The rounded handle and the handle with corners

The standard stabilisation adds to the lower half-space a tube about a half circle, with its corners
rounded by a profile.  The proofs about splittings of homology spheres add the upper half of a round
solid torus, with corners.  A homeomorphism of space that keeps both half-spaces takes one to the
other: in every horizontal plane it shrinks the rounded tube to a round one, and then it scales the
planes parallel to the circle.

## Main result

* `Published2.Links.RoundedHandle.exists_homeomorph_handle`: the homeomorphism.
-/

open Set Filter Topology Manifold3 Canon.CassonHeegaard

noncomputable section

namespace Published2.Links.RoundedHandle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Scaling every vector by its length. -/
def selfScale (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E ≃ₜ E where
  toFun v := ‖v‖ • v
  invFun v := (√‖v‖)⁻¹ • v
  left_inv v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have h : √‖‖v‖ • v‖ = ‖v‖ := by
        rw [norm_smul, norm_norm, Real.sqrt_mul_self (norm_nonneg v)]
      simp only [h]
      exact inv_smul_smul₀ (norm_ne_zero_iff.2 hv) v
  right_inv v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have h0 : 0 < √‖v‖ := Real.sqrt_pos.2 (norm_pos_iff.2 hv)
      have h : ‖(√‖v‖)⁻¹ • v‖ = √‖v‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_iff_eq_mul₀ h0.ne',
          Real.mul_self_sqrt (norm_nonneg v)]
      simp only [h]
      exact smul_inv_smul₀ h0.ne' v
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_iff_continuousAt.2 fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · have h : ∀ v : E, ‖(√‖v‖)⁻¹ • v‖ = √‖v‖ := fun v => by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        rcases eq_or_ne v 0 with rfl | hv
        · simp
        · rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hv)).ne',
            Real.mul_self_sqrt (norm_nonneg v)]
      rw [ContinuousAt, smul_zero, tendsto_zero_iff_norm_tendsto_zero]
      simp only [h]
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · have h : ContinuousAt (fun v : E => √‖v‖) v := by fun_prop
      exact (h.inv₀ (Real.sqrt_pos.2 (norm_pos_iff.2 hv)).ne').smul continuousAt_id

/-- The value of the scaling. -/
theorem selfScale_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    selfScale E v = ‖v‖ • v := rfl

/-- The homeomorphism of space that bends the first coordinate and shrinks the second one, both
depending on the third coordinate. -/
def bendHomeomorph {μ c : ℝ → ℝ} (hμ : Continuous μ) (hc : Continuous c) (h0 : ∀ z, 0 < μ z) :
    ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ :=
  have key : ∀ u v z : ℝ,
      (max (min (u / μ z + c z) (2 * u)) (u / μ z - c z) ≤ v ↔
        u ≤ min (max (μ z * (v - c z)) (v / 2)) (μ z * (v + c z))) ∧
      (v ≤ max (min (u / μ z + c z) (2 * u)) (u / μ z - c z) ↔
        min (max (μ z * (v - c z)) (v / 2)) (μ z * (v + c z)) ≤ u) := fun u v z => by
    have h1 : u / μ z + c z ≤ v ↔ u ≤ μ z * (v - c z) := by
      rw [← le_sub_iff_add_le, div_le_iff₀' (h0 z)]
    have h2 : u / μ z - c z ≤ v ↔ u ≤ μ z * (v + c z) := by
      rw [sub_le_iff_le_add, div_le_iff₀' (h0 z)]
    have h3 : v ≤ u / μ z + c z ↔ μ z * (v - c z) ≤ u := by
      rw [← sub_le_iff_le_add, le_div_iff₀' (h0 z)]
    have h4 : v ≤ u / μ z - c z ↔ μ z * (v + c z) ≤ u := by
      rw [le_sub_iff_add_le, le_div_iff₀' (h0 z)]
    have h5 : 2 * u ≤ v ↔ u ≤ v / 2 := by rw [le_div_iff₀' two_pos]
    have h6 : v ≤ 2 * u ↔ v / 2 ≤ u := by rw [div_le_iff₀' two_pos]
    rw [max_le_iff, min_le_iff, le_min_iff, le_max_iff, le_max_iff, le_min_iff, min_le_iff,
      max_le_iff, h1, h2, h3, h4, h5, h6]
    exact ⟨Iff.rfl, Iff.rfl⟩
  { toFun := fun p => (max (min (p.1 / μ p.2.2 + c p.2.2) (2 * p.1)) (p.1 / μ p.2.2 - c p.2.2),
      p.2.1 / μ p.2.2, p.2.2)
    invFun := fun p => (min (max (μ p.2.2 * (p.1 - c p.2.2)) (p.1 / 2)) (μ p.2.2 * (p.1 + c p.2.2)),
      μ p.2.2 * p.2.1, p.2.2)
    left_inv := fun p => Prod.ext (((key _ _ _).2.1 le_rfl).antisymm ((key _ _ _).1.1 le_rfl))
      (Prod.ext (mul_div_cancel₀ _ (h0 _).ne') rfl)
    right_inv := fun p => Prod.ext (((key _ _ _).1.2 le_rfl).antisymm ((key _ _ _).2.2 le_rfl))
      (Prod.ext (mul_div_cancel_left₀ _ (h0 _).ne') rfl)
    continuous_toFun := by
      have : ∀ p : ℝ × ℝ × ℝ, μ p.2.2 ≠ 0 := fun p => (h0 _).ne'
      fun_prop (disch := assumption)
    continuous_invFun := by fun_prop }

/-- The equation of the round solid torus in the bent coordinates. -/
theorem solidTorus_iff {x y z μ τ : ℝ} (hμ0 : 0 < μ) (hμ : μ ^ 2 = 1 + 16 * τ) (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1 / 16) (hz : 0 < z) (h : 1 / 16 ≤ z → τ = 0) :
    (2 * (min (x ^ 2 / μ + (1 - z ^ 2) * (1 - 1 / μ)) (2 * x ^ 2) + z ^ 2) - 2) ^ 2 +
      (2 * (y / μ)) ^ 2 ≤ 1 / 4 ↔ (x ^ 2 + z ^ 2 - 1) ^ 2 + y ^ 2 - 1 / 16 ≤ τ := by
  have hμ1 : 1 ≤ μ := by nlinarith
  have hμ2 : μ ≤ 3 / 2 := by nlinarith
  rcases le_total (x ^ 2 / μ + (1 - z ^ 2) * (1 - 1 / μ)) (2 * x ^ 2) with hm | hm
  · rw [min_eq_left hm]
    have e : (2 * (x ^ 2 / μ + (1 - z ^ 2) * (1 - 1 / μ) + z ^ 2) - 2) ^ 2 + (2 * (y / μ)) ^ 2 =
        4 * ((x ^ 2 + z ^ 2 - 1) ^ 2 + y ^ 2) / μ ^ 2 := by
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity), hμ]
    constructor <;> intro h <;> linarith
  · rcases lt_or_ge z (1 / 16) with hz' | hz'
    · have hx : x ^ 2 ≤ 1 / 4 := by
        have h2 : 2 * x ^ 2 * μ ≤ x ^ 2 + (1 - z ^ 2) * (μ - 1) := by
          have e : (x ^ 2 / μ + (1 - z ^ 2) * (1 - 1 / μ)) * μ = x ^ 2 + (1 - z ^ 2) * (μ - 1) := by
            field_simp
          exact e ▸ mul_le_mul_of_nonneg_right hm hμ0.le
        nlinarith [sq_nonneg z, sq_nonneg x, mul_nonneg (sq_nonneg z) (sub_nonneg.2 hμ1)]
      have hz2 : z ^ 2 ≤ 1 / 16 := by nlinarith
      rw [min_eq_right hm]
      refine iff_of_false (not_le.2 ?_) (not_le.2 ?_)
      · nlinarith [sq_nonneg (y / μ), sq_nonneg x, sq_nonneg z]
      · nlinarith [sq_nonneg y, sq_nonneg x, sq_nonneg z]
    · have hμ' : μ = 1 := by
        have := h hz'
        subst this
        nlinarith
      subst hμ'
      rw [h hz', min_eq_left (by simp; nlinarith [sq_nonneg x])]
      constructor <;> intro h <;> norm_num at h ⊢ <;> nlinarith

/-- The square of the bent coordinate. -/
theorem abs_bend {x μ c : ℝ} (hμ : 1 ≤ μ) (hc : 0 ≤ c) :
    |max (min (‖x‖ * x / μ + c) (2 * (‖x‖ * x))) (‖x‖ * x / μ - c)| =
      min (x ^ 2 / μ + c) (2 * x ^ 2) := by
  have hμ0 : 0 < μ := by linarith
  have hd : x ^ 2 / μ ≤ x ^ 2 := div_le_self (sq_nonneg x) hμ
  have hd0 : 0 ≤ x ^ 2 / μ := by positivity
  rcases le_total 0 x with hx | hx
  · rw [Real.norm_of_nonneg hx, ← pow_two, max_eq_left (le_min (by linarith) (by nlinarith)),
      abs_of_nonneg (le_min (by linarith) (by nlinarith))]
  · have e : ‖x‖ * x = -x ^ 2 := by rw [Real.norm_of_nonpos hx]; ring
    rw [e, neg_div, min_eq_right (by nlinarith),
      abs_of_nonpos (max_le (by nlinarith) (by linarith)), ← min_neg_neg, min_comm]
    congr 1 <;> ring

/-- **The rounding of a corner is a graph**: over positive heights the rounded region lies below
the graph of a continuous function. -/
theorem exists_corner_graph {χ : ℝ → ℝ} (hc : Continuous χ) (hanti : Antitone χ)
    (hz : ∀ s, 1 / 16 ≤ s → χ s = 0) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ (∀ z, 0 ≤ τ z ∧ τ z ≤ 1 / 16) ∧ (∀ z, 1 / 16 ≤ |z| → τ z = 0) ∧
      ∀ z t, 0 < z → (t ≤ τ z ↔ t ≤ 0 ∨ z * t ≤ χ (z + t)) := by
  have hpos : ∀ s, 0 ≤ χ s := fun s => by
    rcases le_total s (1 / 16) with h | h
    · exact (hz _ le_rfl).ge.trans (hanti h)
    · exact (hz s h).ge
  -- the first zero
  set Z : Set ℝ := {s | 0 ≤ s ∧ χ s = 0}
  have hZc : IsClosed Z := (isClosed_le continuous_const continuous_id).inter
    (isClosed_eq hc continuous_const)
  have hZb : BddBelow Z := ⟨0, fun s hs => hs.1⟩
  have hZn : (1 / 16 : ℝ) ∈ Z := ⟨by norm_num, hz _ le_rfl⟩
  set a := sInf Z
  obtain ⟨ha0, ha⟩ : a ∈ Z := hZc.csInf_mem ⟨_, hZn⟩ hZb
  have ha16 : a ≤ 1 / 16 := csInf_le hZb hZn
  have hle : ∀ s, 0 ≤ s → χ s ≤ 0 → a ≤ s := fun s hs h => csInf_le hZb ⟨hs, h.antisymm (hpos s)⟩
  -- the graph
  have hex : ∀ z : ℝ, ∃ t ∈ Icc 0 a, |z| * t = χ (|z| + t) := fun z => by
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc ha0 (f := fun t => |z| * t - χ (|z| + t))
      (by fun_prop) (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hpos _, by
        have h1 : χ (|z| + a) ≤ χ a := hanti (le_add_of_nonneg_left (abs_nonneg z))
        have h2 := mul_nonneg (abs_nonneg z) ha0
        show 0 ≤ |z| * a - χ (|z| + a)
        linarith⟩)
    exact ⟨t, ht, sub_eq_zero.1 h⟩
  choose τ hτ hτe using hex
  have hlow : ∀ z s, τ z ≤ s ↔ 0 ≤ s ∧ χ (|z| + s) ≤ |z| * s := fun z s => by
    constructor
    · intro h
      refine ⟨(hτ z).1.trans h, ?_⟩
      calc χ (|z| + s) ≤ χ (|z| + τ z) := hanti (by linarith)
        _ = |z| * τ z := (hτe z).symm
        _ ≤ |z| * s := mul_le_mul_of_nonneg_left h (abs_nonneg z)
    · rintro ⟨hs, h⟩
      by_contra! hlt
      have h1 : χ (|z| + τ z) ≤ χ (|z| + s) := hanti (by linarith)
      rcases (abs_nonneg z).eq_or_lt with h0 | h0
      · rw [← h0, zero_add, zero_mul] at h
        linarith [hle s hs h, (hτ z).2]
      · linarith [mul_lt_mul_of_pos_left hlt h0, hτe z]
  have hup : ∀ z s, s ≤ τ z ↔ s ≤ 0 ∨ s ≤ a ∧ |z| * s ≤ χ (|z| + s) := fun z s => by
    constructor
    · intro h
      refine or_iff_not_imp_left.2 fun hs => ⟨h.trans (hτ z).2, ?_⟩
      calc |z| * s ≤ |z| * τ z := mul_le_mul_of_nonneg_left h (abs_nonneg z)
        _ = χ (|z| + τ z) := hτe z
        _ ≤ χ (|z| + s) := hanti (by linarith)
    · rintro (hs | ⟨hs, h⟩)
      · exact hs.trans (hτ z).1
      · by_contra! hlt
        have h1 : χ (|z| + s) ≤ χ (|z| + τ z) := hanti (by linarith)
        rcases (abs_nonneg z).eq_or_lt with h0 | h0
        · have h2 := hτe z
          rw [← h0, zero_add, zero_mul] at h2
          linarith [hle (τ z) (hτ z).1 h2.ge]
        · linarith [mul_lt_mul_of_pos_left hlt h0, hτe z]
  refine ⟨τ, ?_, fun z => ⟨(hτ z).1, (hτ z).2.trans ha16⟩, fun z h => ?_, fun z t h => ?_⟩
  · refine continuous_iff_lower_upperSemicontinuous.2
      ⟨lowerSemicontinuous_iff_isClosed_epigraph.2 ?_,
        upperSemicontinuous_iff_IsClosed_hypograph.2 ?_⟩
    · rw [show {p : ℝ × ℝ | τ p.1 ≤ p.2} = {p | 0 ≤ p.2} ∩ {p | χ (|p.1| + p.2) ≤ |p.1| * p.2} from
        ext fun p => hlow _ _]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))
    · rw [show {p : ℝ × ℝ | p.2 ≤ τ p.1} = {p | p.2 ≤ 0} ∪
        ({p | p.2 ≤ a} ∩ {p | |p.1| * p.2 ≤ χ (|p.1| + p.2)}) from ext fun p => hup _ _]
      exact (isClosed_le (by fun_prop) (by fun_prop)).union
        ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  · refine ((hlow z 0).2 ⟨le_rfl, ?_⟩).antisymm (hτ z).1
    rw [add_zero, mul_zero, hz _ h]
  · rw [hup, abs_of_pos h]
    rcases le_or_gt t 0 with ht | ht
    · exact iff_of_true (.inl ht) (.inl ht)
    · refine or_congr_right (and_iff_right_of_imp fun h' => ?_)
      by_contra! hlt
      linarith [mul_pos h ht, hanti (show a ≤ z + t by linarith)]


/-- The coordinates of space. -/
def coords : E3 ≃ₜ ℝ × ℝ × ℝ where
  toFun q := (q 0, q 1, q 2)
  invFun p := !₂[p.1, p.2.1, p.2.2]
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The coordinates of space with the first and the third as a complex number. -/
def planeCoords : E3 ≃ₜ ℂ × ℝ where
  toFun q := (⟨q 0, q 2⟩, q 1)
  invFun p := !₂[p.1.re, p.2, p.1.im]
  left_inv q := by ext i; fin_cases i <;> simp
  right_inv p := by simp
  continuous_toFun := by
    have : (fun q : E3 => ((⟨q 0, q 2⟩ : ℂ), q 1)) =
        fun q => ((q 0 : ℂ) + q 2 * Complex.I, q 1) := by
      funext q
      simp [Complex.mk_eq_add_mul_I]
    rw [this]
    fun_prop
  continuous_invFun := by fun_prop

/-- **The rounded handle is the handle with corners**: a homeomorphism of space that fixes the
origin and keeps both half-spaces takes the part of the rounded model above the plane to the upper
half of the round solid torus. -/
theorem exists_homeomorph_handle {χ : ℝ → ℝ} (hc : Continuous χ) (hanti : Antitone χ)
    (hz : ∀ s, 1 / 16 ≤ s → χ s = 0) :
    ∃ G : E3 ≃ₜ E3, G 0 = 0 ∧ (∀ q, G q 2 ≤ 0 ↔ q 2 ≤ 0) ∧ (∀ q, 0 ≤ G q 2 ↔ 0 ≤ q 2) ∧
      ∀ q : E3, 0 < q 2 → (G q ∈ unknottedHandle ↔ q ∈ stabilisationModel χ) := by
  obtain ⟨τ, hτc, hτ, hτ0, hτχ⟩ := exists_corner_graph hc hanti hz
  set μ : ℝ → ℝ := fun z => √(1 + 16 * τ z)
  have hμc : Continuous μ := by fun_prop
  have hμs : ∀ z, μ z ^ 2 = 1 + 16 * τ z := fun z => Real.sq_sqrt (by linarith [(hτ z).1])
  have hμ1 : ∀ z, 1 ≤ μ z := fun z => Real.one_le_sqrt.2 (by linarith [(hτ z).1])
  have hμ0 : ∀ z, 0 < μ z := fun z => one_pos.trans_le (hμ1 z)
  set c : ℝ → ℝ := fun z => (1 - z ^ 2) * (1 - 1 / μ z)
  have hcc : Continuous c := by
    have : ∀ z, μ z ≠ 0 := fun z => (hμ0 z).ne'
    fun_prop (disch := assumption)
  have hc0 : ∀ z, 0 ≤ c z := fun z => by
    rcases lt_or_ge |z| (1 / 16) with h | h
    · refine mul_nonneg ?_ (sub_nonneg.2 ((div_le_one (hμ0 z)).2 (hμ1 z)))
      have := abs_lt.1 h
      nlinarith
    · have : μ z = 1 := by simp [μ, hτ0 z h]
      simp [c, this]
  let G : E3 ≃ₜ E3 := coords.trans (((selfScale ℝ).prodCongr (.refl _)).trans
    ((bendHomeomorph hμc hcc hμ0).trans (((selfScale ℝ).symm.prodCongr (.refl _)).trans
      (coords.symm.trans (planeCoords.trans
        ((((selfScale ℂ).trans (.mulLeft₀ 2 two_ne_zero)).prodCongr
          (.mulLeft₀ 2 two_ne_zero)).trans planeCoords.symm))))))
  have hG : ∀ q : E3, ∃ w : ℂ, w.im = q 2 ∧ w.re ^ 2 =
      min (q 0 ^ 2 / μ (q 2) + c (q 2)) (2 * q 0 ^ 2) ∧
      G q = !₂[2 * (‖w‖ * w.re), 2 * (q 1 / μ (q 2)), 2 * (‖w‖ * w.im)] := fun q => by
    set u := max (min (‖q 0‖ * q 0 / μ (q 2) + c (q 2)) (2 * (‖q 0‖ * q 0)))
      (‖q 0‖ * q 0 / μ (q 2) - c (q 2)) with hu
    have h : ‖(selfScale ℝ).symm u‖ * (selfScale ℝ).symm u = u := (selfScale ℝ).apply_symm_apply u
    refine ⟨⟨(selfScale ℝ).symm u, q 2⟩, rfl, ?_, ?_⟩
    · refine Eq.trans ?_ (abs_bend (hμ1 _) (hc0 _))
      rw [← hu]
      conv_rhs => rw [← h]
      rw [abs_mul, Real.norm_eq_abs, abs_abs, ← pow_two, sq_abs]
    · ext i
      fin_cases i
      · show (2 * (selfScale ℂ ⟨(selfScale ℝ).symm u, q 2⟩)).re = _
        simp [selfScale_apply]
      · rfl
      · show (2 * (selfScale ℂ ⟨(selfScale ℝ).symm u, q 2⟩)).im = _
        simp [selfScale_apply]
  have hG2 : ∀ q : E3, ∃ r, 0 ≤ r ∧ (r = 0 → q 2 = 0) ∧ G q 2 = r * q 2 := fun q => by
    obtain ⟨w, hw, -, e⟩ := hG q
    refine ⟨2 * ‖w‖, by positivity, fun h => ?_, ?_⟩
    · have : w = 0 := by simpa using h
      rw [← hw, this, Complex.zero_im]
    · rw [e, ← hw, mul_assoc]
      rfl
  refine ⟨G, ?_, fun q => ?_, fun q => ?_, fun q hq => ?_⟩
  · obtain ⟨w, hw, hw', e⟩ := hG 0
    have h : w = 0 := Complex.ext (by simpa [hc0] using hw') (by simpa using hw)
    rw [e, h]
    ext i
    fin_cases i <;> simp
  · obtain ⟨r, hr, hr0, e⟩ := hG2 q
    rcases hr.eq_or_lt with h | h
    · simp [e, hr0 h.symm]
    · rw [e]
      exact ⟨fun h' => not_lt.1 fun h3 => (mul_pos h h3).not_ge h',
        mul_nonpos_of_nonneg_of_nonpos hr⟩
  · obtain ⟨r, hr, hr0, e⟩ := hG2 q
    rcases hr.eq_or_lt with h | h
    · simp [e, hr0 h.symm]
    · rw [e, mul_nonneg_iff_of_pos_left h]
  · obtain ⟨w, hw, hw', e⟩ := hG q
    have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hs : √((2 * (‖w‖ * w.re)) ^ 2 + (2 * (‖w‖ * w.im)) ^ 2) = 2 * ‖w‖ ^ 2 := by
      rw [show (2 * (‖w‖ * w.re)) ^ 2 + (2 * (‖w‖ * w.im)) ^ 2 = (2 * ‖w‖ ^ 2) ^ 2 by
        linear_combination (-4 * ‖w‖ ^ 2) * hn]
      exact Real.sqrt_sq (by positivity)
    have h2 : 0 ≤ 2 * (‖w‖ * w.im) := by rw [hw]; positivity
    have key := solidTorus_iff (x := q 0) (y := q 1) (hμ0 (q 2)) (hμs _) (hτ _).1 (hτ _).2 hq
      fun h => hτ0 _ (by rwa [abs_of_pos hq])
    rw [e]
    show (0 ≤ 2 * (‖w‖ * w.im) ∧ (√((2 * (‖w‖ * w.re)) ^ 2 + (2 * (‖w‖ * w.im)) ^ 2) - 2) ^ 2 +
      (2 * (q 1 / μ (q 2))) ^ 2 ≤ 1 / 4) ↔ q 2 ≤ 0 ∨ stabilisationTube q ≤ 0 ∨
        q 2 * stabilisationTube q ≤ χ (q 2 + stabilisationTube q)
    rw [and_iff_right h2, hs, hn, hw', hw, key, ← hτχ _ _ hq, or_iff_right hq.not_ge]
    rfl

end Published2.Links.RoundedHandle

end
