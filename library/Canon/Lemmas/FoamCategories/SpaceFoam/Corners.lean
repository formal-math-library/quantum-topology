/-
The colours around a crossing of a foam.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.LevelColours
import Canon.Lemmas.FoamCategories.SpaceFoam.Scan

/-!
# The colours around a crossing of a foam

The plane is coloured so that the colours are locally constant on the seams and dots of a foam and
on their complement.  At a crossing four regions and four seams meet.  They are told apart by the
signs of the two gaps, and so are their colours in the levels below and above the crossing.

## Main definitions

* `FoamCat.SpaceFoam.IsAround`: the colours around a crossing.
* `FoamCat.SpaceFoam.quarter`: the number of the seam at the lower left.

## Main results

* `FoamCat.SpaceFoam.nodeRule_cross_iff`, `FoamCat.SpaceFoam.nodeRule_dot_iff`: the colours of the
  levels.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

variable {K : Type*}

/-! ### Two functions on the plane -/

section Functions

variable {f g : ℂ → ℝ} {q : ℂ} {h : ℂ → K} {d e : ℕ → K}

/-- The Jacobian determinant of two functions on the plane. -/
def jac (f g : ℂ → ℝ) (q : ℂ) : ℝ := dx f q * dt g q - dt f q * dx g q

/-- The signs of two functions on the curve number `m` at a common zero with a Jacobian determinant
of the sign `τ`: the curves are numbered clockwise, from the one where the first function is zero
and the second one is positive. -/
def legSign (τ : SignType) : ℕ → SignType × SignType
  | 0 => (0, 1)
  | 1 => (τ, 0)
  | 2 => (0, -1)
  | _ => (-τ, 0)

/-- The signs of two functions in the region before the curve number `m`. -/
def regionSign (τ : SignType) : ℕ → SignType × SignType
  | 0 => (-τ, 1)
  | 1 => (τ, 1)
  | 2 => (τ, -1)
  | _ => (-τ, -1)

/-- Near the common zero `q` of `f` and `g` the function `h` has the value `d m` in the region
number `m`, and the value `e m` on the curve number `m`. -/
structure IsAround (f g : ℂ → ℝ) (q : ℂ) (h : ℂ → K) (d e : ℕ → K) : Prop where
  gap : ∀ m < 4, ∀ᶠ q' in 𝓝 q, (SignType.sign (f q'), SignType.sign (g q')) =
    regionSign (SignType.sign (jac f g q)) m → h q' = d m
  leg : ∀ m < 4, ∀ᶠ q' in 𝓝 q, (SignType.sign (f q'), SignType.sign (g q')) =
    legSign (SignType.sign (jac f g q)) m → h q' = e m

/-- All signs occur near a common zero of two functions with a Jacobian determinant. -/
theorem frequently_sign_eq (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfq : f q = 0)
    (hgq : g q = 0) (h : jac f g q ≠ 0) (s : SignType × SignType) :
    ∃ᶠ w in 𝓝 q, (SignType.sign (f w), SignType.sign (g w)) = s := by
  have h₁ : HasStrictFDerivAt (fun w => (f w, g w)) ((fderiv ℝ f q).prod (fderiv ℝ g q)) q :=
    (hf.contDiffAt.hasStrictFDerivAt (by simp)).prodMk (hg.contDiffAt.hasStrictFDerivAt (by simp))
  have h₂ := h₁.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun p => by
    refine ⟨((dt g q * p.1 - dt f q * p.2) / jac f g q) • 1 +
      ((dx f q * p.2 - dx g q * p.1) / jac f g q) • Complex.I, Prod.ext ?_ ?_⟩
    · change fderiv ℝ f q (_ • 1 + _ • Complex.I) = _
      rw [map_add, map_smul, map_smul, ← dx, ← dt, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
        div_mul_eq_mul_div, ← add_div, div_eq_iff h, jac]
      ring
    · change fderiv ℝ g q (_ • 1 + _ • Complex.I) = _
      rw [map_add, map_smul, map_smul, ← dx, ← dt, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
        div_mul_eq_mul_div, ← add_div, div_eq_iff h, jac]
      ring)
  rw [hfq, hgq] at h₂
  have h₃ : Tendsto (fun ε : ℝ => (ε * (s.1 : ℝ), ε * (s.2 : ℝ))) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have : Continuous fun ε : ℝ => (ε * (s.1 : ℝ), ε * (s.2 : ℝ)) := by fun_prop
    exact (this.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have h₄ : ∃ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), (SignType.sign p.1, SignType.sign p.2) = s := by
    refine h₃.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [sign_mul, sign_mul, sign_pos (mem_Ioi.1 hε), one_mul, one_mul]
    rcases s with ⟨_ | _ | _, _ | _ | _⟩ <;> simp
  rwa [← h₂, frequently_map] at h₄

/-- The colours around a common zero, when they depend on the signs of the functions alone. -/
theorem isAround_iff {W : SignType × SignType → K} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfq : f q = 0) (hgq : g q = 0) (hj : jac f g q ≠ 0)
    (hW : ∀ᶠ w in 𝓝[≠] q, h w = W (SignType.sign (f w), SignType.sign (g w))) :
    IsAround f g q h d e ↔ (∀ m < 4, d m = W (regionSign (SignType.sign (jac f g q)) m)) ∧
      ∀ m < 4, e m = W (legSign (SignType.sign (jac f g q)) m) := by
  have key : ∀ s ≠ (0, 0), ∀ κ, (∀ᶠ w in 𝓝 q, (SignType.sign (f w), SignType.sign (g w)) = s →
      h w = κ) ↔ κ = W s := by
    refine fun s hs κ => ⟨fun H => ?_, ?_⟩
    · obtain ⟨w, h₁, h₂, h₃⟩ := ((frequently_sign_eq hf hg hfq hgq hj s).and_eventually
        (H.and (eventually_nhdsWithin_iff.1 hW))).exists
      rw [← h₂ h₁, h₃, h₁]
      rintro rfl
      exact hs (by rw [← h₁, hfq, hgq, sign_zero])
    · rintro rfl
      filter_upwards [eventually_nhdsWithin_iff.1 hW] with w h₁ h₂
      rw [h₁, h₂]
      rintro rfl
      exact hs (by rw [← h₂, hfq, hgq, sign_zero])
  have h₁ : ∀ m, regionSign (SignType.sign (jac f g q)) m ≠ (0, 0) := by
    rintro (_ | _ | _ | m) <;> simp [regionSign]
  have h₂ : ∀ m, legSign (SignType.sign (jac f g q)) m ≠ (0, 0) := by
    rintro (_ | _ | _ | m) <;> simp [legSign, hj]
  refine ⟨fun H => ⟨fun m hm => (key _ (h₁ m) _).1 (H.gap m hm),
    fun m hm => (key _ (h₂ m) _).1 (H.leg m hm)⟩, fun H => ⟨fun m hm => ?_, fun m hm => ?_⟩⟩
  exacts [(key _ (h₁ m) _).2 (H.1 m hm), (key _ (h₂ m) _).2 (H.2 m hm)]

/-- Where the zeros of a function go up, its sign tells the sides of their graph. -/
theorem exists_eventually_sign_eq (hf : ContDiff ℝ ∞ f) (h₀ : f q = 0) (hx : dx f q ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ deriv g q.im = -(dt f q / dx f q) ∧ g q.im = q.re ∧
      ∀ᶠ w in 𝓝 q, SignType.sign (f w * dx f q) = SignType.sign (w.re - g w.im) := by
  obtain ⟨g, hg, hg', hgf⟩ := exists_eventually_re_eq hf h₀ hx
  have hgq : g q.im = q.re := (hgf.self_of_nhds.1 h₀).symm
  refine ⟨g, hg, hg', hgq, ?_⟩
  have h₁ : ∀ᶠ w in 𝓝 q, 0 < dx f w * dx f q :=
    ((contDiff_dx hf).continuous.mul continuous_const).continuousAt.eventually_const_lt
      (mul_self_pos.2 hx)
  obtain ⟨ε, hε, h₂⟩ := Metric.eventually_nhds_iff_ball.1 (h₁.and hgf)
  have h₃ : Tendsto (fun w : ℂ => (⟨g w.im, w.im⟩ : ℂ)) (𝓝 q) (𝓝 q) := by
    have : Continuous fun w : ℂ => (⟨g w.im, w.im⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        ((hg.continuous.comp Complex.continuous_im).prodMk Complex.continuous_im)
    exact this.tendsto' _ _ (Complex.ext hgq rfl)
  filter_upwards [Metric.ball_mem_nhds q hε, h₃ (Metric.ball_mem_nhds q hε)] with w hw hw'
  have hc : Continuous fun x : ℝ => (⟨x, w.im⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hm : StrictMonoOn (fun x : ℝ => f ⟨x, w.im⟩ * dx f q)
      {x | (⟨x, w.im⟩ : ℂ) ∈ Metric.ball q ε} := by
    refine strictMonoOn_of_deriv_pos ?_ ((hf.continuous.comp hc).mul continuous_const).continuousOn
      fun x hx => ?_
    · intro x hx y hy a b ha hb hab
      have h₄ : (⟨a • x + b • y, w.im⟩ : ℂ) = a • ⟨x, w.im⟩ + b • ⟨y, w.im⟩ := by
        apply Complex.ext <;> simp [← add_mul, hab]
      rw [mem_ofPred_eq, h₄]
      exact convex_ball q ε hx hy ha hb hab
    · rw [((hasDerivAt_dx (hf.differentiable (by simp) ⟨x, w.im⟩)).mul_const _).deriv]
      exact (h₂ _ (interior_subset hx :)).1
  have h₄ : f ⟨g w.im, w.im⟩ = 0 := (h₂ _ hw').2.2 rfl
  have h₅ := hm.lt_iff_lt (a := w.re) (b := g w.im) hw hw'
  have h₆ := hm.lt_iff_lt (a := g w.im) (b := w.re) hw' hw
  simp only [h₄, zero_mul] at h₅ h₆
  rcases lt_trichotomy w.re (g w.im) with h | h | h
  · rw [sign_neg (sub_neg.2 h), sign_neg (h₅.2 h)]
  · rw [h, sub_self, sign_zero, (h₂ _ hw).2.2 h, zero_mul, sign_zero]
  · rw [sign_pos (sub_pos.2 h), sign_pos (h₆.2 h)]

end Functions

/-! ### The colours near an event -/

section Scanned

variable {S V : Set ℂ} {z : ℕ → ℂ} {n k : ℕ} {a b : ℕ → ℕ} {h : ℂ → K} {c : ℕ → Prop → K}
  {Φ : ℕ → ℕ → Prop → K}

/-- Every storey contains a height. -/
theorem exists_storey (hz : ∀ i j, i < j → j < n → (z i).im < (z j).im) (hk : k ≤ n) :
    ∃ y, (∀ i < n, (z i).im ≠ y) ∧ storey z n y = k := by
  rcases hk.lt_or_eq with hk | rfl
  · obtain ⟨y, h₁, h₂⟩ := (((eventually_storey_near hz hk).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (z k).im))).exists
    exact ⟨y, h₁.1 h₂⟩
  · cases k with
    | zero => exact ⟨0, by simp, Nat.le_zero.1 storey_le⟩
    | succ m =>
      obtain ⟨y, h₁, h₂⟩ := (((eventually_storey_near hz m.lt_succ_self).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (z m).im))).exists
      exact ⟨y, h₁.2 h₂⟩

variable (hS : IsScanned S z n a b)
  (hΦ : ∀ y, (∀ k < n, (z k).im ≠ y) → IsRowAt S h c y (Φ (storey z n y)))
include hS hΦ

/-- The colours at the heights below and above an event. -/
theorem exists_eventually_eq_legs (hk : k < n) : ∃ x x' : ℕ → ℝ → ℝ,
    HasLegs S (z k) (𝓝[<] (z k).im) (a k) x ∧ HasLegs S (z k) (𝓝[>] (z k).im) (b k) x' ∧
    (∀ᶠ p in 𝓝 (z k).re ×ˢ 𝓝[<] (z k).im, h ⟨p.1, p.2⟩ = Φ k (leftCount S (z k) +
      {j | j < a k ∧ x j p.2 < p.1}.ncard) (∃ j < a k, p.1 = x j p.2)) ∧
    ∀ᶠ p in 𝓝 (z k).re ×ˢ 𝓝[>] (z k).im, h ⟨p.1, p.2⟩ = Φ (k + 1) (leftCount S (z k) +
      {j | j < b k ∧ x' j p.2 < p.1}.ncard) (∃ j < b k, p.1 = x' j p.2) := by
  obtain ⟨r, hr⟩ := hS.exists_lt
  obtain ⟨x, hx⟩ := hS.below k hk
  obtain ⟨x', hx'⟩ := hS.above k hk
  have hst := (eventually_storey_near hS.im_lt hk)
  refine ⟨x, x', hx, hx', ?_, ?_⟩
  · filter_upwards [eventually_leftCount_event hS.isClosed hr nhdsWithin_le_nhds (hS.finite_row _)
      hx (hS.regular_row hk) (hS.mem k hk), hx.mem_iff, tendsto_snd.eventually
        ((hst.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)] with p h₁ h₂ h₃
    obtain ⟨h₄, h₅⟩ := h₃.1.1 h₃.2
    rw [← (hΦ _ h₄).eq p.1, h₅, h₁, h₂]
  · filter_upwards [eventually_leftCount_event hS.isClosed hr nhdsWithin_le_nhds (hS.finite_row _)
      hx' (hS.regular_row hk) (hS.mem k hk), hx'.mem_iff, tendsto_snd.eventually
        ((hst.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)] with p h₁ h₂ h₃
    obtain ⟨h₄, h₅⟩ := h₃.1.2 h₃.2
    rw [← (hΦ _ h₄).eq p.1, h₅, h₁, h₂]

variable (hV : ∀ q ∈ V, ∃ k < n, q = z k) (hh : IsField S V h)
include hV hh

/-- The colours of the rows of a function on the plane. -/
theorem isRowColouring : IsRowColouring S V z n a b Φ := by
  obtain ⟨Φ', h₁, h₂⟩ := hS.exists_isRowColouring hV hh c
  have h₃ : ∀ k ≤ n, Φ k = Φ' k := fun k hk => by
    obtain ⟨y, hy, rfl⟩ := exists_storey hS.im_lt hk
    exact (hΦ y hy).unique (hS.finite_row y) (h₂ y hy)
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;>
    rw [h₃ k hk.le, h₃ (k + 1) hk]
  exacts [h₁.gap k hk, h₁.strand k hk, h₁.right k hk, h₁.leg k hk]

omit hΦ in
/-- Near an event it suffices to know a function at the other heights. -/
theorem eventually_eq_of_ne (hk : k < n) {W : ℂ → K}
    (h₁ : ∀ᶠ w in 𝓝 (z k), w.im ≠ (z k).im → h w = W w)
    (h₂ : ∀ᶠ w in 𝓝[≠] z k, w.im = (z k).im → ∀ᶠ w' in 𝓝 w, W w' = W w) :
    ∀ᶠ w in 𝓝[≠] z k, h w = W w := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_eventually_nhds.2 h₁), h₂,
    self_mem_nhdsWithin] with w h₁ h₂ hw
  by_cases him : w.im = (z k).im
  · have hne : ∀ j < n, w ≠ z j := by
      have h₃ := hS.ne_of_ne_re hk (x := w.re) fun h => hw (Complex.ext h him)
      rwa [← him] at h₃
    obtain ⟨w', ⟨h₃, -, h₄⟩, h₅, h₆, h₇⟩ := ((hS.frequently_same hne 0).and_eventually
      (h₁.and ((hh w fun h₀ => (hV w h₀).elim fun j hj => hne j hj.1 hj.2).and (h₂ him)))).exists
    rw [← h₆ h₄, h₅ (him ▸ h₃), h₇]
  · exact h₁.self_of_nhds him

/-- The colour around an event without legs. -/
theorem eventually_eq_of_isolated (hk : k < n) (ha : a k = 0) (hb : b k = 0) :
    ∀ᶠ w in 𝓝[≠] z k, h w = Φ k (leftCount S (z k)) False := by
  obtain ⟨x, x', -, -, h₁, h₂⟩ := exists_eventually_eq_legs hS hΦ hk
  refine eventually_eq_of_ne hS hV hh hk (eventually_of_below_above ?_ ?_)
    (.of_forall fun _ _ => .of_forall fun _ => rfl)
  · simpa [ha] using h₁
  · simpa [hb, (isRowColouring hS hΦ hV hh).gap k hk _ le_rfl] using h₂

end Scanned

/-! ### Crossings and dots -/

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {V : Set ℂ} {z : ℕ → ℂ} {n k : ℕ}
  {a b : ℕ → ℕ} {h : ℂ → K} {c : ℕ → Prop → K} {Φ : ℕ → ℕ → Prop → K}

/-- The number of the curve at the lower left of a crossing of the seams `i` and `j`, the functions
being the gaps, the one with the smaller number first. -/
def quarter (F : SpaceFoam ι) (q : ℂ) (i j : ℕ) : ℕ :=
  if i < j then if 0 < dx (F.gap j) q then 2 else 0 else if 0 < dx (F.gap i) q then 1 else 3

/-- Two graphs that come to a point with two legs are its legs. -/
theorem eventually_legs_eq {S : Set ℂ} {q : ℂ} {l : Filter ℝ} {x : ℕ → ℝ → ℝ}
    (h : HasLegs S q l 2 x) {u v : ℝ → ℝ} (hu : Tendsto u l (𝓝 q.re)) (hv : Tendsto v l (𝓝 q.re))
    (hS : ∀ᶠ y in l, (⟨u y, y⟩ : ℂ) ∈ S ∧ (⟨v y, y⟩ : ℂ) ∈ S) (huv : ∀ᶠ y in l, u y < v y) :
    ∀ᶠ y in l, x 0 y = u y ∧ x 1 y = v y := by
  filter_upwards [hS, huv, (hu.prodMk tendsto_id).eventually h.mem_iff,
    (hv.prodMk tendsto_id).eventually h.mem_iff, h.lt 0 1 one_pos one_lt_two] with y h₁ h₂ h₃ h₄ h₅
  obtain ⟨i, hi, h₆⟩ := h₃.1 h₁.1
  obtain ⟨j, hj, h₇⟩ := h₄.1 h₁.2
  simp only [id] at h₆ h₇
  interval_cases i <;> interval_cases j
  · exact absurd (h₆.trans h₇.symm) h₂.ne
  · exact ⟨h₆.symm, h₇.symm⟩
  · exact absurd (h₇ ▸ h₆ ▸ h₂) h₅.not_gt
  · exact absurd (h₆.trans h₇.symm) h₂.ne

/-- The number of seams on the left, from the sides of two seams. -/
def legCount (s t : SignType) : ℕ := (if s = 1 then 1 else 0) + if t = 1 then 1 else 0

/-- The colour on the sides `s` and `t` of two seams which cross each other. -/
def crossColour (Φ : ℕ → ℕ → Prop → K) (k p : ℕ) (s t : SignType) : K :=
  Φ (if t ≤ s then k else k + 1) (p + legCount s t) (s = 0 ∨ t = 0)

theorem legCount_comm (s t : SignType) : legCount s t = legCount t s := add_comm _ _

/-- Two legs counted by the sides. -/
theorem colour_legs (Φ : ℕ → ℕ → Prop → K) (m p : ℕ) {x : ℕ → ℝ} {u v y : ℝ} (hu : x 0 = u)
    (hv : x 1 = v) : Φ m (p + {j | j < 2 ∧ x j < y}.ncard) (∃ j < 2, y = x j) =
      Φ m (p + legCount (SignType.sign (y - u)) (SignType.sign (y - v)))
        (SignType.sign (y - u) = 0 ∨ SignType.sign (y - v) = 0) := by
  have h : {j | j < 2 ∧ x j < y} = ↑({j ∈ Finset.range 2 | x j < y}) := by ext; simp
  rw [h, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_range_succ, Finset.sum_range_one, hu,
    hv, legCount]
  simp only [sign_eq_one_iff, sign_eq_zero_iff, sub_pos, sub_eq_zero]
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨j, hj, h⟩
    interval_cases j
    exacts [.inl (h.trans hu), .inr (h.trans hv)]
  · rintro (h | h)
    exacts [⟨0, two_pos, h.trans hu.symm⟩, ⟨1, one_lt_two, h.trans hv.symm⟩]

/-- The colours near a crossing. -/
theorem eventually_eq_crossColour (hF : F.IsLeftDirected κ N) (hS : IsScanned F.trace z n a b)
    (hV : ∀ q ∈ V, ∃ k < n, q = z k) (hh : IsField F.trace V h)
    (hΦ : ∀ y, (∀ k < n, (z k).im ≠ y) → IsRowAt F.trace h c y (Φ (storey z n y))) (hk : k < n)
    {i j : ℕ} (hg : F.IsNodeAt κ (z k) (.cross i j)) (ha : a k = 2) (hb : b k = 2) :
    ∀ᶠ w in 𝓝[≠] z k, h w = crossColour Φ k (leftCount F.trace (z k))
      (SignType.sign (F.gap i w * dx (F.gap i) (z k)))
        (SignType.sign (F.gap j w * dx (F.gap j) (z k))) := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, -, -⟩ := hg
  obtain ⟨u, hu, hu', huq, hus⟩ := exists_eventually_sign_eq (hF.smooth i) h₀ h₂
  obtain ⟨v, hv, hv', hvq, hvs⟩ := exists_eventually_sign_eq (hF.smooth j) h₁ h₃
  have hut : Tendsto u (𝓝 (z k).im) (𝓝 (z k).re) := huq ▸ hu.continuous.tendsto _
  have hvt : Tendsto v (𝓝 (z k).im) (𝓝 (z k).re) := hvq ▸ hv.continuous.tendsto _
  have hmem : ∀ᶠ y in 𝓝 (z k).im, (⟨u y, y⟩ : ℂ) ∈ F.trace ∧ (⟨v y, y⟩ : ℂ) ∈ F.trace := by
    have h₅ := (tendsto_mk (z k) le_rfl).comp (hut.prodMk tendsto_id)
    have h₆ := (tendsto_mk (z k) le_rfl).comp (hvt.prodMk tendsto_id)
    filter_upwards [h₅.eventually hus, h₆.eventually hvs] with y h₇ h₈
    simp only [Function.comp_apply, id, sub_self, sign_zero, sign_eq_zero_iff, mul_eq_zero, h₂, h₃,
      or_false] at h₇ h₈
    exact ⟨.inl ⟨i, h₇⟩, .inl ⟨j, h₈⟩⟩
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun y => u y - v y)
    (x₀ := (z k).im) (by
      rw [deriv_fun_sub (hu.differentiable (by simp) _) (hv.differentiable (by simp) _), hu', hv']
      linarith) (by rw [huq, hvq, sub_self])
  have hlt : ∀ᶠ y in 𝓝[<] (z k).im, u y < v y := by
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    rwa [sign_neg (a := y - (z k).im) (sub_neg.2 hy'), sign_eq_neg_one_iff, sub_neg] at hy
  have hgt : ∀ᶠ y in 𝓝[>] (z k).im, v y < u y := by
    filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hy'
    rwa [sign_pos (a := y - (z k).im) (sub_pos.2 hy'), sign_eq_one_iff, sub_pos] at hy
  obtain ⟨x, x', hx, hx', below, above⟩ := exists_eventually_eq_legs hS hΦ hk
  have hrow := isRowColouring hS hΦ hV hh
  rw [ha] at hx below
  rw [hb] at hx' above
  have key : ∀ᶠ w in 𝓝 (z k), w.im ≠ (z k).im → h w = crossColour Φ k (leftCount F.trace (z k))
      (SignType.sign (w.re - u w.im)) (SignType.sign (w.re - v w.im)) := by
    refine eventually_of_below_above ?_ ?_
    · filter_upwards [below, tendsto_snd.eventually hlt, tendsto_snd.eventually (eventually_legs_eq
        hx (hut.mono_left nhdsWithin_le_nhds) (hvt.mono_left nhdsWithin_le_nhds)
          (hmem.filter_mono nhdsWithin_le_nhds) hlt)] with p h₅ h₆ h₇
      rw [h₅, colour_legs Φ k _ (x := fun j => x j p.2) h₇.1 h₇.2, crossColour, if_pos]
      exact SignType.sign.monotone (by linarith)
    · filter_upwards [above, tendsto_snd.eventually hgt, tendsto_snd.eventually (eventually_legs_eq
        hx' (hvt.mono_left nhdsWithin_le_nhds) (hut.mono_left nhdsWithin_le_nhds)
          ((hmem.filter_mono nhdsWithin_le_nhds).mono fun _ => And.symm) hgt)] with p h₅ h₆ h₇
      have h₈ : SignType.sign (p.1 - u p.2) ≤ SignType.sign (p.1 - v p.2) :=
        SignType.sign.monotone (by linarith)
      have h₉ : SignType.sign (p.1 - u p.2) = 0 → SignType.sign (p.1 - v p.2) ≠ 0 := by
        simp only [ne_eq, sign_eq_zero_iff]
        exact fun h₉ h₁₀ => by linarith
      rw [h₅, colour_legs Φ (k + 1) _ (x := fun j => x' j p.2) h₇.1 h₇.2, crossColour, or_comm,
        legCount_comm]
      generalize SignType.sign (p.1 - u p.2) = s at h₈ h₉ ⊢
      generalize SignType.sign (p.1 - v p.2) = t at h₈ h₉ ⊢
      split_ifs with h₁₀
      · obtain rfl := le_antisymm h₈ h₁₀
        cases s
        · exact absurd rfl (h₉ rfl)
        · simpa [legCount] using hrow.gap k hk _ le_rfl
        · simpa [legCount, ha, hb] using hrow.right k hk _ le_rfl False
      · rfl
  refine eventually_eq_of_ne hS hV hh hk ?_ ?_
  · filter_upwards [key, hus, hvs] with w h₅ h₆ h₇ h₈
    rw [h₅ h₈, h₆, h₇]
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds hus,
      eventually_nhdsWithin_of_eventually_nhds hvs, self_mem_nhdsWithin] with w h₅ h₆ hw him
    have hre : w.re - (z k).re ≠ 0 := sub_ne_zero.2 fun h => hw (Complex.ext h him)
    have hs : ∀ m, SignType.sign (F.gap m w * dx (F.gap m) (z k)) =
        SignType.sign (w.re - (z k).re) → ∀ᶠ w' in 𝓝 w, SignType.sign
          (F.gap m w' * dx (F.gap m) (z k)) = SignType.sign (F.gap m w * dx (F.gap m) (z k)) := by
      intro m h
      have h₇ := (continuousAt_sign_of_ne_zero (by rwa [← sign_ne_zero, h, sign_ne_zero])).comp
        (x := w) ((hF.smooth m).continuous.mul_const (dx (F.gap m) (z k))).continuousAt
      rwa [ContinuousAt, nhds_discrete SignType, tendsto_pure] at h₇
    rw [him, huq] at h₅
    rw [him, hvq] at h₆
    filter_upwards [hs i h₅, hs j h₆] with w' h₇ h₈
    rw [h₇, h₈]

theorem forall_lt_four {P : ℕ → Prop} : (∀ m < 4, P m) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h 0 (by simp), h 1 (by simp), h 2 (by simp), h 3 (by simp)⟩, ?_⟩
  rintro ⟨h₀, h₁, h₂, h₃⟩ m hm
  interval_cases m <;> assumption

/-- **The colours around a crossing**, and those of the levels below and above it. -/
theorem nodeRule_cross_iff (hF : F.IsLeftDirected κ N) (hS : IsScanned F.trace z n a b)
    (hV : ∀ q ∈ V, ∃ k < n, q = z k) (hh : IsField F.trace V h)
    (hΦ : ∀ y, (∀ k < n, (z k).im ≠ y) → IsRowAt F.trace h c y (Φ (storey z n y))) (hk : k < n)
    {i j : ℕ} (hg : F.IsNodeAt κ (z k) (.cross i j)) (ha : a k = 2) (hb : b k = 2) (d e : ℕ → K) :
    NodeRule d e (F.quarter (z k) i j) (.cross i j) (fun t => Φ k (leftCount F.trace (z k) + t))
        (fun t => Φ (k + 1) (leftCount F.trace (z k) + t)) ↔
      IsAround (F.gap (min i j)) (F.gap (max i j)) (z k) h d e := by
  have key := eventually_eq_crossColour hF hS hV hh hΦ hk hg ha hb
  obtain ⟨h₀, h₁, h₂, h₃, h₄, -, -⟩ := hg
  simp_rw [sign_mul] at key
  have hjac : jac (F.gap i) (F.gap j) (z k) = dx (F.gap i) (z k) * dx (F.gap j) (z k) *
      (dt (F.gap j) (z k) / dx (F.gap j) (z k) - dt (F.gap i) (z k) / dx (F.gap i) (z k)) := by
    rw [jac]
    field_simp
  have hsign : SignType.sign (jac (F.gap i) (F.gap j) (z k)) =
      SignType.sign (dx (F.gap i) (z k)) * SignType.sign (dx (F.gap j) (z k)) := by
    rw [hjac, sign_mul, sign_mul, sign_pos (sub_pos.2 h₄), mul_one]
  have hne : jac (F.gap i) (F.gap j) (z k) ≠ 0 := by
    rw [hjac]
    exact mul_ne_zero (mul_ne_zero h₂ h₃) (sub_pos.2 h₄).ne'
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [min_eq_left hij.le, max_eq_right hij.le, isAround_iff (W := fun s => crossColour Φ k
      (leftCount F.trace (z k)) (s.1 * SignType.sign (dx (F.gap i) (z k)))
        (s.2 * SignType.sign (dx (F.gap j) (z k)))) (hF.smooth i) (hF.smooth j) h₀ h₁ hne key,
      hsign, quarter, if_pos hij, forall_lt_four, forall_lt_four]
    rcases lt_or_gt_of_ne h₂ with hi | hi <;> rcases lt_or_gt_of_ne h₃ with hj | hj <;>
      simp [hi, hj, hj.not_gt, sign_neg, sign_pos, NodeRule, regionSign, legSign, crossColour,
        legCount] <;> tauto
  · exact (lt_irrefl _ h₄).elim
  · have hswap : jac (F.gap j) (F.gap i) (z k) = -jac (F.gap i) (F.gap j) (z k) := by
      rw [jac, jac]
      ring
    rw [min_eq_right hij.le, max_eq_left hij.le, isAround_iff (W := fun s => crossColour Φ k
      (leftCount F.trace (z k)) (s.2 * SignType.sign (dx (F.gap i) (z k)))
        (s.1 * SignType.sign (dx (F.gap j) (z k)))) (hF.smooth j) (hF.smooth i) h₁ h₀
          (hswap ▸ neg_ne_zero.2 hne) key, hswap, Left.sign_neg, hsign, quarter, if_neg hij.not_gt,
      forall_lt_four, forall_lt_four]
    rcases lt_or_gt_of_ne h₂ with hi | hi <;> rcases lt_or_gt_of_ne h₃ with hj | hj <;>
      simp [hi, hj, hi.not_gt, sign_neg, sign_pos, NodeRule, regionSign, legSign, crossColour,
        legCount] <;> tauto

/-- **The colour around a dot**, and that of the level below it. -/
theorem nodeRule_dot_iff (hS : IsScanned F.trace z n a b)
    (hV : ∀ q ∈ V, ∃ k < n, q = z k) (hh : IsField F.trace V h)
    (hΦ : ∀ y, (∀ k < n, (z k).im ≠ y) → IsRowAt F.trace h c y (Φ (storey z n y))) (hk : k < n)
    {m i j : ℕ} (ha : a k = 0) (hb : b k = 0) (d e : ℕ → K) (r : ℕ) :
    NodeRule d e r (.dot m i j) (fun t => Φ k (leftCount F.trace (z k) + t))
        (fun t => Φ (k + 1) (leftCount F.trace (z k) + t)) ↔
      ∀ᶠ q in 𝓝[≠] z k, h q = d 0 := by
  have key := eventually_eq_of_isolated hS hΦ hV hh hk ha hb
  refine ⟨fun H => ?_, fun H => ?_⟩
  · filter_upwards [key] with w hw
    exact hw.trans H.symm
  · obtain ⟨w, h₁, h₂⟩ := (H.and key).exists
    exact h₁.symm.trans h₂

end FoamCat.SpaceFoam
