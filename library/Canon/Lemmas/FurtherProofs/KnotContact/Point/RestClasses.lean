/-
The classes of products at the ends of the blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.MixedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Point.BlockEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Point.NarrowProducts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockWords

/-!
# Products at the ends of the blocks

A product of a chord from the origin to a strand and a chord back to the origin, both at the end of
a block, has no other chord if they end at the same strand, and then it is 1 or one turn round this
strand.  Otherwise it has the short chord between the two strands, and its ways are trivial.

## Main results

* `KnotContact.Thin.AxisKnot.eventually_rest_classes`: the chords and the classes of products.
-/

open Filter Set Topology Braid
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open LinkCoordinates NgDGA

variable {n m M q : ℕ}

/-- Partial sums determine the terms. -/
private theorem eq_of_sum_Iic_eq {k : ℕ} {f g : Fin (k + 1) → ℝ}
    (h : ∀ j, ∑ i ∈ Finset.Iic j, f i = ∑ i ∈ Finset.Iic j, g i) (j : Fin (k + 1)) : f j = g j := by
  have h1 := h j
  induction j using Fin.cases with
  | zero => rwa [Blocks.sum_Iic_zero, Blocks.sum_Iic_zero] at h1
  | succ j => rwa [Blocks.sum_Iic_succ, Blocks.sum_Iic_succ, h, add_right_inj] at h1

/-- A small multiple of a whole turn vanishes. -/
private theorem eq_zero_of_small {k : ℤ} (h1 : -6 < 2 * Real.pi * k) (h2 : 2 * Real.pi * k < 6) :
    k = 0 := by
  have hpi := Real.pi_gt_three
  by_contra h3
  obtain h3 | h3 := lt_or_gt_of_ne h3
  · have h4 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h3
    nlinarith
  · have h4 : (1 : ℝ) ≤ k := by exact_mod_cast h3
    nlinarith

/-- Two points of a knot on the same ray, in the same turn. -/
private theorem eq_zero_of_mem_Ico (hn : 0 < n) {x y t : ℝ} {k : ℤ}
    (hx : n * x ∈ Ico t (t + 2 * Real.pi * n)) (hy : n * y ∈ Ico t (t + 2 * Real.pi * n))
    (h : n * (x + 2 * Real.pi * k) = n * y) : k = 0 := by
  have h1 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  by_contra h2
  obtain h2 | h2 := lt_or_gt_of_ne h2
  · have h3 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h2
    nlinarith [hx.2, hy.1, mul_pos Real.two_pi_pos h1]
  · have h3 : (1 : ℝ) ≤ k := by exact_mod_cast h2
    nlinarith [hx.1, hy.2, mul_pos Real.two_pi_pos h1]

/-- The turns of the two ways beside a short chord whose covector has the angle `x`. -/
private theorem eq_zero_of_half_turns {x ψ₀ ψ₁ : ℝ} {σ : ℤˣ} {a b : ℤ}
    (hx : x ∈ Ico (-Real.pi) Real.pi) (hs : 0 < σ * Real.sin x) (h₀ : |ψ₀| < 1 / 4)
    (h₁ : |ψ₁ - Real.pi| < 1 / 4) (ha : 0 < σ * (x - 2 * Real.pi * a - ψ₀))
    (hb : 0 < σ * (ψ₁ - 2 * Real.pi * b - (x + if x < 0 then 2 * Real.pi else 0)))
    (h : |x - 2 * Real.pi * a - ψ₀ + (ψ₁ - 2 * Real.pi * b -
      (x + if x < 0 then 2 * Real.pi else 0)) - σ * Real.pi| < 1) : a = 0 ∧ b = 0 := by
  rw [abs_lt] at h h₀ h₁
  have hpi := Real.pi_lt_d2
  obtain rfl | rfl := Int.units_eq_one_or σ
  · simp only [Units.val_one, Int.cast_one, one_mul] at hs ha hb h
    have h1 : 0 < x := by
      by_contra! h1
      exact hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le h1 hx.1)
    rw [if_neg h1.not_gt, add_zero] at hb h
    constructor <;> refine eq_zero_of_small ?_ ?_ <;> linarith [hx.2]
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_pos]
      at hs ha hb h
    have h1 : x < 0 := by
      by_contra! h1
      exact hs.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi h1 hx.2.le)
    rw [if_pos h1] at hb h
    constructor <;> refine eq_zero_of_small ?_ ?_ <;> linarith [hx.1]

variable {A : AxisKnot n m} {β : Blocks n} {δ b c ε : ℝ}

/-- The place of a chord that ends on the knot. -/
private theorem AxisKnot.IsThin.point_left (hA : A.IsThin β q δ b c ε) {x : LinkChord A.knot 0}
    (hx : x.finish ∈ unitConormal A.knot) :
    point (ripple m b (b ^ 2) (β.radius δ)) (ripple m b 0 fun i θ => β.height δ i θ + c) ε
      ⟨0, hA.pos⟩ (n * (A.framing x).left 0) = x.finish.1 := by
  have h1 := hA.isEndCoordinates.torusPoint_eq x true hx
  rw [← (hA.isChordFraming x).2.2.2 hx] at h1
  exact (hA.knot_eq _).symm.trans (congrArg Prod.fst h1)

/-- The place of a chord that starts on the knot. -/
private theorem AxisKnot.IsThin.point_right (hA : A.IsThin β q δ b c ε) {x : LinkChord A.knot 0}
    (hx : x.start ∈ unitConormal A.knot) :
    point (ripple m b (b ^ 2) (β.radius δ)) (ripple m b 0 fun i θ => β.height δ i θ + c) ε
      ⟨0, hA.pos⟩ (n * (A.framing x).right 0) = x.start.1 := by
  have h1 := hA.isEndCoordinates.torusPoint_eq x false hx
  rw [← (hA.isChordFraming x).2.2.1 hx] at h1
  exact (hA.knot_eq _).symm.trans (congrArg Prod.fst h1)

/-- The number of a strand at a narrow slice. -/
private theorem AxisKnot.IsThin.hasNumber (hA : A.IsThin β q δ b c ε) (hε : 0 < ε) {T : ℝ}
    {s : ZMod (2 * m)} {i : Fin n} (h : point (ripple m b (b ^ 2) (β.radius δ))
      (ripple m b 0 fun i θ => β.height δ i θ + c) ε ⟨0, hA.pos⟩ T =
        point (ripple m b (b ^ 2) (β.radius δ)) (ripple m b 0 fun i θ => β.height δ i θ + c) ε
          (β.strandAt q s i) (narrowAngle s)) :
    β.HasNumber q ⟨0, hA.pos⟩ T s (-(Real.pi / (2 * m))) i :=
  .of_point hA.isSliced.toIsConfLoop hε (h.trans (congrArg _ (by
    rw [narrowAngle, wideAngle]
    ring)))

/-- **The arcs of products at the ends of the blocks**: there is at most one short chord, the ends
of each arc have one place along the knot, and the covectors turn to one side, by half a turn. -/
theorem AxisKnot.eventually_rest_arcs (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ β : Blocks n, β.length = M →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ (s : ZMod (2 * (M * q))) (i j : Fin n), q ∣ s.val →
      ∀ (l : ℕ) (e : Fin (l + 1) → LinkChord A.knot 0 × Bool) (a : Fin (l + 2) → Fin 3 → ℤ) G,
      IsModelTrail n A.angle A.framing (A.axisName (.toNarrow s i), false)
        (List.ofFn fun k : Fin (l + 1) => (∑ k' ∈ Finset.Iic k.castSucc,
          arcChange (fun v => ((n * v 0, A.angle v) : ℝ × ℝ))
            (fun x => (endFraming A.framing x).left) (fun x => (endFraming A.framing x).right)
            (A.axisName (.toNarrow s i), false) e a k', e k)) G →
      (∀ i : Fin l, (e i.castSucc).1.IsPure ∧ (e i.castSucc).2 = false) →
      e (Fin.last l) = (A.axisName (.fromNarrow s j), true) →
      |A.angle (A.framing (A.axisName (.toNarrow s i))).left| < 1 / 4 ∧
      |A.angle (A.framing (A.axisName (.fromNarrow s j))).right - Real.pi| < 1 / 4 ∧
      ∀ S E : Fin (l + 1) → Fin 3 → ℝ,
      S = Fin.cons (A.framing (A.axisName (.toNarrow s i))).left
        (fun i : Fin l => (endFraming A.framing (e i.castSucc)).right) →
      E = (fun j => (endFraming A.framing (e j)).left + turns (a j.castSucc)) →
        l ≤ 1 ∧ (∀ k, n * E k 0 = n * S k 0) ∧ ∃ σ : ℤˣ,
          |∑ k, (A.angle (E k) - A.angle (S k)) - σ * Real.pi| < 1 ∧
          (∀ k : Fin l, 0 < σ * (e k.castSucc).1.start.2 2) ∧
          ∀ k, 0 < σ * (A.angle (E k) - A.angle (S k)) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact .of_forall fun q β _ => .of_forall fun ε A hA => absurd hA.pos (lt_irrefl 0)
  filter_upwards [Blocks.eventually_rest_products n hM hδ b c, eventually_gt_atTop 0]
    with q hrest hq β hβM
  by_cases hsl : IsSliced (M * q) (β.slot M) (ripple (M * q) b (b ^ 2) (β.radius δ))
    (ripple (M * q) b 0 fun i θ => β.height δ i θ + c) ∧
      ∀ i, IsWave (M * q) (ripple (M * q) b (b ^ 2) (β.radius δ) i)
  swap
  · exact .of_forall fun ε A hA => absurd ⟨hβM ▸ hA.isSliced, hA.isWave⟩ hsl
  obtain ⟨hsl, hwave⟩ := hsl
  obtain rfl : β.length = M := hβM
  have hm0 : 0 < β.length * q := by positivity
  obtain ⟨C, htame, hsteep⟩ := hsl.exists_isTame_of_isWave hm0 hwave
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) := by fun_prop
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hk₁ (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [self_mem_nhdsWithin, hrest β _ _ rfl rfl rfl hsl hk hk₀ hk₁,
    IsTame.eventually_product_trail (n := n) hm0 C, IsTame.eventually_narrow_product (n := n) hm0 C,
    eventually_all.2 fun i => hsl.eventually_slice_axis hm0 (hwave i),
    IsSteep.eventually_level_end (n := n) (m := β.length * q) C (δ := 1 / 4) (by norm_num)]
    with ε (hε : 0 < ε) hrest htrail hprod hcrit hlevel A hA hnd hR s i j hs l e a G hG he hlast
  set i₀ : Fin n := ⟨0, hA.pos⟩
  set F := A.framing
  have hF c : (F c).IsOver (c.cylinder false) := (hA.isChordFraming c).2.1
  -- the places of the ends
  obtain ⟨hc, hc'⟩ := hA.isAxisNaming.isToKnot (.toNarrow s i) trivial
  obtain ⟨hd, hd'⟩ := hA.isAxisNaming.isFromKnot (.fromNarrow s j) id
  set c₀ := A.axisName (.toNarrow s i)
  set d := A.axisName (.fromNarrow s j)
  have hN₀ := hA.hasNumber hε ((hA.point_left hc.2).trans hc')
  have hN₁ := hA.hasNumber hε ((hA.point_right hd.1).trans hd')
  have hcos {T : ℝ} {s : ZMod (2 * (β.length * q))} {i : Fin n}
      (h : β.HasNumber q i₀ T s (-(Real.pi / (2 * (β.length * q : ℕ)))) i) :
      Real.cos (2 * (β.length * q : ℕ) * T) < 0 := (h.cos_eq hm0).trans_lt (by norm_num)
  -- the angles of the covectors at the ends
  have hangle (x : LinkChord A.knot 0) (v : Bool) (hx : if v then x.IsFromKnot else x.IsToKnot)
      (f : A.coordinates.FramedChord) (hf : f.IsOver (x.cylinder v)) (hΘ : A.angle f.left ∈
        Ico ((bif v then Real.pi else 0) - Real.pi) ((bif v then Real.pi else 0) + Real.pi)) :
      |A.angle f.left - bif v then Real.pi else 0| < 1 / 4 := by
    obtain ⟨ψ, hψ, k, hk⟩ := hlevel htame.toIsSteep A.knot i₀ hA.knot_eq A.coordinates A.angle
      hA.hasAngle x v hx f hf 0
    rw [turns_zero, add_zero] at hk
    rw [hk] at hΘ ⊢
    rw [abs_lt] at hψ
    obtain rfl : k = 0 := by
      cases v <;> refine eq_zero_of_small ?_ ?_ <;> simp at hΘ <;> linarith [Real.pi_lt_d2]
    rw [abs_lt]
    cases v <;> simp <;> constructor <;> linarith
  refine ⟨by simpa using hangle c₀ false hc (F c₀) (hF c₀) (by simpa using
      (hA.isAxisFraming.left_mem c₀ hc.2).2),
    hangle d true hd (F d).reverse (hF d).reverse (by
      simpa [← two_mul] using! (hA.isAxisFraming.right_mem d hd.1).2), ?_⟩
  rintro _ _ rfl rfl
  have hletters (x) (hx : x ∈ List.ofFn fun k : Fin (l + 1) => (∑ k' ∈ Finset.Iic k.castSucc,
      arcChange (fun v => ((n * v 0, A.angle v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
        (fun x => (endFraming F x).right) (c₀, false) e a k', e k)) :
      x.2.1.IsPure ∧ x.2.2 = false ∨ x.2 = (d, true) := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
    induction k using Fin.lastCases with
    | last => exact .inr hlast
    | cast k => exact .inl (he k)
  have hpair : (List.ofFn fun k : Fin (l + 1) => (∑ k' ∈ Finset.Iic k.castSucc,
      arcChange (fun v => ((n * v 0, A.angle v) : ℝ × ℝ)) (fun x => (endFraming F x).left)
        (fun x => (endFraming F x).right) (c₀, false) e a k', e k)).Pairwise
      fun x x' => x.2.1.IsPure ∨ x'.2.1.IsPure := by
    refine List.pairwise_ofFn.2 fun k k' hk => .inl ?_
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hk.trans_le (Fin.le_last k')).ne
    exact (he k).1
  have hR3 (s) : ‖A.knot 0 s‖ ≤ 3 := by linarith [hR s]
  obtain ⟨v, L₀, L₁, σ, -, h1, h2, -, -, -, h3⟩ := htrail htame hwave hsteep hcrit A.knot i₀
    hA.knot_eq hnd hR3 A.coordinates A.angle hA.continuous_angle hA.hasAngle F hF c₀ _ G hc hG
      (fun x hx => (hletters x hx).imp_right fun h => by
        rw [h]
        exact ⟨hd, rfl, fun s' hs' => hcos (hA.hasNumber hε
          (((hA.knot_eq s').symm.trans hs').trans hd'))⟩) hpair
  obtain ⟨rfl, rfl, rfl⟩ := h3 (hcos hN₀)
  rw [List.nil_append, show (Prod.map ((0 : ℝ × ℝ) + ·) id :
    (ℝ × ℝ) × (LinkChord A.knot 0 × Bool) → _) = id from
      funext fun x => Prod.ext (zero_add _) rfl, List.map_id] at h2
  subst h2
  obtain ⟨l', e', a', ⟨x, w, hw, hA'⟩, he', hd₁, h3⟩ := hprod htame hcrit A.knot i₀ hA.knot_eq hnd
    hR A.coordinates A.angle hA.continuous_angle hA.hasAngle F hF c₀ d _ hc h1 hletters hpair
      (hcos hN₀) (by
        obtain ⟨k, hk, -⟩ := hN₀
        obtain ⟨k', hk', -⟩ := hN₁
        exact ⟨k' - k, by rw [hk, hk']; push_cast; ring⟩)
  obtain ⟨h4, h5, σ, h6⟩ := h3 _ _ rfl rfl
  have h7 := List.ofFn_inj'.1 h4
  rw [Sigma.mk.injEq] at h7
  obtain rfl : l = l' := by omega
  have h8 := eq_of_heq h7.2
  obtain rfl : e' = e := funext fun k => (congrArg Prod.snd (congrFun h8 k)).symm
  -- the arcs
  set S : Fin (l + 1) → Fin 3 → ℝ := Fin.cons (F c₀).left
    fun i : Fin l => (endFraming F (e' i.castSucc)).right
  set E : Fin (l + 1) → Fin 3 → ℝ := fun j => (endFraming F (e' j)).left + turns (a j.castSucc)
  set E' : Fin (l + 1) → Fin 3 → ℝ := fun j => (endFraming F (e' j)).left + turns (a' j.castSucc)
  have h9 (k : Fin (l + 1)) := congrArg Prod.fst (congrFun h8 k)
  simp only [sum_arcChange] at h9
  have h10 : ∀ k, n * E k 0 - n * S k 0 = 0 := eq_of_sum_Iic_eq (g := 0) fun k =>
    (Prod.fst_sum ..).symm.trans ((congrArg Prod.fst (h9 k)).trans (by simp))
  have h11 : ∀ k, A.angle (E k) - A.angle (S k) = A.angle (E' k) - A.angle (S k) :=
    eq_of_sum_Iic_eq fun k => (Prod.snd_sum ..).symm.trans (congrArg Prod.snd (h9 k))
  replace h6 : |∑ j, (A.angle (E' j) - A.angle (S j)) - σ * Real.pi| < 1 := h6
  obtain ⟨h12, h13, h14⟩ := hrest hcrit A.knot i₀ hA.knot_eq A.coordinates A.angle
    hA.continuous_angle hA.hasAngle l x w c₀ (fun i => (e' i).1) (fun i => (e' i).2) hw hc he'
      (congrArg Prod.snd hd₁) (hd₁ ▸ hd) (F c₀) (fun i => endFraming F (e' i)) a' (hF c₀)
      (isOver_endFraming hF <| e' ·) hA' S E' rfl rfl
      (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (sub_eq_zero.2 (h5 j))) s hs (by
        obtain ⟨k, hk, -⟩ := hN₀
        exact ⟨k, hk.trans (by rw [narrowAngle, wideAngle]; ring)⟩) σ h6
  simp only [← h11] at h6 h14
  exact ⟨h12, fun k => sub_eq_zero.1 (h10 k), σ, h6, h13, h14⟩

/-- **The classes of products at the ends of the blocks**, for buildings of discs of the model. -/
theorem AxisKnot.eventually_rest_classes (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ β : Blocks n, β.length = M →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε →
      HasMorseLinkChords A.knot 0 → (∀ s, ‖A.knot 0 s‖ < 2) →
      ∀ (s : ZMod (2 * (M * q))) (i j : Fin n), q ∣ s.val →
      ∀ (l : ℕ) (e : Fin (l + 1) → LinkChord A.knot 0 × Bool) (a : Fin (l + 2) → Fin 3 → ℤ) G,
      IsModelTrail n A.angle A.framing (A.axisName (.toNarrow s i), false)
        (List.ofFn fun k : Fin (l + 1) => (∑ k' ∈ Finset.Iic k.castSucc,
          arcChange (fun v => ((n * v 0, A.angle v) : ℝ × ℝ))
            (fun x => (endFraming A.framing x).left) (fun x => (endFraming A.framing x).right)
            (A.axisName (.toNarrow s i), false) e a k', e k)) G →
      (∀ i : Fin l, (e i.castSucc).1.IsPure ∧ (e i.castSucc).2 = false ∧
        (e i.castSucc).1.degree = 0) →
      e (Fin.last l) = (A.axisName (.fromNarrow s j), true) →
      (l = 0 ∧ i = j ∧ a 0 0 = 0 ∧ (a 0 1 = 0 ∨ a 0 1 = 1)) ∨
      l = 1 ∧ ∃ h : i ≠ j,
        (∀ k : Fin l, (e k.castSucc).1 = (A.name (.a s ⟨(i, j), h⟩)).toLinkChord 0) ∧
        ∀ k : Fin (l + 1), a k.castSucc 0 = 0 ∧ a k.castSucc 1 = 0 := by
  filter_upwards [AxisKnot.eventually_rest_arcs n hM hδ b c, eventually_gt_atTop 0]
    with q hrest hq β hβM
  obtain rfl : β.length = M := hβM
  have hm0 : 0 < β.length * q := by positivity
  filter_upwards [self_mem_nhdsWithin, hrest β rfl]
    with ε (hε : 0 < ε) hrest A hA hnd hR s i j hs l e a G hG he hlast
  obtain ⟨hψ₀, hψ₁, hrest⟩ := hrest A hA hnd hR s i j hs l e a G hG
    (fun i => ⟨(he i).1, (he i).2.1⟩) hlast
  obtain ⟨hl, hround, σ, h1, h2, h3⟩ := hrest _ _ rfl rfl
  obtain ⟨hc, hc'⟩ := hA.isAxisNaming.isToKnot (.toNarrow s i) trivial
  obtain ⟨hd, hd'⟩ := hA.isAxisNaming.isFromKnot (.fromNarrow s j) id
  have hN₀ := hA.hasNumber hε ((hA.point_left hc.2).trans hc')
  have hN₁ := hA.hasNumber hε ((hA.point_right hd.1).trans hd')
  have hcleft := hA.isAxisFraming.left_mem _ hc.2
  have hdright := hA.isAxisFraming.right_mem _ hd.1
  set F := A.framing
  set c₀ := A.axisName (.toNarrow s i)
  set d := A.axisName (.fromNarrow s j)
  set S : Fin (l + 1) → Fin 3 → ℝ := Fin.cons (F c₀).left
    fun i : Fin l => (endFraming F (e i.castSucc)).right
  set E : Fin (l + 1) → Fin 3 → ℝ := fun j => (endFraming F (e j)).left + turns (a j.castSucc)
  have hS0 : S 0 = (F c₀).left := rfl
  replace hround : ∀ k, n * E k 0 = n * S k 0 := hround
  replace h1 : |∑ k, (A.angle (E k) - A.angle (S k)) - σ * Real.pi| < 1 := h1
  replace h3 : ∀ k, 0 < σ * (A.angle (E k) - A.angle (S k)) := h3
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · left
    have hE0 : E 0 = (F d).right + turns (a 0) :=
      congrArg (fun x => (endFraming F x).left + turns (a 0)) hlast
    have h4 := hround 0
    rw [hE0, hS0] at h4
    have h5 : a 0 0 = 0 := eq_zero_of_mem_Ico hA.pos hdright.1 hcleft.1 h4
    have h6 : n * (F d).right 0 = n * (F c₀).left 0 := by simpa [turns, h5] using h4
    refine ⟨rfl, hN₀.unique (h6 ▸ hN₁), h5, ?_⟩
    rw [Fin.sum_univ_one, hE0, hA.angle_add_turns, hS0, h5, abs_lt] at h1
    rw [abs_lt] at hψ₀ hψ₁
    obtain rfl | rfl := Int.units_eq_one_or σ
    · simp at h1
      exact .inl (eq_zero_of_small (by linarith) (by linarith))
    · simp at h1
      refine .inr (sub_eq_zero.1 (eq_zero_of_small ?_ ?_)) <;> push_cast <;> linarith
  · right
    obtain ⟨hx, hx', hxdeg⟩ := he 0
    obtain ⟨y, hy⟩ := hA.isNaming.bijective.surjective ((e 0).1.toReebChord hx)
    have hy' : (A.name y).toLinkChord 0 = (e 0).1 := congrArg (ReebChord.toLinkChord 0) hy
    replace hxdeg : (e 0).1.degree = 0 := hxdeg
    rw [← hy', ReebChord.degree_toLinkChord, hA.isNaming.degree] at hxdeg
    obtain ⟨s', p, rfl⟩ : ∃ s' p, y = .a s' p := by
      rcases y with ⟨s', p⟩ | _ | _ | _
      · exact ⟨s', p, rfl⟩
      all_goals simp [SlicedChord.degree] at hxdeg
    have he0 : e 0 = ((A.name (.a s' p)).toLinkChord 0, false) := Prod.ext hy'.symm hx'
    have hpure : ((A.name (.a s' p)).toLinkChord 0).IsPure := ReebChord.isPure_toLinkChord _
    have hN₂ := hA.hasNumber hε ((hA.point_left hpure.2).trans (hA.isNaming.finish (.a s' p)))
    have hN₃ := hA.hasNumber hε ((hA.point_right hpure.1).trans (hA.isNaming.start (.a s' p)))
    have hxleft := hA.isAxisFraming.left_mem _ hpure.2
    have hxright := hA.isAxisFraming.right_mem _ hpure.1
    set x := (A.name (.a s' p)).toLinkChord 0
    have hE0 : E 0 = (F x).left + turns (a 0) :=
      congrArg (fun x => (endFraming F x).left + turns (a 0)) he0
    have hE1 : E 1 = (F d).right + turns (a 1) :=
      congrArg (fun x => (endFraming F x).left + turns (a 1)) hlast
    have hS1 : S 1 = (F x).right := congrArg (fun x => (endFraming F x).right) he0
    have h4 := hround 0
    have h5 := hround 1
    rw [hE0, hS0] at h4
    rw [hE1, hS1] at h5
    have h6 : a 0 0 = 0 := eq_zero_of_mem_Ico hA.pos hxleft.1 hcleft.1 h4
    have h7 : a 1 0 = 0 := eq_zero_of_mem_Ico hA.pos hdright.1 hxright.1 h5
    -- the strands
    have h8 : n * (F x).left 0 = n * (F c₀).left 0 := by simpa [turns, h6] using h4
    have h9 : n * (F d).right 0 = n * (F x).right 0 := by simpa [turns, h7] using h5
    have hu : 0 < Real.pi / (2 * (β.length * q : ℕ)) := by positivity
    obtain ⟨rfl, -, h10⟩ | ⟨-, h10, -⟩ := (h8 ▸ hN₀).eq_or_eq rfl hm0
      (by rw [abs_neg, abs_of_pos hu]) hN₂ (.inl rfl)
    swap
    · have h11 : 0 < Real.pi / (β.length * q : ℕ) := by positivity
      linarith
    have h11 : p.1.2 = j := hN₃.unique (h9 ▸ hN₁)
    subst h10 h11
    refine ⟨rfl, p.2, fun k => by rw [Subsingleton.elim k 0]; exact congrArg Prod.fst he0, ?_⟩
    -- the angles
    have h12 : A.angle (F x).right =
        A.angle (F x).left + if A.angle (F x).left < 0 then 2 * Real.pi else 0 := by
      obtain ⟨k, hk, -⟩ := hN₂
      obtain ⟨k', hk', -⟩ := hN₃
      exact hA.isAxisFraming.right_eq hA.hasAngle hA.isEndCoordinates hA.isChordFraming hpure
        (q := k' - k) (by rw [hk, hk']; push_cast; ring)
    obtain ⟨r₁, hr₁, -, hr₂⟩ : HasAngle (n * (F x).left 0) (A.angle (F x).left) x.start.2 := by
      have h13 := hA.isEndCoordinates.torusPoint_eq x true hpure.2
      rw [← (hA.isChordFraming x).2.2.2 hpure.2] at h13
      have h14 := hA.hasAngle (F x).left
      rwa [h13] at h14
    have h13 := h2 0
    rw [show (e (Fin.castSucc 0)).1 = x from congrArg Prod.fst he0, hr₂, mul_left_comm] at h13
    have h14 := h3 0
    have h15 := h3 1
    rw [Fin.sum_univ_two] at h1
    rw [hE0, hA.angle_add_turns, h6, hS0] at h1 h14
    rw [hE1, hA.angle_add_turns, h7, hS1, h12] at h1 h15
    simp only [Int.cast_zero, mul_zero, zero_sub, mul_neg, ← sub_eq_add_neg] at h1 h14 h15
    have h16 := eq_zero_of_half_turns hxleft.2 (pos_of_mul_pos_right h13 hr₁.le) hψ₀ hψ₁ h14 h15 h1
    exact Fin.forall_fin_two.2 ⟨⟨h6, h16.1⟩, h7, h16.2⟩

end KnotContact.Thin

end
