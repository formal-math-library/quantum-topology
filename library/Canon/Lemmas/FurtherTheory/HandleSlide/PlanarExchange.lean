/-
An isotopy of the plane that exchanges two families of rectangles.
-/
import Canon.FurtherTheory.HandleSlide
import Canon.Lemmas.FurtherTheory.HandleSlide.LineMove

/-!
# Exchanging two rectangles in the square

Two rectangles stand side by side in the square `[-1, 1]²`.  An isotopy of the plane which fixes all
points outside of the open square moves the left one forwards, past the other and back, so that they
change places.  It depends continuously on the rectangles, and it translates their middle parts in
the second coordinate.

## Main results

* `FurtherTheory.HandleSlide.exists_planarExchange`: the isotopy.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace FurtherTheory.HandleSlide

variable {Z : Type*} [TopologicalSpace Z]

/-- **A motion of the plane along its first coordinate** which fixes all points outside of the open
square and carries `α` to `β` along segments, at the levels where `η` is one. -/
theorem exists_shear {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) (α β : C((Z × ℝ) × ℝ, ℝ))
    (hα : ∀ t, StrictMonoOn (fun x => α (t, x)) (Icc (-ℓ) ℓ))
    (hβ : ∀ t, StrictMonoOn (fun x => β (t, x)) (Icc (-ℓ) ℓ))
    (hαl : ∀ t, -1 < α (t, -ℓ)) (hαr : ∀ t, α (t, ℓ) < 1) (hβl : ∀ t, -1 < β (t, -ℓ))
    (hβr : ∀ t, β (t, ℓ) < 1) (η : C(Z × ℝ, I)) (hη : ∀ z y, 1 ≤ |y| → η (z, y) = 0) :
    ∃ H : C(I × Z × ℝ × ℝ, ℝ × ℝ), (∀ u z, Bijective fun p => H (u, z, p)) ∧
      (∀ z p, H (0, z, p) = p) ∧ (∀ u z p, 1 ≤ max |p.1| |p.2| → H (u, z, p) = p) ∧
      ∀ u z y, η (z, y) = 1 → ∀ x ∈ Icc (-ℓ) ℓ, H (u, z, α ((z, y), x), y) =
        (α ((z, y), x) + u * (β ((z, y), x) - α ((z, y), x)), y) := by
  obtain ⟨f, hf, hf1, hf0, hfα⟩ := exists_lineMove h0 h1 α β hα hβ hαl hαr hβl hβr
  refine ⟨⟨fun q => (f (q.1 * η (q.2.1, q.2.2.2), (q.2.1, q.2.2.2), q.2.2.1), q.2.2.2),
    by fun_prop⟩, fun u z => ⟨fun p q h => ?_, fun p => ?_⟩, fun z p => ?_, fun u z p hp => ?_,
    fun u z y hy x hx => ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.mk_inj.1 h
    rw [e2] at e1
    exact Prod.ext ((hf _ _).injective e1) e2
  · obtain ⟨x, hx⟩ := (hf (u * η (z, p.2)) (z, p.2)).surjective p.1
    exact ⟨(x, p.2), Prod.ext hx rfl⟩
  · exact Prod.ext (by simp [hf0]) rfl
  · refine Prod.ext ?_ rfl
    rcases le_max_iff.1 hp with h | h
    · exact hf1 _ _ _ h
    · simp [hη z _ h, hf0]
  · refine Prod.ext ?_ rfl
    simp [hy, hfα u (z, y) x hx]

/-- The share of the interval from `p` to `q` that lies left of `x`. -/
def share (p q x : ℝ) : I :=
  projIcc 0 1 zero_le_one ((x - p) / (q - p))

theorem share_of_le {p q x : ℝ} (h : p < q) (hx : x ≤ p) : share p q x = 0 :=
  projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem share_of_ge {p q x : ℝ} (h : p < q) (hx : q ≤ x) : share p q x = 1 :=
  projIcc_of_right_le _ ((one_le_div (by linarith)).2 (by linarith))

theorem continuous_share {X : Type*} [TopologicalSpace X] {p q x : X → ℝ} (hp : Continuous p)
    (hq : Continuous q) (hx : Continuous x) (h : ∀ a, p a < q a) :
    Continuous fun a => share (p a) (q a) (x a) :=
  continuous_projIcc.comp ((hx.sub hp).div (hq.sub hp) fun a => (sub_pos.2 (h a)).ne')

/-- A function that is one on `[l, r]` and vanishes outside of `(-1, 1)`. -/
def fade (l r x : ℝ) : I :=
  share (-1) l x * share (-1) (-r) (-x)

theorem fade_eq_one {l r x : ℝ} (hl : -1 < l) (hr : r < 1) (h : x ∈ Icc l r) : fade l r x = 1 := by
  rw [fade, share_of_ge hl h.1, share_of_ge (by linarith) (neg_le_neg h.2), one_mul]

theorem fade_eq_zero {l r x : ℝ} (hl : -1 < l) (hr : r < 1) (h : 1 ≤ |x|) : fade l r x = 0 := by
  rcases le_abs.1 h with h | h
  · rw [fade, share_of_le (x := -x) (by linarith) (neg_le_neg h), mul_zero]
  · rw [fade, share_of_le hl (by linarith), zero_mul]

theorem continuous_fade {X : Type*} [TopologicalSpace X] {l r x : X → ℝ} (hl : Continuous l)
    (hr : Continuous r) (hx : Continuous x) (h : ∀ a, -1 < l a) (h' : ∀ a, r a < 1) :
    Continuous fun a => fade (l a) (r a) (x a) :=
  (continuous_share continuous_const hl hx h).mul
    (continuous_share continuous_const hr.neg hx.neg fun a => neg_lt_neg (h' a))

/-- The second coordinate squeezed outside of `[-1/6, 1/6]`, so that `[-1/2, 1/2]` becomes
`[-5/24, 5/24]`. -/
def squeezed (y : ℝ) : ℝ :=
  7 / 8 * max (-1 / 6) (min (1 / 6) y) + y / 8

theorem strictMono_squeezed : StrictMono squeezed := fun x y h => by
  have := max_le_max (le_refl (-1 / 6 : ℝ)) (min_le_min (le_refl (1 / 6 : ℝ)) h.le)
  unfold squeezed
  linarith

theorem squeezed_of_abs_le {y : ℝ} (h : |y| ≤ 1 / 6) : squeezed y = y := by
  obtain ⟨h0, h1⟩ := abs_le.1 h
  rw [squeezed, min_eq_right h1, max_eq_right (by linarith)]
  ring

theorem squeezed_half : squeezed (1 / 2) = 5 / 24 := by norm_num [squeezed]

theorem squeezed_neg_half : squeezed (-(1 / 2)) = -(5 / 24) := by norm_num [squeezed]

theorem squeezed_mem {y : ℝ} (h : y ∈ Icc (-(1 / 2)) (1 / 2)) :
    squeezed y ∈ Icc (-(5 / 24)) (5 / 24) :=
  ⟨squeezed_neg_half ▸ strictMono_squeezed.monotone h.1,
    squeezed_half ▸ strictMono_squeezed.monotone h.2⟩

/-- The time in a part of the motion, as a point of the unit interval. -/
def partTimeI (k : ℕ) (τ : I) : I :=
  ⟨partTime k τ, le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

@[fun_prop]
theorem continuous_partTimeI (k : ℕ) : Continuous (partTimeI k) := by
  unfold partTimeI partTime; fun_prop

theorem partTimeI_zero (k : ℕ) : partTimeI k 0 = 0 :=
  Subtype.ext (by simp [partTimeI, partTime])

theorem partTimeI_one {k : ℕ} (h : k ≤ 2) : partTimeI k 1 = 1 := by
  have : (k : ℝ) ≤ 2 := by exact_mod_cast h
  refine Subtype.ext ?_
  show max 0 (min 1 (3 * (1 : ℝ) - k)) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- A part of the motion begins when the part before has ended. -/
theorem partTimeI_succ (k : ℕ) (τ : I) : partTimeI k τ = 1 ∨ partTimeI (k + 1) τ = 0 := by
  rcases le_total (k + 1 : ℝ) (3 * τ) with h | h
  · refine Or.inl (Subtype.ext ?_)
    show max 0 (min 1 (3 * (τ : ℝ) - k)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · refine Or.inr (Subtype.ext ?_)
    show max 0 (min 1 (3 * (τ : ℝ) - (k + 1 : ℕ))) = 0
    push_cast
    exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- **Two rectangles change places** in the square.  At the height `z` the left one has the first
coordinates `a (z, x)` and the right one `c (z, x)`; they become `b (z, x)` and `d (z, x)`.  The
left one passes at smaller second coordinates. -/
theorem exists_planarExchange {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ < 1) (a b c d : C(Z × ℝ, ℝ))
    (ha : ∀ z, StrictMonoOn (fun x => a (z, x)) (Icc (-ℓ) ℓ))
    (hb : ∀ z, StrictMonoOn (fun x => b (z, x)) (Icc (-ℓ) ℓ))
    (hc : ∀ z, StrictMonoOn (fun x => c (z, x)) (Icc (-ℓ) ℓ))
    (hd : ∀ z, StrictMonoOn (fun x => d (z, x)) (Icc (-ℓ) ℓ))
    (hal : ∀ z, -1 < a (z, -ℓ)) (hac : ∀ z, a (z, ℓ) < c (z, -ℓ)) (hcr : ∀ z, c (z, ℓ) < 1)
    (hdl : ∀ z, -1 < d (z, -ℓ)) (hdb : ∀ z, d (z, ℓ) < b (z, -ℓ)) (hbr : ∀ z, b (z, ℓ) < 1) :
    ∃ Φ : C(I × Z × ℝ × ℝ, ℝ × ℝ), (∀ τ z, Bijective fun p => Φ (τ, z, p)) ∧
      (∀ z p, Φ (0, z, p) = p) ∧ (∀ τ z p, 1 ≤ max |p.1| |p.2| → Φ (τ, z, p) = p) ∧
      (∀ τ z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y, |y| ≤ 1 / 6 →
        Φ (τ, z, a (z, x), y) = (a (z, x) + partTime 1 τ * (b (z, x) - a (z, x)),
          y + (partTime 2 τ - partTime 0 τ) / 2) ∧
        Φ (τ, z, c (z, x), y) = (c (z, x) + partTime 1 τ * (d (z, x) - c (z, x)), y)) ∧
      ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y, |y| ≤ 1 / 2 →
        Φ (1, z, a (z, x), y) = (b (z, x), y) ∧ Φ (1, z, c (z, x), y) = (d (z, x), y) := by
  have hle : -ℓ ≤ ℓ := by linarith
  have hl : -ℓ ∈ Icc (-ℓ) ℓ := left_mem_Icc.2 hle
  have hr : ℓ ∈ Icc (-ℓ) ℓ := right_mem_Icc.2 hle
  have ham : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, a (z, x) ∈ Icc (a (z, -ℓ)) (c (z, ℓ)) := fun z x hx =>
    ⟨(ha z).monotoneOn hl hx hx.1, ((ha z).monotoneOn hx hr hx.2).trans
      ((hac z).le.trans ((hc z).monotoneOn hl hr hle))⟩
  have hcm : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, c (z, x) ∈ Icc (a (z, -ℓ)) (c (z, ℓ)) := fun z x hx =>
    ⟨((ha z).monotoneOn hl hr hle).trans ((hac z).le.trans ((hc z).monotoneOn hl hx hx.1)),
      (hc z).monotoneOn hx hr hx.2⟩
  have hdm : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, d (z, x) ∈ Icc (d (z, -ℓ)) (b (z, ℓ)) := fun z x hx =>
    ⟨(hd z).monotoneOn hl hx hx.1, ((hd z).monotoneOn hx hr hx.2).trans
      ((hdb z).le.trans ((hb z).monotoneOn hl hr hle))⟩
  have hbm : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, b (z, x) ∈ Icc (d (z, -ℓ)) (b (z, ℓ)) := fun z x hx =>
    ⟨((hd z).monotoneOn hl hr hle).trans ((hdb z).le.trans ((hb z).monotoneOn hl hx hx.1)),
      (hb z).monotoneOn hx hr hx.2⟩
  let κ : C(Z × ℝ, I) := ⟨fun p => share (a (p.1, ℓ)) (c (p.1, -ℓ)) p.2,
    continuous_share (by fun_prop) (by fun_prop) (by fun_prop) fun p => hac p.1⟩
  let κ' : C(Z × ℝ, I) := ⟨fun p => share (d (p.1, ℓ)) (b (p.1, -ℓ)) p.2,
    continuous_share (by fun_prop) (by fun_prop) (by fun_prop) fun p => hdb p.1⟩
  let ρ : C(ℝ, I) := ⟨fun y => share (-(7 / 24)) (-(5 / 24)) y,
    continuous_share (by fun_prop) (by fun_prop) (by fun_prop) fun _ => by norm_num⟩
  have hκ0 : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, κ (z, a (z, x)) = 0 := fun z x hx =>
    share_of_le (hac z) ((ha z).monotoneOn hx hr hx.2)
  have hκ1 : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, κ (z, c (z, x)) = 1 := fun z x hx =>
    share_of_ge (hac z) ((hc z).monotoneOn hl hx hx.1)
  have hκ'0 : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, κ' (z, d (z, x)) = 0 := fun z x hx =>
    share_of_le (hdb z) ((hd z).monotoneOn hx hr hx.2)
  have hκ'1 : ∀ z, ∀ x ∈ Icc (-ℓ) ℓ, κ' (z, b (z, x)) = 1 := fun z x hx =>
    share_of_ge (hdb z) ((hb z).monotoneOn hl hx hx.1)
  have mix : ∀ (r : I) {u v u' v' : ℝ}, u < v → u' < v' →
      r * u + (1 - r) * u' < r * v + (1 - r) * v' := fun r u v u' v' h h' => by
    rcases r.2.1.lt_or_eq with hr | hr
    · nlinarith [mul_pos hr (sub_pos.2 h), mul_nonneg (sub_nonneg.2 r.2.2) (sub_pos.2 h').le]
    · rw [← hr]; linarith
  have hsq : Continuous squeezed := by unfold squeezed; fun_prop
  -- the left rectangle moves forwards
  obtain ⟨V, hVb, hV0, hV1, hV⟩ := exists_shear (ℓ := 1 / 2) (by norm_num) (by norm_num)
    (⟨fun p => p.2, by fun_prop⟩ : C((Z × ℝ) × ℝ, ℝ))
    ⟨fun p => squeezed p.2 - (1 - κ p.1) / 2, by fun_prop⟩
    (fun _ => strictMono_id.strictMonoOn _)
    (fun t x _ y _ h => by have := strictMono_squeezed h; simp; linarith)
    (fun _ => by simp; norm_num) (fun _ => by simp; norm_num)
    (fun t => by simp only [ContinuousMap.coe_mk, squeezed_neg_half]; linarith [(κ t).2.1])
    (fun t => by simp only [ContinuousMap.coe_mk, squeezed_half]; linarith [(κ t).2.2])
    ⟨fun p => fade (a (p.1, -ℓ)) (c (p.1, ℓ)) p.2, continuous_fade (by fun_prop) (by fun_prop)
      (by fun_prop) (fun p => hal p.1) fun p => hcr p.1⟩
    (fun z x hx => fade_eq_zero (hal z) (hcr z) hx)
  -- the rectangles pass each other
  obtain ⟨H, hHb, hH0, hH1, hH⟩ := exists_shear h0 h1
    (⟨fun p => ρ p.1.2 * c (p.1.1, p.2) + (1 - ρ p.1.2) * a (p.1.1, p.2), by fun_prop⟩ :
      C((Z × ℝ) × ℝ, ℝ))
    ⟨fun p => ρ p.1.2 * d (p.1.1, p.2) + (1 - ρ p.1.2) * b (p.1.1, p.2), by fun_prop⟩
    (fun t x hx y hy h => mix _ (hc t.1 hx hy h) (ha t.1 hx hy h))
    (fun t x hx y hy h => mix _ (hd t.1 hx hy h) (hb t.1 hx hy h))
    (fun t => (by ring : (-1 : ℝ) = _).trans_lt
      (mix (ρ t.2) ((hal t.1).trans_le (hcm t.1 _ hl).1) (hal t.1)))
    (fun t => (mix (ρ t.2) (hcr t.1) ((ham t.1 _ hr).2.trans_lt (hcr t.1))).trans_eq (by ring))
    (fun t => (by ring : (-1 : ℝ) = _).trans_lt
      (mix (ρ t.2) (hdl t.1) ((hdl t.1).trans_le (hbm t.1 _ hl).1)))
    (fun t => (mix (ρ t.2) ((hdm t.1 _ hr).2.trans_lt (hbr t.1)) (hbr t.1)).trans_eq (by ring))
    ⟨fun p => fade (-(17 / 24)) (17 / 24) p.2, continuous_fade (by fun_prop) (by fun_prop)
      (by fun_prop) (fun _ => by norm_num) fun _ => by norm_num⟩
    (fun z x hx => fade_eq_zero (by norm_num) (by norm_num) hx)
  -- the rectangle that has passed moves back
  obtain ⟨W, hWb, hW0, hW1, hW⟩ := exists_shear (ℓ := 1 / 2) (by norm_num) (by norm_num)
    (⟨fun p => squeezed p.2 - κ' p.1 / 2, by fun_prop⟩ : C((Z × ℝ) × ℝ, ℝ))
    ⟨fun p => p.2, by fun_prop⟩
    (fun t x _ y _ h => by have := strictMono_squeezed h; simp; linarith)
    (fun _ => strictMono_id.strictMonoOn _)
    (fun t => by simp only [ContinuousMap.coe_mk, squeezed_neg_half]; linarith [(κ' t).2.2])
    (fun t => by simp only [ContinuousMap.coe_mk, squeezed_half]; linarith [(κ' t).2.1])
    (fun _ => by simp; norm_num) (fun _ => by simp; norm_num)
    ⟨fun p => fade (d (p.1, -ℓ)) (b (p.1, ℓ)) p.2, continuous_fade (by fun_prop) (by fun_prop)
      (by fun_prop) (fun p => hdl p.1) fun p => hbr p.1⟩
    (fun z x hx => fade_eq_zero (hdl z) (hbr z) hx)
  have hVa : ∀ u z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y ∈ Icc (-(1 / 2)) (1 / 2 : ℝ),
      V (u, z, y, a (z, x)) = (y + u * (squeezed y - 1 / 2 - y), a (z, x)) :=
    fun u z x hx y hy => by
      simpa [hκ0 z x hx] using hV u z _ (fade_eq_one (hal z) (hcr z) (ham z x hx)) y hy
  have hVc : ∀ u z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y ∈ Icc (-(1 / 2)) (1 / 2 : ℝ),
      V (u, z, y, c (z, x)) = (y + u * (squeezed y - y), c (z, x)) := fun u z x hx y hy => by
    simpa [hκ1 z x hx] using hV u z _ (fade_eq_one (hal z) (hcr z) (hcm z x hx)) y hy
  have hWb' : ∀ u z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y ∈ Icc (-(1 / 2)) (1 / 2 : ℝ),
      W (u, z, squeezed y - 1 / 2, b (z, x)) =
        (squeezed y - 1 / 2 + u * (y - (squeezed y - 1 / 2)), b (z, x)) := fun u z x hx y hy => by
    simpa [hκ'1 z x hx] using hW u z _ (fade_eq_one (hdl z) (hbr z) (hbm z x hx)) y hy
  have hWd : ∀ u z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y ∈ Icc (-(1 / 2)) (1 / 2 : ℝ),
      W (u, z, squeezed y, d (z, x)) = (squeezed y + u * (y - squeezed y), d (z, x)) :=
    fun u z x hx y hy => by
      simpa [hκ'0 z x hx] using hW u z _ (fade_eq_one (hdl z) (hbr z) (hdm z x hx)) y hy
  have hHa : ∀ u z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y ∈ Icc (-(17 / 24)) (-(7 / 24) : ℝ),
      H (u, z, a (z, x), y) = (a (z, x) + u * (b (z, x) - a (z, x)), y) := fun u z x hx y hy => by
    have e : ρ y = 0 := share_of_le (by norm_num) hy.2
    simpa [e] using hH u z y (fade_eq_one (by norm_num) (by norm_num)
      ⟨hy.1, hy.2.trans (by norm_num)⟩) x hx
  have hHc : ∀ u z, ∀ x ∈ Icc (-ℓ) ℓ, ∀ y ∈ Icc (-(5 / 24)) (5 / 24 : ℝ),
      H (u, z, c (z, x), y) = (c (z, x) + u * (d (z, x) - c (z, x)), y) := fun u z x hx y hy => by
    have e : ρ y = 1 := share_of_ge (by norm_num) hy.1
    simpa [e] using hH u z y (fade_eq_one (by norm_num) (by norm_num)
      ⟨(by norm_num : _ ≤ _).trans hy.1, hy.2.trans (by norm_num)⟩) x hx
  have habs : ∀ {y : ℝ}, |y| ≤ 1 / 2 → y ∈ Icc (-(1 / 2)) (1 / 2 : ℝ) := abs_le.1
  refine ⟨⟨fun q => (W (partTimeI 2 q.1, q.2.1, (H (partTimeI 1 q.1, q.2.1,
    (V (partTimeI 0 q.1, q.2.1, q.2.2.swap)).swap)).swap)).swap, by fun_prop⟩, fun τ z => ?_,
    fun z p => ?_, fun τ z p hp => ?_, fun τ z x hx y hy => ?_, fun z x hx y hy => ⟨?_, ?_⟩⟩
  · exact Prod.swap_bijective.comp ((hWb (partTimeI 2 τ) z).comp (Prod.swap_bijective.comp
      ((hHb (partTimeI 1 τ) z).comp (Prod.swap_bijective.comp
        ((hVb (partTimeI 0 τ) z).comp Prod.swap_bijective)))))
  · simp [partTimeI_zero, hV0, hH0, hW0]
  · have hp' : 1 ≤ max |p.swap.1| |p.swap.2| := hp.trans_eq (max_comm _ _)
    simp [hV1 _ z _ hp', hH1 _ z _ hp, hW1 _ z _ hp']
  · have e := squeezed_of_abs_le hy
    obtain ⟨y0, y1⟩ := abs_le.1 hy
    have hy' : y ∈ Icc (-(1 / 2)) (1 / 2 : ℝ) := ⟨by linarith, by linarith⟩
    have ea := hVa (partTimeI 0 τ) z x hx y hy'
    have ec := hVc (partTimeI 0 τ) z x hx y hy'
    have eb := hWb' (partTimeI 2 τ) z x hx y hy'
    have ed := hWd (partTimeI 2 τ) z x hx y hy'
    rw [e] at ea ec eb ed
    have hp : ∀ k, partTime k τ = (partTimeI k τ : ℝ) := fun _ => rfl
    simp only [hp, ContinuousMap.coe_mk, Prod.swap_prod_mk, ea, ec, sub_self, mul_zero, add_zero]
    rw [hHc (partTimeI 1 τ) z x hx y ⟨by linarith, by linarith⟩]
    have eh : partTimeI 0 τ = 1 →
        H (partTimeI 1 τ, z, a (z, x), y + partTimeI 0 τ * (y - 1 / 2 - y)) =
          (a (z, x) + partTimeI 1 τ * (b (z, x) - a (z, x)), y - 1 / 2) := fun h => by
      rw [h, show y + ((1 : I) : ℝ) * (y - 1 / 2 - y) = y - 1 / 2 by simp; ring]
      exact hHa _ z x hx _ ⟨by linarith, by linarith⟩
    rcases partTimeI_succ 1 τ with h1 | h2
    · have h0 : partTimeI 0 τ = 1 := (partTimeI_succ 0 τ).resolve_right fun h =>
        one_ne_zero (h1.symm.trans h)
      rw [eh h0, h1, h0]
      simp only [Icc.coe_one, one_mul, add_sub_cancel, Prod.swap_prod_mk, eb, ed]
      exact ⟨Prod.ext rfl (by ring), Prod.ext rfl (by ring)⟩
    · rw [h2]
      simp only [hW0, Prod.swap_swap, and_true]
      rcases partTimeI_succ 0 τ with h0 | h1
      · rw [eh h0, h0]
        exact Prod.ext rfl (by simp; ring)
      · rw [h1, hH0]
        exact Prod.ext (by simp) (by simp; ring)
  · have h2 := squeezed_mem (habs hy)
    simp [-one_div, partTimeI_one, hVa 1 z x hx y (habs hy),
      hHa 1 z x hx (squeezed y - 1 / 2) ⟨by linarith [h2.1], by linarith [h2.2]⟩,
      hWb' 1 z x hx y (habs hy)]
  · simp [-one_div, partTimeI_one, hVc 1 z x hx y (habs hy),
      hHc 1 z x hx _ (squeezed_mem (habs hy)), hWd 1 z x hx y (habs hy)]

end FurtherTheory.HandleSlide

end
