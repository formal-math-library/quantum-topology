/-
Long chords in buildings with two positive chords between a thin knot and the origin.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.FlatProducts
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ProductTrails

/-!
# Buildings with a long chord

A building of discs of the model with a chord from the origin to a thin knot on top, and one back to
the origin at its last end, may have one long chord and no others besides.  Then the boundary turns
by at most a slice on the way to the long chord, and not at all after it.

## Main result

* `KnotContact.Thin.IsTame.eventually_long_trail`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder)
open LinkCoordinates

/-- The length of a chord is the distance of its ends. -/
theorem LinkChord.length_eq {K : SpaceKnot} {p : Space} (c : LinkChord K p) :
    c.length = ‖c.finish.1 - c.start.1‖ := by
  rw [LinkChord.finish, reebFlow, add_sub_cancel_left, norm_smul,
    show ‖c.start.2‖ = 1 from (Chord.ofLinkChord c).norm_start, mul_one,
    Real.norm_of_nonneg c.length_pos.le]

/-- The coordinates of the left end of a cylinder over a chord, on the knot. -/
theorem LinkCoordinates.torusPoint_endFraming {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}
    {F : LinkChord K p → S.FramedChord} (hF : ∀ c, (F c).IsOver (c.cylinder false))
    {x : LinkChord K p × Bool} (hx : (bif x.2 then x.1.start else x.1.finish) ∈ unitConormal K)
    (a : Fin 3 → ℤ) :
    torusPoint K S.normal (((endFraming F x).left + turns a) 0)
      (((endFraming F x).left + turns a) 1) = bif x.2 then x.1.start else x.1.finish := by
  rw [← (isOver_endFraming hF x).curve_ends.1] at hx ⊢
  obtain ⟨s, hs, -⟩ := hx
  exact (endFraming F x).torusPoint_left (fun h => S.ne s (hs.trans h)) a

namespace Thin

variable {n m : ℕ}

/-- **A building over a chord at a narrow slice** with a long letter is this chord alone. -/
private theorem IsTame.eventually_eq_letter (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → (∀ s, ‖K 0 s‖ ≤ 3) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ x L g, IsModelTrail n Θ F x L g → (∀ q ∈ L, q.2.1.IsPure ∧ q.2.2 = false) →
      (∃ q ∈ L, 1 ≤ q.2.1.length) → Real.cos (2 * m * (n * (F x.1).left 0)) < 0 →
      L = [(0, x)] ∧ g = 0 := by
  filter_upwards [IsTame.eventually_isTurned_trail (n := n) hm C,
    IsTame.eventually_eq_top (n := n) hm C (k₀ := fun a => Real.smoothTransition (5 - a))
      (by fun_prop) (fun a => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
      fun a ha => Real.smoothTransition.one_of_one_le (by linarith)]
    with ε hpure htop ρ r z h K i₀ hK hnd hK3 S Θ hΘ hΘ' F hF x L g hL
  obtain ⟨ψ, -, hpure⟩ := hpure h K i₀ hK hnd hK3 S Θ hΘ hΘ' F hF
  obtain ⟨φ, hφ, -⟩ := exists_periods_prod S.isSeifertNormal hΘ hΘ'
  unfold IsModelTrail at hL
  induction hL with
  | letter x => exact fun _ _ _ => ⟨rfl, rfl⟩
  | @disc x k e A l g mem trail ih =>
    rintro h2 ⟨q, hq, hq'⟩ hn
    have h3 (i : Fin k) (q) (hq : q ∈ l i) : q.2.1.IsPure ∧ q.2.2 = false :=
      h2 (Prod.map _ id q)
        (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, List.mem_map_of_mem hq⟩)
    have h4 (i : Fin k) := hpure _ _ _ (trail i) (h3 i)
    obtain ⟨h5, h6⟩ := (hpure _ _ _ (.disc mem trail) h2).1
    obtain ⟨_, h7, h8⟩ := List.mem_flatten.1 hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h7
    obtain ⟨q, hqi, rfl⟩ := List.mem_map.1 h8
    have h9 : 1 ≤ (e i).1.length := by_contra fun h9 => ((h4 i).2.1.of_not_long h9).1 q hqi hq'
    obtain ⟨x, _⟩ := x
    obtain rfl : _ = false := h6
    obtain ⟨e, rfl⟩ : ∃ e' : Fin k → LinkChord K 0, e = fun i => (e' i, false) :=
      ⟨fun i => (e i).1, funext fun i => Prod.ext rfl (h4 i).1.2⟩
    obtain ⟨y, u, hu, hA⟩ := isDiscClass_of_isPure hF (A := A) (J := modelStructure) mem h5
      fun i => (h4 i).1.1
    obtain ⟨rfl, h10⟩ := htop h K 0 i₀ hK S Θ hΘ hΘ' (fun c => F (c.toReebChord.toLinkChord 0))
      (fun c => hF _) _ _ _ _ _ _ hu hA hn (.inr ⟨i, h9⟩)
    obtain rfl : e = fun _ => x := funext fun i => LinkChord.ext
      (congrArg Chord.start (h10 i)) (congrArg Chord.length (h10 i))
    obtain ⟨h11, h12⟩ := ih 0 (h3 0) ⟨q, Subsingleton.elim i 0 ▸ hqi, hq'⟩ hn
    have h13 (j : Fin 2) : arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ))
        (fun x => (endFraming F x).left) (fun x => (endFraming F x).right) (x, false)
        (fun _ : Fin 1 => (x, false)) A j = 0 := by
      have h14 := LinkCoordinates.IsLinkClass.eq_zero isCylindrical_modelStructure mem j
      have h15 : φ (A j 0, A j 1) = 0 := by rw [h14.1, h14.2]; exact map_zero φ
      rw [arcChange, hφ, h15, add_zero]
      fin_cases j <;> exact sub_self _
    simp [h11, h12, h13, show Finset.Iio (0 : Fin 1) = ∅ from rfl]

/-- Of two slices at most half a step apart a wave is higher at the wide one. -/
private theorem IsWave.add_le_of_wide {f : ℝ → ℝ} (hf : IsWave m f) (hm : 0 < m)
    (hd : Differentiable ℝ f) {C : ℝ} (hC : 0 < C)
    (hf' : ∀ θ, |Real.sin (2 * m * θ)| ≤ C * |deriv f θ|) {a b : ℝ}
    (ha : Real.sin (2 * m * a) = 0) (hb : Real.sin (2 * m * b) = 0)
    (hb' : ¬ Real.cos (2 * m * b) < 0) (hab : |b - a| ≤ Real.pi / (2 * m)) :
    f a + (1 - Real.cos (2 * m * a)) / (2 * m * C) ≤ f b := by
  have h1 {a : ℝ} (ha : Real.sin (2 * m * a) = 0) :
      Real.cos (2 * m * a) = 1 ∨ Real.cos (2 * m * a) = -1 := by
    have := Real.sin_sq_add_cos_sq (2 * m * a)
    rw [ha] at this
    exact sq_eq_one_iff.1 (by linarith)
  obtain h2 | h2 := eq_zero_or_cos_iff hm ha hb hab
    (by rw [← Real.Angle.coe_add, add_sub_cancel])
  · obtain rfl := sub_eq_zero.1 h2
    rw [(h1 hb).resolve_right fun h => by norm_num [h] at hb']
    simp
  · have h3 : Real.cos (2 * m * a) < 0 := by_contra fun h3 => hb' (h2.2 h3)
    convert hf.add_le hm hd hC hf' ha h3 hab using 2
    · rw [mul_sub, Real.cos_sub, ha, (h1 ha).resolve_left fun h => by norm_num [h] at h3,
        (h1 hb).resolve_right fun h => by norm_num [h] at hb']
      norm_num
    · ring

/-- A chord through the axis is as long as its ends are far from the origin. -/
theorem norm_point_add_norm_point_le {r z : Fin n → ℝ → ℝ} {ε D : ℝ} (hε : 0 < ε) {i : Fin n}
    (hr : ∀ θ, 0 < r i θ) (hz : ∀ θ, |z i θ| ≤ D) {S T S' T' : ℝ}
    (hST : (T : Real.Angle) = S + Real.pi) :
    ‖point r z ε i S'‖ + ‖point r z ε i T'‖ + ε * (r i S - r i S' + (r i T - r i T')) ≤
      ‖point r z ε i T - point r z ε i S‖ + (ε * D) ^ 2 := by
  have h1 (t : ℝ) : ‖point r z ε i t‖ ≤ 1 + ε * r i t + (ε * D) ^ 2 / 2 := by
    have h2 := norm_cyl_sq (1 + ε * r i t, ε * z i t) t
    have h3 := mul_pos hε (hr t)
    have h4 : (ε * z i t) ^ 2 ≤ (ε * D) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos hε]
      have := hz t
      gcongr
    refine (abs_le_of_sq_le_sq' (h2.trans_le ?_) (by positivity)).2
    nlinarith [mul_nonneg h3.le (sq_nonneg (ε * D)), sq_nonneg ((ε * D) ^ 2)]
  have h2 : point r z ε i T - point r z ε i S =
      cyl (-(2 + ε * r i T + ε * r i S), ε * z i T - ε * z i S) S := by
    have h3 : Real.cos T = -Real.cos S := by
      rw [← Real.Angle.cos_coe, hST, Real.Angle.cos_add_pi, Real.Angle.cos_coe]
    have h4 : Real.sin T = -Real.sin S := by
      rw [← Real.Angle.sin_coe, hST, Real.Angle.sin_add_pi, Real.Angle.sin_coe]
    ext k
    fin_cases k <;> simp [point, cyl, h3, h4] <;> ring
  have h3 := abs_fst_le_norm_cyl (-(2 + ε * r i T + ε * r i S), ε * z i T - ε * z i S) S
  rw [← h2, abs_neg] at h3
  linarith [h1 S', h1 T', le_abs_self (2 + ε * r i T + ε * r i S)]

/-- **Buildings with a long chord and one back to the origin** at a narrow slice. -/
theorem IsTame.eventually_long_trail (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsTame m C ρ r z →
      (∀ i, IsWave m (r i)) → (∀ i θ, |Real.sin (2 * m * θ)| ≤ C * |deriv (r i) θ|) →
      (∀ i t, ⟪point r z ε i t, deriv (point r z ε i) t⟫ = 0 → Real.sin (2 * m * t) = 0) →
      ∀ (K : SpaceKnot) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      HasMorseLinkChords K 0 → (∀ s, ‖K 0 s‖ < 2) →
      ∀ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : LinkChord K 0 → S.FramedChord, (∀ c, (F c).IsOver (c.cylinder false)) →
      ∀ (c b u : LinkChord K 0) x y g, c.IsToKnot → b.IsPure → 1 ≤ b.length → u.IsFromKnot →
      (∀ s, K 0 s = u.start.1 → Real.cos (2 * m * (n * s)) < 0) →
      IsModelTrail n Θ F (c, false) [(x, (b, false)), (y, (u, true))] g →
      |x.1| ≤ Real.pi / m ∧ |x.2| < 3 ∧ y.1 = x.1 ∧ |y.2 - x.2| < 2 := by
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) := by fun_prop
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have h1 (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  obtain ⟨B, hB⟩ := IsSteep.eventually_mixed_turns (n := n) hm C hk hk₀ h1
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * (C ^ 2 * (2 * m * C)) < 1 :=
    ((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds).eventually_lt_const one_pos
  filter_upwards [self_mem_nhdsWithin, hsmall, hB, IsTame.eventually_product_trail (n := n) hm C,
    IsTame.eventually_isTurned_trail (n := n) hm C, IsTame.eventually_eq_letter (n := n) hm C,
    IsSteep.eventually_flat_turns (n := n) hm C hk hk₀ h1,
    IsSteep.eventually_ends (n := n) hm C one_pos]
    with ε (hε : 0 < ε) hεC hslice htrail hpure' hletter hflat hends ρ r z h hwave hsteep hcrit K i₀
      hK hnd hK2 S Θ hΘ hΘ' F hF c b u x y g hc hb hb' hu hu' hL
  have hK3 (s) : ‖K 0 s‖ ≤ 3 := (hK2 s).le.trans (by norm_num)
  have hR : ∀ x ∈ conormalCone K ∪ fibreCone 0, ‖x.1‖ ≤ 3 := by
    rintro x (⟨-, s, hs, -⟩ | hx)
    · exact hs ▸ hK3 s
    · rw [hx.1, norm_zero]
      norm_num
  obtain ⟨ψ, -, hpure'⟩ := hpure' h K i₀ hK hnd hK3 S Θ hΘ hΘ' F hF
  obtain ⟨v, L₀, L₁, d, hv, hL₁, hL', h2, h3, h4, -⟩ := htrail h hwave hsteep hcrit K i₀ hK hnd
    hK3 S Θ hΘ hΘ' F hF c _ g hc hL (by simpa [hb, hu] using hu') (by simp [hb])
  obtain rfl : L₀ = [] := by
    obtain _ | ⟨q, L₀⟩ := L₀
    · rfl
    · obtain ⟨rfl, -⟩ := List.cons_eq_cons.1 hL'
      exact absurd (h2 _ (List.mem_cons_self ..)).1 hb'.not_gt
  replace h4 := h4 rfl
  obtain ⟨l, e, A, M, g', ⟨p, w, hw, hA⟩, hpure, hlast, hlast', hM, rfl⟩ := hL₁
  rw [List.nil_append, List.ofFn_succ', List.concat_eq_append, List.flatten_append,
    List.flatten_singleton, List.map_append, hM] at hL'
  obtain ⟨h5, h6⟩ :=
    List.append_inj' (s₁ := [(x, (b, false))]) (t₁ := [(y, (u, true))]) hL' (by simp)
  have hq (i : Fin l) (q) (hq : q ∈ M i.castSucc) : q.2 = (b, false) := by
    have h7 := h5 ▸ List.mem_map_of_mem (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩,
      List.mem_map_of_mem hq⟩)
    exact congrArg Prod.snd (List.mem_singleton.1 h7)
  have he : (u, true) = e (Fin.last l) := congrArg Prod.snd (List.singleton_inj.1 h6)
  have hvl : v.length = ‖v.finish.1‖ := by rw [v.length_eq, hv.1.1, sub_zero]
  have hul : u.length = ‖u.start.1‖ := by rw [u.length_eq, hu.2.1, zero_sub, norm_neg]
  -- the disc of the model has one long chord
  have hpure' (i : Fin l) := hpure' _ _ _ (hpure i).2.2 fun q hq' => by
    rw [hq i q hq']
    exact ⟨hb, rfl⟩
  have hlong (i : Fin l) : 1 ≤ (e i.castSucc).1.length := by
    by_contra h7
    obtain ⟨q, hq'⟩ := List.exists_mem_of_ne_nil _ ((hpure' i).2.2 (not_le.1 h7))
    exact ((hpure' i).2.1.of_not_long h7).1 q hq' (by rwa [hq i q hq'])
  have hover (i : Fin l) : (F (e i.castSucc).1).IsOver
    (stripCylinder (.ofReebChord ((e i.castSucc).1.toReebChord (hpure i).1), false)) := hF _
  have hends (i : Fin l) := hends h.toIsSteep K 0 i₀ hK S Θ hΘ' _ _ (hover i)
  have hact : ∑ i : Fin l, (e i.castSucc).1.length ≤ v.length + u.length := by
    have h7 := hw.sum_action_le isCylindrical_modelStructure (fun y hy hy' =>
      modelStructure_apply hy hy'.le) hR hnd
    simp only [Fin.sum_univ_castSucc, ← he, LinkChord.action, (hpure _).2.1, cond_true,
      cond_false] at h7
    linarith
  have hl : l = 1 := by
    have h8 : l ≠ 0 := by
      rintro rfl
      simp at h5
    have h9 (i : Fin l) : 2 ≤ (e i.castSucc).1.length := by
      obtain ⟨-, -, ⟨h9, -⟩ | ⟨h9, -⟩⟩ := hends i
      exacts [absurd (hlong i) h9.not_ge, h9.1]
    have h10 := Finset.card_nsmul_le_sum Finset.univ _ _ fun i _ => h9 i
    obtain ⟨a, ha, -⟩ := hv.2
    obtain ⟨a', ha', -⟩ := hu.1
    have h11 := hK2 a
    have h12 := hK2 a'
    rw [ha, ← hvl] at h11
    rw [ha', ← hul] at h12
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h10
    have h13 : (l : ℝ) < 2 := by linarith
    have h14 : l < 2 := by exact_mod_cast h13
    omega
  subst hl
  set s : Fin 2 → Fin 3 → ℝ :=
    Fin.cons (F v).left fun i : Fin 1 => (endFraming F (e i.castSucc)).right
  set t : Fin 2 → Fin 3 → ℝ := fun j => (endFraming F (e j)).left + turns (A j.castSucc)
  obtain ⟨h7, h8⟩ := hflat h.toIsSteep hcrit K i₀ hK S Θ hΘ hΘ' 1 p w v (fun i => (e i).1)
    (fun i => (e i).2) hw hv (fun i => ⟨(hpure i).1, (hpure i).2.1⟩) hlast' hlast (F v)
    (fun i => endFraming F (e i)) A (hF v) (fun i => isOver_endFraming hF (e i)) hA s t rfl rfl
    ⟨0, hlong 0⟩
  obtain ⟨_, _, _, _, -, -, hsin, -⟩ := hslice h.toIsSteep hcrit K i₀ hK S Θ hΘ hΘ' 1 p w v
    (fun i => (e i).1) (fun i => (e i).2) hw hv (fun i => ⟨(hpure i).1, (hpure i).2.1⟩)
    (by rwa [if_pos hlast']) (F v) (fun i => endFraming F (e i)) A (hF v)
    (fun i => isOver_endFraming hF (e i)) hA s t rfl rfl
  have harc (j : Fin 2) : arcChange (fun v => ((n * v 0, Θ v) : ℝ × ℝ))
      (fun x => (endFraming F x).left) (fun x => (endFraming F x).right) (v, false) e A j.castSucc =
        (n * (t j 0 - s j 0), Θ (t j) - Θ (s j)) := by
    rw [arcChange, Fin.snoc_castSucc]
    refine Prod.ext ?_ ?_
    · induction j using Fin.cases with
      | zero => exact (mul_sub _ _ _).symm
      | succ j => exact (mul_sub _ _ _).symm
    · induction j using Fin.cases with
      | zero => rfl
      | succ j => rfl
  have hturn (j : Fin 2) : |n * t j 0 - n * s j 0| ≤ Real.pi / (2 * m) := by
    simpa only [Finset.Icc_self, Finset.sum_singleton, mul_sub] using h7 j j
  -- the places of the ends
  have hpoint {x : LinkChord K 0 × Bool}
      (hx : (bif x.2 then x.1.start else x.1.finish) ∈ unitConormal K) (a : Fin 3 → ℤ) :
      point r z ε i₀ (n * ((endFraming F x).left + turns a) 0) =
        (bif x.2 then x.1.start else x.1.finish).1 :=
    (hK _).symm.trans (congrArg Prod.fst (torusPoint_endFraming hF hx a))
  have hS0 : point r z ε i₀ (n * s 0 0) = v.finish.1 := by
    have h9 := hpoint (x := (v, false)) hv.2 0
    rwa [turns_zero, add_zero] at h9
  obtain ⟨c', hc'⟩ : ∃ c', e 0 = (c', false) := ⟨_, Prod.ext rfl (hpure 0).2.1⟩
  have hc₀ : c'.IsPure := by
    have h9 := (hpure 0).1
    rwa [show e (Fin.castSucc 0) = _ from hc'] at h9
  have hT0 : point r z ε i₀ (n * t 0 0) = c'.finish.1 := by
    change point r z ε i₀ (n * ((endFraming F (e 0)).left + _) 0) = _
    rw [hc']
    exact hpoint (x := (c', false)) hc₀.2 _
  have hT1 : point r z ε i₀ (n * t 1 0) = u.start.1 := by
    change point r z ε i₀ (n * ((endFraming F (e (Fin.last 1))).left + _) 0) = _
    rw [← he]
    exact hpoint (x := (u, true)) hu.1 _
  have hS1 : point r z ε i₀ (n * s 1 0) = c'.start.1 := by
    have h9 := (torusPoint_ends (hover 0)).1
    rw [← hK]
    change K 0 ((endFraming F (e 0)).right 0) = _
    simp only [show e (Fin.castSucc 0) = _ from hc'] at h9
    rw [hc']
    exact congrArg Prod.fst h9
  obtain ⟨k, hk'⟩ : ∃ k : ℤ, n * t 0 0 = n * s 1 0 + Real.pi + k * (2 * Real.pi) := by
    obtain ⟨k, ⟨q, hq⟩, ⟨h9, -⟩ | ⟨-, ⟨q', hq'⟩, -⟩⟩ := hends 0
    · exact absurd (hlong 0) h9.not_ge
    · refine ⟨q' - q + n * A 0 0, ?_⟩
      change n * ((endFraming F (e 0)).left 0 + 2 * Real.pi * A 0 0) =
        n * (endFraming F (e 0)).right 0 + Real.pi + _
      rw [show e (Fin.castSucc 0) = _ from hc'] at hq hq'
      rw [hc', show endFraming F (c', false) = F c' from rfl]
      push_cast
      linear_combination hq' - hq
  have hcos : Real.cos (2 * m * (n * t 0 0)) = Real.cos (2 * m * (n * s 1 0)) := by
    rw [hk', show 2 * m * (n * s 1 0 + Real.pi + k * (2 * Real.pi)) =
      2 * m * (n * s 1 0) + (m + 2 * m * k : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hn : Real.cos (2 * m * (n * t 0 0)) < 0 := by
    by_contra hn
    have hd := (h.contDiff_r i₀).differentiable (by simp)
    have hC : 0 < C := (h.pos i₀ 0).trans_le ((le_abs_self _).trans (h.abs_le i₀ 0).1)
    have h9 := (hwave i₀).add_le_of_wide hm hd hC (hsteep i₀) (hsin 0).1 (hsin 0).2 hn (hturn 0)
    have h10 := (hwave i₀).add_le_of_wide hm hd hC (hsteep i₀) (hsin 1).2 (hsin 1).1 (hcos ▸ hn)
      (by rw [abs_sub_comm]; exact hturn 1)
    have h11 := hu' (t 1 0) ((hK _).trans hT1)
    have h12 := norm_point_add_norm_point_le hε (h.pos i₀) (fun θ => (h.abs_le i₀ θ).2)
      (S := n * s 1 0) (T := n * t 0 0) (S' := n * t 1 0) (T' := n * s 0 0)
      (Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, by rw [hk']; ring⟩)
    rw [hT0, hT1, hS0, hS1, ← hvl, ← hul, ← LinkChord.length_eq] at h12
    have h13 : c'.length ≤ v.length + u.length := by
      rwa [Fin.sum_univ_one, show e (Fin.castSucc 0) = _ from hc'] at hact
    have h14 : (1 : ℝ) / (2 * m * C) < r i₀ (n * s 1 0) - r i₀ (n * t 1 0) +
        (r i₀ (n * t 0 0) - r i₀ (n * s 0 0)) := by
      have h15 : 0 ≤ (1 - Real.cos (2 * m * (n * s 0 0))) / (2 * m * C) :=
        div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (by positivity)
      have h16 : 1 / (2 * m * C) < (1 - Real.cos (2 * m * (n * t 1 0))) / (2 * m * C) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      linarith
    have h15 : 1 / (2 * m * C) < ε * C ^ 2 := lt_of_mul_lt_mul_left (by nlinarith) hε.le
    rw [div_lt_iff₀ (by positivity)] at h15
    linarith
  obtain ⟨h9, h10⟩ := hletter h K i₀ hK hnd hK3 S Θ hΘ hΘ' F hF (e 0) (M 0) (g' 0) (hpure 0).2.2
    (fun q hq' => by
      rw [hq 0 q hq']
      exact ⟨hb, rfl⟩)
    (by
      obtain ⟨q, hq'⟩ := List.exists_mem_of_ne_nil (M 0) fun h9 => by simp [h9] at h5
      exact ⟨q, hq', by rwa [hq 0 q hq']⟩) (by
      have h9 : n * t 0 0 = n * ((endFraming F (e 0)).left 0 + 2 * Real.pi * A 0 0) := rfl
      rw [h9, hc', show 2 * m * (n * ((endFraming F (c', false)).left 0 + 2 * Real.pi * A 0 0)) =
        2 * m * (n * (F c').left 0) + (2 * m * n * A 0 0 : ℤ) * (2 * Real.pi) by
          rw [show endFraming F (c', false) = F c' from rfl]
          push_cast
          ring, Real.cos_add_int_mul_two_pi] at hn
      rwa [hc'])
  have hx : x = d + (n * (t 0 0 - s 0 0), Θ (t 0) - Θ (s 0)) := by
    have h11 := congrArg Prod.fst (List.singleton_inj.1 (h5.trans (by
      simp only [List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil]
      rw [show M (Fin.castSucc 0) = [(0, e 0)] from h9]
      rfl)))
    rw [← harc 0]
    refine h11.trans ?_
    change d + (∑ j ∈ {0}, _ + ∑ j ∈ ∅, _ + 0) = _
    rw [Finset.sum_singleton, Finset.sum_empty, add_zero, add_zero]
    rfl
  have hy : y = x + (n * (t 1 0 - s 1 0), Θ (t 1) - Θ (s 1)) := by
    have h11 := congrArg Prod.fst (List.singleton_inj.1 h6)
    rw [hx, ← harc 0, ← harc 1]
    refine h11.trans ?_
    change d + (∑ j ∈ {0, 1}, _ + ∑ j ∈ {0}, g' j + 0) = _
    rw [Finset.sum_pair (by decide), Finset.sum_singleton, h10, add_zero, add_zero]
    exact (add_assoc _ _ _).symm
  have h11 : n * t 1 0 - n * s 1 0 = 0 :=
    (eq_zero_or_cos_iff hm (hsin 1).1 (hsin 1).2 (hturn 1)
      (by rw [← Real.Angle.coe_add, add_sub_cancel])).resolve_right fun h11 =>
        h11.1 (hu' (t 1 0) ((hK _).trans hT1)) (hcos ▸ hn)
  have h12 := abs_le.1 (hturn 0)
  have h13 := abs_le.1 h3
  have h14 := abs_lt.1 (h8 rfl 0)
  have h15 := abs_lt.1 h4
  have h16 : Real.pi / m = 2 * (Real.pi / (2 * m)) := by field_simp
  have hpi := Real.pi_lt_four
  subst hx hy
  simp only [Prod.fst_add, Prod.snd_add, mul_sub, h11, add_zero, add_sub_cancel_left, true_and]
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
    (h8 rfl 1).trans (by linarith)⟩

end Thin

end KnotContact

end
