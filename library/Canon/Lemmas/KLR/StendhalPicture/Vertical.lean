/-
The crossings and dots of a drawn Stendhal diagram are moved up and down.
-/
import Canon.Lemmas.KLR.StendhalPicture.Isotopy
import Canon.Lemmas.KLR.StendhalPicture.Reading
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isotopies that move points vertically

## Main results

* `KLR.StendhalPicture.WeaklyReads.exists_isotopic`: crossings and dots at the same height are moved
  apart, in any order.
* `KLR.StendhalPicture.Reads.exists_isotopic`: crossings and dots are moved to any given heights in
  the same order.
-/

universe u

open Set Filter
open scoped Topology

namespace KLR.StendhalPicture

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
  {P : StendhalPicture lam ν}

/-! ### Changes of height -/

/-- An increasing continuous function on the interval from `0` to `1` is a change of height. -/
private theorem exists_orderIso {g : unitInterval → ℝ} (hg : StrictMono g) (hc : Continuous g)
    (h0 : g 0 = 0) (h1 : g 1 = 1) :
    ∃ b : unitInterval ≃o unitInterval, ∀ y, (b y : ℝ) = g y := by
  have hg' (y : unitInterval) : g y ∈ unitInterval :=
    ⟨h0 ▸ hg.monotone y.2.1, h1 ▸ hg.monotone y.2.2⟩
  refine ⟨StrictMono.orderIsoOfSurjective (fun y => (⟨g y, hg' y⟩ : unitInterval))
    (fun _ _ h => hg h) fun y => ?_, fun _ => rfl⟩
  exact mem_range_of_exists_le_of_exists_ge (hc.subtype_mk _)
    ⟨0, Subtype.coe_le_coe.1 (h0.trans_le y.2.1)⟩ ⟨1, Subtype.coe_le_coe.1 (y.2.2.trans_eq h1.symm)⟩

private theorem orderIso_zero (b : unitInterval ≃o unitInterval) : b 0 = 0 := b.map_bot

private theorem orderIso_one (b : unitInterval ≃o unitInterval) : b 1 = 1 := b.map_top

/-- A change of height `b` is reached from the identity on straight lines. -/
private theorem exists_orderIso_line (b : unitInterval ≃o unitInterval) (c : unitInterval) :
    ∃ b' : unitInterval ≃o unitInterval, ∀ y, (b' y : ℝ) = (1 - c) * y + c * b y := by
  refine exists_orderIso (fun y z h => ?_) ?_ ?_ ?_
  · have h' : (b y : ℝ) < b z := b.strictMono h
    have h'' : (y : ℝ) < z := h
    rcases c.2.1.eq_or_lt with hc | hc
    · simpa [← hc] using h''
    · have := mul_le_mul_of_nonneg_left h''.le (sub_nonneg.2 c.2.2)
      have := mul_lt_mul_of_pos_left h' hc
      linarith
  · have := b.continuous
    fun_prop
  · simp [orderIso_zero]
  · simp [orderIso_one]

/-- A point between `a` and `b` is moved to another one, and the points outside are kept. -/
private theorem exists_orderIso_bump {a b u v : unitInterval} (hu : u ∈ Ioo a b)
    (hv : v ∈ Ioo a b) :
    ∃ g : unitInterval ≃o unitInterval, g u = v ∧ ∀ y, y ∉ Ioo a b → g y = y := by
  wlog huv : u ≤ v generalizing u v
  · obtain ⟨g, hg, hg'⟩ := this hv hu (le_of_not_ge huv)
    exact ⟨g.symm, by rw [← hg, g.symm_apply_apply], fun y hy => by
      rw [g.symm_apply_eq, hg' y hy]⟩
  have hau : (0 : ℝ) < u - a := sub_pos.2 hu.1
  have hub : (0 : ℝ) < b - u := sub_pos.2 hu.2
  have hav : (0 : ℝ) < v - a := sub_pos.2 hv.1
  have hvb : (0 : ℝ) < b - v := sub_pos.2 hv.2
  have huv' : (u : ℝ) ≤ v := huv
  have hk : 1 ≤ (v - a) / (u - a : ℝ) := (one_le_div hau).2 (by linarith)
  have hk' : (b - v) / (b - u : ℝ) ≤ 1 := (div_le_one hub).2 (by linarith)
  have hout (y : unitInterval) (hy : y ∉ Ioo a b) : max (y : ℝ) (min
      (a + (y - a) * ((v - a) / (u - a))) (b - (b - y) * ((b - v) / (b - u)))) = y := by
    refine max_eq_left ?_
    rcases le_or_gt y a with h | h
    · have h' : (y : ℝ) ≤ a := h
      refine (min_le_left _ _).trans ?_
      nlinarith
    · have h' : (b : ℝ) ≤ y := le_of_not_gt fun h' => hy ⟨h, h'⟩
      refine (min_le_right _ _).trans ?_
      nlinarith
  obtain ⟨g, hg⟩ := exists_orderIso (g := fun y => max (y : ℝ) (min
      (a + (y - a) * ((v - a) / (u - a))) (b - (b - y) * ((b - v) / (b - u))))) (fun y z h => by
        have h' : (y : ℝ) < z := h
        have := mul_lt_mul_of_pos_right (sub_lt_sub_right h' a) (div_pos hav hau)
        have := mul_lt_mul_of_pos_right (sub_lt_sub_left h' b) (div_pos hvb hub)
        exact max_lt_max h' (min_lt_min (by linarith) (by linarith)))
    (by fun_prop) (hout 0 fun h => not_lt_bot h.1) (hout 1 fun h => not_top_lt h.2)
  refine ⟨g, Subtype.ext ?_, fun y hy => Subtype.ext ((hg y).trans (hout y hy))⟩
  simpa [hg, mul_div_cancel₀, hau.ne', hub.ne'] using huv

/-! ### Moving a picture -/

/-- The point `(x, y)` of the strip is moved to the height `f x y`. -/
private theorem exists_homeomorph {f : ℝ → unitInterval ≃o unitInterval}
    (hf : Continuous fun p : Strip => f p.1 p.2) :
    ∃ φ : Strip ≃ₜ Strip, ∀ p, φ p = (p.1, f p.1 p.2) := by
  refine ⟨{ toFun := fun p => (p.1, f p.1 p.2)
            invFun := fun p => (p.1, (f p.1).symm p.2)
            left_inv := fun p => by simp
            right_inv := fun p => by simp
            continuous_toFun := continuous_fst.prodMk hf
            continuous_invFun := continuous_fst.prodMk ?_ }, fun _ => rfl⟩
  refine OrderTopology.continuous_iff.2 fun a => ?_
  have h : Continuous fun p : Strip => f p.1 a := hf.comp (continuous_fst.prodMk continuous_const)
  constructor
  · convert isOpen_lt h continuous_snd using 1
    ext p
    exact (f p.1).lt_symm_apply
  · convert isOpen_lt continuous_snd h using 1
    ext p
    exact (f p.1).symm_apply_lt

variable {f : ℝ → unitInterval ≃o unitInterval} {c : Strand l ν → unitInterval ≃o unitInterval}

/-- The points on the left of a curve are moved to the left of the moved curve. -/
private theorem lt_iff_lt {u u' : C(unitInterval, ℝ)} {b : unitInterval ≃o unitInterval}
    (hf : Continuous fun p : Strip => f p.1 p.2) (hb : ∀ y, f (u y) y = b y)
    (hu : ∀ y, u' (b y) = u y) (x : ℝ) (y : unitInterval) : x < u y ↔ x < u' (f x y) := by
  have key (δ : ℝ) (hδ : δ ≠ 0) (y : unitInterval) :
      0 < δ * (u' (f (u y - δ) y) - (u y - δ)) := by
    by_contra! h
    have hc : Continuous fun y => δ * (u' (f (u y - δ) y) - (u y - δ)) := by
      have : Continuous fun y => f (u y - δ) y :=
        hf.comp ((u.continuous.sub continuous_const).prodMk continuous_id)
      fun_prop
    obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨y, h⟩ ⟨0, by
      have h0 := hu 0
      rw [orderIso_zero] at h0
      rw [orderIso_zero, h0]
      ring_nf
      positivity⟩
    have hw' := sub_eq_zero.1 ((mul_eq_zero.1 hw).resolve_left hδ)
    obtain ⟨z, hz⟩ := b.surjective (f (u w - δ) w)
    have hz' : u z = u w - δ := by rw [← hu, hz, hw']
    have hzw : z = w := (f (u w - δ)).injective (by rw [← hz, ← hb, hz'])
    rw [hzw] at hz'
    exact hδ (by linarith)
  rcases lt_trichotomy x (u y) with h | rfl | h
  · have := key (u y - x) (sub_pos.2 h).ne' y
    rw [sub_sub_cancel] at this
    exact iff_of_true h (sub_pos.1 (pos_of_mul_pos_right this (sub_pos.2 h).le))
  · rw [hb, hu]
  · have := key (u y - x) (sub_neg.2 h).ne y
    rw [sub_sub_cancel] at this
    exact iff_of_false h.not_gt (sub_neg.1 (neg_of_mul_pos_right this (sub_neg.2 h).le)).not_gt

/-- A picture is moved vertically when every strand goes to a curve that never turns back. -/
private theorem exists_isImage (hf : Continuous fun p : Strip => f p.1 p.2)
    (hc : ∀ s y, f (P.curve s y) y = c s y) {φ : Strip ≃ₜ Strip}
    (hφ : ∀ p, φ p = (p.1, f p.1 p.2)) :
    ∃ P' : StendhalPicture lam ν, IsImage φ P P' ∧ (∀ s, P'.curve s 0 = P.curve s 0) ∧
      ∀ z e, P'.HasEvent z e ↔ ∃ y, P.HasEvent y e ∧ ∀ s ∈ e, c s y = z := by
  let u (s : Strand l ν) : C(unitInterval, ℝ) :=
    (P.curve s).comp ⟨(c s).symm, (c s).symm.continuous⟩
  have hu (s : Strand l ν) (y : unitInterval) : u s (c s y) = P.curve s y :=
    congrArg (P.curve s) ((c s).symm_apply_apply y)
  have hlt (s t : Strand l ν) (y : unitInterval) :
      P.curve s y < P.curve t y ↔ u s (c s y) < u t (c s y) := by
    rw [lt_iff_lt hf (hc t) (hu t), hc, hu]
  have heq' {s t : Strand l ν} {z : unitInterval} (h : u s z = u t z) :
      ∃ y, P.curve s y = P.curve t y ∧ c s y = z ∧ c t y = z := by
    obtain ⟨y, rfl⟩ := (c s).surjective z
    obtain ⟨y', hy'⟩ := (c t).surjective (c s y)
    have h' : P.curve s y = P.curve t y' := by rw [← hu, h, ← hy', hu]
    have : y' = y := (f (P.curve s y)).injective (by rw [hc, ← hy', ← hc, h'])
    subst this
    exact ⟨y', h', rfl, hy'⟩
  have h0 (s : Strand l ν) : u s 0 = P.curve s 0 := by
    rw [← hu, orderIso_zero]
  have h01 (b : unitInterval ≃o unitInterval) {y : unitInterval} (h : 0 < y) (h' : y < 1) :
      0 < b y ∧ b y < 1 :=
    ⟨(orderIso_zero b).symm.trans_lt (b.strictMono h), (b.strictMono h').trans_eq (orderIso_one b)⟩
  have hb (b : unitInterval ≃o unitInterval) (z : unitInterval) :
      Tendsto b.symm (𝓝[<] (b z)) (𝓝[<] z) ∧ Tendsto b.symm (𝓝[>] (b z)) (𝓝[>] z) := by
    have h := b.symm.continuous.tendsto (b z)
    rw [b.symm_apply_apply] at h
    exact ⟨tendsto_nhdsWithin_iff.2 ⟨h.mono_left inf_le_left, eventually_mem_nhdsWithin.mono
        fun w hw => b.symm_apply_lt.2 hw⟩,
      tendsto_nhdsWithin_iff.2 ⟨h.mono_left inf_le_left, eventually_mem_nhdsWithin.mono
        fun w hw => b.lt_symm_apply.2 hw⟩⟩
  have hev {F G : Filter unitInterval} {s t : Strand l ν} (hFG : Tendsto (c s).symm G F)
      (h : ∀ᶠ w in F, P.curve s w < P.curve t w) : ∀ᶠ w in G, u s w < u t w :=
    (hFG.eventually h).mono fun w hw => by
      rw [← (c s).apply_symm_apply w]
      exact (hlt _ _ _).1 hw
  let P' : StendhalPicture lam ν :=
    { label := P.label
      curve := u
      dots := fun a => (P.dots a).map (c (Sum.inr a)).toEquiv.toEmbedding
      red_lt := fun {m m'} h z => by
        obtain ⟨y, rfl⟩ := (c (Sum.inl m)).surjective z
        exact (hlt _ _ _).1 (P.red_lt h y)
      black_lt := fun {a b} h => by
        rw [h0, h0]
        exact P.black_lt h
      crosses := fun {s t} hst {z} h => by
        obtain ⟨y, hy, rfl, ht⟩ := heq' h
        obtain ⟨h0, h1, h2⟩ := P.crosses hst hy
        have hs := hb (c s) y
        have ht := ht ▸ hb (c t) y
        exact ⟨(h01 _ h0 h1).1, (h01 _ h0 h1).2,
          h2.imp (.imp (hev hs.1) (hev ht.2)) (.imp (hev ht.1) (hev hs.2))⟩
      eq_or_eq := fun {s t r z} hst h h' => by
        obtain ⟨y, hy, hs, ht⟩ := heq' h
        obtain ⟨y', hy', hr, hs'⟩ := heq' h'
        obtain rfl := (c s).injective (hs.trans hs'.symm)
        exact P.eq_or_eq hst hy hy'
      dot_free := fun {a z} h => by
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h
        obtain ⟨h0, h1, h2⟩ := P.dot_free hy
        refine ⟨(h01 _ h0 h1).1, (h01 _ h0 h1).2, fun s hs h => ?_⟩
        obtain ⟨y', hy', -, ha⟩ := heq' h
        obtain rfl := (c (Sum.inr a)).injective ha
        exact h2 s hs hy' }
  have hφ' (s : Strand l ν) (y : unitInterval) : φ (P.curve s y, y) = (u s (c s y), c s y) := by
    rw [hφ, hu, hc]
  have hdots (a y) : c (Sum.inr a) y ∈ P'.dots a ↔ y ∈ P.dots a :=
    Finset.mem_map' (c (Sum.inr a)).toEquiv.toEmbedding
  refine ⟨P', ⟨rfl, fun s => ?_, fun a => ?_⟩, h0, fun z e => ⟨?_, ?_⟩⟩
  · ext ⟨x, z⟩
    constructor
    · rintro ⟨⟨x', y⟩, (rfl : x' = P.curve s y), h⟩
      rw [hφ'] at h
      cases h
      rfl
    · rintro (rfl : x = u s z)
      obtain ⟨y, rfl⟩ := (c s).surjective z
      exact ⟨_, rfl, hφ' s y⟩
  · ext ⟨x, z⟩
    constructor
    · rintro ⟨⟨x', y⟩, ⟨hy, (rfl : x' = P.curve (Sum.inr a) y)⟩, h⟩
      rw [hφ'] at h
      cases h
      exact ⟨(hdots a y).2 hy, rfl⟩
    · rintro ⟨hz, (rfl : x = u (Sum.inr a) z)⟩
      obtain ⟨y, rfl⟩ := (c (Sum.inr a)).surjective z
      exact ⟨_, ⟨(hdots a y).1 hz, rfl⟩, hφ' _ y⟩
  · rintro (⟨s, t, hst, h, rfl⟩ | ⟨a, h, rfl⟩)
    · obtain ⟨y, hy, h⟩ := heq' h
      exact ⟨y, .inl ⟨s, t, hst, hy, rfl⟩, Sym2.ball.2 h⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 h
      exact ⟨y, .inr ⟨a, hy, rfl⟩, Sym2.ball.2 ⟨rfl, rfl⟩⟩
  · rintro ⟨y, ⟨s, t, hst, h, rfl⟩ | ⟨a, h, rfl⟩, hz⟩
    · obtain ⟨hs, ht⟩ := Sym2.ball.1 hz
      rw [← hu, ← hu, hs, ht] at h
      exact .inl ⟨s, t, hst, h, rfl⟩
    · rw [← hdots, (Sym2.ball.1 hz).1] at h
      exact .inr ⟨a, h, rfl⟩

/-- An isotopy that moves points vertically, for a family of changes of height `f` that changes the
heights along every strand by an increasing map. -/
private theorem exists_isotopic (hf : Continuous fun p : Strip => f p.1 p.2)
    (hc : ∀ s y, f (P.curve s y) y = c s y) :
    ∃ P' : StendhalPicture lam ν, P.Isotopic P' ∧ P'.label = P.label ∧
      (∀ s, P'.curve s 0 = P.curve s 0) ∧
      ∀ z e, P'.HasEvent z e ↔ ∃ y, P.HasEvent y e ∧ ∀ s ∈ e, c s y = z := by
  choose F hF using fun (t : unitInterval) (x : ℝ) => exists_orderIso_line (f x) t
  choose C hC using fun (t : unitInterval) (s : Strand l ν) => exists_orderIso_line (c s) t
  have hF' : Continuous fun p : unitInterval × Strip => F p.1 p.2.1 p.2.2 := by
    refine continuous_induced_rng.2 ?_
    have := hf.comp (continuous_snd (X := unitInterval))
    simp only [Function.comp_def, hF]
    fun_prop
  have hFC (t : unitInterval) (s : Strand l ν) (y : unitInterval) :
      F t (P.curve s y) y = C t s y := Subtype.ext (by rw [hF, hC, hc])
  choose φ hφ using fun t => exists_homeomorph (f := F t)
    (hF'.comp (continuous_const.prodMk continuous_id))
  obtain ⟨P', h, h0, he⟩ := exists_isImage (hF'.comp (continuous_const.prodMk continuous_id))
    (hFC 1) (hφ 1)
  have hC1 : C 1 = c := funext fun s => OrderIso.ext <| funext fun y => Subtype.ext (by simp [hC])
  rw [hC1] at he
  refine ⟨P', ⟨φ, ?_, ?_, fun t => ?_, h⟩, h.label_eq, h0, he⟩
  · simp only [hφ]
    exact (continuous_fst.comp continuous_snd).prodMk hF'
  · ext p
    · simp [hφ]
    · simp [hφ, hF]
  · obtain ⟨E, hE, -⟩ := exists_isImage (hF'.comp (continuous_const.prodMk continuous_id))
      (hFC t) (hφ t)
    exact ⟨E, hE⟩

/-- Two lists of points with the same names and with increasing heights are matched by a change of
height. -/
private theorem exists_orderIso_map {X : Type*} {L L' : List (unitInterval × X)} {a : unitInterval}
    (hL : L.Pairwise fun p q => p.1 < q.1) (hL' : L'.Pairwise fun p q => p.1 < q.1)
    (ha : ∀ p ∈ L, p.1 ∈ Ioo a 1) (ha' : ∀ p ∈ L', p.1 ∈ Ioo a 1)
    (h : L'.map Prod.snd = L.map Prod.snd) :
    ∃ b : unitInterval ≃o unitInterval, (∀ y ≤ a, b y = y) ∧ L.map (Prod.map b id) = L' := by
  induction L generalizing L' a with
  | nil => exact ⟨.refl _, fun _ _ => rfl, (List.map_eq_nil_iff.1 h).symm⟩
  | cons p L ih =>
    cases L' with
    | nil => cases h
    | cons p' L' =>
      obtain ⟨h1, h2⟩ := List.cons_eq_cons.1 h
      rw [List.pairwise_cons] at hL hL'
      obtain ⟨g, hg, hg'⟩ := exists_orderIso_bump (ha p (by simp)) (ha' p' (by simp))
      obtain ⟨b, hb, hb'⟩ := ih (L' := L'.map (Prod.map g.symm id)) (a := p.1) hL.2
        (List.pairwise_map.2 (hL'.2.imp fun h => g.symm.strictMono h))
        (fun q hq => ⟨hL.1 q hq, (ha q (List.mem_cons_of_mem _ hq)).2⟩)
        (List.forall_mem_map.2 fun q hq => ⟨g.lt_symm_apply.2 (hg.trans_lt (hL'.1 q hq)),
          (g.symm.strictMono (ha' q (List.mem_cons_of_mem _ hq)).2).trans_eq (orderIso_one _)⟩)
        (by simpa [Function.comp_def] using h2)
      refine ⟨b.trans g, fun y hy => ?_, List.cons_eq_cons.2 ⟨Prod.ext ?_ h1.symm, ?_⟩⟩
      · rw [OrderIso.trans_apply, hb y (hy.trans (ha p (by simp)).1.le),
          hg' y fun h => hy.not_gt h.1]
      · exact (congrArg g (hb p.1 le_rfl)).trans hg
      · simpa [Function.comp_def, Prod.map_def] using congrArg (List.map (Prod.map g id)) hb'

/-! ### Events -/

variable {y : unitInterval} {e : Sym2 (Strand l ν)}

private theorem HasEvent.mem_Ioo (h : P.HasEvent y e) : y ∈ Ioo 0 1 := by
  rcases h with ⟨s, t, hst, h, -⟩ | ⟨a, h, -⟩
  · exact ⟨(P.crosses hst h).1, (P.crosses hst h).2.1⟩
  · exact ⟨(P.dot_free h).1, (P.dot_free h).2.1⟩

private theorem HasEvent.mem_iff (h : P.HasEvent y e) {s t : Strand l ν} (hs : s ∈ e) :
    t ∈ e ↔ P.curve t y = P.curve s y := by
  rcases h with ⟨s', t', hst, h, rfl⟩ | ⟨a, h, rfl⟩
  · have hs' : P.curve s y = P.curve s' y := by
      rcases Sym2.mem_iff.1 hs with rfl | rfl
      exacts [rfl, h.symm]
    rw [hs', Sym2.mem_iff]
    refine ⟨?_, P.eq_or_eq hst h⟩
    rintro (rfl | rfl)
    exacts [rfl, h.symm]
  · obtain rfl : s = Sum.inr a := by simpa using hs
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain rfl : t = Sum.inr a := by simpa using ht
      rfl
    · by_contra h'
      exact (P.dot_free h).2.2 t (fun h => h' (by simp [h])) ht

/-- The crossings and dots are moved to any given heights in the same order. -/
theorem Reads.exists_isotopic {L L' : List (unitInterval × Sym2 (Strand l ν))} (h : P.Reads L)
    (hL' : L'.Pairwise fun p q => p.1 < q.1) (h01 : ∀ p ∈ L', 0 < p.1 ∧ p.1 < 1)
    (hLL' : L'.map Prod.snd = L.map Prod.snd) :
    ∃ P' : StendhalPicture lam ν, P.Isotopic P' ∧ P'.Reads L' ∧ P'.label = P.label ∧
      ∀ s, P'.curve s 0 = P.curve s 0 := by
  obtain ⟨b, -, rfl⟩ := exists_orderIso_map (a := 0) h.1 hL'
    (fun p hp => ((h.2 _ _).2 hp).mem_Ioo) h01 hLL'
  obtain ⟨P', hP, hl, h0, he⟩ := P.exists_isotopic (f := fun _ => b) (c := fun _ => b)
    (b.continuous.comp continuous_snd) fun _ _ => rfl
  refine ⟨P', hP, ⟨hL', fun z e => ?_⟩, hl, h0⟩
  obtain ⟨s, hs⟩ : ∃ s, s ∈ e := e.ind fun s t => ⟨s, Sym2.mem_mk_left s t⟩
  rw [he, List.mem_map]
  constructor
  · rintro ⟨y, hy, hz⟩
    exact ⟨(y, e), (h.2 _ _).1 hy, Prod.ext (hz s hs) rfl⟩
  · rintro ⟨⟨y, e'⟩, hy, h'⟩
    cases h'
    exact ⟨y, (h.2 _ _).2 hy, fun _ _ => rfl⟩

/-- A crossing or a dot is moved up a little, past nothing. -/
private theorem WeaklyReads.exists_isotopic_cons {A B : List (unitInterval × Sym2 (Strand l ν))}
    (h : P.WeaklyReads (A ++ (y, e) :: B)) (hB : ∀ q ∈ B, y < q.1) :
    ∃ (P' : StendhalPicture lam ν) (z : unitInterval), y < z ∧ (∀ q ∈ B, z < q.1) ∧
      P.Isotopic P' ∧ P'.WeaklyReads (A ++ (z, e) :: B) ∧ P'.label = P.label ∧
        ∀ s, P'.curve s 0 = P.curve s 0 := by
  have he : P.HasEvent y e := (h.2.2 y e).2 (by simp)
  obtain ⟨s₀, hs₀⟩ : ∃ s, s ∈ e := e.ind fun s t => ⟨s, Sym2.mem_mk_left s t⟩
  -- near the height `y`, the strands in `e` are separated from the others
  obtain ⟨r, hr', hr⟩ : ∃ r : ℝ, (∀ t, t ∉ e → r ≤ |P.curve t y - P.curve s₀ y|) ∧ 0 < r := by
    refine ((eventually_all.2 fun t => ?_).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    by_cases ht : t ∈ e
    · exact .of_forall fun _ h => (h ht).elim
    · exact nhdsWithin_le_nhds ((eventually_le_nhds (abs_pos.2 (sub_ne_zero.2 fun h =>
        ht ((he.mem_iff hs₀).2 h)))).mono fun _ h _ => h)
  let k (x : ℝ) : ℝ := 2 - 3 * (|x - P.curve s₀ y| / r)
  have hk (s : Strand l ν) : Continuous fun w => k (P.curve s w) := by fun_prop
  let χ (x : ℝ) : unitInterval := projIcc 0 1 zero_le_one (k x)
  have hχ : Continuous χ := continuous_projIcc.comp (by fun_prop)
  have hnear : ∀ᶠ w in 𝓝 y, (∀ s, (s ∈ e → χ (P.curve s w) = 1) ∧
      (s ∉ e → χ (P.curve s w) = 0)) ∧ ∀ q ∈ A ++ B, q.1 = w → w = y := by
    refine (eventually_all.2 fun s => ?_).and
      ((eventually_all_finite (List.finite_toSet _)).2 fun q _ => ?_)
    · by_cases hs : s ∈ e
      · have h2 : 1 < k (P.curve s y) := by
          simp [k, (he.mem_iff hs₀).1 hs]
        filter_upwards [(hk s).continuousAt.eventually_const_lt h2] with w hw
        exact ⟨fun _ => projIcc_of_right_le _ hw.le, fun h => (h hs).elim⟩
      · have h2 : k (P.curve s y) < 0 := by
          have := (one_le_div hr).2 (hr' s hs)
          simp only [k]
          linarith
        filter_upwards [(hk s).continuousAt.eventually_lt_const h2] with w hw
        exact ⟨fun h => (hs h).elim, fun _ => projIcc_of_le_left _ hw.le⟩
    · by_cases hq : q.1 = y
      · exact .of_forall fun w h => h.symm.trans hq
      · exact (eventually_ne_nhds (Ne.symm hq)).mono fun w hw h => (hw h.symm).elim
  obtain ⟨a, b, hy, hab⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0, he.mem_Ioo.1⟩
    ⟨1, he.mem_Ioo.2⟩).1 hnear
  obtain ⟨z, hyz, hzb⟩ := exists_between hy.2
  obtain ⟨g, hg, hg'⟩ := exists_orderIso_bump hy ⟨hy.1.trans hyz, hzb⟩
  choose f hf using fun x => exists_orderIso_line g (χ x)
  classical
  let c (s : Strand l ν) : unitInterval ≃o unitInterval := if s ∈ e then g else .refl _
  have hne : (y, e) ∉ A ++ B := (List.nodup_cons.1 (List.nodup_middle.1 h.1)).1
  have hfix : ∀ p ∈ A ++ B, ∀ s ∈ p.2, c s p.1 = p.1 := fun p hp s hs => by
    by_cases hse : s ∈ e
    · by_cases hp1 : p.1 ∈ Ioo a b
      · have h1 : p.1 = y := (hab hp1).2 p hp rfl
        have hp' : P.HasEvent y p.2 := (h.2.2 y p.2).2 (by
          rw [← h1]
          exact List.mem_append.2 ((List.mem_append.1 hp).imp_right (List.mem_cons_of_mem _)))
        have h2 : p.2 = e := Sym2.ext fun t => by rw [hp'.mem_iff hs, he.mem_iff hse]
        exact (hne (by rwa [← h1, ← h2])).elim
      · simpa [c, hse] using hg' _ hp1
    · simp [c, hse]
  obtain ⟨P', hP, hl, h0, hev⟩ := P.exists_isotopic (f := f) (c := c) (by
    refine continuous_induced_rng.2 ?_
    have := g.continuous
    simp only [Function.comp_def, hf]
    fun_prop) fun s w => Subtype.ext (by
    by_cases hw : w ∈ Ioo a b
    · by_cases hs : s ∈ e
      · simp [hf, c, hs, ((hab hw).1 s).1 hs]
      · simp [hf, c, hs, ((hab hw).1 s).2 hs]
    · by_cases hs : s ∈ e <;> simp [hf, c, hs, hg' w hw] <;> ring)
  have hz : z ∈ Ioo a b := ⟨hy.1.trans hyz, hzb⟩
  have hzB : ∀ q ∈ B, z < q.1 := fun q hq => by
    by_contra! hqz
    exact (hB q hq).ne' ((hab ⟨hy.1.trans (hB q hq), hqz.trans_lt hzb⟩).2 q
      (List.mem_append_right _ hq) rfl)
  refine ⟨P', z, hyz, hzB, hP, ⟨?_, ?_, fun w e' => ?_⟩, hl, h0⟩
  · refine List.nodup_middle.2 (List.nodup_cons.2 ⟨fun h' => hyz.ne' ((hab hz).2 _ h' rfl), ?_⟩)
    exact (List.nodup_cons.1 (List.nodup_middle.1 h.1)).2
  · obtain ⟨h1, h2, h3⟩ := List.pairwise_append.1 h.2.1
    refine List.pairwise_append.2 ⟨h1, List.pairwise_cons.2
      ⟨fun q hq => (hzB q hq).le, (List.pairwise_cons.1 h2).2⟩, fun p hp q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (h3 p hp (y, e) (by simp)).trans hyz.le
    · exact h3 p hp q (List.mem_cons_of_mem _ hq)
  · have hc (s) (hs : s ∈ e) : c s y = z := by simp [c, hs, hg]
    have hmem (x p) : p ∈ A ++ x :: B ↔ p = x ∨ p ∈ A ++ B := by
      simp [or_left_comm]
    obtain ⟨s, hs⟩ : ∃ s, s ∈ e' := e'.ind fun s t => ⟨s, Sym2.mem_mk_left s t⟩
    rw [hev, hmem]
    constructor
    · rintro ⟨y', hy', hw⟩
      rcases (hmem _ _).1 ((h.2.2 _ _).1 hy') with h' | h'
      · cases h'
        exact .inl (Prod.ext ((hw s hs).symm.trans (hc s hs)) rfl)
      · rw [← hw s hs, hfix _ h' s hs]
        exact .inr h'
    · rintro (h' | h')
      · cases h'
        exact ⟨y, he, hc⟩
      · exact ⟨w, (h.2.2 _ _).2 ((hmem _ _).2 (.inr h')), hfix _ h'⟩

/-- The crossings and dots in `A` are moved apart, below those in `B`. -/
private theorem WeaklyReads.exists_isotopic_append
    {A B : List (unitInterval × Sym2 (Strand l ν))} (h : P.WeaklyReads (A ++ B))
    (hB : B.Pairwise fun p q => p.1 < q.1) (hAB : ∀ p ∈ A, ∀ q ∈ B, p.1 < q.1) :
    ∃ (P' : StendhalPicture lam ν) (L' : List (unitInterval × Sym2 (Strand l ν))),
      P.Isotopic P' ∧ P'.Reads L' ∧ L'.map Prod.snd = (A ++ B).map Prod.snd ∧
        P'.label = P.label ∧ ∀ s, P'.curve s 0 = P.curve s 0 := by
  induction A using List.reverseRecOn generalizing P B with
  | nil => exact ⟨P, B, .refl P, ⟨hB, h.2.2⟩, rfl, rfl, fun _ => rfl⟩
  | append_singleton A x ih =>
    rw [List.append_assoc, List.singleton_append] at h ⊢
    obtain ⟨P₁, z, hz, hzB, hP₁, h₁, hl, h0⟩ := h.exists_isotopic_cons (hAB x (by simp))
    obtain ⟨P', L', hP', h', hL', hl', h0'⟩ := ih h₁ (List.pairwise_cons.2 ⟨hzB, hB⟩)
      fun p hp => List.forall_mem_cons.2
        ⟨((List.pairwise_append.1 h.2.1).2.2 p hp x (by simp)).trans_lt hz, hAB p (by simp [hp])⟩
    exact ⟨P', L', hP₁.trans hP', h', by simpa using hL', hl'.trans hl,
      fun s => (h0' s).trans (h0 s)⟩

/-- Crossings and dots at the same height are moved apart, in any order. -/
theorem WeaklyReads.exists_isotopic {L : List (unitInterval × Sym2 (Strand l ν))}
    (h : P.WeaklyReads L) :
    ∃ (P' : StendhalPicture lam ν) (L' : List (unitInterval × Sym2 (Strand l ν))),
      P.Isotopic P' ∧ P'.Reads L' ∧ L'.map Prod.snd = L.map Prod.snd ∧ P'.label = P.label ∧
        ∀ s, P'.curve s 0 = P.curve s 0 := by
  rw [← L.append_nil] at h ⊢
  exact h.exists_isotopic_append .nil (by simp)

end KLR.StendhalPicture
