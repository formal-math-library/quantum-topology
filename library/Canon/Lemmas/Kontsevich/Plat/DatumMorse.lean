/-
The picture of a plat datum is the picture of a Morse link.
-/
import Canon.Lemmas.Kontsevich.Plat.DatumOrder
import Canon.Lemmas.Kontsevich.Link.FamilyBasic

/-!
# Pictures of plat data are pictures of Morse links

The link picture of a plat datum that satisfies `Kontsevich.Plat.Datum.IsPlat` has the
properties of the picture of a Morse link, and a family of such data whose configurations, tip
heights and strands are smooth in the time gives a family of pictures of Morse links.  Between
the heights `-1` and `1` the edges are the strands; above and below they are the legs of the
caps and of the cups, at the positions `Kontsevich.Plat.legPos`, and the chart at the tip over
the place `p` is `Kontsevich.Plat.tipChart x p`.

## Main statements

* `Kontsevich.Plat.Datum.pos_of_abs_le`, `Datum.pos_of_le`, `Datum.pos_of_ge`: the positions of
  the edges in the three ranges of heights.
* `Kontsevich.Plat.DatumFamily.isMorseLikeOn`: families of plat data give families of pictures
  of Morse links.
* `Kontsevich.Plat.Datum.isMorseLike_picture`: the picture of a plat datum is the picture of a
  Morse link.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Plat

open LinkInvariance StrandChord.Plat

variable {n k : ℕ}

/-! ### The legs of the caps -/

/-- At the distance `1` from the level of the tip and beyond, a leg stands over its place. -/
theorem legPos_of_one_le (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) {s : ℝ} (hs : 1 ≤ s) :
    legPos x p s = x p := by
  unfold legPos
  rw [capProfile_of_one_le hs]
  push_cast
  ring

/-- At the level of the tip a leg is at the midpoint of its pair. -/
theorem legPos_zero (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) :
    legPos x p 0 = (x p + x (partner p)) / 2 := by
  unfold legPos
  rw [capProfile_zero]
  push_cast
  ring

/-- The two legs of a cap are at different positions below the tip. -/
theorem legPos_ne_legPos_partner {x : Fin (2 * n) → ℂ} {p : Fin (2 * n)}
    (hx : x p ≠ x (partner p)) {s : ℝ} (hs : 0 < s) : legPos x p s ≠ legPos x (partner p) s := by
  intro h
  have h2 : legPos x p s - legPos x (partner p) s = (capProfile s : ℂ) * (x p - x (partner p)) := by
    unfold legPos
    rw [partner_partner]
    ring
  rw [h, sub_self] at h2
  rcases mul_eq_zero.1 h2.symm with h3 | h3
  · exact (capProfile_pos hs).ne' (Complex.ofReal_eq_zero.1 h3)
  · exact hx (sub_eq_zero.1 h3)

/-! ### The charts at the tips -/

/-- The chart at the tip of the cap, or of the cup, of the pair of the place `p`: the leg over
`p` is the part of the curve at negative arguments, the leg over the other place of the pair
the part at positive arguments. -/
def tipChart (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) (v : ℝ) : ℂ :=
  (x p + x (partner p)) / 2 + (capShape v : ℂ) * ((x (partner p) - x p) / 2)

/-- The place of the leg of an edge at its critical point: the top place of an ascending edge,
the bottom place of a descending edge. -/
def tipPlace (τ : Equiv.Perm (Fin (2 * n))) (e : Fin (2 * n)) : Fin (2 * n) :=
  if (e : ℕ) % 2 = 0 then τ e else e

/-- The leg over a place at the distance `v ^ 2` from the level of the tip is the point of the
chart at `-v`. -/
theorem legPos_sq (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) {v : ℝ} (hv : 0 ≤ v) :
    legPos x p (v ^ 2) = tipChart x p (-v) := by
  unfold legPos tipChart
  rw [capProfile_sq hv, capShape_neg]
  push_cast
  ring

/-- The leg over the other place of the pair at the distance `v ^ 2` from the level of the tip
is the point of the chart at `v`. -/
theorem legPos_partner_sq (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) {v : ℝ} (hv : 0 ≤ v) :
    legPos x (partner p) (v ^ 2) = tipChart x p v := by
  unfold legPos tipChart
  rw [capProfile_sq hv, partner_partner]
  ring

/-- The chart at a tip passes through the tip, the midpoint of the pair. -/
theorem tipChart_zero (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) :
    tipChart x p 0 = legPos x p 0 := by
  unfold tipChart
  rw [legPos_zero, capShape_zero]
  push_cast
  ring

/-- The velocity of the chart at the tip is half the difference of the two places. -/
theorem deriv_tipChart_zero (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) :
    deriv (tipChart x p) 0 = (x (partner p) - x p) / 2 := by
  have h1 : HasDerivAt capShape 1 0 := by
    have h := ((contDiff_capShape.differentiable (by simp)) 0).hasDerivAt
    rwa [deriv_capShape_zero] at h
  have h2 : HasDerivAt (fun v : ℝ => (capShape v : ℂ)) ((1 : ℝ) : ℂ) 0 := h1.ofReal_comp
  have h3 :=
    ((h2.mul_const ((x (partner p) - x p) / 2)).const_add ((x p + x (partner p)) / 2)).deriv
  rw [Complex.ofReal_one, one_mul] at h3
  exact h3

/-- The charts at the tips of a smooth family of configurations are jointly smooth. -/
theorem contDiffOn_tipChart {x : Fin (2 * n) → ℝ → ℂ} {Λ : Set ℝ}
    (hx : ∀ j, ContDiffOn ℝ ∞ (x j) Λ) (q : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => tipChart (fun j => x j p.1) q p.2) (Λ ×ˢ Set.univ) := by
  have hfst : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => x j p.1) (Λ ×ˢ Set.univ) := fun j =>
    (hx j).comp contDiff_fst.contDiffOn fun p hp => hp.1
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (capShape p.2 : ℂ)) (Λ ×ˢ Set.univ) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_capShape.comp contDiff_snd)).contDiffOn
  exact (((hfst q).add (hfst (partner q))).div_const 2).add
    (hc.mul (((hfst (partner q)).sub (hfst q)).div_const 2))

/-- Along a plat the directions of the edges alternate. -/
theorem isUp_edgeSucc {τ : Equiv.Perm (Fin (2 * n))}
    (hτ : ∀ j, ((τ j : Fin (2 * n)) : ℕ) % 2 = (j : ℕ) % 2) (e : Fin (2 * n)) :
    isUp (edgeSucc τ e) = !isUp e := by
  have h := edgeSucc_mod_two hτ e
  rcases Nat.mod_two_eq_zero_or_one (e : ℕ) with he | he
  · simp [isUp, h, he]
  · simp [isUp, h, he]

namespace Datum

variable (D : Datum n)

/-! ### The positions of the edges -/

/-- Between the heights `-1` and `1` the edges of a plat are its strands. -/
theorem pos_of_abs_le (hD : D.IsPlat) (e : Fin (2 * n)) {t : ℝ} (ht : |t| ≤ 1) :
    D.pos e t = D.Z e t := by
  have h1 := hD.two_le_H (slot e)
  have h2 := hD.two_le_H (slot (D.τ e))
  have ht' := abs_le.1 ht
  unfold Datum.pos
  rw [capProfile_of_one_le (s := t + D.H (slot e)) (by linarith),
    capProfile_of_one_le (s := D.H (slot (D.τ e)) - t) (by linarith)]
  push_cast
  ring

/-- Below the height `-1` the edges of a plat are the legs of its cups. -/
theorem pos_of_le (hD : D.IsPlat) (e : Fin (2 * n)) {t : ℝ} (ht : t ≤ -1) :
    D.pos e t = legPos D.x e (t + D.H (slot e)) := by
  have h2 := hD.two_le_H (slot (D.τ e))
  unfold Datum.pos legPos
  rw [hD.bot e t ht, capProfile_of_one_le (s := D.H (slot (D.τ e)) - t) (by linarith)]
  push_cast
  ring

/-- Above the height `1` the edges of a plat are the legs of its caps. -/
theorem pos_of_ge (hD : D.IsPlat) (e : Fin (2 * n)) {t : ℝ} (ht : 1 ≤ t) :
    D.pos e t = legPos D.x (D.τ e) (D.H (slot (D.τ e)) - t) := by
  have h1 := hD.two_le_H (slot e)
  unfold Datum.pos legPos
  rw [hD.top e t ht, capProfile_of_one_le (s := t + D.H (slot e)) (by linarith)]
  push_cast
  ring

variable {D}

/-- The places of the standard configuration of a plat are pairwise different. -/
theorem IsPlat.injective_x (hD : D.IsPlat) : Function.Injective D.x := by
  intro i j h
  refine hD.injective (-1) ?_
  show D.Z i (-1) = D.Z j (-1)
  rw [hD.bot i (-1) le_rfl, hD.bot j (-1) le_rfl, h]

/-- Different edges of a plat are at different positions on a common height. -/
theorem IsPlat.pos_ne (hD : D.IsPlat) {e e' : Fin (2 * n)} (hne : e ≠ e') {t : ℝ}
    (he : -D.H (slot e) < t) (he1 : t < D.H (slot (D.τ e))) (he' : -D.H (slot e') < t)
    (he1' : t < D.H (slot (D.τ e'))) : D.pos e t ≠ D.pos e' t := by
  rcases le_total t (-1) with ht | ht
  · rw [D.pos_of_le hD e ht, D.pos_of_le hD e' ht]
    by_cases hs : slot e = slot e'
    · rcases eq_or_eq_partner_of_slot_eq hs with h | h
      · exact absurd h hne
      · rw [h, slot_partner]
        exact (legPos_ne_legPos_partner (hD.injective_x.ne (partner_ne e').symm)
          (by linarith)).symm
    · have h := hD.cap_ne e e' hs (-t) (by linarith) (by linarith) (by linarith)
      rwa [sub_neg_eq_add, sub_neg_eq_add, add_comm, add_comm (D.H (slot e'))] at h
  · rcases le_total t 1 with ht1 | ht1
    · rw [D.pos_of_abs_le hD e (abs_le.2 ⟨ht, ht1⟩), D.pos_of_abs_le hD e' (abs_le.2 ⟨ht, ht1⟩)]
      exact fun h => hne (hD.injective t h)
    · rw [D.pos_of_ge hD e ht1, D.pos_of_ge hD e' ht1]
      by_cases hs : slot (D.τ e) = slot (D.τ e')
      · rcases eq_or_eq_partner_of_slot_eq hs with h | h
        · exact absurd (D.τ.injective h) hne
        · rw [h, slot_partner]
          exact (legPos_ne_legPos_partner (hD.injective_x.ne (partner_ne _).symm)
            (by linarith)).symm
      · exact hD.cap_ne _ _ hs t ht1 he1.le he1'.le

/-! ### The critical points -/

variable (D) in
/-- The level of the critical point of an ascending edge is the height of the tip of the cap at
its top place. -/
theorem picture_tipLevel_of_even (f : Fin k → Fin n) (g : Fin n → Fin k) {e : Fin (2 * n)}
    (he : (e : ℕ) % 2 = 0) : (D.picture f g).tipLevel e = D.H (slot (D.τ e)) :=
  if_pos (decide_eq_true he)

variable (D) in
/-- The level of the critical point of a descending edge is the height of the tip of the cup at
its bottom place. -/
theorem picture_tipLevel_of_odd (f : Fin k → Fin n) (g : Fin n → Fin k) {e : Fin (2 * n)}
    (he : (e : ℕ) % 2 = 1) : (D.picture f g).tipLevel e = -D.H (slot e) :=
  if_neg (by simp [picture, isUp, he])

variable (D) in
/-- The heights below the critical point of an ascending edge. -/
theorem picture_tipHeight_of_even (f : Fin k → Fin n) (g : Fin n → Fin k) {e : Fin (2 * n)}
    (he : (e : ℕ) % 2 = 0) (v : ℝ) :
    (D.picture f g).tipHeight e v = D.H (slot (D.τ e)) - v ^ 2 :=
  if_pos (decide_eq_true he)

variable (D) in
/-- The heights above the critical point of a descending edge. -/
theorem picture_tipHeight_of_odd (f : Fin k → Fin n) (g : Fin n → Fin k) {e : Fin (2 * n)}
    (he : (e : ℕ) % 2 = 1) (v : ℝ) : (D.picture f g).tipHeight e v = -D.H (slot e) + v ^ 2 :=
  if_neg (by simp [picture, isUp, he])

/-- Near a critical point of a plat the two edges that meet there are the two halves of the
chart at the tip. -/
theorem IsPlat.pos_tipHeight (hD : D.IsPlat) {f : Fin k → Fin n} {g : Fin n → Fin k}
    (hf : IsBase D.τ f g) (e : Fin (2 * n)) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    D.pos e ((D.picture f g).tipHeight e v) = tipChart D.x (tipPlace D.τ e) (-v) ∧
      D.pos ((D.picture f g).succ e) ((D.picture f g).tipHeight e v) =
        tipChart D.x (tipPlace D.τ e) v := by
  rw [D.picture_succ hD hf]
  have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
  rcases Nat.mod_two_eq_zero_or_one (e : ℕ) with he | he
  · rw [picture_tipHeight_of_even D f g he, tipPlace, if_pos he, edgeSucc_of_even hD.parity he]
    have h2 := hD.two_le_H (slot (D.τ e))
    constructor
    · rw [D.pos_of_ge hD e (by linarith), sub_sub_cancel, legPos_sq _ _ hv.1.le]
    · rw [D.pos_of_ge hD _ (by linarith), Equiv.apply_symm_apply, slot_partner, sub_sub_cancel,
        legPos_partner_sq _ _ hv.1.le]
  · rw [picture_tipHeight_of_odd D f g he, tipPlace, if_neg (by omega), edgeSucc_of_odd _ he]
    have h2 := hD.two_le_H (slot e)
    have h3 : -D.H (slot e) + v ^ 2 + D.H (slot e) = v ^ 2 := by ring
    constructor
    · rw [D.pos_of_le hD e (by linarith), h3, legPos_sq _ _ hv.1.le]
    · rw [D.pos_of_le hD _ (by linarith), slot_partner, h3, legPos_partner_sq _ _ hv.1.le]

/-- A critical point of a plat is on no other edge at its level. -/
theorem IsPlat.pos_tipLevel_ne (hD : D.IsPlat) {f : Fin k → Fin n} {g : Fin n → Fin k}
    (hf : IsBase D.τ f g) {e e' : Fin (2 * n)} (h1 : e' ≠ e) (h2 : e' ≠ (D.picture f g).succ e)
    (ha : (D.picture f g).Alive e' ((D.picture f g).tipLevel e)) :
    D.pos e' ((D.picture f g).tipLevel e) ≠ tipChart D.x (tipPlace D.τ e) 0 := by
  rw [D.picture_succ hD hf] at h2
  rw [tipChart_zero]
  rcases Nat.mod_two_eq_zero_or_one (e : ℕ) with he | he
  · rw [picture_tipLevel_of_even D f g he] at ha ⊢
    have ha2 : D.H (slot (D.τ e)) < D.H (slot (D.τ e')) := ha.2
    have hT := hD.two_le_H (slot (D.τ e))
    rw [tipPlace, if_pos he, D.pos_of_ge hD e' (by linarith)]
    have hs : slot (D.τ e') ≠ slot (D.τ e) := by
      intro hs
      rcases eq_or_eq_partner_of_slot_eq hs with h | h
      · exact h1 (D.τ.injective h)
      · exact h2 (by rw [edgeSucc_of_even hD.parity he, ← h, Equiv.symm_apply_apply])
    have h := hD.cap_ne _ _ hs _ (by linarith) ha2.le le_rfl
    rwa [sub_self] at h
  · rw [picture_tipLevel_of_odd D f g he] at ha ⊢
    have ha1 : -D.H (slot e') < -D.H (slot e) := ha.1
    have hT := hD.two_le_H (slot e)
    rw [tipPlace, if_neg (by omega), D.pos_of_le hD e' (by linarith)]
    have hs : slot e' ≠ slot e := by
      intro hs
      rcases eq_or_eq_partner_of_slot_eq hs with h | h
      · exact h1 h
      · exact h2 (by rw [edgeSucc_of_odd _ he, h])
    have h := hD.cap_ne e' e hs (D.H (slot e)) (by linarith) (by linarith) le_rfl
    rwa [sub_self, sub_eq_neg_add] at h

/-- Different critical points of a plat on one level are at different positions. -/
theorem IsPlat.tipChart_ne (hD : D.IsPlat) (f : Fin k → Fin n) (g : Fin n → Fin k)
    {e e' : Fin (2 * n)} (hne : e ≠ e')
    (hl : (D.picture f g).tipLevel e = (D.picture f g).tipLevel e') :
    tipChart D.x (tipPlace D.τ e) 0 ≠ tipChart D.x (tipPlace D.τ e') 0 := by
  rw [tipChart_zero, tipChart_zero]
  rcases Nat.mod_two_eq_zero_or_one (e : ℕ) with he | he <;>
    rcases Nat.mod_two_eq_zero_or_one (e' : ℕ) with he' | he'
  · rw [picture_tipLevel_of_even D f g he, picture_tipLevel_of_even D f g he'] at hl
    rw [tipPlace, if_pos he, tipPlace, if_pos he']
    have hs : slot (D.τ e) ≠ slot (D.τ e') := fun hs =>
      hne (D.τ.injective (eq_of_slot_eq_of_mod_two_eq hs (by rw [hD.parity, hD.parity, he, he'])))
    have h := hD.cap_ne _ _ hs (D.H (slot (D.τ e))) (by linarith [hD.two_le_H (slot (D.τ e))])
      le_rfl hl.le
    rwa [hl, sub_self] at h
  · rw [picture_tipLevel_of_even D f g he, picture_tipLevel_of_odd D f g he'] at hl
    linarith [hD.two_le_H (slot (D.τ e)), hD.two_le_H (slot e')]
  · rw [picture_tipLevel_of_odd D f g he, picture_tipLevel_of_even D f g he'] at hl
    linarith [hD.two_le_H (slot (D.τ e')), hD.two_le_H (slot e)]
  · rw [picture_tipLevel_of_odd D f g he, picture_tipLevel_of_odd D f g he'] at hl
    rw [tipPlace, if_neg (by omega), tipPlace, if_neg (by omega)]
    have hl' : D.H (slot e) = D.H (slot e') := neg_inj.1 hl
    have hs : slot e ≠ slot e' := fun hs =>
      hne (eq_of_slot_eq_of_mod_two_eq hs (by rw [he, he']))
    have h := hD.cap_ne _ _ hs (D.H (slot e)) (by linarith [hD.two_le_H (slot e)]) le_rfl hl'.le
    rwa [hl', sub_self] at h

end Datum

/-! ### Families -/

/-- A family of plat data over a non-empty set `Λ` of times, whose configurations, tip heights
and strands are smooth in the time, gives a family of pictures of Morse links over `Λ`, for any
base pairs with their component map.  The chart at the critical point of the edge `e` is the
chart at the tip over its place there, and the charts parametrise the edges up to the distance
`1` from the critical levels. -/
theorem DatumFamily.isMorseLikeOn (F : DatumFamily n) {Λ : Set ℝ} (hΛ : Λ.Nonempty)
    (hF : ∀ u ∈ Λ, (F.datum u).IsPlat)
    (hx : ∀ j, ContDiffOn ℝ ∞ (F.x j) Λ) (hH : ∀ s, ContDiffOn ℝ ∞ (F.H s) Λ)
    (hZ : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F.Z j p.1 p.2) (Λ ×ˢ Set.univ))
    {f : Fin k → Fin n} {g : Fin n → Fin k} (hf : IsBase F.τ f g) :
    (F.picture f g).IsMorseLikeOn Λ := by
  obtain ⟨u₀, hu₀⟩ := hΛ
  have hτ : ∀ j, ((F.τ j : Fin (2 * n)) : ℕ) % 2 = (j : ℕ) % 2 := (hF u₀ hu₀).parity
  have hsucc : ∀ e : Fin (2 * n), (F.picture f g).succ e = edgeSucc F.τ e := fun e =>
    hf.formPerm_edgeOrder hτ e
  have hH2 : ∀ u ∈ Λ, ∀ s, 2 ≤ F.H s u := fun u hu s => (hF u hu).two_le_H s
  refine
    { nodup_order := hf.nodup_edgeOrder hτ
      mem_order := hf.mem_edgeOrder_iff hτ
      lo_lt_hi := fun u hu (e : Fin (2 * n)) => ?_
      up_succ := fun (e : Fin (2 * n)) => ?_
      hi_succ := fun u hu (e : Fin (2 * n)) he => ?_
      lo_succ := fun u hu (e : Fin (2 * n)) he => ?_
      smooth_lo := fun e => (hH _).neg
      smooth_hi := fun e => hH _
      smooth := fun (e : Fin (2 * n)) => ?_
      pos_ne := fun u hu e e' t hne he he' => (hF u hu).pos_ne hne he.1 he.2 he'.1 he'.2
      tips := ⟨fun e u v => tipChart (fun j => F.x j u) (tipPlace F.τ e) v, 1, one_pos,
        fun (e : Fin (2 * n)) => ⟨contDiffOn_tipChart hx _, fun u hu => ⟨?_, ?_,
          fun v hv => (hF u hu).pos_tipHeight hf e hv⟩⟩,
        fun u hu e e' h1 h2 ha => (hF u hu).pos_tipLevel_ne hf h1 h2 ha,
        fun u hu e e' h hl => (hF u hu).tipChart_ne f g h hl⟩ }
  · show -F.H (slot e) u < F.H (slot (F.τ e)) u
    linarith [hH2 u hu (slot e), hH2 u hu (slot (F.τ e))]
  · show isUp ((F.picture f g).succ e) = !isUp e
    rw [hsucc, isUp_edgeSucc hτ]
  · have he' : (e : ℕ) % 2 = 0 := of_decide_eq_true he
    show F.H (slot (F.τ ((F.picture f g).succ e))) u = F.H (slot (F.τ e)) u
    rw [hsucc, edgeSucc_of_even hτ he', Equiv.apply_symm_apply, slot_partner]
  · have he' : (e : ℕ) % 2 = 1 := by
      have h : ¬(e : ℕ) % 2 = 0 := of_decide_eq_false he
      omega
    show -F.H (slot ((F.picture f g).succ e)) u = -F.H (slot e) u
    rw [hsucc, edgeSucc_of_odd _ he', slot_partner]
  · set S : Set (ℝ × ℝ) :=
      {p | p.1 ∈ Λ ∧ -F.H (slot e) p.1 < p.2 ∧ p.2 < F.H (slot (F.τ e)) p.1} with hS
    have hfst : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F.x j p.1) S := fun j =>
      (hx j).comp contDiff_fst.contDiffOn fun p hp => hp.1
    have hHfst : ∀ s, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F.H s p.1) S := fun s =>
      (hH s).comp contDiff_fst.contDiffOn fun p hp => hp.1
    have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.2) S := contDiff_snd.contDiffOn
    have hc1 : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ => (capProfile (p.2 + F.H (slot e) p.1) : ℂ)) S :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_capProfile.comp (hsnd.add (hHfst _)) fun p hp => by
          have h := hp.2.1
          show 0 < p.2 + F.H (slot e) p.1
          linarith)
    have hc2 : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ => (capProfile (F.H (slot (F.τ e)) p.1 - p.2) : ℂ)) S :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (contDiffOn_capProfile.comp ((hHfst _).sub hsnd) fun p hp => by
          have h := hp.2.2
          show 0 < F.H (slot (F.τ e)) p.1 - p.2
          linarith)
    exact (((hZ e).mono fun p hp => ⟨hp.1, trivial⟩).add
      ((hc1.sub contDiffOn_const).mul (((hfst e).sub (hfst (partner e))).div_const 2))).add
      ((hc2.sub contDiffOn_const).mul
        (((hfst (F.τ e)).sub (hfst (partner (F.τ e)))).div_const 2))
  · show deriv (tipChart (fun j => F.x j u) (tipPlace F.τ e)) 0 ≠ 0
    rw [deriv_tipChart_zero]
    exact div_ne_zero (sub_ne_zero.2 ((hF u hu).injective_x.ne (partner_ne _))) two_ne_zero
  · show (1 : ℝ) ^ 2 < F.H (slot (F.τ e)) u - -F.H (slot e) u
    linarith [hH2 u hu (slot e), hH2 u hu (slot (F.τ e))]

/-- The picture of a plat datum, for any base pairs with their component map, is the picture of
a Morse link. -/
theorem Datum.isMorseLike_picture (D : Datum n) (hD : D.IsPlat) {f : Fin k → Fin n}
    {g : Fin n → Fin k} (hf : IsBase D.τ f g) : (D.picture f g).IsMorseLike :=
  (D.const.isMorseLikeOn (Λ := Set.univ) ⟨0, trivial⟩ (fun _ _ => hD) (fun _ => contDiffOn_const)
    (fun _ => contDiffOn_const) (fun j => ((hD.smooth j).comp contDiff_snd).contDiffOn) hf).pic
    (Set.mem_univ 0)

end Plat

end Kontsevich

end
