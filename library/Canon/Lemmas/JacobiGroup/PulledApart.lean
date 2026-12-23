/-
How the boundary of the surface of a graph changes when a trivalent vertex is pulled apart.
-/
import Canon.Lemmas.JacobiGroup.BoundaryWalk

/-!
# Pulling a trivalent vertex apart

Let a trivalent vertex of a graph be joined to a foot. Without this edge and this vertex the two
other half-edges there end on the circle of the foot. If they end in the order in which the boundary
of the surface passes them at the vertex, then the boundary has as many components as before.

## Main definitions

* `UniTrivalentGraph.IsPulledApart`: the two graphs.

## Main results

* `UniTrivalentGraph.IsPulledApart.hasOneBoundary_iff`: the boundaries of their surfaces.
-/

open Circle Function Relation Set

namespace UniTrivalentGraph

variable {α K : Type*} {S R : UniTrivalentGraph α} {p : α → K × Circle} {h₀ : S.HalfEdge}
  {s : Bool} {e : R.HalfEdge → S.HalfEdge} {y z : R.HalfEdge}

/-- The graph `R` is `S` without the leg `h₀`, with the two half-edges that follow this leg at its
trivalent vertex put on the circle: first `y`, in the place of `h₀`, and next `z`. -/
structure IsPulledApart (S R : UniTrivalentGraph α) (p : α → K × Circle) (h₀ : S.HalfEdge)
    (s : Bool) (e : R.HalfEdge → S.HalfEdge) (y z : R.HalfEdge) : Prop where
  isLeg : S.IsLeg h₀
  injective : Injective e
  mem_range : ∀ h, (∃ t, e t = h) ↔ h ≠ h₀ ∧ h ≠ S.pair h₀
  pair_eq : ∀ t, S.pair (e t) = e (R.pair t)
  turn_pair : S.turn s (S.pair h₀) = e y
  turn_fst : S.turn s (e y) = e z
  rot_eq : ∀ t, t ≠ y → t ≠ z → S.rot (e t) = e (R.rot t)
  foot_eq : ∀ t, t ≠ y → t ≠ z → R.foot t = S.foot (e t)
  foot_fst : R.foot y = S.foot h₀
  isNext : R.IsNext p y z

/-- On its circle the point `b` comes after the foot `h₀`, before the other feet. -/
structure IsFirstAfter (S : UniTrivalentGraph α) (p : α → K × Circle) (h₀ : S.HalfEdge)
    (a b : α) : Prop where
  foot_eq : S.foot h₀ = some a
  fst_eq : (p b).1 = (p a).1
  angleDiff_le : ∀ k ≠ h₀, ∀ c, S.foot k = some c → (p c).1 = (p a).1 →
    angleDiff (p c).2 (p a).2 ≤ angleDiff (p b).2 (p a).2

/-- The two resolutions of a trivalent vertex are of this form, for its two cyclic orders. -/
theorem IsSTUResolution.exists_isPulledApart {a b : α} (h : S.IsLeg h₀)
    (hab : S.IsFirstAfter p h₀ a b)
    (hR : S.IsSTUResolution R h₀ (if s then a else b) (if s then b else a)) :
    ∃ e y z, IsPulledApart S R p h₀ s e y z := by
  obtain ⟨e, he, hr, hc⟩ := hR
  obtain ⟨t₁, ht₁⟩ := (hr (S.rot (S.pair h₀))).2 ⟨h.rot_ne, h.rot_pair_ne⟩
  obtain ⟨t₂, ht₂⟩ := (hr (S.rot (S.rot (S.pair h₀)))).2 ⟨h.rot_rot_ne, h.rot_rot_ne_pair⟩
  have h1 := (hc t₁).2
  have h2 := (hc t₂).2
  rw [if_pos ht₁] at h1
  rw [if_neg (ht₂.trans_ne h.rot_rot_ne_rot), if_pos ht₂] at h2
  have h3 (t : R.HalfEdge) (h1 : t ≠ t₁) (h2 : t ≠ t₂) :
      S.rot (e t) = e (R.rot t) ∧ R.foot t = S.foot (e t) := by
    have h3 := (hc t).2
    rwa [if_neg fun e => h1 (he (e.trans ht₁.symm)), if_neg fun e => h2 (he (e.trans ht₂.symm))]
      at h3
  have h4 {y z : R.HalfEdge} (hy : R.foot y = some a) (hz : R.foot z = some b)
      (hyz : ∀ t, t ≠ y → t ≠ z → R.foot t = S.foot (e t)) : R.IsNext p y z := by
    refine ⟨a, b, hy, hz, hab.fst_eq, fun k c hk hka => ?_⟩
    by_cases hky : k = y
    · rw [hky, hy, Option.some_inj] at hk
      rw [← hk, angleDiff_self]
      exact angleDiff_nonneg _ _
    by_cases hkz : k = z
    · rw [hkz, hz, Option.some_inj] at hk
      rw [hk]
    · exact hab.angleDiff_le (e k) ((hr _).1 ⟨k, rfl⟩).1 c (hyz k hky hkz ▸ hk) hka
  cases s
  · exact ⟨e, t₁, t₂, h, he, hr, fun t => (hc t).1, ht₁.symm, (congrArg S.rot ht₁).trans ht₂.symm,
      fun t h h' => (h3 t h h').1, fun t h h' => (h3 t h h').2, h1.2.trans hab.foot_eq.symm,
      h4 h1.2 h2.2 fun t h h' => (h3 t h h').2⟩
  · refine ⟨e, t₂, t₁, h, he, hr, fun t => (hc t).1, ht₂.symm, ?_,
      fun t h h' => (h3 t h' h).1, fun t h h' => (h3 t h' h).2, h2.2.trans hab.foot_eq.symm,
      h4 h2.2 h1.2 fun t h h' => (h3 t h' h).2⟩
    rw [ht₂, ht₁, turn, if_pos rfl, S.rot_rot_rot]

namespace IsPulledApart

variable (hR : IsPulledApart S R p h₀ s e y z)

include hR

theorem rot_fst : R.rot y = y := by
  obtain ⟨a, -, ha, -⟩ := hR.isNext
  exact R.rot_eq_of_foot _ _ ha

theorem rot_snd : R.rot z = z := by
  obtain ⟨-, b, -, hb, -⟩ := hR.isNext
  exact R.rot_eq_of_foot _ _ hb

theorem rot_fst_ne : S.rot (e y) ≠ e y := by
  rw [← hR.turn_pair, ne_eq, rot_turn_eq_iff]
  exact hR.isLeg.rot_pair_ne

theorem rot_snd_ne : S.rot (e z) ≠ e z := by
  rw [← hR.turn_fst, ne_eq, rot_turn_eq_iff]
  exact hR.rot_fst_ne

theorem fst_ne_snd : y ≠ z := by
  rintro rfl
  have h1 := hR.turn_fst
  cases s
  · exact hR.rot_fst_ne h1
  · exact hR.rot_fst_ne ((congrArg S.rot h1).symm.trans (S.rot_rot_rot _))

theorem turn_snd : S.turn s (e z) = S.pair h₀ := by
  rw [← hR.turn_fst, ← hR.turn_pair, turn_turn_turn]

theorem turn_eq {t : R.HalfEdge} (hty : t ≠ y) (htz : t ≠ z) (s' : Bool) :
    S.turn s' (e t) = e (R.turn s' t) := by
  cases s'
  · exact hR.rot_eq t hty htz
  · exact (congrArg S.rot (hR.rot_eq t hty htz)).trans (hR.rot_eq _
      (fun h' => hty (R.rot_injective (h'.trans hR.rot_fst.symm)))
      fun h' => htz (R.rot_injective (h'.trans hR.rot_snd.symm)))

theorem mem_cases (k : S.HalfEdge) : (∃ t, e t = k) ∨ k = h₀ ∨ k = S.pair h₀ := by
  rw [hR.mem_range]
  tauto

omit hR in
/-- The half-edge of `S` with the foot of a half-edge of `R` other than `z`. -/
def lift (h₀ : S.HalfEdge) (e : R.HalfEdge → S.HalfEdge) (y t : R.HalfEdge) : S.HalfEdge :=
  if t = y then h₀ else e t

theorem foot_lift {t : R.HalfEdge} (ht : t ≠ z) : S.foot (lift h₀ e y t) = R.foot t := by
  rw [lift]
  split_ifs with h1
  · rw [h1, hR.foot_fst]
  · exact (hR.foot_eq t h1 ht).symm

theorem exists_lift {k : S.HalfEdge} {c : α} (hk : S.foot k = some c) :
    ∃ t, t ≠ z ∧ lift h₀ e y t = k := by
  have hr := S.rot_eq_of_foot k c hk
  by_cases h1 : k = h₀
  · exact ⟨y, hR.fst_ne_snd, by rw [lift, if_pos rfl, h1]⟩
  · obtain ⟨t, rfl⟩ := (hR.mem_range k).2 ⟨h1, fun h2 => hR.isLeg.rot_pair_ne (h2 ▸ hr)⟩
    refine ⟨t, ?_, if_neg ?_⟩
    · rintro rfl
      exact hR.rot_snd_ne hr
    · rintro rfl
      exact hR.rot_fst_ne hr

variable (hp : Injective p)

include hp

/-- The foot next to `z` is the one next to `h₀` before. -/
theorem isNext_snd_iff {t : R.HalfEdge} (ht : t ≠ z) :
    R.IsNext p z t ↔ S.IsNext p h₀ (lift h₀ e y t) := by
  obtain ⟨a, b, hy, hz, hab, hmax⟩ := hR.isNext
  have h0 : S.foot h₀ = some a := hR.foot_fst ▸ hy
  have hne : (p a).2 ≠ (p b).2 := fun h => hR.fst_ne_snd
    (R.foot_injective _ _ _ hy (hp (Prod.ext hab.symm h) ▸ hz))
  have key {k : R.HalfEdge} {c : α} (hk : R.foot k = some c) (hkz : k ≠ z)
      (hc : (p c).1 = (p a).1) :
      angleDiff (p c).2 (p b).2 = angleDiff (p c).2 (p a).2 + angleDiff (p a).2 (p b).2 := by
    by_cases hca : (p c).2 = (p a).2
    · rw [hca, angleDiff_self, zero_add]
    · have hcb : (p c).2 ≠ (p b).2 := fun h => hkz
        (R.foot_injective _ _ _ hk (hp (Prod.ext (hc.trans hab.symm) h) ▸ hz))
      have h1 := angleDiff_add_of_le ((angleDiff_le_comm hca hne.symm).1 (hmax k c hk hc))
      linarith [angleDiff_add_angleDiff hca, angleDiff_add_angleDiff hcb]
  constructor
  · rintro ⟨b', c, hb', hc, hbc, hmax'⟩
    obtain rfl : b = b' := Option.some_injective _ (hz.symm.trans hb')
    refine ⟨a, c, h0, (hR.foot_lift ht).trans hc, hbc.trans hab, fun k d hk hd => ?_⟩
    obtain ⟨k, hkz, rfl⟩ := hR.exists_lift hk
    rw [hR.foot_lift hkz] at hk
    have h1 := hmax' k d hk (hd.trans hab.symm)
    rw [key hk hkz hd, key hc ht (hbc.trans hab)] at h1
    linarith
  · rintro ⟨a', c, ha', hc, hac, hmax'⟩
    obtain rfl : a = a' := Option.some_injective _ (h0.symm.trans ha')
    rw [hR.foot_lift ht] at hc
    refine ⟨b, c, hz, hc, hac.trans hab.symm, fun k d hk hd => ?_⟩
    rw [key hc ht hac]
    by_cases hkz : k = z
    · rw [hkz, hz, Option.some_inj] at hk
      rw [← hk, angleDiff_self]
      exact add_nonneg (angleDiff_nonneg _ _) (angleDiff_nonneg _ _)
    · rw [key hk hkz (hd.trans hab)]
      exact add_le_add_left (hmax' _ d ((hR.foot_lift hkz).trans hk) (hd.trans hab)) _

/-- The other feet stay next to each other. -/
theorem isNext_iff {t t' : R.HalfEdge} (hty : t ≠ y) (htz : t ≠ z) (ht' : t' ≠ z) :
    R.IsNext p t t' ↔ S.IsNext p (e t) (lift h₀ e y t') := by
  obtain ⟨a, b, hy, hz, hab, hmax⟩ := hR.isNext
  constructor
  · rintro ⟨c, d, hc, hd, hcd, hmax'⟩
    refine ⟨c, d, (hR.foot_eq t hty htz).symm.trans hc, (hR.foot_lift ht').trans hd, hcd,
      fun k d' hk hd' => ?_⟩
    obtain ⟨k, hkz, rfl⟩ := hR.exists_lift hk
    rw [hR.foot_lift hkz] at hk
    exact hmax' k d' hk hd'
  · rintro ⟨c, d, hc, hd, hcd, hmax'⟩
    rw [hR.foot_lift ht'] at hd
    rw [← hR.foot_eq t hty htz] at hc
    refine ⟨c, d, hc, hd, hcd, fun k d' hk hd' => ?_⟩
    by_cases hkz : k = z
    · rw [hkz, hz, Option.some_inj] at hk
      subst hk
      have hca : (p c).1 = (p a).1 := hd'.symm.trans hab
      have h1 : (p c).2 ≠ (p a).2 := fun h => hty
        (R.foot_injective _ _ _ hc (hp (Prod.ext hca h) ▸ hy))
      have h2 : (p b).2 ≠ (p a).2 := fun h => hR.fst_ne_snd
        (R.foot_injective _ _ _ hy (hp (Prod.ext hab h) ▸ hz))
      have h3 := angleDiff_add_of_le ((angleDiff_le_comm h1 h2).1 (hmax t c hc hca))
      have h4 := hmax' h₀ a (hR.foot_fst ▸ hy) hca.symm
      linarith [angleDiff_nonneg (p a).2 (p b).2]
    · exact hmax' _ d' ((hR.foot_lift hkz).trans hk) hd'

variable {ε : S.HalfEdge → Bool} {ε' : R.HalfEdge → Bool}

/-- Pulling the vertex apart keeps the number of boundary components, if the disc there is turned so
that the boundary passes its half-edges in the order in which they are put on the circle. -/
theorem hasOneBoundary_iff (hε : ∀ k, ε (S.rot k) = ε k) (hs : ε (S.pair h₀) = s)
    (hε' : ∀ t, R.rot t ≠ t → ε' t = ε (e t)) : S.HasOneBoundary p ε ↔ R.HasOneBoundary p ε' := by
  have hturn (s' : Bool) (k : S.HalfEdge) : ε (S.turn s' k) = ε k := by
    cases s' <;> simp [turn, hε]
  have hεy : ε (e y) = s := by rw [← hR.turn_pair, hturn, hs]
  have hεz : ε (e z) = s := by rw [← hR.turn_fst, hturn, hεy]
  -- the steps of `S`
  have s1 : S.Step p ε h₀ (e y) := .inr ⟨hR.isLeg.rot_pair_ne, by rw [hs, hR.turn_pair]⟩
  have s2 {t : R.HalfEdge} (ht : R.pair t = y) : S.Step p ε (e t) (e z) := by
    refine .inr ?_
    rw [hR.pair_eq, ht]
    exact ⟨hR.rot_fst_ne, by rw [hεy, hR.turn_fst]⟩
  have s3 {t : R.HalfEdge} (ht : R.pair t = z) : S.Step p ε (e t) (S.pair h₀) := by
    refine .inr ?_
    rw [hR.pair_eq, ht]
    exact ⟨hR.rot_snd_ne, by rw [hεz, hR.turn_snd]⟩
  have hlift (t : R.HalfEdge) : EqvGen (S.Step p ε) (lift h₀ e y t) (e t) := by
    rw [lift]
    split_ifs with ht
    · exact ht ▸ .rel _ _ s1
    · exact .refl _
  let ρ : S.HalfEdge → R.HalfEdge := extend e id fun k => if k = h₀ then y else R.pair z
  have ρ1 (t : R.HalfEdge) : ρ (e t) = t := hR.injective.extend_apply _ _ _
  have ρ2 : ρ h₀ = y :=
    (extend_apply' _ _ _ fun ⟨t, ht⟩ => ((hR.mem_range _).1 ⟨t, ht⟩).1 rfl).trans (if_pos rfl)
  have ρ3 : ρ (S.pair h₀) = R.pair z :=
    (extend_apply' _ _ _ fun ⟨t, ht⟩ => ((hR.mem_range _).1 ⟨t, ht⟩).2 rfl).trans
      (if_neg (S.pair_ne h₀))
  have ρ4 (t : R.HalfEdge) : ρ (lift h₀ e y t) = t := by
    rw [lift]
    split_ifs with ht
    · rw [ρ2, ht]
    · exact ρ1 t
  refine forall_eqvGen_iff (e := e) (ρ := ρ) (fun k k' hk => ?_) (fun t t' ht => ?_)
    (fun k => ?_) ρ1
  · -- the steps of `S` in `R`
    rcases hR.mem_cases k with ⟨t, rfl⟩ | rfl | rfl
    · rw [ρ1]
      obtain ⟨u, hu⟩ : ∃ u, R.pair t = u := ⟨_, rfl⟩
      rw [Step, hR.pair_eq, hu] at hk
      by_cases huy : u = y
      · subst huy
        rcases hk with ⟨c, -, hc, -⟩ | ⟨-, rfl⟩
        · exact absurd (S.rot_eq_of_foot _ _ hc) hR.rot_fst_ne
        · rw [hεy, hR.turn_fst, ρ1]
          exact .rel _ _ (.inl (hu ▸ hR.isNext))
      by_cases huz : u = z
      · subst huz
        rcases hk with ⟨c, -, hc, -⟩ | ⟨-, rfl⟩
        · exact absurd (S.rot_eq_of_foot _ _ hc) hR.rot_snd_ne
        · rw [hεz, hR.turn_snd, ρ3, ← hu, R.pair_pair]
          exact .refl _
      rcases hk with hk | ⟨hk, rfl⟩
      · obtain ⟨-, c, -, hc, -⟩ := id hk
        obtain ⟨t', ht', rfl⟩ := hR.exists_lift hc
        rw [ρ4]
        exact .rel _ _ (.inl (hu ▸ (hR.isNext_iff hp huy huz ht').2 hk))
      · have hr : R.rot u ≠ u := fun hr => hk ((hR.rot_eq u huy huz).trans (congrArg e hr))
        rw [hR.turn_eq huy huz, ρ1]
        exact .rel _ _ (.inr (by rw [hu, hε' u hr]; exact ⟨hr, rfl⟩))
    · rw [ρ2]
      rcases hk with ⟨c, -, hc, -⟩ | ⟨-, rfl⟩
      · exact absurd (S.rot_eq_of_foot _ _ hc) hR.isLeg.rot_pair_ne
      · rw [hs, hR.turn_pair, ρ1]
        exact .refl _
    · rw [ρ3]
      rw [Step, S.pair_pair] at hk
      rcases hk with hk | ⟨hk, -⟩
      · obtain ⟨-, c, -, hc, -⟩ := id hk
        obtain ⟨t', ht', rfl⟩ := hR.exists_lift hc
        rw [ρ4]
        refine .rel _ _ (.inl ?_)
        rw [R.pair_pair]
        exact (hR.isNext_snd_iff hp ht').2 hk
      · exact absurd hR.isLeg.rot_self hk
  · -- the steps of `R` in `S`
    obtain ⟨u, hu⟩ : ∃ u, R.pair t = u := ⟨_, rfl⟩
    rw [Step, hu] at ht
    by_cases huy : u = y
    · subst huy
      rcases ht with ht | ⟨ht, -⟩
      · rw [ht.right_unique hp hR.isNext]
        exact .rel _ _ (s2 hu)
      · exact absurd hR.rot_fst ht
    by_cases huz : u = z
    · subst huz
      rcases ht with ht | ⟨ht, -⟩
      · have ht' : t' ≠ u := fun h' => huy ((h' ▸ ht).left_unique hp hR.isNext)
        refine (EqvGen.rel _ _ (s3 hu)).trans _ _ _ (.trans _ _ _ (.rel _ _ (.inl ?_)) (hlift t'))
        rw [S.pair_pair]
        exact (hR.isNext_snd_iff hp ht').1 ht
      · exact absurd hR.rot_snd ht
    rcases ht with ht | ⟨ht, rfl⟩
    · have ht' : t' ≠ z := fun h' => huy ((h' ▸ ht).left_unique hp hR.isNext)
      refine .trans _ _ _ (.rel _ _ (.inl ?_)) (hlift t')
      rw [hR.pair_eq, hu]
      exact (hR.isNext_iff hp huy huz ht').1 ht
    · refine .rel _ _ (.inr ?_)
      rw [hR.pair_eq, hu, hR.rot_eq u huy huz, hε' u ht, hR.turn_eq huy huz]
      exact ⟨fun h' => ht (hR.injective h'), rfl⟩
  · rcases hR.mem_cases k with ⟨t, rfl⟩ | rfl | rfl
    · rw [ρ1]
      exact .refl _
    · rw [ρ2]
      exact .rel _ _ s1
    · rw [ρ3]
      exact .symm _ _ (.rel _ _ (s3 (R.pair_pair z)))

end IsPulledApart

end UniTrivalentGraph
