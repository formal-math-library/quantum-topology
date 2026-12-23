/-
Chains of levels below maxima are joined.
-/
import Canon.Lemmas.Knot.Concordance.SlabChain
import Canon.Lemmas.Knot.Concordance.SlabReach
import Canon.Lemmas.Knot.Concordance.SlicingMaxima

/-!
# Levels of a slab map below maxima

Let `F` be a slab map over the heights `[t 0, t N]` whose height is a Morse height with one
critical point in each slab, none below `t 0` and `m` maxima above `t N`.  If the level `t 0` is
one circle and different circles of the level `t N` lie in different components of the part
above, then the circles of the levels are joined through the slabs and the signed count of the
critical points between the levels is `-m`.  Both follow from a slicing of the annulus through
the given levels and levels separating the maxima.

## Main results

* `Knot.SlabJoined.iff_of_eventually`: locally constant properties along a path in a slab.
* `Knot.IsLevelLink.eq_of_slabJoined`: points joined inside a level lie on one component.
* `Knot.IsMorseHeight.isJoined_of_maxima_above`, `Knot.IsMorseHeight.euler_of_maxima_above`.
-/

open Set Filter Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Knot

variable {g : ℝ × ℝ → ℝ} {a b : ℝ}

/-- The first point may be moved by a deck translation, for a height invariant under the deck
translations. -/
theorem SlabJoined.add_deck_left_iff (hper : ∀ x (k : ℤ), g (x + deck k) = g x) {p q : ℝ × ℝ}
    (l : ℤ) : SlabJoined g a b (p + deck l) q ↔ SlabJoined g a b p q := by
  constructor <;> intro h
  · have h' := ((h.symm hper).add_deck_right (-l)).symm hper
    rwa [deck_neg, add_neg_cancel_right] at h'
  · exact ((h.symm hper).add_deck_right l).symm hper

/-- A property of the points of the plane which is invariant under the deck translations and
locally constant on a slab has the same value at two points joined inside the slab. -/
theorem SlabJoined.iff_of_eventually {P : ℝ × ℝ → Prop}
    (hP : ∀ x (k : ℤ), P (x + deck k) ↔ P x)
    (hloc : ∀ x, g x ∈ Icc a b → ∀ᶠ y in 𝓝 x, g y ∈ Icc a b → (P y ↔ P x)) {p q : ℝ × ℝ}
    (h : SlabJoined g a b p q) : P p ↔ P q := by
  obtain ⟨δ, hδ, hmem, h0, k, h1⟩ := h
  have hf : IsLocallyConstant fun r : Icc (0 : ℝ) 1 => P (δ r) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun r => by
      filter_upwards [(hδ.comp continuous_subtype_val).continuousAt.eventually
        (hloc _ (hmem r r.2))] with r' hr'
      exact propext (hr' (hmem r' r'.2))
  have h2 := hf.apply_eq_of_preconnectedSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    ⟨1, right_mem_Icc.2 zero_le_one⟩
  simp only [h0, h1, hP] at h2
  exact Iff.of_eq h2

section LevelLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ × ℝ → E × ℝ} {T : Set ℝ}
  {c : ℝ} {n : ℕ} {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ}

/-- A point lies on one lift of a level link only, up to deck translations. -/
theorem IsLevelLink.eq_of_mem_of_mem (hF : IsSlabMap F T) (h : IsLevelLink F c L γ)
    {i j : Fin n} {x : ℝ × ℝ} {s s' : ℝ} {k k' : ℤ} (hi : x = γ i s + deck k)
    (hj : x = γ j s' + deck k') : i = j := by
  refine h.eq_of_eq_add_deck hF (s := s) (s' := s') (k := k' - k) ?_
  rw [sub_eq_add_neg, deck_add, deck_neg, ← add_assoc, ← hj, hi, add_neg_cancel_right]

/-- Lying on the `i`-th lift, up to deck translations, is locally constant on the level. -/
theorem IsLevelLink.eventually_mem_iff (hF : IsSlabMap F T) (hc : c ∈ T)
    (h : IsLevelLink F c L γ) (i : Fin n) {x : ℝ × ℝ} (hx : (F x).2 ∈ Icc c c) :
    ∀ᶠ y in 𝓝 x, (F y).2 ∈ Icc c c →
      ((∃ s k, y = γ i s + deck k) ↔ ∃ s k, x = γ i s + deck k) := by
  obtain ⟨j, s, k, hj⟩ := h.surj x (le_antisymm hx.2 hx.1)
  have ht : Tendsto (fun y : ℝ × ℝ => y - deck k) (𝓝 x) (𝓝 (γ j s)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by rw [hj, add_sub_cancel_right])
  filter_upwards [ht.eventually (h.eventually_exists_eq hF hc j s)] with y hy hyI
  obtain ⟨s', hs'⟩ := hy (by
    rw [sub_eq_add_neg, ← deck_neg, hF.apply_add_deck]
    exact le_antisymm hyI.2 hyI.1)
  have hyj : y = γ j s' + deck k := by rw [← hs', sub_add_cancel]
  constructor <;> rintro ⟨r, l, hr⟩
  · obtain rfl := h.eq_of_mem_of_mem hF hr hyj
    exact ⟨s, k, hj⟩
  · obtain rfl := h.eq_of_mem_of_mem hF hr hj
    exact ⟨s', k, hyj⟩

/-- Points of two lifts of a level link joined inside the level lie on the same lift. -/
theorem IsLevelLink.eq_of_slabJoined (hF : IsSlabMap F T) (hc : c ∈ T)
    (h : IsLevelLink F c L γ) {i j : Fin n} {s s' : ℝ}
    (hJ : SlabJoined (fun p => (F p).2) c c (γ i s) (γ j s')) : i = j := by
  have h1 := hJ.iff_of_eventually (P := fun x => ∃ r k, x = γ i r + deck k) (fun x l => ?_)
    fun x hx => h.eventually_mem_iff hF hc i hx
  · obtain ⟨r, k, hr⟩ := h1.1 ⟨s, 0, by rw [deck_zero, add_zero]⟩
    exact h.eq_of_mem_of_mem hF hr (by rw [deck_zero, add_zero] : γ j s' = γ j s' + deck 0)
  · constructor <;> rintro ⟨r, k, hr⟩
    · exact ⟨r, k - l, by rw [sub_eq_add_neg, deck_add, deck_neg, ← add_assoc, ← hr,
        add_neg_cancel_right]⟩
    · exact ⟨r, k + l, by rw [hr, deck_add, add_assoc]⟩

/-- A point of a lift of a level link is joined inside every slab containing the level to the
base point of the lift. -/
theorem IsLevelLink.slabJoined_of_mem (hF : IsSlabMap F T) (h : IsLevelLink F c L γ)
    (hab : c ∈ Icc a b) {i : Fin n} {x : ℝ × ℝ} {s : ℝ} {k : ℤ} (hx : x = γ i s + deck k) :
    SlabJoined (fun p => (F p).2) a b x (γ i 0) := by
  rw [hx, SlabJoined.add_deck_left_iff hF.isAnnulusHeight.apply_add_deck]
  exact h.slabJoined hab i s 0

end LevelLink

/-- A deck translate of a nondegenerate maximum is not a local minimum. -/
private theorem IsMaxAt.not_isLocalMin_add_deck (hg : IsAnnulusHeight g) {p : ℝ × ℝ}
    (h : IsMaxAt g p) (k : ℤ) : ¬ IsLocalMin g (p + deck k) := fun hmin => by
  refine h.not_isLocalMin (hg.contDiff.of_le (WithTop.coe_le_coe.2 le_top)) ?_
  have h1 := IsLocalMin.comp_continuous (g := fun x => x + deck k) (b := p) hmin
    (Continuous.continuousAt (by fun_prop))
  simpa only [Function.comp_def, hg.apply_add_deck] using h1

section Main

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {T : Set ℝ} {N m : ℕ}
  {t : Fin (N + 1) → ℝ} {c : Fin N → ℝ × ℝ}

/-- The colour of the points given by a choice of components of the levels: constant up to the
first level, constant on the components of the part above the last level, and the choice on the
levels. -/
private theorem exists_colour (hF : IsSlabMap F T) (ht : StrictMono t) (hN : 0 < N)
    (hmem : ∀ j, t j ∈ T)
    (hbot : ∀ p q, (F p).2 = t 0 → (F q).2 = t 0 →
      SlabJoined (fun p => (F p).2) (t 0) (t 0) p q)
    (htop : ∀ p q, (F p).2 = t (Fin.last N) → (F q).2 = t (Fin.last N) →
      SlabJoined (fun p => (F p).2) (t (Fin.last N)) 1 p q →
      SlabJoined (fun p => (F p).2) (t (Fin.last N)) (t (Fin.last N)) p q)
    (ht1 : t (Fin.last N) ≤ 1) {n : Fin (N + 1) → ℕ}
    {L : ∀ j, Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n j)}
    {γ : ∀ j, Fin (n j) → ℝ → ℝ × ℝ} (hL : ∀ j, IsLevelLink F (t j) (L j) (γ j))
    (S : ∀ j, Fin (n j) → Bool) :
    ∃ (v : Bool) (col : ℝ × ℝ → Bool), (∀ p (k : ℤ), col (p + deck k) = col p) ∧
      (∀ p, (F p).2 ≤ t 0 → col p = v) ∧
      (∀ p q, SlabJoined (fun p => (F p).2) (t (Fin.last N)) 1 p q → col p = col q) ∧
      ∀ j a s (k : ℤ), col (γ j a s + deck k) = S j a := by
  classical
  have hper := hF.isAnnulusHeight.apply_add_deck
  have h0N : t 0 < t (Fin.last N) := ht (Fin.lt_def.2 (by simpa using hN))
  have hone : ∀ a a', S 0 a = S 0 a' := fun a a' => congrArg (S 0) <|
    (hL 0).eq_of_slabJoined hF (hmem 0) (hbot _ _ ((hL 0).snd_apply a 0) ((hL 0).snd_apply a' 0))
  have huniq : ∀ {p : ℝ × ℝ} {a a'},
      SlabJoined (fun p => (F p).2) (t (Fin.last N)) 1 p (γ (Fin.last N) a 0) →
      SlabJoined (fun p => (F p).2) (t (Fin.last N)) 1 p (γ (Fin.last N) a' 0) → a = a' :=
    fun h h' => (hL _).eq_of_slabJoined hF (hmem _)
      (htop _ _ ((hL _).snd_apply _ 0) ((hL _).snd_apply _ 0) ((h.symm hper).trans hper h'))
  obtain ⟨M, hM⟩ : ∃ M : ∀ j, Fin (n j) → ℝ × ℝ → Prop, M = fun j a p =>
      (j = Fin.last N → SlabJoined (fun p => (F p).2) (t j) 1 p (γ j a 0)) ∧
        (j ≠ Fin.last N → ∃ s k, p = γ j a s + deck k) := ⟨_, rfl⟩
  have hlast : ∀ {p j a}, M j a p → t (Fin.last N) ≤ (F p).2 → j = Fin.last N := by
    intro p j a h hp
    by_contra hj
    rw [hM] at h
    obtain ⟨s, k, rfl⟩ := h.2 hj
    rw [hper, (hL j).snd_apply] at hp
    exact absurd (ht (lt_of_le_of_ne (Fin.le_last j) hj)) hp.not_gt
  have hMeq : ∀ {p j j' a a'}, M j a p → M j' a' p → S j a = S j' a' := by
    intro p j j' a a' h h'
    rcases le_or_gt (t (Fin.last N)) (F p).2 with hp | hp
    · obtain rfl := hlast h hp
      obtain rfl := hlast h' hp
      rw [hM] at h h'
      rw [huniq (h.1 rfl) (h'.1 rfl)]
    · rw [hM] at h h'
      have hne : ∀ {j a}, (j = Fin.last N →
          SlabJoined (fun p => (F p).2) (t j) 1 p (γ j a 0)) → j ≠ Fin.last N := by
        rintro j a h rfl
        obtain ⟨δ, -, hδ, hδ0, -⟩ := h rfl
        have := (hδ 0 (left_mem_Icc.2 zero_le_one)).1
        rw [hδ0] at this
        linarith
      obtain ⟨s, k, rfl⟩ := h.2 (hne h.1)
      obtain ⟨s', k', hk'⟩ := h'.2 (hne h'.1)
      have hjj : j = j' := ht.injective (by
        have h1 := congrArg (fun x => (F x).2) hk'
        simpa only [hper, (hL _).snd_apply] using h1)
      subst hjj
      rw [(hL j).eq_of_mem_of_mem hF rfl hk']
  obtain ⟨col, hcol⟩ : ∃ col : ℝ × ℝ → Bool, col = fun p => if (F p).2 ≤ t 0 then
      decide (∃ a, S 0 a = true) else decide (∃ j a, M j a p ∧ S j a = true) := ⟨_, rfl⟩
  have hval : ∀ {p j a}, ¬ (F p).2 ≤ t 0 → M j a p → col p = S j a := by
    intro p j a hp h
    simp only [hcol, if_neg hp]
    rcases hS : S j a with _ | _
    · simp only [decide_eq_false_iff_not]
      rintro ⟨j', a', h', hS'⟩
      rw [← hMeq h h', hS] at hS'
      exact Bool.false_ne_true hS'
    · simp only [decide_eq_true_eq]
      exact ⟨j, a, h, hS⟩
  refine ⟨decide (∃ a, S 0 a = true), col, fun p k => ?_, fun p hp => ?_, fun p q h => ?_,
    fun j a s k => ?_⟩
  · have hMk : ∀ j a, M j a (p + deck k) ↔ M j a p := fun j a => by
      simp only [hM, SlabJoined.add_deck_left_iff (g := fun p => (F p).2) hper]
      refine and_congr Iff.rfl (forall_congr' fun _ => ?_)
      constructor <;> rintro ⟨s, l, hl⟩
      · exact ⟨s, l - k, by rw [sub_eq_add_neg, deck_add, deck_neg, ← add_assoc, ← hl,
          add_neg_cancel_right]⟩
      · exact ⟨s, l + k, by rw [hl, deck_add, add_assoc]⟩
    simp only [hcol, hper, hMk]
  · simp only [hcol, if_pos hp]
  · have hends : ∀ {p q}, SlabJoined (fun p => (F p).2) (t (Fin.last N)) 1 p q →
        t (Fin.last N) ≤ (F p).2 := by
      rintro p q ⟨δ, -, hδ, hδ0, -⟩
      have := (hδ 0 (left_mem_Icc.2 zero_le_one)).1
      rwa [hδ0] at this
    have hMpq : ∀ {p q}, SlabJoined (fun p => (F p).2) (t (Fin.last N)) 1 p q →
        ∀ j a, M j a p → M j a q := by
      intro p q h j a hMp
      obtain rfl := hlast hMp (hends h)
      rw [hM] at hMp ⊢
      exact ⟨fun _ => (h.symm hper).trans hper (hMp.1 rfl), fun hne => absurd rfl hne⟩
    simp only [hcol, if_neg (h0N.trans_le (hends h)).not_ge,
      if_neg (h0N.trans_le (hends (h.symm hper))).not_ge]
    rw [decide_eq_decide]
    exact ⟨fun ⟨j, a, h1, h2⟩ => ⟨j, a, hMpq h j a h1, h2⟩,
      fun ⟨j, a, h1, h2⟩ => ⟨j, a, hMpq (h.symm hper) j a h1, h2⟩⟩
  · have hgp : (F (γ j a s + deck k)).2 = t j := by rw [hper, (hL j).snd_apply]
    by_cases hj : j = 0
    · subst hj
      simp only [hcol, if_pos hgp.le]
      rcases hS : S 0 a with _ | _
      · simp only [decide_eq_false_iff_not]
        rintro ⟨a', ha'⟩
        rw [hone a' a, hS] at ha'
        exact Bool.false_ne_true ha'
      · simp only [decide_eq_true_eq]
        exact ⟨a, hS⟩
    refine hval (by rw [hgp]; exact (ht (Fin.pos_of_ne_zero hj)).not_ge) ?_
    rw [hM]
    refine ⟨fun hl => ?_, fun _ => ⟨s, k, rfl⟩⟩
    exact (hL j).slabJoined_of_mem hF ⟨le_rfl, by subst hl; exact ht1⟩ rfl

/-- **The levels below maxima are joined.**  Let `F` be a slab map over a set of heights
containing `[t 0, t N]` whose height is a Morse height, with levels `0 < t 0 < ⋯ < t N < 1`,
exactly one critical point `c i` in each slab, none below `t 0` and the maxima `z l` above `t N`.
If any two points of the level `t 0` are joined inside the level, and two points of the level
`t N` which are joined above it are joined inside the level, then the circles of the levels are
joined through the slabs. -/
theorem IsMorseHeight.isJoined_of_maxima_above (hM : IsMorseHeight fun p => (F p).2)
    (hF : IsSlabMap F T) (hT : Icc (t 0) (t (Fin.last N)) ⊆ T) (ht : StrictMono t)
    (ht0 : 0 < t 0) (ht1 : t (Fin.last N) < 1)
    (hreg : ∀ j p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ≠ t j)
    (hc : ∀ i : Fin N, fderiv ℝ (fun p => (F p).2) (c i) = 0 ∧
      (F (c i)).2 ∈ Ioo (t i.castSucc) (t i.succ) ∧
      ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc (t i.castSucc) (t i.succ) →
        ∃ k : ℤ, p = c i + deck k)
    (hbelow : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → t 0 ≤ (F p).2) (z : Fin m → ℝ × ℝ)
    (hz : ∀ l, IsMaxAt (fun p => (F p).2) (z l) ∧ t (Fin.last N) < (F (z l)).2)
    (hzinj : ∀ l l' (k : ℤ), z l = z l' + deck k → l = l')
    (habove : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → t (Fin.last N) < (F p).2 →
      ∃ l, ∃ k : ℤ, p = z l + deck k)
    (hbot : ∀ p q, (F p).2 = t 0 → (F q).2 = t 0 →
      SlabJoined (fun p => (F p).2) (t 0) (t 0) p q)
    (htop : ∀ p q, (F p).2 = t (Fin.last N) → (F q).2 = t (Fin.last N) →
      SlabJoined (fun p => (F p).2) (t (Fin.last N)) 1 p q →
      SlabJoined (fun p => (F p).2) (t (Fin.last N)) (t (Fin.last N)) p q) :
    IsSlabChain.IsJoined (fun _ => F) t c := by
  intro n L γ γ' hL hL' R hR hleft hright S hS
  simp only at hR hleft hright hL'
  have hmem : ∀ j, t j ∈ T := fun j =>
    hT ⟨ht.monotone (Fin.zero_le j), ht.monotone (Fin.le_last j)⟩
  have hg : IsAnnulusHeight fun p => (F p).2 := hF.isAnnulusHeight
  have hper := hg.apply_add_deck
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro j a j' a'
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j' = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (S 0) ((hL 0).eq_of_slabJoined hF (hmem 0)
      (hbot _ _ ((hL 0).snd_apply a 0) ((hL 0).snd_apply a' 0)))
  obtain ⟨v, col, hdeck, hlow, hhigh, hlev⟩ :=
    exists_colour hF ht hN hmem hbot htop ht1.le hL S
  suffices key : ∀ j a, S j a = v from fun j a j' a' => (key j a).trans (key j' a').symm
  obtain ⟨oin, oout, s, hs, d, hd, hleftslab, hrightslab⟩ :=
    hM.exists_slicing_of_maxima_above hg (by omega) ht ht0 ht1 hreg hc hbelow z hz hzinj habove
  have hC1 : ContDiff ℝ 1 fun p => (F p).2 := hg.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hstrip : ∀ {u w : ℝ}, 0 ≤ u → w ≤ 1 → ∀ x, (F x).2 ∈ Icc u w → x.2 ∈ Icc (0 : ℝ) 1 :=
    fun hu hw x hx => hg.snd_mem_Icc_of_mem ⟨hu.trans hx.1, hx.2.trans hw⟩
  have hreach : ∀ {u w : ℝ}, 0 ≤ u → w ≤ 1 →
      (∀ x, fderiv ℝ (fun p => (F p).2) x = 0 → (F x).2 ∉ Icc u w) →
      ∀ p, (F p).2 ∈ Icc u w →
        (∃ q, (F q).2 = w ∧ SlabJoined (fun p => (F p).2) u w p q) ∧
        ∃ q, (F q).2 = u ∧ SlabJoined (fun p => (F p).2) u w p q := by
    intro u w hu hw hno p hp
    have hne : ∀ x, fderiv ℝ (fun p => (F p).2) x = 0 → (F x).2 ≠ u ∧ (F x).2 ≠ w := fun x hx =>
      ⟨fun h => hno x hx ⟨h.ge, h.le.trans (hp.1.trans hp.2)⟩,
        fun h => hno x hx ⟨(hp.1.trans hp.2).trans h.ge, h.le⟩⟩
    constructor
    · rcases exists_slabJoined_right hC1 hper (hstrip hu hw) hne hp with h | ⟨q, hq, -, hqI, -⟩
      · exact h
      · exact absurd (Ioo_subset_Icc_self hqI) (hno q hq)
    · rcases exists_slabJoined_left hC1 hper (hstrip hu hw) hne hp with h | ⟨q, hq, -, hqI, -⟩
      · exact h
      · exact absurd (Ioo_subset_Icc_self hqI) (hno q hq)
  have h0 : ∀ i, 0 ≤ s.level i := fun i => (s.level_mem_Icc i).1
  have h1 : ∀ i, s.level i ≤ 1 := fun i => (s.level_mem_Icc i).2
  have hlt : ∀ i : Fin s.slabs, s.level i.castSucc ≤ s.level i.succ :=
    fun i => (s.strictMono_level (Fin.castSucc_lt_succ (i := i))).le
  obtain ⟨I, hI⟩ : ∃ I : Fin N → Fin s.slabs, I = fun k => Fin.cast hs.symm (Fin.castAdd m k) :=
    ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Fin m → Fin s.slabs, J = fun l => Fin.cast hs.symm (Fin.natAdd N l) :=
    ⟨_, rfl⟩
  have hdI : ∀ k, d (I k) = c k := fun k => by rw [hI]; exact (hleftslab k).1
  have hlo : ∀ k, s.level (I k).castSucc ≤ t k.castSucc := fun k => by
    rw [hI]; exact (hleftslab k).2.1
  have hhi : ∀ k, t k.succ ≤ s.level (I k).succ := fun k => by rw [hI]; exact (hleftslab k).2.2.1
  have hlo' : ∀ k, s.level (I k).castSucc = t k.castSucc ∨ (k : ℕ) = 0 := fun k => by
    rw [hI]; exact (hleftslab k).2.2.2.1
  have hhi' : ∀ k, s.level (I k).succ = t k.succ ∨ (k : ℕ) + 1 = N := fun k => by
    rw [hI]; exact (hleftslab k).2.2.2.2
  have hmax : ∀ l, IsMaxAt (fun p => (F p).2) (d (J l)) := fun l => by
    rw [hJ]; exact (hrightslab l).1
  have habv : ∀ l, t (Fin.last N) ≤ s.level (J l).castSucc := fun l => by
    rw [hJ]; exact (hrightslab l).2 hN
  have hcases : ∀ i, (∃ k, i = I k) ∨ ∃ l, i = J l := by
    intro i
    obtain ⟨j, rfl⟩ : ∃ j, i = Fin.cast hs.symm j := ⟨Fin.cast hs i, by simp⟩
    rw [hI, hJ]
    induction j using Fin.addCases with
    | left k => exact Or.inl ⟨k, rfl⟩
    | right l => exact Or.inr ⟨l, rfl⟩
  -- the parts of a slab outside the given one have no critical point
  have hno : ∀ k x, fderiv ℝ (fun p => (F p).2) x = 0 →
      (F x).2 ∈ Icc (s.level (I k).castSucc) (s.level (I k).succ) →
      (F x).2 ∈ Ioo (t k.castSucc) (t k.succ) := by
    intro k x hx hxI
    obtain ⟨l, rfl⟩ := (hd (I k)).2.2 x hx hxI
    rw [hdI, hper]
    exact (hc k).2.1
  have hnolo : ∀ k x, fderiv ℝ (fun p => (F p).2) x = 0 →
      (F x).2 ∉ Icc (s.level (I k).castSucc) (t k.castSucc) := fun k x hx hxI =>
    (hno k x hx
      ⟨hxI.1, hxI.2.trans ((ht (Fin.castSucc_lt_succ (i := k))).le.trans (hhi k))⟩).1.not_ge hxI.2
  have hnohi : ∀ k x, fderiv ℝ (fun p => (F p).2) x = 0 →
      (F x).2 ∉ Icc (t k.succ) (s.level (I k).succ) := fun k x hx hxI =>
    (hno k x hx ⟨((hlo k).trans (ht (Fin.castSucc_lt_succ (i := k))).le).trans hxI.1,
      hxI.2⟩).2.not_ge hxI.1
  -- the colour is constant inside these parts
  have hlevel : ∀ j p q, SlabJoined (fun p => (F p).2) (t j) (t j) p q → col p = col q := by
    intro j p q h
    refine Bool.eq_iff_iff.2 (h.iff_of_eventually (P := fun x => col x = true)
      (fun x k => by rw [hdeck]) fun x hx => ?_)
    obtain ⟨a, r, k, hr⟩ := (hL j).surj x (le_antisymm hx.2 hx.1)
    filter_upwards [(hL j).eventually_mem_iff hF (hmem j) a hx] with y hy hyI
    obtain ⟨r', k', hr'⟩ := (hy hyI).2 ⟨r, k, hr⟩
    rw [hr', hr, hlev, hlev]
  have hcollo : ∀ k p q, SlabJoined (fun p => (F p).2) (s.level (I k).castSucc) (t k.castSucc) p q
      → col p = col q := by
    intro k p q h
    rcases hlo' k with he | he
    · rw [he] at h
      exact hlevel _ p q h
    · have hk : t k.castSucc = t 0 := congrArg t (Fin.ext (by simpa using he))
      have hle : ∀ {p q}, SlabJoined (fun p => (F p).2) (s.level (I k).castSucc) (t k.castSucc)
          p q → (F p).2 ≤ t 0 := by
        rintro p q ⟨δ, -, hδ, hδ0, -⟩
        have := (hδ 0 (left_mem_Icc.2 zero_le_one)).2
        rwa [hδ0, hk] at this
      rw [hlow p (hle h), hlow q (hle (h.symm hper))]
  have hcolhi : ∀ k p q, SlabJoined (fun p => (F p).2) (t k.succ) (s.level (I k).succ) p q
      → col p = col q := by
    intro k p q h
    rcases hhi' k with he | he
    · rw [he] at h
      exact hlevel _ p q h
    · exact hhigh p q (h.mono (congrArg t (Fin.ext (by simpa using he) :
        k.succ = Fin.last N)).ge (h1 _))
  -- a point of each circle, and the colour of the circle
  have hrep : ∀ i (a : Fin (s.count i)), ∃ p : ℝ × ℝ, (F p).2 = s.level i ∧
      annulusPoint p ∈ s.circle i a := by
    intro i a
    obtain ⟨w, hw⟩ := s.nonempty_circle i a
    refine ⟨annulusLift 0 w, ?_, by rw [annulusPoint_annulusLift]; exact hw⟩
    rw [← hg.annulusFun_eq 0 w]
    exact s.circle_subset_preimage i a hw
  choose rep hrep hrep' using hrep
  have hcirc : ∀ i a p, (F p).2 = s.level i → annulusPoint p ∈ s.circle i a →
      col p = col (rep i a) := by
    intro i a p hp hpa
    refine Bool.eq_iff_iff.2 (hg.iff_of_mem_connectedComponentIn (h0 i) (h1 i)
      (P := fun x => col x = true) (fun x k => by rw [hdeck]) ?_
      ⟨(hrep i a).ge, (hrep i a).le⟩ ⟨hp.ge, hp.le⟩ ?_)
    · have hgood : s.level i ≤ t 0 ∨ t (Fin.last N) ≤ s.level i ∨ ∃ j, s.level i = t j := by
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact Or.inl (s.level_zero.trans_le ht0.le)
        rcases hcases i' with ⟨k, rfl⟩ | ⟨l, rfl⟩
        · rcases hhi' k with he | he
          · exact Or.inr (Or.inr ⟨_, he⟩)
          · refine Or.inr (Or.inl ?_)
            rw [← congrArg t (Fin.ext (by simpa using he) : k.succ = Fin.last N)]
            exact hhi k
        · exact Or.inr (Or.inl ((habv l).trans (hlt _)))
      intro x hx
      have hxe : (F x).2 = s.level i := le_antisymm hx.2 hx.1
      rcases hgood with hle | hge | ⟨j, hj⟩
      · refine Eventually.of_forall fun y hy => ?_
        rw [hlow x (hxe.trans_le hle), hlow y (hy.2.trans hle)]
      · have hreg1 : ∀ x, fderiv ℝ (fun p => (F p).2) x = 0 →
            (F x).2 ≠ t (Fin.last N) ∧ (F x).2 ≠ 1 := fun x hx =>
          ⟨hreg _ x hx, (hg.mem_Ioo x.1 x.2 (hg.snd_mem_Ioo_of_fderiv_eq_zero hx).1
            (hg.snd_mem_Ioo_of_fderiv_eq_zero hx).2).2.ne⟩
        filter_upwards [eventually_slabJoined hC1 hper ht1 hreg1
          ⟨hge.trans hxe.ge, hxe.le.trans (h1 i)⟩] with y hy hyI
        rw [hhigh x y (hy ⟨hge.trans hyI.1, hyI.2.trans (h1 i)⟩)]
      · rw [hj] at hx
        obtain ⟨a, r, k, hr⟩ := (hL j).surj x (le_antisymm hx.2 hx.1)
        filter_upwards [(hL j).eventually_mem_iff hF (hmem j) a hx] with y hy hyI
        rw [hj] at hyI
        obtain ⟨r', k', hr'⟩ := (hy hyI).2 ⟨r, k, hr⟩
        rw [hr', hr, hlev, hlev]
    · rw [Icc_self]
      rw [s.circle_eq_connectedComponentIn i a (hrep' i a)] at hpa
      exact hpa
  -- the components of the slabs at the two levels
  have hcc : ∀ i, ∀ {p q : ℝ × ℝ},
      SlabJoined (fun p => (F p).2) (s.level (Fin.castSucc i)) (s.level i.succ) p q →
      connectedComponentIn (s.slab i) (annulusPoint p) =
        connectedComponentIn (s.slab i) (annulusPoint q) := fun i _ _ h =>
    connectedComponentIn_eq (h.annulusPoint_mem_connectedComponentIn hg (h0 _) (h1 _))
  have hmemcc : ∀ i, ∀ {p q : ℝ × ℝ},
      SlabJoined (fun p => (F p).2) (s.level (Fin.castSucc i)) (s.level i.succ) p q →
      annulusPoint q ∈ connectedComponentIn (s.slab i) (annulusPoint p) := fun i _ _ h =>
    h.annulusPoint_mem_connectedComponentIn hg (h0 _) (h1 _)
  have hfun : ∀ {p : ℝ × ℝ} i, (F p).2 = s.level i →
      (hM.adaptedMorseFunction hg).toFun (annulusPoint p) = s.level i := fun {p} i hp => by
    rw [hM.adaptedMorseFunction_toFun, hg.annulusFun_annulusPoint (hstrip (h0 i) (h1 i) p
      ⟨hp.ge, hp.le⟩)]
    exact hp
  -- the lifts of the upper levels
  have hsucc : ∀ (k : Fin N) b, col (γ' k b 0) = S k.succ b := by
    intro k b
    obtain ⟨l, hl⟩ := hF.exists_eq_add_deck
      (p := γ' k b 0) (q := γ k.succ b 0) (by rw [(hL' k).snd_apply]; exact hmem _)
      (((hL' k).apply b 0).trans ((hL k.succ).apply b 0).symm)
    rw [hl, hlev]
  have hfinal := s.eq_of_relation
    (fun i a b => s.incoming i a = s.outgoing i b ∧
      col (rep i.castSucc a) = col (rep i.succ b))
    (fun i a b h => h.1)
    (fun i a => by
      suffices h : (∃ q, (F q).2 = s.level i.succ ∧ SlabJoined (fun p => (F p).2)
          (s.level i.castSucc) (s.level i.succ) (rep _ a) q ∧ col (rep _ a) = col q) ∨
          ∃ q, IsMaxAt (fun p => (F p).2) q ∧ SlabJoined (fun p => (F p).2)
            (s.level i.castSucc) (s.level i.succ) (rep _ a) q by
        rcases h with ⟨q, hq, hJ', hcol⟩ | ⟨q, hq, hJ'⟩
        · obtain ⟨b, hb⟩ := s.exists_mem_circle i.succ (hfun i.succ hq)
          refine Or.inl ⟨b, ?_, hcol.trans (hcirc _ b q hq hb)⟩
          rw [s.incoming_eq_connectedComponentIn i a (hrep' _ a),
            s.outgoing_eq_connectedComponentIn i b hb]
          exact hcc i hJ'
        · refine Or.inr ⟨annulusPoint q, (hM.isCriticalPoint_annulusPoint hg hq.1).1,
            (hM.isMaxAt_iff_morseIndex hg hq.1).1 hq, ?_⟩
          rw [s.incoming_eq_connectedComponentIn i a (hrep' _ a)]
          exact hmemcc i hJ'
      rcases hcases i with ⟨k, rfl⟩ | ⟨l, rfl⟩
      · obtain ⟨⟨p, hp, hJp⟩, -⟩ := hreach (h0 _) (((ht.monotone (Fin.le_last _))).trans ht1.le)
          (hnolo k) (rep _ a) ⟨(hrep _ a).ge, (hrep _ a).trans_le (hlo k)⟩
        obtain ⟨α, r, l, hr⟩ := (hL k.castSucc).surj p hp
        have hmid := (ht (Fin.castSucc_lt_succ (i := k))).le
        have hJα : SlabJoined (fun p => (F p).2) (s.level (I k).castSucc) (s.level (I k).succ)
            (rep _ a) (γ k.castSucc α 0) :=
          (hJp.mono le_rfl (hmid.trans (hhi k))).trans hper
            ((hL k.castSucc).slabJoined_of_mem hF ⟨hlo k, hmid.trans (hhi k)⟩ hr)
        rcases hleft k α with ⟨β, hβ⟩ | ⟨hmaxk, hJk⟩
        · obtain ⟨⟨q, hq, hJq⟩, -⟩ := hreach ((h0 _).trans ((hlo k).trans hmid)) (h1 _)
            (hnohi k) (γ' k β 0) ⟨((hL' k).snd_apply β 0).ge,
              ((hL' k).snd_apply β 0).trans_le (hhi k)⟩
          refine Or.inl ⟨q, hq, (hJα.trans hper ((hR k α β hβ).mono (hlo k) (hhi k))).trans hper
            (hJq.mono ((hlo k).trans hmid) le_rfl), ?_⟩
          rw [hcollo k _ _ hJp, hr, hlev, hS k α β hβ, ← hsucc k β, hcolhi k _ _ hJq]
        · exact Or.inr ⟨c k, hmaxk, hJα.trans hper ((hJk.mono (hlo k) (hhi k)).symm hper)⟩
      · have hne : ∀ x, fderiv ℝ (fun p => (F p).2) x = 0 →
            (F x).2 ≠ s.level (J l).castSucc ∧ (F x).2 ≠ s.level (J l).succ :=
          fun x hx => ⟨hM.ne_level hg s _ hx, hM.ne_level hg s _ hx⟩
        rcases exists_slabJoined_right hC1 hper (hstrip (h0 _) (h1 _)) hne
            (p := rep _ a) ⟨(hrep _ a).ge, (hrep _ a).trans_le (hlt _)⟩ with
          ⟨q, hq, hJq⟩ | ⟨q, hq0, -, hqI, hJq⟩
        · exact Or.inl ⟨q, hq, hJq, hhigh _ _ (hJq.mono (habv l) (h1 _))⟩
        · obtain ⟨k, rfl⟩ := (hd (J l)).2.2 q hq0 (Ioo_subset_Icc_self hqI)
          refine Or.inr ⟨d (J l), hmax l, ?_⟩
          have h' := hJq.add_deck_right (-k)
          rwa [deck_neg, add_neg_cancel_right] at h')
    (fun i b => by
      suffices h : (∃ p, (F p).2 = s.level i.castSucc ∧ SlabJoined (fun p => (F p).2)
          (s.level i.castSucc) (s.level i.succ) (rep _ b) p ∧ col p = col (rep _ b)) ∨
          ∃ q, IsMinAt (fun p => (F p).2) q ∧ SlabJoined (fun p => (F p).2)
            (s.level i.castSucc) (s.level i.succ) (rep _ b) q by
        rcases h with ⟨p, hp, hJ', hcol⟩ | ⟨q, hq, hJ'⟩
        · obtain ⟨a, ha⟩ := s.exists_mem_circle i.castSucc (hfun i.castSucc hp)
          refine Or.inl ⟨a, ?_, (hcirc _ a p hp ha).symm.trans hcol⟩
          rw [s.incoming_eq_connectedComponentIn i a ha,
            s.outgoing_eq_connectedComponentIn i b (hrep' _ b)]
          exact (hcc i hJ').symm
        · refine Or.inr ⟨annulusPoint q, (hM.isCriticalPoint_annulusPoint hg hq.1).1,
            (hM.isMinAt_iff_morseIndex hg hq.1).1 hq, ?_⟩
          rw [s.outgoing_eq_connectedComponentIn i b (hrep' _ b)]
          exact hmemcc i hJ'
      rcases hcases i with ⟨k, rfl⟩ | ⟨l, rfl⟩
      · have hmid := (ht (Fin.castSucc_lt_succ (i := k))).le
        obtain ⟨-, ⟨q, hq, hJq⟩⟩ := hreach ((h0 _).trans ((hlo k).trans hmid)) (h1 _)
          (hnohi k) (rep _ b) ⟨(hhi k).trans (hrep _ b).ge, (hrep _ b).le⟩
        obtain ⟨β, r, l, hr⟩ := (hL' k).surj q hq
        have hJβ : SlabJoined (fun p => (F p).2) (s.level (I k).castSucc) (s.level (I k).succ)
            (rep _ b) (γ' k β 0) :=
          (hJq.mono ((hlo k).trans hmid) le_rfl).trans hper
            ((hL' k).slabJoined_of_mem hF ⟨(hlo k).trans hmid, hhi k⟩ hr)
        have hcolβ : col (rep _ b) = S k.succ β := by
          rw [hcolhi k _ _ hJq, ← hsucc k β]
          exact hlevel k.succ _ _ ((hL' k).slabJoined_of_mem hF ⟨le_rfl, le_rfl⟩ hr)
        rcases hright k β with ⟨α, hα⟩ | ⟨hmink, hJk⟩
        · obtain ⟨-, ⟨p, hp, hJp⟩⟩ := hreach (h0 _) ((ht.monotone (Fin.le_last _)).trans ht1.le)
            (hnolo k) (γ k.castSucc α 0) ⟨(hlo k).trans ((hL k.castSucc).snd_apply α 0).ge,
              ((hL k.castSucc).snd_apply α 0).le⟩
          refine Or.inl ⟨p, hp, (hJβ.trans hper (((hR k α β hα).mono (hlo k) (hhi k)).symm
            hper)).trans hper (hJp.mono le_rfl (hmid.trans (hhi k))), ?_⟩
          rw [← hcollo k _ _ hJp, hcolβ, ← hS k α β hα]
          simpa only [deck_zero, add_zero] using hlev k.castSucc α 0 0
        · exact Or.inr ⟨c k, hmink, hJβ.trans hper ((hJk.mono (hlo k) (hhi k)).symm hper)⟩
      · have hne : ∀ x, fderiv ℝ (fun p => (F p).2) x = 0 →
            (F x).2 ≠ s.level (J l).castSucc ∧ (F x).2 ≠ s.level (J l).succ :=
          fun x hx => ⟨hM.ne_level hg s _ hx, hM.ne_level hg s _ hx⟩
        rcases exists_slabJoined_left hC1 hper (hstrip (h0 _) (h1 _)) hne
            (p := rep _ b) ⟨(hlt _).trans (hrep _ b).ge, (hrep _ b).le⟩ with
          ⟨p, hp, hJp⟩ | ⟨q, hq0, hloc, hqI, -⟩
        · exact Or.inl ⟨p, hp, hJp, (hhigh _ _ (hJp.mono (habv l) (h1 _))).symm⟩
        · obtain ⟨k, rfl⟩ := (hd (J l)).2.2 q hq0 (Ioo_subset_Icc_self hqI)
          exact absurd hloc ((hmax l).not_isLocalMin_add_deck hg k))
    (fun i a => col (rep i a)) (fun i a b h => h.2)
  -- reading back
  have hconst : ∀ i p, (F p).2 = s.level i → col p = v := by
    intro i p hp
    obtain ⟨a, ha⟩ := s.exists_mem_circle i (hfun i hp)
    obtain ⟨a₀, ha₀⟩ := s.exists_mem_circle 0 (hfun (p := (0, 0)) 0
      (((hg.apply_eq_zero_iff _).2 rfl).trans s.level_zero.symm))
    rw [hcirc i a p hp ha, hfinal i a 0 a₀,
      hlow _ (((hrep 0 a₀).trans s.level_zero).trans_le ht0.le)]
  intro j a
  have hja : col (γ j a 0) = S j a := by
    simpa only [deck_zero, add_zero] using hlev j a 0 0
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rw [← hja, hlow _ ((hL 0).snd_apply a 0).le]
  · obtain ⟨⟨q, hq, hJq⟩, -⟩ := hreach
      ((h0 _).trans ((hlo k).trans (ht (Fin.castSucc_lt_succ (i := k))).le)) (h1 _) (hnohi k)
      (γ k.succ a 0) ⟨((hL k.succ).snd_apply a 0).ge,
        ((hL k.succ).snd_apply a 0).trans_le (hhi k)⟩
    rw [← hja, hcolhi k _ _ hJq, hconst _ q hq]

open Classical in
/-- **The signed count of the critical points below maxima.**  With one critical point `c i` in
each slab, none below the first level and `m` maxima above the last one, the signed count of the
`c i` is `-m`. -/
theorem IsMorseHeight.euler_of_maxima_above (hM : IsMorseHeight fun p => (F p).2)
    (hg : IsAnnulusHeight fun p => (F p).2) (ht : StrictMono t)
    (ht0 : 0 < t 0) (ht1 : t (Fin.last N) < 1)
    (hreg : ∀ j p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ≠ t j)
    (hc : ∀ i : Fin N, fderiv ℝ (fun p => (F p).2) (c i) = 0 ∧
      (F (c i)).2 ∈ Ioo (t i.castSucc) (t i.succ) ∧
      ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc (t i.castSucc) (t i.succ) →
        ∃ k : ℤ, p = c i + deck k)
    (hbelow : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → t 0 ≤ (F p).2) (z : Fin m → ℝ × ℝ)
    (hz : ∀ l, IsMaxAt (fun p => (F p).2) (z l) ∧ t (Fin.last N) < (F (z l)).2)
    (hzinj : ∀ l l' (k : ℤ), z l = z l' + deck k → l = l')
    (habove : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → t (Fin.last N) < (F p).2 →
      ∃ l, ∃ k : ℤ, p = z l + deck k) :
    IsSlabChain.euler (fun _ => F) c = -(m : ℤ) := by
  rcases Nat.eq_zero_or_pos (N + m) with h | h
  · obtain ⟨rfl, rfl⟩ : N = 0 ∧ m = 0 := by omega
    simp [IsSlabChain.euler]
  obtain ⟨oin, oout, s, hs, d, hd, hleftslab, hrightslab⟩ :=
    hM.exists_slicing_of_maxima_above hg h ht ht0 ht1 hreg hc hbelow z hz hzinj habove
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ → ℤ, w = fun p => if IsSaddleAt (fun p => (F p).2) p then -1
      else if IsMinAt (fun p => (F p).2) p ∨ IsMaxAt (fun p => (F p).2) p then 1 else 0 :=
    ⟨_, rfl⟩
  have hsum : ∑ i, w (d i) = 0 := by
    have hw' : ∀ p, w p = ((if IsMinAt (fun p => (F p).2) p then 1 else 0) +
        (if IsMaxAt (fun p => (F p).2) p then 1 else 0)) -
          (if IsSaddleAt (fun p => (F p).2) p then 1 else 0) := by
      intro p
      rw [hw]
      by_cases hs' : IsSaddleAt (fun p => (F p).2) p
      · simp [hs', hs'.not_isMinAt, hs'.not_isMaxAt]
      by_cases hmin : IsMinAt (fun p => (F p).2) p
      · simp [hs', hmin, hmin.not_isMaxAt]
      · simp [hs', hmin]
    have hcard := hM.card_isMinAt_add_card_isMaxAt hg s (Or.inl hd)
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    simp only [hw', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole]
    omega
  rw [← Fintype.sum_equiv (finCongr hs.symm) (fun i => w (d (Fin.cast hs.symm i)))
    (fun i => w (d i)) (fun i => rfl), Fin.sum_univ_add] at hsum
  have hright' : ∑ l : Fin m, w (d (Fin.cast hs.symm (Fin.natAdd N l))) = m := by
    rw [Finset.sum_congr rfl fun l _ => show w (d (Fin.cast hs.symm (Fin.natAdd N l))) = 1 by
      have hl := (hrightslab l).1
      have hn : ¬ IsSaddleAt (fun p => (F p).2) (d (Fin.cast hs.symm (Fin.natAdd N l))) :=
        fun h' => h'.not_isMaxAt hl
      rw [hw]
      simp [hn, hl]]
    simp
  have hleft' : ∑ i : Fin N, w (d (Fin.cast hs.symm (Fin.castAdd m i))) =
      IsSlabChain.euler (fun _ => F) c := by
    rw [IsSlabChain.euler]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hleftslab i).1, hw]
  omega

end Main

end Knot
