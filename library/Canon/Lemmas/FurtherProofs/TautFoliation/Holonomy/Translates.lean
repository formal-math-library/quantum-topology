/-
Translates of an interval that accumulate give a fixed point that attracts.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Holonomy.IntervalInduction
import Mathlib.Algebra.Order.Group.End

/-!
# Translates of intervals

A group acts by automorphisms on a leaf order, and `K` is a minimal set of the action.  If an
interval contains arbitrarily many disjoint translates of one interval that meets `K`, then some
element of the group fixes a point `b` of `K` and moves all points on one side near `b` towards `b`,
and `K` accumulates at `b` on this side.

## Main definitions

* `IsMinimalAction ρ K`: the set `K` is closed, invariant, and every orbit in it is dense in it.
* `HasAttractingPoint ρ K`: some element attracts towards a fixed point that `K` approaches.
* `HasTranslates ρ a b n x y`: between `x` and `y` lie `n` disjoint translates of the interval from
  `a` to `b`.

## Main results

* `IsMinimalAction.hasAttractingPoint_of_forall`
-/

open FurtherProofs.GraphManifold

namespace FurtherProofs.TautFoliation

variable {L G : Type*} [PartialOrder L] [Group G] {ρ : G →* (L ≃o L)} {K : Set L}
  {a a' b b' k p x x' y y' z : L} {m n : ℕ}

/-- The set `K` of points is *minimal* for the action `ρ`: it is invariant, it contains the limits
of its points from both sides, and every orbit in `K` comes close to every point of `K`. -/
structure IsMinimalAction (ρ : G →* (L ≃o L)) (K : Set L) : Prop where
  map_mem : ∀ g, ∀ k ∈ K, ρ g k ∈ K
  exists_lt_lt : ∀ {k m x y : L}, k ∈ K → m ∈ K → x < m → m < y → ∃ g, x < ρ g k ∧ ρ g k < y
  mem_of_gt : ∀ {p y : L}, p < y → (∀ v, p < v → v ≤ y → ∃ k ∈ K, p < k ∧ k < v) → p ∈ K
  mem_of_lt : ∀ {x p : L}, x < p → (∀ u, x ≤ u → u < p → ∃ k ∈ K, u < k ∧ k < p) → p ∈ K

/-- Some element of the group fixes a point `b` of `K` and moves the points from a point `k` of `K`
on towards `b`, on one side of `b`. -/
def HasAttractingPoint (ρ : G →* (L ≃o L)) (K : Set L) : Prop :=
  ∃ g, ∃ b ∈ K, ∃ k ∈ K, ρ g b = b ∧
    (k < b ∧ (∀ t, k ≤ t → t < b → t < ρ g t) ∨ b < k ∧ ∀ t, b < t → t ≤ k → ρ g t < t)

/-! ### The opposite order -/

/-- The action on the opposite order. -/
def dualAction (ρ : G →* (L ≃o L)) : G →* (Lᵒᵈ ≃o Lᵒᵈ) where
  toFun g := (ρ g).dual
  map_one' := by
    rw [map_one]
    rfl
  map_mul' g h := by
    rw [map_mul]
    rfl

open OrderDual in
theorem IsMinimalAction.dual (h : IsMinimalAction ρ K) :
    IsMinimalAction (dualAction ρ) (ofDual ⁻¹' K) where
  map_mem g k hk := h.map_mem g (ofDual k) hk
  exists_lt_lt hk hm h1 h2 := (h.exists_lt_lt hk hm h2 h1).imp fun _ h => h.symm
  mem_of_gt hp hv := h.mem_of_lt hp fun u h1 h2 => (hv u h2 h1).imp fun _ h => ⟨h.1, h.2.symm⟩
  mem_of_lt hp hv := h.mem_of_gt hp fun u h1 h2 => (hv u h2 h1).imp fun _ h => ⟨h.1, h.2.symm⟩

open OrderDual in
theorem HasAttractingPoint.of_dual (h : HasAttractingPoint (dualAction ρ) (ofDual ⁻¹' K)) :
    HasAttractingPoint ρ K := by
  obtain ⟨g, b, hb, k, hk, h1, h2⟩ := h
  exact ⟨g, b, hb, k, hk, h1, h2.symm.imp (fun h => ⟨h.1, fun t h1 h2 => h.2 t h2 h1⟩)
    fun h => ⟨h.1, fun t h1 h2 => h.2 t h2 h1⟩⟩

/-! ### Fixed points -/

section Fixed

variable [IsLeafOrder L]

/-- A map of an interval to itself that moves the lower end up moves all points below its lowest
fixed point up. -/
theorem exists_fixed (f : L ≃o L) (hab : a < b) (ha : a < f a) (hb : f b ≤ b) :
    ∃ c, a < c ∧ c ≤ b ∧ f c = c ∧ ∀ t, a ≤ t → t < c → t < f t := by
  obtain ⟨c, hc, hS⟩ := LeafOrder.exists_sup (x := a) (y := b)
    (S := {t ∈ Set.Icc a b | ∀ s, a ≤ s → s ≤ t → s < f s})
    ⟨a, ⟨le_rfl, hab.le⟩, fun s h1 h2 => le_antisymm h2 h1 ▸ ha⟩ (Set.sep_subset _ _)
  have hlt : ∀ t, a ≤ t → t < c → t < f t := fun t hat htc => by
    have ht : t ∈ Set.Icc a b := ⟨hat, htc.le.trans hc.2⟩
    have h1 := mt (hS t ht).2 htc.not_ge
    push Not at h1
    obtain ⟨s, ⟨hs, hs'⟩, hst⟩ := h1
    exact hs' t hat ((LeafOrder.cmp_of_mem_Icc hs ht).resolve_left hst)
  have hfc : f c ∈ Set.Icc a b := ⟨ha.le.trans (f.monotone hc.1), (f.monotone hc.2).trans hb⟩
  have hc' : f c = c := by
    rcases LeafOrder.cmp_of_mem_Icc hfc hc with h | h
    · refine h.eq_or_lt.resolve_right fun h => ?_
      have h1 := mt (hS _ hfc).2 h.not_ge
      push Not at h1
      obtain ⟨s, ⟨hs, hs'⟩, hsc⟩ := h1
      have h2 : s ≤ c := (hS c hc).1 le_rfl s ⟨hs, hs'⟩
      exact hsc ((hs' s hs.1 le_rfl).le.trans (f.monotone h2))
    · refine (h.eq_or_lt.resolve_right fun h => ?_).symm
      have hcb : c < b := h.trans_le hfc.2
      obtain ⟨t, hct, htf⟩ := exists_between h
      have ht : t ∈ Set.Icc a b := ⟨hc.1.trans hct.le, htf.le.trans hfc.2⟩
      refine hct.not_ge ((hS c hc).1 le_rfl t ⟨ht, fun s has hst => ?_⟩)
      rcases LeafOrder.cmp_of_mem_Icc (x := a) (y := b) ⟨has, hst.trans ht.2⟩ hc with h' | h'
      · obtain rfl | h' := h'.eq_or_lt
        exacts [h, hlt s has h']
      · exact hst.trans_lt (htf.trans_le (f.monotone h'))
  refine ⟨c, hc.1.lt_of_ne ?_, hc.2, hc', hlt⟩
  rintro rfl
  exact ha.ne' hc'

/-- Points that are moved towards a fixed point come close to it. -/
theorem IsMinimalAction.mem_of_fixed (hK : IsMinimalAction ρ K) {g : G} (hk : k ∈ K) (hkb : k < b)
    (hb : ρ g b = b) (h : ∀ t, k ≤ t → t < b → t < ρ g t) : b ∈ K := by
  refine hK.mem_of_lt hkb fun u hku hub => ?_
  by_contra! h'
  have hs : ∀ (n : ℕ) t, ρ (g ^ (n + 1)) t = ρ g (ρ (g ^ n) t) := fun n t => by
    rw [pow_succ', map_mul]
    rfl
  have hn : ∀ n : ℕ, ρ (g ^ n) k ∈ K ∧ k ≤ ρ (g ^ n) k ∧ ρ (g ^ n) k < b := fun n => by
    induction n with
    | zero => simpa using ⟨hk, hkb⟩
    | succ n ih =>
      rw [hs]
      exact ⟨hK.map_mem g _ ih.1, ih.2.1.trans (h _ ih.2.1 ih.2.2).le,
        ((ρ g).strictMono ih.2.2).trans_eq hb⟩
  have hu : u ∈ Set.Icc k b := ⟨hku, hub.le⟩
  obtain ⟨d, hd, hS⟩ := LeafOrder.exists_sup (x := k) (y := b)
    (S := Set.range fun n : ℕ => ρ (g ^ n) k) ⟨_, 0, rfl⟩
    (Set.range_subset_iff.2 fun n => ⟨(hn n).2.1, (hn n).2.2.le⟩)
  have hdu : d ≤ u := (hS u hu).2 (by
    rintro _ ⟨n, rfl⟩
    exact (LeafOrder.cmp_of_mem_Icc ⟨(hn n).2.1, (hn n).2.2.le⟩ hu).elim id fun h =>
      h.eq_or_lt.elim (fun h => h.ge) fun h => absurd (hn n).2.2 (h' _ (hn n).1 h))
  have hdS : ∀ n : ℕ, ρ (g ^ n) k ≤ d := fun n => (hS d hd).1 le_rfl _ ⟨n, rfl⟩
  have hgd : d ≤ (ρ g).symm d := (hS _ ⟨(ρ g).le_symm_apply.2 (by simpa using hdS 1),
    (ρ g).symm_apply_le.2 (hd.2.trans_eq hb.symm)⟩).2 (by
      rintro _ ⟨n, rfl⟩
      exact (ρ g).le_symm_apply.2 ((hs n k).symm.trans_le (hdS (n + 1))))
  exact (h d hd.1 (hdu.trans_lt hub)).not_ge ((ρ g).le_symm_apply.1 hgd)

/-- If translates of one interval that meets `K` come close to a point from above, then some element
of the group has an attracting fixed point. -/
theorem IsMinimalAction.hasAttractingPoint_of_gt (hK : IsMinimalAction ρ K) (hk : k ∈ K)
    (hak : a < k) (hkb : k < b) (hpy : p < y)
    (h : ∀ v, p < v → v ≤ y → ∃ g, p ≤ ρ g a ∧ ρ g b ≤ v) : HasAttractingPoint ρ K := by
  have hp : p ∈ K := hK.mem_of_gt hpy fun v hpv hvy => by
    obtain ⟨g, h1, h2⟩ := h v hpv hvy
    exact ⟨ρ g k, hK.map_mem g k hk, h1.trans_lt ((ρ g).strictMono hak),
      ((ρ g).strictMono hkb).trans_le h2⟩
  obtain ⟨f, h1, h2⟩ := hK.exists_lt_lt hp hk hak hkb
  obtain ⟨v, hpv, hvy, hvb⟩ := IsLeafOrder.exists_le_le hpy ((ρ f).lt_symm_apply.2 h2)
  obtain ⟨g, h3, h4⟩ := h v hpv hvy
  have hfa : ρ f p ≤ ρ (f * g) a := by
    rw [map_mul]
    exact (ρ f).monotone h3
  have hfb : ρ (f * g) b ≤ b := by
    rw [map_mul]
    exact (ρ f).le_symm_apply.1 (h4.trans hvb)
  obtain ⟨c, hac, -, hc, hlt⟩ := exists_fixed (ρ (f * g)) (hak.trans hkb) (h1.trans_le hfa) hfb
  have hpc : ρ f p < c := hfa.trans_lt (((ρ (f * g)).strictMono hac).trans_eq hc)
  have hlt' : ∀ t, ρ f p ≤ t → t < c → t < ρ (f * g) t := fun t h => hlt t (h1.le.trans h)
  exact ⟨f * g, c, hK.mem_of_fixed (hK.map_mem f p hp) hpc hc hlt', ρ f p, hK.map_mem f p hp, hc,
    .inl ⟨hpc, hlt'⟩⟩

end Fixed

/-! ### Disjoint translates -/

/-- Between `x` and `y` lie `n` disjoint translates of the interval from `a` to `b`. -/
def HasTranslates (ρ : G →* (L ≃o L)) (a b : L) : ℕ → L → L → Prop
  | 0, x, y => x ≤ y
  | n + 1, x, y => ∃ g, x ≤ ρ g a ∧ HasTranslates ρ a b n (ρ g b) y

namespace HasTranslates

theorem mono (h : HasTranslates ρ a b n x y) (hx : x' ≤ x) (hy : y ≤ y') :
    HasTranslates ρ a b n x' y' := by
  induction n generalizing x x' with
  | zero => exact hx.trans (le_trans h hy)
  | succ n ih =>
    obtain ⟨g, h1, h2⟩ := h
    exact ⟨g, hx.trans h1, ih h2 le_rfl⟩

theorem le (hab : a ≤ b) (h : HasTranslates ρ a b n x y) : x ≤ y := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨g, h1, h2⟩ := h
    exact (h1.trans ((ρ g).monotone hab)).trans (ih h2)

theorem of_le (hab : a ≤ b) (hmn : m ≤ n) (h : HasTranslates ρ a b n x y) :
    HasTranslates ρ a b m x y := by
  induction m generalizing n x with
  | zero => exact h.le hab
  | succ m ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (m.succ_pos.trans_le hmn))
    obtain ⟨g, h1, h2⟩ := h
    exact ⟨g, h1, ih (Nat.le_of_succ_le_succ hmn) h2⟩

theorem shrink (h : HasTranslates ρ a b n x y) (ha : a ≤ a') (hb : b' ≤ b) :
    HasTranslates ρ a' b' n x y := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    obtain ⟨g, h1, h2⟩ := h
    exact ⟨g, h1.trans ((ρ g).monotone ha), (ih h2).mono ((ρ g).monotone hb) le_rfl⟩

theorem map (h : HasTranslates ρ a b n x y) (g : G) : HasTranslates ρ a b n (ρ g x) (ρ g y) := by
  induction n generalizing x with
  | zero => exact (ρ g).monotone h
  | succ n ih =>
    obtain ⟨f, h1, h2⟩ := h
    refine ⟨g * f, ?_, ?_⟩
    · rw [map_mul]
      exact (ρ g).monotone h1
    · rw [map_mul]
      exact ih h2

theorem append (h : HasTranslates ρ a b m x y) (h' : HasTranslates ρ a b n y z) :
    HasTranslates ρ a b (m + n) x z := by
  induction m generalizing x with
  | zero => simpa using h'.mono h le_rfl
  | succ m ih =>
    obtain ⟨g, h1, h2⟩ := h
    rw [Nat.succ_add]
    exact ⟨g, h1, ih h2⟩

/-- A point of an interval meets at most one of the translates. -/
theorem split [IsLeafOrder L] (hab : a ≤ b) (h : HasTranslates ρ a b n x z) (hxy : x ≤ y)
    (hyz : y ≤ z) :
    ∃ i j, n ≤ i + j + 1 ∧ HasTranslates ρ a b i x y ∧ HasTranslates ρ a b j y z := by
  induction n generalizing x with
  | zero => exact ⟨0, 0, by omega, hxy, hyz⟩
  | succ n ih =>
    obtain ⟨g, h1, h2⟩ := h
    have hg : x ≤ ρ g b := h1.trans ((ρ g).monotone hab)
    rcases LeafOrder.cmp_of_mem_Icc (x := x) (y := z) ⟨hg, h2.le hab⟩ ⟨hxy, hyz⟩ with h | h
    · obtain ⟨i, j, hn, hi, hj⟩ := ih h2 h
      exact ⟨i + 1, j, by omega, ⟨g, h1, hi⟩, hj⟩
    · exact ⟨0, n, by omega, hxy, h2.mono h le_rfl⟩

end HasTranslates

/-- **Many disjoint translates give an attracting fixed point.** -/
theorem IsMinimalAction.hasAttractingPoint_of_forall [IsLeafOrder L] (hK : IsMinimalAction ρ K)
    (hk : k ∈ K) (hak : a < k) (hkb : k < b) (hxy : x < y)
    (h : ∀ n, HasTranslates ρ a b n x y) : HasAttractingPoint ρ K := by
  have hab := (hak.trans hkb).le
  have htrans : ∀ {x y z : L}, x < y → y < z → (∃ n, ¬ HasTranslates ρ a b n x y) →
      (∃ n, ¬ HasTranslates ρ a b n y z) → ∃ n, ¬ HasTranslates ρ a b n x z :=
    fun hxy hyz ⟨m, hm⟩ ⟨n, hn⟩ => ⟨m + n, fun h => by
      obtain ⟨i, j, hij, hi, hj⟩ := h.split hab hxy.le hyz.le
      rcases le_or_gt m i with h | h
      · exact hm (hi.of_le hab h)
      · exact hn (hj.of_le hab (by omega))⟩
  rcases exists_of_not (P := fun x y => ∃ n, ¬ HasTranslates ρ a b n x y)
    (fun hx _ hy => Exists.imp fun n => mt fun h => h.mono hx hy) htrans hxy (by simpa using h) with
    ⟨p, y, hpy, h⟩ | ⟨x, p, hxp, h⟩
  · refine hK.hasAttractingPoint_of_gt hk hak hkb hpy fun v hpv hvy => ?_
    have := h v hpv hvy
    push Not at this
    exact this 1
  · refine .of_dual (hK.dual.hasAttractingPoint_of_gt hk hkb hak hxp fun v hpv hvy => ?_)
    have := h v hvy hpv
    push Not at this
    obtain ⟨g, h1, h2⟩ := this 1
    exact ⟨g, h2, h1⟩

end FurtherProofs.TautFoliation
