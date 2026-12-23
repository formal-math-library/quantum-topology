import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Quasicategory

/-!
# Simplices glued at a vertex

Two simplices of the differential graded nerve, the last vertex of the first being the first
vertex of the second, glue to one whose value on a tuple that jumps over the common vertex is the
composite of the values on its two parts, and vanishes on a tuple that passes through it in its
interior.  The glued simplex is unique, so gluing commutes with restriction.

## Main definitions and results

* `InfinityCat.DGNerve.IsSplitAt`: values split at a vertex.
* `InfinityCat.DGNerve.rhs_crossing`: the prescription on a split tuple is the expansion of the
  differential of the composite.
* `InfinityCat.DGNerve.Simplex.exists_glueValues`: values on two parts extend to split values.
* `InfinityCat.DGNerve.Simplex.IsGlued`, `InfinityCat.DGNerve.Simplex.IsGlued.ext`,
  `InfinityCat.DGNerve.Simplex.IsGlued.map`, `InfinityCat.DGNerve.Simplex.exists_glue`.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {N : ℕ}

/-- The first `b` entries of a tuple lie before `P` and the others after it. -/
structure IsCut (P : Fin (N + 1)) {m : ℕ} (c : Fin m → Fin (N + 1)) (b : ℕ) : Prop where
  le : b ≤ m
  lt (t : Fin m) : (t : ℕ) < b → c t < P
  gt (t : Fin m) : b ≤ (t : ℕ) → P < c t

/-- The entries of a cut tuple before the cut. -/
def cutLower {m b : ℕ} (hb : b ≤ m) (c : Fin m → Fin (N + 1)) : Fin b → Fin (N + 1) :=
  fun r => c ⟨r, r.isLt.trans_le hb⟩

/-- The entries of a cut tuple after the cut. -/
def cutUpper {m : ℕ} (b : ℕ) (c : Fin m → Fin (N + 1)) : Fin (m - b) → Fin (N + 1) :=
  fun r => c ⟨b + r, by omega⟩

/-- A monotone tuple that avoids `P` is cut somewhere. -/
theorem exists_isCut {P : Fin (N + 1)} {m : ℕ} {c : Fin m → Fin (N + 1)} (hc : Monotone c)
    (hP : ∀ t, c t ≠ P) : ∃ b, IsCut P c b := by
  classical
  have hex : ∃ b, ∀ t : Fin m, b ≤ (t : ℕ) → P < c t := ⟨m, fun t ht => absurd t.isLt (by omega)⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (fun t ht => absurd t.isLt (by omega)), fun t ht => ?_,
    Nat.find_spec hex⟩
  refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (hP t)
  exact absurd (Nat.find_min' hex fun s hs => lt_of_lt_of_le h (hc (Fin.le_def.2 hs)))
    (Nat.not_le.2 ht)

variable {X : Fin (N + 1) → C}

/-- The values split at `P`: on a tuple jumping over `P` the value is the composite of those on
its two parts, and on a tuple passing through `P` it vanishes. -/
structure IsSplitAt (g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
    (hom (k := k) (X i) (X j)).X (m : ℤ)) (P : Fin (N + 1)) : Prop where
  split {m : ℕ} {i j : Fin (N + 1)} {c : Fin m → Fin (N + 1)} {b : ℕ} :
    i < P → P < j → IsStrictChain i j c → (hb : IsCut P c b) →
      g m i j c = two g (Nat.sub_add_cancel hb.le) i P j (cutUpper b c) (cutLower hb.le c)
  mem {m : ℕ} {i j : Fin (N + 1)} {c : Fin m → Fin (N + 1)} :
    i < P → P < j → IsStrictChain i j c → (∃ t, c t = P) → g m i j c = 0

variable {g : ∀ (m : ℕ) (i j : Fin (N + 1)), (Fin m → Fin (N + 1)) →
    (hom (k := k) (X i) (X j)).X (m : ℤ)} {P : Fin (N + 1)}

/-- Deleting an entry keeps a tuple strictly increasing. -/
theorem IsStrictChain.delete {m : ℕ} {i j : Fin (N + 1)} {c : Fin (m + 1) → Fin (N + 1)}
    (h : IsStrictChain i j c) (t : Fin (m + 1)) : IsStrictChain i j (c ∘ t.succAbove) :=
  ⟨h.lt, h.strictMono.comp (Fin.strictMono_succAbove t), fun _ => h.left_lt _,
    fun _ => h.lt_right _⟩

/-- The part of a strictly increasing tuple from an entry on is strictly increasing. -/
theorem IsStrictChain.upper {m : ℕ} {i j : Fin (N + 1)} {c : Fin (m + 1) → Fin (N + 1)}
    (h : IsStrictChain i j c) (t : Fin (m + 1)) : IsStrictChain (c t) j (upperPiece c t) :=
  ⟨h.lt_right t, fun a b hab => h.strictMono (Fin.mk_lt_mk.2 (Nat.add_lt_add_left hab _)),
    fun s => h.strictMono (Fin.mk_lt_mk.2 (by omega)), fun _ => h.lt_right _⟩

/-- The part of a strictly increasing tuple up to an entry is strictly increasing. -/
theorem IsStrictChain.lower {m : ℕ} {i j : Fin (N + 1)} {c : Fin (m + 1) → Fin (N + 1)}
    (h : IsStrictChain i j c) (t : Fin (m + 1)) : IsStrictChain i (c t) (lowerPiece c t) :=
  ⟨h.left_lt t, fun a b hab => h.strictMono (Fin.mk_lt_mk.2 hab), fun _ => h.left_lt _,
    fun s => h.strictMono (Fin.mk_lt_mk.2 s.isLt)⟩

/-- The prescription on a tuple that jumps over `P` is the expansion at its two parts. -/
theorem rhs_crossing (hg : IsSplitAt g P) {m : ℕ} {i j : Fin (N + 1)}
    {c : Fin (m + 1) → Fin (N + 1)} (hi : i < P) (hj : P < j) (hc : IsStrictChain i j c) {b : ℕ}
    (hb : IsCut P c b) :
    rhs g m i j c = twoExpansion g (p := m + 1 - b) (q := b) (N := m)
      (Nat.sub_add_cancel hb.le) i P j (cutUpper b c) (cutLower hb.le c) := by
  have hbm : b ≤ m + 1 := hb.le
  unfold twoExpansion
  conv_lhs => unfold rhs
  rw [← (finCongr (show b + (m + 1 - b) = m + 1 by omega)).sum_comp, Fin.sum_univ_add, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun s _ => ?_
    have hs := s.isLt
    let t : Fin (m + 1) := ⟨b + s, by omega⟩
    have hct : P < c t := hb.gt t (Nat.le_add_right _ _)
    rw [show (finCongr (show b + (m + 1 - b) = m + 1 by omega)) (Fin.natAdd b s) = t from
      Fin.ext rfl]
    congr 1
    · congr 2
      show m + 1 - (b + (s : ℕ)) = m + 1 - b - s
      omega
    refine congrArg₂ (· - ·) ?_ ?_
    · have hcut : IsCut P (c ∘ t.succAbove) b := ⟨by omega, fun r hr => hb.lt _ (by
          rw [succAbove_val]; simp only [skip, t]; rw [if_pos (by omega)]; exact hr),
        fun r hr => hb.gt _ (by rw [succAbove_val]; unfold skip; split_ifs <;> omega)⟩
      rw [hg.split hi hj (hc.delete t) hcut]
      refine two_congr (g := g) _ _ ?hp₁ rfl (fun r => ?_) fun r => ?_
      case hp₁ => omega
      · refine congrArg c (Fin.ext ?_)
        simp only [succAbove_val, skip, Fin.val_cast, t]
        split_ifs <;> omega
      · refine congrArg c (Fin.ext ?_)
        simp only [succAbove_val, skip, Fin.val_cast, t]
        split_ifs <;> omega
    · have hcut : IsCut P (lowerPiece c t) b := ⟨Nat.le_add_right _ _, fun r hr => hb.lt _ hr,
        fun r hr => hb.gt _ hr⟩
      unfold three
      conv_lhs => unfold two
      rw [hg.split hi hct (hc.lower t) hcut]
      have hlow : two g (Nat.sub_add_cancel hcut.le) i P (c t) (cutUpper b (lowerPiece c t))
          (cutLower hcut.le (lowerPiece c t)) =
          two g (p := (b + s : ℕ) - b) (q := b)
            (show (b + s : ℕ) - b + b = b + s by omega) i P (c t)
            (fun r : Fin ((b + s : ℕ) - b) => c ⟨b + r, by omega⟩) (cutLower hb.le c) := rfl
      rw [hlow]
      exact three_congr (g := g) (p := m - (b + s)) (r := b + s - b) (q := b) (w := b + s)
        (p' := m + 1 - b - 1 - s) (r' := s) (q' := b) (w' := s + b) (by omega) (by omega) rfl
        (by omega) (by omega) (by omega) rfl rfl
        (fun r => congrArg c (Fin.ext (by simp only [Fin.val_cast, t]; omega)))
        (fun r => congrArg c (Fin.ext (by simp only [Fin.val_cast])))
        (fun r => congrArg c (Fin.ext rfl))
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs := s.isLt
    let t : Fin (m + 1) := ⟨s, by omega⟩
    have hct : c t < P := hb.lt t hs
    rw [show (finCongr (show b + (m + 1 - b) = m + 1 by omega)) (Fin.castAdd _ s) = t from
      Fin.ext rfl, smul_smul]
    congr 1
    · rw [← Int.negOnePow_add]
      congr 1
      show ((m + 1 - (s : ℕ) : ℕ) : ℤ) = _
      omega
    refine congrArg₂ (· - ·) ?_ ?_
    · have hcut : IsCut P (c ∘ t.succAbove) (b - 1) := ⟨by omega, fun r hr => hb.lt _ (by
          rw [succAbove_val]; unfold skip; split_ifs <;> omega),
        fun r hr => hb.gt _ (by
          rw [succAbove_val]; simp only [skip, t]; split_ifs <;> omega)⟩
      rw [hg.split hi hj (hc.delete t) hcut]
      refine two_congr (g := g) _ _ ?hp₂ rfl (fun r => ?_) fun r => ?_
      case hp₂ => omega
      · refine congrArg c (Fin.ext ?_)
        simp only [succAbove_val, skip, Fin.val_cast, t]
        split_ifs <;> omega
      · refine congrArg c (Fin.ext ?_)
        simp only [succAbove_val, skip, Fin.val_cast, t]
    · have hcut : IsCut P (upperPiece c t) (b - 1 - s) := ⟨by simp only [t]; omega,
        fun r hr => hb.lt _ (show s + 1 + (r : ℕ) < b by omega),
        fun r hr => hb.gt _ (show b ≤ s + 1 + (r : ℕ) by omega)⟩
      conv_lhs => unfold two
      rw [hg.split hct hj (hc.upper t) hcut]
      unfold two
      refine (EnrichedDGCategory.assoc (k := k) _ _ _ _ ((b - 1 : ℕ) : ℤ) _ _ _ ?h₃ ?h₄ _ _ _).trans ?_
      case h₃ => simp only [t]; omega
      case h₄ => simp only [t]; omega
      exact three_congr (g := g) (p := m - s - (b - 1 - s)) (r := b - 1 - s) (q := s)
        (w := b - 1) (p' := m + 1 - b) (r' := b - 1 - s) (q' := s) (w' := b - 1) (by omega)
        (by omega) (by omega) (by omega) (by omega) rfl rfl rfl
        (fun r => congrArg c (Fin.ext (by simp only [Fin.val_cast, t]; omega)))
        (fun r => congrArg c (Fin.ext rfl)) (fun r => congrArg c (Fin.ext rfl))

/-- The prescription on a tuple that passes through `P` vanishes. -/
theorem rhs_through (hg : IsSplitAt g P) {m : ℕ} {i j : Fin (N + 1)}
    {c : Fin (m + 1) → Fin (N + 1)} (hi : i < P) (hj : P < j) (hc : IsStrictChain i j c)
    {t₀ : Fin (m + 1)} (ht₀ : c t₀ = P) : rhs g m i j c = 0 := by
  refine Finset.sum_eq_zero fun t _ => smul_eq_zero_of_right _ ?_
  rcases eq_or_ne t t₀ with rfl | ht
  · have hcut : IsCut P (c ∘ t.succAbove) t :=
      ⟨Nat.le_of_lt_succ t.isLt, fun r hr => ht₀ ▸ hc.strictMono (Fin.lt_def.2 (by
          rw [succAbove_val]; unfold skip; split_ifs; omega)),
        fun r hr => ht₀ ▸ hc.strictMono (Fin.lt_def.2 (by
          rw [succAbove_val]; unfold skip; split_ifs <;> omega))⟩
    rw [sub_eq_zero, hg.split hi hj (hc.delete t) hcut]
    refine two_congr (g := g) _ _ rfl ht₀.symm (fun r => ?_) fun r => ?_
    · refine congrArg c (Fin.ext ?_)
      simp only [succAbove_val, skip, Fin.val_cast]
      split_ifs <;> omega
    · refine congrArg c (Fin.ext ?_)
      simp only [succAbove_val, skip, Fin.val_cast]
      split_ifs <;> omega
  · obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq (x := t₀) (y := t) ht.symm
    rw [hg.mem hi hj (hc.delete t) ⟨r₀, (congrArg c hr₀).trans ht₀⟩, zero_sub, neg_eq_zero]
    unfold two
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ht) with h | h
    · rw [hg.mem (ht₀ ▸ hc.strictMono (Fin.lt_def.2 h)) hj (hc.upper t)
        ⟨⟨(t₀ : ℕ) - t - 1, by omega⟩, (congrArg c (Fin.ext (by simp; omega))).trans ht₀⟩,
        map_zero, LinearMap.zero_apply]
    · rw [hg.mem hi (ht₀ ▸ hc.strictMono (Fin.lt_def.2 h)) (hc.lower t) ⟨⟨t₀, h⟩, ht₀⟩,
        map_zero]

namespace Simplex

open Classical in
/-- The values of a simplex on all tuples, zero on those that do not increase. -/
def rawValue (x : Simplex k C N) (m : ℕ) (i j : Fin (N + 1)) (c : Fin m → Fin (N + 1)) :
    (hom (k := k) (x.obj i) (x.obj j)).X (m : ℤ) :=
  if h : IsChain i j c then x.f m i j c h else 0

/-- On increasing tuples the values are those of the simplex. -/
theorem rawValue_eq (x : Simplex k C N) {m : ℕ} {i j : Fin (N + 1)} {c : Fin m → Fin (N + 1)}
    (h : IsChain i j c) : x.rawValue m i j c = x.f m i j c h :=
  dif_pos h

/-- The simplex is glued at `P` from its parts before and after. -/
def IsGlued (x : Simplex k C N) (P : Fin (N + 1)) : Prop :=
  IsSplitAt x.rawValue P

/-- Restriction along a map whose only vertex over `P` is `P'` keeps a simplex glued. -/
theorem IsGlued.map {x : Simplex k C N} (hx : x.IsGlued P) {M : ℕ}
    (α : Fin (M + 1) →o Fin (N + 1)) (P' : Fin (M + 1)) (hP : α P' = P)
    (h' : ∀ z, α z = P → z = P') : (x.map α).IsGlued P' := by
  have hlt : ∀ {z}, z < P' → α z < P := fun {z} hz =>
    lt_of_le_of_ne (hP ▸ α.monotone hz.le) fun e => hz.ne (h' z e)
  have hgt : ∀ {z}, P' < z → P < α z := fun {z} hz =>
    lt_of_le_of_ne (hP ▸ α.monotone hz.le) fun e => hz.ne' (h' z e.symm)
  have hraw : ∀ {m i j} {c : Fin m → Fin (M + 1)}, IsChain i j c →
      (x.map α).rawValue m i j c = x.rawValue m (α i) (α j) (α ∘ c) := fun {m i j c} h =>
    ((x.map α).rawValue_eq h).trans (x.rawValue_eq (h.map α)).symm
  refine ⟨fun {m i j c b} hi hj hc hb => ?_, fun {m i j c} hi hj hc ⟨t, ht⟩ => ?_⟩
  · rw [hraw hc.isChain]
    have hcut : IsCut P (α ∘ c) b :=
      ⟨hb.le, fun t ht => hlt (hb.lt t ht), fun t ht => hgt (hb.gt t ht)⟩
    have hu : IsChain P' j (cutUpper b c) := ⟨hj.le, fun _ _ h => hc.strictMono.monotone
      (Fin.mk_le_mk.2 (Nat.add_le_add_left h b)), fun r => (hb.gt _ (Nat.le_add_right _ _)).le,
      fun r => (hc.lt_right _).le⟩
    have hl : IsChain i P' (cutLower hb.le c) := ⟨hi.le, fun _ _ h => hc.strictMono.monotone
      (Fin.mk_le_mk.2 h), fun r => (hc.left_lt _).le, fun r => (hb.lt _ r.isLt).le⟩
    by_cases hs : IsStrictChain (α i) (α j) (α ∘ c)
    · rw [hx.split (hlt hi) (hgt hj) hs hcut]
      unfold two
      rw [hraw hu, hraw hl]
      subst hP
      rfl
    · obtain _ | m := m
      · exact absurd ⟨(hlt hi).trans (hgt hj), fun a => a.elim0, fun a => a.elim0,
          fun a => a.elim0⟩ hs
      rw [x.rawValue_eq (hc.isChain.map α), x.f_eq_zero m _ _ _ _ hs]
      unfold two
      rw [hraw hu, hraw hl, x.rawValue_eq (hu.map α), x.rawValue_eq (hl.map α)]
      have zero' : ∀ (l : ℕ) (a e : Fin (N + 1)) (z : Fin l → Fin (N + 1)) (hz : IsChain a e z),
          a < e → ¬ IsStrictChain a e z → x.f l a e z hz = 0 := by
        rintro (_ | l) a e z hz hae hn
        · exact absurd ⟨hae, fun q => q.elim0, fun q => q.elim0, fun q => q.elim0⟩ hn
        · exact x.f_eq_zero l a e z hz hn
      by_cases hus : IsStrictChain (α P') (α j) (α ∘ cutUpper b c)
      · by_cases hls : IsStrictChain (α i) (α P') (α ∘ cutLower hb.le c)
        · refine absurd ⟨hls.lt.trans hus.lt, fun a e hae => ?_, fun t => ?_, fun t => ?_⟩ hs
          · rcases Nat.lt_or_ge (a : ℕ) b with ha | ha <;> rcases Nat.lt_or_ge (e : ℕ) b with he | he
            · exact hls.strictMono (show (⟨a, ha⟩ : Fin b) < ⟨e, he⟩ from hae)
            · exact (hlt (hb.lt a ha)).trans (hgt (hb.gt e he))
            · exact absurd (Fin.lt_def.1 hae) (by omega)
            · have := hus.strictMono (show (⟨(a : ℕ) - b, by omega⟩ : Fin (m + 1 - b)) <
                ⟨(e : ℕ) - b, by omega⟩ from Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 hae; omega))
              simpa [cutUpper, Nat.add_sub_cancel' ha, Nat.add_sub_cancel' he] using this
          · exact (show α i < α (c t) from by
              rcases Nat.lt_or_ge (t : ℕ) b with ht | ht
              · exact hls.left_lt ⟨t, ht⟩
              · exact (hlt hi).trans (hgt (hb.gt t ht)))
          · exact (show α (c t) < α j from by
              rcases Nat.lt_or_ge (t : ℕ) b with ht | ht
              · exact (hlt (hb.lt t ht)).trans (hgt hj)
              · have := hus.lt_right ⟨(t : ℕ) - b, by omega⟩
                simpa [cutUpper, Nat.add_sub_cancel' ht] using this)
        · rw [zero' _ _ _ _ (hl.map α) (hP ▸ hlt hi) hls]; exact (map_zero _).symm
      · rw [zero' _ _ _ _ (hu.map α) (hP ▸ hgt hj) hus]; exact (LinearMap.map_zero₂ _ _).symm
  · rw [hraw hc.isChain]
    by_cases hs : IsStrictChain (α i) (α j) (α ∘ c)
    · exact hx.mem (hlt hi) (hgt hj) hs ⟨t, (congrArg α ht).trans hP⟩
    · obtain _ | m := m
      · exact t.elim0
      · rw [x.rawValue_eq (hc.isChain.map α), x.f_eq_zero m _ _ _ _ hs]
        rfl

/-- A simplex on a chain in the range of a map is the restriction along it. -/
theorem f_map_heq {M : ℕ} (x : Simplex k C N) (α : Fin (M + 1) →o Fin (N + 1)) {m : ℕ}
    {i j : Fin (M + 1)} {c : Fin m → Fin (M + 1)} (h : IsChain i j c) {i' j' : Fin (N + 1)}
    {c' : Fin m → Fin (N + 1)} (hi : α i = i') (hj : α j = j') (hc : ∀ t, α (c t) = c' t)
    (h' : IsChain i' j' c') : HEq (x.f m i' j' c' h') ((x.map α).f m i j c h) :=
  f_heq rfl hi.symm hj.symm (funext fun t => (hc t).symm) h' (h.map α)

/-- Glued simplices with the same parts before and after agree. -/
theorem IsGlued.ext {p q : ℕ} {x x' : Simplex k C (p + q)}
    {P : Fin (p + q + 1)} (hP : (P : ℕ) = p) (hx : x.IsGlued P) (hx' : x'.IsGlued P)
    (inL : Fin (p + 1) →o Fin (p + q + 1)) (hinL : ∀ z, (inL z : ℕ) = z)
    (inR : Fin (q + 1) →o Fin (p + q + 1)) (hinR : ∀ z, (inR z : ℕ) = p + z)
    (hl : x.map inL = x'.map inL) (hr : x.map inR = x'.map inR) : x = x' := by
  have hobj : x.obj = x'.obj := funext fun z => by
    rcases Nat.lt_or_ge p z with hz | hz
    · rw [show z = inR ⟨(z : ℕ) - p, by omega⟩ from Fin.ext (by rw [hinR]; simp; omega)]
      exact congrFun (congrArg Simplex.obj hr) _
    · rw [show z = inL ⟨z, by omega⟩ from Fin.ext (hinL ⟨z, by omega⟩).symm]
      exact congrFun (congrArg Simplex.obj hl) _
  obtain ⟨Y, g, hs, hz, hd, hd'⟩ := x
  obtain ⟨Y', g', hs', hz', hd₁, hd₁'⟩ := x'
  dsimp only at hobj
  subst hobj
  refine Simplex.ext_of_f rfl (heq_of_eq ?_)
  have hleft : ∀ {m i j} {c : Fin m → Fin (p + q + 1)} (h : IsChain i j c), (j : ℕ) ≤ p →
      g m i j c h = g' m i j c h := fun {m i j c} h hjp => by
    let pr : Fin (p + q + 1) → Fin (p + 1) := fun z => ⟨min z p, by omega⟩
    have hpr : ∀ z : Fin (p + q + 1), z ≤ j → inL (pr z) = z := fun z hz => Fin.ext (by
      rw [hinL]; simp only [pr]; have := Fin.le_def.1 hz; omega)
    have hc : IsChain (pr i) (pr j) (pr ∘ c) := h.map ⟨pr, fun a e hae => Fin.mk_le_mk.2
      (by have := Fin.le_def.1 hae; omega)⟩
    exact eq_of_heq ((f_map_heq _ inL hc (hpr i h.le) (hpr j le_rfl)
      (fun t => hpr _ (h.le_right t)) h).trans ((f_heq hl rfl rfl rfl hc hc).trans
        (f_map_heq _ inL hc (hpr i h.le) (hpr j le_rfl) (fun t => hpr _ (h.le_right t)) h).symm))
  have hright : ∀ {m i j} {c : Fin m → Fin (p + q + 1)} (h : IsChain i j c), p ≤ (i : ℕ) →
      g m i j c h = g' m i j c h := fun {m i j c} h hip => by
    let pr : Fin (p + q + 1) → Fin (q + 1) := fun z => ⟨z - p, by omega⟩
    have hpr : ∀ z : Fin (p + q + 1), i ≤ z → inR (pr z) = z := fun z hz => Fin.ext (by
      rw [hinR]; simp only [pr]; have := Fin.le_def.1 hz; omega)
    have hc : IsChain (pr i) (pr j) (pr ∘ c) := h.map ⟨pr, fun a e hae => Fin.mk_le_mk.2
      (by have := Fin.le_def.1 hae; omega)⟩
    exact eq_of_heq ((f_map_heq _ inR hc (hpr i le_rfl) (hpr j h.le)
      (fun t => hpr _ (h.left_le t)) h).trans ((f_heq hr rfl rfl rfl hc hc).trans
        (f_map_heq _ inR hc (hpr i le_rfl) (hpr j h.le) (fun t => hpr _ (h.left_le t)) h).symm))
  funext m i j c h
  rcases Nat.lt_or_ge p j with hjp | hjp
  swap
  · exact hleft h hjp
  rcases Nat.lt_or_ge i p with hip | hip
  swap
  · exact hright h hip
  have hi : i < P := Fin.lt_def.2 (by omega)
  have hj : P < j := Fin.lt_def.2 (by omega)
  by_cases hst : IsStrictChain i j c
  swap
  · obtain _ | m := m
    · exact absurd ⟨hi.trans hj, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩ hst
    · show g _ _ _ _ _ = g' _ _ _ _ _
      rw [hz m i j c h hst, hz' m i j c h hst]
  by_cases hmem : ∃ t, c t = P
  · exact ((rawValue_eq _ h).symm.trans (hx.mem hi hj hst hmem)).trans
      ((rawValue_eq _ h).symm.trans (hx'.mem hi hj hst hmem)).symm
  obtain ⟨b, hb⟩ := exists_isCut h.mono fun t e => hmem ⟨t, e⟩
  refine ((rawValue_eq _ h).symm.trans (hx.split hi hj hst hb)).trans
    (Eq.trans ?_ ((rawValue_eq _ h).symm.trans (hx'.split hi hj hst hb)).symm)
  have hu : IsChain P j (cutUpper b c) := ⟨hj.le, fun _ _ e => h.mono
    (Fin.mk_le_mk.2 (Nat.add_le_add_left e b)), fun r => (hb.gt _ (Nat.le_add_right _ _)).le,
    fun r => h.le_right _⟩
  have hlo : IsChain i P (cutLower hb.le c) := ⟨hi.le, fun _ _ e => h.mono (Fin.mk_le_mk.2 e),
    fun r => h.left_le _, fun r => (hb.lt _ r.isLt).le⟩
  unfold two
  rw [rawValue_eq _ hu, rawValue_eq _ hlo, rawValue_eq _ hu, rawValue_eq _ hlo]
  exact congrArg₂ (fun u e => EnrichedDGCategory.comp (k := k) ((m - b : ℕ) : ℤ) (b : ℤ) (m : ℤ)
    (by have := hb.le; omega) u e) (hright hu (by omega)) (hleft hlo (by omega))

section Construction

variable {p q : ℕ}

/-- The vertex at which simplices of dimensions `p` and `q` are glued. -/
def junction (p q : ℕ) : Fin (p + q + 1) := ⟨p, by omega⟩

/-- The vertices of the first simplex. -/
def inFirst (p q : ℕ) : Fin (p + 1) →o Fin (p + q + 1) :=
  ⟨fun z => ⟨z, by omega⟩, fun _ _ h => h⟩

/-- The vertices of the second simplex. -/
def inSecond (p q : ℕ) : Fin (q + 1) →o Fin (p + q + 1) :=
  ⟨fun z => ⟨p + z, by omega⟩, fun _ _ h => Fin.mk_le_mk.2 (Nat.add_le_add_left h p)⟩

/-- The projection to the vertices of the first simplex. -/
def toFirst (p q : ℕ) : Fin (p + q + 1) →o Fin (p + 1) :=
  ⟨fun z => ⟨min z p, by omega⟩, fun _ _ h => Fin.mk_le_mk.2 (by
    have := Fin.le_def.1 h; omega)⟩

/-- The projection to the vertices of the second simplex. -/
def toSecond (p q : ℕ) : Fin (p + q + 1) →o Fin (q + 1) :=
  ⟨fun z => ⟨z - p, by omega⟩, fun _ _ h => Fin.mk_le_mk.2 (by
    have := Fin.le_def.1 h; omega)⟩

/-- The first projection is the identity up to the junction. -/
theorem inFirst_toFirst {z : Fin (p + q + 1)} (hz : (z : ℕ) ≤ p) :
    inFirst p q (toFirst p q z) = z :=
  Fin.ext (min_eq_left hz)

/-- The second projection is the identity from the junction on. -/
theorem inSecond_toSecond {z : Fin (p + q + 1)} (hz : p ≤ (z : ℕ)) :
    inSecond p q (toSecond p q z) = z :=
  Fin.ext (Nat.add_sub_cancel' hz)

/-- Values on the tuples of two parts extend to values on the whole that split at the junction
and vanish on the tuples over it that do not increase strictly. -/
theorem exists_glueValues {X : Fin (p + q + 1) → C}
    (fx : ∀ (m : ℕ) (i j : Fin (p + 1)), (Fin m → Fin (p + 1)) →
      (hom (k := k) (X (inFirst p q i)) (X (inFirst p q j))).X (m : ℤ))
    (fy : ∀ (m : ℕ) (i j : Fin (q + 1)), (Fin m → Fin (q + 1)) →
      (hom (k := k) (X (inSecond p q i)) (X (inSecond p q j))).X (m : ℤ)) :
    ∃ g : ∀ (m : ℕ) (i j : Fin (p + q + 1)), (Fin m → Fin (p + q + 1)) →
        (hom (k := k) (X i) (X j)).X (m : ℤ),
      (∀ (m : ℕ) (a a' : Fin (p + 1)) (c : Fin m → Fin (p + 1)), IsChain a a' c →
        g m (inFirst p q a) (inFirst p q a') (inFirst p q ∘ c) = fx m a a' c) ∧
      (∀ (m : ℕ) (a a' : Fin (q + 1)) (c : Fin m → Fin (q + 1)), IsChain a a' c → a' ≠ 0 →
        g m (inSecond p q a) (inSecond p q a') (inSecond p q ∘ c) = fy m a a' c) ∧
      IsSplitAt g (junction p q) ∧
      ∀ (m : ℕ) (i j : Fin (p + q + 1)) (c : Fin m → Fin (p + q + 1)), i < junction p q →
        junction p q < j → ((∃ t, c t = junction p q) ∨ ¬ IsStrictChain i j c) → g m i j c = 0 := by
  classical
  let g₀ : ∀ (m : ℕ) (i j : Fin (p + q + 1)), (Fin m → Fin (p + q + 1)) →
      (hom (k := k) (X i) (X j)).X (m : ℤ) := fun m i j c =>
    if h : IsChain i j c ∧ (j : ℕ) ≤ p then
      cast (congrArg₂ (fun a a' => ((hom (k := k) (X a) (X a')).X (m : ℤ) : Type v))
        (inFirst_toFirst ((Fin.le_def.1 h.1.le).trans h.2)) (inFirst_toFirst h.2))
        (fx m (toFirst p q i) (toFirst p q j) (toFirst p q ∘ c))
    else if h : IsChain i j c ∧ p ≤ (i : ℕ) then
      cast (congrArg₂ (fun a a' => ((hom (k := k) (X a) (X a')).X (m : ℤ) : Type v))
        (inSecond_toSecond h.2) (inSecond_toSecond (h.2.trans (Fin.le_def.1 h.1.le))))
        (fy m (toSecond p q i) (toSecond p q j) (toSecond p q ∘ c))
    else 0
  let g : ∀ (m : ℕ) (i j : Fin (p + q + 1)), (Fin m → Fin (p + q + 1)) →
      (hom (k := k) (X i) (X j)).X (m : ℤ) := fun m i j c =>
    if h : (i < junction p q ∧ junction p q < j ∧ IsStrictChain i j c) ∧
        ∀ t, c t ≠ junction p q then
      two g₀ (Nat.sub_add_cancel (exists_isCut h.1.2.2.strictMono.monotone h.2).choose_spec.le) i
        (junction p q) j (cutUpper _ c)
        (cutLower (exists_isCut h.1.2.2.strictMono.monotone h.2).choose_spec.le c)
    else g₀ m i j c
  have hg₁ : ∀ {m} {i j : Fin (p + q + 1)} {c : Fin m → Fin (p + q + 1)}, (j : ℕ) ≤ p → g m i j c = g₀ m i j c :=
    fun {m i j c} hj => dif_neg fun h => absurd (Fin.lt_def.1 h.1.2.1) (by
      simp only [junction]; omega)
  have hg₂ : ∀ {m} {i j : Fin (p + q + 1)} {c : Fin m → Fin (p + q + 1)}, p ≤ (i : ℕ) → g m i j c = g₀ m i j c :=
    fun {m i j c} hi => dif_neg fun h => absurd (Fin.lt_def.1 h.1.1) (by
      simp only [junction]; omega)
  have hcongr : ∀ {l : ℕ} {N' : ℕ} {X' : Fin (N' + 1) → C}
      (f : ∀ (m : ℕ) (i j : Fin (N' + 1)), (Fin m → Fin (N' + 1)) →
        (hom (k := k) (X' i) (X' j)).X (m : ℤ)) {i i' j j' : Fin (N' + 1)}, i = i' → j = j' →
      ∀ {c c' : Fin l → Fin (N' + 1)}, c = c' → HEq (f l i j c) (f l i' j' c') := by
    rintro l N' X' f i _ j _ rfl rfl c _ rfl
    rfl
  have hcrossing_zero : ∀ {m i j} {c : Fin m → Fin (p + q + 1)}, i < junction p q →
      junction p q < j → ((∃ t, c t = junction p q) ∨ ¬ IsStrictChain i j c) → g m i j c = 0 := by
    intro m i j c hi hj h
    refine (dif_neg fun hh => h.elim (fun ⟨t, ht⟩ => hh.2 t ht) fun hn => hn hh.1.2.2).trans ?_
    have := Fin.lt_def.1 hi; have := Fin.lt_def.1 hj
    simp only [junction] at *
    exact (dif_neg fun hh => by omega).trans (dif_neg fun hh => by omega)
  have hsplit : IsSplitAt g (junction p q) := by
    refine ⟨fun {m i j c b} hi hj hc hb => ?_, fun hi hj _ h => hcrossing_zero hi hj (.inl h)⟩
    have hne : ∀ t, c t ≠ junction p q := fun t e => by
      rcases Nat.lt_or_ge (t : ℕ) b with ht | ht
      · exact (hb.lt t ht).ne e
      · exact (hb.gt t ht).ne' e
    have key : ∀ (b' b'' : ℕ) (h' : IsCut (junction p q) c b') (h'' : IsCut (junction p q) c b''),
        b' = b'' → two g₀ (Nat.sub_add_cancel h'.le) i (junction p q) j (cutUpper b' c)
          (cutLower h'.le c) = two g₀ (Nat.sub_add_cancel h''.le) i (junction p q) j
            (cutUpper b'' c) (cutLower h''.le c) := by
      rintro b' _ h' h'' rfl
      rfl
    have huniq : ∀ {b'}, IsCut (junction p q) c b' → b' = b := fun {b'} hb' => by
      by_contra hne'
      have h₁ := hb'.le; have h₂ := hb.le
      rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
      · exact lt_asymm (hb'.gt ⟨b', by omega⟩ le_rfl) (hb.lt ⟨b', by omega⟩ hlt)
      · exact lt_asymm (hb.gt ⟨b, by omega⟩ le_rfl) (hb'.lt ⟨b, by omega⟩ hlt)
    have hex := exists_isCut (P := junction p q) hc.strictMono.monotone hne
    refine (dif_pos ⟨⟨hi, hj, hc⟩, hne⟩).trans
      ((key _ _ hex.choose_spec hb (huniq hex.choose_spec)).trans ?_)
    unfold two
    rw [hg₂ (i := junction p q) le_rfl, hg₁ (j := junction p q) le_rfl]
  refine ⟨g, fun m a a' c h => ?_, fun m a a' c h ha' => ?_, hsplit,
    fun _ _ _ _ => hcrossing_zero⟩
  · rw [hg₁ (Fin.is_le a')]
    refine (dif_pos ⟨h.map _, Fin.is_le a'⟩).trans (eq_of_heq ((cast_heq _ _).trans ?_))
    have hto : ∀ z, toFirst p q (inFirst p q z) = z := fun z =>
      Fin.ext (min_eq_left (Fin.is_le z))
    exact hcongr fx (hto a) (hto a') (funext fun t => hto (c t))
  · rw [hg₂ (Nat.le_add_right p a)]
    refine (dif_neg fun hh => ha' (Fin.ext (show (a' : ℕ) = 0 by
      have h' : p + (a' : ℕ) ≤ p := hh.2
      omega))).trans ((dif_pos ⟨h.map _, Nat.le_add_right p a⟩).trans
        (eq_of_heq ((cast_heq _ _).trans ?_)))
    have hto : ∀ z, toSecond p q (inSecond p q z) = z := fun z =>
      Fin.ext (Nat.add_sub_cancel_left p z)
    exact hcongr fy (hto a) (hto a') (funext fun t => hto (c t))

/-- Two simplices sharing a vertex glue. -/
theorem exists_glue (x : Simplex k C p) (y : Simplex k C q) (e : x.obj (Fin.last p) = y.obj 0) :
    ∃ z : Simplex k C (p + q),
      z.map (inFirst p q) = x ∧ z.map (inSecond p q) = y ∧ z.IsGlued (junction p q) := by
  classical
  let X : Fin (p + q + 1) → C := fun z =>
    if (z : ℕ) ≤ p then x.obj (toFirst p q z) else y.obj (toSecond p q z)
  have hX₁ : x.obj = X ∘ inFirst p q := funext fun z => by
    show x.obj z = if (z : ℕ) ≤ p then _ else _
    rw [if_pos (Fin.is_le z)]
    exact congrArg x.obj (Fin.ext (min_eq_left (Fin.is_le z)).symm)
  have hX₂ : y.obj = X ∘ inSecond p q := funext fun z => by
    show y.obj z = if p + (z : ℕ) ≤ p then _ else _
    split_ifs with h
    · have hz : z = 0 := Fin.ext (show (z : ℕ) = 0 by
        have h' : p + (z : ℕ) ≤ p := h
        omega)
      subst hz
      exact e.symm.trans (congrArg x.obj (Fin.ext (show p = min (p + 0) p by simp)))
    · exact congrArg y.obj (Fin.ext (show (z : ℕ) = p + z - p by omega))
  have e₁ := x.castObj_eq _ hX₁
  have e₂ := y.castObj_eq _ hX₂
  suffices H : ∀ (x' : Simplex k C p) (y' : Simplex k C q), x'.obj = X ∘ inFirst p q →
      y'.obj = X ∘ inSecond p q → ∃ z : Simplex k C (p + q),
        z.map (inFirst p q) = x' ∧ z.map (inSecond p q) = y' ∧ z.IsGlued (junction p q) from
    H x y hX₁ hX₂
  rintro ⟨_, fx, hxs, hxz, hxd, hxd'⟩ ⟨_, fy, hys, hyz, hyd, hyd'⟩ rfl rfl
  let x' : Simplex k C p := ⟨_, fx, hxs, hxz, hxd, hxd'⟩
  let y' : Simplex k C q := ⟨_, fy, hys, hyz, hyd, hyd'⟩
  obtain ⟨g, hfirst₀, hsecond₀, hsplit, hzero⟩ := exists_glueValues (X := X)
    (fun m i j c => if h : IsChain i j c then fx m i j c h else 0)
    (fun m i j c => if h : IsChain i j c then fy m i j c h else 0)
  have hfirst : ∀ {m} {a a' : Fin (p + 1)} {c : Fin m → Fin (p + 1)} (h : IsChain a a' c),
      g m (inFirst p q a) (inFirst p q a') (inFirst p q ∘ c) = fx m a a' c h :=
    fun {m a a' c} h => (hfirst₀ m a a' c h).trans (dif_pos h)
  have hsecond : ∀ {m} {a a' : Fin (q + 1)} {c : Fin m → Fin (q + 1)} (h : IsChain a a' c),
      g m (inSecond p q a) (inSecond p q a') (inSecond p q ∘ c) = fy m a a' c h :=
    fun {m a a' c} h => by
    by_cases ha' : a' = 0
    · subst ha'
      obtain rfl : a = 0 := le_antisymm h.le (Fin.zero_le _)
      obtain rfl : c = fun _ => (0 : Fin (q + 1)) :=
        funext fun t => le_antisymm (h.le_right t) (Fin.zero_le _)
      have h' : IsChain (Fin.last p) (Fin.last p) (fun _ : Fin m => Fin.last p) :=
        ⟨le_rfl, monotone_const, fun _ => le_rfl, fun _ => le_rfl⟩
      refine (hfirst h').trans ?_
      obtain _ | m := m
      · exact (hxs _ _ h').trans (hys _ _ h).symm
      · exact (hxz m _ _ _ h' fun hs => hs.lt.false).trans
          (hyz m _ _ _ h fun hs => hs.lt.false).symm
    · exact (hsecond₀ m a a' c h ha').trans (dif_pos h)
  have hcrossing_zero : ∀ {m i j} {c : Fin m → Fin (p + q + 1)}, i < junction p q →
      junction p q < j → ((∃ t, c t = junction p q) ∨ ¬ IsStrictChain i j c) → g m i j c = 0 :=
    fun hi hj h => hzero _ _ _ _ hi hj h
  let z : Simplex k C (p + q) :=
    { obj := X
      f := fun m i j c _ => g m i j c
      f_self := fun i c h => by
        rcases Nat.lt_or_ge p i with hi | hi
        · obtain ⟨a, rfl⟩ : ∃ a, inSecond p q a = i := ⟨_, inSecond_toSecond hi.le⟩
          obtain rfl : c = inSecond p q ∘ Fin.elim0 := funext fun t => t.elim0
          exact (hsecond ⟨le_rfl, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩).trans
            (hys a _ _)
        · obtain ⟨a, rfl⟩ : ∃ a, inFirst p q a = i := ⟨_, inFirst_toFirst hi⟩
          obtain rfl : c = inFirst p q ∘ Fin.elim0 := funext fun t => t.elim0
          exact (hfirst ⟨le_rfl, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩).trans
            (hxs a _ _)
      f_eq_zero := fun m i j c h hs => by
        rcases Nat.lt_or_ge p j with hjp | hjp
        · rcases Nat.lt_or_ge i p with hip | hip
          · exact hcrossing_zero (Fin.lt_def.2 hip) (Fin.lt_def.2 hjp) (.inr hs)
          · have hmem : ∀ {z}, i ≤ z → inSecond p q (toSecond p q z) = z := fun hz =>
              inSecond_toSecond (hip.trans (Fin.le_def.1 hz))
            obtain ⟨a, rfl⟩ : ∃ a, inSecond p q a = i := ⟨_, hmem le_rfl⟩
            obtain ⟨a', rfl⟩ : ∃ a', inSecond p q a' = j := ⟨_, hmem h.le⟩
            obtain ⟨c', rfl⟩ : ∃ c', inSecond p q ∘ c' = c :=
              ⟨toSecond p q ∘ c, funext fun t => hmem (h.left_le t)⟩
            have hm : ∀ {u v : Fin (q + 1)}, inSecond p q u ≤ inSecond p q v → u ≤ v :=
              fun {u v} huv => Fin.le_def.2 (Nat.le_of_add_le_add_left (Fin.le_def.1 huv))
            have hc' : IsChain a a' c' := ⟨hm h.le, fun u v huv => hm (h.mono huv),
              fun t => hm (h.left_le t), fun t => hm (h.le_right t)⟩
            refine (hsecond hc').trans (hyz m a a' c' hc' fun hs' => hs ?_)
            have hm' : StrictMono (inSecond p q) := fun u v huv =>
              Fin.lt_def.2 (Nat.add_lt_add_left (Fin.lt_def.1 huv) p)
            exact ⟨hm' hs'.lt, hm'.comp hs'.strictMono, fun t => hm' (hs'.left_lt t),
              fun t => hm' (hs'.lt_right t)⟩
        · have hmem : ∀ {z}, z ≤ j → inFirst p q (toFirst p q z) = z := fun hz =>
            inFirst_toFirst ((Fin.le_def.1 hz).trans hjp)
          obtain ⟨a, rfl⟩ : ∃ a, inFirst p q a = i := ⟨_, hmem h.le⟩
          obtain ⟨a', rfl⟩ : ∃ a', inFirst p q a' = j := ⟨_, hmem le_rfl⟩
          obtain ⟨c', rfl⟩ : ∃ c', inFirst p q ∘ c' = c :=
            ⟨toFirst p q ∘ c, funext fun t => hmem (h.le_right t)⟩
          exact (hfirst (m := m + 1) ⟨h.le, h.mono, h.left_le, h.le_right⟩).trans
            (hxz m a a' c' _ fun hs' =>
              hs ⟨hs'.lt, hs'.strictMono, hs'.left_lt, hs'.lt_right⟩)
      d_f_zero := fun i j c h hs => ?_
      d_f_succ := fun m i j c h hs => ?_ }
  swap
  · rcases Nat.lt_or_ge p j with hjp | hjp
    · rcases Nat.lt_or_ge i p with hip | hip
      · have hi : i < junction p q := Fin.lt_def.2 hip
        have hj : junction p q < j := Fin.lt_def.2 hjp
        obtain ⟨b, hb⟩ := exists_isCut (P := junction p q) (c := c) h.mono fun t => t.elim0
        have hb0 := hb.le
        obtain rfl : b = 0 := by omega
        rw [hsplit.split hi hj hs hb]
        have elim_chain : ∀ {M : ℕ} {a a' : Fin (M + 1)}, a ≤ a' → IsChain a a' Fin.elim0 :=
          fun ha => ⟨ha, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
        have he₂ : ∀ (e : Fin 0 → Fin (p + q + 1)) (a' : Fin (q + 1)),
            BoundaryEq g 0 (inSecond p q 0) (inSecond p q a') e := fun e a' => by
          obtain rfl : e = inSecond p q ∘ Fin.elim0 := funext fun t => t.elim0
          exact (congrArg _ (hsecond (elim_chain (Fin.zero_le a')))).trans
            (y'.d_f_zero' 0 a' _ _)
        have he₁ : ∀ (e : Fin 0 → Fin (p + q + 1)) (a : Fin (p + 1)),
            BoundaryEq g 0 (inFirst p q a) (inFirst p q (Fin.last p)) e := fun e a => by
          obtain rfl : e = inFirst p q ∘ Fin.elim0 := funext fun t => t.elim0
          exact (congrArg _ (hfirst (elim_chain (Fin.le_last a)))).trans
            (x'.d_f_zero' a (Fin.last p) _ _)
        refine Horn.d_two_zero rfl rfl _ ?_ ?_
        · obtain ⟨a', rfl⟩ : ∃ a', inSecond p q a' = j := ⟨_, inSecond_toSecond hjp.le⟩
          exact he₂ _ a'
        · obtain ⟨a, rfl⟩ : ∃ a, inFirst p q a = i := ⟨_, inFirst_toFirst hip.le⟩
          exact he₁ _ a
      · obtain ⟨a, rfl⟩ : ∃ a, inSecond p q a = i := ⟨_, inSecond_toSecond hip⟩
        obtain ⟨a', rfl⟩ : ∃ a', inSecond p q a' = j := ⟨_, inSecond_toSecond hjp.le⟩
        rw [show c = inSecond p q ∘ Fin.elim0 from funext fun t => t.elim0, hsecond (m := 0)
          ⟨Fin.le_def.2 (Nat.le_of_add_le_add_left (Fin.le_def.1 h.le)), fun t => t.elim0,
            fun t => t.elim0, fun t => t.elim0⟩]
        exact y'.d_f_zero' a a' _ _
    · obtain ⟨a', rfl⟩ : ∃ a', inFirst p q a' = j := ⟨_, inFirst_toFirst hjp⟩
      obtain ⟨a, rfl⟩ : ∃ a, inFirst p q a = i :=
        ⟨_, inFirst_toFirst ((Fin.le_def.1 h.le).trans hjp)⟩
      rw [show c = inFirst p q ∘ Fin.elim0 from funext fun t => t.elim0,
        hfirst (m := 0) ⟨h.le, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩]
      exact x'.d_f_zero' a a' _ _
  swap
  · show _ = rhs g m i j c
    have heqSecond : ∀ {l} {a a' : Fin (p + q + 1)} {e : Fin l → Fin (p + q + 1)},
        p ≤ (a : ℕ) → IsChain a a' e → BoundaryEq g l a a' e := by
      intro l a a' e ha he
      have hmem : ∀ {z}, a ≤ z → inSecond p q (toSecond p q z) = z := fun hz =>
        inSecond_toSecond (ha.trans (Fin.le_def.1 hz))
      have hc' := he.map (toSecond p q)
      rw [← hmem le_rfl, ← hmem he.le, ← show inSecond p q ∘ (toSecond p q ∘ e) = e from
        funext fun t => hmem (he.left_le t)]
      cases l with
      | zero => exact (congrArg _ (hsecond hc')).trans (y'.d_f_zero' _ _ _ hc')
      | succ l =>
        refine ((congrArg _ (hsecond hc')).trans (y'.d_f_succ' l _ _ _ hc')).trans ?_
        exact Finset.sum_congr rfl fun t _ => congrArg _ (congrArg₂ (· - ·)
          (hsecond (hc'.delete t)).symm (congrArg₂ (fun u v => EnrichedDGCategory.comp (k := k)
            ((l - t : ℕ) : ℤ) ((t : ℕ) : ℤ) (l : ℤ) (by omega) u v)
              (hsecond (hc'.upper t)) (hsecond (hc'.lower t))).symm)
    have heqFirst : ∀ {l} {a a' : Fin (p + q + 1)} {e : Fin l → Fin (p + q + 1)},
        (a' : ℕ) ≤ p → IsChain a a' e → BoundaryEq g l a a' e := by
      intro l a a' e ha he
      have hmem : ∀ {z}, z ≤ a' → inFirst p q (toFirst p q z) = z := fun hz =>
        inFirst_toFirst ((Fin.le_def.1 hz).trans ha)
      have hc' := he.map (toFirst p q)
      rw [← hmem he.le, ← hmem le_rfl, ← show inFirst p q ∘ (toFirst p q ∘ e) = e from
        funext fun t => hmem (he.le_right t)]
      cases l with
      | zero => exact (congrArg _ (hfirst hc')).trans (x'.d_f_zero' _ _ _ hc')
      | succ l =>
        refine ((congrArg _ (hfirst hc')).trans (x'.d_f_succ' l _ _ _ hc')).trans ?_
        exact Finset.sum_congr rfl fun t _ => congrArg _ (congrArg₂ (· - ·)
          (hfirst (hc'.delete t)).symm (congrArg₂ (fun u v => EnrichedDGCategory.comp (k := k)
            ((l - t : ℕ) : ℤ) ((t : ℕ) : ℤ) (l : ℤ) (by omega) u v)
              (hfirst (hc'.upper t)) (hfirst (hc'.lower t))).symm)
    rcases Nat.lt_or_ge p j with hjp | hjp
    swap
    · exact heqFirst hjp h
    rcases Nat.lt_or_ge i p with hip | hip
    swap
    · exact heqSecond hip h
    have hi : i < junction p q := Fin.lt_def.2 hip
    have hj : junction p q < j := Fin.lt_def.2 hjp
    by_cases hmem : ∃ t, c t = junction p q
    · obtain ⟨t₀, ht₀⟩ := hmem
      rw [rhs_through hsplit hi hj hs ht₀, hcrossing_zero hi hj (.inl ⟨t₀, ht₀⟩), map_zero]
    obtain ⟨b, hb⟩ := exists_isCut h.mono fun t e => hmem ⟨t, e⟩
    rw [hsplit.split hi hj hs hb, rhs_crossing hsplit hi hj hs hb]
    refine d_two_eq (g := g) _ _ _ (heqSecond le_rfl ?_) (heqFirst le_rfl ?_)
    · exact ⟨hj.le, fun _ _ e => h.mono (Fin.mk_le_mk.2 (Nat.add_le_add_left e b)),
        fun r => (hb.gt _ (Nat.le_add_right _ _)).le, fun r => h.le_right _⟩
    · exact ⟨hi.le, fun _ _ e => h.mono (Fin.mk_le_mk.2 e), fun r => h.left_le _,
        fun r => (hb.lt _ r.isLt).le⟩
  refine ⟨z, Simplex.ext_of_f rfl (heq_of_eq ?_), Simplex.ext_of_f rfl (heq_of_eq ?_), ?_⟩
  · funext m a a' c h
    exact hfirst h
  · funext m a a' c h
    exact hsecond h
  · refine ⟨fun {m i j c b} hi hj hc hb => ?_, fun hi hj hc hmem => ?_⟩
    · have hu : IsChain (junction p q) j (cutUpper b c) := ⟨hj.le, fun _ _ e =>
        hc.strictMono.monotone (Fin.mk_le_mk.2 (Nat.add_le_add_left e b)),
        fun r => (hb.gt _ (Nat.le_add_right _ _)).le, fun r => (hc.lt_right _).le⟩
      have hl : IsChain i (junction p q) (cutLower hb.le c) := ⟨hi.le, fun _ _ e =>
        hc.strictMono.monotone (Fin.mk_le_mk.2 e), fun r => (hc.left_lt _).le,
        fun r => (hb.lt _ r.isLt).le⟩
      unfold two
      rw [rawValue_eq z hc.isChain, rawValue_eq z hu, rawValue_eq z hl]
      exact hsplit.split hi hj hc hb
    · rw [rawValue_eq z hc.isChain]
      exact hcrossing_zero hi hj (.inl hmem)

end Construction

end Simplex

end InfinityCat.DGNerve
