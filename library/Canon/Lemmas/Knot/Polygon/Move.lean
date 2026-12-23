/-
Triangle moves of a polygonal link, followed by the piecewise linear paths around it.
-/
import Canon.Lemmas.Knot.Polygon.Realises
import Canon.Lemmas.Knot.PolyPath

/-!
# Triangle moves and realisations

A triangle move of an embedded polygonal link (`PolyLink.Move`) replaces an edge `A B` by the two
edges `A C`, `C B`.  We follow the move by the piecewise linear paths around the polygonal link:
the time at which the path passes the midpoint of the edge becomes a break point, and the
midpoint slides to `C`.  All polygonal links on the way are embedded, so the smooth links near
the paths stay in one isotopy class.

* `Knot.IsBreakSet.isPLPath_of_gaps`: a path that is affine between any two consecutive break
  points is piecewise linear.
* `Knot.IsBreakSet.exists_interpolation`: every periodic assignment of values to the break points
  extends to a periodic piecewise linear function.
* `Knot.IsPLPath.superset`, `Knot.IsPLPath.add_smul`: adding break points, and adding a piecewise
  linear multiple of a fixed vector.
* `Knot.Realises.insert_time`: a new break point on an edge.
* `Knot.Realises.replace_vertex`: a vertex of a realised polygonal link is moved.
* `Knot.Realises.move`: a realisation of a polygonal link gives a realisation of the result of a
  triangle move, with the same isotopy class of nearby smooth links.
-/

open scoped Manifold

open PolyLink

namespace Knot

section Interpolation

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {B : Set ℝ} {γ : ℝ}

/-- A path that is affine between any two consecutive break points is piecewise linear. -/
theorem IsBreakSet.isPLPath_of_gaps (h : IsBreakSet B γ) {q : ℝ → E}
    (hq : ∀ a b, IsGap B a b → ∀ x ∈ Set.Icc a b, q x = q a + ((x - a) / (b - a)) • (q b - q a)) :
    IsPLPath B γ q := by
  refine ⟨h.gap, fun a b hab hfree x hx => ?_⟩
  obtain ⟨a₀, b₀, hg, ha₀, hb₀⟩ := h.exists_gap_of_inter_eq_empty hfree
  have hne : b₀ - a₀ ≠ 0 := (sub_pos.2 hg.2.2.1).ne'
  rw [hq a₀ b₀ hg x ⟨ha₀.trans hx.1, hx.2.trans hb₀⟩, hq a₀ b₀ hg a ⟨ha₀, hab.le.trans hb₀⟩,
    hq a₀ b₀ hg b ⟨ha₀.trans hab.le, hb₀⟩]
  exact affine_two_point (q a₀) (q b₀ - q a₀) a₀ (b₀ - a₀) a b x hab.ne hne

/-- Break points may be added to a piecewise linear path. -/
theorem IsPLPath.superset {B' : Set ℝ} {γ' : ℝ} {q : ℝ → E} (h : IsPLPath B γ q) (hB : B ⊆ B')
    (hgap : ∀ b ∈ B', ∀ b' ∈ B', b < b' → γ' ≤ b' - b) : IsPLPath B' γ' q := by
  refine ⟨hgap, fun a b hab hfree => h.2 a b hab ?_⟩
  apply Set.eq_empty_of_subset_empty
  rw [← hfree]
  exact Set.inter_subset_inter_right _ hB

/-- The sum of a piecewise linear path and a piecewise linear multiple of a fixed vector is
piecewise linear. -/
theorem IsPLPath.add_smul {q : ℝ → E} {τ : ℝ → ℝ} (h : IsPLPath B γ q) (hτ : IsPLPath B γ τ)
    (D : E) : IsPLPath B γ fun x => q x + τ x • D := by
  refine ⟨h.1, fun a b hab hfree x hx => ?_⟩
  simp only
  rw [h.2 a b hab hfree x hx, hτ.2 a b hab hfree x hx]
  simp only [smul_eq_mul]
  module

/-- **Piecewise linear interpolation.**  Every periodic function on a set of break points extends
to a periodic piecewise linear function with these break points. -/
theorem IsBreakSet.exists_interpolation (h : IsBreakSet B γ) (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) :
    ∃ τ : ℝ → ℝ, Function.Periodic τ (2 * Real.pi) ∧ (∀ x ∈ B, τ x = f x) ∧ IsPLPath B γ τ := by
  choose α β hαβ using h.exists_gap
  have hgapf : ∀ a b, IsGap B a b → ∀ x, a ≤ x → x < b → α x = a ∧ β x = b := by
    intro a b hg x hax hxb
    rcases (hαβ x).1.eq_or_eq hg ⟨(hαβ x).2.1, (hαβ x).2.2.le⟩ ⟨hax, hxb.le⟩ with
      h1 | ⟨h1, _⟩ | ⟨_, h1⟩
    · exact h1
    · exact absurd h1 (hαβ x).2.2.ne
    · exact absurd h1 hxb.ne
  have hτ : ∀ a b, IsGap B a b → ∀ x, a ≤ x → x < b →
      f (α x) + ((x - α x) / (β x - α x)) * (f (β x) - f (α x)) =
        f a + ((x - a) / (b - a)) * (f b - f a) := by
    intro a b hg x hax hxb
    obtain ⟨h1, h2⟩ := hgapf a b hg x hax hxb
    rw [h1, h2]
  have hB : ∀ x ∈ B, f (α x) + ((x - α x) / (β x - α x)) * (f (β x) - f (α x)) = f x := by
    intro x hx
    have h1 : α x = x := by
      rcases (hαβ x).2.1.eq_or_lt with h1 | h1
      · exact h1
      · exact ((hαβ x).1.notMem hx h1 (hαβ x).2.2).elim
    rw [h1, sub_self, zero_div, zero_mul, add_zero]
  refine ⟨fun x => f (α x) + ((x - α x) / (β x - α x)) * (f (β x) - f (α x)), ?_, hB,
    h.isPLPath_of_gaps fun a b hg x hx => ?_⟩
  · intro x
    have hs := (hαβ x).1.shift h 1
    simp only [Int.cast_one, one_mul] at hs
    simp only
    rw [hτ _ _ hs (x + 2 * Real.pi) (by linarith [(hαβ x).2.1]) (by linarith [(hαβ x).2.2]),
      hf (α x), hf (β x)]
    congr 2
    ring
  · rw [hB a hg.1, hB b hg.2.1, smul_eq_mul]
    rcases hx.2.eq_or_lt with rfl | hxb
    · rw [hB x hg.2.1, div_self (sub_pos.2 hg.2.2.1).ne']
      ring
    · exact hτ a b hg x hx.1 hxb

end Interpolation

variable {n : ℕ}

namespace Realises

variable {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}

/-- One component of a realisation may be replaced by a closed polygon with a path around it. -/
theorem update (h : Realises P B γ q) (i : Fin n) {l' : List R3} {B' : Set ℝ} {γ' : ℝ}
    {q' : ℝ → R3} (hγ : γ' ≤ γ) (hbreaks : IsBreakSet B' γ') (hpl : IsPLPath B' γ' q')
    (hper : Function.Periodic q' (2 * Real.pi))
    (hedge : ∀ e ∈ edgeList l', ∃ a b, IsGap B' a b ∧ q' a = e.1 ∧ q' b = e.2)
    (hmem : ∀ a b, IsGap B' a b → (q' a, q' b) ∈ edgeList l')
    (hinj : ∀ a b, a ∈ B' → b ∈ B' → q' a = q' b → ∃ k : ℤ, a - b = k * (2 * Real.pi)) :
    Realises (Function.update P i l') (Function.update B i B') γ' (Function.update q i q') := by
  have hγ' := hbreaks.pos
  refine ⟨lt_of_le_of_lt hγ h.lt_pi, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, fun j => ?_⟩
  all_goals
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      assumption
    · simp only [Function.update_of_ne hj]
      first
        | exact (h.breaks j).mono hγ' hγ
        | exact (h.pl j).mono hγ
        | exact h.periodic j
        | exact h.edge_mem j
        | exact h.mem_edge j
        | exact h.inj_breaks j

/-- The edges of a closed polygon with first vertices `A`, `X`, `Bv`, run through by a path that
passes `A`, `X`, `Bv` at three consecutive break points `a`, `t`, `b`: it suffices to control
the remaining edges. -/
theorem edges_of_three {A X Bv : R3} {l : List R3} {B' : Set ℝ} {γ' : ℝ} {q' : ℝ → R3}
    {a t b : ℝ} (hB' : IsBreakSet B' γ') (hper : Function.Periodic q' (2 * Real.pi))
    (hat : IsGap B' a t) (htb : IsGap B' t b) (hqa : q' a = A) (hqt : q' t = X) (hqb : q' b = Bv)
    (hrest_edge : ∀ e ∈ (Bv :: l).zip (l ++ [A]),
      ∃ a' b', IsGap B' a' b' ∧ q' a' = e.1 ∧ q' b' = e.2)
    (hrest_mem : ∀ a' b', IsGap B' a' b' → (∀ m : ℤ, a' ≠ t + m * (2 * Real.pi)) →
      (∀ m : ℤ, b' ≠ t + m * (2 * Real.pi)) → (q' a', q' b') ∈ (Bv :: l).zip (l ++ [A])) :
    (∀ e ∈ edgeList (A :: X :: Bv :: l), ∃ a b, IsGap B' a b ∧ q' a = e.1 ∧ q' b = e.2) ∧
      ∀ a b, IsGap B' a b → (q' a, q' b) ∈ edgeList (A :: X :: Bv :: l) := by
  rw [edgeList_cons_cons_cons]
  constructor
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨a, t, hat, hqa, hqt⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨t, b, htb, hqt, hqb⟩
    · exact hrest_edge e he
  · intro a' b' hg
    by_cases h1 : ∃ m : ℤ, a' = t + m * (2 * Real.pi)
    · obtain ⟨m, rfl⟩ := h1
      have hb' := hg.eq_of_left (htb.shift hB' m)
      subst hb'
      rw [(hper.int_mul m) t, (hper.int_mul m) b, hqt, hqb]
      simp
    by_cases h2 : ∃ m : ℤ, b' = t + m * (2 * Real.pi)
    · obtain ⟨m, rfl⟩ := h2
      have ha' := hg.eq_of_right (hat.shift hB' m)
      subst ha'
      rw [(hper.int_mul m) a, (hper.int_mul m) t, hqa, hqt]
      simp
    · push Not at h1 h2
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrest_mem a' b' hg h1 h2))

/-- **A new break point on an edge.**  Let the path `q i` of a realisation of an embedded
polygonal link run through the edge `A Bv` between the consecutive break points `a < b`.  For
`a < t < b`, the same paths realise the polygonal link with the new vertex `q i t` on that edge,
with `t` and its translates as new break points. -/
theorem insert_time (h : Realises P B γ q) (hP : P.Embedded) {i : Fin n} {A Bv : R3}
    {l : List R3} (hrot : (P i).IsRotated (A :: Bv :: l)) {a b t : ℝ} (hg : IsGap (B i) a b)
    (hqa : q i a = A) (hqb : q i b = Bv) (hat : a < t) (htb : t < b) :
    ∃ B₁ γ₁, Realises (Function.update P i (A :: q i t :: Bv :: l)) B₁ γ₁ q ∧
      IsGap (B₁ i) a t ∧ IsGap (B₁ i) t b := by
  have hπ := Real.two_pi_pos
  have hBi := h.breaks i
  have hb2π := hg.le_two_pi hBi
  set T : Set ℝ := {x | ∃ m : ℤ, x = t + m * (2 * Real.pi)} with hT
  set γ₁ := min γ (min (t - a) (b - t)) with hγ₁
  have hγ₁pos : 0 < γ₁ := lt_min (h.pos i) (lt_min (by linarith) (by linarith))
  have hγ₁γ : γ₁ ≤ γ := min_le_left _ _
  have hγ₁a : γ₁ ≤ t - a := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₁b : γ₁ ≤ b - t := (min_le_right _ _).trans (min_le_right _ _)
  have hnd : (A :: Bv :: l).Nodup := hrot.nodup_iff.1 (hP.nodup i)
  -- the old break points around a translate of `t`
  have hleft : ∀ x ∈ B i, ∀ m : ℤ, x < t + m * (2 * Real.pi) → x ≤ a + m * (2 * Real.pi) := by
    intro x hx m hxt
    by_contra hcon
    push Not at hcon
    exact (hg.shift hBi m).notMem hx hcon (by linarith)
  have hright : ∀ x ∈ B i, ∀ m : ℤ, t + m * (2 * Real.pi) < x → b + m * (2 * Real.pi) ≤ x := by
    intro x hx m hxt
    by_contra hcon
    push Not at hcon
    exact (hg.shift hBi m).notMem hx (by linarith) hcon
  -- two translates of `t`
  have hTT : ∀ m m' : ℤ, t + m * (2 * Real.pi) < t + m' * (2 * Real.pi) →
      (m : ℝ) + 1 ≤ m' := by
    intro m m' hlt
    have h1 : (m : ℝ) < m' := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have h2 : m < m' := by exact_mod_cast h1
    have h3 : m + 1 ≤ m' := by omega
    exact_mod_cast h3
  have hbreaks : IsBreakSet (B i ∪ T) γ₁ := by
    refine ⟨hγ₁pos, hBi.nonempty.mono Set.subset_union_left, ?_, ?_, ?_⟩
    · rintro x (hx | ⟨m, rfl⟩)
      · exact Or.inl (hBi.add_mem x hx)
      · exact Or.inr ⟨m + 1, by push_cast; ring⟩
    · rintro x (hx | ⟨m, rfl⟩)
      · exact Or.inl (hBi.sub_mem x hx)
      · exact Or.inr ⟨m - 1, by push_cast; ring⟩
    · rintro x (hx | ⟨m, rfl⟩) y (hy | ⟨m', rfl⟩) hxy
      · exact hγ₁γ.trans (hBi.gap x hx y hy hxy)
      · have := hleft x hx m' hxy
        linarith
      · have := hright y hy m hxy
        linarith
      · have := hTT m m' hxy
        have := h.lt_pi
        have := Real.pi_pos
        nlinarith
  have hgat : IsGap (B i ∪ T) a t := by
    refine ⟨Or.inl hg.1, Or.inr ⟨0, by simp⟩, hat, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hay, hyt⟩ (hy | ⟨m, rfl⟩)
    · exact hg.notMem hy hay (by linarith)
    · have h1 := hTT m 0 (by simpa using hyt)
      simp only [Int.cast_zero] at h1
      nlinarith
  have hgtb : IsGap (B i ∪ T) t b := by
    refine ⟨Or.inr ⟨0, by simp⟩, Or.inl hg.2.1, htb, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hty, hyb⟩ (hy | ⟨m, rfl⟩)
    · exact hg.notMem hy (by linarith) hyb
    · have h1 := hTT 0 m (by simpa using hty)
      simp only [Int.cast_zero] at h1
      nlinarith
  have hrest1 : ∀ e ∈ (Bv :: l).zip (l ++ [A]), e.1 ≠ A := by
    intro e he hA
    have h1 := (List.of_mem_zip (a := e.1) (b := e.2) he).1
    rw [hA] at h1
    exact (List.nodup_cons.1 hnd).1 h1
  have hedges : ∀ e, e ∈ edgeList (P i) ↔ e = (A, Bv) ∨ e ∈ (Bv :: l).zip (l ++ [A]) := by
    intro e
    rw [mem_edgeList_of_isRotated hrot, edgeList_cons_cons, List.mem_cons]
  have h12 := edges_of_three (X := q i t) (l := l) hbreaks (h.periodic i) hgat hgtb hqa rfl
    hqb ?_ ?_
  · obtain ⟨h1, h2⟩ := h12
    refine ⟨Function.update B i (B i ∪ T), γ₁, ?_, ?_, ?_⟩
    · have h3 := h.update i hγ₁γ hbreaks ((h.pl i).superset Set.subset_union_left hbreaks.gap)
        (h.periodic i) h1 h2 (fun x y _ _ hxy => (h.injective hP i i x y hxy).2)
      rwa [Function.update_eq_self] at h3
    · rw [Function.update_self]
      exact hgat
    · rw [Function.update_self]
      exact hgtb
  · -- the other edges are still run through between consecutive break points
    intro e he
    obtain ⟨a', b', hg', ha', hb'⟩ := h.edge_mem i e ((hedges e).2 (Or.inr he))
    refine ⟨a', b', ⟨Or.inl hg'.1, Or.inl hg'.2.1, hg'.2.2.1, ?_⟩, ha', hb'⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨hay, hyb⟩ (hy | ⟨m, rfl⟩)
    · exact hg'.notMem hy hay hyb
    · obtain ⟨e1, e2⟩ := (hg.shift hBi m).eq_of_mem_Ioo hg' ⟨by linarith, by linarith⟩ ⟨hay, hyb⟩
      apply hrest1 e he
      rw [← ha', ← e1, (h.periodic i).int_mul m a, hqa]
  · -- a gap of the new break points away from `t` is a gap of the old ones
    intro a' b' hg' hna hnb
    have ha'B : a' ∈ B i := by
      rcases hg'.1 with h1 | ⟨m, h1⟩
      · exact h1
      · exact absurd h1 (hna m)
    have hb'B : b' ∈ B i := by
      rcases hg'.2.1 with h1 | ⟨m, h1⟩
      · exact h1
      · exact absurd h1 (hnb m)
    have hg'' : IsGap (B i) a' b' := by
      refine ⟨ha'B, hb'B, hg'.2.2.1, ?_⟩
      apply Set.eq_empty_of_subset_empty
      rw [← hg'.2.2.2]
      exact Set.inter_subset_inter_right _ Set.subset_union_left
    rcases (hedges _).1 (h.mem_edge i a' b' hg'') with h1 | h1
    · exfalso
      have hA : q i a' = q i a := by rw [(Prod.mk.inj h1).1, hqa]
      obtain ⟨k, hk⟩ := h.inj_breaks i a' a ha'B hg.1 hA
      have ha'eq : a' = a + k * (2 * Real.pi) := by linarith
      subst ha'eq
      have hb'eq := hg''.eq_of_left (hg.shift hBi k)
      subst hb'eq
      exact hg'.notMem (Or.inr ⟨k, rfl⟩) (by linarith) (by linarith)
    · exact h1

/-- **Moving a vertex.**  Let the path `q i` of a realisation pass the consecutive vertices `A`,
`M`, `Bv` at the consecutive break points `a`, `t`, `b`, and let `τ` be a periodic piecewise linear
function with the same break points which is `1` at `t` and vanishes at the other break points
of a period.  Then the path `q i + τ • (C - M)` realises the polygonal link with `M` replaced by a
point `C` which is not one of its other vertices. -/
theorem replace_vertex (h : Realises P B γ q) {i : Fin n} {A M Bv : R3} {l : List R3}
    (hPi : P i = A :: M :: Bv :: l) (hnd : (A :: M :: Bv :: l).Nodup) {a t b : ℝ}
    (hat : IsGap (B i) a t) (htb : IsGap (B i) t b) (hqa : q i a = A) (hqt : q i t = M)
    (hqb : q i b = Bv) {τ : ℝ → ℝ} (hτper : Function.Periodic τ (2 * Real.pi)) (hτt : τ t = 1)
    (hτ0 : ∀ x ∈ B i, (∀ m : ℤ, x ≠ t + m * (2 * Real.pi)) → τ x = 0)
    (hτpl : IsPLPath (B i) γ τ) {C : R3} (hC : C ∉ A :: Bv :: l) :
    Realises (Function.update P i (A :: C :: Bv :: l)) B γ
      (Function.update q i fun x => q i x + τ x • (C - M)) := by
  have hBi := h.breaks i
  have hper := h.periodic i
  have hAM : A ≠ M := fun hAM => (List.nodup_cons.1 hnd).1 (hAM ▸ List.mem_cons_self)
  have hM1 : M ∉ Bv :: l := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
  have hM2 : M ∉ l ++ [A] := by
    intro hM
    rcases List.mem_append.1 hM with hM | hM
    · exact hM1 (List.mem_cons_of_mem _ hM)
    · exact hAM (List.mem_singleton.1 hM).symm
  -- the new path at the break points
  have hTM : ∀ m : ℤ, q i (t + m * (2 * Real.pi)) = M := fun m => by
    rw [(hper.int_mul m) t, hqt]
  have hT : ∀ m : ℤ, q i (t + m * (2 * Real.pi)) + τ (t + m * (2 * Real.pi)) • (C - M) = C := by
    intro m
    rw [hTM m, (hτper.int_mul m) t, hτt, one_smul, add_sub_cancel]
  have hN : ∀ x ∈ B i, (∀ m : ℤ, x ≠ t + m * (2 * Real.pi)) →
      q i x + τ x • (C - M) = q i x := by
    intro x hx hxT
    rw [hτ0 x hx hxT, zero_smul, add_zero]
  have hN' : ∀ x ∈ B i, q i x ≠ M → q i x + τ x • (C - M) = q i x := fun x hx hxM =>
    hN x hx fun m hm => hxM (hm ▸ hTM m)
  have hMT : ∀ x ∈ B i, q i x = M → ∃ m : ℤ, x = t + m * (2 * Real.pi) := by
    intro x hx hxM
    obtain ⟨k, hk⟩ := h.inj_breaks i x t hx hat.2.1 (hxM.trans hqt.symm)
    exact ⟨k, by linarith⟩
  have hCne : ∀ y ∈ B i, (∀ m : ℤ, y ≠ t + m * (2 * Real.pi)) → q i y ≠ C := by
    intro y hy hyT hyC
    have hy' := h.apply_mem hy
    rw [hPi, hyC] at hy'
    rcases List.mem_cons.1 hy' with h1 | h1
    · exact hC (h1 ▸ List.mem_cons_self)
    rcases List.mem_cons.1 h1 with h1 | h1
    · obtain ⟨k, hk⟩ := hMT y hy (hyC.trans h1)
      exact hyT k hk
    · exact hC (List.mem_cons_of_mem _ h1)
  have hedges : edgeList (P i) = (A, M) :: (M, Bv) :: (Bv :: l).zip (l ++ [A]) := by
    rw [hPi, edgeList_cons_cons_cons]
  have hper' : Function.Periodic (fun x => q i x + τ x • (C - M)) (2 * Real.pi) := by
    intro x
    simp only
    rw [hper x, hτper x]
  have h12 := edges_of_three (q' := fun x => q i x + τ x • (C - M)) (X := C) (l := l) hBi
    hper' hat htb ((hN' a hat.1 (by rw [hqa]; exact hAM)).trans hqa)
    (by simpa using hT 0)
    ((hN' b htb.2.1 (by rw [hqb]; exact fun hb => hM1 (hb ▸ List.mem_cons_self))).trans hqb)
    ?_ ?_
  · obtain ⟨h1, h2⟩ := h12
    have h3 := h.update i le_rfl hBi ((h.pl i).add_smul hτpl (C - M)) hper' h1 h2 ?_
    · rwa [Function.update_eq_self] at h3
    · intro x y hx hy hxy
      by_cases hxT : ∃ m : ℤ, x = t + m * (2 * Real.pi)
      · obtain ⟨m, rfl⟩ := hxT
        by_cases hyT : ∃ m' : ℤ, y = t + m' * (2 * Real.pi)
        · obtain ⟨m', rfl⟩ := hyT
          exact ⟨m - m', by push_cast; ring⟩
        · push Not at hyT
          rw [hT m, hN y hy hyT] at hxy
          exact absurd hxy.symm (hCne y hy hyT)
      · push Not at hxT
        by_cases hyT : ∃ m' : ℤ, y = t + m' * (2 * Real.pi)
        · obtain ⟨m', rfl⟩ := hyT
          rw [hT m', hN x hx hxT] at hxy
          exact absurd hxy (hCne x hx hxT)
        · push Not at hyT
          rw [hN x hx hxT, hN y hy hyT] at hxy
          exact h.inj_breaks i x y hx hy hxy
  · intro e he
    obtain ⟨a', b', hg', ha', hb'⟩ := h.edge_mem i e (by
      rw [hedges]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    have he1 : e.1 ∈ Bv :: l := (List.of_mem_zip (a := e.1) (b := e.2) he).1
    have he2 : e.2 ∈ l ++ [A] := (List.of_mem_zip (a := e.1) (b := e.2) he).2
    refine ⟨a', b', hg', ?_, ?_⟩
    · show q i a' + τ a' • (C - M) = e.1
      rw [hN' a' hg'.1 (by rw [ha']; exact fun hM => hM1 (hM ▸ he1)), ha']
    · show q i b' + τ b' • (C - M) = e.2
      rw [hN' b' hg'.2.1 (by rw [hb']; exact fun hM => hM2 (hM ▸ he2)), hb']
  · intro a' b' hg' hna hnb
    show (q i a' + τ a' • (C - M), q i b' + τ b' • (C - M)) ∈ _
    rw [hN a' hg'.1 hna, hN b' hg'.2.1 hnb]
    have h3 := h.mem_edge i a' b' hg'
    rw [hedges] at h3
    rcases List.mem_cons.1 h3 with h4 | h4
    · obtain ⟨m, hm⟩ := hMT b' hg'.2.1 (Prod.mk.inj h4).2
      exact absurd hm (hnb m)
    rcases List.mem_cons.1 h4 with h4 | h4
    · obtain ⟨m, hm⟩ := hMT a' hg'.1 (Prod.mk.inj h4).1
      exact absurd hm (hna m)
    · exact h4

/-- **A triangle move of a realised polygonal link.**  Let `q` be a realisation of an embedded
polygonal link `P` and let `P'` arise from `P` by a triangle move.  Then `P'` has a realisation
`q'` such that the smooth links near `q'` are isotopic to the smooth links near `q`. -/
theorem move (h : Realises P B γ q) (hP : P.Embedded) {P' : PolyLink n} (hmove : Move P P')
    {L : Link 𝓘(ℝ, R3) R3 n} (hL : NearIso q L) :
    ∃ B' γ' q', Realises P' B' γ' q' ∧ NearIso q' L := by
  obtain ⟨i, A, Bv, C, l, hrot, rfl, hC | ⟨hC, hT⟩⟩ := hmove
  · -- subdivision of an edge: the path is not changed
    have hAB : (A, Bv) ∈ edgeList (P i) :=
      (mem_edgeList_of_isRotated hrot).2 (by simp [edgeList_cons_cons])
    obtain ⟨a, b, hg, hqa, hqb⟩ := h.edge_mem i _ hAB
    have hba : 0 < b - a := sub_pos.2 hg.2.2.1
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_openSegment_iff.1 hC
    have hat : a < a + s * (b - a) := by nlinarith
    have htb : a + s * (b - a) < b := by nlinarith
    obtain ⟨B₁, γ₁, hR, -, -⟩ := h.insert_time hP hrot hg hqa hqb hat htb
    have hqt : q i (a + s * (b - a)) = A + s • (Bv - A) := by
      rw [h.apply_of_gap hg hat.le htb.le, hqa, hqb]
      congr 2
      field_simp
      ring
    rw [hqt] at hR
    exact ⟨B₁, γ₁, q, hR, hL⟩
  · -- a triangle: the midpoint of the edge slides to the new vertex
    have hAB : (A, Bv) ∈ edgeList (P i) :=
      (mem_edgeList_of_isRotated hrot).2 (by simp [edgeList_cons_cons])
    obtain ⟨a, b, hg, hqa, hqb⟩ := h.edge_mem i _ hAB
    have hba : 0 < b - a := sub_pos.2 hg.2.2.1
    have hat : a < (a + b) / 2 := by linarith
    have htb : (a + b) / 2 < b := by linarith
    obtain ⟨B₁, γ₁, hR, hg1, hg2⟩ := h.insert_time hP hrot hg hqa hqb hat htb
    generalize htdef : (a + b) / 2 = t at hat htb hR hg1 hg2
    have hMopen : q i t ∈ openSegment ℝ A Bv := by
      rw [mem_openSegment_iff]
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      rw [h.apply_of_gap hg hat.le htb.le, hqa, hqb]
      congr 2
      rw [← htdef]
      field_simp
      ring
    generalize hMdef : q i t = M at hR hMopen
    -- a piecewise linear function which is `1` at `t` and `0` at the other break points
    have hfper : Function.Periodic
        (Set.indicator {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)} fun _ => (1 : ℝ))
        (2 * Real.pi) := by
      intro x
      have hiff : x + 2 * Real.pi ∈ {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)} ↔
          x ∈ {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)} := by
        constructor
        · rintro ⟨m, hm⟩
          exact ⟨m - 1, by push_cast; linarith⟩
        · rintro ⟨m, hm⟩
          exact ⟨m + 1, by push_cast; linarith⟩
      by_cases hx : x ∈ {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)}
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx (hiff.1 h'))]
    obtain ⟨τ, hτper, hτB, hτpl⟩ := (hR.breaks i).exists_interpolation _ hfper
    have hτt : τ t = 1 := by
      rw [hτB t hg1.2.1]
      exact Set.indicator_of_mem (s := {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)})
        ⟨0, by simp⟩ _
    have hτ0 : ∀ x ∈ B₁ i, (∀ m : ℤ, x ≠ t + m * (2 * Real.pi)) → τ x = 0 := by
      intro x hx hxT
      rw [hτB x hx]
      exact Set.indicator_of_notMem (s := {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)})
        (fun ⟨m, hm⟩ => hxT m hm) _
    -- the polygonal links and the paths on the way
    have hnd₁ : (A :: M :: Bv :: l).Nodup := by
      have h1 := (hP.insert_of_mem_openSegment hrot hMopen).nodup i
      rwa [Function.update_self] at h1
    have hRu : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        Realises (Function.update P i (A :: AffineMap.lineMap M C u :: Bv :: l)) B₁ γ₁
          (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) ∧
        Embedded (Function.update P i (A :: AffineMap.lineMap M C u :: Bv :: l)) := by
      intro u hu
      have hE := hP.insert_lineMap hrot hC hT hMopen hu
      have hnd := hE.nodup i
      rw [Function.update_self] at hnd
      have hCu : AffineMap.lineMap M C u ∉ A :: Bv :: l := by
        intro hmem
        rcases List.mem_cons.1 hmem with h1 | h1
        · exact (List.nodup_cons.1 hnd).1 (h1 ▸ List.mem_cons_self)
        · exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 h1
      have h1 := hR.replace_vertex (Function.update_self i _ P) hnd₁ hg1 hg2 hqa hMdef hqb hτper
        hτt hτ0 hτpl hCu
      rw [Function.update_idem] at h1
      exact ⟨h1, hE⟩
    have h1 := (hRu 1 ⟨zero_le_one, le_rfl⟩).1
    rw [AffineMap.lineMap_apply_one] at h1
    refine ⟨B₁, γ₁, _, h1, ?_⟩
    have hγ₁ := hR.pos i
    -- the straight-line homotopy between the two paths is the family of the paths on the way
    have hfam : ∀ (u : ℝ) (j : Fin n) (x : ℝ),
        (1 - u) • q j x + u • (Function.update q i fun x => q i x + τ x • (C - M)) j x =
          (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) j x := by
      intro u j x
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, AffineMap.lineMap_apply_module']
        module
      · simp only [Function.update_of_ne hj]
        module
    refine NearIso.of_segment (δ' := γ₁ / 2) (fun j => hR.continuous j) (fun j => h1.continuous j)
      hR.periodic h1.periodic (half_pos hγ₁) ?_ ?_ hL
    · intro u hu j j' s s' hss'
      rw [hfam, hfam] at hss'
      exact (hRu u hu).1.injective (hRu u hu).2 j j' s s' hss'
    · intro u hu j
      have he : (fun x => (1 - u) • q j x +
          u • (Function.update q i fun x => q i x + τ x • (C - M)) j x) =
          (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) j :=
        funext fun x => hfam u j x
      rw [he]
      exact ((hRu u hu).1.pl j).locDir hγ₁ (hRu u hu).1.lt_pi fun s s' hss' =>
        ((hRu u hu).1.injective (hRu u hu).2 j j s s' hss').2

end Realises

end Knot
