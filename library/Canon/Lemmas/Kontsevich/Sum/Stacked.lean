/-
Knots stacked along a level, and the pictures of the three knots of a sum.
-/
import Canon.Lemmas.Kontsevich.Sum.Defs
import Canon.Lemmas.Kontsevich.Invariance.PictureOfKnot
import Canon.Lemmas.Kontsevich.Invariance.EdgeArcs

/-!
# Stacked knots

Three knots `Jl`, `Ju`, `J` with a common parameter are *stacked* along the level `h` when the
circle of parameters is cut into an upper arc `[α, β]` and a lower arc `[β, α + 2π]` such that

* `J` follows `Ju` on the upper arc and `Jl` on the lower arc;
* `Ju` lies above `h` on the upper arc, and on the lower arc it is a cup: it stays below `h` and
  the height has one critical point there, at `γu`;
* `Jl` lies below `h` on the lower arc, and on the upper arc it is a cap: it stays above `h` and
  the height has one critical point there, at `γl`.

So `J` is the connected sum of the upper knot `Ju` and the lower knot `Jl`, cut by the level `h`
in two points.  For Morse knots the three knots are presented by pictures in the relation
`Picture.IsSum` (`Kontsevich.Invariance.IsStacked.exists_isSum`).

## Main definitions

* `Kontsevich.Invariance.IsStacked`: three knots are stacked along a level.
* `Kontsevich.Invariance.IsCriticalList`: a sequence lists the critical points of a function in
  an open interval in increasing order.
* `Kontsevich.Invariance.upperSeq`, `Kontsevich.Invariance.lowerSeq`,
  `Kontsevich.Invariance.sumSeq`: the critical parameters of the three knots of a stack.

## Main statements

* `Kontsevich.Invariance.exists_isCriticalList`: the critical points of a function with
  non-degenerate critical points in an open interval are listed by a sequence.
* `Kontsevich.Invariance.Picture.PresentsBy.alive_iff_and_pos_eq`: two edges of two pictures that
  carry the same points of two knots at the heights of a set have the same heights and the same
  positions there.
* `Kontsevich.Invariance.IsStacked.isSum`: pictures that present the knots of a stack with the
  critical parameters `upperSeq`, `lowerSeq`, `sumSeq` are in the relation `Picture.IsSum`.
* `Kontsevich.Invariance.IsStacked.exists_isSum`: the pictures of stacked Morse knots.
-/

open Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The knots `Jl`, `Ju`, `J` are stacked along the level `h`: on the arc `[α, β]` of the
parameters the knot `J` is the upper knot `Ju`, on the arc `[β, α + 2π]` it is the lower knot
`Jl`; the upper knot is above `h` on the first arc and a cup below `h`, with its one critical
point at `γu`, on the second; the lower knot is below `h` on the second arc and a cap above
`h`, with its one critical point at `γl`, on the first. -/
structure IsStacked (Jl Ju J : Knot3) (α β γl γu h : ℝ) : Prop where
  /-- The upper arc is not empty. -/
  lt : α < β
  /-- The lower arc is not empty. -/
  lt_period : β < α + 2 * Real.pi
  /-- On the upper arc the sum is the upper knot. -/
  eq_upper : ∀ t ∈ Icc α β, J 0 t = Ju 0 t
  /-- On the lower arc the sum is the lower knot. -/
  eq_lower : ∀ t ∈ Icc β (α + 2 * Real.pi), J 0 t = Jl 0 t
  /-- On the upper arc the height of the sum has the derivative of the height of the upper
  knot. -/
  deriv_upper : ∀ t ∈ Icc α β, deriv (J.height 0) t = deriv (Ju.height 0) t
  /-- On the lower arc the height of the sum has the derivative of the height of the lower
  knot. -/
  deriv_lower : ∀ t ∈ Icc β (α + 2 * Real.pi),
    deriv (J.height 0) t = deriv (Jl.height 0) t
  /-- Inside the upper arc the upper knot is above the level. -/
  upper_gt : ∀ t ∈ Ioo α β, h < Ju.height 0 t
  /-- On the upper arc the upper knot is not below the level. -/
  upper_ge : ∀ t ∈ Icc α β, h ≤ Ju.height 0 t
  /-- On the lower arc the upper knot is not above the level. -/
  upper_le : ∀ t ∈ Icc β (α + 2 * Real.pi), Ju.height 0 t ≤ h
  /-- Inside the lower arc the lower knot is below the level. -/
  lower_lt : ∀ t ∈ Ioo β (α + 2 * Real.pi), Jl.height 0 t < h
  /-- On the lower arc the lower knot is not above the level. -/
  lower_le : ∀ t ∈ Icc β (α + 2 * Real.pi), Jl.height 0 t ≤ h
  /-- On the upper arc the lower knot is not below the level. -/
  lower_ge : ∀ t ∈ Icc α β, h ≤ Jl.height 0 t
  /-- The critical point of the cup lies inside the lower arc. -/
  cup_mem : γu ∈ Ioo β (α + 2 * Real.pi)
  /-- The critical point of the cup. -/
  cup_deriv : deriv (Ju.height 0) γu = 0
  /-- The cup has no other critical point. -/
  cup_crit : ∀ t ∈ Icc β (α + 2 * Real.pi), deriv (Ju.height 0) t = 0 → t = γu
  /-- The critical point of the cap lies inside the upper arc. -/
  cap_mem : γl ∈ Ioo α β
  /-- The critical point of the cap. -/
  cap_deriv : deriv (Jl.height 0) γl = 0
  /-- The cap has no other critical point. -/
  cap_crit : ∀ t ∈ Icc α β, deriv (Jl.height 0) t = 0 → t = γl

/-- The members up to the number `n` of the sequence `σ` are the critical points of `f` in the
open interval from `a` to `b`, in increasing order. -/
structure IsCriticalList (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (σ : ℕ → ℝ) : Prop where
  /-- The sequence increases up to its member number `n`. -/
  lt : ∀ i j, i < j → j ≤ n → σ i < σ j
  /-- Its members lie in the interval. -/
  mem : ∀ i ≤ n, σ i ∈ Ioo a b
  /-- Its members are critical points. -/
  crit : ∀ i ≤ n, deriv f (σ i) = 0
  /-- Every critical point in the interval is a member. -/
  all : ∀ x ∈ Ioo a b, deriv f x = 0 → ∃ i ≤ n, x = σ i

/-- The critical points, in an open interval that contains one, of a function with
non-degenerate critical points are listed by a sequence, in increasing order. -/
theorem exists_isCriticalList {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hM : ∀ x, deriv f x = 0 → deriv (deriv f) x ≠ 0) {a b : ℝ}
    (hne : ∃ x ∈ Ioo a b, deriv f x = 0) : ∃ (n : ℕ) (σ : ℕ → ℝ), IsCriticalList f a b n σ := by
  have hfin : {t | t ∈ Ioo a b ∧ deriv f t = 0}.Finite :=
    (NondegenerateCritical.finite_critical hf hM a b).subset
      fun t ht => ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  set S : Finset ℝ := hfin.toFinset with hS
  have hmem : ∀ t, t ∈ S ↔ t ∈ Ioo a b ∧ deriv f t = 0 := fun t => by
    rw [hS, Set.Finite.mem_toFinset]
    rfl
  obtain ⟨x₀, hx₀, hx₀'⟩ := hne
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨x₀, (hmem x₀).2 ⟨hx₀, hx₀'⟩⟩
  set emb : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl with hemb
  have hembS : ∀ j, emb j ∈ S := fun j => S.orderEmbOfFin_mem rfl j
  refine ⟨S.card - 1, fun i => if hi : i < S.card then emb ⟨i, hi⟩ else 0, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    have hj' : j < S.card := by omega
    have hi' : i < S.card := by omega
    simp only [dif_pos hi', dif_pos hj']
    exact emb.strictMono (Fin.mk_lt_mk.2 hij)
  · intro i hi
    have hi' : i < S.card := by omega
    simp only [dif_pos hi']
    exact ((hmem _).1 (hembS _)).1
  · intro i hi
    have hi' : i < S.card := by omega
    simp only [dif_pos hi']
    exact ((hmem _).1 (hembS _)).2
  · intro x hx hx'
    have hrange : x ∈ Set.range emb := by
      rw [hemb, Finset.range_orderEmbOfFin]
      exact (hmem x).2 ⟨hx, hx'⟩
    obtain ⟨e, he⟩ := hrange
    refine ⟨e, by omega, ?_⟩
    simp only [dif_pos e.isLt]
    exact he.symm

/-- Two edges, of two pictures that present two knots, which carry the same points of the two
knots at the heights of a set `S`: at these heights the two edges have the same heights and the
same positions. -/
theorem Picture.PresentsBy.alive_iff_and_pos_eq {K K' : Knot3} {P P' : Picture}
    {s : Fin (P.c + 1) → ℝ} {s' : Fin (P'.c + 1) → ℝ} (hP : P.PresentsBy K s)
    (hP' : P'.PresentsBy K' s') (e : Fin P.c) (e' : Fin P'.c) (S : Set ℝ)
    (h1 : ∀ x ∈ Ioo (s e.castSucc) (s e.succ), K.height 0 x ∈ S →
      x ∈ Ioo (s' e'.castSucc) (s' e'.succ) ∧ K 0 x = K' 0 x)
    (h2 : ∀ x ∈ Ioo (s' e'.castSucc) (s' e'.succ), K'.height 0 x ∈ S →
      x ∈ Ioo (s e.castSucc) (s e.succ) ∧ K 0 x = K' 0 x)
    {t : ℝ} (ht : t ∈ S) :
    (P.Alive e t ↔ P'.Alive e' t) ∧ (P'.Alive e' t → P.pos e t = P'.pos e' t) := by
  have hheight : ∀ x, K 0 x = K' 0 x → K.height 0 x = K'.height 0 x := fun x hx => by
    show K 0 x 2 = K' 0 x 2
    rw [hx]
  have hplanar : ∀ x, K 0 x = K' 0 x → integral.planar K 0 x = integral.planar K' 0 x :=
    fun x hx => by
      unfold integral.planar
      rw [hx]
  refine ⟨⟨fun ha => ?_, fun ha => ?_⟩, fun ha => ?_⟩
  · obtain ⟨x, hx, hxt⟩ := hP.exists_mem_Ioo_height_eq ha
    obtain ⟨hx', hKK⟩ := h1 x hx (hxt ▸ ht)
    rw [← hxt, hheight x hKK]
    exact hP'.alive_height hx'
  · obtain ⟨x, hx, hxt⟩ := hP'.exists_mem_Ioo_height_eq ha
    obtain ⟨hx', hKK⟩ := h2 x hx (hxt ▸ ht)
    rw [← hxt, ← hheight x hKK]
    exact hP.alive_height hx'
  · obtain ⟨x, hx, hxt⟩ := hP'.exists_mem_Ioo_height_eq ha
    obtain ⟨hx', hKK⟩ := h2 x hx (hxt ▸ ht)
    rw [← hxt, hP'.pos e' x hx, ← hheight x hKK, hP.pos e x hx', hplanar x hKK]

/-- The height of a knot depends only on the point. -/
theorem height_eq_of_eq {K K' : Knot3} {x : ℝ} (hx : K 0 x = K' 0 x) :
    K.height 0 x = K'.height 0 x := by
  show K 0 x 2 = K' 0 x 2
  rw [hx]

/-- A critical parameter of the height of a knot is, up to the period, a critical parameter in
any given half-open period interval. -/
theorem exists_mem_Ico_deriv_height_eq_zero (K : Knot3) (α : ℝ) {x : ℝ}
    (hx : deriv (K.height 0) x = 0) :
    ∃ x' ∈ Ico α (α + 2 * Real.pi), ∃ k : ℤ, x = x' + k * (2 * Real.pi) ∧
      deriv (K.height 0) x' = 0 := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  refine ⟨toIcoMod hT α x, toIcoMod_mem_Ico hT α x, toIcoDiv hT α x, ?_, ?_⟩
  · rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul hT α x).symm
  · rw [← self_sub_toIcoDiv_zsmul, (periodic_deriv_height K).sub_zsmul_eq]
    exact hx

/-- The critical parameters of the upper knot of a stack: the critical points `A 0, …, A p` of
its part above the level, the critical point `γu` of its cup, and `A 0` a period later. -/
def upperSeq (p : ℕ) (A : ℕ → ℝ) (γu : ℝ) (n : ℕ) : ℝ :=
  if n ≤ p then A n else if n = p + 1 then γu else A 0 + 2 * Real.pi

/-- The critical parameters of the lower knot of a stack: the critical point `γl` of its cap,
the critical points `B 0, …, B q` of its part below the level, and `γl` a period later. -/
def lowerSeq (q : ℕ) (B : ℕ → ℝ) (γl : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then γl else if n ≤ q + 1 then B (n - 1) else γl + 2 * Real.pi

/-- The critical parameters of the sum of a stack: the critical points `A 0, …, A p` of the
upper knot above the level, the critical points `B 0, …, B q` of the lower knot below the
level, and `A 0` a period later. -/
def sumSeq (p q : ℕ) (A B : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n ≤ p then A n else if n ≤ p + q + 1 then B (n - (p + 1)) else A 0 + 2 * Real.pi

section Seq

variable {p q : ℕ} {A B : ℕ → ℝ} {γl γu : ℝ}

/-- The first `p + 1` critical parameters of the upper knot of a stack are `A 0, …, A p`. -/
theorem upperSeq_of_le {n : ℕ} (hn : n ≤ p) : upperSeq p A γu n = A n := if_pos hn

/-- The critical parameter of the upper knot of a stack after `A p` is the critical point `γu` of
its cup. -/
theorem upperSeq_cup : upperSeq p A γu (p + 1) = γu := by
  simp [upperSeq]

/-- The last critical parameter of the upper knot of a stack is `A 0` a period later. -/
theorem upperSeq_last : upperSeq p A γu (p + 2) = A 0 + 2 * Real.pi := by
  simp [upperSeq]

/-- The first critical parameter of the lower knot of a stack is the critical point `γl` of its cap.
-/
theorem lowerSeq_zero : lowerSeq q B γl 0 = γl := by
  simp [lowerSeq]

/-- The critical parameters of the lower knot of a stack after the first are `B 0, …, B q`. -/
theorem lowerSeq_succ {n : ℕ} (hn : n ≤ q) : lowerSeq q B γl (n + 1) = B n := by
  simp [lowerSeq, hn]

/-- The last critical parameter of the lower knot of a stack is `γl` a period later. -/
theorem lowerSeq_last : lowerSeq q B γl (q + 2) = γl + 2 * Real.pi := by
  simp [lowerSeq]

/-- The first `p + 1` critical parameters of the sum of a stack are `A 0, …, A p`. -/
theorem sumSeq_of_le {n : ℕ} (hn : n ≤ p) : sumSeq p q A B n = A n := if_pos hn

/-- The critical parameters of the sum of a stack after `A p` are `B 0, …, B q`. -/
theorem sumSeq_add {n : ℕ} (hn : n ≤ q) : sumSeq p q A B (p + 1 + n) = B n := by
  have h1 : ¬ p + 1 + n ≤ p := by omega
  have h2 : p + 1 + n ≤ p + q + 1 := by omega
  have h3 : p + 1 + n - (p + 1) = n := by omega
  rw [sumSeq, if_neg h1, if_pos h2, h3]

/-- The last critical parameter of the sum of a stack is `A 0` a period later. -/
theorem sumSeq_last : sumSeq p q A B (p + q + 2) = A 0 + 2 * Real.pi := by
  have h1 : ¬ p + q + 2 ≤ p := by omega
  have h2 : ¬ p + q + 2 ≤ p + q + 1 := by omega
  rw [sumSeq, if_neg h1, if_neg h2]

end Seq

namespace Picture.PresentsBy

variable {K K' : Knot3} {P P' : Picture} {σ σ' : ℕ → ℝ}

/-- The direction of an edge of a picture that presents a knot with the critical parameters of
a sequence. -/
theorem up_iff_seq (hP : P.PresentsBy K fun i => σ i) (e : Fin P.c) :
    P.up e = true ↔ K.height 0 (σ e) < K.height 0 (σ (e + 1)) :=
  hP.up e

/-- The lowest height of an edge of a picture that presents a knot with the critical parameters
of a sequence. -/
theorem lo_seq (hP : P.PresentsBy K fun i => σ i) (e : Fin P.c) :
    P.lo e = min (K.height 0 (σ e)) (K.height 0 (σ (e + 1))) :=
  hP.lo e

/-- The highest height of an edge of a picture that presents a knot with the critical
parameters of a sequence. -/
theorem hi_seq (hP : P.PresentsBy K fun i => σ i) (e : Fin P.c) :
    P.hi e = max (K.height 0 (σ e)) (K.height 0 (σ (e + 1))) :=
  hP.hi e

/-- Two edges of two pictures, presenting two knots with the critical parameters of two
sequences, that carry the same points of the knots at the heights of a set `S` have the same
heights and positions there. -/
theorem alive_iff_and_pos_eq_seq (hP : P.PresentsBy K fun i => σ i)
    (hP' : P'.PresentsBy K' fun i => σ' i) (e : Fin P.c) (e' : Fin P'.c) (S : Set ℝ)
    (h1 : ∀ x ∈ Ioo (σ e) (σ (e + 1)), K.height 0 x ∈ S →
      x ∈ Ioo (σ' e') (σ' (e' + 1)) ∧ K 0 x = K' 0 x)
    (h2 : ∀ x ∈ Ioo (σ' e') (σ' (e' + 1)), K'.height 0 x ∈ S →
      x ∈ Ioo (σ e) (σ (e + 1)) ∧ K 0 x = K' 0 x)
    {t : ℝ} (ht : t ∈ S) :
    (P.Alive e t ↔ P'.Alive e' t) ∧ (P'.Alive e' t → P.pos e t = P'.pos e' t) :=
  hP.alive_iff_and_pos_eq hP' e e' S h1 h2 ht

end Picture.PresentsBy

namespace IsStacked

variable {Jl Ju J : Knot3} {α β γl γu h : ℝ}

/-- The upper knot of a stack has a critical point inside the upper arc. -/
theorem exists_upper_critical (hS : IsStacked Jl Ju J α β γl γu h) :
    ∃ x ∈ Ioo α β, deriv (Ju.height 0) x = 0 := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hS.lt.le)
    (Ju.contDiff_height 0).continuous.continuousOn
  have hm : (α + β) / 2 ∈ Ioo α β := ⟨by linarith [hS.lt], by linarith [hS.lt]⟩
  have hgt := hS.upper_gt _ hm
  have hle : Ju.height 0 ((α + β) / 2) ≤ Ju.height 0 x := hmax (Ioo_subset_Icc_self hm)
  have hxα : x ≠ α := by
    rintro rfl
    have h1 := hS.upper_le (x + 2 * Real.pi) ⟨hS.lt_period.le, le_rfl⟩
    rw [Ju.periodic_height 0 x] at h1
    linarith
  have hxβ : x ≠ β := by
    rintro rfl
    have h1 := hS.upper_le x ⟨le_rfl, hS.lt_period.le⟩
    linarith
  have hxI : x ∈ Ioo α β := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxα), lt_of_le_of_ne hx.2 hxβ⟩
  exact ⟨x, hxI, (hmax.isLocalMax (Icc_mem_nhds hxI.1 hxI.2)).deriv_eq_zero⟩

/-- The lower knot of a stack has a critical point inside the lower arc. -/
theorem exists_lower_critical (hS : IsStacked Jl Ju J α β γl γu h) :
    ∃ x ∈ Ioo β (α + 2 * Real.pi), deriv (Jl.height 0) x = 0 := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hS.lt_period.le)
    (Jl.contDiff_height 0).continuous.continuousOn
  have hm : (β + (α + 2 * Real.pi)) / 2 ∈ Ioo β (α + 2 * Real.pi) :=
    ⟨by linarith [hS.lt_period], by linarith [hS.lt_period]⟩
  have hlt := hS.lower_lt _ hm
  have hle : Jl.height 0 x ≤ Jl.height 0 ((β + (α + 2 * Real.pi)) / 2) :=
    hmin (Ioo_subset_Icc_self hm)
  have hxβ : x ≠ β := by
    rintro rfl
    have h1 := hS.lower_ge x ⟨hS.lt.le, le_rfl⟩
    linarith
  have hxα : x ≠ α + 2 * Real.pi := by
    rintro rfl
    have h1 := hS.lower_ge α ⟨le_rfl, hS.lt.le⟩
    rw [Jl.periodic_height 0 α] at hle
    linarith
  have hxI : x ∈ Ioo β (α + 2 * Real.pi) :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hxβ), lt_of_le_of_ne hx.2 hxα⟩
  exact ⟨x, hxI, (hmin.isLocalMin (Icc_mem_nhds hxI.1 hxI.2)).deriv_eq_zero⟩

variable {p q : ℕ} {A B : ℕ → ℝ}

/-- The critical parameters of the upper knot increase. -/
theorem upperSeq_lt (hS : IsStacked Jl Ju J α β γl γu h)
    (hA : IsCriticalList (Ju.height 0) α β p A) {n : ℕ} (hn : n < p + 2) :
    upperSeq p A γu n < upperSeq p A γu (n + 1) := by
  rcases (by omega : n < p ∨ n = p ∨ n = p + 1) with h1 | h1 | h1
  · rw [upperSeq_of_le h1.le, upperSeq_of_le (by omega)]
    exact hA.lt n (n + 1) (Nat.lt_succ_self n) (by omega)
  · rw [h1, upperSeq_of_le le_rfl, upperSeq_cup]
    linarith [(hA.mem p le_rfl).2, hS.cup_mem.1]
  · rw [h1, upperSeq_cup]
    show γu < upperSeq p A γu (p + 2)
    rw [upperSeq_last]
    linarith [(hA.mem 0 (Nat.zero_le _)).1, hS.cup_mem.2]

/-- The critical parameters of the lower knot increase. -/
theorem lowerSeq_lt (hS : IsStacked Jl Ju J α β γl γu h)
    (hB : IsCriticalList (Jl.height 0) β (α + 2 * Real.pi) q B) {n : ℕ} (hn : n < q + 2) :
    lowerSeq q B γl n < lowerSeq q B γl (n + 1) := by
  have hcases : n = 0 ∨ (∃ j, n = j + 1 ∧ j < q) ∨ n = q + 1 := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact Or.inl h0
    · rcases (by omega : n - 1 < q ∨ n = q + 1) with h1 | h1
      · exact Or.inr (Or.inl ⟨n - 1, by omega, h1⟩)
      · exact Or.inr (Or.inr h1)
  rcases hcases with h1 | ⟨j, h1, hj⟩ | h1
  · rw [h1, lowerSeq_zero, lowerSeq_succ (Nat.zero_le _)]
    linarith [(hB.mem 0 (Nat.zero_le _)).1, hS.cap_mem.2]
  · rw [h1, lowerSeq_succ hj.le, lowerSeq_succ (by omega)]
    exact hB.lt j (j + 1) (Nat.lt_succ_self j) (by omega)
  · rw [h1, lowerSeq_succ le_rfl]
    show B q < lowerSeq q B γl (q + 2)
    rw [lowerSeq_last]
    linarith [(hB.mem q le_rfl).2, hS.cap_mem.1]

/-- The critical parameters of the sum increase. -/
theorem sumSeq_lt (hA : IsCriticalList (Ju.height 0) α β p A)
    (hB : IsCriticalList (Jl.height 0) β (α + 2 * Real.pi) q B) {n : ℕ} (hn : n < p + q + 2) :
    sumSeq p q A B n < sumSeq p q A B (n + 1) := by
  have hcases : n < p ∨ n = p ∨ (∃ j, n = p + 1 + j ∧ j < q) ∨ n = p + 1 + q := by
    rcases (by omega : n < p ∨ n = p ∨ (p < n ∧ n - (p + 1) < q) ∨ n = p + 1 + q) with
      h0 | h0 | h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr (Or.inl ⟨n - (p + 1), by omega, h0.2⟩))
    · exact Or.inr (Or.inr (Or.inr h0))
  rcases hcases with h1 | h1 | ⟨j, h1, hj⟩ | h1
  · rw [sumSeq_of_le h1.le, sumSeq_of_le (by omega)]
    exact hA.lt n (n + 1) (Nat.lt_succ_self n) (by omega)
  · rw [h1, sumSeq_of_le le_rfl]
    show A p < sumSeq p q A B (p + 1 + 0)
    rw [sumSeq_add (Nat.zero_le _)]
    linarith [(hA.mem p le_rfl).2, (hB.mem 0 (Nat.zero_le _)).1]
  · rw [h1, sumSeq_add hj.le]
    show B j < sumSeq p q A B (p + 1 + (j + 1))
    rw [sumSeq_add (by omega)]
    exact hB.lt j (j + 1) (Nat.lt_succ_self j) (by omega)
  · rw [h1, sumSeq_add le_rfl]
    have h2 : p + 1 + q + 1 = p + q + 2 := by omega
    rw [h2, sumSeq_last]
    linarith [(hB.mem q le_rfl).2, (hA.mem 0 (Nat.zero_le _)).1]

/-- The critical points of the height of the upper knot of a stack. -/
theorem crit_upperSeq (hS : IsStacked Jl Ju J α β γl γu h)
    (hA : IsCriticalList (Ju.height 0) α β p A) (x : ℝ) :
    deriv (Ju.height 0) x = 0 ↔
      ∃ (e : Fin (p + 2)) (k : ℤ), x = upperSeq p A γu e + k * (2 * Real.pi) := by
  constructor
  · intro hx
    obtain ⟨x', hx', k, rfl, hd⟩ := exists_mem_Ico_deriv_height_eq_zero Ju α hx
    by_cases hβ : β ≤ x'
    · have h1 := hS.cup_crit x' ⟨hβ, hx'.2.le⟩ hd
      refine ⟨⟨p + 1, by omega⟩, k, ?_⟩
      show x' + k * (2 * Real.pi) = upperSeq p A γu (p + 1) + k * (2 * Real.pi)
      rw [upperSeq_cup, h1]
    · rw [not_le] at hβ
      have hα : α < x' := by
        rcases hx'.1.eq_or_lt with h0 | h0
        · exfalso
          have h1 : deriv (Ju.height 0) (α + 2 * Real.pi) = 0 := by
            rw [periodic_deriv_height Ju α, h0]
            exact hd
          have h2 := hS.cup_crit _ ⟨hS.lt_period.le, le_rfl⟩ h1
          linarith [hS.cup_mem.2]
        · exact h0
      obtain ⟨i, hi, rfl⟩ := hA.all x' ⟨hα, hβ⟩ hd
      refine ⟨⟨i, by omega⟩, k, ?_⟩
      show A i + k * (2 * Real.pi) = upperSeq p A γu i + k * (2 * Real.pi)
      rw [upperSeq_of_le hi]
  · rintro ⟨e, k, rfl⟩
    rw [(periodic_deriv_height Ju).int_mul k]
    rcases (by have := e.isLt; omega : (e : ℕ) ≤ p ∨ (e : ℕ) = p + 1) with h1 | h1
    · rw [upperSeq_of_le h1]
      exact hA.crit _ h1
    · rw [h1, upperSeq_cup]
      exact hS.cup_deriv

/-- The critical points of the height of the lower knot of a stack. -/
theorem crit_lowerSeq (hS : IsStacked Jl Ju J α β γl γu h)
    (hB : IsCriticalList (Jl.height 0) β (α + 2 * Real.pi) q B) (x : ℝ) :
    deriv (Jl.height 0) x = 0 ↔
      ∃ (e : Fin (q + 2)) (k : ℤ), x = lowerSeq q B γl e + k * (2 * Real.pi) := by
  constructor
  · intro hx
    obtain ⟨x', hx', k, rfl, hd⟩ := exists_mem_Ico_deriv_height_eq_zero Jl α hx
    by_cases hβ : x' ≤ β
    · have h1 := hS.cap_crit x' ⟨hx'.1, hβ⟩ hd
      refine ⟨⟨0, by omega⟩, k, ?_⟩
      show x' + k * (2 * Real.pi) = lowerSeq q B γl 0 + k * (2 * Real.pi)
      rw [lowerSeq_zero, h1]
    · rw [not_le] at hβ
      obtain ⟨j, hj, rfl⟩ := hB.all x' ⟨hβ, hx'.2⟩ hd
      refine ⟨⟨j + 1, by omega⟩, k, ?_⟩
      show B j + k * (2 * Real.pi) = lowerSeq q B γl (j + 1) + k * (2 * Real.pi)
      rw [lowerSeq_succ hj]
  · rintro ⟨e, k, rfl⟩
    rw [(periodic_deriv_height Jl).int_mul k]
    rcases Nat.eq_zero_or_pos (e : ℕ) with h1 | h1
    · rw [h1, lowerSeq_zero]
      exact hS.cap_deriv
    · obtain ⟨j, hj⟩ : ∃ j, (e : ℕ) = j + 1 := ⟨e - 1, by omega⟩
      have hjq : j ≤ q := by
        have := e.isLt
        omega
      rw [hj, lowerSeq_succ hjq]
      exact hB.crit _ hjq

/-- The critical points of the height of the sum of a stack. -/
theorem crit_sumSeq (hS : IsStacked Jl Ju J α β γl γu h)
    (hA : IsCriticalList (Ju.height 0) α β p A)
    (hB : IsCriticalList (Jl.height 0) β (α + 2 * Real.pi) q B) (x : ℝ) :
    deriv (J.height 0) x = 0 ↔
      ∃ (e : Fin (p + q + 2)) (k : ℤ), x = sumSeq p q A B e + k * (2 * Real.pi) := by
  constructor
  · intro hx
    obtain ⟨x', hx', k, rfl, hd⟩ := exists_mem_Ico_deriv_height_eq_zero J α hx
    by_cases hβ : x' ≤ β
    · have hdu : deriv (Ju.height 0) x' = 0 := by
        rw [← hS.deriv_upper x' ⟨hx'.1, hβ⟩]
        exact hd
      have hα : α < x' := by
        rcases hx'.1.eq_or_lt with h0 | h0
        · exfalso
          have h1 : deriv (Ju.height 0) (α + 2 * Real.pi) = 0 := by
            rw [periodic_deriv_height Ju α, h0]
            exact hdu
          have h2 := hS.cup_crit _ ⟨hS.lt_period.le, le_rfl⟩ h1
          linarith [hS.cup_mem.2]
        · exact h0
      have hβ' : x' < β := by
        rcases hβ.eq_or_lt with h0 | h0
        · exfalso
          have h2 := hS.cup_crit x' ⟨h0.ge, hx'.2.le⟩ hdu
          linarith [hS.cup_mem.1]
        · exact h0
      obtain ⟨i, hi, rfl⟩ := hA.all x' ⟨hα, hβ'⟩ hdu
      refine ⟨⟨i, by omega⟩, k, ?_⟩
      show A i + k * (2 * Real.pi) = sumSeq p q A B i + k * (2 * Real.pi)
      rw [sumSeq_of_le hi]
    · rw [not_le] at hβ
      have hdl : deriv (Jl.height 0) x' = 0 := by
        rw [← hS.deriv_lower x' ⟨hβ.le, hx'.2.le⟩]
        exact hd
      obtain ⟨j, hj, rfl⟩ := hB.all x' ⟨hβ, hx'.2⟩ hdl
      refine ⟨⟨p + 1 + j, by omega⟩, k, ?_⟩
      show B j + k * (2 * Real.pi) = sumSeq p q A B (p + 1 + j) + k * (2 * Real.pi)
      rw [sumSeq_add hj]
  · rintro ⟨e, k, rfl⟩
    rw [(periodic_deriv_height J).int_mul k]
    rcases le_or_gt (e : ℕ) p with h1 | h1
    · rw [sumSeq_of_le h1, hS.deriv_upper _ (Ioo_subset_Icc_self (hA.mem _ h1))]
      exact hA.crit _ h1
    · obtain ⟨j, hj⟩ : ∃ j, (e : ℕ) = p + 1 + j := ⟨e - (p + 1), by omega⟩
      have hjq : j ≤ q := by
        have := e.isLt
        omega
      rw [hj, sumSeq_add hjq, hS.deriv_lower _ (Ioo_subset_Icc_self (hB.mem _ hjq))]
      exact hB.crit _ hjq

/-- **The pictures of a stack are in the relation of a sum.**  Pictures that present the three
knots of a stack with the critical parameters `upperSeq`, `lowerSeq` and `sumSeq` are in the
relation `Picture.IsSum`. -/
theorem isSum (hS : IsStacked Jl Ju J α β γl γu h)
    (hA : IsCriticalList (Ju.height 0) α β p A)
    (hB : IsCriticalList (Jl.height 0) β (α + 2 * Real.pi) q B) {M U L : Picture}
    (hcM : M.c = p + q + 2) (hcU : U.c = p + 2) (hcL : L.c = q + 2)
    (hPM : M.PresentsBy J fun i => sumSeq p q A B i)
    (hPU : U.PresentsBy Ju fun i => upperSeq p A γu i)
    (hPL : L.PresentsBy Jl fun i => lowerSeq q B γl i) : M.IsSum U L p q h := by
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hAα : ∀ i ≤ p, α < A i := fun i hi => (hA.mem i hi).1
  have hAβ : ∀ i ≤ p, A i < β := fun i hi => (hA.mem i hi).2
  have hBβ : ∀ j ≤ q, β < B j := fun j hj => (hB.mem j hj).1
  have hBα : ∀ j ≤ q, B j < α + 2 * Real.pi := fun j hj => (hB.mem j hj).2
  have hAlt : ∀ i, i < p → A i < A (i + 1) := fun i hi =>
    hA.lt i (i + 1) (Nat.lt_succ_self i) (by omega)
  have hBlt : ∀ j, j < q → B j < B (j + 1) := fun j hj =>
    hB.lt j (j + 1) (Nat.lt_succ_self j) (by omega)
  have hγuβ := hS.cup_mem.1
  have hγuα := hS.cup_mem.2
  have hγlα := hS.cap_mem.1
  have hγlβ := hS.cap_mem.2
  have hαβ := hS.lt
  have hβα := hS.lt_period
  -- the knots on the two arcs, also a period later
  have hJu : ∀ x ∈ Icc α β, J 0 x = Ju 0 x := hS.eq_upper
  have hJl : ∀ x ∈ Icc β (α + 2 * Real.pi), J 0 x = Jl 0 x := hS.eq_lower
  have hJu' : ∀ x ∈ Icc (α + 2 * Real.pi) (β + 2 * Real.pi), J 0 x = Ju 0 x := by
    intro x hx
    have h1 := hJu (x - 2 * Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := J.periodic 0 (x - 2 * Real.pi)
    have h3 := Ju.periodic 0 (x - 2 * Real.pi)
    rw [sub_add_cancel] at h2 h3
    rw [h2, h3, h1]
  have hperiod : ∀ (K : Knot3) (x : ℝ), K.height 0 (x + 2 * Real.pi) = K.height 0 x :=
    fun K x => K.periodic_height 0 x
  have hHu' : ∀ x ∈ Icc (α + 2 * Real.pi) (β + 2 * Real.pi), h ≤ Ju.height 0 x := by
    intro x hx
    have h1 := hS.upper_ge (x - 2 * Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := hperiod Ju (x - 2 * Real.pi)
    rw [sub_add_cancel] at h2
    rw [h2]
    exact h1
  have hHl' : ∀ x ∈ Icc (α + 2 * Real.pi) (β + 2 * Real.pi), h ≤ Jl.height 0 x := by
    intro x hx
    have h1 := hS.lower_ge (x - 2 * Real.pi) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h2 := hperiod Jl (x - 2 * Real.pi)
    rw [sub_add_cancel] at h2
    rw [h2]
    exact h1
  -- the heights at the critical parameters
  have hHA : ∀ i ≤ p, J.height 0 (A i) = Ju.height 0 (A i) := fun i hi =>
    height_eq_of_eq (hJu _ ⟨(hAα i hi).le, (hAβ i hi).le⟩)
  have hHB : ∀ j ≤ q, J.height 0 (B j) = Jl.height 0 (B j) := fun j hj =>
    height_eq_of_eq (hJl _ ⟨(hBβ j hj).le, (hBα j hj).le⟩)
  have hAgt : ∀ i ≤ p, h < Ju.height 0 (A i) := fun i hi => hS.upper_gt _ (hA.mem i hi)
  have hBlth : ∀ j ≤ q, Jl.height 0 (B j) < h := fun j hj => hS.lower_lt _ (hB.mem j hj)
  have hγu : Ju.height 0 γu ≤ h := hS.upper_le _ (Ioo_subset_Icc_self hS.cup_mem)
  have hγl : h ≤ Jl.height 0 γl := hS.lower_ge _ (Ioo_subset_Icc_self hS.cap_mem)
  have hJlast : J.height 0 (A 0 + 2 * Real.pi) = Ju.height 0 (A 0) := by
    rw [hperiod, hHA 0 (Nat.zero_le _)]
  have hp0 : (0 : ℕ) ≤ p := Nat.zero_le _
  have hq0 : (0 : ℕ) ≤ q := Nat.zero_le _
  -- the arcs of the edges
  have hM1 : ∀ n, n < p → sumSeq p q A B n = A n ∧ sumSeq p q A B (n + 1) = A (n + 1) :=
    fun n hn => ⟨sumSeq_of_le hn.le, sumSeq_of_le (by omega)⟩
  have hM2 : sumSeq p q A B p = A p ∧ sumSeq p q A B (p + 1) = B 0 :=
    ⟨sumSeq_of_le le_rfl, sumSeq_add (n := 0) hq0⟩
  have hM3 : ∀ j, j < q →
      sumSeq p q A B (p + 1 + j) = B j ∧ sumSeq p q A B (p + 1 + j + 1) = B (j + 1) :=
    fun j hj => ⟨sumSeq_add hj.le, sumSeq_add (n := j + 1) (by omega)⟩
  have hM4 : sumSeq p q A B (p + 1 + q) = B q ∧
      sumSeq p q A B (p + 1 + q + 1) = A 0 + 2 * Real.pi := by
    refine ⟨sumSeq_add le_rfl, ?_⟩
    have h2 : p + 1 + q + 1 = p + q + 2 := by omega
    rw [h2, sumSeq_last]
  have hU1 : ∀ n, n < p → upperSeq p A γu n = A n ∧ upperSeq p A γu (n + 1) = A (n + 1) :=
    fun n hn => ⟨upperSeq_of_le hn.le, upperSeq_of_le (by omega)⟩
  have hU2 : upperSeq p A γu p = A p ∧ upperSeq p A γu (p + 1) = γu :=
    ⟨upperSeq_of_le le_rfl, upperSeq_cup⟩
  have hU3 : upperSeq p A γu (p + 1) = γu ∧ upperSeq p A γu (p + 1 + 1) = A 0 + 2 * Real.pi :=
    ⟨upperSeq_cup, upperSeq_last⟩
  have hL1 : lowerSeq q B γl 0 = γl ∧ lowerSeq q B γl (0 + 1) = B 0 :=
    ⟨lowerSeq_zero, lowerSeq_succ hq0⟩
  have hL2 : ∀ j, j < q →
      lowerSeq q B γl (j + 1) = B j ∧ lowerSeq q B γl (j + 1 + 1) = B (j + 1) :=
    fun j hj => ⟨lowerSeq_succ hj.le, lowerSeq_succ (by omega)⟩
  have hL3 : lowerSeq q B γl (q + 1) = B q ∧
      lowerSeq q B γl (q + 1 + 1) = γl + 2 * Real.pi :=
    ⟨lowerSeq_succ le_rfl, lowerSeq_last⟩
  -- the edges of the sum and of the upper knot, above the level
  have key_upper : ∀ (i : Fin U.c) (e : Fin M.c), (e : ℕ) = upperEdge p q i → ∀ t, h < t →
      (M.Alive e t ↔ U.Alive i t) ∧ (U.Alive i t → M.pos e t = U.pos i t) := by
    intro i e he t ht
    have hi : (i : ℕ) < p + 2 := hcU ▸ i.isLt
    refine hPM.alive_iff_and_pos_eq_seq hPU e i (Ioi h) ?_ ?_ ht
    · rcases (by omega : (i : ℕ) < p ∨ (i : ℕ) = p ∨ (i : ℕ) = p + 1) with h1 | h1 | h1
      · have he' : (e : ℕ) = i := by rw [he, upperEdge, if_pos (by omega)]
        rw [he', (hM1 _ h1).1, (hM1 _ h1).2, (hU1 _ h1).1, (hU1 _ h1).2]
        intro x hx _
        exact ⟨hx, hJu x ⟨by linarith [hx.1, hAα i h1.le], by linarith [hx.2, hAβ (i + 1) h1]⟩⟩
      · have he' : (e : ℕ) = p := by rw [he, upperEdge, if_pos (by omega), h1]
        rw [he', h1, hM2.1, hM2.2, hU2.1, hU2.2]
        intro x hx hxh
        have hxβ : x < β := by
          by_contra hcon
          rw [not_lt] at hcon
          have hmem : x ∈ Icc β (α + 2 * Real.pi) := ⟨hcon, by linarith [hx.2, hBα 0 hq0]⟩
          have h2 := hS.lower_le x hmem
          rw [← height_eq_of_eq (hJl x hmem)] at h2
          exact absurd hxh (not_lt.2 h2)
        exact ⟨⟨hx.1, by linarith⟩, hJu x ⟨by linarith [hx.1, hAα p le_rfl], hxβ.le⟩⟩
      · have he' : (e : ℕ) = p + 1 + q := by rw [he, upperEdge, if_neg (by omega), h1]
        rw [he', h1, hM4.1, hM4.2, hU3.1, hU3.2]
        intro x hx hxh
        have hxα : α + 2 * Real.pi < x := by
          by_contra hcon
          rw [not_lt] at hcon
          have hmem : x ∈ Icc β (α + 2 * Real.pi) := ⟨by linarith [hx.1, hBβ q le_rfl], hcon⟩
          have h2 := hS.lower_le x hmem
          rw [← height_eq_of_eq (hJl x hmem)] at h2
          exact absurd hxh (not_lt.2 h2)
        exact ⟨⟨by linarith, hx.2⟩, hJu' x ⟨hxα.le, by linarith [hx.2, hAβ 0 hp0]⟩⟩
    · rcases (by omega : (i : ℕ) < p ∨ (i : ℕ) = p ∨ (i : ℕ) = p + 1) with h1 | h1 | h1
      · have he' : (e : ℕ) = i := by rw [he, upperEdge, if_pos (by omega)]
        rw [he', (hM1 _ h1).1, (hM1 _ h1).2, (hU1 _ h1).1, (hU1 _ h1).2]
        intro x hx _
        exact ⟨hx, hJu x ⟨by linarith [hx.1, hAα i h1.le], by linarith [hx.2, hAβ (i + 1) h1]⟩⟩
      · have he' : (e : ℕ) = p := by rw [he, upperEdge, if_pos (by omega), h1]
        rw [he', h1, hM2.1, hM2.2, hU2.1, hU2.2]
        intro x hx hxh
        have hxβ : x < β := by
          by_contra hcon
          rw [not_lt] at hcon
          have h2 := hS.upper_le x ⟨hcon, by linarith [hx.2]⟩
          exact absurd hxh (not_lt.2 h2)
        exact ⟨⟨hx.1, by linarith [hBβ 0 hq0]⟩,
          hJu x ⟨by linarith [hx.1, hAα p le_rfl], hxβ.le⟩⟩
      · have he' : (e : ℕ) = p + 1 + q := by rw [he, upperEdge, if_neg (by omega), h1]
        rw [he', h1, hM4.1, hM4.2, hU3.1, hU3.2]
        intro x hx hxh
        have hxα : α + 2 * Real.pi < x := by
          by_contra hcon
          rw [not_lt] at hcon
          have h2 := hS.upper_le x ⟨by linarith [hx.1], hcon⟩
          exact absurd hxh (not_lt.2 h2)
        exact ⟨⟨by linarith [hBα q le_rfl], hx.2⟩,
          hJu' x ⟨hxα.le, by linarith [hx.2, hAβ 0 hp0]⟩⟩
  -- the edges of the sum and of the lower knot, below the level
  have key_lower : ∀ (j : Fin L.c) (e : Fin M.c), (e : ℕ) = p + j → ∀ t, t < h →
      (M.Alive e t ↔ L.Alive j t) ∧ (L.Alive j t → M.pos e t = L.pos j t) := by
    intro j e he t ht
    have hj : (j : ℕ) < q + 2 := hcL ▸ j.isLt
    have hcases : (j : ℕ) = 0 ∨ (∃ k, (j : ℕ) = k + 1 ∧ k < q) ∨ (j : ℕ) = q + 1 := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
      · exact Or.inl h0
      · rcases (by omega : (j : ℕ) - 1 < q ∨ (j : ℕ) = q + 1) with h1 | h1
        · exact Or.inr (Or.inl ⟨(j : ℕ) - 1, by omega, h1⟩)
        · exact Or.inr (Or.inr h1)
    refine hPM.alive_iff_and_pos_eq_seq hPL e j (Iio h) ?_ ?_ ht
    · rcases hcases with h1 | ⟨k, h1, hk⟩ | h1
      · have he' : (e : ℕ) = p := by rw [he, h1, add_zero]
        rw [he', h1, hM2.1, hM2.2, hL1.1, hL1.2]
        intro x hx hxh
        have hxβ : β < x := by
          by_contra hcon
          rw [not_lt] at hcon
          have hmem : x ∈ Icc α β := ⟨by linarith [hx.1, hAα p le_rfl], hcon⟩
          have h2 := hS.upper_ge x hmem
          rw [← height_eq_of_eq (hJu x hmem)] at h2
          exact absurd hxh (not_lt.2 h2)
        exact ⟨⟨by linarith, hx.2⟩, hJl x ⟨hxβ.le, by linarith [hx.2, hBα 0 hq0]⟩⟩
      · have he' : (e : ℕ) = p + 1 + k := by rw [he, h1]; omega
        rw [he', h1, (hM3 _ hk).1, (hM3 _ hk).2, (hL2 _ hk).1, (hL2 _ hk).2]
        intro x hx _
        exact ⟨hx, hJl x ⟨by linarith [hx.1, hBβ k hk.le], by linarith [hx.2, hBα (k + 1) hk]⟩⟩
      · have he' : (e : ℕ) = p + 1 + q := by rw [he, h1]; omega
        rw [he', h1, hM4.1, hM4.2, hL3.1, hL3.2]
        intro x hx hxh
        have hxα : x < α + 2 * Real.pi := by
          by_contra hcon
          rw [not_lt] at hcon
          have hmem : x ∈ Icc (α + 2 * Real.pi) (β + 2 * Real.pi) :=
            ⟨hcon, by linarith [hx.2, hAβ 0 hp0]⟩
          have h2 := hHu' x hmem
          rw [← height_eq_of_eq (hJu' x hmem)] at h2
          exact absurd hxh (not_lt.2 h2)
        exact ⟨⟨hx.1, by linarith⟩, hJl x ⟨by linarith [hx.1, hBβ q le_rfl], hxα.le⟩⟩
    · rcases hcases with h1 | ⟨k, h1, hk⟩ | h1
      · have he' : (e : ℕ) = p := by rw [he, h1, add_zero]
        rw [he', h1, hM2.1, hM2.2, hL1.1, hL1.2]
        intro x hx hxh
        have hxβ : β < x := by
          by_contra hcon
          rw [not_lt] at hcon
          have h2 := hS.lower_ge x ⟨by linarith [hx.1], hcon⟩
          exact absurd hxh (not_lt.2 h2)
        exact ⟨⟨by linarith [hAβ p le_rfl], hx.2⟩,
          hJl x ⟨hxβ.le, by linarith [hx.2, hBα 0 hq0]⟩⟩
      · have he' : (e : ℕ) = p + 1 + k := by rw [he, h1]; omega
        rw [he', h1, (hM3 _ hk).1, (hM3 _ hk).2, (hL2 _ hk).1, (hL2 _ hk).2]
        intro x hx _
        exact ⟨hx, hJl x ⟨by linarith [hx.1, hBβ k hk.le], by linarith [hx.2, hBα (k + 1) hk]⟩⟩
      · have he' : (e : ℕ) = p + 1 + q := by rw [he, h1]; omega
        rw [he', h1, hM4.1, hM4.2, hL3.1, hL3.2]
        intro x hx hxh
        have hxα : x < α + 2 * Real.pi := by
          by_contra hcon
          rw [not_lt] at hcon
          have h2 := hHl' x ⟨hcon, by linarith [hx.2]⟩
          exact absurd hxh (not_lt.2 h2)
        exact ⟨⟨hx.1, by linarith [hAα 0 hp0]⟩,
          hJl x ⟨by linarith [hx.1, hBβ q le_rfl], hxα.le⟩⟩
  refine
    { c_upper := hcU
      c_lower := hcL
      c_sum := hcM
      up_upper := ?_
      up_lower := ?_
      up_cup := ?_
      alive_upper := fun i e he t ht => (key_upper i e he t ht).1
      pos_upper := fun i e he t ht => (key_upper i e he t ht).2
      dead_above := ?_
      alive_lower := fun j e he t ht => (key_lower j e he t ht).1
      pos_lower := fun j e he t ht => (key_lower j e he t ht).2
      dead_below := ?_
      cup := ?_
      cap := ?_ }
  · intro i e he
    have hi : (i : ℕ) < p + 2 := hcU ▸ i.isLt
    rw [Bool.eq_iff_iff, hPM.up_iff_seq, hPU.up_iff_seq]
    rcases (by omega : (i : ℕ) < p ∨ (i : ℕ) = p ∨ (i : ℕ) = p + 1) with h1 | h1 | h1
    · have he' : (e : ℕ) = i := by rw [he, upperEdge, if_pos (by omega)]
      rw [he', (hM1 _ h1).1, (hM1 _ h1).2, (hU1 _ h1).1, (hU1 _ h1).2, hHA _ h1.le, hHA _ h1]
    · have he' : (e : ℕ) = p := by rw [he, upperEdge, if_pos (by omega), h1]
      rw [he', h1, hM2.1, hM2.2, hU2.1, hU2.2, hHA p le_rfl, hHB 0 hq0]
      exact iff_of_false (not_lt.2 (by linarith [hAgt p le_rfl, hBlth 0 hq0]))
        (not_lt.2 (by linarith [hAgt p le_rfl]))
    · have he' : (e : ℕ) = p + 1 + q := by rw [he, upperEdge, if_neg (by omega), h1]
      rw [he', h1, hM4.1, hM4.2, hU3.1, hU3.2, hHB q le_rfl, hJlast, hperiod]
      exact iff_of_true (by linarith [hAgt 0 hp0, hBlth q le_rfl]) (by linarith [hAgt 0 hp0])
  · intro j e he
    have hj : (j : ℕ) < q + 2 := hcL ▸ j.isLt
    have hcases : (j : ℕ) = 0 ∨ (∃ k, (j : ℕ) = k + 1 ∧ k < q) ∨ (j : ℕ) = q + 1 := by
      rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
      · exact Or.inl h0
      · rcases (by omega : (j : ℕ) - 1 < q ∨ (j : ℕ) = q + 1) with h1 | h1
        · exact Or.inr (Or.inl ⟨(j : ℕ) - 1, by omega, h1⟩)
        · exact Or.inr (Or.inr h1)
    rw [Bool.eq_iff_iff, hPM.up_iff_seq, hPL.up_iff_seq]
    rcases hcases with h1 | ⟨k, h1, hk⟩ | h1
    · have he' : (e : ℕ) = p := by rw [he, h1, add_zero]
      rw [he', h1, hM2.1, hM2.2, hL1.1, hL1.2, hHA p le_rfl, hHB 0 hq0]
      exact iff_of_false (not_lt.2 (by linarith [hAgt p le_rfl, hBlth 0 hq0]))
        (not_lt.2 (by linarith [hBlth 0 hq0]))
    · have he' : (e : ℕ) = p + 1 + k := by rw [he, h1]; omega
      rw [he', h1, (hM3 _ hk).1, (hM3 _ hk).2, (hL2 _ hk).1, (hL2 _ hk).2, hHB _ hk.le,
        hHB _ hk]
    · have he' : (e : ℕ) = p + 1 + q := by rw [he, h1]; omega
      rw [he', h1, hM4.1, hM4.2, hL3.1, hL3.2, hHB q le_rfl, hJlast, hperiod]
      exact iff_of_true (by linarith [hAgt 0 hp0, hBlth q le_rfl]) (by linarith [hBlth q le_rfl])
  · intro i hi
    rw [← Bool.not_eq_true, hPU.up_iff_seq, hi, hU2.1, hU2.2]
    exact not_lt.2 (by linarith [hAgt p le_rfl])
  · intro e he1 he2 t ht ha
    obtain ⟨k, hk⟩ : ∃ k, (e : ℕ) = p + 1 + k := ⟨e - (p + 1), by omega⟩
    have hkq : k < q := by omega
    obtain ⟨-, h2⟩ := ha
    rw [hPM.hi_seq, hk, (hM3 _ hkq).1, (hM3 _ hkq).2, hHB _ hkq.le, hHB _ hkq] at h2
    have h3 := max_lt (hBlth k hkq.le) (hBlth (k + 1) hkq)
    linarith
  · intro e he t ht ha
    obtain ⟨h1, -⟩ := ha
    rw [hPM.lo_seq, (hM1 _ he).1, (hM1 _ he).2, hHA _ he.le, hHA _ he] at h1
    have h3 := lt_min (hAgt _ he.le) (hAgt _ he)
    linarith
  · intro i hi t ht ha
    obtain ⟨h1, -⟩ := ha
    rw [hPU.lo_seq, (hU1 _ hi).1, (hU1 _ hi).2] at h1
    have h3 := lt_min (hAgt _ hi.le) (hAgt _ hi)
    linarith
  · intro j hj1 hj2 t ht ha
    obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨j - 1, by omega⟩
    have hkq : k < q := by omega
    obtain ⟨-, h2⟩ := ha
    rw [hPL.hi_seq, hk, (hL2 _ hkq).1, (hL2 _ hkq).2] at h2
    have h3 := max_lt (hBlth k hkq.le) (hBlth (k + 1) hkq)
    linarith

/-- **The pictures of stacked Morse knots.**  Three Morse knots that are stacked along a level
are presented by pictures of Morse knots in the relation `Picture.IsSum`. -/
theorem exists_isSum (hS : IsStacked Jl Ju J α β γl γu h) (hl : Jl.IsMorse) (hu : Ju.IsMorse)
    (hJ : J.IsMorse) :
    ∃ (M U L : Picture) (p q : ℕ), M.Presents J ∧ U.Presents Ju ∧ L.Presents Jl ∧
      M.IsMorseLike ∧ U.IsMorseLike ∧ L.IsMorseLike ∧ M.IsSum U L p q h := by
  have hcd : ∀ K : Knot3, ContDiff ℝ 2 (K.height 0) := fun K =>
    (K.contDiff_height 0).of_le (by norm_cast)
  obtain ⟨p, A, hA⟩ := exists_isCriticalList (hcd Ju) (hu 0) hS.exists_upper_critical
  obtain ⟨q, B, hB⟩ := exists_isCriticalList (hcd Jl) (hl 0) hS.exists_lower_critical
  obtain ⟨upM, loM, hiM, posM, hMLM, hPM⟩ := exists_picture_presentsBy hJ (c := p + q + 2)
    (s := fun i => sumSeq p q A B i)
    (Fin.strictMono_iff_lt_succ.2 fun i => sumSeq_lt hA hB i.isLt)
    (by
      show sumSeq p q A B (p + q + 2) = sumSeq p q A B 0 + 2 * Real.pi
      rw [sumSeq_last, sumSeq_of_le (Nat.zero_le _)])
    (hS.crit_sumSeq hA hB)
  obtain ⟨upU, loU, hiU, posU, hMLU, hPU⟩ := exists_picture_presentsBy hu (c := p + 2)
    (s := fun i => upperSeq p A γu i)
    (Fin.strictMono_iff_lt_succ.2 fun i => hS.upperSeq_lt hA i.isLt)
    (by
      show upperSeq p A γu (p + 2) = upperSeq p A γu 0 + 2 * Real.pi
      rw [upperSeq_last, upperSeq_of_le (Nat.zero_le _)])
    (hS.crit_upperSeq hA)
  obtain ⟨upL, loL, hiL, posL, hMLL, hPL⟩ := exists_picture_presentsBy hl (c := q + 2)
    (s := fun i => lowerSeq q B γl i)
    (Fin.strictMono_iff_lt_succ.2 fun i => hS.lowerSeq_lt hB i.isLt)
    (by
      show lowerSeq q B γl (q + 2) = lowerSeq q B γl 0 + 2 * Real.pi
      rw [lowerSeq_last, lowerSeq_zero])
    (hS.crit_lowerSeq hB)
  exact ⟨_, _, _, p, q, Picture.presents_iff.2 ⟨_, hPM⟩, Picture.presents_iff.2 ⟨_, hPU⟩,
    Picture.presents_iff.2 ⟨_, hPL⟩, hMLM, hMLU, hMLL, hS.isSum hA hB rfl rfl rfl hPM hPU hPL⟩

end IsStacked

end Invariance

end Kontsevich

end
