/-
The signed crossings of the pieces of two arcs.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.GapCrossings

/-!
# Crossings of pieces of arcs

An arc that starts and stops at a base point to the right of all rays is cut by the rays into
pieces, whose ends are sides of rays or the base point.  Two pieces cross algebraically as their
ends are linked, when no point of one arc lies straight above the base point of the other.

## Main definitions and results

* `FurtherTheory.GoldmanTuraev.IsPieceEnd`: an end of a piece.
* `FurtherTheory.GoldmanTuraev.two_mul_sum_sign_eq_endLinking_of_ends`: the crossings of two
  pieces.
-/

open Set Filter Topology
open scoped Real
open Diagram (planeDet)

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev _root_.GoldmanTuraev.Gap

variable {n : ℕ} {R : Rays n}

/-- A curve has an end at a parameter, approached along a filter: it is at the base point, or on a
ray and near the parameter on the given side of it. -/
def IsPieceEnd (R : Rays n) (X : ℝ → EuclideanSpace ℝ (Fin 2)) (o : EuclideanSpace ℝ (Fin 2))
    (p : ℝ) (F : Filter ℝ) : Option (Letter n) → Prop
  | none => X p = o
  | some l => X p 0 = R.foot l.1 0 ∧ R.foot l.1 1 < X p 1 ∧
      ∀ᶠ s in F, OnSide l.2 (X s 0 - R.foot l.1 0)

/-- The place of an end: a side of a ray and the height on it, or the given place. -/
def endPlace (o : ℤ × ℝ) (h : ℝ) : Option (Letter n) → ℤ × ℝ
  | none => o
  | some l => (Gap.exit l, h)

/-- The side from which an end is seen. -/
def endSide (E : Option (Letter n)) : Bool := E.elim true Prod.snd

variable {X Y X' Y' : ℝ → EuclideanSpace ℝ (Fin 2)} {o o' : EuclideanSpace ℝ (Fin 2)}
  {p q : ℝ} {F F' : Filter ℝ} {E E' : Option (Letter n)}

/-- The half turn at two ends is their order. -/
theorem endsAngle_of_ends (hfoot : ∀ k, R.foot k 0 < o' 0) (hoo : o' 0 < o 0)
    (hX : IsPieceEnd R X o p F E) (hY : IsPieceEnd R Y o' q F' E') (hne : X p ≠ Y q) {h h' : ℝ} :
    endsAngle (endSide E) (endSide E') (X p - Y q) =
      π * endSign (endPlace (2 * n + 1, h) (X p 1) E) (endPlace (2 * n, h') (Y q 1) E') := by
  have hlt : ∀ l : Letter n, Gap.exit l < 2 * n := fun l => by
    obtain ⟨i, b⟩ := l
    have := i.isLt
    cases b <;> simp only [Gap.exit, Bool.false_eq_true, if_false, if_true] <;> omega
  have hgt : ∀ {a b : ℤ × ℝ} {w : EuclideanSpace ℝ (Fin 2)} (ra rb : Bool), b.1 < a.1 → 0 < w 0 →
      endsAngle ra rb w = π * endSign a b := fun {a b w} ra rb h1 h2 => by
    rw [endsAngle_of_ne _ _ h2.ne', sign_pos h2, endSign, if_neg h1.ne', sign_pos (sub_pos.2 h1)]
  have hgt' : ∀ {a b : ℤ × ℝ} {w : EuclideanSpace ℝ (Fin 2)} (ra rb : Bool), a.1 < b.1 → w 0 < 0 →
      endsAngle ra rb w = π * endSign a b := fun {a b w} ra rb h1 h2 => by
    rw [endsAngle_of_ne _ _ h2.ne, sign_neg h2, endSign, if_neg h1.ne, sign_neg (sub_neg.2 h1)]
  cases E with
  | none =>
    obtain rfl : X p = o := hX
    cases E' with
    | none =>
      obtain rfl : Y q = o' := hY
      exact hgt _ _ (by simp [endPlace]) (by simpa using hoo)
    | some l =>
      refine hgt _ _ ((hlt l).trans (by simp [endPlace])) ?_
      have := hY.1
      have := hfoot l.1
      simp
      linarith
  | some l =>
    cases E' with
    | none =>
      obtain rfl : Y q = o' := hY
      refine hgt' _ _ (hlt l) ?_
      have := hX.1
      have := hfoot l.1
      simp
      linarith
    | some l' => exact endsAngle_sub l.1 l'.1 l.2 l'.2 hX.1 hY.1 hne

/-- A base point is not straight above or below an end of the other arc. -/
theorem fst_ne_of_none (hfoot : ∀ k, R.foot k 0 < o' 0) (hoo : o' 0 < o 0)
    (hX : IsPieceEnd R X o p F E) (hY : IsPieceEnd R Y o' q F' E') (h : E = none ∨ E' = none) :
    X p 0 ≠ Y q 0 := by
  cases E with
  | none =>
    obtain rfl : X p = o := hX
    cases E' with
    | none =>
      obtain rfl : Y q = o' := hY
      exact hoo.ne'
    | some l => exact (hY.1.trans_lt ((hfoot l.1).trans hoo)).ne'
  | some l =>
    obtain rfl : E' = none := by simpa using h
    obtain rfl : Y q = o' := hY
    exact (hX.1.trans_lt (hfoot l.1)).ne

/-- Near an end a curve is on its side of what lies straight below. -/
theorem eventually_onSide_of_end {c : ℝ} (hX : IsPieceEnd R X o p F E) (h : E = none → X p 0 ≠ c)
    (h0 : X p 0 = c) : ∀ᶠ s in F, OnSide (endSide E) (X s 0 - c) := by
  cases E with
  | none => exact absurd h0 (h rfl)
  | some l => exact h0 ▸ hX.1 ▸ hX.2.2

/-- No inner point of a piece lies straight above an end of the other arc. -/
theorem not_isUp_sub_end (hX : IsPieceEnd R X o p F E) {a : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ R.slit) (ho : ¬IsUp (a - o)) : ¬IsUp (a - X p) := by
  cases E with
  | none =>
    obtain rfl : X p = o := hX
    exact ho
  | some l => exact not_isUp_sub ha hX.1 hX.2.1

/-- **Crossings of two pieces of arcs.** -/
theorem two_mul_sum_sign_eq_endLinking_of_ends {p₀ p₁ q₀ q₁ : ℝ} (hp : p₀ < p₁) (hq : q₀ < q₁)
    (hfoot : ∀ k, R.foot k 0 < o' 0) (hoo : o' 0 < o 0)
    (hX : ContinuousOn X (Icc p₀ p₁)) (hY : ContinuousOn Y (Icc q₀ q₁))
    (hX' : ∀ s ∈ Ioo p₀ p₁, HasDerivAt X (X' s) s) (hY' : ∀ t ∈ Ioo q₀ q₁, HasDerivAt Y (Y' t) t)
    {E₀ E₁ D₀ D₁ : Option (Letter n)} (hE₀ : IsPieceEnd R X o p₀ (𝓝[>] p₀) E₀)
    (hE₁ : IsPieceEnd R X o p₁ (𝓝[<] p₁) E₁) (hD₀ : IsPieceEnd R Y o' q₀ (𝓝[>] q₀) D₀)
    (hD₁ : IsPieceEnd R Y o' q₁ (𝓝[<] q₁) D₁)
    (hXgap : ∀ s ∈ Ioo p₀ p₁, X s ∈ R.slit ∧ ¬IsUp (X s - o'))
    (hYgap : ∀ t ∈ Ioo q₀ q₁, Y t ∈ R.slit ∧ ¬IsUp (Y t - o))
    (hin : ∀ s ∈ Icc p₀ p₁, ∀ t ∈ Icc q₀ q₁, X s = Y t → s ∈ Ioo p₀ p₁ ∧ t ∈ Ioo q₀ q₁)
    (Z : Finset (ℝ × ℝ))
    (hZ : ∀ v, v ∈ Z ↔ v ∈ Ioo p₀ p₁ ×ˢ Ioo q₀ q₁ ∧ X v.1 = Y v.2)
    (hdet : ∀ v ∈ Z, planeDet (X' v.1) (Y' v.2) ≠ 0) (h h' : ℝ) :
    2 * ∑ z ∈ Z, (SignType.sign (planeDet (X' z.1) (Y' z.2)) : ℤ) =
      endLinking (endPlace (2 * n + 1, h) (X p₀ 1) E₀) (endPlace (2 * n + 1, h) (X p₁ 1) E₁)
        (endPlace (2 * n, h') (Y q₀ 1) D₀) (endPlace (2 * n, h') (Y q₁ 1) D₁) := by
  have mp := left_mem_Icc.2 hp.le
  have mp' := right_mem_Icc.2 hp.le
  have mq := left_mem_Icc.2 hq.le
  have mq' := right_mem_Icc.2 hq.le
  have hne : ∀ s ∈ Icc p₀ p₁, ∀ t ∈ Icc q₀ q₁, (s ∉ Ioo p₀ p₁ ∨ t ∉ Ioo q₀ q₁) → X s ≠ Y t :=
    fun s hs t ht h e => h.elim (fun h => h (hin s hs t ht e).1) fun h => h (hin s hs t ht e).2
  have np : p₀ ∉ Ioo p₀ p₁ := fun h => lt_irrefl _ h.1
  have np' : p₁ ∉ Ioo p₀ p₁ := fun h => lt_irrefl _ h.2
  let G' : ℝ × ℝ → ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℝ (Y' z.2)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) -
      (ContinuousLinearMap.toSpanSingleton ℝ (X' z.1)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hG' : ∀ z, planeDet (G' z (1, 0)) (G' z (0, 1)) = -planeDet (X' z.1) (Y' z.2) := fun z => by
    simp [G', planeDet]
    ring
  have main := sum_sign_eq_endsAngle hp hq (G := fun v => Y v.2 - X v.1) (G' := G')
    ((hY.comp continuous_snd.continuousOn fun v hv => hv.2).sub
      (hX.comp continuous_fst.continuousOn fun v hv => hv.1)) Z (fun z hz => ((hZ z).1 hz).1)
    (fun v hv => ⟨fun h => (hZ v).2 ⟨hin v.1 hv.1 v.2 hv.2 (sub_eq_zero.1 h).symm,
      (sub_eq_zero.1 h).symm⟩, fun h => sub_eq_zero.2 ((hZ v).1 h).2.symm⟩)
    (fun z hz => ((hY' z.2 ((hZ z).1 hz).1.2).hasFDerivAt.comp z hasFDerivAt_snd).sub
      ((hX' z.1 ((hZ z).1 hz).1.1).hasFDerivAt.comp z hasFDerivAt_fst))
    (fun z hz => by rw [hG', neg_ne_zero]; exact hdet z hz)
    (endSide E₀) (endSide E₁) (endSide D₀) (endSide D₁) ?_ ?_
  · have key : ∀ {s t : ℝ} {F F' : Filter ℝ} {E D : Option (Letter n)}, s ∈ Icc p₀ p₁ →
        t ∈ Icc q₀ q₁ → s ∉ Ioo p₀ p₁ → IsPieceEnd R X o s F E → IsPieceEnd R Y o' t F' D →
        endsAngle (endSide E) (endSide D) (-(Y t - X s)) =
          π * endSign (endPlace (2 * n + 1, h) (X s 1) E) (endPlace (2 * n, h') (Y t 1) D) :=
      fun hs ht hns hE hD => by
        rw [neg_sub]
        exact endsAngle_of_ends hfoot hoo hE hD (hne _ hs _ ht (Or.inl hns))
    simp only [key mp mq np hE₀ hD₀, key mp mq' np hE₀ hD₁, key mp' mq np' hE₁ hD₀,
      key mp' mq' np' hE₁ hD₁, hG', Left.sign_neg, SignType.coe_neg, Finset.sum_neg_distrib] at main
    simp only [endLinking, endSign_swap (endPlace (2 * n + 1, h) _ _)]
    refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.pi_ne_zero ?_)
    push_cast at main ⊢
    linear_combination -main
  · intro t ht
    obtain ⟨F, D, hD⟩ : ∃ F D, IsPieceEnd R Y o' t F D := by
      rcases ht with rfl | rfl
      exacts [⟨_, _, hD₀⟩, ⟨_, _, hD₁⟩]
    simp only [neg_sub, PiLp.sub_apply]
    refine ⟨fun s hs => not_isUp_sub_end hD (hXgap s hs).1 (hXgap s hs).2, fun h => ?_, fun h => ?_⟩
    · exact eventually_onSide_of_end hE₀ (fun e => fst_ne_of_none hfoot hoo hE₀ hD (Or.inl e))
        (sub_eq_zero.1 h.1)
    · exact eventually_onSide_of_end hE₁ (fun e => fst_ne_of_none hfoot hoo hE₁ hD (Or.inl e))
        (sub_eq_zero.1 h.1)
  · intro s hs
    obtain ⟨F, E, hE⟩ : ∃ F E, IsPieceEnd R X o s F E := by
      rcases hs with rfl | rfl
      exacts [⟨_, _, hE₀⟩, ⟨_, _, hE₁⟩]
    refine ⟨fun t ht => not_isUp_sub_end hE (hYgap t ht).1 (hYgap t ht).2, fun h => ?_, fun h => ?_⟩
    · exact eventually_onSide_of_end hD₀
        (fun e => (fst_ne_of_none hfoot hoo hE hD₀ (Or.inr e)).symm) (sub_eq_zero.1 h.1)
    · exact eventually_onSide_of_end hD₁
        (fun e => (fst_ne_of_none hfoot hoo hE hD₁ (Or.inr e)).symm) (sub_eq_zero.1 h.1)

end FurtherTheory.GoldmanTuraev

end
