/-
Orthonormality and vacuum values of the bond gauge.
-/
import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Units
import Canon.Lemmas.LatticeConjectures.LevinWen.General.EdgeGauge
import Canon.Lemmas.LatticeConjectures.LevinWen.General.GaugeInterface

/-!
# The bond gauge is orthonormal and normalised at the vacuum

Each of the three matrices of the bond gauge, an exchange and a fusion on either side, has rows
that are orthonormal at the junctions that fit and zero elsewhere; so does their composite, at
the channels and bonds that fit. A column of such a matrix with an entry one has no other entry,
which gives the values at a vacuum string.

## Main results

* `LatticeConjectures.LevinWenNet.sum_edgeExchange_mul_star`, `sum_leftFusion_mul_star`,
  `sum_rightFusion_mul_star`: the rows of the three matrices.
* `LatticeConjectures.LevinWenNet.bondGauge_orthonormal`: the rows of the bond gauge.
* `LatticeConjectures.LevinWenNet.bondGauge_mul_unit`, `bondGauge_unit_mul`: vacuum strings.
-/

-- the sums over junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures.LevinWenNet

open FusionTheory LevinWen

section Rows

variable {κ X Y : Type*} [Fintype Y] {A B : κ → Type*} [∀ k, Fintype (B k)]

/-- A matrix made of blocks with orthonormal rows, along two injections, has orthonormal rows on
the blocks and zero rows elsewhere. -/
theorem sum_mul_star_of_blocks [DecidableEq X] [∀ k, DecidableEq (A k)] {α : (Σ k, A k) → X}
    {β : (Σ k, B k) → Y} {W : ∀ k, A k → B k → ℂ} (hα : α.Injective) (hβ : β.Injective)
    {f : X → Y → ℂ} (hval : ∀ k a b, f (α ⟨k, a⟩) (β ⟨k, b⟩) = W k a b)
    (hsupp : ∀ x y, f x y ≠ 0 → ∃ k a b, x = α ⟨k, a⟩ ∧ y = β ⟨k, b⟩)
    (hW : ∀ k a a', ∑ b, W k a b * star (W k a' b) = if a = a' then 1 else 0)
    (P : X → Prop) [DecidablePred P] (hP : ∀ x, P x ↔ x ∈ Set.range α) (x x' : X) :
    ∑ y, f x y * star (f x' y) = if x = x' ∧ P x then 1 else 0 := by
  by_cases hx : P x
  swap
  · rw [if_neg fun h => hx h.2]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [mul_eq_zero]
    refine Or.inl (by_contra fun h => hx ?_)
    obtain ⟨k, a, -, rfl, -⟩ := hsupp _ _ h
    exact (hP _).2 ⟨_, rfl⟩
  obtain ⟨⟨k, a⟩, rfl⟩ := (hP x).1 hx
  have hinj : Function.Injective fun b : B k => β ⟨k, b⟩ := fun b b' h => by cases hβ h; rfl
  rw [← Fintype.sum_of_injective (fun b : B k => β ⟨k, b⟩) hinj
    (fun b => W k a b * star (f x' (β ⟨k, b⟩))) _ (fun y hy => ?_) (fun b => by rw [hval])]
  · by_cases hx' : ∃ a', x' = α ⟨k, a'⟩
    · obtain ⟨a', rfl⟩ := hx'
      simp only [hval, hW]
      refine if_congr ⟨fun h => ⟨by rw [h], hx⟩, fun h => ?_⟩ rfl rfl
      cases hα h.1
      rfl
    · rw [if_neg fun h => hx' ⟨a, h.1.symm⟩]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [mul_eq_zero, star_eq_zero]
      refine Or.inr (by_contra fun h => hx' ?_)
      obtain ⟨k', a', b', rfl, hb⟩ := hsupp _ _ h
      cases hβ hb
      exact ⟨a', rfl⟩
  · rw [mul_eq_zero]
    refine Or.inl (by_contra fun h => hy ?_)
    obtain ⟨k', a', b', ha, rfl⟩ := hsupp _ _ h
    cases hα ha
    exact ⟨b', rfl⟩

/-- In a matrix with rows that are orthonormal or zero, an entry equal to one is the only
non-zero entry of its column. -/
theorem apply_eq_ite_of_apply_eq_one [DecidableEq X] {f : X → Y → ℂ} {P : X → Prop}
    [DecidablePred P] (hf : ∀ x x', ∑ y, f x y * star (f x' y) = if x = x' ∧ P x then 1 else 0)
    {x₀ : X} {y₀ : Y} (h₀ : f x₀ y₀ = 1) (x : X) : f x y₀ = if x = x₀ then 1 else 0 := by
  classical
  split_ifs with h
  · rw [h, h₀]
  have hzero : ∀ s : Finset Y, ∑ y ∈ s, f x₀ y * star (f x₀ y) = 0 → ∀ y ∈ s, f x₀ y = 0 := by
    intro s hs y hy
    have h0 := congrArg Complex.re hs
    simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_re,
      Complex.zero_re] at h0
    exact Complex.normSq_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg _).1 h0 y hy)
  have hrow : ∀ y, y ≠ y₀ → f x₀ y = 0 := by
    intro y hy
    have hsum := hf x₀ x₀
    have hP : P x₀ := by
      by_contra hP
      rw [if_neg fun h => hP h.2] at hsum
      exact one_ne_zero (h₀.symm.trans (hzero _ hsum y₀ (Finset.mem_univ _)))
    rw [if_pos ⟨rfl, hP⟩, ← Finset.add_sum_erase _ _ (Finset.mem_univ y₀), h₀, star_one, one_mul,
      add_eq_left] at hsum
    exact hzero _ hsum y (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩)
  have h1 := hf x x₀
  rw [if_neg fun h' => h h'.1, Fintype.sum_eq_single y₀ fun y hy => by rw [hrow y hy]; simp, h₀,
    star_one, mul_one] at h1
  exact h1

/-- A sum over a product of two composites, taken apart. -/
theorem sum_sum_mul_star_comp {Z W : Type*} [Fintype Z] [Fintype W] (f : Z → Y → ℂ)
    (g g' : Z → W → ℂ) :
    ∑ y, ∑ w, (∑ z, f z y * g z w) * star (∑ z, f z y * g' z w) =
      ∑ z, ∑ z', (∑ y, f z y * star (f z' y)) * ∑ w, g z w * star (g' z' w) := by
  simp only [star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => by ring

end Rows

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The entries of an exchange. -/
theorem edgeExchange_place (k : ExchangeData T) :
    edgeExchange T (exchangePlace T k).1.1 (exchangePlace T k).1.2 (exchangePlace T k).2.1
      (exchangePlace T k).2.2 = exchangeCoeff T k := by
  simp [edgeExchange, (exchangePlace_injective (T := T)).eq_iff]

/-- The entries of a fusion on the left. -/
theorem leftFusion_place (k : LeftData T) :
    leftFusion T (leftPlace T k).1.1 (leftPlace T k).1.2 (leftPlace T k).2.1 (leftPlace T k).2.2 =
      leftCoeff T k := by
  simp [leftFusion, (leftPlace_injective (T := T)).eq_iff]

/-- The entries of a fusion on the right. -/
theorem rightFusion_place (k : RightData T) :
    rightFusion T (rightPlace T k).1.1 (rightPlace T k).1.2 (rightPlace T k).2.1
      (rightPlace T k).2.2 = rightCoeff T k := by
  simp [rightFusion, (rightPlace_injective (T := T)).eq_iff]

/-- The rows of an exchange are orthonormal at the junctions that follow one another, and zero
elsewhere. -/
theorem sum_edgeExchange_mul_star (x x' : State T × State T) :
    ∑ y : State T × State T,
        edgeExchange T y.1 y.2 x.1 x.2 * star (edgeExchange T y.1 y.2 x'.1 x'.2) =
      if x = x' ∧ x.1.2.2.1 = x.2.1 then 1 else 0 := by
  refine sum_mul_star_of_blocks (κ := M × M × M × M)
    (A := fun k => Σ v, T.V k.1 k.2.2.1 v × T.V v k.2.1 k.2.2.2)
    (B := fun k => Σ v, T.V k.1 v k.2.2.2 × T.V k.2.2.1 k.2.1 v)
    (α := fun l => (⟨l.1.1, l.1.2.2.1, l.2.1, l.2.2.1⟩, ⟨l.2.1, l.1.2.1, l.1.2.2.2, l.2.2.2⟩))
    (β := fun r => (⟨r.1.1, r.2.1, r.1.2.2.2, r.2.2.1⟩, ⟨r.1.2.2.1, r.1.2.1, r.2.1, r.2.2.2⟩))
    (W := fun k a b => T.F k.1 k.2.2.1 k.2.1 k.2.2.2 a b)
    (f := fun x y : State T × State T => edgeExchange T y.1 y.2 x.1 x.2) ?_ ?_
    (fun k a b => edgeExchange_place T ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, b, a⟩) ?_
    (fun k a a' => T.F_mul_star _ _ _ _ a a') (fun x => x.1.2.2.1 = x.2.1) ?_ x x'
  · rintro ⟨⟨s, t, a, a''⟩, v, p, q⟩ ⟨⟨s', t', b, b''⟩, v', p', q'⟩ h
    simp only at h
    cases h
    rfl
  · rintro ⟨⟨s, t, a, a''⟩, v, p, q⟩ ⟨⟨s', t', b, b''⟩, v', p', q'⟩ h
    simp only at h
    cases h
    rfl
  · intro x y h
    obtain ⟨⟨s, t, a, a'', r, l⟩, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hk, -⟩ := ite_ne_right_iff.1 hk
    exact ⟨(s, t, a, a''), l, r, (congrArg Prod.snd hk).symm, (congrArg Prod.fst hk).symm⟩
  · intro x
    constructor
    · obtain ⟨⟨s, a, v, l⟩, ⟨v', t, a'', l'⟩⟩ := x
      intro h
      dsimp only at h
      subst h
      exact ⟨⟨(s, t, a, a''), v, l, l'⟩, rfl⟩
    · rintro ⟨l, rfl⟩
      rfl

/-- The rows of a fusion on the left are orthonormal at a channel with a junction of its label,
and zero elsewhere. -/
theorem sum_leftFusion_mul_star (x x' : State T × State T) :
    ∑ y : State T × State T,
        leftFusion T y.1 y.2 x.1 x.2 * star (leftFusion T y.1 y.2 x'.1 x'.2) =
      if x = x' ∧ x.2.1 = x.1.2.2.1 then 1 else 0 := by
  refine sum_mul_star_of_blocks (κ := M × M × M × M)
    (A := fun k => Σ w, T.V k.1 k.2.1 w × T.V w k.2.2.1 k.2.2.2)
    (B := fun k => Σ v, T.V k.1 v k.2.2.2 × T.V k.2.1 k.2.2.1 v)
    (α := fun i => (⟨i.1.1, i.1.2.1, i.2.1, i.2.2.1⟩, ⟨i.2.1, i.1.2.2.1, i.1.2.2.2, i.2.2.2⟩))
    (β := fun j => (⟨j.1.1, j.2.1, j.1.2.2.2, j.2.2.1⟩, ⟨j.1.2.1, j.1.2.2.1, j.2.1, j.2.2.2⟩))
    (W := fun k i j => leftGauge T j.2.1 j.2.2 i.2.1 i.2.2)
    (f := fun x y : State T × State T => leftFusion T y.1 y.2 x.1 x.2) ?_ ?_
    (fun k a b => leftFusion_place T ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, b, a⟩) ?_
    (fun k a a' => sum_leftGauge_mul_star T a a') (fun x => x.2.1 = x.1.2.2.1) ?_ x x'
  · rintro ⟨⟨s, t, a, a''⟩, v, p, q⟩ ⟨⟨s', t', b, b''⟩, v', p', q'⟩ h
    simp only at h
    cases h
    rfl
  · rintro ⟨⟨s, t, a, a''⟩, v, p, q⟩ ⟨⟨s', t', b, b''⟩, v', p', q'⟩ h
    simp only at h
    cases h
    rfl
  · intro x y h
    obtain ⟨⟨s, t, a, a'', j, i⟩, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hk, -⟩ := ite_ne_right_iff.1 hk
    exact ⟨(s, t, a, a''), i, j, (congrArg Prod.snd hk).symm, (congrArg Prod.fst hk).symm⟩
  · intro x
    constructor
    · obtain ⟨⟨s, t, w, μ⟩, ⟨w', a, a'', g⟩⟩ := x
      intro h
      dsimp only at h
      subst h
      exact ⟨⟨(s, t, a, a''), _, μ, g⟩, rfl⟩
    · rintro ⟨l, rfl⟩
      rfl

/-- The rows of a fusion on the right are orthonormal at a channel with a junction of the dual of
its label, and zero elsewhere. -/
theorem sum_rightFusion_mul_star (x x' : State T × State T) :
    ∑ y : State T × State T,
        rightFusion T y.1 y.2 x.1 x.2 * star (rightFusion T y.1 y.2 x'.1 x'.2) =
      if x = x' ∧ x.2.2.1 = T.dual x.1.2.2.1 then 1 else 0 := by
  refine sum_mul_star_of_blocks (κ := M × M × M × M)
    (A := fun k => Σ w, T.V k.1 k.2.1 w × T.V k.2.2.1 (T.dual w) k.2.2.2)
    (B := fun k => Σ v, T.V v (T.dual k.1) k.2.2.2 × T.V k.2.2.1 (T.dual k.2.1) v)
    (α := fun i =>
      (⟨i.1.1, i.1.2.1, i.2.1, i.2.2.1⟩, ⟨i.1.2.2.1, T.dual i.2.1, i.1.2.2.2, i.2.2.2⟩))
    (β := fun j =>
      (⟨j.2.1, T.dual j.1.1, j.1.2.2.2, j.2.2.1⟩, ⟨j.1.2.2.1, T.dual j.1.2.1, j.2.1, j.2.2.2⟩))
    (W := fun k i j => rightGauge T j.2.1 j.2.2 i.2.1 i.2.2)
    (f := fun x y : State T × State T => rightFusion T y.1 y.2 x.1 x.2) ?_ ?_
    (fun k a b => rightFusion_place T ⟨k.1, k.2.1, k.2.2.1, k.2.2.2, b, a⟩) ?_
    (fun k a a' => ?_) (fun x => x.2.2.1 = T.dual x.1.2.2.1) ?_ x x'
  · rintro ⟨⟨s, t, a, a''⟩, v, p, q⟩ ⟨⟨s', t', b, b''⟩, v', p', q'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only at h1 h2
    cases h1
    cases h2
    rfl
  · rintro ⟨⟨s, t, a, a''⟩, v, p, q⟩ ⟨⟨s', t', b, b''⟩, v', p', q'⟩ h
    have hd : Function.Injective T.dual := Function.Involutive.injective T.dual_dual
    obtain rfl : s = s' := hd (congrArg (fun z : State T × State T => z.1.2.1) h)
    obtain rfl : t = t' := hd (congrArg (fun z : State T × State T => z.2.2.1) h)
    obtain rfl : a = b := congrArg (fun z : State T × State T => z.2.1) h
    obtain rfl : a'' = b'' := congrArg (fun z : State T × State T => z.1.2.2.1) h
    obtain rfl : v = v' := congrArg (fun z : State T × State T => z.1.1) h
    simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro x y h
    obtain ⟨⟨s, t, a, a'', j, i⟩, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hk, -⟩ := ite_ne_right_iff.1 hk
    exact ⟨(s, t, a, a''), i, j, (congrArg Prod.snd hk).symm, (congrArg Prod.fst hk).symm⟩
  · refine Eq.trans (Fintype.sum_equiv (Equiv.sigmaCongrRight fun v => Equiv.prodComm _ _) _ _ ?_)
      (sum_rightGauge_mul_star_eq T a a')
    exact fun b => rfl
  · intro x
    constructor
    · obtain ⟨⟨s, t, w, μ⟩, ⟨a, w', a'', g⟩⟩ := x
      intro h
      dsimp only at h
      subst h
      exact ⟨⟨(s, t, a, a''), w, μ, g⟩, rfl⟩
    · rintro ⟨l, rfl⟩
      rfl

/-- The two bonds taken apart into the exchanged junctions and the kept ones. -/
def bondPairs : ((State T × State T) × State T × State T) ≃ Bond T × Bond T where
  toFun z := ((z.1.1, z.2.1), (z.2.2, z.1.2))
  invFun z := ((z.1.1, z.2.2), z.1.2, z.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The changes of variables at the two ends of an edge cancel.** -/
theorem bondGauge_orthonormal (iL iR iL' iR' : State T) (m m' : Bond T)
    (hm : IsChannelBond T iL iR m) :
    ∑ p : Bond T, ∑ q : Bond T, bondGauge T p q iL iR m * star (bondGauge T p q iL' iR' m') =
      if iL = iL' ∧ iR = iR' ∧ m = m' then 1 else 0 := by
  obtain ⟨h1, h2, h3⟩ := hm
  have hvalid : ∀ (z : State T × State T) (w : State T × State T), z.1.2.2.1 ≠ z.2.1 →
      leftFusion T z.1 w.2 iL m.1 * rightFusion T w.1 z.2 iR m.2 = 0 := by
    intro z w hz
    by_contra hne
    obtain ⟨hL, hR⟩ := mul_ne_zero_iff.1 hne
    exact hz (((leftFusion_ne_zero hL).2.2.2.2.2.symm.trans h3).trans
      (rightFusion_ne_zero hR).2.2.2.2.1)
  have hcomp : ∀ p q iL iR (m : Bond T), bondGauge T p q iL iR m =
      ∑ z : State T × State T, edgeExchange T p.1 q.2 z.1 z.2 *
        (leftFusion T z.1 q.1 iL m.1 * rightFusion T p.2 z.2 iR m.2) := fun p q iL iR m => by
    rw [Fintype.sum_prod_type, bondGauge]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  calc _ = ∑ y : State T × State T, ∑ w : State T × State T,
        (∑ z : State T × State T, edgeExchange T y.1 y.2 z.1 z.2 *
          (leftFusion T z.1 w.2 iL m.1 * rightFusion T w.1 z.2 iR m.2)) *
        star (∑ z : State T × State T, edgeExchange T y.1 y.2 z.1 z.2 *
          (leftFusion T z.1 w.2 iL' m'.1 * rightFusion T w.1 z.2 iR' m'.2)) := by
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        refine (Fintype.sum_equiv (bondPairs T) _ _ fun z => ?_).symm
        rw [hcomp, hcomp]
        rfl
    _ = ∑ z : State T × State T, ∑ w : State T × State T,
        leftFusion T z.1 w.2 iL m.1 * rightFusion T w.1 z.2 iR m.2 *
          star (leftFusion T z.1 w.2 iL' m'.1 * rightFusion T w.1 z.2 iR' m'.2) := by
        rw [sum_sum_mul_star_comp]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [sum_edgeExchange_mul_star]
        by_cases hz : z.1.2.2.1 = z.2.1
        · simp [hz, ite_mul]
        · simp [hz, hvalid z _ hz]
    _ = (∑ y : State T × State T,
          leftFusion T y.1 y.2 iL m.1 * star (leftFusion T y.1 y.2 iL' m'.1)) *
        ∑ y : State T × State T,
          rightFusion T y.1 y.2 iR m.2 * star (rightFusion T y.1 y.2 iR' m'.2) := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul_sum, star_mul']
        refine Finset.sum_congr rfl fun kl _ => ?_
        rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [sum_leftFusion_mul_star T (iL, m.1) (iL', m'.1),
          sum_rightFusion_mul_star T (iR, m.2) (iR', m'.2)]
        simp only [h1, h2, and_true, Prod.mk.injEq, ite_mul, one_mul, zero_mul, ← ite_and]
        refine if_congr ?_ rfl rfl
        rw [Prod.ext_iff (x := m)]
        tauto

/-! ### Vacuum strings -/

/-- Exchanging a junction with a vacuum junction on its right changes nothing. -/
theorem edgeExchange_unitL {s a d : M} (φ : T.V s a d) (x : State T × State T) :
    edgeExchange T ⟨s, a, d, φ⟩ ⟨a, T.one, a, T.unitL a⟩ x.1 x.2 =
      if x = (⟨s, a, d, φ⟩, ⟨d, T.one, d, T.unitL d⟩) then 1 else 0 := by
  refine apply_eq_ite_of_apply_eq_one
    (f := fun x y : State T × State T => edgeExchange T y.1 y.2 x.1 x.2)
    (P := fun x => x.1.2.2.1 = x.2.1) (sum_edgeExchange_mul_star T)
    (y₀ := (⟨s, a, d, φ⟩, ⟨a, T.one, a, T.unitL a⟩)) ?_ x
  refine (edgeExchange_place T
    ⟨s, T.one, a, d, ⟨a, φ, T.unitL a⟩, ⟨d, φ, T.unitL d⟩⟩).trans ?_
  simpa [exchangeCoeff] using T.F_vacuum_right s a d φ φ

/-- Exchanging a vacuum junction with a junction inside it changes nothing. -/
theorem edgeExchange_unitR {a t d : M} (ψ : T.V a t d) (x : State T × State T) :
    edgeExchange T ⟨T.one, d, d, T.unitR d⟩ ⟨a, t, d, ψ⟩ x.1 x.2 =
      if x = (⟨T.one, a, a, T.unitR a⟩, ⟨a, t, d, ψ⟩) then 1 else 0 := by
  refine apply_eq_ite_of_apply_eq_one
    (f := fun x y : State T × State T => edgeExchange T y.1 y.2 x.1 x.2)
    (P := fun x => x.1.2.2.1 = x.2.1) (sum_edgeExchange_mul_star T)
    (y₀ := (⟨T.one, d, d, T.unitR d⟩, ⟨a, t, d, ψ⟩)) ?_ x
  refine (edgeExchange_place T
    ⟨T.one, t, a, d, ⟨d, T.unitR d, ψ⟩, ⟨a, T.unitR a, ψ⟩⟩).trans ?_
  simpa [exchangeCoeff] using T.F_vacuum_left a t d ψ ψ

/-- A vacuum junction laid first on the left fuses to nothing. -/
theorem leftFusion_unitR {s a d : M} (φ : T.V s a d) (x : State T × State T) :
    leftFusion T ⟨s, a, d, φ⟩ ⟨T.one, a, a, T.unitR a⟩ x.1 x.2 =
      if x = (⟨s, T.one, s, T.unitL s⟩, ⟨s, a, d, φ⟩) then 1 else 0 := by
  refine apply_eq_ite_of_apply_eq_one
    (f := fun x y : State T × State T => leftFusion T y.1 y.2 x.1 x.2)
    (P := fun x => x.2.1 = x.1.2.2.1) (sum_leftFusion_mul_star T)
    (y₀ := (⟨s, a, d, φ⟩, ⟨T.one, a, a, T.unitR a⟩)) ?_ x
  refine (leftFusion_place T
    ⟨s, T.one, a, d, ⟨a, φ, T.unitR a⟩, ⟨s, T.unitL s, φ⟩⟩).trans ?_
  simp [leftCoeff, leftGauge_unitL]

/-- A vacuum junction laid last on the left fuses to nothing. -/
theorem leftFusion_unit_mul {t a d : M} (ψ : T.V t a d) (x : State T × State T) :
    leftFusion T ⟨T.one, d, d, T.unitR d⟩ ⟨t, a, d, ψ⟩ x.1 x.2 =
      if x = (⟨T.one, t, t, T.unitR t⟩, ⟨t, a, d, ψ⟩) then 1 else 0 := by
  refine apply_eq_ite_of_apply_eq_one
    (f := fun x y : State T × State T => leftFusion T y.1 y.2 x.1 x.2)
    (P := fun x => x.2.1 = x.1.2.2.1) (sum_leftFusion_mul_star T)
    (y₀ := (⟨T.one, d, d, T.unitR d⟩, ⟨t, a, d, ψ⟩)) ?_ x
  refine (leftFusion_place T
    ⟨T.one, t, a, d, ⟨d, T.unitR d, ψ⟩, ⟨t, T.unitR t, ψ⟩⟩).trans ?_
  simp [leftCoeff, leftGauge_unitR]

/-- The junction of a vacuum string on the right, with the label written as a dual. -/
theorem exists_unitL_state (a : M) :
    ∃ χ : T.V a (T.dual T.one) a,
      (⟨a, T.dual T.one, a, χ⟩ : State T) = ⟨a, T.one, a, T.unitL a⟩ := by
  rw [dual_vacuum]
  exact ⟨_, rfl⟩

/-- A vacuum junction laid first on the right fuses to nothing. -/
theorem rightFusion_unitL {s a d : M} (χ : T.V a (T.dual s) d) (x : State T × State T) :
    rightFusion T ⟨a, T.dual s, d, χ⟩ ⟨a, T.one, a, T.unitL a⟩ x.1 x.2 =
      if x = (⟨s, T.one, s, T.unitL s⟩, ⟨a, T.dual s, d, χ⟩) then 1 else 0 := by
  obtain ⟨η, hη⟩ := exists_unitL_state T a
  rw [← hη]
  refine apply_eq_ite_of_apply_eq_one
    (f := fun x y : State T × State T => rightFusion T y.1 y.2 x.1 x.2)
    (P := fun x => x.2.2.1 = T.dual x.1.2.2.1) (sum_rightFusion_mul_star T)
    (y₀ := (⟨a, T.dual s, d, χ⟩, ⟨a, T.dual T.one, a, η⟩)) ?_ x
  refine (rightFusion_place T
    ⟨s, T.one, a, d, ⟨a, χ, η⟩, ⟨s, T.unitL s, χ⟩⟩).trans ?_
  simp [rightCoeff, rightGauge_unitL]

/-- A vacuum junction laid last on the right fuses to nothing. -/
theorem rightFusion_unit_mul {t a d : M} (χ : T.V a (T.dual t) d) (x : State T × State T) :
    rightFusion T ⟨d, T.one, d, T.unitL d⟩ ⟨a, T.dual t, d, χ⟩ x.1 x.2 =
      if x = (⟨T.one, t, t, T.unitR t⟩, ⟨a, T.dual t, d, χ⟩) then 1 else 0 := by
  obtain ⟨η, hη⟩ := exists_unitL_state T d
  rw [← hη]
  refine apply_eq_ite_of_apply_eq_one
    (f := fun x y : State T × State T => rightFusion T y.1 y.2 x.1 x.2)
    (P := fun x => x.2.2.1 = T.dual x.1.2.2.1) (sum_rightFusion_mul_star T)
    (y₀ := (⟨d, T.dual T.one, d, η⟩, ⟨a, T.dual t, d, χ⟩)) ?_ x
  refine (rightFusion_place T
    ⟨T.one, t, a, d, ⟨d, η, χ⟩, ⟨t, T.unitR t, χ⟩⟩).trans ?_
  simp [rightCoeff, rightGauge_unitR]

/-- Every label is a dual. -/
theorem exists_dual_eq (w : M) : ∃ s, w = T.dual s :=
  ⟨T.dual w, (T.dual_dual w).symm⟩

/-- **A vacuum string laid first changes nothing.** -/
theorem bondGauge_mul_unit (p : Bond T) (x : M) (iL iR : State T) (m : Bond T)
    (h : p.1.2.2.1 = p.2.1) :
    bondGauge T p (unitBond T x) iL iR m =
      if x = p.1.2.1 ∧ m = p ∧ iL = ⟨p.1.1, T.one, p.1.1, T.unitL p.1.1⟩ ∧
          iR = ⟨T.dual p.2.2.1, T.one, T.dual p.2.2.1, T.unitL (T.dual p.2.2.1)⟩ then 1 else 0 := by
  obtain ⟨⟨s, a, d, φ⟩, ⟨d', w, e, χ⟩⟩ := p
  obtain rfl : d = d' := h
  obtain ⟨sR, rfl⟩ := exists_dual_eq T w
  rw [T.dual_dual]
  simp only [bondGauge, unitBond]
  by_cases hx : x = a
  · subst hx
    rw [Fintype.sum_eq_single ⟨s, x, d, φ⟩ fun kl hkl => Finset.sum_eq_zero fun kr _ => by
      rw [edgeExchange_unitL T φ (kl, kr), if_neg (fun h => hkl (congrArg Prod.fst h)), zero_mul,
        zero_mul]]
    rw [Fintype.sum_eq_single ⟨d, T.one, d, T.unitL d⟩ fun kr hkr => by
      rw [edgeExchange_unitL T φ (_, kr), if_neg (fun h => hkr (congrArg Prod.snd h)), zero_mul,
        zero_mul]]
    rw [edgeExchange_unitL T φ (_, _), if_pos rfl, one_mul, leftFusion_unitR T φ (iL, m.1),
      rightFusion_unitL T χ (iR, m.2), ite_zero_mul_ite_zero, mul_one]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, true_and]
    rw [Prod.ext_iff (x := m)]
    tauto
  · rw [if_neg fun h => hx h.1]
    refine Finset.sum_eq_zero fun kl _ => Finset.sum_eq_zero fun kr _ => ?_
    have h0 : edgeExchange T ⟨s, a, d, φ⟩ ⟨x, T.one, x, T.unitL x⟩ kl kr = 0 := by
      by_contra hne
      exact hx (edgeExchange_ne_zero hne).2.2.1
    rw [h0, zero_mul, zero_mul]

/-- **A vacuum string laid last changes nothing.** -/
theorem bondGauge_unit_mul (q : Bond T) (x : M) (iL iR : State T) (m : Bond T)
    (h : q.1.2.2.1 = q.2.1) :
    bondGauge T (unitBond T x) q iL iR m =
      if x = q.2.2.2.1 ∧ m = q ∧ iL = ⟨T.one, q.1.1, q.1.1, T.unitR q.1.1⟩ ∧
          iR = ⟨T.one, T.dual q.2.2.1, T.dual q.2.2.1, T.unitR (T.dual q.2.2.1)⟩ then 1 else 0 := by
  obtain ⟨⟨t, a, d, ψ⟩, ⟨d', w, e, χ⟩⟩ := q
  obtain rfl : d = d' := h
  obtain ⟨tR, rfl⟩ := exists_dual_eq T w
  rw [T.dual_dual]
  simp only [bondGauge, unitBond]
  by_cases hx : x = e
  · subst hx
    rw [Fintype.sum_eq_single ⟨T.one, d, d, T.unitR d⟩ fun kl hkl =>
      Finset.sum_eq_zero fun kr _ => by
        rw [edgeExchange_unitR T χ (kl, kr), if_neg (fun h => hkl (congrArg Prod.fst h)), zero_mul,
          zero_mul]]
    rw [Fintype.sum_eq_single ⟨d, T.dual tR, x, χ⟩ fun kr hkr => by
      rw [edgeExchange_unitR T χ (_, kr), if_neg (fun h => hkr (congrArg Prod.snd h)), zero_mul,
        zero_mul]]
    rw [edgeExchange_unitR T χ (_, _), if_pos rfl, one_mul, leftFusion_unit_mul T ψ (iL, m.1),
      rightFusion_unit_mul T χ (iR, m.2), ite_zero_mul_ite_zero, mul_one]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq, true_and]
    rw [Prod.ext_iff (x := m)]
    tauto
  · rw [if_neg fun h => hx h.1]
    refine Finset.sum_eq_zero fun kl _ => Finset.sum_eq_zero fun kr _ => ?_
    have h0 : edgeExchange T ⟨T.one, x, x, T.unitR x⟩ ⟨d, T.dual tR, e, χ⟩ kl kr = 0 := by
      by_contra hne
      exact hx (edgeExchange_ne_zero hne).2.2.1.symm
    rw [h0, zero_mul, zero_mul]

end LatticeConjectures.LevinWenNet
