/-
The exchange of two strands at two corners of one vertex of the Levin–Wen model.
-/
import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Fusion

/-!
# Exchanging two corners of a vertex

Two strands that cross two different corners at one vertex pass one common leg, one on each side.
The corner matrices in the two orders differ by the F-matrix of that leg, which moves brackets
between the strand on the left, the leg and the strand on the right: by the matrix itself on the
root, by its conjugate on the two legs.

## Main results

* `LatticeConjectures.LevinWen.moveR_mul_moveL`: the exchange on the root.
* `LatticeConjectures.LevinWen.moveMid_mul_moveL`: the exchange on the first leg.
* `LatticeConjectures.LevinWen.moveR_mul_moveMid`: the exchange on the second leg.
-/

namespace LatticeConjectures.LevinWen

open FusionTheory

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The pentagon, solved for two strands on one leg that are moved past each other: the entries of
a slide from the left after a slide from the right are those in the other order, changed by the
F-matrix of the shared leg. -/
theorem sum_F_mul_star_F {s u' a a' b b' c c₁ c'' : M} (ψa : T.V s a a') (χb : T.V b u' b')
    (ψ₁ : T.V s c c₁) (χ₂ : T.V c₁ u' c'') (x : T.V a b c) (x'' : T.V a' b' c'') :
    ∑ x₁ : T.V a' b c₁,
      T.F a' b u' c'' ⟨c₁, x₁, χ₂⟩ ⟨b', x'', χb⟩ * star (T.F s a b c₁ ⟨a', ψa, x₁⟩ ⟨c, ψ₁, x⟩) =
    ∑ r : Σ c₂, T.V s c₂ c'' × T.V c u' c₂, ∑ x₂ : T.V a b' r.1,
      T.F s c u' c'' ⟨c₁, ψ₁, χ₂⟩ r *
        (star (T.F s a b' c'' ⟨a', ψa, x''⟩ ⟨r.1, r.2.1, x₂⟩) *
          T.F a b u' r.1 ⟨c, x, r.2.2⟩ ⟨b', x₂, χb⟩) := by
  classical
  let G : (Σ e, T.V s a e × T.V e b c₁) → (Σ f, T.V s f c'' × T.V a b' f) → ℂ := fun l r =>
    ∑ g : T.V l.1 b' c'', T.F l.1 b u' c'' ⟨c₁, l.2.2, χ₂⟩ ⟨b', g, χb⟩ *
      T.F s a b' c'' ⟨l.1, l.2.1, g⟩ r
  have hG : ∀ l r, G l r = ∑ k : M, ∑ h : T.V s k c₁, ∑ i : T.V a b k, ∑ j : T.V k u' r.1,
      T.F s a b c₁ l ⟨k, h, i⟩ * T.F s k u' c'' ⟨c₁, h, χ₂⟩ ⟨r.1, r.2.1, j⟩ *
        T.F a b u' r.1 ⟨k, i, j⟩ ⟨b', r.2.2, χb⟩ := fun l r =>
    T.pentagon s a b u' c'' l.1 c₁ r.1 b' l.2.1 l.2.2 χ₂ r.2.1 r.2.2 χb
  have hL : ∑ r : Σ f, T.V s f c'' × T.V a b' f, ∑ l : Σ e, T.V s a e × T.V e b c₁,
      star (T.F s a b' c'' ⟨a', ψa, x''⟩ r) * (star (T.F s a b c₁ l ⟨c, ψ₁, x⟩) * G l r) =
      ∑ x₁ : T.V a' b c₁,
        T.F a' b u' c'' ⟨c₁, x₁, χ₂⟩ ⟨b', x'', χb⟩ *
          star (T.F s a b c₁ ⟨a', ψa, x₁⟩ ⟨c, ψ₁, x⟩) := by
    rw [Finset.sum_comm]
    have key : ∀ l : Σ e, T.V s a e × T.V e b c₁,
        ∑ r : Σ f, T.V s f c'' × T.V a b' f,
          star (T.F s a b' c'' ⟨a', ψa, x''⟩ r) * (star (T.F s a b c₁ l ⟨c, ψ₁, x⟩) * G l r) =
        ∑ g : T.V l.1 b' c'',
          (star (T.F s a b c₁ l ⟨c, ψ₁, x⟩) * T.F l.1 b u' c'' ⟨c₁, l.2.2, χ₂⟩ ⟨b', g, χb⟩) *
            if (⟨l.1, l.2.1, g⟩ : Σ e, T.V s a e × T.V e b' c'') = ⟨a', ψa, x''⟩ then 1 else 0 := by
      intro l
      simp only [G, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← T.F_mul_star s a b' c'' ⟨l.1, l.2.1, g⟩ ⟨a', ψa, x''⟩, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [Finset.sum_congr rfl fun l _ => key l, Fintype.sum_sigma,
      Finset.sum_eq_single a' (fun e _ he => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero
        fun g _ => by rw [if_neg fun h => he (congrArg Sigma.fst h), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), Fintype.sum_prod_type,
      Finset.sum_eq_single ψa (fun ψ _ hψ => Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero
        fun g _ => by simp [hψ]) (fun h => absurd (Finset.mem_univ _) h)]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_eq_single x'' (fun g _ hg => by simp [hg])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, mul_one, mul_comm]
  have hR : ∑ r : Σ f, T.V s f c'' × T.V a b' f, ∑ l : Σ e, T.V s a e × T.V e b c₁,
      star (T.F s a b' c'' ⟨a', ψa, x''⟩ r) * (star (T.F s a b c₁ l ⟨c, ψ₁, x⟩) * G l r) =
      ∑ r : Σ f, T.V s f c'' × T.V a b' f, ∑ j : T.V c u' r.1,
        star (T.F s a b' c'' ⟨a', ψa, x''⟩ r) *
          (T.F s c u' c'' ⟨c₁, ψ₁, χ₂⟩ ⟨r.1, r.2.1, j⟩ *
            T.F a b u' r.1 ⟨c, x, j⟩ ⟨b', r.2.2, χb⟩) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    calc ∑ l, star (T.F s a b c₁ l ⟨c, ψ₁, x⟩) * G l r
        = ∑ k : M, ∑ h : T.V s k c₁, ∑ i : T.V a b k, ∑ j : T.V k u' r.1,
            (if (⟨c, ψ₁, x⟩ : Σ f, T.V s f c₁ × T.V a b f) = ⟨k, h, i⟩ then 1 else 0) *
              (T.F s k u' c'' ⟨c₁, h, χ₂⟩ ⟨r.1, r.2.1, j⟩ *
                T.F a b u' r.1 ⟨k, i, j⟩ ⟨b', r.2.2, χb⟩) := by
          simp only [hG, Finset.mul_sum, ← T.star_F_mul, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [Finset.sum_eq_single c (fun k _ hk => Finset.sum_eq_zero fun h _ =>
              Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
                rw [if_neg fun e => hk (congrArg Sigma.fst e).symm, zero_mul])
              (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single ψ₁ (fun h _ hh => Finset.sum_eq_zero fun i _ =>
              Finset.sum_eq_zero fun j _ => by simp [Ne.symm hh])
              (fun h => absurd (Finset.mem_univ _) h),
            Finset.sum_eq_single x (fun i _ hi => Finset.sum_eq_zero fun j _ => by
              simp [Ne.symm hi]) (fun h => absurd (Finset.mem_univ _) h)]
          simp
  rw [← hL, hR, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ψ₂ _ => ?_
  refine ((Finset.sum_comm (s := Finset.univ (α := T.V a b' c₂))
    (t := Finset.univ (α := T.V c u' c₂))).trans ?_)
  exact Finset.sum_congr rfl fun χ₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring

/-- The pentagon, conjugated: two strands on the first leg, one slid in from the root and one
from the other leg, in the two orders. -/
theorem sum_star_F_mul_star_F {s u' a a₁ a'' b b'' c c' : M} (ψ₁ : T.V s a a₁)
    (χ₂ : T.V a₁ u' a'') (ψc : T.V s c c') (χ : T.V u' b'' b) (x : T.V a b c)
    (x'' : T.V a'' b'' c') :
    ∑ x₁ : T.V a₁ b c', star (T.F a₁ u' b'' c' ⟨a'', χ₂, x''⟩ ⟨b, x₁, χ⟩) *
        star (T.F s a b c' ⟨a₁, ψ₁, x₁⟩ ⟨c, ψc, x⟩) =
      ∑ r : Σ a₂, T.V s a₂ a'' × T.V a u' a₂, ∑ x₂ : T.V r.1 b'' c,
        star (T.F s a u' a'' ⟨a₁, ψ₁, χ₂⟩ r) *
          (star (T.F s r.1 b'' c' ⟨a'', r.2.1, x''⟩ ⟨c, ψc, x₂⟩) *
            star (T.F a u' b'' c ⟨r.1, r.2.2, x₂⟩ ⟨b, x, χ⟩)) := by
  have h := congrArg star (T.pentagon s a u' b'' c' a₁ a'' c b ψ₁ χ₂ x'' ψc x χ)
  simp only [star_sum, star_mul'] at h
  refine h.trans ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ =>
    Finset.sum_congr rfl fun x₂ _ => by ring

/-- Attaching the turn of a strand to a leg commutes with a strand that passes the leg on the
other side, up to the conjugate of the F-matrix of the leg. -/
theorem sum_turn_mul_F {t w b b₁ b₂ b'' : M} (ψ₁ : T.V t b b₁) (χ₂ : T.V b₁ w b'')
    (χ₁ : T.V b w b₂) (k : T.V (T.dual t) b'' b₂) :
    ∑ χ : T.V (T.dual t) b₁ b,
        T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b₁, χ, ψ₁⟩ *
          T.F (T.dual t) b₁ w b₂ ⟨b, χ, χ₁⟩ ⟨b'', k, χ₂⟩ =
      ∑ ψ₂ : T.V t b₂ b'', star (T.F t b w b'' ⟨b₁, ψ₁, χ₂⟩ ⟨b₂, ψ₂, χ₁⟩) *
        T.F (T.dual t) t b₂ b₂ ⟨T.one, T.cupRev t, T.unitR b₂⟩ ⟨b'', k, ψ₂⟩ := by
  classical
  -- the pentagon, with the strand `t` and its turn in front of `b w`
  let G : (Σ f, T.V t f b'' × T.V b w f) → ℂ := fun r =>
    ∑ g : T.V T.one r.1 b₂,
      T.F T.one b w b₂ ⟨b, T.unitR b, χ₁⟩ ⟨r.1, g, r.2.2⟩ *
        T.F (T.dual t) t r.1 b₂ ⟨T.one, T.cupRev t, g⟩ ⟨b'', k, r.2.1⟩
  have hG : ∀ r, G r = ∑ q : M, ∑ h : T.V (T.dual t) q b, ∑ i : T.V t b q, ∑ j : T.V q w b'',
      T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨q, h, i⟩ *
        T.F (T.dual t) q w b₂ ⟨b, h, χ₁⟩ ⟨b'', k, j⟩ *
          T.F t b w b'' ⟨q, i, j⟩ r := fun r =>
    T.pentagon (T.dual t) t b w b₂ T.one b b'' r.1 (T.cupRev t) (T.unitR b) χ₁ k r.2.1 r.2.2
  have hG' : ∀ r : Σ f, T.V t f b'' × T.V b w f, r.1 ≠ b₂ → G r = 0 := fun r hr => by
    have : IsEmpty (T.V T.one r.1 b₂) := ⟨fun g => hr (T.vacuum_left _ _ g)⟩
    exact Fintype.sum_empty _
  have hG'' : ∀ (ψ₂ : T.V t b₂ b'') (j : T.V b w b₂),
      G ⟨b₂, ψ₂, j⟩ = if j = χ₁ then
        T.F (T.dual t) t b₂ b₂ ⟨T.one, T.cupRev t, T.unitR b₂⟩ ⟨b'', k, ψ₂⟩ else 0 := fun ψ₂ j => by
    change ∑ g : T.V T.one b₂ b₂, _ = _
    rw [Fintype.sum_eq_single (T.unitR b₂) fun g hg => absurd (T.unitR_unique _ g) hg,
      T.F_vacuum_left, ite_mul, one_mul, zero_mul]
    exact if_congr eq_comm rfl rfl
  calc _ = ∑ r : Σ f, T.V t f b'' × T.V b w f,
        star (T.F t b w b'' ⟨b₁, ψ₁, χ₂⟩ r) * G r := by
        simp only [hG, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine ((Finset.sum_eq_single b₁ (fun q _ hq => ?_) (by simp)).trans ?_).symm
        · rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun h _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j _ => ?_
          have h0 := T.F_mul_star t b w b'' ⟨q, i, j⟩ ⟨b₁, ψ₁, χ₂⟩
          rw [if_neg fun e => hq (congrArg Sigma.fst e)] at h0
          rw [← mul_zero (T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨q, h, i⟩ *
              T.F (T.dual t) q w b₂ ⟨b, h, χ₁⟩ ⟨b'', k, j⟩), ← h0, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun i _ => ?_).trans (Fintype.sum_ite_eq' ψ₁ fun i =>
            T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b₁, h, i⟩ *
              T.F (T.dual t) b₁ w b₂ ⟨b, h, χ₁⟩ ⟨b'', k, χ₂⟩)
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun j _ => ?_).trans ((Fintype.sum_ite_eq' χ₂ fun j =>
            if i = ψ₁ then T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b₁, h, i⟩ *
              T.F (T.dual t) b₁ w b₂ ⟨b, h, χ₁⟩ ⟨b'', k, j⟩ else 0))
          have h0 := T.F_mul_star t b w b'' ⟨b₁, i, j⟩ ⟨b₁, ψ₁, χ₂⟩
          simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h0
          calc _ = T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b₁, h, i⟩ *
                T.F (T.dual t) b₁ w b₂ ⟨b, h, χ₁⟩ ⟨b'', k, j⟩ *
                ∑ r, T.F t b w b'' ⟨b₁, i, j⟩ r * star (T.F t b w b'' ⟨b₁, ψ₁, χ₂⟩ r) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun r _ => by ring
            _ = _ := by
                rw [h0]
                by_cases hi : i = ψ₁ <;> by_cases hj : j = χ₂ <;> simp [hi, hj]
    _ = _ := by
        rw [Fintype.sum_sigma, Fintype.sum_eq_single b₂ fun f hf => Finset.sum_eq_zero fun p _ => by
          rw [hG' ⟨f, p⟩ hf, mul_zero], Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ψ₂ _ => ?_
        simp only [hG'', mul_ite, mul_zero]
        exact Fintype.sum_ite_eq' χ₁ _

/-- The matrix with the entries `A x x'` from the states `x` with labels `a b c` to the states
`x'` with labels `a' b' c'`, and zero elsewhere. -/
noncomputable def block {a b c a' b' c' : M} (A : T.V a b c → T.V a' b' c' → ℂ) :
    Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  ∑ x : T.V a b c, ∑ x' : T.V a' b' c',
    Matrix.single (⟨a', b', c', x'⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩ (A x x')

/-- The product of two blocks whose middle labels agree. -/
theorem block_mul_block {a b c a' b' c' a'' b'' c'' : M} (A : T.V a' b' c' → T.V a'' b'' c'' → ℂ)
    (B : T.V a b c → T.V a' b' c' → ℂ) :
    block T A * block T B = block T fun x x'' => ∑ x', A x' x'' * B x x' := by
  simp only [block, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc ∑ x' : T.V a' b' c', ∑ y : T.V a' b' c', ∑ x'' : T.V a'' b'' c'', _
      = ∑ x' : T.V a' b' c', ∑ x'' : T.V a'' b'' c'',
          Matrix.single (⟨a'', b'', c'', x''⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
            (A x' x'' * B x x') := by
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.sum_eq_single x']
        · exact Finset.sum_congr rfl fun x'' _ => Matrix.single_mul_single_same _ _ _ _ _
        · intro y _ hne
          exact Finset.sum_eq_zero fun x'' _ =>
            Matrix.single_mul_single_of_ne _ _ _ _ (by simpa using hne) _
        · simp
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x'' _ => (map_sum (Matrix.singleAddMonoidHom (α := ℂ)
          (⟨a'', b'', c'', x''⟩ : Σ a b c, T.V a b c) (⟨a, b, c, x⟩ : Σ a b c, T.V a b c)) _ _).symm

/-- Two blocks with different middle labels multiply to zero. -/
theorem block_mul_block_of_ne {a b c a' b' c' p q r a'' b'' c'' : M}
    (h : ¬(p = a' ∧ q = b' ∧ r = c')) (A : T.V p q r → T.V a'' b'' c'' → ℂ)
    (B : T.V a b c → T.V a' b' c' → ℂ) : block T A * block T B = 0 := by
  simp only [block, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y _ =>
    Finset.sum_eq_zero fun y' _ => Matrix.single_mul_single_of_ne _ _ _ _ (fun e => h ?_) _
  exact ⟨congrArg (fun z : Σ a b c, T.V a b c => z.1) e,
    congrArg (fun z : Σ a b c, T.V a b c => z.2.1) e,
    congrArg (fun z : Σ a b c, T.V a b c => z.2.2.1) e⟩

/-- A linear combination of blocks with the same labels is a block. -/
theorem sum_smul_block {ι : Type*} [Fintype ι] {a b c a' b' c' : M} (k : ι → ℂ)
    (A : ι → T.V a b c → T.V a' b' c' → ℂ) :
    ∑ i, k i • block T (A i) = block T fun x x' => ∑ i, k i * A i x x' := by
  simp only [block, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  simp only [Matrix.smul_single, smul_eq_mul]
  exact (map_sum (Matrix.singleAddMonoidHom (α := ℂ)
    (⟨a', b', c', x'⟩ : Σ a b c, T.V a b c) (⟨a, b, c, x⟩ : Σ a b c, T.V a b c)) _ _).symm

/-- Two sums of blocks over their free labels multiply in the one term where the labels meet. -/
theorem sum_mul_sum_eq {R ι κ : Type*} [NonUnitalNonAssocSemiring R] [Fintype ι] [Fintype κ]
    (i₀ : ι) (k₀ : κ)
    (A : ι → R) (B : κ → R)
    (h : ∀ i k, ¬(i = i₀ ∧ k = k₀) → A i * B k = 0) :
    (∑ i, A i) * (∑ k, B k) = A i₀ * B k₀ := by
  rw [Finset.sum_mul, Finset.sum_eq_single i₀, Finset.mul_sum, Finset.sum_eq_single k₀]
  · exact fun k _ hk => h i₀ k fun e => hk e.2
  · simp
  · intro i _ hi
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun k _ => h i k fun e => hi e.1
  · simp

/-- **Exchange on the root.** A strand from the left followed by a strand from the right is the
combination of the two orders reversed, by the F-matrix of the root. -/
theorem moveR_mul_moveL (s t : M) {a a' b b' c c₁ c'' : M} (ψa : T.V s a a')
    (χb : T.V b (T.dual t) b') (ψ₁ : T.V s c c₁) (χ₂ : T.V c₁ (T.dual t) c'') :
    T.moveR t (some ⟨b, b', χb⟩) (some ⟨c₁, c'', χ₂⟩) *
        T.moveL s (some ⟨a, a', ψa⟩) (some ⟨c, c₁, ψ₁⟩) =
      ∑ r : Σ c₂, T.V s c₂ c'' × T.V c (T.dual t) c₂,
        T.F s c (T.dual t) c'' ⟨c₁, ψ₁, χ₂⟩ r •
          (T.moveL s (some ⟨a, a', ψa⟩) (some ⟨r.1, c'', r.2.1⟩) *
            T.moveR t (some ⟨b, b', χb⟩) (some ⟨c, r.1, r.2.2⟩)) := by
  change (∑ a₀, block T fun (x : T.V a₀ b c₁) (x' : T.V a₀ b' c'') => _) *
      (∑ b₀, block T fun (x : T.V a b₀ c) (x' : T.V a' b₀ c₁) => _) = _
  rw [sum_mul_sum_eq a' b _ _ fun i k h => block_mul_block_of_ne T
    (fun e => h ⟨e.1, e.2.1.symm⟩) _ _, block_mul_block]
  have h : ∀ r : Σ c₂, T.V s c₂ c'' × T.V c (T.dual t) c₂,
      T.moveL s (some ⟨a, a', ψa⟩) (some ⟨r.1, c'', r.2.1⟩) *
          T.moveR t (some ⟨b, b', χb⟩) (some ⟨c, r.1, r.2.2⟩) =
        block T fun (x : T.V a b c) (x'' : T.V a' b' c'') => ∑ x₂ : T.V a b' r.1,
          ((T.vertexWeight a b' r.1 / T.vertexWeight a' b' c'' : ℝ) *
              star (T.F s a b' c'' ⟨a', ψa, x''⟩ ⟨r.1, r.2.1, x₂⟩)) *
            ((T.vertexWeight a b c / T.vertexWeight a b' r.1 : ℝ) *
              T.F a b (T.dual t) r.1 ⟨c, x, r.2.2⟩ ⟨b', x₂, χb⟩) := fun r => by
    change (∑ b₀, block T fun (x : T.V a b₀ r.1) (x' : T.V a' b₀ c'') => _) *
        (∑ a₀, block T fun (x : T.V a₀ b c) (x' : T.V a₀ b' r.1) => _) = _
    rw [sum_mul_sum_eq b' a _ _ fun i k h => block_mul_block_of_ne T
      (fun e => h ⟨e.2.1, e.1.symm⟩) _ _, block_mul_block]
  rw [Finset.sum_congr rfl fun r _ => congrArg (_ • ·) (h r), sum_smul_block]
  refine congrArg (block T) (funext fun x => funext fun x'' => ?_)
  calc _ = ((T.vertexWeight a b c / T.vertexWeight a' b' c'' : ℝ) : ℂ) *
        ∑ x₁ : T.V a' b c₁, T.F a' b (T.dual t) c'' ⟨c₁, x₁, χ₂⟩ ⟨b', x'', χb⟩ *
          star (T.F s a b c₁ ⟨a', ψa, x₁⟩ ⟨c, ψ₁, x⟩) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [← weight_div_mul_div T a b c a' b c₁ a' b' c'', Complex.ofReal_mul]
        ring
    _ = _ := by
        rw [sum_F_mul_star_F, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [← weight_div_mul_div T a b c a b' r.1 a' b' c'', Complex.ofReal_mul]
        ring

/-- **Exchange on the first leg.** A strand from the left followed by a strand from the right is
the combination of the two orders reversed, by the conjugate of the F-matrix of the first leg. -/
theorem moveMid_mul_moveL (s t : M) {a a₁ a'' b b'' c c' : M} (ψ₁ : T.V s a a₁)
    (χ₂ : T.V a₁ (T.dual t) a'') (ψc : T.V s c c') (ψb : T.V t b b'') :
    T.moveMid t (some ⟨a₁, a'', χ₂⟩) (some ⟨b, b'', ψb⟩) *
        T.moveL s (some ⟨a, a₁, ψ₁⟩) (some ⟨c, c', ψc⟩) =
      ∑ r : Σ a₂, T.V s a₂ a'' × T.V a (T.dual t) a₂,
        star (T.F s a (T.dual t) a'' ⟨a₁, ψ₁, χ₂⟩ r) •
          (T.moveL s (some ⟨r.1, a'', r.2.1⟩) (some ⟨c, c', ψc⟩) *
            T.moveMid t (some ⟨a, r.1, r.2.2⟩) (some ⟨b, b'', ψb⟩)) := by
  change (∑ c₀, block T fun (x : T.V a₁ b c₀) (x' : T.V a'' b'' c₀) => _) *
      (∑ b₀, block T fun (x : T.V a b₀ c) (x' : T.V a₁ b₀ c') => _) = _
  rw [sum_mul_sum_eq c' b _ _ fun i k h => block_mul_block_of_ne T
    (fun e => h ⟨e.2.2, e.2.1.symm⟩) _ _, block_mul_block]
  have h : ∀ r : Σ a₂, T.V s a₂ a'' × T.V a (T.dual t) a₂,
      T.moveL s (some ⟨r.1, a'', r.2.1⟩) (some ⟨c, c', ψc⟩) *
          T.moveMid t (some ⟨a, r.1, r.2.2⟩) (some ⟨b, b'', ψb⟩) =
        block T fun (x : T.V a b c) (x'' : T.V a'' b'' c') => ∑ x₂ : T.V r.1 b'' c,
          ((T.vertexWeight r.1 b'' c / T.vertexWeight a'' b'' c' : ℝ) *
              star (T.F s r.1 b'' c' ⟨a'', r.2.1, x''⟩ ⟨c, ψc, x₂⟩)) *
            ((T.vertexWeight a b c / T.vertexWeight r.1 b'' c * Real.sqrt (T.qdim t) : ℝ) *
              ∑ χ : T.V (T.dual t) b'' b,
                T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b'', χ, ψb⟩ *
                  star (T.F a (T.dual t) b'' c ⟨r.1, r.2.2, x₂⟩ ⟨b, x, χ⟩)) := fun r => by
    change (∑ b₀, block T fun (x : T.V r.1 b₀ c) (x' : T.V a'' b₀ c') => _) *
        (∑ c₀, block T fun (x : T.V a b c₀) (x' : T.V r.1 b'' c₀) => _) = _
    rw [sum_mul_sum_eq b'' c _ _ fun i k h => block_mul_block_of_ne T
      (fun e => h ⟨e.2.1, e.2.2.symm⟩) _ _, block_mul_block]
  rw [Finset.sum_congr rfl fun r _ => congrArg (_ • ·) (h r), sum_smul_block]
  refine congrArg (block T) (funext fun x => funext fun x'' => ?_)
  calc _ = ((T.vertexWeight a b c / T.vertexWeight a'' b'' c' * Real.sqrt (T.qdim t) : ℝ) : ℂ) *
        ∑ χ : T.V (T.dual t) b'' b,
          T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b'', χ, ψb⟩ *
            ∑ x₁ : T.V a₁ b c', star (T.F a₁ (T.dual t) b'' c' ⟨a'', χ₂, x''⟩ ⟨b, x₁, χ⟩) *
              star (T.F s a b c' ⟨a₁, ψ₁, x₁⟩ ⟨c, ψc, x⟩) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun x₁ _ => ?_
        rw [← weight_div_mul_div T a b c a₁ b c' a'' b'' c']
        push_cast
        ring
    _ = _ := by
        simp only [sum_star_F_mul_star_F, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun χ _ => ?_
        rw [← weight_div_mul_div T a b c r.1 b'' c a'' b'' c']
        push_cast
        ring

/-- **Exchange on the second leg.** A strand from the left followed by a strand from the right is
the combination of the two orders reversed, by the conjugate of the F-matrix of the second leg. -/
theorem moveR_mul_moveMid (t u : M) {a a' b b₁ b'' c c' : M} (χa : T.V a (T.dual t) a')
    (ψ₁ : T.V t b b₁) (χ₂ : T.V b₁ (T.dual u) b'') (χc : T.V c (T.dual u) c') :
    T.moveR u (some ⟨b₁, b'', χ₂⟩) (some ⟨c, c', χc⟩) *
        T.moveMid t (some ⟨a, a', χa⟩) (some ⟨b, b₁, ψ₁⟩) =
      ∑ r : Σ b₂, T.V t b₂ b'' × T.V b (T.dual u) b₂,
        star (T.F t b (T.dual u) b'' ⟨b₁, ψ₁, χ₂⟩ r) •
          (T.moveMid t (some ⟨a, a', χa⟩) (some ⟨r.1, b'', r.2.1⟩) *
            T.moveR u (some ⟨b, r.1, r.2.2⟩) (some ⟨c, c', χc⟩)) := by
  change (∑ a₀, block T fun (x : T.V a₀ b₁ c) (x' : T.V a₀ b'' c') => _) *
      (∑ c₀, block T fun (x : T.V a b c₀) (x' : T.V a' b₁ c₀) => _) = _
  rw [sum_mul_sum_eq a' c _ _ fun i k h => block_mul_block_of_ne T
    (fun e => h ⟨e.1, e.2.2.symm⟩) _ _, block_mul_block]
  have h : ∀ r : Σ b₂, T.V t b₂ b'' × T.V b (T.dual u) b₂,
      T.moveMid t (some ⟨a, a', χa⟩) (some ⟨r.1, b'', r.2.1⟩) *
          T.moveR u (some ⟨b, r.1, r.2.2⟩) (some ⟨c, c', χc⟩) =
        block T fun (x : T.V a b c) (x'' : T.V a' b'' c') => ∑ x₂ : T.V a r.1 c',
          ((T.vertexWeight a r.1 c' / T.vertexWeight a' b'' c' * Real.sqrt (T.qdim t) : ℝ) *
              ∑ k : T.V (T.dual t) b'' r.1,
                T.F (T.dual t) t r.1 r.1 ⟨T.one, T.cupRev t, T.unitR r.1⟩ ⟨b'', k, r.2.1⟩ *
                  star (T.F a (T.dual t) b'' c' ⟨a', χa, x''⟩ ⟨r.1, x₂, k⟩)) *
            ((T.vertexWeight a b c / T.vertexWeight a r.1 c' : ℝ) *
              T.F a b (T.dual u) c' ⟨c, x, χc⟩ ⟨r.1, x₂, r.2.2⟩) := fun r => by
    change (∑ c₀, block T fun (x : T.V a r.1 c₀) (x' : T.V a' b'' c₀) => _) *
        (∑ a₀, block T fun (x : T.V a₀ b c) (x' : T.V a₀ r.1 c') => _) = _
    rw [sum_mul_sum_eq c' a _ _ fun i k h => block_mul_block_of_ne T
      (fun e => h ⟨e.2.2, e.1.symm⟩) _ _, block_mul_block]
  rw [Finset.sum_congr rfl fun r _ => congrArg (_ • ·) (h r), sum_smul_block]
  refine congrArg (block T) (funext fun x => funext fun x'' => ?_)
  calc _ = ((T.vertexWeight a b c / T.vertexWeight a' b'' c' * Real.sqrt (T.qdim t) : ℝ) : ℂ) *
        ∑ χ : T.V (T.dual t) b₁ b,
          T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b₁, χ, ψ₁⟩ *
            ∑ x₁ : T.V a' b₁ c, T.F a' b₁ (T.dual u) c' ⟨c, x₁, χc⟩ ⟨b'', x'', χ₂⟩ *
              star (T.F a (T.dual t) b₁ c ⟨a', χa, x₁⟩ ⟨b, x, χ⟩) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun x₁ _ => ?_
        rw [← weight_div_mul_div T a b c a' b₁ c a' b'' c']
        push_cast
        ring
    _ = ((T.vertexWeight a b c / T.vertexWeight a' b'' c' * Real.sqrt (T.qdim t) : ℝ) : ℂ) *
        ∑ b₂ : M, ∑ χ₁ : T.V b (T.dual u) b₂, ∑ k : T.V (T.dual t) b'' b₂,
          (∑ χ : T.V (T.dual t) b₁ b,
              T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b₁, χ, ψ₁⟩ *
                T.F (T.dual t) b₁ (T.dual u) b₂ ⟨b, χ, χ₁⟩ ⟨b'', k, χ₂⟩) *
            ∑ x₂ : T.V a b₂ c', T.F a b (T.dual u) c' ⟨c, x, χc⟩ ⟨b₂, x₂, χ₁⟩ *
              star (T.F a (T.dual t) b'' c' ⟨a', χa, x''⟩ ⟨b₂, x₂, k⟩) := by
        congr 1
        simp only [sum_F_mul_star_F, Finset.mul_sum, Finset.sum_mul, Fintype.sum_sigma,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        conv_lhs =>
          rw [Finset.sum_comm]
          enter [2, _]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ₁ _ => ?_
        conv_lhs =>
          enter [2, _]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x₂ _ =>
          Finset.sum_congr rfl fun χ _ => by ring
    _ = _ := by
        simp only [sum_turn_mul_F, Finset.mul_sum, Finset.sum_mul, Fintype.sum_sigma,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        conv_lhs =>
          enter [2, _]
          conv =>
            enter [2, _]
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ψ₂ _ => Finset.sum_congr rfl fun χ₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => Finset.sum_congr rfl fun k _ => ?_
        rw [← weight_div_mul_div T a b c a b₂ c' a' b'' c']
        push_cast
        ring

/-- A unitary change of variables, inverted. -/
theorem eq_sum_star_smul {A L R : Type*} [AddCommMonoid A] [Module ℂ A] [Fintype L] [Fintype R]
    [DecidableEq R] (G : L → R → ℂ)
    (hG : ∀ r r', ∑ l, star (G l r) * G l r' = if r = r' then 1 else 0) {f : L → A} {g : R → A}
    (h : ∀ l, f l = ∑ r, G l r • g r) (r : R) : g r = ∑ l, star (G l r) • f l := by
  simp only [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hG, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- **Exchange on the root,** the other way round. -/
theorem moveL_mul_moveR (s t : M) {a a' b b' c c'' : M} (ψa : T.V s a a')
    (χb : T.V b (T.dual t) b') (r : Σ c₂, T.V s c₂ c'' × T.V c (T.dual t) c₂) :
    T.moveL s (some ⟨a, a', ψa⟩) (some ⟨r.1, c'', r.2.1⟩) *
        T.moveR t (some ⟨b, b', χb⟩) (some ⟨c, r.1, r.2.2⟩) =
      ∑ l : Σ c₁, T.V s c c₁ × T.V c₁ (T.dual t) c'',
        star (T.F s c (T.dual t) c'' l r) •
          (T.moveR t (some ⟨b, b', χb⟩) (some ⟨l.1, c'', l.2.2⟩) *
            T.moveL s (some ⟨a, a', ψa⟩) (some ⟨c, l.1, l.2.1⟩)) :=
  eq_sum_star_smul (fun l r => T.F s c (T.dual t) c'' l r) (T.star_F_mul s c (T.dual t) c'')
    (g := fun r : Σ c₂, T.V s c₂ c'' × T.V c (T.dual t) c₂ =>
      T.moveL s (some ⟨a, a', ψa⟩) (some ⟨r.1, c'', r.2.1⟩) *
        T.moveR t (some ⟨b, b', χb⟩) (some ⟨c, r.1, r.2.2⟩))
    (fun l => moveR_mul_moveL T s t ψa χb l.2.1 l.2.2) r

/-- **Exchange on the first leg,** the other way round. -/
theorem moveL_mul_moveMid (s t : M) {a a'' b b'' c c' : M} (ψc : T.V s c c') (ψb : T.V t b b'')
    (r : Σ a₂, T.V s a₂ a'' × T.V a (T.dual t) a₂) :
    T.moveL s (some ⟨r.1, a'', r.2.1⟩) (some ⟨c, c', ψc⟩) *
        T.moveMid t (some ⟨a, r.1, r.2.2⟩) (some ⟨b, b'', ψb⟩) =
      ∑ l : Σ a₁, T.V s a a₁ × T.V a₁ (T.dual t) a'',
        T.F s a (T.dual t) a'' l r •
          (T.moveMid t (some ⟨l.1, a'', l.2.2⟩) (some ⟨b, b'', ψb⟩) *
            T.moveL s (some ⟨a, l.1, l.2.1⟩) (some ⟨c, c', ψc⟩)) := by
  refine (eq_sum_star_smul (fun l r => star (T.F s a (T.dual t) a'' l r)) (fun r r' => ?_)
    (g := fun r : Σ a₂, T.V s a₂ a'' × T.V a (T.dual t) a₂ =>
      T.moveL s (some ⟨r.1, a'', r.2.1⟩) (some ⟨c, c', ψc⟩) *
        T.moveMid t (some ⟨a, r.1, r.2.2⟩) (some ⟨b, b'', ψb⟩))
    (fun l => moveMid_mul_moveL T s t l.2.1 l.2.2 ψc ψb) r).trans ?_
  · simpa [mul_comm, eq_comm] using T.star_F_mul s a (T.dual t) a'' r' r
  · simp only [star_star]

/-- **Exchange on the second leg,** the other way round. -/
theorem moveMid_mul_moveR (t u : M) {a a' b b'' c c' : M} (χa : T.V a (T.dual t) a')
    (χc : T.V c (T.dual u) c') (r : Σ b₂, T.V t b₂ b'' × T.V b (T.dual u) b₂) :
    T.moveMid t (some ⟨a, a', χa⟩) (some ⟨r.1, b'', r.2.1⟩) *
        T.moveR u (some ⟨b, r.1, r.2.2⟩) (some ⟨c, c', χc⟩) =
      ∑ l : Σ b₁, T.V t b b₁ × T.V b₁ (T.dual u) b'',
        T.F t b (T.dual u) b'' l r •
          (T.moveR u (some ⟨l.1, b'', l.2.2⟩) (some ⟨c, c', χc⟩) *
            T.moveMid t (some ⟨a, a', χa⟩) (some ⟨b, l.1, l.2.1⟩)) := by
  refine (eq_sum_star_smul (fun l r => star (T.F t b (T.dual u) b'' l r)) (fun r r' => ?_)
    (g := fun r : Σ b₂, T.V t b₂ b'' × T.V b (T.dual u) b₂ =>
      T.moveMid t (some ⟨a, a', χa⟩) (some ⟨r.1, b'', r.2.1⟩) *
        T.moveR u (some ⟨b, r.1, r.2.2⟩) (some ⟨c, c', χc⟩))
    (fun l => moveR_mul_moveMid T t u χa l.2.1 l.2.2 χc) r).trans ?_
  · simpa [mul_comm, eq_comm] using T.star_F_mul t b (T.dual u) b'' r' r
  · simp only [star_star]

end LatticeConjectures.LevinWen
