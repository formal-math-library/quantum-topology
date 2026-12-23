/-
The vacuum and the antiparticles of a fusion theory with multiplicities.
-/
import Canon.FusionTheory.Basic
import Canon.Lemmas.Anyon.Pivotal
import Mathlib.Data.Matrix.Basic

/-!
# Vacuum lines and pairs

In a fusion theory, moving brackets next to a vacuum line is the identity (Kitaev's Lemma E.2):
one pentagon equation with a triangle in it, solved by the orthonormality of another F-move.
Pulling a zigzag straight inverts the bending of a leg up to the amplitude of the zigzag. Read at
a splitting of the vacuum, this says that a label makes pairs with its antiparticle only, and in
one way (Kitaev's Lemma E.3), and that the amplitudes of a label and of its antiparticle are
complex conjugates.

## Main results

* `FusionTheory.F_vacuum_left`, `F_vacuum_middle`, `F_vacuum_right`.
* `FusionTheory.map_star_bendRight_mul`, `FusionTheory.map_star_bendLeft_mul`: the zigzags.
* `FusionTheory.eq_dual_of_V_one`, `FusionTheory.subsingleton_V_one`, `FusionTheory.dual_dual`,
  `FusionTheory.qdim_dual`, `FusionTheory.F_zigzag_star`.
-/

open Matrix

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- Quantum dimensions are positive. -/
theorem qdim_pos (a : M) : 0 < T.qdim a :=
  inv_pos.mpr (norm_pos_iff.mpr (T.duality a))

/-- The unit vectors of the vacuum agree. -/
theorem unitR_one : T.unitR T.one = T.unitL T.one :=
  T.unitL_unique _ _

/-- Moving brackets with the vacuum in the middle is the identity. -/
theorem F_vacuum_middle (x w u : M) (ψ φ : T.V x w u) :
    T.F x T.one w u ⟨x, T.unitL x, ψ⟩ ⟨w, φ, T.unitR w⟩ = if ψ = φ then 1 else 0 := by
  classical
  by_cases h : ψ = φ
  · rw [if_pos h, ← h, T.triangle x w u ψ]
  rw [if_neg h]
  have hcol := T.star_F_mul x T.one w u ⟨w, φ, T.unitR w⟩ ⟨w, φ, T.unitR w⟩
  rw [if_pos rfl, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨x, T.unitL x, φ⟩), T.triangle,
    star_one, one_mul, add_eq_left] at hcol
  have h0 := congrArg Complex.re hcol
  simp only [Complex.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj, ← Complex.ofReal_sum,
    Complex.ofReal_re, Complex.zero_re] at h0
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    Complex.normSq_nonneg _).mp h0 _ (Finset.mem_erase.mpr ⟨by simpa using h, Finset.mem_univ _⟩))

/-- Moving brackets with the vacuum on the left is the identity. -/
theorem F_vacuum_left (a b u : M) (ψ ψ' : T.V a b u) :
    T.F T.one a b u ⟨a, T.unitR a, ψ⟩ ⟨u, T.unitR u, ψ'⟩ = if ψ = ψ' then 1 else 0 := by
  classical
  have hl : ∀ l : Σ q, T.V T.one a q × T.V q b u,
      T.F T.one a b u l ⟨u, T.unitR u, ψ'⟩ =
        ∑ j : T.V a b u, T.F T.one a b u l ⟨u, T.unitR u, j⟩ *
          T.F T.one a b u ⟨a, T.unitR a, j⟩ ⟨u, T.unitR u, ψ'⟩ := by
    rintro ⟨q, i, c⟩
    have h := T.pentagon T.one T.one a b u T.one q u u (T.unitL T.one) i c (T.unitR u) (T.unitR u) ψ'
    rw [Fintype.sum_eq_single (T.unitR u) fun g hg => absurd (T.unitR_unique u g) hg,
      T.triangle, mul_one] at h
    refine h.trans ?_
    rw [Fintype.sum_eq_single a, Fintype.sum_eq_single i]
    · rw [Fintype.sum_eq_single (T.unitR a) fun g hg => absurd (T.unitR_unique a g) hg]
      exact Finset.sum_congr rfl fun j _ => by rw [T.F_vacuum_middle, if_pos rfl, one_mul]
    · intro g hg
      rw [Fintype.sum_eq_single (T.unitR a) fun g hg => absurd (T.unitR_unique a g) hg]
      exact Finset.sum_eq_zero fun j _ => by
        rw [T.F_vacuum_middle, if_neg (Ne.symm hg), zero_mul, zero_mul]
    · intro r hr
      have : IsEmpty (T.V T.one a r) := ⟨fun g => hr (T.vacuum_left a r g).symm⟩
      simp
  have key := Finset.sum_congr rfl fun l (_ : l ∈ Finset.univ) =>
    congrArg (star (T.F T.one a b u l ⟨u, T.unitR u, ψ⟩) * ·) (hl l)
  simp only [Finset.mul_sum] at key
  rw [Finset.sum_comm] at key
  simp only [← mul_assoc, ← Finset.sum_mul, T.star_F_mul, ite_mul, one_mul, zero_mul] at key
  simpa using key.symm

/-- Moving brackets with the vacuum on the right is the identity. -/
theorem F_vacuum_right (a b u : M) (ψ ψ' : T.V a b u) :
    T.F a b T.one u ⟨u, ψ, T.unitL u⟩ ⟨b, ψ', T.unitL b⟩ = if ψ = ψ' then 1 else 0 := by
  classical
  have hr : ∀ r : Σ s, T.V a s u × T.V b T.one s,
      T.F a b T.one u ⟨u, ψ, T.unitL u⟩ r =
        ∑ h : T.V a b u, T.F a b T.one u ⟨u, ψ, T.unitL u⟩ ⟨b, h, T.unitL b⟩ *
          T.F a b T.one u ⟨u, h, T.unitL u⟩ r := by
    rintro ⟨s, a', b'⟩
    obtain rfl := T.vacuum_right b s b'
    obtain rfl := T.unitL_unique b b'
    have h := T.pentagon a b T.one T.one u u u b T.one ψ (T.unitL u) (T.unitL u) a' (T.unitL b)
      (T.unitR T.one)
    rw [Fintype.sum_eq_single (T.unitL u) fun g hg => absurd (T.unitL_unique u g) hg,
      T.triangle, one_mul] at h
    refine h.trans ?_
    rw [Fintype.sum_eq_single b]
    · refine Finset.sum_congr rfl fun g _ => ?_
      rw [Fintype.sum_eq_single (T.unitL b) fun i hi => absurd (T.unitL_unique b i) hi,
        Fintype.sum_eq_single (T.unitL b) fun i hi => absurd (T.unitL_unique b i) hi,
        T.triangle, mul_one]
    · intro r hr
      have : IsEmpty (T.V b T.one r) := ⟨fun g => hr (T.vacuum_right b r g).symm⟩
      simp
  have key := Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) =>
    congrArg (· * star (T.F a b T.one u ⟨u, ψ', T.unitL u⟩ r)) (hr r)
  simp only [Finset.sum_mul] at key
  rw [Finset.sum_comm] at key
  simp only [mul_assoc, ← Finset.mul_sum, T.F_mul_star, mul_ite, mul_one, mul_zero] at key
  simpa using key.symm

/-- Bending the right leg `b` of a splitting of `c` into `a b` round the pair `p`: the entries of
the F-symbols `F a b b' a` at the vacuum. -/
def bendRight {b b' : M} (p : T.V b b' T.one) (a c : M) :
    Matrix (T.V a b c) (T.V c b' a) ℂ :=
  of fun x y => T.F a b b' a ⟨c, x, y⟩ ⟨T.one, T.unitL a, p⟩

/-- Bending the left leg `a` of a splitting of `c` into `a b` round the pair `q`: the entries of
the F-symbols `F a' a b b` at the vacuum. -/
def bendLeft {a a' : M} (q : T.V a' a T.one) (b c : M) :
    Matrix (T.V a b c) (T.V a' c b) ℂ :=
  of fun x y => T.F a' a b b ⟨T.one, q, T.unitR b⟩ ⟨c, y, x⟩

/-- The zigzag on the right: bending `b` and bending it back. -/
theorem map_star_bendRight_mul {a b b' c : M} (p : T.V b b' T.one) (q : T.V b' b T.one) :
    (T.bendRight p a c).map star * T.bendRight q c a =
      T.F b b' b b ⟨T.one, p, T.unitR b⟩ ⟨T.one, T.unitL b, q⟩ • 1 := by
  classical
  ext φ ψ
  simp only [Matrix.mul_apply, map_apply, bendRight, of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  let W : (Σ e, T.V a b e × T.V e b' a) → ℂ := fun l =>
    star (T.F a b b' a l ⟨T.one, T.unitL a, p⟩)
  have key : ∑ l : (Σ e, T.V a b e × T.V e b' a), W l *
      (∑ r, ∑ h : T.V a r a, ∑ i : T.V b b' r, ∑ j : T.V r b b,
        T.F a b b' a l ⟨r, h, i⟩ * T.F a r b c ⟨a, h, ψ⟩ ⟨b, φ, j⟩ *
          T.F b b' b b ⟨r, i, j⟩ ⟨T.one, T.unitL b, q⟩) =
      if φ = ψ then T.F b b' b b ⟨T.one, p, T.unitR b⟩ ⟨T.one, T.unitL b, q⟩ else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := (Σ e, T.V a b e × T.V e b' a))]
    simp only [W, mul_assoc]
    simp only [← mul_assoc (star _) (T.F a b b' a _ _), ← Finset.sum_mul, T.star_F_mul]
    rw [Fintype.sum_eq_single T.one]
    · rw [Fintype.sum_eq_single (T.unitL a) (fun h hh => absurd (T.unitL_unique a h) hh),
        Fintype.sum_eq_single p,
        Fintype.sum_eq_single (T.unitR b) (fun j hj => absurd (T.unitR_unique b j) hj),
        if_pos rfl, one_mul, F_vacuum_middle]
      · by_cases hφ : φ = ψ
        · rw [if_pos hφ.symm, if_pos hφ, one_mul]
        · rw [if_neg (Ne.symm hφ), if_neg hφ, zero_mul]
      · intro i hi
        exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by simp [Ne.symm hi]), zero_mul]
    · intro r hr
      refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg (fun he => hr (congrArg Sigma.fst he).symm), zero_mul]
  rw [← key]
  have hl : ∀ l : (Σ e, T.V a b e × T.V e b' a),
      (∑ r, ∑ h : T.V a r a, ∑ i : T.V b b' r, ∑ j : T.V r b b,
        T.F a b b' a l ⟨r, h, i⟩ * T.F a r b c ⟨a, h, ψ⟩ ⟨b, φ, j⟩ *
          T.F b b' b b ⟨r, i, j⟩ ⟨T.one, T.unitL b, q⟩) =
      ∑ g : T.V l.1 T.one c, T.F l.1 b' b c ⟨a, l.2.2, ψ⟩ ⟨T.one, g, q⟩ *
        T.F a b T.one c ⟨l.1, l.2.1, g⟩ ⟨b, φ, T.unitL b⟩ := fun l =>
    (T.pentagon a b b' b c l.1 a b T.one l.2.1 l.2.2 ψ φ (T.unitL b) q).symm
  simp only [hl]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single c, Fintype.sum_prod_type, Finset.sum_comm]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single φ]
    · rw [Fintype.sum_eq_single (T.unitL c) (fun g hg => absurd (T.unitL_unique c g) hg),
        F_vacuum_right, if_pos rfl, mul_one]
    · intro x hx
      rw [Fintype.sum_eq_single (T.unitL c) (fun g hg => absurd (T.unitL_unique c g) hg),
        F_vacuum_right, if_neg hx, mul_zero, mul_zero]
  · intro e he
    have : IsEmpty (T.V e T.one c) := ⟨fun g => he (T.vacuum_right e c g)⟩
    refine Finset.sum_eq_zero fun w _ => ?_
    simp

/-- The zigzag on the left: bending `a` and bending it back. -/
theorem map_star_bendLeft_mul {a a' b c : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    (T.bendLeft q b c).map star * T.bendLeft p c b =
      T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩ • 1 := by
  classical
  ext ψ φ
  simp only [Matrix.mul_apply, map_apply, bendLeft, of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  let W : (Σ t, T.V a' t b × T.V a b t) → ℂ := fun l =>
    star (T.F a' a b b ⟨T.one, q, T.unitR b⟩ l)
  have key : ∑ l : (Σ t, T.V a' t b × T.V a b t), W l *
      (∑ r, ∑ h : T.V a r a, ∑ i : T.V a' a r, ∑ j : T.V r b b,
        T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨r, h, i⟩ * T.F a r b c ⟨a, h, ψ⟩ ⟨b, φ, j⟩ *
          T.F a' a b b ⟨r, i, j⟩ l) =
      if ψ = φ then T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩ else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := (Σ t, T.V a' t b × T.V a b t))]
    simp only [W, mul_comm (star _)]
    simp only [mul_assoc, ← Finset.mul_sum, T.F_mul_star]
    rw [Fintype.sum_eq_single T.one]
    · rw [Fintype.sum_eq_single (T.unitL a) (fun h hh => absurd (T.unitL_unique a h) hh),
        Fintype.sum_eq_single q,
        Fintype.sum_eq_single (T.unitR b) (fun j hj => absurd (T.unitR_unique b j) hj),
        if_pos rfl, mul_one, F_vacuum_middle]
      · by_cases hφ : ψ = φ
        · rw [if_pos hφ, if_pos hφ, mul_one]
        · rw [if_neg hφ, if_neg hφ, mul_zero]
      · intro i hi
        rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
        rw [if_neg (by simp [hi]), mul_zero]
    · intro r hr
      refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_eq_zero fun j _ => ?_, mul_zero]
      rw [if_neg (fun he => hr (congrArg Sigma.fst he)), mul_zero]
  rw [← key]
  have hl : ∀ l : (Σ t, T.V a' t b × T.V a b t),
      (∑ r, ∑ h : T.V a r a, ∑ i : T.V a' a r, ∑ j : T.V r b b,
        T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨r, h, i⟩ * T.F a r b c ⟨a, h, ψ⟩ ⟨b, φ, j⟩ *
          T.F a' a b b ⟨r, i, j⟩ l) =
      ∑ g : T.V T.one l.1 c, T.F T.one a b c ⟨a, T.unitR a, ψ⟩ ⟨l.1, g, l.2.2⟩ *
        T.F a a' l.1 c ⟨T.one, p, g⟩ ⟨b, φ, l.2.1⟩ := fun l =>
    (T.pentagon a a' a b c T.one a b l.1 p (T.unitR a) ψ φ l.2.1 l.2.2).symm
  simp only [hl]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single c, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_eq_single ψ]
    · rw [Fintype.sum_eq_single (T.unitR c) (fun g hg => absurd (T.unitR_unique c g) hg),
        F_vacuum_left, if_pos rfl, one_mul]
    · intro x hx
      rw [Fintype.sum_eq_single (T.unitR c) (fun g hg => absurd (T.unitR_unique c g) hg),
        F_vacuum_left, if_neg (Ne.symm hx), zero_mul, mul_zero]
  · intro e he
    have : IsEmpty (T.V T.one e c) := ⟨fun g => he (T.vacuum_left e c g)⟩
    refine Finset.sum_eq_zero fun w _ => ?_
    simp

/-- Kitaev's Lemma E.3: the vacuum splits into `a b` only if `b` is the dual of `a`, for
otherwise the zigzag of `a` would vanish. -/
theorem eq_dual_of_V_one {a b : M} (ψ : T.V a b T.one) : b = T.dual a := by
  by_contra hb
  have h := congrFun (congrFun
    (T.map_star_bendLeft_mul (b := b) (c := T.one) (T.cup a) (T.cupRev a)) ψ) ψ
  have : IsEmpty (T.V (T.dual a) T.one b) := ⟨fun y => hb (T.vacuum_right _ _ y).symm⟩
  rw [Matrix.mul_apply, Fintype.sum_empty, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h
  exact T.duality a h.symm

/-- Kitaev's Lemma E.3 in the other order. -/
theorem eq_dual_of_V_one_left {a b : M} (ψ : T.V b a T.one) : b = T.dual a := by
  have hd : T.dual (T.dual a) = a := (T.eq_dual_of_V_one (T.cupRev a)).symm
  have hb : T.dual (T.dual b) = b := (T.eq_dual_of_V_one (T.cupRev b)).symm
  rw [T.eq_dual_of_V_one ψ, hb]

/-- The antiparticle of the antiparticle is the label. -/
theorem dual_dual (a : M) : T.dual (T.dual a) = a :=
  (T.eq_dual_of_V_one (T.cupRev a)).symm

/-- The vacuum splits in at most one way into two given labels: a second way would make a bend
of rank one invert two vectors. -/
theorem subsingleton_V_one (a b : M) : Subsingleton (T.V a b T.one) := by
  refine ⟨fun ψ φ => ?_⟩
  obtain rfl := T.eq_dual_of_V_one ψ
  by_contra hne
  have h : ∀ ψ φ : T.V a (T.dual a) T.one,
      star (T.bendLeft (T.cupRev a) (T.dual a) T.one ψ (T.unitL (T.dual a))) *
          T.bendLeft (T.cup a) T.one (T.dual a) (T.unitL (T.dual a)) φ =
        if ψ = φ then T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩
          ⟨T.one, T.unitL a, T.cupRev a⟩ else 0 := fun ψ φ => by
    have h := congrFun (congrFun
      (T.map_star_bendLeft_mul (b := T.dual a) (c := T.one) (T.cup a) (T.cupRev a)) ψ) φ
    rw [Matrix.mul_apply, Fintype.sum_eq_single (T.unitL (T.dual a))
      fun y hy => absurd (T.unitL_unique _ y) hy] at h
    simpa [Matrix.one_apply] using h
  have hψ := h ψ ψ
  have hφ := h φ φ
  have hψφ := h ψ φ
  rw [if_pos rfl] at hψ hφ
  rw [if_neg hne] at hψφ
  rcases mul_eq_zero.mp hψφ with h0 | h0
  · exact T.duality a (by rw [← hψ, h0, zero_mul])
  · exact T.duality a (by rw [← hφ, h0, mul_zero])

/-- The label that creates a pair with `a` from the vacuum is unique. -/
theorem eq_of_V_one {a b b' : M} (p : T.V a b T.one) (p' : T.V a b' T.one) : b = b' :=
  (T.eq_dual_of_V_one p).trans (T.eq_dual_of_V_one p').symm

/-- The label that creates a pair with `b` on its left from the vacuum is unique. -/
theorem eq_of_V_one_left {a a' b : M} (p : T.V a b T.one) (p' : T.V a' b T.one) : a = a' :=
  (T.eq_dual_of_V_one_left p).trans (T.eq_dual_of_V_one_left p').symm

/-- The two zigzag amplitudes of a pair are complex conjugates of each other: the zigzag of `a`
read at the splitting `p` of the vacuum. -/
theorem zigzag_star {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    T.F a' a a' a' ⟨T.one, q, T.unitR a'⟩ ⟨T.one, T.unitL a', p⟩ =
      star (T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩) := by
  have h := congrFun (congrFun (T.map_star_bendLeft_mul (b := a') (c := T.one) p q) p) p
  rw [Matrix.mul_apply, Fintype.sum_eq_single (T.unitL a')
    fun y hy => absurd (T.unitL_unique _ y) hy] at h
  simp only [map_apply, bendLeft, of_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, T.unitR_one] at h
  rw [T.F_vacuum_right, if_pos rfl, mul_one] at h
  rw [← h, star_star]

/-- The amplitude of the antiparticle is the conjugate of the amplitude of the label. -/
theorem F_zigzag_star (a : M) :
    T.F (T.dual a) a (T.dual a) (T.dual a) ⟨T.one, T.cupRev a, T.unitR (T.dual a)⟩
        ⟨T.one, T.unitL (T.dual a), T.cup a⟩ =
      star (T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩) :=
  T.zigzag_star (T.cup a) (T.cupRev a)

/-- The amplitude of any zigzag of `a` has absolute value `1 / d_a`. -/
theorem norm_zigzag {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    ‖T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩‖ = (T.qdim a)⁻¹ := by
  obtain rfl := T.eq_dual_of_V_one p
  have := T.subsingleton_V_one a (T.dual a)
  have := T.subsingleton_V_one (T.dual a) a
  rw [Subsingleton.elim p (T.cup a), Subsingleton.elim q (T.cupRev a), qdim, inv_inv]

/-- The amplitude of a zigzag does not vanish. -/
theorem zigzag_ne_zero {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩ ≠ 0 := by
  refine norm_ne_zero_iff.mp ?_
  rw [norm_zigzag]
  exact (inv_pos.mpr (T.qdim_pos a)).ne'

/-- A label and its antiparticle have the same quantum dimension. -/
theorem qdim_dual (a : M) : T.qdim (T.dual a) = T.qdim a := by
  rw [← inv_inj, ← T.norm_zigzag (T.cupRev a) (T.cup a), F_zigzag_star, norm_star, T.norm_zigzag]

end FusionTheory
