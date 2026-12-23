import Canon.FusionTheory.LevinWen
import Canon.Lemmas.FusionTheory.Duality

/-!
# Two strings on one corner

Two strings with labels `s` and `t` that cross one corner of a vertex, `t` first, are the sum
over the channels `u` of `s` and `t` of one string with label `u`, in junctions changed by the
matrices `leftGauge` and `rightGauge` on the two edges, conjugated at the root. At the corner
between the two like legs
the string turns around and its channel is turned around by the unitary matrix `turnGauge`.

## Main definitions

* `LatticeConjectures.LevinWen.leftGauge`, `LatticeConjectures.LevinWen.rightGauge`: two
  junctions on one side of an edge against a channel of `s` and `t` and one junction.
* `LatticeConjectures.LevinWen.turnGauge`: a channel of two strings against one of the reversed
  strings.

## Main results

* `LatticeConjectures.LevinWen.moveL_mul_moveL`, `LatticeConjectures.LevinWen.moveR_mul_moveR`,
  `LatticeConjectures.LevinWen.moveMid_mul_moveMid`: two strings on one corner fuse.
* `LatticeConjectures.LevinWen.turnGauge_mul_conjTranspose`,
  `LatticeConjectures.LevinWen.conjTranspose_mul_turnGauge`: turning a channel around is unitary.
-/

open Matrix

namespace LatticeConjectures.LevinWen

open FusionTheory

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-! ### The coefficients -/

/-- The junctions `φ` of `s` and `ψ` of `t`, `t` first, on the left of an edge with label `a`,
against the channel `μ` and the junction `χ` of one string `u`: an F-symbol. -/
def leftGauge {s t u a a' a'' : M} (φ : T.V s a' a'') (ψ : T.V t a a') (μ : T.V s t u)
    (χ : T.V u a a'') : ℂ :=
  T.F s t a a'' ⟨u, μ, χ⟩ ⟨a', φ, ψ⟩

/-- The junctions `χ'` of `s` and `χ` of `t`, `t` first, on the right of an edge with label `a`,
against the reversed channel `ν` and the junction `g` of one string `u`: an F-symbol. -/
def rightTreeGauge {s t u a a' a'' : M} (χ' : T.V a' (T.dual s) a'') (χ : T.V a (T.dual t) a')
    (ν : T.V (T.dual t) (T.dual s) (T.dual u)) (g : T.V a (T.dual u) a'') : ℂ :=
  T.F a (T.dual t) (T.dual s) a'' ⟨a', χ, χ'⟩ ⟨T.dual u, g, ν⟩

/-- Two strings on the corner `moveL` in coordinates: the product of two F-symbols is a sum of
F-symbols of one string, by the pentagon and the orthonormality of the columns of the F-move. -/
theorem sum_F_mul_F_left {s t a a' a'' b c c' c'' : M} (φa : T.V s a' a'') (ψa : T.V t a a')
    (φc : T.V s c' c'') (ψc : T.V t c c') (x'' : T.V a'' b c'') (x : T.V a b c) :
    ∑ x' : T.V a' b c', T.F s a' b c'' ⟨a'', φa, x''⟩ ⟨c', φc, x'⟩ *
        T.F t a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩ =
      ∑ u, ∑ μ : T.V s t u, ∑ ga : T.V u a a'', ∑ gc : T.V u c c'',
        star (leftGauge T φa ψa μ ga) * leftGauge T φc ψc μ gc *
          T.F u a b c'' ⟨a'', ga, x''⟩ ⟨c, gc, x⟩ := by
  have h : ∀ L : (Σ u, T.V s t u × T.V u a a''),
      ∑ g : T.V L.1 c c'', star (T.F s t a a'' L ⟨a', φa, ψa⟩) *
          T.F s t c c'' ⟨L.1, L.2.1, g⟩ ⟨c', φc, ψc⟩ *
          T.F L.1 a b c'' ⟨a'', L.2.2, x''⟩ ⟨c, g, x⟩ =
        ∑ R : (Σ f, T.V s f a'' × T.V t a f), star (T.F s t a a'' L ⟨a', φa, ψa⟩) *
          T.F s t a a'' L R * ∑ j : T.V R.1 b c', T.F s R.1 b c'' ⟨a'', R.2.1, x''⟩ ⟨c', φc, j⟩ *
            T.F t a b c' ⟨R.1, R.2.2, j⟩ ⟨c, ψc, x⟩ := by
    rintro ⟨u, μ, χ⟩
    have hp := T.pentagon s t a b c'' u a'' c' c μ χ x'' φc ψc x
    rw [Finset.sum_congr rfl fun g _ =>
        (by ring : _ = star (T.F s t a a'' ⟨u, μ, χ⟩ ⟨a', φa, ψa⟩) *
          (T.F u a b c'' ⟨a'', χ, x''⟩ ⟨c, g, x⟩ * T.F s t c c'' ⟨u, μ, g⟩ ⟨c', φc, ψc⟩)),
      ← Finset.mul_sum, hp]
    simp only [Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  trans ∑ L : (Σ u, T.V s t u × T.V u a a''), ∑ g : T.V L.1 c c'',
    star (T.F s t a a'' L ⟨a', φa, ψa⟩) * T.F s t c c'' ⟨L.1, L.2.1, g⟩ ⟨c', φc, ψc⟩ *
      T.F L.1 a b c'' ⟨a'', L.2.2, x''⟩ ⟨c, g, x⟩
  · rw [Finset.sum_congr rfl fun L _ => h L, Finset.sum_comm]
    simp only [← Finset.sum_mul, T.star_F_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, leftGauge]

/-- Two strings on the corner `moveR` in coordinates, the mirror image of `sum_F_mul_F_left`. -/
theorem sum_F_mul_F_right {s t a b b' b'' c c' c'' : M} (φb : T.V b' (T.dual s) b'')
    (ψb : T.V b (T.dual t) b') (φc : T.V c' (T.dual s) c'') (ψc : T.V c (T.dual t) c')
    (x'' : T.V a b'' c'') (x : T.V a b c) :
    ∑ x' : T.V a b' c', T.F a b' (T.dual s) c'' ⟨c', x', φc⟩ ⟨b'', x'', φb⟩ *
        T.F a b (T.dual t) c' ⟨c, x, ψc⟩ ⟨b', x', ψb⟩ =
      ∑ u, ∑ ν : T.V (T.dual t) (T.dual s) (T.dual u), ∑ gb : T.V b (T.dual u) b'',
        ∑ gc : T.V c (T.dual u) c'',
          star (rightTreeGauge T φb ψb ν gb) * rightTreeGauge T φc ψc ν gc *
          T.F a b (T.dual u) c'' ⟨c, x, gc⟩ ⟨b'', x'', gb⟩ := by
  have h : ∀ R : (Σ v, T.V b v b'' × T.V (T.dual t) (T.dual s) v),
      ∑ g : T.V c R.1 c'', star (T.F b (T.dual t) (T.dual s) b'' ⟨b', ψb, φb⟩ R) *
          T.F c (T.dual t) (T.dual s) c'' ⟨c', ψc, φc⟩ ⟨R.1, g, R.2.2⟩ *
          T.F a b R.1 c'' ⟨c, x, g⟩ ⟨b'', x'', R.2.1⟩ =
        ∑ L : (Σ r, T.V b (T.dual t) r × T.V r (T.dual s) b''),
          T.F b (T.dual t) (T.dual s) b'' L R *
            star (T.F b (T.dual t) (T.dual s) b'' ⟨b', ψb, φb⟩ R) *
          ∑ i : T.V a L.1 c', T.F a b (T.dual t) c' ⟨c, x, ψc⟩ ⟨L.1, i, L.2.1⟩ *
            T.F a L.1 (T.dual s) c'' ⟨c', i, φc⟩ ⟨b'', x'', L.2.2⟩ := by
    rintro ⟨v, gb, ν⟩
    have hp := T.pentagon a b (T.dual t) (T.dual s) c'' c c' b'' v x ψc φc x'' gb ν
    rw [Finset.sum_congr rfl fun g _ =>
        (by ring : _ = star (T.F b (T.dual t) (T.dual s) b'' ⟨b', ψb, φb⟩ ⟨v, gb, ν⟩) *
          (T.F c (T.dual t) (T.dual s) c'' ⟨c', ψc, φc⟩ ⟨v, g, ν⟩ *
            T.F a b v c'' ⟨c, x, g⟩ ⟨b'', x'', gb⟩)),
      ← Finset.mul_sum, hp]
    simp only [Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hd : Function.Involutive T.dual := T.dual_dual
  trans ∑ R : (Σ v, T.V b v b'' × T.V (T.dual t) (T.dual s) v), ∑ g : T.V c R.1 c'',
    star (T.F b (T.dual t) (T.dual s) b'' ⟨b', ψb, φb⟩ R) *
      T.F c (T.dual t) (T.dual s) c'' ⟨c', ψc, φc⟩ ⟨R.1, g, R.2.2⟩ *
      T.F a b R.1 c'' ⟨c, x, g⟩ ⟨b'', x'', R.2.1⟩
  · rw [Finset.sum_congr rfl fun R _ => h R, Finset.sum_comm]
    simp only [← Finset.sum_mul, T.F_mul_star, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [Fintype.sum_sigma, ← Equiv.sum_comp (Function.Involutive.toPerm T.dual hd)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl

/-! ### The turn -/

/-- The bend of a channel at the turn: the rotation of `μ` round the pairs against the bend of
`ν` round the pair of `s`. -/
noncomputable def turnEntry (s t u v : M) (q : T.V v u T.one) :
    Matrix (T.V (T.dual t) (T.dual s) v) (T.V s t u) ℂ :=
  (T.bendRight (T.cupRev s) (T.dual t) v).map star * T.vacuumMove (T.cupRev t) q

/-- Turning the channel `μ` of `s` and `t` around into a channel of `dual t` and `dual s`, at the
scale at which it is unitary. -/
noncomputable def turnGauge (s t u : M) :
    Matrix (T.V (T.dual t) (T.dual s) (T.dual u)) (T.V s t u) ℂ :=
  ((Real.sqrt (T.qdim s * T.qdim t / T.qdim u) : ℝ) : ℂ) •
    turnEntry T s t u (T.dual u) (T.cupRev u)

/-- The scale of the turn squares to `d_s d_t / d_u`. -/
theorem sqrt_mul_sqrt_turn (s t u : M) :
    Real.sqrt (T.qdim s * T.qdim t / T.qdim u) * Real.sqrt (T.qdim s * T.qdim t / T.qdim u) *
      (T.qdim (T.dual u) / (T.qdim (T.dual t) * T.qdim (T.dual s))) = 1 := by
  have := T.qdim_pos s
  have := T.qdim_pos t
  have := T.qdim_pos u
  rw [Real.mul_self_sqrt (by positivity), T.qdim_dual, T.qdim_dual, T.qdim_dual]
  field_simp

/-- Turning a channel around is unitary, on the rows. -/
theorem turnGauge_mul_conjTranspose (s t u : M) :
    turnGauge T s t u * (turnGauge T s t u)ᴴ = 1 := by
  have h := congrArg (fun A => A.map star) (T.bendRight_mul_conjTranspose (T.cupRev s)
    (T.dual t) (T.dual u))
  rw [turnGauge, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, turnEntry,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (T.vacuumMove _ _),
    T.vacuumMove_mul_conjTranspose, Matrix.one_mul]
  have h' : (T.bendRight (T.cupRev s) (T.dual t) (T.dual u)).map star *
      ((T.bendRight (T.cupRev s) (T.dual t) (T.dual u)).map star)ᴴ =
      ((T.qdim (T.dual u) / (T.qdim (T.dual t) * T.qdim (T.dual s)) : ℝ) : ℂ) • 1 := by
    ext i j
    have h0 := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using h0
  rw [h', smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, sqrt_mul_sqrt_turn, Complex.ofReal_one, one_smul]

/-- Turning a channel around is unitary, on the columns. -/
theorem conjTranspose_mul_turnGauge (s t u : M) :
    (turnGauge T s t u)ᴴ * turnGauge T s t u = 1 := by
  have h := congrArg (fun A => A.map star) (T.conjTranspose_mul_bendRight (T.cupRev s)
    (T.dual t) (T.dual u))
  have h' : ((T.bendRight (T.cupRev s) (T.dual t) (T.dual u)).map star)ᴴ *
      (T.bendRight (T.cupRev s) (T.dual t) (T.dual u)).map star =
      ((T.qdim (T.dual u) / (T.qdim (T.dual t) * T.qdim (T.dual s)) : ℝ) : ℂ) • 1 := by
    ext i j
    have h0 := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using h0
  rw [turnGauge, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, turnEntry,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (T.vacuumMove _ _), h',
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, T.conjTranspose_mul_vacuumMove, smul_smul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    sqrt_mul_sqrt_turn, Complex.ofReal_one, one_smul]

/-- The turn of `s` followed by the inverse move to the channel `v` is a bend of `ν` and one
F-symbol: the pentagon at the trees with the pair of `s` in the middle. -/
theorem sum_cup_mul_star_F {s t v b b' b'' : M} (ν : T.V (T.dual t) (T.dual s) v)
    (j : T.V v b'' b) (χ₀ : T.V (T.dual t) b' b) (ψ' : T.V s b' b'') :
    ∑ χ' : T.V (T.dual s) b'' b',
        T.F (T.dual s) s b' b' ⟨T.one, T.cupRev s, T.unitR b'⟩ ⟨b'', χ', ψ'⟩ *
          star (T.F (T.dual t) (T.dual s) b'' b ⟨v, ν, j⟩ ⟨b', χ₀, χ'⟩) =
      ∑ n : T.V v s (T.dual t),
        star (T.bendRight (T.cupRev s) (T.dual t) v ν n) *
          T.F v s b' b ⟨T.dual t, n, χ₀⟩ ⟨b'', j, ψ'⟩ := by
  have h : ∀ C : (Σ f, T.V (T.dual t) f b × T.V (T.dual s) b'' f),
      ∑ L : (Σ p, T.V (T.dual t) (T.dual s) p × T.V p s (T.dual t)),
        star (T.F (T.dual t) (T.dual s) s (T.dual t) L
            ⟨T.one, T.unitL (T.dual t), T.cupRev s⟩) *
          ∑ g : T.V L.1 b'' b, T.F L.1 s b' b ⟨T.dual t, L.2.2, χ₀⟩ ⟨b'', g, ψ'⟩ *
            T.F (T.dual t) (T.dual s) b'' b ⟨L.1, L.2.1, g⟩ C =
      ∑ i : T.V T.one b' C.1,
        T.F (T.dual t) T.one b' b ⟨T.dual t, T.unitL (T.dual t), χ₀⟩ ⟨C.1, C.2.1, i⟩ *
          T.F (T.dual s) s b' C.1 ⟨T.one, T.cupRev s, i⟩ ⟨b'', C.2.2, ψ'⟩ := by
    rintro ⟨f, χ, χ'⟩
    calc _ = ∑ L : (Σ p, T.V (T.dual t) (T.dual s) p × T.V p s (T.dual t)),
          ∑ R : (Σ r, T.V (T.dual t) r (T.dual t) × T.V (T.dual s) s r),
            star (T.F (T.dual t) (T.dual s) s (T.dual t) L
                ⟨T.one, T.unitL (T.dual t), T.cupRev s⟩) *
              T.F (T.dual t) (T.dual s) s (T.dual t) L R *
              ∑ i : T.V R.1 b' f, T.F (T.dual t) R.1 b' b ⟨T.dual t, R.2.1, χ₀⟩ ⟨f, χ, i⟩ *
                T.F (T.dual s) s b' f ⟨R.1, R.2.2, i⟩ ⟨b'', χ', ψ'⟩ := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [T.pentagon (T.dual t) (T.dual s) s b' b L.1 (T.dual t) f b'' L.2.1 L.2.2 χ₀ χ χ' ψ']
          simp only [Finset.mul_sum, Fintype.sum_sigma, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [Finset.sum_comm]
          simp only [← Finset.sum_mul, T.star_F_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
  symm
  calc ∑ n : T.V v s (T.dual t), star (T.bendRight (T.cupRev s) (T.dual t) v ν n) *
        T.F v s b' b ⟨T.dual t, n, χ₀⟩ ⟨b'', j, ψ'⟩
      = ∑ L : (Σ p, T.V (T.dual t) (T.dual s) p × T.V p s (T.dual t)), ∑ g : T.V L.1 b'' b,
          star (T.F (T.dual t) (T.dual s) s (T.dual t) L
              ⟨T.one, T.unitL (T.dual t), T.cupRev s⟩) *
            T.F L.1 s b' b ⟨T.dual t, L.2.2, χ₀⟩ ⟨b'', g, ψ'⟩ *
            ∑ C, T.F (T.dual t) (T.dual s) b'' b ⟨L.1, L.2.1, g⟩ C *
              star (T.F (T.dual t) (T.dual s) b'' b ⟨v, ν, j⟩ C) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single v]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single ν]
          · refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_eq_single j]
            · rw [T.F_mul_star, if_pos rfl, bendRight, of_apply, mul_one]
            · intro g _ hg
              rw [T.F_mul_star, if_neg (by simpa using hg), mul_zero]
            · simp
          · intro ν' _ hν
            exact Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun g _ => by
              rw [T.F_mul_star, if_neg (by simp [hν]), mul_zero]
          · simp
        · intro p _ hp
          exact Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun g _ => by
            rw [T.F_mul_star, if_neg (by simp [hp]), mul_zero]
        · simp
    _ = ∑ C, star (T.F (T.dual t) (T.dual s) b'' b ⟨v, ν, j⟩ C) *
          ∑ L : (Σ p, T.V (T.dual t) (T.dual s) p × T.V p s (T.dual t)),
            star (T.F (T.dual t) (T.dual s) s (T.dual t) L
              ⟨T.one, T.unitL (T.dual t), T.cupRev s⟩) *
              ∑ g : T.V L.1 b'' b, T.F L.1 s b' b ⟨T.dual t, L.2.2, χ₀⟩ ⟨b'', g, ψ'⟩ *
                T.F (T.dual t) (T.dual s) b'' b ⟨L.1, L.2.1, g⟩ C := by
        simp only [Finset.mul_sum]
        refine Eq.trans ?_ Finset.sum_comm
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single b']
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single χ₀]
          · refine Finset.sum_congr rfl fun χ' _ => ?_
            rw [h ⟨b', χ₀, χ'⟩, Fintype.sum_eq_single (T.unitR b')
              fun i hi => absurd (T.unitR_unique b' i) hi, T.F_vacuum_middle, if_pos rfl, one_mul,
              mul_comm]
          · intro χ _ hχ
            refine Finset.sum_eq_zero fun χ' _ => ?_
            rw [h ⟨b', χ, χ'⟩, Fintype.sum_eq_single (T.unitR b')
              fun i hi => absurd (T.unitR_unique b' i) hi, T.F_vacuum_middle, if_neg (Ne.symm hχ),
              zero_mul, mul_zero]
          · simp
        · intro f _ hf
          refine Finset.sum_eq_zero fun C _ => ?_
          have : IsEmpty (T.V T.one b' f) := ⟨fun i => hf (T.vacuum_left b' f i).symm⟩
          rw [h ⟨f, C⟩, Fintype.sum_empty, mul_zero]
        · simp

/-- The turn of `t` followed by the inverse move to the channel `v` of the outer strings: the
pentagon at the trees with the vacuum as one of the inner labels. -/
theorem sum_cup_mul_F {s t u v b b' b'' : M} (q : T.V v u T.one) (n : T.V v s (T.dual t))
    (j : T.V v b'' b) (ψ' : T.V s b' b'') (ψ : T.V t b b') :
    ∑ χ₀ : T.V (T.dual t) b' b,
        T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b', χ₀, ψ⟩ *
          T.F v s b' b ⟨T.dual t, n, χ₀⟩ ⟨b'', j, ψ'⟩ =
      ∑ μ : T.V s t u, T.vacuumMove (T.cupRev t) q n μ *
        ∑ g : T.V u b b'', T.F v u b b ⟨T.one, q, T.unitR b⟩ ⟨b'', j, g⟩ *
          leftGauge T ψ' ψ μ g := by
  rw [T.pentagon v s t b b (T.dual t) T.one b'' b' n (T.cupRev t) (T.unitR b) j ψ' ψ,
    Fintype.sum_eq_single u]
  · have := T.subsingleton_V_one v u
    rw [Fintype.sum_subsingleton _ q]
    simp only [vacuumMove, of_apply, leftGauge, Finset.mul_sum, mul_assoc]
  · intro r hr
    have : IsEmpty (T.V v r T.one) := ⟨fun h => hr (T.eq_of_V_one h q)⟩
    exact Fintype.sum_empty _

/-- Two turns one inside the other are the turned channel followed by one turn. -/
theorem sum_cup_mul_cup {s t u b b' b'' : M} (ν : T.V (T.dual t) (T.dual s) (T.dual u))
    (j : T.V (T.dual u) b'' b) (ψ' : T.V s b' b'') (ψ : T.V t b b') :
    ∑ χ' : T.V (T.dual s) b'' b', ∑ χ : T.V (T.dual t) b' b,
        T.F (T.dual s) s b' b' ⟨T.one, T.cupRev s, T.unitR b'⟩ ⟨b'', χ', ψ'⟩ *
          (T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b', χ, ψ⟩ *
            star (T.F (T.dual t) (T.dual s) b'' b ⟨T.dual u, ν, j⟩ ⟨b', χ, χ'⟩)) =
      ∑ μ : T.V s t u, turnEntry T s t u (T.dual u) (T.cupRev u) ν μ *
        ∑ g : T.V u b b'', T.F (T.dual u) u b b ⟨T.one, T.cupRev u, T.unitR b⟩ ⟨b'', j, g⟩ *
          leftGauge T ψ' ψ μ g := by
  rw [Finset.sum_comm]
  calc _ = ∑ χ : T.V (T.dual t) b' b,
        T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b', χ, ψ⟩ *
          ∑ n : T.V (T.dual u) s (T.dual t),
            star (T.bendRight (T.cupRev s) (T.dual t) (T.dual u) ν n) *
              T.F (T.dual u) s b' b ⟨T.dual t, n, χ⟩ ⟨b'', j, ψ'⟩ := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [← sum_cup_mul_star_F, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = ∑ n : T.V (T.dual u) s (T.dual t),
          star (T.bendRight (T.cupRev s) (T.dual t) (T.dual u) ν n) *
            ∑ χ : T.V (T.dual t) b' b,
              T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b', χ, ψ⟩ *
                T.F (T.dual u) s b' b ⟨T.dual t, n, χ⟩ ⟨b'', j, ψ'⟩ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
        simp only [sum_cup_mul_F T (T.cupRev u), Finset.mul_sum, turnEntry, Matrix.mul_apply,
          map_apply, Finset.sum_mul, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm

/-- Two strings that slide between the legs of a vertex, in coordinates: the conjugate of the
pentagon. -/
theorem sum_star_F_mul_F_slide {s t a a' a'' b b' b'' c : M} (χa' : T.V a' (T.dual s) a'')
    (χa : T.V a (T.dual t) a') (χ' : T.V (T.dual s) b'' b') (χ : T.V (T.dual t) b' b)
    (x'' : T.V a'' b'' c) (x : T.V a b c) :
    ∑ x' : T.V a' b' c, star (T.F a' (T.dual s) b'' c ⟨a'', χa', x''⟩ ⟨b', x', χ'⟩) *
        star (T.F a (T.dual t) b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩) =
      ∑ u, ∑ ν : T.V (T.dual t) (T.dual s) (T.dual u), ∑ ga : T.V a (T.dual u) a'',
        ∑ j : T.V (T.dual u) b'' b, star (rightTreeGauge T χa' χa ν ga) *
          star (T.F (T.dual t) (T.dual s) b'' b ⟨T.dual u, ν, j⟩ ⟨b', χ, χ'⟩) *
          star (T.F a (T.dual u) b'' c ⟨a'', ga, x''⟩ ⟨b, x, j⟩) := by
  have h := congrArg star (T.pentagon a (T.dual t) (T.dual s) b'' c a' a'' b b' χa χa' x'' x χ χ')
  simp only [star_sum, star_mul'] at h
  refine h.trans ?_
  have hd : Function.Involutive T.dual := T.dual_dual
  rw [← Equiv.sum_comp (Function.Involutive.toPerm T.dual hd)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ga _ =>
    Finset.sum_congr rfl fun j _ => ?_
  simp only [rightTreeGauge, Function.Involutive.coe_toPerm]
  ring

/-- The junctions `χ'` of `s` and `χ` of `t`, `t` first, on the right of an edge with label `a`,
against the channel `μ` of `s` and `t` and the junction `g` of one string `u`: the channel is
turned around into one of the reversed strings, and that goes with the conjugate F-symbol. -/
noncomputable def rightGauge {s t u a a' a'' : M} (χ' : T.V a' (T.dual s) a'')
    (χ : T.V a (T.dual t) a') (μ : T.V s t u) (g : T.V a (T.dual u) a'') : ℂ :=
  ∑ ν, turnGauge T s t u ν μ * star (rightTreeGauge T χ' χ ν g)

/-- The square roots of the dimensions around a turn. -/
theorem sqrt_mul_sqrt (s t u : M) :
    Real.sqrt (T.qdim u) * Real.sqrt (T.qdim s * T.qdim t / T.qdim u) =
      Real.sqrt (T.qdim s) * Real.sqrt (T.qdim t) := by
  have := T.qdim_pos s
  have := T.qdim_pos t
  have := T.qdim_pos u
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp

/-- At the two ends of the corner `moveR` the turn of the channel cancels. -/
theorem sum_rightGauge_mul_star {s t u b b' b'' c c' c'' : M} (φb : T.V b' (T.dual s) b'')
    (ψb : T.V b (T.dual t) b') (φc : T.V c' (T.dual s) c'') (ψc : T.V c (T.dual t) c')
    (gb : T.V b (T.dual u) b'') (gc : T.V c (T.dual u) c'') :
    ∑ μ : T.V s t u, rightGauge T φb ψb μ gb * star (rightGauge T φc ψc μ gc) =
      ∑ ν : T.V (T.dual t) (T.dual s) (T.dual u),
        star (rightTreeGauge T φb ψb ν gb) * rightTreeGauge T φc ψc ν gc := by
  calc _ = ∑ ν, ∑ ν', star (rightTreeGauge T φb ψb ν gb) * rightTreeGauge T φc ψc ν' gc *
        (turnGauge T s t u * (turnGauge T s t u)ᴴ) ν ν' := by
        simp only [rightGauge, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul,
          Matrix.mul_apply, conjTranspose_apply]
        rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_comm.trans ?_
        exact Finset.sum_congr rfl fun ν' _ => Finset.sum_congr rfl fun μ _ => by ring
    _ = _ := by
        simp [turnGauge_mul_conjTranspose, Matrix.one_apply]

/-- The change of variables on the left of an edge is orthonormal. -/
theorem sum_leftGauge_mul_star {s t a a'' : M} (i i' : Σ u, T.V s t u × T.V u a a'') :
    ∑ j : (Σ a', T.V s a' a'' × T.V t a a'),
        leftGauge T j.2.1 j.2.2 i.2.1 i.2.2 * star (leftGauge T j.2.1 j.2.2 i'.2.1 i'.2.2) =
      if i = i' then 1 else 0 :=
  T.F_mul_star s t a a'' i i'

/-- The change of variables on the right of an edge is orthonormal. -/
theorem sum_rightGauge_mul_star_eq {s t a a'' : M}
    (i i' : Σ u, T.V s t u × T.V a (T.dual u) a'') :
    ∑ j : (Σ a', T.V a (T.dual t) a' × T.V a' (T.dual s) a''),
        rightGauge T j.2.2 j.2.1 i.2.1 i.2.2 * star (rightGauge T j.2.2 j.2.1 i'.2.1 i'.2.2) =
      if i = i' then 1 else 0 := by
  obtain ⟨u, μ, g⟩ := i
  obtain ⟨u', μ', g'⟩ := i'
  calc _ = ∑ ν : T.V (T.dual t) (T.dual s) (T.dual u),
        ∑ ν' : T.V (T.dual t) (T.dual s) (T.dual u'),
          turnGauge T s t u ν μ * star (turnGauge T s t u' ν' μ') *
            ∑ j, star (T.F a (T.dual t) (T.dual s) a'' j ⟨T.dual u, g, ν⟩) *
              T.F a (T.dual t) (T.dual s) a'' j ⟨T.dual u', g', ν'⟩ := by
        simp only [rightGauge, star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => enter [2, ν]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ν' _ =>
          Finset.sum_congr rfl fun j _ => by rw [rightTreeGauge, rightTreeGauge]; ring
    _ = _ := by
        simp only [T.star_F_mul]
        by_cases hu : u = u'
        · subst hu
          by_cases hg : g = g'
          · subst hg
            have h := congrFun (congrFun (conjTranspose_mul_turnGauge T s t u) μ') μ
            simp only [Matrix.mul_apply, conjTranspose_apply] at h
            simpa [Matrix.one_apply, mul_comm, eq_comm] using h
          · simp [hg]
        · have hd : T.dual u ≠ T.dual u' := fun h =>
            hu ((T.dual_dual u).symm.trans ((congrArg T.dual h).trans (T.dual_dual u')))
          simp [hu, hd]

/-! ### The matrices -/

/-- The sums over a channel and its junctions may be taken after the sums over a label and two
states. -/
private theorem sum_comm_channel {ι κ A : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid A]
    {α β γ : ι → Type*} [∀ u, Fintype (α u)] [∀ u, Fintype (β u)] [∀ u, Fintype (γ u)]
    {X Y : κ → Type*} [∀ b, Fintype (X b)] [∀ b, Fintype (Y b)]
    (f : ∀ u, α u → β u → γ u → ∀ b, X b → Y b → A) :
    ∑ u, ∑ i, ∑ g, ∑ h, ∑ b, ∑ x, ∑ y, f u i g h b x y =
      ∑ b, ∑ x, ∑ y, ∑ u, ∑ i, ∑ g, ∑ h, f u i g h b x y := by
  calc _ = ∑ k : (Σ u, α u × β u × γ u), ∑ l : (Σ b, X b × Y b),
        f k.1 k.2.1 k.2.2.1 k.2.2.2 l.1 l.2.1 l.2.2 := by
        simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
    _ = ∑ l : (Σ b, X b × Y b), ∑ k : (Σ u, α u × β u × γ u),
        f k.1 k.2.1 k.2.2.1 k.2.2.2 l.1 l.2.1 l.2.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_sigma, Fintype.sum_prod_type]

/-- A single entry of a sum is the sum of the single entries. -/
private theorem single_sum {m n ι : Type*} [DecidableEq m] [DecidableEq n] (S : Finset ι) (i : m)
    (j : n) (f : ι → ℂ) :
    Matrix.single i j (∑ k ∈ S, f k) = ∑ k ∈ S, Matrix.single i j (f k) :=
  map_sum (Matrix.singleAddMonoidHom i j) f S

/-- The weights of the outer states of two moves multiply to the weight of one move. -/
theorem weight_div_mul_div (a b c a' b' c' a'' b'' c'' : M) :
    T.vertexWeight a' b' c' / T.vertexWeight a'' b'' c'' *
        (T.vertexWeight a b c / T.vertexWeight a' b' c') =
      T.vertexWeight a b c / T.vertexWeight a'' b'' c'' := by
  have : T.vertexWeight a' b' c' ≠ 0 := by
    have := T.qdim_pos a'
    have := T.qdim_pos b'
    have := T.qdim_pos c'
    unfold vertexWeight
    positivity
  field_simp

/-- Two strings on the corner between the first leg and the root are the sum over their channels
of one string, with `leftGauge` on the first leg and its conjugate on the root. -/
theorem moveL_mul_moveL {s t a a' a'' c c' c'' : M} (φa : T.V s a' a'') (φc : T.V s c' c'')
    (ψa : T.V t a a') (ψc : T.V t c c') :
    T.moveL s (some ⟨a', a'', φa⟩) (some ⟨c', c'', φc⟩) *
        T.moveL t (some ⟨a, a', ψa⟩) (some ⟨c, c', ψc⟩) =
      ∑ u, ∑ μ : T.V s t u, ∑ ga : T.V u a a'', ∑ gc : T.V u c c'',
        (leftGauge T φa ψa μ ga * star (leftGauge T φc ψc μ gc)) •
          T.moveL u (some ⟨a, a'', ga⟩) (some ⟨c, c'', gc⟩) := by
  simp only [moveL, Finset.smul_sum, Matrix.smul_single, smul_eq_mul]
  rw [sum_comm_channel, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.sum_mul]
  calc _ = ∑ x₁ : T.V a' b c', ∑ x'' : T.V a'' b c'', ∑ x : T.V a b c,
        Matrix.single (⟨a'', b, c'', x''⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          (((T.vertexWeight a' b c' / T.vertexWeight a'' b c'' : ℝ) *
            star (T.F s a' b c'' ⟨a'', φa, x''⟩ ⟨c', φc, x₁⟩)) *
          ((T.vertexWeight a b c / T.vertexWeight a' b c' : ℝ) *
            star (T.F t a b c' ⟨a', ψa, x₁⟩ ⟨c, ψc, x⟩))) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Matrix.mul_sum, Finset.sum_eq_single b]
        · rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.mul_sum, Finset.sum_eq_single x₁, Matrix.single_mul_single_same]
          · exact fun y _ hy =>
              Matrix.single_mul_single_of_ne (h := fun h => hy (by simpa using h.symm)) ..
          · simp
        · intro b' _ hb
          rw [Matrix.mul_sum]
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [Matrix.mul_sum]
          exact Finset.sum_eq_zero fun y _ =>
            Matrix.single_mul_single_of_ne (h := fun h => hb (by cases h; rfl)) ..
        · simp
    _ = ∑ x : T.V a b c, ∑ x'' : T.V a'' b c'', ∑ x₁ : T.V a' b c',
        Matrix.single (⟨a'', b, c'', x''⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          ((T.vertexWeight a b c / T.vertexWeight a'' b c'' : ℝ) *
            star (T.F s a' b c'' ⟨a'', φa, x''⟩ ⟨c', φc, x₁⟩ *
              T.F t a b c' ⟨a', ψa, x₁⟩ ⟨c, ψc, x⟩)) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => ?_
        rw [← weight_div_mul_div T a b c a' b c' a'' b c'', Complex.ofReal_mul, star_mul']
        congr 1
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x'' _ => ?_
        simp only [← single_sum, ← Finset.mul_sum, ← star_sum, sum_F_mul_F_left]
        simp only [star_sum, star_mul', star_star, Finset.mul_sum, single_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => congrArg _ (by ring)

/-- Two strings on the corner between the second leg and the root are the sum over their
channels of one string, with `rightGauge` on the second leg and its conjugate on the root. -/
theorem moveR_mul_moveR {s t b b' b'' c c' c'' : M} (φb : T.V b' (T.dual s) b'')
    (φc : T.V c' (T.dual s) c'') (ψb : T.V b (T.dual t) b') (ψc : T.V c (T.dual t) c') :
    T.moveR s (some ⟨b', b'', φb⟩) (some ⟨c', c'', φc⟩) *
        T.moveR t (some ⟨b, b', ψb⟩) (some ⟨c, c', ψc⟩) =
      ∑ u, ∑ μ : T.V s t u, ∑ gb : T.V b (T.dual u) b'', ∑ gc : T.V c (T.dual u) c'',
        (rightGauge T φb ψb μ gb * star (rightGauge T φc ψc μ gc)) •
          T.moveR u (some ⟨b, b'', gb⟩) (some ⟨c, c'', gc⟩) := by
  simp only [moveR, Finset.smul_sum, Matrix.smul_single, smul_eq_mul]
  rw [sum_comm_channel, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.sum_mul]
  calc _ = ∑ x₁ : T.V a b' c', ∑ x'' : T.V a b'' c'', ∑ x : T.V a b c,
        Matrix.single (⟨a, b'', c'', x''⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          (((T.vertexWeight a b' c' / T.vertexWeight a b'' c'' : ℝ) *
            T.F a b' (T.dual s) c'' ⟨c', x₁, φc⟩ ⟨b'', x'', φb⟩) *
          ((T.vertexWeight a b c / T.vertexWeight a b' c' : ℝ) *
            T.F a b (T.dual t) c' ⟨c, x, ψc⟩ ⟨b', x₁, ψb⟩)) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Matrix.mul_sum, Finset.sum_eq_single a]
        · rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.mul_sum, Finset.sum_eq_single x₁, Matrix.single_mul_single_same]
          · exact fun y _ hy =>
              Matrix.single_mul_single_of_ne (h := fun h => hy (by simpa using h.symm)) ..
          · simp
        · intro a' _ ha
          rw [Matrix.mul_sum]
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [Matrix.mul_sum]
          exact Finset.sum_eq_zero fun y _ =>
            Matrix.single_mul_single_of_ne (h := fun h => ha (by cases h; rfl)) ..
        · simp
    _ = ∑ x : T.V a b c, ∑ x'' : T.V a b'' c'', ∑ x₁ : T.V a b' c',
        Matrix.single (⟨a, b'', c'', x''⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          ((T.vertexWeight a b c / T.vertexWeight a b'' c'' : ℝ) *
            (T.F a b' (T.dual s) c'' ⟨c', x₁, φc⟩ ⟨b'', x'', φb⟩ *
              T.F a b (T.dual t) c' ⟨c, x, ψc⟩ ⟨b', x₁, ψb⟩)) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => ?_
        rw [← weight_div_mul_div T a b c a b' c' a b'' c'', Complex.ofReal_mul]
        congr 1
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x'' _ => ?_
        simp only [← single_sum, ← Finset.mul_sum, sum_F_mul_F_right]
        refine congrArg _ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        conv_lhs => arg 2; rw [Finset.sum_comm]; enter [2, gb]; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]; enter [2, gb]; rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun gb _ => Finset.sum_congr rfl fun gc _ => ?_
        simp only [← mul_assoc, ← Finset.sum_mul]
        rw [sum_rightGauge_mul_star T φb ψb φc ψc gb gc]
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring

/-- Two strings on the corner `moveMid` in coordinates: the two slides between the legs are one
slide of the channel, and the two turns are one turn of it. -/
theorem sum_mid_mul_mid {s t a a' a'' b b' b'' c : M} (φa : T.V a' (T.dual s) a'')
    (φb : T.V s b' b'') (ψa : T.V a (T.dual t) a') (ψb : T.V t b b') (x'' : T.V a'' b'' c)
    (x : T.V a b c) :
    ∑ x₁ : T.V a' b' c, ((Real.sqrt (T.qdim s) : ℝ) : ℂ) * (∑ χ' : T.V (T.dual s) b'' b',
        T.F (T.dual s) s b' b' ⟨T.one, T.cupRev s, T.unitR b'⟩ ⟨b'', χ', φb⟩ *
          star (T.F a' (T.dual s) b'' c ⟨a'', φa, x''⟩ ⟨b', x₁, χ'⟩)) *
      (((Real.sqrt (T.qdim t) : ℝ) : ℂ) * ∑ χ : T.V (T.dual t) b' b,
        T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b', χ, ψb⟩ *
          star (T.F a (T.dual t) b' c ⟨a', ψa, x₁⟩ ⟨b, x, χ⟩)) =
      ∑ u, ∑ μ : T.V s t u, ∑ ga : T.V a (T.dual u) a'', ∑ gb : T.V u b b'',
        rightGauge T φa ψa μ ga * leftGauge T φb ψb μ gb *
          (((Real.sqrt (T.qdim u) : ℝ) : ℂ) * ∑ j : T.V (T.dual u) b'' b,
            T.F (T.dual u) u b b ⟨T.one, T.cupRev u, T.unitR b⟩ ⟨b'', j, gb⟩ *
              star (T.F a (T.dual u) b'' c ⟨a'', ga, x''⟩ ⟨b, x, j⟩)) := by
  calc _ = ((Real.sqrt (T.qdim s) * Real.sqrt (T.qdim t) : ℝ) : ℂ) *
        ∑ χ' : T.V (T.dual s) b'' b', ∑ χ : T.V (T.dual t) b' b,
          T.F (T.dual s) s b' b' ⟨T.one, T.cupRev s, T.unitR b'⟩ ⟨b'', χ', φb⟩ *
          T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b', χ, ψb⟩ *
          ∑ x₁ : T.V a' b' c, star (T.F a' (T.dual s) b'' c ⟨a'', φa, x''⟩ ⟨b', x₁, χ'⟩) *
            star (T.F a (T.dual t) b' c ⟨a', ψa, x₁⟩ ⟨b, x, χ⟩) := by
        simp only [Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ u, ∑ ν : T.V (T.dual t) (T.dual s) (T.dual u), ∑ ga : T.V a (T.dual u) a'',
        ∑ j : T.V (T.dual u) b'' b, ((Real.sqrt (T.qdim s) * Real.sqrt (T.qdim t) : ℝ) : ℂ) *
          (star (rightTreeGauge T φa ψa ν ga) *
            star (T.F a (T.dual u) b'' c ⟨a'', ga, x''⟩ ⟨b, x, j⟩)) *
          ∑ χ' : T.V (T.dual s) b'' b', ∑ χ : T.V (T.dual t) b' b,
            T.F (T.dual s) s b' b' ⟨T.one, T.cupRev s, T.unitR b'⟩ ⟨b'', χ', φb⟩ *
              (T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b', χ, ψb⟩ *
                star (T.F (T.dual t) (T.dual s) b'' b ⟨T.dual u, ν, j⟩ ⟨b', χ, χ'⟩)) := by
        simp only [sum_star_F_mul_F_slide, Finset.mul_sum]
        conv_lhs => enter [2, χ']; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        conv_lhs => enter [2, χ']; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        conv_lhs => enter [2, χ']; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ga _ => ?_
        conv_lhs => enter [2, χ']; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_congr rfl fun χ' _ =>
          Finset.sum_congr rfl fun χ _ => by ring
    _ = _ := by
        simp only [sum_cup_mul_cup]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [rightGauge, Finset.mul_sum, Finset.sum_mul]
        conv_rhs =>
          enter [2, μ, 2, ga, 2, gb]; rw [Finset.sum_comm]
        conv_lhs => enter [2, ν, 2, ga]; rw [Finset.sum_comm]
        conv_lhs => enter [2, ν]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ga _ => ?_
        conv_lhs => enter [2, ν]; rw [Finset.sum_comm]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun gb _ => ?_
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [turnGauge, Matrix.smul_apply, smul_eq_mul]
        rw [← sqrt_mul_sqrt T s t u]
        push_cast
        ring

/-- Two strings on the corner between the first and the second leg are the sum over their
channels of one string, with `rightGauge` on the first leg and `leftGauge` on the second. -/
theorem moveMid_mul_moveMid {s t a a' a'' b b' b'' : M} (φa : T.V a' (T.dual s) a'')
    (φb : T.V s b' b'') (ψa : T.V a (T.dual t) a') (ψb : T.V t b b') :
    T.moveMid s (some ⟨a', a'', φa⟩) (some ⟨b', b'', φb⟩) *
        T.moveMid t (some ⟨a, a', ψa⟩) (some ⟨b, b', ψb⟩) =
      ∑ u, ∑ μ : T.V s t u, ∑ ga : T.V a (T.dual u) a'', ∑ gb : T.V u b b'',
        (rightGauge T φa ψa μ ga * leftGauge T φb ψb μ gb) •
          T.moveMid u (some ⟨a, a'', ga⟩) (some ⟨b, b'', gb⟩) := by
  simp only [moveMid, Finset.smul_sum, Matrix.smul_single, smul_eq_mul]
  rw [sum_comm_channel, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.sum_mul]
  calc _ = ∑ x₁ : T.V a' b' c, ∑ x'' : T.V a'' b'' c, ∑ x : T.V a b c,
        Matrix.single (⟨a'', b'', c, x''⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          (((T.vertexWeight a' b' c / T.vertexWeight a'' b'' c * Real.sqrt (T.qdim s) : ℝ) *
            ∑ χ' : T.V (T.dual s) b'' b',
              T.F (T.dual s) s b' b' ⟨T.one, T.cupRev s, T.unitR b'⟩ ⟨b'', χ', φb⟩ *
                star (T.F a' (T.dual s) b'' c ⟨a'', φa, x''⟩ ⟨b', x₁, χ'⟩)) *
          ((T.vertexWeight a b c / T.vertexWeight a' b' c * Real.sqrt (T.qdim t) : ℝ) *
            ∑ χ : T.V (T.dual t) b' b,
              T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b', χ, ψb⟩ *
                star (T.F a (T.dual t) b' c ⟨a', ψa, x₁⟩ ⟨b, x, χ⟩))) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Matrix.mul_sum, Finset.sum_eq_single c]
        · rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Matrix.mul_sum, Finset.sum_eq_single x₁, Matrix.single_mul_single_same]
          · exact fun y _ hy =>
              Matrix.single_mul_single_of_ne (h := fun h => hy (by simpa using h.symm)) ..
          · simp
        · intro c' _ hc
          rw [Matrix.mul_sum]
          refine Finset.sum_eq_zero fun x _ => ?_
          rw [Matrix.mul_sum]
          exact Finset.sum_eq_zero fun y _ =>
            Matrix.single_mul_single_of_ne (h := fun h => hc (by cases h; rfl)) ..
        · simp
    _ = ∑ x : T.V a b c, ∑ x'' : T.V a'' b'' c, ∑ x₁ : T.V a' b' c,
        Matrix.single (⟨a'', b'', c, x''⟩ : Σ a b c, T.V a b c) ⟨a, b, c, x⟩
          ((T.vertexWeight a b c / T.vertexWeight a'' b'' c : ℝ) *
            ((((Real.sqrt (T.qdim s) : ℝ) : ℂ) * ∑ χ' : T.V (T.dual s) b'' b',
              T.F (T.dual s) s b' b' ⟨T.one, T.cupRev s, T.unitR b'⟩ ⟨b'', χ', φb⟩ *
                star (T.F a' (T.dual s) b'' c ⟨a'', φa, x''⟩ ⟨b', x₁, χ'⟩)) *
            (((Real.sqrt (T.qdim t) : ℝ) : ℂ) * ∑ χ : T.V (T.dual t) b' b,
              T.F (T.dual t) t b b ⟨T.one, T.cupRev t, T.unitR b⟩ ⟨b', χ, ψb⟩ *
                star (T.F a (T.dual t) b' c ⟨a', ψa, x₁⟩ ⟨b, x, χ⟩)))) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x'' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => ?_
        rw [← weight_div_mul_div T a b c a' b' c a'' b'' c]
        push_cast
        congr 1
        ring
    _ = _ := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x'' _ => ?_
        simp only [← single_sum, ← Finset.mul_sum, sum_mid_mul_mid]
        refine congrArg _ ?_
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by push_cast; ring

end LatticeConjectures.LevinWen
