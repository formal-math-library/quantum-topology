/-
The killing property of the Kirby colour of a braided fusion theory.
-/
import Canon.FusionTheory.Nondegenerate
import Canon.Lemmas.FusionTheory.Spin

/-!
# The killing property of the Kirby colour

For a braided fusion theory, the normalised Hopf link value
`χ_x(a) = d_x⁻¹ ∑_c N_xa^c d_c θ_c / (θ_x θ_a)` is, as a function of `a`, a character of the
fusion rules: the hexagon equations factor the monodromy of `x` round two particles, and a
partial trace of an F-move is the product of two quantum dimensions over that of the middle
particle. If the braiding is nondegenerate then only `x = 1` has the character `d`, hence
`∑_a d_a χ_x(a)` vanishes for every other `x`: the weighted sum of all loops kills every strand
that passes through it except the vacuum.

## Main results

* `LatticeConjectures.sum_qdim_mul_normSq_F`: the partial trace of an F-move.
* `LatticeConjectures.Modular.sum_qdim_mul_card_V_first`: `∑ s, d_s N_{s h}^g = d_h d_g`.
* `LatticeConjectures.hopfChar_mul`: the character property.
* `LatticeConjectures.sum_qdim_mul_hopfChar`: the killing property.
-/

open Matrix

namespace LatticeConjectures.Modular

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- `a` occurs in `c` and the dual of `b` as often as `c` occurs in `a b`. -/
theorem card_V_dual_right (a b c : M) :
    Fintype.card (T.V a b c) = Fintype.card (T.V c (T.dual b) a) := by
  set r : ℂ := ((T.qdim c / (T.qdim a * T.qdim b) : ℝ) : ℂ)
  have hr : r ≠ 0 := by
    have := T.qdim_pos a
    have := T.qdim_pos b
    have := T.qdim_pos c
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine Matrix.square_of_invertible (T.bendRight (T.cup b) a c)
    (r⁻¹ • (T.bendRight (T.cup b) a c).conjTranspose) ?_ ?_
  · rw [Matrix.mul_smul, T.bendRight_mul_conjTranspose, inv_smul_smul₀ hr]
  · rw [Matrix.smul_mul, T.conjTranspose_mul_bendRight, inv_smul_smul₀ hr]

/-- The sum rule `∑ s, d_s N_{s h}^g = d_h d_g`. -/
theorem sum_qdim_mul_card_V_first (h g : M) :
    ∑ s, T.qdim s * (Fintype.card (T.V s h g) : ℝ) = T.qdim h * T.qdim g := by
  rw [Finset.sum_congr rfl fun s _ => show T.qdim s * (Fintype.card (T.V s h g) : ℝ) =
      (Fintype.card (T.V g (T.dual h) s) : ℝ) * T.qdim s by rw [card_V_dual_right T s h g,
          mul_comm],
    T.sum_card_V_mul_qdim, T.qdim_dual, mul_comm]

end LatticeConjectures.Modular

namespace LatticeConjectures

variable {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A bend of the outer leg passes through an F-move: the pentagon equation of `a x b b̄`. -/
theorem sum_star_F_mul_bendRight {a x b p q u : M} (i : T.V a x p) (k : T.V a q u)
    (l : T.V x b q) (c : T.V u (T.dual b) p) :
    ∑ j, star (T.F a x b u ⟨p, i, j⟩ ⟨q, k, l⟩) * T.bendRight (T.cup b) p u j c =
      ∑ t, T.F a q (T.dual b) p ⟨u, k, c⟩ ⟨x, i, t⟩ * T.bendRight (T.cup b) x q l t := by
  classical
  let lhs : (Σ e, T.V a x e × T.V e b u) → ℂ := fun L => ∑ g : T.V L.1 T.one p,
    T.F L.1 b (T.dual b) p ⟨u, L.2.2, c⟩ ⟨T.one, g, T.cup b⟩ *
      T.F a x T.one p ⟨L.1, L.2.1, g⟩ ⟨x, i, T.unitL x⟩
  have h1 : ∑ L, star (T.F a x b u L ⟨q, k, l⟩) * lhs L =
      ∑ j, star (T.F a x b u ⟨p, i, j⟩ ⟨q, k, l⟩) * T.bendRight (T.cup b) p u j c := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single p, Fintype.sum_prod_type, Finset.sum_comm]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_eq_single i]
      · simp only [lhs]
        rw [Fintype.sum_eq_single (T.unitL p) fun g hg => absurd (T.unitL_unique p g) hg,
          T.F_vacuum_right, if_pos rfl, mul_one]
        rfl
      · intro i' hi
        simp only [lhs]
        rw [Fintype.sum_eq_single (T.unitL p) fun g hg => absurd (T.unitL_unique p g) hg,
          T.F_vacuum_right, if_neg hi, mul_zero, mul_zero]
    · intro e he
      have : IsEmpty (T.V e T.one p) := ⟨fun g => he (T.vacuum_right e p g)⟩
      simp [lhs]
  rw [← h1]
  have hpent : ∀ L : Σ e, T.V a x e × T.V e b u, lhs L =
      ∑ R : Σ r, T.V a r u × T.V x b r, T.F a x b u L R *
        ∑ t, T.F a R.1 (T.dual b) p ⟨u, R.2.1, c⟩ ⟨x, i, t⟩ *
          T.bendRight (T.cup b) x R.1 R.2.2 t := by
    intro L
    refine (T.pentagon a x b (T.dual b) p L.1 u x T.one L.2.1 L.2.2 c i (T.unitL x)
      (T.cup b)).trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
  simp only [hpent, Finset.mul_sum (s := (Finset.univ : Finset (Σ r, T.V a r u × T.V x b r)))]
  rw [Finset.sum_comm]
  simp only [← mul_assoc (star _), ← Finset.sum_mul, T.star_F_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- The square norm of a row vector after a matrix with orthogonal rows of equal norm. -/
theorem sum_mul_star_of_mul_conjTranspose_eq_smul {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix m n ℂ) (r : ℂ) (h : A * Aᴴ = r • 1) (v : m → ℂ) :
    ∑ c, (∑ j, v j * A j c) * star (∑ j, v j * A j c) = r * ∑ j, v j * star (v j) := by
  calc ∑ c, (∑ j, v j * A j c) * star (∑ j, v j * A j c)
      = (v ᵥ* A) ⬝ᵥ star (v ᵥ* A) := rfl
    _ = v ⬝ᵥ ((A * Aᴴ) *ᵥ star v) := by
      rw [star_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = _ := by rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]; rfl

/-- The partial trace of an F-move: summed over the total charge with weight its dimension, the
entries between the channel `p` of `a x` and the channel `q` of `x b` have the square sum
`d_p d_q / d_x` for each pair of basis vectors of the two channels. -/
theorem sum_qdim_mul_normSq_F (a x b p q : M) (i : T.V a x p) (l : T.V x b q) :
    ∑ u, ∑ j : T.V p b u, ∑ k : T.V a q u,
        (T.qdim u : ℂ) * (T.F a x b u ⟨p, i, j⟩ ⟨q, k, l⟩ *
          star (T.F a x b u ⟨p, i, j⟩ ⟨q, k, l⟩)) =
      ((T.qdim p * T.qdim q / T.qdim x : ℝ) : ℂ) := by
  classical
  set G : (Σ e, T.V a q e × T.V e (T.dual b) p) → ℂ := fun L =>
    ∑ t, T.F a q (T.dual b) p L ⟨x, i, t⟩ * T.bendRight (T.cup b) x q l t
  have hG : ∀ u, ∑ j : T.V p b u, ∑ k : T.V a q u,
      (T.qdim u : ℂ) * (T.F a x b u ⟨p, i, j⟩ ⟨q, k, l⟩ *
          star (T.F a x b u ⟨p, i, j⟩ ⟨q, k, l⟩)) =
      ((T.qdim p * T.qdim b : ℝ) : ℂ) *
        ∑ kc : T.V a q u × T.V u (T.dual b) p, G ⟨u, kc⟩ * star (G ⟨u, kc⟩) := by
    intro u
    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [G, ← sum_star_F_mul_bendRight i k l]
    rw [sum_mul_star_of_mul_conjTranspose_eq_smul _ _ (T.bendRight_mul_conjTranspose (T.cup b) p u),
      ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _
        (mul_pos (T.qdim_pos p) (T.qdim_pos b)).ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [star_star]; ring
  rw [Fintype.sum_congr _ _ hG, ← Finset.mul_sum]
  rw [← Fintype.sum_sigma (f := fun L => G L * star (G L))]
  have hO : ∑ L, G L * star (G L) = ∑ t, T.bendRight (T.cup b) x q l t *
      star (T.bendRight (T.cup b) x q l t) := by
    simp only [G, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm, Fintype.sum_eq_single t]
    · have h := T.star_F_mul a q (T.dual b) p ⟨x, i, t⟩ ⟨x, i, t⟩
      rw [if_pos rfl] at h
      refine Eq.trans (Finset.sum_congr rfl fun L _ => ?_)
        ((Finset.mul_sum _ _ _).symm.trans ((congrArg (_ * ·) h).trans (mul_one _)))
      ring
    · intro t' ht
      have h := T.star_F_mul a q (T.dual b) p ⟨x, i, t⟩ ⟨x, i, t'⟩
      rw [if_neg (by simpa using Ne.symm ht)] at h
      refine Eq.trans (Finset.sum_congr rfl fun L _ => ?_)
        ((Finset.mul_sum _ _ _).symm.trans ((congrArg (T.bendRight (T.cup b) x q l t' *
          star (T.bendRight (T.cup b) x q l t) * ·) h).trans (mul_zero _)))
      ring
  rw [hO]
  have h := congrFun (congrFun (T.bendRight_mul_conjTranspose (T.cup b) x q) l) l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at h
  rw [h, ← Complex.ofReal_mul]
  congr 1
  have := T.qdim_pos b
  field_simp

/-- The fusion multiplicities of a braided theory are symmetric. -/
theorem card_V_comm (B : T.Braiding) (a b c : M) :
    Fintype.card (T.V a b c) = Fintype.card (T.V b a c) :=
  Matrix.square_of_invertible (B.R a b c) (B.R a b c)ᴴ (B.R_mul_conjTranspose a b c)
    (B.conjTranspose_mul_R a b c)

/-- The scalar of the monodromy of `a` and `b` in the channel `c`. -/
noncomputable def monodromyPhase (B : T.Braiding) (a b c : M) : ℂ :=
  T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b)

/-- The value of the Hopf link of `x` and `a` over the dimension of `x`. -/
noncomputable def hopfChar (B : T.Braiding) (x a : M) : ℂ :=
  (T.qdim x : ℂ)⁻¹ *
    ∑ c, (Fintype.card (T.V x a c) : ℂ) * (T.qdim c : ℂ) * monodromyPhase B x a c

/-- The two hexagon equations of `x y z` at total charge `u`, traced against each other: the
monodromies of `x` with `y`, with `z` and with their product, weighted by squares of F-symbols. -/
theorem hexagon_trace (B : T.Braiding) (x y z u : M) :
    ∑ r, (Fintype.card (T.V x r u) : ℂ) * (Fintype.card (T.V y z r) : ℂ) *
        star (monodromyPhase B x r u) =
      ∑ p, ∑ q, star (monodromyPhase B x y p) * star (monodromyPhase B x z q) *
        ∑ j : T.V p z u, ∑ k : T.V y q u, ∑ i : T.V y x p, ∑ l : T.V x z q,
          T.F y x z u ⟨p, i, j⟩ ⟨q, k, l⟩ * star (T.F y x z u ⟨p, i, j⟩ ⟨q, k, l⟩) := by
  classical
  let E : Matrix (Σ r, T.V x r u × T.V y z r) (Σ q, T.V y q u × T.V z x q) ℂ :=
    Matrix.of fun R R' => ∑ g' : T.V R.1 x u,
      B.R x R.1 u R.2.1 g' * T.F y z x u ⟨R.1, R.2.2, g'⟩ R'
  let F₁ : Matrix (Σ p, T.V x y p × T.V p z u) (Σ r, T.V x r u × T.V y z r) ℂ :=
    Matrix.of (T.F x y z u)
  let d : (Σ r, T.V x r u × T.V y z r) → ℂ := fun R => star (monodromyPhase B x R.1 u)
  have hE : E * Eᴴ = 1 := by
    ext ⟨r, g, h⟩ ⟨r', g₁, h₁⟩
    simp only [E, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_sum,
      star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := (Σ q, T.V y q u × T.V z x q))]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun g' _ => Finset.sum_congr rfl fun g'' _ =>
      (show _ = B.R x r u g g' * star (B.R x r' u g₁ g'') *
          (if (⟨r, h, g'⟩ : Σ e, T.V y z e × T.V e x u) = ⟨r', h₁, g''⟩ then 1 else 0) by
        rw [← T.F_mul_star y z x u, Finset.mul_sum]
        exact Finset.sum_congr rfl fun R _ => by ring)).trans ?_
    by_cases hr : r = r'
    · subst hr
      have hu := congrFun (congrFun (B.R_mul_conjTranspose x r u) g) g₁
      rw [Matrix.mul_apply] at hu
      by_cases hh : h = h₁
      · subst hh
        simpa [Matrix.one_apply] using hu
      · simp [hh]
    · simp [hr]
  have hF : F₁ᴴ * F₁ = 1 := by
    ext R R'
    simpa [F₁, Matrix.mul_apply, Matrix.one_apply] using T.star_F_mul x y z u R R'
  have htr : ((F₁ * Matrix.diagonal d * E) * (F₁ * E)ᴴ).trace = ∑ R, d R := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc E, hE, Matrix.one_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, hF, Matrix.one_mul, Matrix.trace_diagonal]
  have hd : ∑ r, (Fintype.card (T.V x r u) : ℂ) * (Fintype.card (T.V y z r) : ℂ) *
      star (monodromyPhase B x r u) = ∑ R, d R := by
    simp [d, Fintype.sum_sigma, Fintype.card_prod]
  rw [hd, ← htr, Matrix.trace, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply (M := F₁ * Matrix.diagonal d * E),
    Matrix.conjTranspose_apply, Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  let A := B.R x y p
  let C := B.R x z q
  let G : T.V p z u → T.V y q u → Matrix (T.V y x p) (T.V x z q) ℂ := fun j k =>
    Matrix.of fun i l => T.F y x z u ⟨p, i, j⟩ ⟨q, k, l⟩
  have hX : ∀ (i : T.V x y p) (j : T.V p z u) (k : T.V y q u) (l : T.V z x q),
      (F₁ * E) ⟨p, i, j⟩ ⟨q, k, l⟩ = (A * G j k * C) i l ∧
        (F₁ * Matrix.diagonal d * E) ⟨p, i, j⟩ ⟨q, k, l⟩ =
          star (monodromyPhase B x y p) * star (monodromyPhase B x z q) *
            (A * G j k * C) i l := by
    intro i j k l
    have h1 := B.hexagon x y z u p q i j k l
    have h2 := B.hexagon_clockwise x y z u p q i j k l
    simp only [B.conjTranspose_R, Matrix.smul_apply, smul_eq_mul] at h2
    have hG : (A * G j k * C) i l = ∑ i' : T.V y x p, ∑ m : T.V x z q,
        B.R x y p i i' * T.F y x z u ⟨p, i', j⟩ ⟨q, k, m⟩ * B.R x z q m l := by
      simp only [A, C, G, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_comm
    refine ⟨?_, ?_⟩
    · rw [hG, h1]
      simp only [E, F₁, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_sigma, Fintype.sum_prod_type,
        Finset.mul_sum, mul_assoc]
    · rw [hG, Finset.mul_sum]
      refine Eq.trans ?_ (h2.symm.trans ?_)
      · simp only [E, F₁, d, Matrix.mul_apply (M := _ * Matrix.diagonal _), Matrix.mul_diagonal,
          Matrix.of_apply, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum,
          monodromyPhase, mul_comm (T.topologicalSpin B x), ← mul_assoc]
      · refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [monodromyPhase, mul_comm (T.topologicalSpin B x)]
        ring
  have hjk : ∀ j k, ∑ i, ∑ l, (A * G j k * C) i l * star ((A * G j k * C) i l) =
      ∑ i, ∑ l, G j k i l * star (G j k i l) := by
    intro j k
    have hf : ∀ {m n : Type} [Fintype m] [Fintype n] (W : Matrix m n ℂ),
        ∑ i, ∑ l, W i l * star (W i l) = (W * Wᴴ).trace := fun W => by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [hf, hf, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (A * G j k) C, B.R_mul_conjTranspose, Matrix.mul_one,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      B.conjTranspose_mul_R, Matrix.one_mul]
  simp only [Fintype.sum_prod_type, hX, mul_assoc (star (monodromyPhase B x y p) * _),
    ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact hjk j k

/-- The monodromy round two particles is the product of the monodromies round each. -/
theorem hopfChar_mul (B : T.Braiding) (x y z : M) :
    hopfChar B x y * hopfChar B x z =
      ∑ r, (Fintype.card (T.V y z r) : ℂ) * hopfChar B x r := by
  classical
  have h : ∑ r, (Fintype.card (T.V y z r) : ℂ) * ∑ u, (Fintype.card (T.V x r u) : ℂ) *
      (T.qdim u : ℂ) * star (monodromyPhase B x r u) =
      ((T.qdim x : ℂ))⁻¹ * ((∑ p, (Fintype.card (T.V x y p) : ℂ) * (T.qdim p : ℂ) *
          star (monodromyPhase B x y p)) *
        ∑ q, (Fintype.card (T.V x z q) : ℂ) * (T.qdim q : ℂ) *
          star (monodromyPhase B x z q)) := by
    calc ∑ r, (Fintype.card (T.V y z r) : ℂ) * ∑ u, (Fintype.card (T.V x r u) : ℂ) *
        (T.qdim u : ℂ) * star (monodromyPhase B x r u)
        = ∑ u, (T.qdim u : ℂ) * ∑ r, (Fintype.card (T.V x r u) : ℂ) *
            (Fintype.card (T.V y z r) : ℂ) * star (monodromyPhase B x r u) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ p, ∑ q, star (monodromyPhase B x y p) * star (monodromyPhase B x z q) *
            ∑ i : T.V y x p, ∑ l : T.V x z q, ∑ u, ∑ j : T.V p z u, ∑ k : T.V y q u,
              (T.qdim u : ℂ) * (T.F y x z u ⟨p, i, j⟩ ⟨q, k, l⟩ *
                star (T.F y x z u ⟨p, i, j⟩ ⟨q, k, l⟩)) := by
          simp only [hexagon_trace B x y z, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          refine ((Finset.sum_congr rfl fun u _ => (Finset.sum_congr rfl fun j _ =>
            Finset.sum_comm).trans Finset.sum_comm).trans Finset.sum_comm).trans ?_
          refine Finset.sum_congr rfl fun i _ => ?_
          refine ((Finset.sum_congr rfl fun u _ => (Finset.sum_congr rfl fun j _ =>
            Finset.sum_comm).trans Finset.sum_comm).trans Finset.sum_comm).trans ?_
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun u _ => ?_
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by
          simp only [sum_qdim_mul_normSq_F, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [card_V_comm B y x p]
          push_cast
          ring
  have h' := congrArg star h
  simp only [star_sum, star_mul', star_star, star_natCast, star_inv₀] at h'
  simp only [Complex.star_def, Complex.conj_ofReal] at h'
  simp only [hopfChar]
  rw [mul_mul_mul_comm, mul_assoc, ← h', Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The vacuum has the character of the quantum dimensions. -/
theorem hopfChar_one (B : T.Braiding) (a : M) : hopfChar B T.one a = T.qdim a := by
  classical
  obtain ⟨B', hR, -⟩ := B.exists_reversed
  have h1 := B'.R_vacuum_right a
  rw [hR, Matrix.conjTranspose_apply] at h1
  have hm : monodromyPhase B T.one a a = 1 := by
    have h := congrFun (congrFun (B.R_mul_R T.one a a) (T.unitR a)) (T.unitR a)
    rw [Matrix.mul_apply, Fintype.sum_eq_single (T.unitL a)
        fun g hg => absurd (T.unitL_unique a g) hg, B.R_vacuum_right,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_one] at h
    rw [monodromyPhase, ← h]
    simpa using congrArg star h1
  rw [hopfChar, Fintype.sum_eq_single a]
  · rw [hm, mul_one]
    have h1 : Fintype.card (T.V T.one a a) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨T.unitR a, T.unitR_unique a⟩
    have hd : T.qdim T.one = 1 := by
      have h := T.sum_card_V_mul_qdim T.one a
      rw [Fintype.sum_eq_single a, h1, Nat.cast_one, one_mul] at h
      · exact mul_right_cancel₀ (T.qdim_pos a).ne' (h.symm.trans (one_mul _).symm)
      · intro c hc
        have : IsEmpty (T.V T.one a c) := ⟨fun g => hc (T.vacuum_left a c g).symm⟩
        simp
    rw [h1, hd]
    simp
  · intro c hc
    have : IsEmpty (T.V T.one a c) := ⟨fun g => hc (T.vacuum_left a c g).symm⟩
    simp

/-- Under a nondegenerate braiding only the vacuum has the character of the dimensions. -/
theorem exists_hopfChar_ne (B : T.Braiding) (hB : B.IsNondegenerate) {x : M} (hx : x ≠ T.one) :
    ∃ a, hopfChar B x a ≠ T.qdim a := by
  classical
  obtain ⟨a, c, hac⟩ := hB x hx
  refine ⟨a, fun h => hac ?_⟩
  have hn : ∀ c, ‖monodromyPhase B x a c‖ = 1 := fun c => by
    simp [monodromyPhase, B.norm_topologicalSpin]
  have hx0 : (T.qdim x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos x).ne'
  rw [hopfChar, inv_mul_eq_iff_eq_mul₀ hx0, ← Complex.ofReal_mul, ← T.sum_card_V_mul_qdim] at h
  have hre := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.ofReal_re, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul] at hre
  have h0 : ∀ c, (Fintype.card (T.V x a c) : ℝ) * T.qdim c *
      (1 - (monodromyPhase B x a c).re) = 0 := by
    intro c
    refine (Finset.sum_eq_zero_iff_of_nonneg (f := fun c => (Fintype.card (T.V x a c) : ℝ) *
      T.qdim c * (1 - (monodromyPhase B x a c).re)) (fun d _ => ?_)).mp ?_ c (Finset.mem_univ c)
    · have := Complex.re_le_norm (monodromyPhase B x a d)
      rw [hn d] at this
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (T.qdim_pos d).le) (by linarith)
    · simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hre, sub_self]
  rw [B.R_mul_R]
  cases isEmpty_or_nonempty (T.V x a c) with
  | inl h' => exact Subsingleton.elim _ _
  | inr h' =>
    have hc := (mul_eq_zero.mp (h0 c)).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (T.qdim_pos c).ne')
    have hone : monodromyPhase B x a c = 1 := by
      have hre1 : (monodromyPhase B x a c).re = 1 := by linarith
      have hs := Complex.sq_norm (monodromyPhase B x a c)
      rw [hn, Complex.normSq_apply, hre1] at hs
      refine Complex.ext hre1 ?_
      have : (monodromyPhase B x a c).im * (monodromyPhase B x a c).im = 0 := by linarith
      simpa using this
    rw [show T.topologicalSpin B c / (T.topologicalSpin B x * T.topologicalSpin B a) = 1 from hone,
      one_smul]

/-- The killing property: the sum of all loops weighted by their dimensions, linked with a
strand, is zero unless the strand carries the vacuum. -/
theorem sum_qdim_mul_hopfChar (B : T.Braiding) (hB : B.IsNondegenerate) (x : M) :
    ∑ a, (T.qdim a : ℂ) * hopfChar B x a =
      if x = T.one then ((∑ a, T.qdim a * T.qdim a : ℝ) : ℂ) else 0 := by
  split_ifs with hx
  · subst hx
    push_cast
    simp only [hopfChar_one]
  · obtain ⟨b, hb⟩ := exists_hopfChar_ne B hB hx
    have h : (∑ a, (T.qdim a : ℂ) * hopfChar B x a) * hopfChar B x b =
        (∑ a, (T.qdim a : ℂ) * hopfChar B x a) * T.qdim b := by
      simp only [Finset.sum_mul, mul_assoc, hopfChar_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hs : ∑ a, (T.qdim a : ℂ) * (Fintype.card (T.V a b r) : ℂ) = T.qdim b * T.qdim r := by
        exact_mod_cast Modular.sum_qdim_mul_card_V_first T b r
      simp only [← mul_assoc, ← Finset.sum_mul, hs]
      ring
    exact (mul_eq_zero.mp (by linear_combination h :
      (∑ a, (T.qdim a : ℂ) * hopfChar B x a) * (hopfChar B x b - T.qdim b) = 0)).resolve_right
        (sub_ne_zero.mpr hb)

end LatticeConjectures
