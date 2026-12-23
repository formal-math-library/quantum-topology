/-
The topological spin of a braided fusion theory with multiplicities: general properties.
-/
import Canon.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.Duality

/-!
# Properties of the topological spin, with fusion multiplicities

For a braided fusion theory with topological spins `θ_a = d_a⁻¹ ∑_c d_c Tr R^{aa}_c`, where a
space of splittings may have any finite dimension:

* `θ_a` times the exchange of `a` with its antiparticle on the vacuum channel is the phase `κ_a`
  of the amplitude of `a` (Kitaev's (214));
* `|θ_a| = 1` and the antiparticle has the same spin (213);
* moving one particle around another is characterised by the spins: on the splittings of `c`
  into `a b` the double exchange is the scalar `θ_c / (θ_a θ_b)` (216).

The first identity is the hexagon equation of `a, a, ā` with total charge `a`, solved by the
orthonormality of the columns of an F-move and the unitarity of bending. For the last one, the
hexagon equations with total charge the vacuum express the double exchange by exchanges on the
vacuum channel and the three rotations of the vertex, which compose to a quotient of phases by
the pivotal identity. The statements on clockwise exchanges are those of the reversed braiding.
-/

open Matrix

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}

namespace Braiding

variable (B : T.Braiding)

/-- The clockwise exchanges form a braiding, with the conjugate spins. -/
theorem exists_reversed :
    ∃ B' : T.Braiding, (∀ a b c, B'.R a b c = (B.R b a c)ᴴ) ∧
      ∀ a, T.topologicalSpin B' a = star (T.topologicalSpin B a) :=
  ⟨{ R := fun a b c => (B.R b a c)ᴴ
     R_mul_conjTranspose := fun a b c => by
       rw [Matrix.conjTranspose_conjTranspose]
       exact B.conjTranspose_mul_R b a c
     conjTranspose_mul_R := fun a b c => by
       rw [Matrix.conjTranspose_conjTranspose]
       exact B.R_mul_conjTranspose b a c
     hexagon := B.hexagon_clockwise
     hexagon_clockwise := by
       simp only [Matrix.conjTranspose_conjTranspose]
       exact B.hexagon },
    fun _ _ _ => rfl, fun a => by
      simp [topologicalSpin, Matrix.trace_conjTranspose]⟩

/-- The exchange on a vacuum channel is a number of absolute value one. -/
theorem norm_R_one {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    ‖B.R a a' T.one p q‖ = 1 := by
  have := T.subsingleton_V_one a' a
  have h := congrFun (congrFun (B.R_mul_conjTranspose a a' T.one) p) p
  rw [Matrix.mul_apply, Fintype.sum_subsingleton _ q, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, Complex.star_def, Complex.mul_conj'] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (by exact_mod_cast h)

/-- The exchange of a label with the vacuum on its right is trivial (Kitaev's (210)). -/
theorem R_vacuum_right (a : M) : B.R a T.one a (T.unitL a) (T.unitR a) = 1 := by
  have hL := T.unitL_unique a
  have hR := T.unitR_unique a
  have h := B.hexagon a T.one T.one a a a (T.unitL a) (T.unitL a) (T.unitR a) (T.unitR a)
  rw [Fintype.sum_eq_single (T.unitR a) (fun x hx => absurd (hR x) hx),
    Fintype.sum_eq_single (T.unitL a) (fun x hx => absurd (hL x) hx),
    Fintype.sum_eq_single T.one] at h
  · rw [Fintype.sum_eq_single (T.unitL a) (fun x hx => absurd (hL x) hx),
      Fintype.sum_eq_single (T.unitL T.one) (fun x hx => absurd (T.unitL_unique _ x) hx),
      Fintype.sum_eq_single (T.unitR a) (fun x hx => absurd (hR x) hx),
      T.F_vacuum_left a T.one a, if_pos rfl, mul_one,
      show T.F a T.one T.one a ⟨a, T.unitL a, T.unitL a⟩ ⟨T.one, T.unitL a, T.unitL T.one⟩ = 1 by
        rw [← unitR_one]; exact T.triangle a T.one a (T.unitL a),
      T.triangle T.one a a (T.unitR a), one_mul, mul_one] at h
    refine mul_left_cancel₀ (b := B.R a T.one a (T.unitL a) (T.unitR a)) ?_
      (h.trans (mul_one _).symm)
    intro h0
    have hu := congrFun (congrFun (B.R_mul_conjTranspose a T.one a) (T.unitL a)) (T.unitL a)
    rw [Matrix.mul_apply, Fintype.sum_eq_single (T.unitR a) (fun x hx => absurd (hR x) hx), h0,
      zero_mul, Matrix.one_apply_eq] at hu
    exact zero_ne_one hu
  · intro r hr
    have : IsEmpty (T.V T.one T.one r) := ⟨fun v => hr (T.vacuum_left T.one r v).symm⟩
    simp

/-- Kitaev's (214) with multiplicities: the topological spin of a label, times its exchange with
its antiparticle on the vacuum channel, is the phase of its amplitude. -/
theorem topologicalSpin_mul_R {a a' : M} (p : T.V a a' T.one) (q : T.V a' a T.one) :
    T.topologicalSpin B a * B.R a a' T.one p q =
      (T.qdim a : ℂ) * T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩ := by
  classical
  have := T.subsingleton_V_one a a'
  let f : (Σ r, T.V a r a × T.V a a' r) → ℂ := fun t => ∑ g' : T.V t.1 a a,
    B.R a t.1 a t.2.1 g' * T.F a a' a a ⟨t.1, t.2.2, g'⟩ ⟨T.one, T.unitL a, q⟩
  have hex : ∀ l : Σ c, T.V a a c × T.V c a' a,
      ∑ t, T.F a a a' a l t * f t =
        B.R a a' T.one p q * (B.R a a l.1 * T.bendRight p a l.1) l.2.1 l.2.2 := by
    rintro ⟨c, i, j⟩
    have h := B.hexagon a a a' a c T.one i j (T.unitL a) q
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun i' _ => ?_))
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h' _ => ?_
      simp only [f, Finset.mul_sum, mul_assoc]
    · rw [Fintype.sum_subsingleton _ p]
      exact mul_comm _ _
  have key : ∑ l, star (T.F a a a' a l ⟨T.one, T.unitL a, p⟩) * (∑ t, T.F a a a' a l t * f t) =
      f ⟨T.one, T.unitL a, p⟩ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, T.star_F_mul, ite_mul, one_mul, zero_mul]
    simp
  have hf : f ⟨T.one, T.unitL a, p⟩ =
      T.F a a' a a ⟨T.one, p, T.unitR a⟩ ⟨T.one, T.unitL a, q⟩ :=
    (Fintype.sum_eq_single (T.unitR a) fun x hx => absurd (T.unitR_unique a x) hx).trans
      (by rw [B.R_vacuum_right, one_mul])
  have hd : (T.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos a).ne'
  have hsum : ∀ c, ∑ ij : T.V a a c × T.V c a' a,
      star (T.F a a a' a ⟨c, ij⟩ ⟨T.one, T.unitL a, p⟩) *
        (B.R a a' T.one p q * (B.R a a c * T.bendRight p a c) ij.1 ij.2) =
      B.R a a' T.one p q * (((T.qdim c / (T.qdim a * T.qdim a) : ℝ) : ℂ) * (B.R a a c).trace) := by
    intro c
    have h : (B.R a a c * T.bendRight p a c * (T.bendRight p a c)ᴴ).trace =
        ((T.qdim c / (T.qdim a * T.qdim a) : ℝ) : ℂ) * (B.R a a c).trace := by
      rw [Matrix.mul_assoc, T.bendRight_mul_conjTranspose, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul]
    rw [← h, Matrix.trace, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, bendRight, Matrix.of_apply]
    ring
  simp only [hex] at key
  rw [Fintype.sum_sigma] at key
  simp only [hsum] at key
  rw [← hf, ← key, topologicalSpin, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  field_simp

/-- The topological spin of a label has absolute value one (Kitaev's (213)). -/
theorem norm_topologicalSpin (a : M) : ‖T.topologicalSpin B a‖ = 1 := by
  have h := congrArg norm (B.topologicalSpin_mul_R (T.cup a) (T.cupRev a))
  rw [norm_mul, B.norm_R_one, mul_one, norm_mul, T.norm_zigzag, Complex.norm_real,
    Real.norm_of_nonneg (T.qdim_pos a).le, mul_inv_cancel₀ (T.qdim_pos a).ne'] at h
  exact h

/-- The topological spin of a label does not vanish. -/
theorem topologicalSpin_ne_zero (a : M) : T.topologicalSpin B a ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [B.norm_topologicalSpin]; exact one_ne_zero)

/-- The complex conjugate of a topological spin is its inverse. -/
theorem star_topologicalSpin_mul (a : M) :
    star (T.topologicalSpin B a) * T.topologicalSpin B a = 1 :=
  Anyon.star_mul_self_of_norm_eq_one (B.norm_topologicalSpin a)

/-- A label and its antiparticle have the same topological spin (Kitaev's (213)). -/
theorem topologicalSpin_dual (a : M) :
    T.topologicalSpin B (T.dual a) = T.topologicalSpin B a := by
  obtain ⟨B', hR, hθ⟩ := B.exists_reversed
  have h1 := congrArg star (B'.topologicalSpin_mul_R (T.cup a) (T.cupRev a))
  rw [hθ, hR, Matrix.conjTranspose_apply, star_mul', star_star, star_star, star_mul',
    ← F_zigzag_star, Complex.star_def, Complex.conj_ofReal] at h1
  have h2 := B.topologicalSpin_mul_R (T.cupRev a) (T.cup a)
  rw [qdim_dual] at h2
  exact mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [B.norm_R_one]; exact one_ne_zero))
    (h2.trans h1.symm)

/-- The hexagon equation with total charge the vacuum: exchanges on the three channels and
rotations of a vertex. -/
theorem R_mul_vacuumMove_mul_R {x y z p q r : M} (pp : T.V p z T.one) (pq : T.V y q T.one)
    (pr : T.V x r T.one) (pr' : T.V r x T.one) :
    B.R x y p * T.vacuumMove (y := x) pp pq * B.R x z q =
      B.R x r T.one pr pr' • (T.vacuumMove (y := y) pp pr * T.vacuumMove (y := z) pr' pq) := by
  ext i l
  have h := B.hexagon x y z T.one p q i pp pq l
  have := T.subsingleton_V_one x r
  have := T.subsingleton_V_one r x
  rw [Fintype.sum_eq_single r, Fintype.sum_subsingleton _ pr] at h
  · simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vacuumMove, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine h.trans (Finset.sum_congr rfl fun g _ => ?_)
    rw [Fintype.sum_subsingleton _ pr']
    ring
  · intro r' hr
    have : IsEmpty (T.V x r' T.one) := ⟨fun w => hr (T.eq_of_V_one w pr)⟩
    exact Fintype.sum_empty _

/-- Kitaev's (216) with multiplicities: on the splittings of `c` into `a b`, moving one particle
around the other is the scalar `θ_c / (θ_a θ_b)`. -/
theorem R_mul_R (a b c : M) :
    B.R a b c * B.R b a c =
      (T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b)) • 1 := by
  obtain ⟨B', hR, -⟩ := B.exists_reversed
  set C := T.dual c
  set W1 := T.vacuumMove (y := b) (T.cup c) (T.cup a)
  set W2 := T.vacuumMove (y := C) (T.cupRev a) (T.cup b)
  set W3 := T.vacuumMove (y := a) (T.cupRev b) (T.cupRev c)
  set V2 := T.vacuumMove (y := a) (T.cup c) (T.cup b)
  set V3 := T.vacuumMove (y := C) (T.cupRev b) (T.cup a)
  set ra := B.R a (T.dual a) T.one (T.cup a) (T.cupRev a)
  set rb := B.R b (T.dual b) T.one (T.cup b) (T.cupRev b)
  set rc := B.R c C T.one (T.cup c) (T.cupRev c)
  set Ra := B.R a C (T.dual b)
  set Rb := B.R b C (T.dual a)
  have e1 : B.R a b c = ra • (W1 * W2) * Raᴴ * V2ᴴ := by
    rw [← B.R_mul_vacuumMove_mul_R (T.cup c) (T.cup b) (T.cup a) (T.cupRev a)]
    simp only [Ra, V2, C, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B.R a (T.dual c) (T.dual b)), B.R_mul_conjTranspose, Matrix.one_mul,
      T.vacuumMove_mul_conjTranspose, Matrix.mul_one]
  have e2 : B.R b a c = rb • (V2 * V3) * Rbᴴ * W1ᴴ := by
    rw [← B.R_mul_vacuumMove_mul_R (T.cup c) (T.cup a) (T.cup b) (T.cupRev b)]
    simp only [Rb, W1, C, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (B.R b (T.dual c) (T.dual a)), B.R_mul_conjTranspose, Matrix.one_mul,
      T.vacuumMove_mul_conjTranspose, Matrix.mul_one]
  have e3 : Raᴴ * V3 * Rbᴴ = star rc • (W3 * W1) := by
    have h := B'.R_mul_vacuumMove_mul_R (x := C) (T.cupRev b) (T.cup a) (T.cupRev c) (T.cup c)
    rwa [hR, hR, hR] at h
  have hV2 : V2ᴴ * V2 = 1 := T.conjTranspose_mul_vacuumMove _ _
  have hW1 : W1 * W1ᴴ = 1 := T.vacuumMove_mul_conjTranspose _ _
  have hprod : B.R a b c * B.R b a c = (ra * rb * star rc) • (W1 * W2 * W3) := by
    calc B.R a b c * B.R b a c
        = (ra * rb) • (W1 * W2 * (Raᴴ * (V2ᴴ * V2) * V3 * Rbᴴ) * W1ᴴ) := by
          rw [e1, e2]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, mul_comm rb]
      _ = (ra * rb * star rc) • (W1 * W2 * W3) := by
          rw [hV2, Matrix.mul_one, e3]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, hW1,
            Matrix.mul_one]
  rw [hprod, T.pivotal, smul_smul]
  congr 1
  rw [← B.topologicalSpin_mul_R, ← B.topologicalSpin_mul_R, ← B.topologicalSpin_mul_R]
  have hn : ∀ {x x' : M} (p : T.V x x' T.one) (q : T.V x' x T.one), B.R x x' T.one p q ≠ 0 :=
    fun p q => norm_ne_zero_iff.mp (by rw [B.norm_R_one]; exact one_ne_zero)
  have hc : star rc * rc = 1 := Anyon.star_mul_self_of_norm_eq_one (B.norm_R_one _ _)
  have ha : ra ≠ 0 := hn _ _
  have hb : rb ≠ 0 := hn _ _
  have ta := B.topologicalSpin_ne_zero a
  have tb := B.topologicalSpin_ne_zero b
  rw [show T.topologicalSpin B c * B.R c (T.dual c) T.one (T.cup c) (T.cupRev c) =
      T.topologicalSpin B c * rc from rfl,
    show T.topologicalSpin B a * B.R a (T.dual a) T.one (T.cup a) (T.cupRev a) *
        (T.topologicalSpin B b * B.R b (T.dual b) T.one (T.cup b) (T.cupRev b)) =
      T.topologicalSpin B a * T.topologicalSpin B b * (ra * rb) from mul_mul_mul_comm _ _ _ _]
  calc ra * rb * star rc * (T.topologicalSpin B c * rc /
        (T.topologicalSpin B a * T.topologicalSpin B b * (ra * rb)))
      = T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b) *
          (star rc * rc) * (ra * rb / (ra * rb)) := by ring
    _ = _ := by rw [hc, div_self (mul_ne_zero ha hb), mul_one, mul_one]

/-- The clockwise exchange is a scalar multiple of the counterclockwise one. -/
theorem conjTranspose_R (a b c : M) :
    (B.R a b c)ᴴ =
      star (T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b)) •
        B.R b a c := by
  have h := congrArg (·ᴴ) (B.R_mul_R a b c)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one] at h
  calc (B.R a b c)ᴴ = B.R b a c * ((B.R b a c)ᴴ * (B.R a b c)ᴴ) := by
        rw [← Matrix.mul_assoc, B.R_mul_conjTranspose, Matrix.one_mul]
    _ = _ := by rw [h, Matrix.mul_smul, Matrix.mul_one]

end Braiding

end FusionTheory
