import Canon.Lemmas.LatticeConjectures.LevinWen.General.BondGauge

/-!
# Bending junctions to those of the dual string

A bend takes a junction of a string to one of the dual string, with the old and the new label
exchanged: it is the F-symbol with a vacuum channel, at the scale at which it is unitary, and on
the left it carries in addition the phase of the turn. Both sides of a bond are bent and then
exchanged.

## Main definitions

* `LatticeConjectures.LevinWenNet.leftBend`, `rightBend`: the bend on either side of an edge.
* `LatticeConjectures.LevinWenNet.bondBend`: the bend of a bond.

## Main results

* `LatticeConjectures.LevinWenNet.sum_bondBend_mul_star`: the bends at the two ends of an edge
  cancel.
* `LatticeConjectures.LevinWenNet.bondBend_unitBond`: a bond of vacuum strings is kept.
-/

open Matrix

namespace LatticeConjectures.LevinWenNet

open FusionTheory LevinWen

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The scale `√(d_s d_x / d_y)` at which the bend of a string `s` that takes `x` to `y` is
unitary. -/
noncomputable def bendScale (s x y : M) : ℂ :=
  ((Real.sqrt (T.qdim s * T.qdim x / T.qdim y) : ℝ) : ℂ)

/-- The phase of the turn of a string `s`: `d_s` times the zigzag of the dual label. -/
noncomputable def turnPhase (s : M) : ℂ :=
  (T.qdim s : ℂ) * T.F (T.dual s) (T.dual (T.dual s)) (T.dual s) (T.dual s)
    ⟨T.one, T.cup (T.dual s), T.unitR (T.dual s)⟩
    ⟨T.one, T.unitL (T.dual s), T.cupRev (T.dual s)⟩

/-- The entry of the bend on the left of an edge. -/
noncomputable def leftBendEntry {s a a' : M} (ψ : T.V s a a') (φ : T.V (T.dual s) a' a) : ℂ :=
  turnPhase T s * bendScale T s a a' * star (T.bendLeft (T.cupRev s) a a' ψ φ)

/-- The entry of the bend on the right of an edge. -/
noncomputable def rightBendEntry {o a a' : M} (χ : T.V a o a') (φ : T.V a' (T.dual o) a) : ℂ :=
  bendScale T o a a' * T.bendRight (T.cup o) a a' χ φ

/-- The junctions of the bend on the left: `j` of a string, `k` of the dual string. -/
noncomputable def leftBend (j k : State T) : ℂ :=
  ∑ d : (Σ s a a' : M, T.V s a a' × T.V (T.dual s) a' a),
    if ((⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1⟩ : State T),
        (⟨T.dual d.1, d.2.2.1, d.2.1, d.2.2.2.2⟩ : State T)) = (j, k) then
      leftBendEntry T d.2.2.2.1 d.2.2.2.2 else 0

/-- The junctions of the bend on the right: `j` of a string, `k` of the dual string. -/
noncomputable def rightBend (j k : State T) : ℂ :=
  ∑ d : (Σ o a a' : M, T.V a o a' × T.V a' (T.dual o) a),
    if ((⟨d.2.1, d.1, d.2.2.1, d.2.2.2.1⟩ : State T),
        (⟨d.2.2.1, T.dual d.1, d.2.1, d.2.2.2.2⟩ : State T)) = (j, k) then
      rightBendEntry T d.2.2.2.1 d.2.2.2.2 else 0

variable {T}

/-- The bend on the left at a junction. -/
theorem leftBend_apply {s a a' : M} (ψ : T.V s a a') (k : State T) :
    leftBend T ⟨s, a, a', ψ⟩ k =
      ∑ φ : T.V (T.dual s) a' a,
        if k = ⟨T.dual s, a', a, φ⟩ then leftBendEntry T ψ φ else 0 := by
  symm
  refine Finset.sum_of_injOn (fun φ => (⟨s, a, a', ψ, φ⟩ :
    Σ s a a' : M, T.V s a a' × T.V (T.dual s) a' a)) ?_ (by simp) ?_ ?_
  · intro φ _ φ' _ h
    simpa using h
  · rintro ⟨s', b, b', ψ', φ⟩ _ h
    refine if_neg fun he => h ?_
    obtain ⟨h1, -⟩ := Prod.ext_iff.1 he
    cases h1
    exact ⟨φ, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  · intro φ _
    simp [eq_comm]

/-- The bend on the right at a junction. -/
theorem rightBend_apply {o a a' : M} (χ : T.V a o a') (k : State T) :
    rightBend T ⟨a, o, a', χ⟩ k =
      ∑ φ : T.V a' (T.dual o) a,
        if k = ⟨a', T.dual o, a, φ⟩ then rightBendEntry T χ φ else 0 := by
  symm
  refine Finset.sum_of_injOn (fun φ => (⟨o, a, a', χ, φ⟩ :
    Σ o a a' : M, T.V a o a' × T.V a' (T.dual o) a)) ?_ (by simp) ?_ ?_
  · intro φ _ φ' _ h
    simpa using h
  · rintro ⟨o', b, b', χ', φ⟩ _ h
    refine if_neg fun he => h ?_
    obtain ⟨h1, -⟩ := Prod.ext_iff.1 he
    cases h1
    exact ⟨φ, Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  · intro φ _
    simp [eq_comm]

/-- The bend on the left takes a string to the dual string. -/
theorem leftBend_ne_zero {j k : State T} (h : leftBend T j k ≠ 0) : k.1 = T.dual j.1 := by
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (ite_ne_right_iff.1 hd).1
  simp only at h1 h2
  rw [← h1, ← h2]

/-- The bend on the right takes a string to the dual string. -/
theorem rightBend_ne_zero {j k : State T} (h : rightBend T j k ≠ 0) :
    k.2.1 = T.dual j.2.1 := by
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (ite_ne_right_iff.1 hd).1
  simp only at h1 h2
  rw [← h1, ← h2]

variable (T)

/-- The scale of a bend is real. -/
theorem star_bendScale (s x y : M) : star (bendScale T s x y) = bendScale T s x y :=
  Complex.conj_ofReal _

/-- The scale of a bend squares to the inverse of its weight. -/
theorem bendScale_mul_self (s x y : M) :
    bendScale T s x y * bendScale T s x y * ((T.qdim y / (T.qdim s * T.qdim x) : ℝ) : ℂ) = 1 := by
  have := T.qdim_pos s
  have := T.qdim_pos x
  have := T.qdim_pos y
  rw [bendScale, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), ← Complex.ofReal_mul,
    Complex.ofReal_eq_one]
  field_simp

/-- The phase of the turn has norm one. -/
theorem turnPhase_mul_star (s : M) : turnPhase T s * star (turnPhase T s) = 1 := by
  rw [turnPhase, Complex.star_def, Complex.mul_conj', norm_mul,
    T.norm_zigzag (T.cup (T.dual s)) (T.cupRev (T.dual s)), T.qdim_dual, Complex.norm_real,
    Real.norm_of_nonneg (T.qdim_pos s).le, mul_inv_cancel₀ (T.qdim_pos s).ne', Complex.ofReal_one,
    one_pow]

/-- The bend of a bond: both sides are bent and then exchanged. -/
noncomputable def bondBend (g h : Bond T) : ℂ :=
  ∑ l : State T, ∑ r : State T,
    leftBend T g.1 l * rightBend T g.2 r * edgeExchange T l r h.1 h.2

/-- The entries of the bend on the left. -/
theorem leftBend_place {s a a' : M} (ψ : T.V s a a') (φ : T.V (T.dual s) a' a) :
    leftBend T ⟨s, a, a', ψ⟩ ⟨T.dual s, a', a, φ⟩ = leftBendEntry T ψ φ := by
  simp [leftBend_apply]

/-- The entries of the bend on the right. -/
theorem rightBend_place {o a a' : M} (χ : T.V a o a') (φ : T.V a' (T.dual o) a) :
    rightBend T ⟨a, o, a', χ⟩ ⟨a', T.dual o, a, φ⟩ = rightBendEntry T χ φ := by
  simp [rightBend_apply]

/-- The columns of the bend on the left are orthonormal. -/
theorem sum_leftBend_mul_star (k k' : State T) :
    ∑ j, leftBend T j k * star (leftBend T j k') = if k = k' then 1 else 0 := by
  refine (sum_mul_star_of_blocks (κ := M × M × M) (A := fun i => T.V (T.dual i.1) i.2.2 i.2.1)
    (B := fun i => T.V i.1 i.2.1 i.2.2)
    (α := fun i => (⟨T.dual i.1.1, i.1.2.2, i.1.2.1, i.2⟩ : State T))
    (β := fun i => (⟨i.1.1, i.1.2.1, i.1.2.2, i.2⟩ : State T))
    (W := fun i φ ψ => leftBendEntry T ψ φ) (f := fun k j => leftBend T j k) ?_ ?_
    (fun _ φ ψ => leftBend_place T ψ φ) ?_ ?_ (fun _ => True) ?_ k k').trans (by simp)
  · rintro ⟨⟨p, a, a'⟩, φ⟩ ⟨⟨p', b, b'⟩, φ'⟩ h
    simp only at h
    obtain rfl : p = p' := (T.dual_dual p).symm.trans
      ((congrArg (fun z : State T => T.dual z.1) h).trans (T.dual_dual p'))
    cases h
    rfl
  · rintro ⟨⟨p, a, a'⟩, φ⟩ ⟨⟨p', b, b'⟩, φ'⟩ h
    cases h
    rfl
  · intro x y h
    obtain ⟨⟨s, a, a', ψ, φ⟩, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (ite_ne_right_iff.1 hd).1
    exact ⟨(s, a, a'), φ, ψ, h2.symm, h1.symm⟩
  · rintro ⟨s, a, a'⟩ φ φ'
    have h := congrFun (congrFun (T.conjTranspose_mul_bendLeft (T.cupRev s) a a') φ') φ
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h
    calc _ = turnPhase T s * star (turnPhase T s) * (bendScale T s a a' * bendScale T s a a') *
          ∑ ψ, star (T.bendLeft (T.cupRev s) a a' ψ φ) *
            T.bendLeft (T.cupRev s) a a' ψ φ' := by
          simp only [leftBendEntry, star_mul', star_star, star_bendScale, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ψ _ => by ring
      _ = _ := by
          rw [turnPhase_mul_star, one_mul, Finset.sum_congr rfl fun ψ _ => mul_comm
            (star (T.bendLeft (T.cupRev s) a a' ψ φ)) _]
          rw [Finset.sum_congr rfl fun ψ _ => mul_comm (T.bendLeft (T.cupRev s) a a' ψ φ') _]
          have h' := congrFun (congrFun (T.conjTranspose_mul_bendLeft (T.cupRev s) a a') φ) φ'
          simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
            smul_eq_mul] at h'
          rw [h', ← mul_assoc, bendScale_mul_self, one_mul]
  · intro x
    obtain ⟨w, a', a, φ⟩ := x
    obtain ⟨s, rfl⟩ := exists_dual_eq T w
    exact iff_of_true trivial ⟨⟨(s, a, a'), φ⟩, rfl⟩

/-- The columns of the bend on the right are orthonormal. -/
theorem sum_rightBend_mul_star (k k' : State T) :
    ∑ j, rightBend T j k * star (rightBend T j k') = if k = k' then 1 else 0 := by
  refine (sum_mul_star_of_blocks (κ := M × M × M) (A := fun i => T.V i.2.2 (T.dual i.1) i.2.1)
    (B := fun i => T.V i.2.1 i.1 i.2.2)
    (α := fun i => (⟨i.1.2.2, T.dual i.1.1, i.1.2.1, i.2⟩ : State T))
    (β := fun i => (⟨i.1.2.1, i.1.1, i.1.2.2, i.2⟩ : State T))
    (W := fun i φ χ => rightBendEntry T χ φ) (f := fun k j => rightBend T j k) ?_ ?_
    (fun _ φ χ => rightBend_place T χ φ) ?_ ?_ (fun _ => True) ?_ k k').trans (by simp)
  · rintro ⟨⟨p, a, a'⟩, φ⟩ ⟨⟨p', b, b'⟩, φ'⟩ h
    simp only at h
    obtain rfl : p = p' := (T.dual_dual p).symm.trans
      ((congrArg (fun z : State T => T.dual z.2.1) h).trans (T.dual_dual p'))
    cases h
    rfl
  · rintro ⟨⟨p, a, a'⟩, φ⟩ ⟨⟨p', b, b'⟩, φ'⟩ h
    cases h
    rfl
  · intro x y h
    obtain ⟨⟨o, a, a', χ, φ⟩, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (ite_ne_right_iff.1 hd).1
    exact ⟨(o, a, a'), φ, χ, h2.symm, h1.symm⟩
  · rintro ⟨o, a, a'⟩ φ φ'
    have h := congrFun (congrFun (T.conjTranspose_mul_bendRight (T.cup o) a a') φ') φ
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_comm (T.qdim a)] at h
    calc _ = bendScale T o a a' * bendScale T o a a' *
          ∑ χ, star (T.bendRight (T.cup o) a a' χ φ') * T.bendRight (T.cup o) a a' χ φ := by
          simp only [rightBendEntry, star_mul', star_bendScale, Finset.mul_sum]
          exact Finset.sum_congr rfl fun χ _ => by ring
      _ = _ := by
          rw [h, ← mul_assoc, bendScale_mul_self, one_mul]
          exact if_congr eq_comm rfl rfl
  · intro x
    obtain ⟨a', w, a, φ⟩ := x
    obtain ⟨o, rfl⟩ := exists_dual_eq T w
    exact iff_of_true trivial ⟨⟨(o, a, a'), φ⟩, rfl⟩

/-- **The bends at the two ends of an edge cancel.** -/
theorem sum_bondBend_mul_star (h h' : Bond T) :
    ∑ g, bondBend T g h * star (bondBend T g h') =
      if h = h' ∧ h.1.2.2.1 = h.2.1 then 1 else 0 := by
  have hbend : ∀ z z' : State T × State T,
      ∑ g : Bond T, leftBend T g.1 z.1 * rightBend T g.2 z.2 *
          star (leftBend T g.1 z'.1 * rightBend T g.2 z'.2) =
        if z = z' then 1 else 0 := fun z z' => by
    rw [Fintype.sum_prod_type, if_congr Prod.ext_iff rfl rfl, ← mul_one (1 : ℂ),
      ← ite_zero_mul_ite_zero, ← sum_leftBend_mul_star T z.1 z'.1,
      ← sum_rightBend_mul_star T z.2 z'.2, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      rw [star_mul']
      ring
  calc ∑ g, bondBend T g h * star (bondBend T g h')
      = ∑ g : Bond T, ∑ _w : Unit, (∑ z : State T × State T,
          leftBend T g.1 z.1 * rightBend T g.2 z.2 * edgeExchange T z.1 z.2 h.1 h.2) *
        star (∑ z : State T × State T,
          leftBend T g.1 z.1 * rightBend T g.2 z.2 * edgeExchange T z.1 z.2 h'.1 h'.2) := by
        simp [bondBend, Fintype.sum_prod_type]
    _ = ∑ z : State T × State T, ∑ z', (if z = z' then 1 else 0) *
          ∑ _w : Unit, edgeExchange T z.1 z.2 h.1 h.2 *
            star (edgeExchange T z'.1 z'.2 h'.1 h'.2) := by
        simp only [← hbend]
        exact sum_sum_mul_star_comp (fun (z : State T × State T) (g : Bond T) =>
          leftBend T g.1 z.1 * rightBend T g.2 z.2)
          (fun z _ => edgeExchange T z.1 z.2 h.1 h.2) (fun z _ => edgeExchange T z.1 z.2 h'.1 h'.2)
    _ = _ := by
        simpa using sum_edgeExchange_mul_star T (h.1, h.2) (h'.1, h'.2)

/-- A junction of a vacuum string on the left is kept by the bend. -/
theorem leftBend_unit (x : M) (l : State T) :
    leftBend T (unitBond T x).1 l = if l = (unitBond T x).1 then 1 else 0 := by
  refine apply_eq_ite_of_apply_eq_one (f := fun l j => leftBend T j l) (P := fun _ => True)
    (fun l l' => (sum_leftBend_mul_star T l l').trans (by simp))
    (x₀ := (unitBond T x).1) (y₀ := (unitBond T x).1) ?_ l
  have hq : turnPhase T T.one = 1 := by
    have key : ∀ {o o' : M}, o = T.one → o' = T.one → ∀ (p : T.V o o' T.one) (q : T.V o' o T.one),
        T.F o o' o o ⟨T.one, p, T.unitR o⟩ ⟨T.one, T.unitL o, q⟩ = 1 := by
      intro o o' ho ho' p q
      subst ho ho'
      rw [T.unitL_unique T.one p, T.unitL_unique T.one q, T.unitR_one]
      simpa [T.unitR_one] using T.triangle T.one T.one T.one (T.unitL T.one)
    rw [turnPhase, qdim_vacuum, Complex.ofReal_one, one_mul]
    exact key (dual_vacuum T) ((T.dual_dual T.one).trans rfl) _ _
  have key : ∀ {o : M}, o = T.one → ∀ q : T.V o T.one T.one, ∃ φ : T.V o x x,
      (⟨o, x, x, φ⟩ : State T) = (unitBond T x).1 ∧
        T.bendLeft q x x (T.unitR x) φ = 1 := by
    intro o ho q
    subst ho
    refine ⟨T.unitR x, rfl, ?_⟩
    rw [bendLeft, Matrix.of_apply, T.unitL_unique T.one q, T.triangle]
  obtain ⟨φ, hφ, h1⟩ := key (dual_vacuum T) (T.cupRev T.one)
  refine (congrArg (leftBend T _) hφ.symm).trans ((leftBend_place T (T.unitR x) φ).trans ?_)
  rw [leftBendEntry, hq, bendScale, qdim_vacuum, one_mul, one_mul, div_self (T.qdim_pos x).ne',
    Real.sqrt_one, Complex.ofReal_one, one_mul, h1, star_one]

/-- A junction of a vacuum string on the right is kept by the bend. -/
theorem rightBend_unit (x : M) (l : State T) :
    rightBend T (unitBond T x).2 l = if l = (unitBond T x).2 then 1 else 0 := by
  refine apply_eq_ite_of_apply_eq_one (f := fun l j => rightBend T j l) (P := fun _ => True)
    (fun l l' => (sum_rightBend_mul_star T l l').trans (by simp))
    (x₀ := (unitBond T x).2) (y₀ := (unitBond T x).2) ?_ l
  have key : ∀ {o : M}, o = T.one → ∀ q : T.V T.one o T.one, ∃ φ : T.V x o x,
      (⟨x, o, x, φ⟩ : State T) = (unitBond T x).2 ∧
        T.bendRight q x x (T.unitL x) φ = 1 := by
    intro o ho q
    subst ho
    refine ⟨T.unitL x, rfl, ?_⟩
    rw [bendRight, Matrix.of_apply, T.unitL_unique T.one q, T.F_vacuum_right, if_pos rfl]
  obtain ⟨φ, hφ, h1⟩ := key (dual_vacuum T) (T.cup T.one)
  refine (congrArg (rightBend T _) hφ.symm).trans ((rightBend_place T (T.unitL x) φ).trans ?_)
  rw [rightBendEntry, bendScale, qdim_vacuum, one_mul, div_self (T.qdim_pos x).ne', Real.sqrt_one,
    Complex.ofReal_one, one_mul, h1]

/-- **A bond of vacuum strings is kept by the bend.** -/
theorem bondBend_unitBond (x : M) (h : Bond T) :
    bondBend T (unitBond T x) h = if h = unitBond T x then 1 else 0 := by
  simp only [bondBend, leftBend_unit, rightBend_unit, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact (edgeExchange_unitR T (T.unitL x) (h.1, h.2)).trans (if_congr Iff.rfl rfl rfl)

end LatticeConjectures.LevinWenNet
