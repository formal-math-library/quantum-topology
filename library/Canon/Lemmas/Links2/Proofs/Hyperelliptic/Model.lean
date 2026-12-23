/-
Hyperelliptic surfaces in the proofs and the official hyperelliptic surfaces.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticForms
import Canon.Lemmas.Links2.Hyperelliptic.Differential
import Canon.Lemmas.Links2.Hyperelliptic.Topology

/-!
# Hyperelliptic surfaces

The proofs describe a hyperelliptic surface by functions `x`, `y` on an open set and `u`, `v` on
another one that satisfy the equations of the two affine curves.  On the first set the differentials
`A(x) dx / y` are the official ones.  The official description of a surface asks in addition that
the two maps to the affine curves are bijective and that the open sets meet where `x ≠ 0`.  The
proofs do not need this, and without it the surface need not be the hyperelliptic curve.

## Main statements

* `Published2.Links.Hyperelliptic.isAffinePiece_iff`, `Published2.Links.Hyperelliptic.pieceForm_eq`:
  the official affine pieces are the bijective ones of the proofs, and the differentials agree.
* `Published2.Links.Hyperelliptic.isModel_iff`: the official hyperelliptic surfaces among those of
  the proofs.
* `Published2.Links.Hyperelliptic.isHyperellipticModel_plane`: one of the proofs that is not
  official.
-/

open Polynomial Set Filter Topology Manifold

open Published2.Hyperelliptic (affineCurve curvePolynomial Equation IsModel)

open scoped ContDiff

namespace Published2.Links.Hyperelliptic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ} {p q : ℂ[X]}
  {x y u v : S → ℂ} {U V : Set S}

omit [RiemannSurface S] in
/-- The polynomial of an affine piece in the proofs has no multiple roots. -/
theorem separable_of_isAffinePiece (h : FloerAnalysis.Diag.IsAffinePiece p x y U) : p.Separable :=
  Published2.Hyperelliptic.separable_iff.2 fun a => or_iff_not_imp_left.2 fun ha =>
    h.derivative_ne_zero a (not_not.1 ha)

/-- **Affine pieces.**  In the proofs an affine piece is a map to the affine curve `y ^ 2 = p(x)`.
The official ones are those for which this map is bijective. -/
theorem isAffinePiece_iff : FloerAnalysis.Diag.IsAffinePiece p x y U ∧
    BijOn (fun z => (x z, y z)) U (affineCurve p) ↔
      Published2.Hyperelliptic.IsAffinePiece (curvePolynomial p) U x y :=
  ⟨fun ⟨h, hb⟩ => Published2.Hyperelliptic.isAffinePiece_curvePolynomial_iff.2
      ⟨separable_of_isAffinePiece h, h.isOpen,
        fun t ht => (h.mdifferentiableAt_x t ht).mdifferentiableWithinAt,
        fun t ht => (h.mdifferentiableAt_y t ht).mdifferentiableWithinAt, hb⟩,
    fun h => ⟨⟨h.isOpen, fun t ht => (h.mdifferentiableOn_x t ht).mdifferentiableAt
        (h.isOpen.mem_nhds ht), fun t ht => (h.mdifferentiableOn_y t ht).mdifferentiableAt
        (h.isOpen.mem_nhds ht), h.mem, fun a ha =>
      (Published2.Hyperelliptic.separable_iff.1 h.separable a).resolve_left (not_not_intro ha)⟩,
      h.bijOn⟩⟩

/-- **The differential `A(x) dx / y`** in the proofs is the official one on the first affine
piece. -/
theorem pieceForm_eq {E : Equation g} (h : IsModel E U V x y u v) (A : degreeLT ℂ g) {z : S}
    (hz : z ∈ U) : FloerAnalysis.Diag.pieceForm E.1 A x y z =
      Published2.Hyperelliptic.differential h A z :=
  (if_pos hz).symm

omit [RiemannSurface S] in
/-- The two polynomials of a hyperelliptic surface in the proofs are an official equation and its
equation at infinity. -/
theorem exists_equation (h : FloerAnalysis.Diag.IsHyperellipticModel g p q x y u v U V) :
    ∃ E : Equation g, E.1 = p ∧ E.atInfinity.1 = q := by
  have hp := separable_of_isAffinePiece h.left
  have hq := separable_of_isAffinePiece h.right
  have key : ∀ n, p.natDegree ≤ 2 * g + 2 + n → p.reflect (2 * g + 2 + n) = q * X ^ n := by
    refine fun n hn => eq_of_infinite_eval_eq _ _ <|
      (finite_singleton (0 : ℂ)).infinite_compl.mono fun z (hz : z ≠ 0) => ?_
    rw [mem_ofPred_eq, Published2.Hyperelliptic.eval_reflect hn hz, eval_mul, eval_pow, eval_X,
      h.eval_eq z hz]
    ring
  have hle : p.natDegree ≤ 2 * g + 2 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hlt
    have h1 := congrArg (coeff · 0) (key (n + 1) hn.le)
    simp only [coeff_reflect, revAt_zero, coeff_mul_X_pow', ← add_assoc, ← hn] at h1
    exact hp.ne_zero (leadingCoeff_eq_zero.1 (h1.trans (if_neg (by omega))))
  have hqp : p.reflect (2 * g + 2) = q := by simpa using key 0 hle
  refine ⟨⟨p, hp, ?_⟩, rfl, hqp⟩
  by_contra! hne
  refine (Published2.Hyperelliptic.separable_iff.1 hq 0).elim (· ?_) (· ?_)
  · rw [← hqp, ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [← hqp, ← coeff_zero_eq_eval_zero, coeff_derivative, coeff_reflect, revAt_le (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- On an affine piece `x` is a local coordinate where `y ≠ 0`. -/
theorem coordDeriv_ne_zero (h : Published2.Hyperelliptic.IsAffinePiece (curvePolynomial p) U x y)
    {z : S} (hz : z ∈ U) (hy : y z ≠ 0) : FloerAnalysis.Diag.coordDeriv x z ≠ 0 :=
  h.deriv_ne_zero hz (i := 1) zero_ne_one (by
    simpa [Published2.Hyperelliptic.eval_pderiv_curvePolynomial] using hy)

/-- **Hyperelliptic surfaces.**  The official descriptions of a hyperelliptic surface are those of
the proofs for which `(x, y)` and `(u, v)` are bijective maps to the affine curves and every point
of `U` with `x ≠ 0` lies in `V`. -/
theorem isModel_iff {E : Equation g} : IsModel E U V x y u v ↔
    FloerAnalysis.Diag.IsHyperellipticModel g E.1 E.atInfinity.1 x y u v U V ∧
      BijOn (fun z => (x z, y z)) U (affineCurve E.1) ∧
      BijOn (fun z => (u z, v z)) V (affineCurve E.atInfinity.1) ∧ ∀ z ∈ U, x z ≠ 0 → z ∈ V := by
  constructor
  · intro h
    refine ⟨⟨(isAffinePiece_iff.2 h.affine).1, (isAffinePiece_iff.2 h.infinity).1, h.union_eq,
      fun z hz => Published2.Hyperelliptic.eval_reflect E.natDegree_le hz, fun t ht => ?_,
      fun t ht => (h.eq_change t ht).2,
      fun t ht => coordDeriv_ne_zero h.affine ht, ?_⟩, h.affine.bijOn, h.infinity.bijOn,
      fun z hz => (h.mem_iff z hz).2⟩
    · rw [(h.eq_change t ht).1, inv_mul_cancel₀ ((h.mem_iff t ht.1).1 ht.2)]
    · obtain ⟨a, ha⟩ : ∃ a, E.1.eval a ≠ 0 := by
        by_contra! h0
        exact E.2.1.ne_zero (Polynomial.funext fun a => (h0 a).trans eval_zero.symm)
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (E.1.eval a) two_pos
      obtain ⟨t, ht, hta⟩ := h.affine.bijOn.surjOn (show (a, b) ∈ affineCurve E.1 from hb)
      refine ⟨t, ht, fun h0 => ha ?_⟩
      rw [← hb, show b = 0 from (congrArg Prod.snd hta).symm.trans h0, zero_pow two_ne_zero]
  · rintro ⟨h, h1, h2, h3⟩
    have hx : ∀ t ∈ U ∩ V, x t ≠ 0 := fun t ht h0 => by simpa [h0] using h.mul_eq_one t ht
    exact ⟨isAffinePiece_iff.1 ⟨h.left, h1⟩, isAffinePiece_iff.1 ⟨h.right, h2⟩, h.cover,
      fun z hz => ⟨fun hz' => hx z ⟨hz, hz'⟩, h3 z hz⟩, fun z hz =>
        ⟨eq_inv_of_mul_eq_one_left (h.mul_eq_one z hz), h.eq_mul_pow z hz⟩⟩

/-- **A hyperelliptic surface of the proofs that is not an official one.**  The plane has the
coordinates `x = t ^ 2` and `y = t`, but it is not compact. -/
theorem isHyperellipticModel_plane (u v : ℂ → ℂ) :
    FloerAnalysis.Diag.IsHyperellipticModel 0 X X (fun t : ℂ => t ^ 2) (fun t => t) u v univ ∅ ∧
      ∀ (g : ℕ) (E : Equation g) (U V : Set ℂ) (x y u v : ℂ → ℂ), ¬IsModel E U V x y u v := by
  refine ⟨⟨⟨isOpen_univ, fun t _ => (differentiable_id.pow 2).mdifferentiable t,
      fun t _ => mdifferentiable_id t, fun t _ => by simp, fun a _ => by simp⟩,
    ⟨isOpen_empty, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun a _ => by simp⟩,
    union_empty _, fun z hz => ?_, fun t ht => ht.2.elim,
      fun t ht => ht.2.elim, fun t _ ht => ?_, 1, mem_univ _, one_ne_zero⟩,
    fun g E U V x y u v h => ?_⟩
  · simp only [eval_X]
    field_simp
  · simpa [FloerAnalysis.Diag.coordDeriv, chartAt_self_eq, Function.comp_def] using ht
  · obtain ⟨e, -⟩ := h.exists_biholomorph
    have := Published2.Hyperelliptic.compactSpace_curve E
    have := e.toEquiv.symm.surjective.compactSpace e.mdifferentiable_invFun.continuous
    exact not_compactSpace_iff.2 inferInstance this

end Published2.Links.Hyperelliptic
