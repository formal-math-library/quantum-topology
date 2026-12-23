/-
The colour matrices of the local maps of a curl.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiAlgebra
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylResidue

/-!
# The matrices of a curl

Over one choice at the other crossings the smoothed curl is the strand web with a circle, whose
colourings add a pigment for the circle, and the thick one is coloured by those colourings in
which this pigment is not that of the strand.  The maps that put a circle with dots in or take it
out and the two steps at the curl are monomial in these indices, with squares known from the
surfaces.

* `GlFoam.varFun`, `GlFoam.nodalCoeff`: the variables and the coefficients of their product.
* `GlFoam.sum_coeff_nodal_erase_mul_pow`, `GlFoam.sum_pow_mul_coeff_nodal_erase`: the dual of
  the powers.
* `GlFoam.CurlEntries`: these facts.
* `GlFoam.CurlEntries.sum_capComb_mul_cup`, `GlFoam.CurlEntries.sum_quadComb_mul_cup_up`: the
  identities of the two local webs through circles.
* `GlFoam.CurlEntries.cup_up_mul_quadComb`: the duality on the other side, with
  `GlFoam.CurlEntries.transpose` giving all of them the other way round.
-/

namespace GlFoam

open MvPolynomial LinkPoly.FoamEvaluation
open Finset (univ)

section Roots

variable {N : ℕ}

/-- The rational function of a variable. -/
noncomputable def varFun (a : Fin N) : RatFun (Fin N) ℤ :=
  algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) (X a)

/-- The coefficients of `∏ⱼ (T - xⱼ)` as rational functions. -/
noncomputable def nodalCoeff (N m : ℕ) : RatFun (Fin N) ℤ :=
  algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ) (Vinyl.rootCoeff (Fin N) ℤ m)

/-- Distinct variables are distinct rational functions. -/
theorem varFun_injective : Function.Injective (varFun (N := N)) :=
  algebraMap_X_injective

/-- The difference of two variables is the corresponding diagonal factor. -/
theorem varFun_sub (a b : Fin N) : varFun a - varFun b = diagonal ℤ a b :=
  (map_sub _ _ _).symm

/-- The coefficients are those of the product. -/
theorem coeff_nodal_univ {m : ℕ} (hm : m ≤ N) :
    (Lagrange.nodal Finset.univ (varFun (N := N))).coeff m = nodalCoeff N m := by
  have h := Multiset.prod_X_sub_C_coeff
    ((Finset.univ : Finset (Fin N)).val.map fun j => (X j : MvPolynomial (Fin N) ℤ))
    (k := m) (by simpa using hm)
  rw [Multiset.card_map, ← esymm_eq_multiset_esymm, Multiset.map_map] at h
  have e : Lagrange.nodal Finset.univ (varFun (N := N)) = Polynomial.map
      (algebraMap (MvPolynomial (Fin N) ℤ) (RatFun (Fin N) ℤ))
      ((Finset.univ : Finset (Fin N)).val.map fun j =>
        Polynomial.X - Polynomial.C (X j : MvPolynomial (Fin N) ℤ)).prod := by
    rw [← Finset.prod_eq_multiset_prod, Polynomial.map_prod, Lagrange.nodal_eq]
    simp [varFun]
  rw [e, Polynomial.coeff_map, nodalCoeff]
  refine congrArg _ (h.trans ?_)
  rw [Vinyl.rootCoeff, Fintype.card_fin]
  simp

/-- The top coefficient. -/
theorem nodalCoeff_self : nodalCoeff N N = 1 := by
  simp [nodalCoeff, Vinyl.rootCoeff]

/-- One root less. -/
theorem coeff_nodal_erase {S : Finset (Fin N)} {a : Fin N} (ha : a ∈ S) (i : ℕ) :
    (Lagrange.nodal (S.erase a) (varFun (N := N))).coeff i =
      ∑ m ∈ Finset.Icc (i + 1) S.card,
        varFun a ^ (m - (i + 1)) * (Lagrange.nodal S varFun).coeff m := by
  have e : Lagrange.nodal S (varFun (N := N)) /ₘ (Polynomial.X - Polynomial.C (varFun a)) =
      Lagrange.nodal (S.erase a) varFun := by
    rw [Lagrange.nodal_eq_mul_nodal_erase ha,
      Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)]
  rw [← e, Polynomial.coeff_divByMonic_X_sub_C, Lagrange.natDegree_nodal]

/-- **The dual of the powers, on the side of the roots.** -/
theorem sum_coeff_nodal_erase_mul_pow {S : Finset (Fin N)} {a b : Fin N} (ha : a ∈ S)
    (hb : b ∈ S) :
    (∑ i ∈ Finset.range S.card, (Lagrange.nodal (S.erase a) varFun).coeff i * varFun b ^ i) =
      if a = b then ∏ j ∈ S.erase a, diagonal ℤ a j else 0 := by
  rw [← Polynomial.eval_eq_sum_range' ?_]
  · split_ifs with h
    · subst h
      rw [Lagrange.eval_nodal]
      exact Finset.prod_congr rfl fun j _ => varFun_sub a j
    · exact Lagrange.eval_nodal_at_node (Finset.mem_erase.2 ⟨Ne.symm h, hb⟩)
  · rw [Lagrange.natDegree_nodal, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨a, ha⟩
    omega

/-- **The dual of the powers, on the side of the exponents.** -/
theorem sum_pow_mul_coeff_nodal_erase {S : Finset (Fin N)} {i k : ℕ} (hk : k < S.card) :
    (∑ a ∈ S, varFun a ^ k * (Lagrange.nodal (S.erase a) varFun).coeff i /
      ∏ j ∈ S.erase a, diagonal ℤ a j) = if i = k then 1 else 0 := by
  have key : ∑ a ∈ S, Polynomial.C (varFun a ^ k / ∏ j ∈ S.erase a, diagonal ℤ a j) *
      Lagrange.nodal (S.erase a) varFun = Polynomial.X ^ k := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq S varFun_injective.injOn ?_ ?_
      fun b hb => ?_
    · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff ?_).2 fun a ha => ?_)
      · exact WithBot.bot_lt_coe _
      · refine lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans
          (add_le_add Polynomial.degree_C_le le_rfl)) ?_
        rw [zero_add, Lagrange.degree_nodal, Finset.card_erase_of_mem ha]
        exact_mod_cast Nat.sub_lt (Finset.card_pos.2 ⟨a, ha⟩) one_pos
    · rw [Polynomial.degree_X_pow]
      exact_mod_cast hk
    · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [Finset.sum_eq_single b]
      · rw [Lagrange.eval_nodal, Finset.prod_congr rfl fun j _ => varFun_sub b j,
          div_mul_cancel₀]
        exact Finset.prod_ne_zero_iff.2 fun j hj =>
          diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hj).1.symm
      · intro a _ hab
        rw [Lagrange.eval_nodal_at_node (Finset.mem_erase.2 ⟨hab.symm, hb⟩), mul_zero]
      · exact fun h => absurd hb h
  have h := congrArg (fun q => Polynomial.coeff q i) key
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => (div_mul_eq_mul_div _ _ _).symm

end Roots

/-- The entries of the local maps of a curl: `G` are the colourings without the circle, `C₀` those
of the smoothed and `C₁` those of the thick curl. -/
structure CurlEntries (N : ℕ) (G C₀ C₁ : Type*) [Fintype G] [Fintype C₀] [Fintype C₁]
    [DecidableEq G] [DecidableEq C₀] [DecidableEq C₁] where
  /-- A colouring and a pigment for the circle. -/
  join : G × Fin N ≃ C₀
  /-- The pigment of the strand at the curl. -/
  strand : G → Fin N
  /-- The colourings of the thick curl. -/
  thick : {p : G × Fin N // p.2 ≠ strand p.1} ≃ C₁
  /-- The weight of putting in a circle. -/
  cupWeight : G → Fin N → RatFun (Fin N) ℤ
  /-- The weight of taking it out. -/
  capWeight : G → Fin N → RatFun (Fin N) ℤ
  /-- The weight of the step to the thick curl. -/
  upWeight : G → Fin N → RatFun (Fin N) ℤ
  /-- The weight of the step back. -/
  downWeight : G → Fin N → RatFun (Fin N) ℤ
  /-- Putting in a circle with dots. -/
  cup : ℕ → Matrix G C₀ (RatFun (Fin N) ℤ)
  /-- Taking it out. -/
  cap : ℕ → Matrix C₀ G (RatFun (Fin N) ℤ)
  /-- The step to the thick curl. -/
  up : Matrix C₀ C₁ (RatFun (Fin N) ℤ)
  /-- The step back. -/
  down : Matrix C₁ C₀ (RatFun (Fin N) ℤ)
  /-- The entries of putting in a circle. -/
  cup_join : ∀ j g p, cup j g (join p) = if p.1 = g then
    varFun p.2 ^ j * cupWeight p.1 p.2 else 0
  /-- The entries of taking it out. -/
  cap_join : ∀ k g p, cap k (join p) g = if p.1 = g then
    varFun p.2 ^ k * capWeight p.1 p.2 else 0
  /-- The entries of the step to the thick curl. -/
  up_join : ∀ p q, up (join p) (thick q) = if q.1 = p then upWeight p.1 p.2 else 0
  /-- The entries of the step back. -/
  down_join : ∀ p q, down (thick q) (join p) = if q.1 = p then downWeight p.1 p.2 else 0
  /-- A circle put in and taken out has the Euler characteristic of two discs. -/
  sq_cup_cap : ∀ g a, (cupWeight g a * capWeight g a *
    ∏ i ∈ Finset.univ.erase a, diagonal ℤ a i) ^ 2 = 1
  /-- A step and the step back. -/
  sq_up_down : ∀ g a, a ≠ strand g →
    (upWeight g a * downWeight g a) ^ 2 = diagonal ℤ a (strand g) ^ 2
  /-- Composites of negative degree vanish. -/
  cup_mul_cap_eq_zero : ∀ g j k, j + k + 1 < N → (cup j * cap k) g g = 0
  /-- So do those through the thick curl. -/
  cup_quad_cap_eq_zero : ∀ g j k, j + k + 2 < N → (cup j * up * down * cap k) g g = 0

namespace CurlEntries

variable {N : ℕ} {G C₀ C₁ : Type*} [Fintype G] [Fintype C₀] [Fintype C₁] [DecidableEq G]
  [DecidableEq C₀] [DecidableEq C₁] (T : CurlEntries N G C₀ C₁)

/-- The roles of putting in and taking out exchanged. -/
def transpose : CurlEntries N G C₀ C₁ where
  join := T.join
  strand := T.strand
  thick := T.thick
  cupWeight := T.capWeight
  capWeight := T.cupWeight
  upWeight := T.downWeight
  downWeight := T.upWeight
  cup j := (T.cap j).transpose
  cap k := (T.cup k).transpose
  up := T.down.transpose
  down := T.up.transpose
  cup_join j g p := T.cap_join j g p
  cap_join k g p := T.cup_join k g p
  up_join p q := T.down_join p q
  down_join p q := T.up_join p q
  sq_cup_cap g a := by rw [← T.sq_cup_cap g a]; ring
  sq_up_down g a h := by rw [← T.sq_up_down g a h]; ring
  cup_mul_cap_eq_zero g j k h := by
    rw [← Matrix.transpose_mul, Matrix.transpose_apply]
    exact T.cup_mul_cap_eq_zero g k j (by omega)
  cup_quad_cap_eq_zero g j k h := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      Matrix.transpose_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    exact T.cup_quad_cap_eq_zero g k j (by omega)

/-- The sign of a pigment of the circle. -/
noncomputable def circleWeight (g : G) (a : Fin N) : RatFun (Fin N) ℤ :=
  T.cupWeight g a * T.capWeight g a * ∏ i ∈ univ.erase a, diagonal ℤ a i

/-- The sign of a pigment of the circle through the thick curl. -/
noncomputable def thickWeight (g : G) (a : Fin N) : RatFun (Fin N) ℤ :=
  T.cupWeight g a * T.upWeight g a * T.downWeight g a * T.capWeight g a *
    ∏ i ∈ (univ.erase (T.strand g)).erase a, diagonal ℤ a i

/-- The sign of a pigment through the thick curl squares to `1`, for a pigment other than that of
the strand. -/
theorem thickWeight_sq {g : G} {a : Fin N} (h : a ≠ T.strand g) :
    T.thickWeight g a ^ 2 = 1 := by
  have hd : diagonal ℤ a (T.strand g) ≠ 0 := diagonal_ne_zero (R := ℤ) h
  have e : ∏ i ∈ univ.erase a, diagonal ℤ a i =
      diagonal ℤ a (T.strand g) * ∏ i ∈ (univ.erase (T.strand g)).erase a, diagonal ℤ a i := by
    rw [Finset.erase_right_comm, Finset.mul_prod_erase _ _ (by simpa using Ne.symm h)]
  have h₁ := T.sq_cup_cap g a
  rw [e] at h₁
  have h₂ := T.sq_up_down g a h
  rw [thickWeight]
  linear_combination (T.cupWeight g a * T.capWeight g a *
    ∏ i ∈ (univ.erase (T.strand g)).erase a, diagonal ℤ a i) ^ 2 * h₂ + h₁

/-- A sum over the colourings of the smoothed curl is a double sum over those without the circle
and the pigment of the circle. -/
theorem sum_join {β : Type*} [AddCommMonoid β] (f : C₀ → β) :
    ∑ z, f z = ∑ g, ∑ a, f (T.join (g, a)) := by
  rw [← Fintype.sum_prod_type', T.join.sum_comp]

/-- A sum over the colourings of the thick curl is a sum over the pairs with a pigment other than
that of the strand. -/
theorem sum_thick {β : Type*} [AddCommMonoid β] (f : C₁ → β) :
    ∑ z, f z = ∑ q, f (T.thick q) :=
  (T.thick.sum_comp f).symm

/-- The entries of putting in a circle and stepping to the thick curl. -/
theorem cup_up_thick (j : ℕ) (g : G) (q : {p : G × Fin N // p.2 ≠ T.strand p.1}) :
    (T.cup j * T.up) g (T.thick q) = if q.1.1 = g then
      varFun q.1.2 ^ j * (T.cupWeight q.1.1 q.1.2 * T.upWeight q.1.1 q.1.2) else 0 := by
  rw [Matrix.mul_apply, ← T.join.sum_comp, Finset.sum_eq_single q.1]
  · rw [T.cup_join, T.up_join, if_pos rfl]
    split_ifs <;> ring
  · exact fun p _ hp => by rw [T.up_join, if_neg (Ne.symm hp), mul_zero]
  · simp

/-- The entries of stepping back and taking the circle out. -/
theorem down_cap_thick (k : ℕ) (g : G) (q : {p : G × Fin N // p.2 ≠ T.strand p.1}) :
    (T.down * T.cap k) (T.thick q) g = if q.1.1 = g then
      varFun q.1.2 ^ k * (T.capWeight q.1.1 q.1.2 * T.downWeight q.1.1 q.1.2) else 0 :=
  (Matrix.transpose_apply (T.down * T.cap k) g (T.thick q)).symm.trans <| by
    rw [Matrix.transpose_mul]
    exact T.transpose.cup_up_thick k g q

/-- **A circle put in and taken out.** -/
theorem cup_mul_cap (j k : ℕ) :
    T.cup j * T.cap k = Matrix.diagonal fun g => signedSum univ (T.circleWeight g) (j + k) := by
  ext g g'
  rw [Matrix.mul_apply, T.sum_join]
  simp only [T.cup_join, T.cap_join, Matrix.diagonal_apply]
  split_ifs with hg
  · subst hg
    rw [Finset.sum_eq_single g (fun h _ hh => by simp [hh]) (by simp), signedSum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [if_true]
    rw [circleWeight, eq_div_iff (Finset.prod_ne_zero_iff.2 fun i hi =>
      diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hi).1.symm)]
    show _ = _ * varFun a ^ (j + k)
    ring
  · exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun a _ => by
      split_ifs with h₁ h₂ <;> simp_all

/-- **A circle put in and taken out through the thick curl.** -/
theorem cup_quad_cap (j k : ℕ) :
    T.cup j * T.up * T.down * T.cap k = Matrix.diagonal fun g =>
      signedSum (univ.erase (T.strand g)) (T.thickWeight g) (j + k) := by
  ext g g'
  rw [Matrix.mul_assoc (T.cup j * T.up), Matrix.mul_apply, T.sum_thick]
  simp only [T.cup_up_thick, T.down_cap_thick, Matrix.diagonal_apply]
  split_ifs with hg
  · subst hg
    rw [← Finset.sum_subtype (univ.filter fun p : G × Fin N => p.2 ≠ T.strand p.1) (by simp)
      (fun p : G × Fin N => (if p.1 = g then varFun p.2 ^ j *
        (T.cupWeight p.1 p.2 * T.upWeight p.1 p.2) else 0) * if p.1 = g then varFun p.2 ^ k *
          (T.capWeight p.1 p.2 * T.downWeight p.1 p.2) else 0),
      Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single g (fun h _ hh => by simp [hh]) (by simp), signedSum,
      ← Finset.sum_filter]
    refine Finset.sum_congr (by ext; simp) fun a ha => ?_
    rw [if_pos rfl, if_pos rfl, thickWeight, eq_div_iff (Finset.prod_ne_zero_iff.2 fun i hi =>
      diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hi).1.symm)]
    show _ = _ * varFun a ^ (j + k)
    ring
  · exact Finset.sum_eq_zero fun q _ => by split_ifs with h₁ h₂ <;> simp_all

/-- The sign of the circle at a colouring. -/
noncomputable def circleSign (g : G) : RatFun (Fin N) ℤ :=
  signedSum univ (T.circleWeight g) (N - 1)

/-- The sign through the thick curl. -/
noncomputable def thickSign (g : G) : RatFun (Fin N) ℤ :=
  signedSum (univ.erase (T.strand g)) (T.thickWeight g) (N - 2)

/-- **One sign for the circle.** -/
theorem circleWeight_eq (g : G) (a : Fin N) : T.circleWeight g a = T.circleSign g := by
  have hN : 0 < N := a.pos
  rw [circleSign, signedSum_eq (c := T.circleWeight g a)
    (fun b hb => signs_eq (fun k hk => ?_) hb (Finset.mem_univ a)) (by simp; omega),
    if_pos (by simp; omega)]
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have h := T.cup_mul_cap_eq_zero g 0 k (by omega)
  rwa [T.cup_mul_cap, Matrix.diagonal_apply_eq, zero_add] at h

/-- **One sign through the thick curl.** -/
theorem thickWeight_eq {g : G} {a : Fin N} (ha : a ≠ T.strand g) :
    T.thickWeight g a = T.thickSign g := by
  have hmem : a ∈ univ.erase (T.strand g) := Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩
  have hcard : (univ.erase (T.strand g)).card = N - 1 := by simp
  have hN : 1 < N := by
    have := Finset.card_pos.2 ⟨a, hmem⟩
    omega
  rw [thickSign, signedSum_eq (c := T.thickWeight g a)
    (fun b hb => signs_eq (fun k hk => ?_) hb hmem) (by omega), if_pos (by omega)]
  have h := T.cup_quad_cap_eq_zero g 0 k (by omega)
  rwa [T.cup_quad_cap, Matrix.diagonal_apply_eq, zero_add] at h

/-- For `1 ≤ N` the sign of the circle at a colouring squares to `1`. -/
theorem circleSign_sq (hN : 1 ≤ N) (g : G) : T.circleSign g ^ 2 = 1 := by
  rw [← T.circleWeight_eq g ⟨0, hN⟩]
  exact T.sq_cup_cap g _

/-- For `2 ≤ N` the sign through the thick curl squares to `1`. -/
theorem thickSign_sq (hN : 2 ≤ N) (g : G) : T.thickSign g ^ 2 = 1 := by
  obtain ⟨a, ha⟩ : ∃ a, a ≠ T.strand g := by
    have := Fin.nontrivial_iff_two_le.2 hN
    exact exists_ne _
  rw [← T.thickWeight_eq ha]
  exact T.thickWeight_sq ha

/-- The map that carries the sign of the circle. -/
noncomputable def circleOp : Matrix G G (RatFun (Fin N) ℤ) :=
  T.cup 0 * T.cap (N - 1)

/-- The map that carries the sign through the thick curl. -/
noncomputable def thickOp : Matrix G G (RatFun (Fin N) ℤ) :=
  T.cup 0 * T.up * T.down * T.cap (N - 2)

/-- A dot on the strand. -/
noncomputable def dot : Matrix G G (RatFun (Fin N) ℤ) :=
  (-nodalCoeff N (N - 1)) • (1 : Matrix G G (RatFun (Fin N) ℤ)) -
    T.thickOp * (T.cup 0 * T.up * T.down * T.cap (N - 1))

/-- The map carrying the sign of the circle is the diagonal matrix of these signs. -/
theorem circleOp_eq : T.circleOp = Matrix.diagonal T.circleSign := by
  rw [circleOp, T.cup_mul_cap, zero_add]
  rfl

/-- The map carrying the sign through the thick curl is the diagonal matrix of these signs. -/
theorem thickOp_eq : T.thickOp = Matrix.diagonal T.thickSign := by
  rw [thickOp, T.cup_quad_cap, zero_add]
  rfl

/-- Exchanging putting in and taking out keeps the sign map of the circle. -/
theorem circleOp_transpose : T.transpose.circleOp = T.circleOp := by
  show (T.cap 0).transpose * (T.cup (N - 1)).transpose = _
  rw [← Matrix.transpose_mul, T.cup_mul_cap, T.circleOp_eq, Matrix.diagonal_transpose, add_zero]
  rfl

/-- Exchanging putting in and taking out keeps the sign map through the thick curl. -/
theorem thickOp_transpose : T.transpose.thickOp = T.thickOp := by
  show (T.cap 0).transpose * T.down.transpose * T.up.transpose * (T.cup (N - 2)).transpose = _
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, T.cup_quad_cap, T.thickOp_eq, Matrix.diagonal_transpose, add_zero]
  rfl

/-- **Below the top a circle vanishes.** -/
theorem cup_mul_cap_of_lt {j k : ℕ} (h : j + k + 1 < N) : T.cup j * T.cap k = 0 := by
  rw [T.cup_mul_cap, ← Matrix.diagonal_zero]
  refine congrArg _ (funext fun g => ?_)
  rw [signedSum_eq (c := T.circleSign g) (fun a _ => T.circleWeight_eq g a) (by simp; omega),
    if_neg (by simp; omega)]

/-- The sign map of the circle is an involution. -/
theorem circleOp_mul_self (hN : 1 ≤ N) : T.circleOp * T.circleOp = 1 := by
  rw [T.circleOp_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun g => by rw [← T.circleSign_sq hN g, sq])

/-- A dot on the strand is the variable of its pigment. -/
theorem dot_eq (hN : 2 ≤ N) : T.dot = Matrix.diagonal fun g => varFun (T.strand g) := by
  rw [dot, T.thickOp_eq, T.cup_quad_cap, Matrix.diagonal_mul_diagonal,
    Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
  refine congrArg _ (funext fun g => ?_)
  set e := T.strand g
  have hcard : (univ.erase e).card = N - 1 := by simp
  have hsum : signedSum (univ.erase e) (T.thickWeight g) (0 + (N - 1)) =
      T.thickSign g * -(Lagrange.nodal (univ.erase e) (varFun (N := N))).coeff (N - 2) := by
    have hdeg : (Polynomial.X ^ (N - 1) - Lagrange.nodal (univ.erase e) (varFun (N := N))).degree <
        (((univ.erase e).card : ℕ) : WithBot ℕ) := by
      refine lt_of_lt_of_eq (Polynomial.degree_sub_lt_left ?_ ?_ ?_) ?_
      all_goals simp [Lagrange.degree_nodal, Lagrange.nodal_monic.leadingCoeff, hcard,
        Polynomial.X_ne_zero]
    have h := Lagrange.coeff_eq_sum (v := varFun (N := N)) (varFun_injective.injOn) hdeg
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hcard, show N - 1 - 1 = N - 2 by omega,
      if_neg (by omega), zero_sub] at h
    rw [h, signedSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [T.thickWeight_eq (Finset.mem_erase.1 ha).1, Polynomial.eval_sub,
      Lagrange.eval_nodal_at_node ha, sub_zero, Polynomial.eval_pow, Polynomial.eval_X, zero_add,
      mul_div_assoc]
    simp only [varFun_sub]
    rfl
  have hcoeff : (Lagrange.nodal (univ.erase e) (varFun (N := N))).coeff (N - 2) =
      nodalCoeff N (N - 1) + varFun e := by
    rw [coeff_nodal_erase (Finset.mem_univ e), Finset.card_univ, Fintype.card_fin,
      show Finset.Icc (N - 2 + 1) N = {N - 1, N} by ext; simp; omega,
      Finset.sum_pair (by omega), coeff_nodal_univ (by omega), coeff_nodal_univ le_rfl,
      nodalCoeff_self, show N - 1 - (N - 2 + 1) = 0 by omega, show N - (N - 2 + 1) = 1 by omega]
    ring
  rw [hsum, hcoeff]
  linear_combination (nodalCoeff N (N - 1) + varFun e) * T.thickSign_sq hN g

/-- Exchanging putting in and taking out keeps the dot on the strand. -/
theorem dot_transpose (hN : 2 ≤ N) : T.transpose.dot = T.dot := by
  rw [T.dot_eq hN, T.transpose.dot_eq hN]
  rfl

/-- The combination of circles taken out that is dual to `i` dots. -/
noncomputable def capComb (i : ℕ) : Matrix C₀ G (RatFun (Fin N) ℤ) :=
  ∑ m ∈ Finset.Icc (i + 1) N, nodalCoeff N m • T.cap (m - (i + 1))

/-- The combination of circles taken out after the step back that is dual to `i` dots. -/
noncomputable def quadComb (i : ℕ) : Matrix C₁ G (RatFun (Fin N) ℤ) :=
  ∑ p ∈ Finset.Icc (i + 1) (N - 1), ∑ m ∈ Finset.Icc (p + 1) N,
    nodalCoeff N m • (T.down * T.cap (p - (i + 1)) * T.dot ^ (m - (p + 1)))

/-- The entry of the dual combination of circles taken out is a weight times a coefficient of the
nodal polynomial of the other variables. -/
theorem capComb_join (i : ℕ) (p : G × Fin N) (g : G) :
    T.capComb i (T.join p) g = if p.1 = g then
      T.capWeight p.1 p.2 * (Lagrange.nodal (univ.erase p.2) varFun).coeff i else 0 := by
  rw [capComb]
  simp only [Matrix.sum_apply, Matrix.smul_apply, T.cap_join, smul_eq_mul]
  split_ifs with h
  · rw [coeff_nodal_erase (Finset.mem_univ p.2), Finset.card_univ, Fintype.card_fin,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_nodal_univ (Finset.mem_Icc.1 hm).2]
    ring
  · simp

/-- The entry of the dual combination through the thick curl is a weight times a coefficient of
the nodal polynomial of the remaining variables. -/
theorem quadComb_thick (hN : 2 ≤ N) (i : ℕ) (q : {p : G × Fin N // p.2 ≠ T.strand p.1}) (g : G) :
    T.quadComb i (T.thick q) g = if q.1.1 = g then
      T.capWeight q.1.1 q.1.2 * T.downWeight q.1.1 q.1.2 *
        (Lagrange.nodal ((univ.erase (T.strand q.1.1)).erase q.1.2) varFun).coeff i else 0 := by
  rw [quadComb, T.dot_eq hN]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_pow, Matrix.mul_diagonal,
    T.down_cap_thick, Pi.pow_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [coeff_nodal_erase (Finset.mem_erase.2 ⟨q.2, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_nodal_erase (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeff_nodal_univ (Finset.mem_Icc.1 hm).2]
    ring
  · simp

/-- **The identity of the smoothed curl through circles.** -/
theorem sum_capComb_mul_cup (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, T.capComb i * T.circleOp * T.cup i = 1 := by
  ext z z'
  obtain ⟨p, rfl⟩ := T.join.surjective z
  obtain ⟨p', rfl⟩ := T.join.surjective z'
  obtain ⟨g, a⟩ := p
  obtain ⟨g', b⟩ := p'
  rw [T.circleOp_eq]
  simp only [Matrix.sum_apply, Matrix.mul_apply (M := T.capComb _ * _), Matrix.mul_diagonal,
    T.capComb_join, T.cup_join, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases hg : g' = g
  · subst hg
    simp only [true_and, if_true]
    have h := sum_coeff_nodal_erase_mul_pow (Finset.mem_univ a) (Finset.mem_univ b)
    rw [Finset.card_univ, Fintype.card_fin] at h
    calc _ = T.capWeight g' a * T.circleSign g' * T.cupWeight g' b *
          ∑ i ∈ Finset.range N, (Lagrange.nodal (univ.erase a) varFun).coeff i *
            varFun b ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [h]
          split_ifs with hab
          · subst hab
            have hw := T.circleWeight_eq g' a
            rw [circleWeight] at hw
            linear_combination T.circleSign g' * hw + T.circleSign_sq hN g'
          · rw [mul_zero]
  · simp [Ne.symm hg]

/-- **The identity of the thick curl through circles.** -/
theorem sum_quadComb_mul_cup_up (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range (N - 1), T.quadComb i * T.thickOp * (T.cup i * T.up) = 1 := by
  ext z z'
  obtain ⟨p, rfl⟩ := T.thick.surjective z
  obtain ⟨p', rfl⟩ := T.thick.surjective z'
  obtain ⟨⟨g, a⟩, ha⟩ := p
  obtain ⟨⟨g', b⟩, hb⟩ := p'
  rw [T.thickOp_eq]
  simp only [Matrix.sum_apply, Matrix.mul_apply (M := T.quadComb _ * _), Matrix.mul_diagonal,
    T.quadComb_thick hN, T.cup_up_thick, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
    Subtype.mk.injEq, Prod.mk.injEq, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  by_cases hg : g' = g
  · subst hg
    simp only [true_and, if_true]
    have h := sum_coeff_nodal_erase_mul_pow (S := univ.erase (T.strand g'))
      (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩) (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
    calc _ = T.capWeight g' a * T.downWeight g' a * T.thickSign g' *
          (T.cupWeight g' b * T.upWeight g' b) * ∑ i ∈ Finset.range (N - 1),
            (Lagrange.nodal ((univ.erase (T.strand g')).erase a) varFun).coeff i *
              varFun b ^ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [h]
          split_ifs with hab
          · subst hab
            have hw := T.thickWeight_eq ha
            rw [thickWeight] at hw
            linear_combination T.thickSign g' * hw + T.thickSign_sq hN g'
          · rw [mul_zero]
  · simp [Ne.symm hg]

/-- **Circles with dots through the thick curl are dual.** -/
theorem cup_up_mul_quadComb (hN : 2 ≤ N) {k i : ℕ} (hk : k < N - 1) :
    T.cup k * T.up * (T.quadComb i * T.thickOp) =
      if i = k then (1 : Matrix G G (RatFun (Fin N) ℤ)) else 0 := by
  ext g g'
  rw [T.thickOp_eq, Matrix.mul_apply, T.sum_thick]
  simp only [T.cup_up_thick, Matrix.mul_diagonal, T.quadComb_thick hN]
  by_cases hg : g = g'
  · subst hg
    rw [← Finset.sum_subtype (univ.filter fun p : G × Fin N => p.2 ≠ T.strand p.1) (by simp)
      (fun p : G × Fin N => (if p.1 = g then varFun p.2 ^ k *
        (T.cupWeight p.1 p.2 * T.upWeight p.1 p.2) else 0) * ((if p.1 = g then
          T.capWeight p.1 p.2 * T.downWeight p.1 p.2 *
            (Lagrange.nodal ((univ.erase (T.strand p.1)).erase p.2) varFun).coeff i else 0) *
              T.thickSign g)),
      Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single g (fun h _ hh => by simp [hh]) (by simp), ← Finset.sum_filter]
    have h := sum_pow_mul_coeff_nodal_erase (S := univ.erase (T.strand g)) (i := i) (k := k)
      (by simpa using hk)
    rw [show (if i = k then (1 : Matrix G G (RatFun (Fin N) ℤ)) else 0) g g =
      if i = k then 1 else 0 by split_ifs <;> simp, ← h]
    refine Finset.sum_congr (by ext; simp) fun a ha => ?_
    have ha' : a ≠ T.strand g := (Finset.mem_erase.1 ha).1
    have hw := T.thickWeight_eq ha'
    rw [thickWeight] at hw
    rw [if_pos rfl, if_pos rfl, eq_div_iff (Finset.prod_ne_zero_iff.2 fun j hj =>
      diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hj).1.symm)]
    linear_combination (varFun a ^ k *
      (Lagrange.nodal ((univ.erase (T.strand g)).erase a) varFun).coeff i) *
        (T.thickSign g * hw + T.thickSign_sq hN g)
  · refine (Finset.sum_eq_zero fun q _ => ?_).trans ?_
    · split_ifs with h₁ h₂ <;> simp_all
    · split_ifs <;> simp [hg]

/-- The combination of circles put in that is dual to `i` dots. -/
noncomputable def cupComb (i : ℕ) : Matrix G C₀ (RatFun (Fin N) ℤ) :=
  ∑ m ∈ Finset.Icc (i + 1) N, nodalCoeff N m • T.cup (m - (i + 1))

/-- The combination of circles put in before the step that is dual to `i` dots. -/
noncomputable def quadCupComb (i : ℕ) : Matrix G C₁ (RatFun (Fin N) ℤ) :=
  ∑ p ∈ Finset.Icc (i + 1) (N - 1), ∑ m ∈ Finset.Icc (p + 1) N,
    nodalCoeff N m • (T.dot ^ (m - (p + 1)) * (T.cup (p - (i + 1)) * T.up))

/-- The transposed combination of circles taken out is the combination of circles put in. -/
theorem capComb_transpose (i : ℕ) : (T.transpose.capComb i).transpose = T.cupComb i := by
  simp only [capComb, cupComb, Matrix.transpose_sum, Matrix.transpose_smul, transpose,
    Matrix.transpose_transpose]

/-- The transposed combination taken out through the thick curl is the one put in through it. -/
theorem quadComb_transpose (hN : 2 ≤ N) (i : ℕ) :
    (T.transpose.quadComb i).transpose = T.quadCupComb i := by
  simp only [quadComb, quadCupComb, Matrix.transpose_sum, Matrix.transpose_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
  rw [T.dot_transpose hN]
  simp only [transpose, Matrix.transpose_mul, Matrix.transpose_transpose, T.dot_eq hN,
    Matrix.diagonal_pow, Matrix.diagonal_transpose]

/-- The identity of the smoothed curl, the other way round. -/
theorem sum_cap_mul_cupComb (hN : 1 ≤ N) :
    ∑ i ∈ Finset.range N, T.cap i * T.circleOp * T.cupComb i = 1 := by
  have h := congrArg Matrix.transpose (T.transpose.sum_capComb_mul_cup hN)
  rw [Matrix.transpose_sum, Matrix.transpose_one] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [← T.capComb_transpose, T.circleOp_transpose, Matrix.mul_assoc]
  simp only [transpose, Matrix.transpose_mul, Matrix.transpose_transpose, T.circleOp_eq,
    Matrix.diagonal_transpose]

/-- The identity of the thick curl, the other way round. -/
theorem sum_down_cap_mul_quadCupComb (hN : 2 ≤ N) :
    ∑ i ∈ Finset.range (N - 1), T.down * T.cap i * (T.thickOp * T.quadCupComb i) = 1 := by
  have h := congrArg Matrix.transpose (T.transpose.sum_quadComb_mul_cup_up hN)
  rw [Matrix.transpose_sum, Matrix.transpose_one] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [← T.quadComb_transpose hN, T.thickOp_transpose]
  simp only [transpose, Matrix.transpose_mul, Matrix.transpose_transpose, T.thickOp_eq,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- The duality, the other way round. -/
theorem quadCupComb_mul_down_cap (hN : 2 ≤ N) {k i : ℕ} (hk : k < N - 1) :
    T.thickOp * T.quadCupComb i * (T.down * T.cap k) =
      if i = k then (1 : Matrix G G (RatFun (Fin N) ℤ)) else 0 := by
  have h := congrArg Matrix.transpose (T.transpose.cup_up_mul_quadComb hN (i := i) hk)
  rw [T.thickOp_transpose, apply_ite Matrix.transpose, Matrix.transpose_one,
    Matrix.transpose_zero] at h
  rw [← h, ← T.quadComb_transpose hN]
  simp only [transpose, Matrix.transpose_mul, Matrix.transpose_transpose, T.thickOp_eq,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

end CurlEntries

end GlFoam
