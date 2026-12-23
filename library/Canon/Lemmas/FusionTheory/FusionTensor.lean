import Canon.FusionTheory.LevinWen
import Canon.Lemmas.FusionTheory.Duality
import Canon.Lemmas.FusionTheory.Examples

/-!
# The fusion tensor of a theory without multiplicities

Without fusion multiplicities the F-symbols of a fusion theory are one tensor `F^{ijm}_{kln}` with
six labels, as Koenig, Kuperberg and Reichardt write it. When it is unitary and has tetrahedral
symmetry, the three corner moves of the Levin–Wen model have the same entries up to the order of the
labels.

## Main definitions

* `FusionTheory.fusionTensor`: the tensor.
* `FusionTheory.HasTetrahedralSymmetry`: its unitarity and symmetry.
* `FusionTheory.cornerEntry`: the factor of a corner of a plaquette.

## Main results

* `FusionTheory.HasTetrahedralSymmetry.sum_moveL`, `sum_moveR`, `sum_moveMid`: the corner moves.
* `FusionTheory.hasTetrahedralSymmetry_fibonacci`: the tensor of the Fibonacci theory is symmetric.
-/

noncomputable section

namespace FusionTheory

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The tensor `F^{ijm}_{kln}` of a theory without fusion multiplicities: the coefficient, for the
fusions of `i`, `j`, `k` into `dual l`, of the tree through `n` in the tree through `dual m`. It is
zero if one of the two trees does not exist. Fusions are adjoint to splittings, so it is the complex
conjugate of an F-symbol. -/
def fusionTensor (i j m k l n : M) : ℂ :=
  ∑ x : T.V i j (T.dual m), ∑ y : T.V (T.dual m) k (T.dual l), ∑ x' : T.V i n (T.dual l),
    ∑ y' : T.V j k n, star (T.F i j k (T.dual l) ⟨T.dual m, x, y⟩ ⟨n, x', y'⟩)

/-- Unitarity and tetrahedral symmetry of the fusion tensor, as in (59) of Koenig, Kuperberg and
Reichardt, *Quantum computation with Turaev–Viro codes*. -/
structure HasTetrahedralSymmetry : Prop where
  star_eq (i j m k l n : M) : star (T.fusionTensor i j m k l n) =
    T.fusionTensor (T.dual i) (T.dual j) (T.dual m) (T.dual k) (T.dual l) (T.dual n)
  swap (i j m k l n : M) : T.fusionTensor i j m k l n = T.fusionTensor j i m l k (T.dual n)
  turn (i j m k l n : M) : T.fusionTensor i j m k l n = T.fusionTensor l k (T.dual m) j i n
  tilt (i j m k l n : M) : T.fusionTensor i j m k l n = T.fusionTensor i m j (T.dual k) n l *
    (√(T.qdim m * T.qdim n / (T.qdim j * T.qdim l)) : ℝ)

variable {T}

/-- The tensor vanishes if one of the two trees does not exist. -/
theorem fusionTensor_eq_zero {i j m k l n : M} (h : IsEmpty (T.V i j (T.dual m)) ∨
    IsEmpty (T.V (T.dual m) k (T.dual l)) ∨ IsEmpty (T.V i n (T.dual l)) ∨ IsEmpty (T.V j k n)) :
    T.fusionTensor i j m k l n = 0 := by
  rcases h with h | h | h | h
  · exact Finset.sum_of_isEmpty _
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_of_isEmpty _
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_of_isEmpty _
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_of_isEmpty _

/-- The tensor at the labels of two trees. -/
theorem fusionTensor_dual (i j m k l n : M) : T.fusionTensor i j (T.dual m) k (T.dual l) n =
    ∑ x : T.V i j m, ∑ y : T.V m k l, ∑ x' : T.V i n l, ∑ y' : T.V j k n,
      star (T.F i j k l ⟨m, x, y⟩ ⟨n, x', y'⟩) := by
  rw [fusionTensor, T.dual_dual, T.dual_dual]

/-- Without multiplicities the tensor is an F-symbol. -/
theorem fusionTensor_eq (hT : ∀ a b c, Subsingleton (T.V a b c)) {i j m k l n : M} (x : T.V i j m)
    (y : T.V m k l) (x' : T.V i n l) (y' : T.V j k n) :
    T.fusionTensor i j (T.dual m) k (T.dual l) n = star (T.F i j k l ⟨m, x, y⟩ ⟨n, x', y'⟩) := by
  have := hT i j m
  have := hT m k l
  have := hT i n l
  have := hT j k n
  rw [fusionTensor_dual, Fintype.sum_subsingleton _ x, Fintype.sum_subsingleton _ y,
    Fintype.sum_subsingleton _ x', Fintype.sum_subsingleton _ y']

/-! ### The corners of a plaquette -/

variable (T) in
/-- The fourth root of a quantum dimension. -/
def dimRoot (a : M) : ℝ :=
  √√(T.qdim a)

variable (T) in
/-- The factor of a corner of a plaquette with a loop `s`. The loop changes the label `h` of the
side before the corner into `h'` and the label `k` of the side after it into `k'`; the third edge
has the label `m`, read towards the corner. -/
def cornerEntry (s m h h' k k' : M) : ℂ :=
  (T.dimRoot k * T.dimRoot h' / (T.dimRoot h * T.dimRoot k') : ℝ) *
    T.fusionTensor m (T.dual k) h (T.dual s) h' (T.dual k')

theorem dimRoot_pos (a : M) : 0 < T.dimRoot a :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (T.qdim_pos a))

theorem dimRoot_dual (a : M) : T.dimRoot (T.dual a) = T.dimRoot a := by
  rw [dimRoot, T.qdim_dual, dimRoot]

theorem dimRoot_one : T.dimRoot T.one = 1 := by
  have h := T.sum_card_V_mul_qdim T.one T.one
  rw [Fintype.sum_eq_single T.one, Fintype.card_eq_one_iff.2 ⟨T.unitR T.one, T.unitR_unique _⟩,
    Nat.cast_one, one_mul, eq_comm, mul_eq_left₀ (T.qdim_pos T.one).ne'] at h
  · rw [dimRoot, h, Real.sqrt_one, Real.sqrt_one]
  · intro c hc
    have : IsEmpty (T.V T.one T.one c) := ⟨fun g => hc (T.vacuum_left _ _ g).symm⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero, zero_mul]

theorem vertexWeight_eq (a b c : M) :
    T.vertexWeight a b c = T.dimRoot a * T.dimRoot b / T.dimRoot c := by
  have ha := (T.qdim_pos a).le
  have hb := (T.qdim_pos b).le
  rw [vertexWeight, Real.sqrt_div (mul_nonneg ha hb), Real.sqrt_mul ha,
    Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
  rfl

theorem sqrt_eq_dimRoot (m n j l : M) : √(T.qdim m * T.qdim n / (T.qdim j * T.qdim l)) =
    (T.dimRoot m * T.dimRoot n / (T.dimRoot j * T.dimRoot l)) ^ 2 := by
  have hm := (T.qdim_pos m).le
  have hn := (T.qdim_pos n).le
  have hj := (T.qdim_pos j).le
  rw [Real.sqrt_div (mul_nonneg hm hn), Real.sqrt_mul hm, Real.sqrt_mul hj, div_pow, mul_pow,
    mul_pow]
  simp only [dimRoot, Real.sq_sqrt (Real.sqrt_nonneg _)]

/-- An entry of a sum of matrices with one entry each. -/
private theorem sum_single_apply {ι m : Type*} [Fintype ι] [DecidableEq m] {A B : ι → Type*}
    [∀ b, Fintype (A b)] [∀ b, Fintype (B b)] (i : (Σ b, A b) → m) (j : (Σ b, B b) → m)
    (hi : Function.Injective i) (hj : Function.Injective j) (f : ∀ b, B b → A b → ℂ) {b : ι}
    (x : B b) (x' : A b) : (∑ b, ∑ x : B b, ∑ x' : A b,
      Matrix.single (i ⟨b, x'⟩) (j ⟨b, x⟩) (f b x x')) (i ⟨b, x'⟩) (j ⟨b, x⟩) = f b x x' := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem x' (Finset.mem_univ _), Matrix.single_apply_same]
  · intro y _ hy
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hy (by simpa using hi h.1)
  · intro y _ hy
    refine Finset.sum_eq_zero fun y' _ => ?_
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hy (by simpa using hj h.2)
  · intro b' _ hb
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => ?_
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun h => hb (congrArg Sigma.fst (hj h.2))

namespace HasTetrahedralSymmetry

variable (hF : T.HasTetrahedralSymmetry)
include hF

/-- Creating a pair of loop labels next to an edge. -/
theorem F_cupRev (hT : ∀ a b c, Subsingleton (T.V a b c)) {s b b' : M} (χ : T.V (T.dual s) b' b)
    (ψ : T.V s b b') : T.F (T.dual s) s b b ⟨T.one, T.cupRev s, T.unitR b⟩ ⟨b', χ, ψ⟩ =
      ((T.dimRoot b' / (T.dimRoot s * T.dimRoot b)) ^ 2 : ℝ) := by
  have h1 : T.dual T.one = T.one := (T.eq_dual_of_V_one (T.unitL T.one)).symm
  have h := fusionTensor_eq hT (T.unitL s) ψ ψ (T.unitR b)
  rw [T.triangle, star_one] at h
  rw [← star_star (T.F _ _ _ _ _ _), ← fusionTensor_eq hT (T.cupRev s) (T.unitR b) χ ψ, hF.swap,
    hF.tilt, h1, T.dual_dual, h, one_mul, sqrt_eq_dimRoot, Complex.star_def, Complex.conj_ofReal,
    dimRoot_one, one_mul, dimRoot_dual, dimRoot_dual]

/-- Reversing the two sides of a corner conjugates its factor. -/
theorem star_cornerEntry (s m h h' k k' : M) :
    star (T.cornerEntry s m h h' k k') = T.cornerEntry s (T.dual m) k k' h h' := by
  have h1 := (T.dimRoot_pos h).ne'
  have h2 := (T.dimRoot_pos h').ne'
  have h3 := (T.dimRoot_pos k).ne'
  have h4 := (T.dimRoot_pos k').ne'
  rw [cornerEntry, cornerEntry, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, hF.star_eq, hF.tilt, sqrt_eq_dimRoot]
  simp only [dimRoot_dual, T.dual_dual]
  rw [← mul_assoc, mul_right_comm, ← Complex.ofReal_mul]
  congr 2
  field_simp

/-- The corner between the first leg and the root. -/
theorem sum_moveL (hT : ∀ a b c, Subsingleton (T.V a b c)) {s a a' b c c' : M} (ψa : T.V s a a')
    (ψc : T.V s c c') : ∑ x' : T.V a' b c', ∑ x : T.V a b c,
      T.moveL s (some ⟨a, a', ψa⟩) (some ⟨c, c', ψc⟩) ⟨a', b, c', x'⟩ ⟨a, b, c, x⟩ =
        T.cornerEntry s (T.dual b) c c' a a' := by
  have h1 := (T.dimRoot_pos a).ne'
  have h2 := (T.dimRoot_pos a').ne'
  have h3 := (T.dimRoot_pos b).ne'
  have h4 := (T.dimRoot_pos c).ne'
  have h5 := (T.dimRoot_pos c').ne'
  have := hT s a a'
  have := hT s c c'
  have e : T.fusionTensor s a (T.dual a') b (T.dual c') c =
      ∑ x' : T.V a' b c', ∑ x : T.V a b c, star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩) := by
    rw [fusionTensor_dual, Fintype.sum_subsingleton _ ψa]
    exact Finset.sum_congr rfl fun _ _ => Fintype.sum_subsingleton _ ψc
  have he : ∀ (x' : T.V a' b c') (x : T.V a b c),
      T.moveL s (some ⟨a, a', ψa⟩) (some ⟨c, c', ψc⟩) ⟨a', b, c', x'⟩ ⟨a, b, c, x⟩ =
        ((T.vertexWeight a b c / T.vertexWeight a' b c' : ℝ) : ℂ) *
          star (T.F s a b c' ⟨a', ψa, x'⟩ ⟨c, ψc, x⟩) := fun x' x => by
    refine sum_single_apply (fun p : Σ b, T.V a' b c' => (⟨a', p.1, c', p.2⟩ : Σ a b c, T.V a b c))
      (fun p : Σ b, T.V a b c => ⟨a, p.1, c, p.2⟩) ?_ ?_ _ x x'
    all_goals
      rintro ⟨b, x⟩ ⟨b', x'⟩ h
      cases h
      rfl
  simp only [he, ← Finset.mul_sum]
  rw [← e, cornerEntry, hF.tilt s, hF.swap s, hF.turn _ s, hF.tilt, mul_assoc,
    ← Complex.ofReal_mul, mul_left_comm, ← Complex.ofReal_mul, mul_comm]
  simp only [vertexWeight_eq, sqrt_eq_dimRoot, dimRoot_dual, T.dual_dual]
  congr 2
  field_simp

/-- The corner between the second leg and the root. -/
theorem sum_moveR (hT : ∀ a b c, Subsingleton (T.V a b c)) {s a b b' c c' : M}
    (χb : T.V b (T.dual s) b') (χc : T.V c (T.dual s) c') :
    ∑ x' : T.V a b' c', ∑ x : T.V a b c,
      T.moveR s (some ⟨b, b', χb⟩) (some ⟨c, c', χc⟩) ⟨a, b', c', x'⟩ ⟨a, b, c, x⟩ =
        T.cornerEntry s (T.dual a) (T.dual b) (T.dual b') (T.dual c) (T.dual c') := by
  have h1 := (T.dimRoot_pos a).ne'
  have h2 := (T.dimRoot_pos b).ne'
  have h3 := (T.dimRoot_pos b').ne'
  have h4 := (T.dimRoot_pos c).ne'
  have h5 := (T.dimRoot_pos c').ne'
  have := hT b (T.dual s) b'
  have := hT c (T.dual s) c'
  have e : star (T.fusionTensor a b (T.dual c) (T.dual s) (T.dual c') b') = ∑ x' : T.V a b' c',
      ∑ x : T.V a b c, T.F a b (T.dual s) c' ⟨c, x, χc⟩ ⟨b', x', χb⟩ := by
    refine Eq.trans ?_ Finset.sum_comm
    rw [fusionTensor_dual, star_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_subsingleton _ χc, star_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Fintype.sum_subsingleton _ χb, star_star]
  have he : ∀ (x' : T.V a b' c') (x : T.V a b c),
      T.moveR s (some ⟨b, b', χb⟩) (some ⟨c, c', χc⟩) ⟨a, b', c', x'⟩ ⟨a, b, c, x⟩ =
        ((T.vertexWeight a b c / T.vertexWeight a b' c' : ℝ) : ℂ) *
          T.F a b (T.dual s) c' ⟨c, x, χc⟩ ⟨b', x', χb⟩ := fun x' x => by
    refine sum_single_apply (fun p : Σ a, T.V a b' c' => (⟨p.1, b', c', p.2⟩ : Σ a b c, T.V a b c))
      (fun p : Σ a, T.V a b c => ⟨p.1, b, c, p.2⟩) ?_ ?_ _ x x'
    all_goals
      rintro ⟨a, x⟩ ⟨a', x'⟩ h
      cases h
      rfl
  simp only [he, ← Finset.mul_sum]
  rw [← e, hF.star_eq, hF.tilt, mul_left_comm, ← Complex.ofReal_mul, mul_comm, cornerEntry]
  simp only [vertexWeight_eq, sqrt_eq_dimRoot, dimRoot_dual, T.dual_dual]
  congr 2
  field_simp

/-- The corner between the two legs. -/
theorem sum_moveMid (hT : ∀ a b c, Subsingleton (T.V a b c)) {s a a' b b' c : M}
    (χa : T.V a (T.dual s) a') (ψb : T.V s b b') : ∑ x' : T.V a' b' c, ∑ x : T.V a b c,
      T.moveMid s (some ⟨a, a', χa⟩) (some ⟨b, b', ψb⟩) ⟨a', b', c, x'⟩ ⟨a, b, c, x⟩ =
        T.cornerEntry s c (T.dual a) (T.dual a') b b' := by
  have h1 := (T.dimRoot_pos a).ne'
  have h2 := (T.dimRoot_pos a').ne'
  have h3 := (T.dimRoot_pos b).ne'
  have h4 := (T.dimRoot_pos b').ne'
  have h5 := (T.dimRoot_pos c).ne'
  have h6 := (T.dimRoot_pos s).ne'
  have := hT a (T.dual s) a'
  have hs : √(T.qdim s) = T.dimRoot s ^ 2 := (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
  have e : T.fusionTensor a (T.dual s) (T.dual a') b' (T.dual c) b = ∑ x' : T.V a' b' c,
      ∑ x : T.V a b c, ∑ χ : T.V (T.dual s) b' b,
        star (T.F a (T.dual s) b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩) := by
    rw [fusionTensor_dual, Fintype.sum_subsingleton _ χa]
  have he : ∀ (x' : T.V a' b' c) (x : T.V a b c),
      T.moveMid s (some ⟨a, a', χa⟩) (some ⟨b, b', ψb⟩) ⟨a', b', c, x'⟩ ⟨a, b, c, x⟩ =
        ((T.vertexWeight a b c / T.vertexWeight a' b' c * √(T.qdim s) *
          (T.dimRoot b' / (T.dimRoot s * T.dimRoot b)) ^ 2 : ℝ) : ℂ) *
            ∑ χ : T.V (T.dual s) b' b,
              star (T.F a (T.dual s) b' c ⟨a', χa, x'⟩ ⟨b, x, χ⟩) := fun x' x => by
    refine (sum_single_apply
      (fun p : Σ c, T.V a' b' c => (⟨a', b', p.1, p.2⟩ : Σ a b c, T.V a b c))
      (fun p : Σ c, T.V a b c => ⟨a, b, p.1, p.2⟩) ?_ ?_ _ x x').trans ?_
    · rintro ⟨a, x⟩ ⟨a', x'⟩ h
      cases h
      rfl
    · rintro ⟨a, x⟩ ⟨a', x'⟩ h
      cases h
      rfl
    · simp only [hF.F_cupRev hT, ← Finset.mul_sum]
      rw [← mul_assoc, ← Complex.ofReal_mul]
  simp only [he, ← Finset.mul_sum]
  rw [← e, cornerEntry, hF.turn c, hF.swap _ (T.dual s), hF.tilt, hF.swap, mul_left_comm,
    ← Complex.ofReal_mul, mul_comm, hs]
  simp only [vertexWeight_eq, sqrt_eq_dimRoot, dimRoot_dual, T.dual_dual]
  congr 2
  field_simp

end HasTetrahedralSymmetry

/-! ### The Fibonacci theory -/

theorem fusionTensor_fibonacci (i j m k l n : Bool) :
    fibonacci.fusionTensor i j m k l n = Anyon.fibF i j k l m n := by
  have hs : star (Anyon.fibF i j k l m n) = Anyon.fibF i j k l m n := by
    unfold Anyon.fibF
    split_ifs <;> simp [Complex.conj_ofReal]
  by_cases h : Anyon.fibN i j m ∧ Anyon.fibN m k l ∧ Anyon.fibN j k n ∧ Anyon.fibN i n l
  · exact (fusionTensor_eq (T := fibonacci) (fun _ _ _ => inferInstance) ⟨h.1⟩ ⟨h.2.1⟩ ⟨h.2.2.2⟩
      ⟨h.2.2.1⟩).trans hs
  · rw [Anyon.fibF, if_neg h]
    refine fusionTensor_eq_zero ?_
    simp only [← not_nonempty_iff, nonempty_V_fibonacci_iff, dual_fibonacci]
    tauto

theorem hasTetrahedralSymmetry_fibonacci : fibonacci.HasTetrahedralSymmetry where
  star_eq i j m k l n := by
    simp only [fusionTensor_fibonacci, dual_fibonacci, Anyon.fibF]
    split_ifs <;> simp [Complex.conj_ofReal]
  swap i j m k l n := by
    simp only [fusionTensor_fibonacci, dual_fibonacci, Anyon.fibF]
    cases i <;> cases j <;> cases m <;> cases k <;> cases l <;> cases n <;> simp [Anyon.fibN]
  turn i j m k l n := by
    simp only [fusionTensor_fibonacci, dual_fibonacci, Anyon.fibF]
    cases i <;> cases j <;> cases m <;> cases k <;> cases l <;> cases n <;> simp [Anyon.fibN]
  tilt i j m k l n := by
    obtain ⟨r, hr, h⟩ : ∃ r : ℝ, 0 < r ∧ Real.goldenRatio = r ^ 2 :=
      ⟨√Real.goldenRatio, Real.sqrt_pos.2 Real.goldenRatio_pos,
        (Real.sq_sqrt Real.goldenRatio_pos.le).symm⟩
    have h1 (a : Bool) : 0 ≤ (if a then r ^ 2 else 1 : ℝ) := by split_ifs <;> positivity
    have h2 : √(r ^ 2) = r := Real.sqrt_sq hr.le
    have h3 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    simp only [fusionTensor_fibonacci, dual_fibonacci, Anyon.fibF, qdim_fibonacci, h]
    rw [Real.sqrt_div (mul_nonneg (h1 _) (h1 _)), Real.sqrt_mul (h1 _), Real.sqrt_mul (h1 _)]
    cases i <;> cases j <;> cases m <;> cases k <;> cases l <;> cases n <;>
      simp [Anyon.fibN, h2] <;> field_simp

end FusionTheory
