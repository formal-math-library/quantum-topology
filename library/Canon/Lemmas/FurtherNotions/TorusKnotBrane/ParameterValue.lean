/-
Values of localisation factors at values of the equivariant parameters in a field.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.Naturality
import Mathlib.Algebra.Algebra.Subalgebra.Prod

/-!
# Values at points of the parameters

An element of `ℚ(s₁, s₂)` that is regular at a point with coordinates in a field `K` has a value
there.  The factors of the vertices and of the edges of torus localisation are regular where the
weights are not zero, and their values are the same factors at the values of the weights.

## Main definitions

* `FurtherNotions.TorusKnotBrane.valueRing s`: the regular elements with their values at `s`.
* `FurtherNotions.TorusKnotBrane.HasValue s x r`: the element `x` is regular at `s` with value `r`.

## Main results

* `FurtherNotions.TorusKnotBrane.HasValue.unique`: the value is unique.
* `FurtherNotions.TorusKnotBrane.HasValue.markedVertexContribution`: the vertices.
* `FurtherNotions.TorusKnotBrane.HasValue.edgeContribution`: the edges.
-/

noncomputable section

open Finset GromovWitten

namespace FurtherNotions.TorusKnotBrane

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The ring of the pairs of an element of `ℚ(s₁, s₂)` that is regular at the point `s` and of its
value there. -/
def valueRing (s : Fin 2 → K) : Subalgebra ℚ (EquivariantField × K) where
  carrier := {x | ∃ f h : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval s h ≠ 0 ∧
    x.1 * algebraMap _ EquivariantField h = algebraMap _ EquivariantField f ∧
      x.2 * MvPolynomial.aeval s h = MvPolynomial.aeval s f}
  mul_mem' := by
    rintro x y ⟨f, h, h0, h1, h2⟩ ⟨f', h', h0', h1', h2'⟩
    refine ⟨f * f', h * h', by simp [h0, h0'], ?_, ?_⟩
    · rw [map_mul, map_mul, ← h1, ← h1', Prod.fst_mul]
      ring
    · rw [map_mul, map_mul, ← h2, ← h2', Prod.snd_mul]
      ring
  add_mem' := by
    rintro x y ⟨f, h, h0, h1, h2⟩ ⟨f', h', h0', h1', h2'⟩
    refine ⟨f * h' + f' * h, h * h', by simp [h0, h0'], ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, ← h1, ← h1', Prod.fst_add]
      ring
    · rw [map_add, map_mul, map_mul, map_mul, ← h2, ← h2', Prod.snd_add]
      ring
  algebraMap_mem' r := by
    refine ⟨MvPolynomial.C r, 1, by simp, ?_, by simp⟩
    rw [map_one, mul_one]
    exact RingHom.congr_fun (RingHom.ext_rat
      ((RingHom.fst EquivariantField K).comp (algebraMap ℚ (EquivariantField × K)))
      ((algebraMap (MvPolynomial (Fin 2) ℚ) EquivariantField).comp MvPolynomial.C)) r

/-- The element `x` is regular at the values `s` of the parameters, with the value `r`. -/
def HasValue (s : Fin 2 → K) (x : EquivariantField) (r : K) : Prop :=
  (x, r) ∈ valueRing s

namespace HasValue

variable {s : Fin 2 → K} {x y : EquivariantField} {r t : K}

/-- **The value is unique.** -/
theorem unique (hr : HasValue s x r) (ht : HasValue s x t) : r = t := by
  obtain ⟨f, h, h0, h1, h2⟩ := hr
  obtain ⟨f', h', h0', h1', h2'⟩ := ht
  have key : f * h' = f' * h := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) EquivariantField
    (by rw [map_mul, map_mul, ← h1, ← h1']; ring)
  have := congrArg (MvPolynomial.aeval s) key
  rw [map_mul, map_mul, ← h2, ← h2'] at this
  exact mul_right_cancel₀ (mul_ne_zero h0 h0') (by linear_combination this)

/-- Values of polynomials in the parameters. -/
theorem polynomial (f : MvPolynomial (Fin 2) ℚ) :
    HasValue s (algebraMap _ EquivariantField f) (MvPolynomial.aeval s f) :=
  ⟨f, 1, by simp, by simp, by simp⟩

/-- Rational constants. -/
theorem rational (q : ℚ) : HasValue s (q : EquivariantField) (algebraMap ℚ K q) := by
  rw [← eq_ratCast (algebraMap ℚ EquivariantField)]
  exact (valueRing s).algebraMap_mem q

/-- Sums. -/
theorem add (hx : HasValue s x r) (hy : HasValue s y t) : HasValue s (x + y) (r + t) :=
  (valueRing s).add_mem hx hy

/-- Products. -/
theorem mul (hx : HasValue s x r) (hy : HasValue s y t) : HasValue s (x * y) (r * t) :=
  (valueRing s).mul_mem hx hy

/-- Negatives. -/
theorem neg (hx : HasValue s x r) : HasValue s (-x) (-r) :=
  (valueRing s).neg_mem hx

/-- Differences. -/
theorem sub (hx : HasValue s x r) (hy : HasValue s y t) : HasValue s (x - y) (r - t) :=
  (valueRing s).sub_mem hx hy

/-- Powers. -/
theorem pow (hx : HasValue s x r) (n : ℕ) : HasValue s (x ^ n) (r ^ n) :=
  (valueRing s).pow_mem hx n

/-- Natural constants. -/
theorem natCast (n : ℕ) : HasValue s n n :=
  natCast_mem (valueRing s) n

/-- Finite sums. -/
theorem sum {ι : Type*} {u : Finset ι} {x : ι → EquivariantField} {r : ι → K}
    (h : ∀ i ∈ u, HasValue s (x i) (r i)) : HasValue s (∑ i ∈ u, x i) (∑ i ∈ u, r i) := by
  have := (valueRing s).sum_mem h
  rwa [show ∑ i ∈ u, (x i, r i) = (∑ i ∈ u, x i, ∑ i ∈ u, r i) from
    Prod.ext Prod.fst_sum Prod.snd_sum] at this

/-- Finite products. -/
theorem prod {ι : Type*} {u : Finset ι} {x : ι → EquivariantField} {r : ι → K}
    (h : ∀ i ∈ u, HasValue s (x i) (r i)) : HasValue s (∏ i ∈ u, x i) (∏ i ∈ u, r i) := by
  have := (valueRing s).prod_mem h
  rwa [show ∏ i ∈ u, (x i, r i) = (∏ i ∈ u, x i, ∏ i ∈ u, r i) from
    Prod.ext Prod.fst_prod Prod.snd_prod] at this

/-- Inverses at values other than zero. -/
theorem inv (hx : HasValue s x r) (hr : r ≠ 0) : HasValue s x⁻¹ r⁻¹ := by
  obtain ⟨f, h, h0, h1, h2⟩ := hx
  dsimp only at h1 h2
  have hf : MvPolynomial.aeval s f ≠ 0 := h2 ▸ mul_ne_zero hr h0
  have hf' : algebraMap _ EquivariantField f ≠ 0 := fun h' => hf (by
    rw [IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) EquivariantField
      (h'.trans (map_zero _).symm), map_zero])
  have hx : x ≠ 0 := fun h' => hf' (by rw [← h1, h', zero_mul])
  refine ⟨h, f, hf, ?_, ?_⟩
  · rw [← h1]
    exact inv_mul_cancel_left₀ hx _
  · rw [← h2]
    exact inv_mul_cancel_left₀ hr _

/-- Quotients. -/
theorem div (hx : HasValue s x r) (hy : HasValue s y t) (ht : t ≠ 0) :
    HasValue s (x / y) (r / t) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hx.mul (hy.inv ht)

/-- Integer powers at values other than zero. -/
theorem zpow (hx : HasValue s x r) (hr : r ≠ 0) : ∀ k : ℤ, HasValue s (x ^ k) (r ^ k)
  | .ofNat n => by simpa using hx.pow n
  | .negSucc n => by simpa using (hx.pow (n + 1)).inv (pow_ne_zero _ hr)

/-- Hodge integrals against the dual Hodge classes of three weights. -/
theorem hodgeIntegral (g : ℕ) (d : Multiset ℕ) {w : Fin 3 → EquivariantField} {w₀ : Fin 3 → K}
    (hw : ∀ i, HasValue s (w i) (w₀ i)) :
    HasValue s (hodgeIntegral g d (∏ i, dualHodgePolynomial g (w i)))
      (GromovWitten.hodgeIntegral g d (∏ i, dualHodgePolynomial g (w₀ i))) := by
  let ω : Fin 3 → valueRing s := fun i => ⟨(w i, w₀ i), hw i⟩
  have h1 := map_hodgeIntegral ((RingHom.fst EquivariantField K).comp (valueRing s).subtype) g d
    (∏ i, dualHodgePolynomial g (ω i))
  have h2 := map_hodgeIntegral ((RingHom.snd EquivariantField K).comp (valueRing s).subtype) g d
    (∏ i, dualHodgePolynomial g (ω i))
  simp only [map_prod, map_dualHodgePolynomial] at h1 h2
  have := (GromovWitten.hodgeIntegral g d (∏ i, dualHodgePolynomial g (ω i))).2
  refine (congrArg₂ (HasValue s) h1 h2).mp ?_
  exact this

/-- **The vertices**, with flags where their parameters are not zero; the two-pointed one of genus
`0` where their sum is not zero. -/
theorem markedVertexContribution (g : ℕ) {w : Fin 3 → EquivariantField} {w₀ : Fin 3 → K}
    (hw : ∀ i, HasValue s (w i) (w₀ i)) (hw₀ : ∀ i, w₀ i ≠ 0) {m : ℕ}
    {z : Fin m → EquivariantField} {z₀ : Fin m → K} (hz : ∀ j, HasValue s (z j) (z₀ j))
    (hz₀ : ∀ j, z₀ j ≠ 0) (hs : g = 0 → m = 2 → ∑ j, z₀ j ≠ 0) (c : Multiset ℕ) :
    HasValue s (markedVertexContribution g w z c)
      (GromovWitten.markedVertexContribution g w₀ z₀ c) := by
  have hp := prod (u := univ) fun i _ => hw i
  have hp₀ : ∏ i, w₀ i ≠ 0 := prod_ne_zero_iff.2 fun i _ => hw₀ i
  have hf : ∀ {N : ℕ} (k : Fin m → Fin N),
      HasValue s (∏ j, (z j)⁻¹ ^ ((k j : ℕ) + 1)) (∏ j, (z₀ j)⁻¹ ^ ((k j : ℕ) + 1)) := fun k =>
    prod fun j _ => ((hz j).inv (hz₀ j)).pow _
  rw [GromovWitten.markedVertexContribution, GromovWitten.markedVertexContribution]
  split_ifs with h1 h2
  · refine (prod fun j _ => hz j).mul ?_
    rw [vertexContribution, vertexContribution]
    split_ifs with h3 h4
    · exact prod fun j _ => ((natCast 1).pow 2).inv (by simp)
    · refine (hp.mul (prod fun j _ => ((hz j).pow 2).inv (pow_ne_zero 2 (hz₀ j)))).div
        (sum fun j _ => (natCast 1).div (hz j) (hz₀ j)) ?_
      obtain ⟨rfl, rfl⟩ := h4
      have h := hs rfl rfl
      rw [Fin.sum_univ_two] at h ⊢
      rw [Nat.cast_one, div_add_div _ _ (hz₀ 0) (hz₀ 1), one_mul, mul_one, add_comm]
      exact div_ne_zero h (mul_ne_zero (hz₀ 0) (hz₀ 1))
    · exact (hp.zpow hp₀ _).mul (sum fun k _ => (prod fun j _ => ((natCast 1).pow _).div
        ((hz j).pow _) (pow_ne_zero _ (hz₀ j))).mul (hodgeIntegral g _ hw))
  · exact prod fun j _ => (hz j).neg.pow _
  · exact (hp.zpow hp₀ _).mul (sum fun k _ => (hf k).mul (hodgeIntegral g _ hw))

/-- The line bundles on the edges, where no weight of a section is zero. -/
theorem lineBundleFactor {u a : EquivariantField} {u₀ a₀ : K} (hu : HasValue s u u₀)
    (ha : HasValue s a a₀) {l : ℤ} {d : ℕ} (hd : 0 < d)
    (h : ∀ j : ℕ, (j : ℤ) ≤ l * d → a₀ - j * u₀ / d ≠ 0) :
    HasValue s (lineBundleFactor u a l d) (GromovWitten.lineBundleFactor u₀ a₀ l d) := by
  have : CharZero K := algebraRat.charZero K
  have hj (j : ℕ) : HasValue s (j * u / d) (j * u₀ / d) :=
    ((natCast j).mul hu).div (natCast d) (Nat.cast_ne_zero.2 hd.ne')
  rw [GromovWitten.lineBundleFactor, GromovWitten.lineBundleFactor]
  split_ifs with hl
  · refine (prod fun j _ => ha.sub (hj j)).inv (prod_ne_zero_iff.2 fun j hj => h j ?_)
    rw [← Int.toNat_of_nonneg hl]
    exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
  · exact prod fun j _ => ha.add (hj j)

/-- **The edges**, where no weight of a section of the normal bundle is zero. -/
theorem edgeContribution {u a b : EquivariantField} {u₀ a₀ b₀ : K} (hu : HasValue s u u₀)
    (ha : HasValue s a a₀) (hb : HasValue s b b₀) (hu₀ : u₀ ≠ 0) {k l : ℤ} {d : ℕ} (hd : 0 < d)
    (hk : ∀ j : ℕ, (j : ℤ) ≤ k * d → a₀ - j * u₀ / d ≠ 0)
    (hl : ∀ j : ℕ, (j : ℤ) ≤ l * d → b₀ - j * u₀ / d ≠ 0) :
    HasValue s (edgeContribution u a b k l d)
      (GromovWitten.edgeContribution u₀ a₀ b₀ k l d) := by
  have : CharZero K := algebraRat.charZero K
  rw [GromovWitten.edgeContribution, GromovWitten.edgeContribution]
  refine ((((natCast d).inv (Nat.cast_ne_zero.2 hd.ne')).mul (HasValue.div ?_ ?_ ?_)).mul
    (hu.lineBundleFactor ha hd hk)).mul (hu.lineBundleFactor hb hd hl)
  · simpa using ((natCast (s := s) 1).neg.pow d).mul ((natCast d).pow (2 * d))
  · exact ((natCast _).pow 2).mul (hu.pow _)
  · exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast d.factorial_ne_zero)) (pow_ne_zero _ hu₀)

end HasValue

end FurtherNotions.TorusKnotBrane
