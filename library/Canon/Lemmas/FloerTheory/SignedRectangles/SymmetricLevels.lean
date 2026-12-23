/-
Lemmas only: the labelled counts at the tops of each multiplicity are symmetric up to a sign.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.SignedProduct
import Canon.Lemmas.FloerTheory.SignedRectangles.TruncatedSeries
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Generation

/-!
# Symmetric labelled counts in every multiplicity

Signed counts of each multiplicity with values in labels, the equation of the two cuts at the
tops, and operators of loops given by their counts of each multiplicity become, at each
truncation, a signed product.  Operators whose counts without the basepoint flip one band with a
sign generate from the top.  So in every multiplicity the labelled counts `f` at the last two
tops satisfy `f (1 - k) = s * f k`, over any commutative ring.

## Main definitions

* `FloerTheory.SignedRectangles.IsFlipped`: counts that flip one band at a time with units.

## Main results

* `FloerTheory.SignedRectangles.IsFlipped.generates`: they generate at each truncation.
* `FloerTheory.SignedRectangles.IsSymmetricInput.reflect`: the symmetry in every multiplicity.
-/

open FloerAnalysis.FlavourLevels (convolve)
open FloerAnalysis.Surgery.Plus (Generates generates_of_flips eq_top_of_flips_of_dvd)
open scoped Polynomial Matrix

noncomputable section

namespace FloerTheory.SignedRectangles

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The matrices of the counts in `R[X]/(X ^ (L + 1))`. -/
abbrev levelMatrix {G G' : Type*} (L : ℕ) (E : G → G' → ℤ → R) :
    Matrix G G' (AdjoinRoot ((Polynomial.X : R[X]) ^ (L + 1))) :=
  Matrix.of fun x y => truncSum (AdjoinRoot.of _) (AdjoinRoot.root _) L (E x y)

/-- A series that is not zero has a value that is not zero. -/
theorem exists_ne_zero_of_truncSum {R' : Type*} [CommRing R'] {φ : R →+* R'} {x : R'} {L : ℕ}
    {a : ℤ → R} (h : truncSum φ x L a ≠ 0) : ∃ n, a n ≠ 0 := by
  by_contra! h0
  exact h (by rw [show a = 0 from funext h0, truncSum_zero])

/-- Modulo the variable a series is its value at zero. -/
theorem dvd_truncSum_sub {R' : Type*} [CommRing R'] (φ : R →+* R') (x : R') (L : ℕ)
    (a : ℤ → R) : x ∣ truncSum φ x L a - φ (a 0) := by
  rw [truncSum, Finset.sum_range_succ', pow_zero, mul_one, Nat.cast_zero, add_sub_cancel_right]
  exact Finset.dvd_sum fun n _ => Dvd.intro_left _ (by rw [pow_succ, mul_assoc])

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Counts that stay in a sector, raise a height without the basepoint and, for every generator
of the sector but the top, send one of lower height to exactly that generator with a unit. -/
structure IsFlipped (E : ι → G → G → ℤ → R) (D : G → ℕ) (top : G) (s : Set G) : Prop where
  /-- The top is in the sector. -/
  top_mem : top ∈ s
  /-- Nothing leaves the sector. -/
  closed : ∀ i, ∀ x ∈ s, ∀ y ∉ s, ∀ n, E i x y n = 0
  /-- Without the basepoint the height rises. -/
  raise : ∀ i, ∀ y ∈ s, ∀ x, D x ≤ D y → E i y x 0 = 0
  /-- Each generator but the top is a flip, with a unit. -/
  flip : ∀ x ∈ s, x ≠ top → ∃ i, ∃ y ∈ s, D x = D y + 1 ∧
    ∃ u : Rˣ, ∀ x', E i y x' 0 = if x' = x then (u : R) else 0

variable {E : ι → G → G → ℤ → R} {D : G → ℕ} {top : G} {s : Set G}

omit [Fintype G] in
/-- The scaled operators raise and flip modulo the variable. -/
theorem IsFlipped.dvd (h : IsFlipped E D top s) (L : ℕ) :
    (∀ i : ι × Rˣ, ∀ y ∈ s, ∀ x, D x ≤ D y → AdjoinRoot.root ((Polynomial.X : R[X]) ^ (L + 1)) ∣
        (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (L + 1)) (i.2 : R) • levelMatrix L (E i.1)) y x) ∧
      ∀ x ∈ s, x ≠ top → ∃ i : ι × Rˣ, ∃ y ∈ s, D x = D y + 1 ∧
        ∀ x', AdjoinRoot.root ((Polynomial.X : R[X]) ^ (L + 1)) ∣
          (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (L + 1)) (i.2 : R) • levelMatrix L (E i.1)) y
            x' - if x' = x then 1 else 0 := by
  constructor
  · intro i y hy x hle
    have := dvd_truncSum_sub (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (L + 1)))
      (AdjoinRoot.root _) L (E i.1 y x)
    rw [h.raise i.1 y hy x hle, map_zero, sub_zero] at this
    exact this.mul_left _
  · intro x hx hne
    obtain ⟨i, y, hy, hD, u, hu⟩ := h.flip x hx hne
    refine ⟨(i, u⁻¹), y, hy, hD, fun x' => ?_⟩
    have := (dvd_truncSum_sub (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (L + 1)))
      (AdjoinRoot.root _) L (E i y x')).mul_left (AdjoinRoot.of _ ((u⁻¹ : Rˣ) : R))
    rw [mul_sub, ← map_mul, hu, mul_ite, Units.inv_mul, mul_zero, apply_ite (AdjoinRoot.of _),
      map_one, map_zero] at this
    exact this

/-- **They generate from the top** at each truncation. -/
theorem IsFlipped.generates (h : IsFlipped E D top s) (L : ℕ) :
    Generates (fun i => levelMatrix L (E i)) {top} s := by
  obtain ⟨hraise, hflip⟩ := h.dvd L
  intro p hp hinv
  refine generates_of_flips ⟨L + 1, root_pow_eq_zero R L⟩ D h.top_mem
    (E := fun i : ι × Rˣ => AdjoinRoot.of ((Polynomial.X : R[X]) ^ (L + 1)) (i.2 : R) •
      levelMatrix L (E i.1))
    (fun i x hx y hy => ?_) hraise hflip p hp fun i v hv => ?_
  · rw [Matrix.smul_apply, levelMatrix, Matrix.of_apply,
      show E i.1 x y = 0 from funext (h.closed i.1 x hx y hy), truncSum_zero, smul_zero]
  · rw [Matrix.vecMul_smul]
    exact p.smul_mem _ (hinv i.1 v hv)

/-- **A vector with a unit at the top generates** when the top is the only one of height zero. -/
theorem IsFlipped.eq_top (h : IsFlipped E D top Set.univ) (L : ℕ) (htop : D top = 0)
    (hmin : ∀ x, D x = 0 → x = top) {a : G → ℤ → R} (hunit : IsUnit (a top 0))
    {p : Submodule (AdjoinRoot ((Polynomial.X : R[X]) ^ (L + 1)))
      (G → AdjoinRoot ((Polynomial.X : R[X]) ^ (L + 1)))}
    (hv : (fun x => truncSum (AdjoinRoot.of _) (AdjoinRoot.root _) L (a x)) ∈ p)
    (hinv : ∀ i, ∀ z ∈ p, z ᵥ* levelMatrix L (E i) ∈ p) : p = ⊤ := by
  obtain ⟨hraise, hflip⟩ := h.dvd L
  obtain ⟨u, hu⟩ := hunit
  refine eq_top_of_flips_of_dvd ⟨L + 1, root_pow_eq_zero R L⟩ D htop hmin
    (E := fun i : ι × Rˣ => AdjoinRoot.of ((Polynomial.X : R[X]) ^ (L + 1)) (i.2 : R) •
      levelMatrix L (E i.1))
    (fun i y => hraise i y (Set.mem_univ y))
    (fun x hx => (hflip x (Set.mem_univ x) hx).imp fun i ⟨y, _, hy⟩ => ⟨y, hy⟩)
    (p.smul_mem (AdjoinRoot.of _ ((u⁻¹ : Rˣ) : R)) hv) ?_ fun i v hv => ?_
  · have := (dvd_truncSum_sub (AdjoinRoot.of ((Polynomial.X : R[X]) ^ (L + 1)))
      (AdjoinRoot.root _) L (a top)).mul_left (AdjoinRoot.of _ ((u⁻¹ : Rˣ) : R))
    rw [mul_sub, ← map_mul, ← hu, Units.inv_mul, map_one] at this
    exact this
  · rw [Matrix.vecMul_smul]
    exact p.smul_mem _ (hinv i.1 v hv)

universe v

variable {N W X : Type v} [Fintype N] [DecidableEq N] [Fintype W] [DecidableEq W] [Fintype X]
  [DecidableEq X] (EN : ι → N → N → ℤ → R) (EW : ι → W → W → ℤ → R) (EX : ι → X → X → ℤ → R)
  (T₁ : X → ℤ → AddMonoidAlgebra R (ℤ × ℤ)) (T₂ : X → W → ℤ → AddMonoidAlgebra R (ℤ × ℤ))
  (T₃ : N → ℤ → AddMonoidAlgebra R (ℤ × ℤ)) (T₄ : N → W → ℤ → AddMonoidAlgebra R (ℤ × ℤ))
  (N₀ : Set N) (W₀ : Set W) (X₀ : Set X) (θN : N) (θW : W) (xe xo : X) (D₁ D₂ : X → ℤ)
  (hN : N → ℕ) (hW : W → ℕ) (hX : X → ℕ) (k₀ l₀ : ℤ) (μ σ₀ : Rˣ) (s : R) (L : ℕ)

/-- What is used of the counts of each multiplicity: the equation of the two cuts up to `L`,
anticommuting
operators that pass through the labelled maps up to a sign and flip bands with units, parities,
the lines of the labels, and the counts at the labels next to the base. -/
structure IsSymmetricInput : Prop where
  /-- The two cuts of a rectangle in each multiplicity up to `L`. -/
  assoc : ∀ v n, n ≤ (L : ℤ) → convolve (fun _ : Unit => T₁) T₂ () v n +
    AddMonoidAlgebra.single 0 (μ : R) * convolve (fun _ : Unit => T₃) T₄ () v n = 0
  /-- The operators of the first pair anticommute. -/
  anticomm_N : ∀ i j x z n, convolve (EN i) (EN j) x z n + convolve (EN j) (EN i) x z n = 0
  /-- The operators of the second pair anticommute. -/
  anticomm_W : ∀ i j x z n, convolve (EW i) (EW j) x z n + convolve (EW j) (EW i) x z n = 0
  /-- The operators of the third pair anticommute. -/
  anticomm_X : ∀ i j x z n, convolve (EX i) (EX j) x z n + convolve (EX j) (EX i) x z n = 0
  /-- They exchange the parities of the first pair. -/
  odd_N : ∀ i q q' n, EN i q q' n ≠ 0 → (q ∈ N₀ ↔ q' ∉ N₀)
  /-- They exchange the parities of the second pair. -/
  odd_W : ∀ i v v' n, EW i v v' n ≠ 0 → (v ∈ W₀ ↔ v' ∉ W₀)
  /-- They exchange the parities of the third pair. -/
  odd_X : ∀ i p p' n, EX i p p' n ≠ 0 → (p ∈ X₀ ↔ p' ∉ X₀)
  /-- The triangles at the first two tops are even. -/
  even₁ : ∀ p n, T₁ p n ≠ 0 → p ∈ X₀
  /-- The maps of the second kind keep the parities. -/
  even₂ : ∀ p v n, T₂ p v n ≠ 0 → (p ∈ X₀ ↔ v ∈ W₀)
  /-- The triangles at the last two tops are even. -/
  even₃ : ∀ q n, T₃ q n ≠ 0 → q ∈ N₀
  /-- The maps of the fourth kind keep the parities. -/
  even₄ : ∀ q v n, T₄ q v n ≠ 0 → (q ∈ N₀ ↔ v ∈ W₀)
  /-- The tops are even. -/
  mem_tops : θN ∈ N₀ ∧ θW ∈ W₀ ∧ xe ∈ X₀ ∧ xo ∈ X₀
  /-- The operators pass through the labelled maps of the second kind up to a sign. -/
  comm₂ : ∃ ε : R, ε * ε = 1 ∧ ∀ i p v lab n,
    convolve (EX i) (fun p' v m => (T₂ p' v m).coeff lab) p v n =
      ε * convolve (fun p v' m => (T₂ p v' m).coeff lab) (EW i) p v n
  /-- The operators pass through the labelled maps of the fourth kind up to a sign. -/
  comm₄ : ∃ ε : R, ε * ε = 1 ∧ ∀ i q v lab n,
    convolve (EN i) (fun q' v m => (T₄ q' v m).coeff lab) q v n =
      ε * convolve (fun q v' m => (T₄ q v' m).coeff lab) (EW i) q v n
  /-- The operators of the third pair keep the lines of the labels. -/
  lines_X : ∀ i p p' n, EX i p p' n ≠ 0 → D₁ p' = D₁ p ∧ D₂ p' = D₂ p
  /-- The operators of the first pair flip from the top. -/
  flipped_N : IsFlipped EN hN θN Set.univ
  /-- The operators of the second pair flip from the top. -/
  flipped_W : IsFlipped EW hW θW Set.univ
  /-- The top of the second pair is the only one of height zero. -/
  height_W : ∀ v, hW v = 0 ↔ v = θW
  /-- The even sector flips from its top. -/
  flipped_even : IsFlipped EX hX xe {p | Even (D₁ p + D₂ p)}
  /-- The odd sector flips from its top. -/
  flipped_odd : IsFlipped EX hX xo {p | ¬ Even (D₁ p + D₂ p)}
  /-- The line of the first kind. -/
  line₁ : ∀ p n e, (T₁ p n).coeff e ≠ 0 → e.1 - e.2 = D₁ p
  /-- The line of the second kind. -/
  line₂ : ∀ p v n e, (T₂ p v n).coeff e ≠ 0 → e.1 + e.2 = D₂ p
  /-- The third kind has no second label. -/
  line₃ : ∀ q n e, (T₃ q n).coeff e ≠ 0 → e.2 = 0
  /-- The fourth kind has no first label. -/
  line₄ : ∀ q v n e, (T₄ q v n).coeff e ≠ 0 → e.1 = 0
  /-- The sign of the two labels next to the base. -/
  sign_sq : s * s = 1
  /-- At the base the product is a unit times the top, in multiplicity zero. -/
  product_base : ∀ q n, (T₃ q n).coeff (k₀, 0) = if q = θN ∧ n = 0 then (σ₀ : R) else 0
  /-- Next to the base it is that times the sign. -/
  product_next : ∀ q n, (T₃ q n).coeff (k₀ + 1, 0) = s * (T₃ q n).coeff (k₀, 0)
  /-- The auxiliary map next to the base has a unit from top to top. -/
  map_base : ∀ j, j = l₀ ∨ j = l₀ + 1 → IsUnit ((T₄ θN θW 0).coeff (0, j))
  /-- The two standard pairs have equally many generators. -/
  card_eq : Fintype.card N = Fintype.card W

variable {EN EW EX T₁ T₂ T₃ T₄ N₀ W₀ X₀ θN θW xe xo D₁ D₂ hN hW hX k₀ l₀ μ σ₀ s L}

/-- **In every multiplicity up to `L` the labelled counts at the tops are symmetric up to the
sign.** -/
theorem IsSymmetricInput.reflect (h : IsSymmetricInput EN EW EX T₁ T₂ T₃ T₄ N₀ W₀ X₀ θN θW xe xo
      D₁ D₂ hN hW hX k₀ l₀ μ σ₀ s L) (k : ℤ) (q : N) {n : ℕ} (hn : n ≤ L) :
    (T₃ q n).coeff (k₀ + (1 - k), 0) = s * (T₃ q n).coeff (k₀ + k, 0) := by
  obtain ⟨ε₂, hε₂, comm₂⟩ := h.comm₂
  obtain ⟨ε₄, hε₄, comm₄⟩ := h.comm₄
  set φ := AdjoinRoot.of ((Polynomial.X : R[X]) ^ (n + 1))
  set r := AdjoinRoot.root ((Polynomial.X : R[X]) ^ (n + 1))
  have hr : r ^ (n + 1) = 0 := root_pow_eq_zero R n
  have hr' : (AddMonoidAlgebra.single (0 : ℤ × ℤ) r) ^ (n + 1) = 0 := by
    rw [AddMonoidAlgebra.single_pow, hr, AddMonoidAlgebra.single_zero]
  let S : (ℤ → AddMonoidAlgebra R (ℤ × ℤ)) → AddMonoidAlgebra _ (ℤ × ℤ) :=
    truncSum (AddMonoidAlgebra.mapRingHom (ℤ × ℤ) φ) (AddMonoidAlgebra.single 0 r) n
  have hS : ∀ a e, (S a).coeff e = truncSum φ r n fun m => (a m).coeff e :=
    coeff_truncSum_labelled
  have hne : ∀ a e, (S a).coeff e ≠ 0 → ∃ m, (a m).coeff e ≠ 0 := fun a e he => by
    rw [hS] at he
    exact exists_ne_zero_of_truncSum he
  have anti : ∀ {H : Type v} [Fintype H] (E : ι → H → H → ℤ → R),
      (∀ i j x z m, convolve (E i) (E j) x z m + convolve (E j) (E i) x z m = 0) →
      ∀ i j, levelMatrix n (E i) * levelMatrix n (E j) =
        -(levelMatrix n (E j) * levelMatrix n (E i)) := fun E hE i j => Matrix.ext fun x z => by
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.of_apply]
    rw [sum_truncSum_mul hr (E i) (E j), sum_truncSum_mul hr (E j) (E i),
      eq_neg_iff_add_eq_zero, ← truncSum_add,
      show convolve (E i) (E j) x z + convolve (E j) (E i) x z = 0 from funext (hE i j x z),
      truncSum_zero]
  have comm : ∀ {H H' K : Type v} [Fintype H] [Fintype K] (a : H' → H → ℤ → R)
      (b : H → W → ℤ → R) (c : H' → K → ℤ → R) (d : K → W → ℤ → R) (ε : R) (x : H') (v : W),
      (∀ m, convolve a b x v m = ε * convolve c d x v m) →
      ∑ y, truncSum φ r n (a x y) * truncSum φ r n (b y v) =
        φ ε * ∑ y, truncSum φ r n (c x y) * truncSum φ r n (d y v) :=
    fun a b c d ε x v he => by
    rw [sum_truncSum_mul hr, sum_truncSum_mul hr, ← truncSum_const_mul]
    exact truncSum_congr fun m _ => he m
  have key : IsSignedProduct (fun i => levelMatrix n (EN i)) (fun i => levelMatrix n (EW i))
      (fun i => levelMatrix n (EX i)) (fun p => S (T₁ p)) (fun p v => S (T₂ p v))
      (fun q => S (T₃ q)) (fun q v => S (T₄ q v)) N₀ W₀ X₀ θN θW xe xo D₁ D₂ k₀ l₀
      (Units.map φ.toMonoidHom μ) (Units.map φ.toMonoidHom σ₀) (φ s) :=
    { assoc := fun v => by
        simp only [S]
        rw [sum_truncSum_mul hr' (fun _ : Unit => T₁) T₂ () v,
          sum_truncSum_mul hr' (fun _ : Unit => T₃) T₄ () v,
          mul_comm _ (AddMonoidAlgebra.single _ _)]
        have e : AddMonoidAlgebra.single (0 : ℤ × ℤ) (φ (μ : R)) =
            AddMonoidAlgebra.mapRingHom (ℤ × ℤ) φ (AddMonoidAlgebra.single 0 (μ : R)) := by
          simp
        rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, e,
          ← truncSum_const_mul, ← truncSum_add]
        exact (truncSum_congr fun m hm => h.assoc v m (by omega)).trans truncSum_zero
      anticomm_N := anti EN h.anticomm_N
      anticomm_W := anti EW h.anticomm_W
      anticomm_X := anti EX h.anticomm_X
      odd_N := fun i a b hab => (exists_ne_zero_of_truncSum hab).elim (h.odd_N i a b)
      odd_W := fun i a b hab => (exists_ne_zero_of_truncSum hab).elim (h.odd_W i a b)
      odd_X := fun i a b hab => (exists_ne_zero_of_truncSum hab).elim (h.odd_X i a b)
      even₁ := fun p hp => (exists_ne_zero_of_truncSum hp).elim (h.even₁ p)
      even₂ := fun p v hp => (exists_ne_zero_of_truncSum hp).elim (h.even₂ p v)
      even₃ := fun q hq => (exists_ne_zero_of_truncSum hq).elim (h.even₃ q)
      even₄ := fun q v hq => (exists_ne_zero_of_truncSum hq).elim (h.even₄ q v)
      mem_N := h.mem_tops.1
      mem_W := h.mem_tops.2.1
      mem_X := h.mem_tops.2.2
      comm₂ := ⟨φ ε₂, by rw [← map_mul, hε₂, map_one], fun i p v lab => by
        simp only [hS, Matrix.of_apply]
        exact comm (EX i) (fun p' v m => (T₂ p' v m).coeff lab)
          (fun p v' m => (T₂ p v' m).coeff lab) (EW i) ε₂ p v (comm₂ i p v lab)⟩
      comm₄ := ⟨φ ε₄, by rw [← map_mul, hε₄, map_one], fun i q v lab => by
        simp only [hS, Matrix.of_apply]
        exact comm (EN i) (fun q' v m => (T₄ q' v m).coeff lab)
          (fun q v' m => (T₄ q v' m).coeff lab) (EW i) ε₄ q v (comm₄ i q v lab)⟩
      lines_X := fun i p p' hp => (exists_ne_zero_of_truncSum hp).elim (h.lines_X i p p')
      generates_N := h.flipped_N.generates n
      generates_W := h.flipped_W.generates n
      generates_even := h.flipped_even.generates n
      generates_odd := h.flipped_odd.generates n
      line₁ := fun p e he => (hne _ e he).elim fun m => h.line₁ p m e
      line₂ := fun p v e he => (hne _ e he).elim fun m => h.line₂ p v m e
      line₃ := fun q e he => (hne _ e he).elim fun m => h.line₃ q m e
      line₄ := fun q v e he => (hne _ e he).elim fun m => h.line₄ q v m e
      sign_sq := by rw [← map_mul, h.sign_sq, map_one]
      product_base := fun q => by
        simp only [hS, h.product_base, truncSum]
        rw [Finset.sum_eq_single 0 (fun m _ hm => by simp [hm]) (by simp)]
        split_ifs with h₁ h₂ h₂ <;> simp_all
      product_next := fun q => by
        simp only [hS, h.product_next, truncSum_const_mul]
      map_base := fun j hj p hp hinv => by
        simp only [hS] at hp
        exact h.flipped_W.eq_top n ((h.height_W θW).2 rfl) (fun v => (h.height_W v).1)
          (h.map_base j hj) hp hinv
      card_eq := h.card_eq }
  have := key.reflect k q
  simp only [hS, ← truncSum_const_mul] at this
  exact eq_of_truncSum_eq this le_rfl

end FloerTheory.SignedRectangles
