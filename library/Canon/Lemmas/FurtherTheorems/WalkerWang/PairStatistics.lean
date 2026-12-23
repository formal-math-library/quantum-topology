/-
Fusion and braid statistics of strings from their products.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.BondGauges
import Canon.FurtherTheorems.WalkerWang.Statistics

/-!
# Statistics from the products of strings

The products of two strings are known in terms of the gauges of an edge: strings side by side are
exchanged there, and strings along one path fuse. On junctions with their labels, these gauges are
given by the F-symbols and the R-symbols.

## Main results

* `FurtherTheorems.WalkerWang.hasBraidStatistics_iff`,
  `FurtherTheorems.WalkerWang.hasBraidStatistics_of_edgeExchange`: strings that are exchanged.
* `FurtherTheorems.WalkerWang.hasFusionStatistics_of_bondGauge`: strings that fuse.
-/

-- the sums over junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open FusionTheory FusionTheory.BondPair Matrix

namespace FurtherTheorems.WalkerWang

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {A : Type*} [Ring A]
  [Algebra ℂ A]

/-- A sum over the exchanges of a pair of junctions is one over pairs with the same outer labels. -/
theorem sum_edgeExchange_smul (B : T.Braiding) (σ : Bool) {s t x u : M} (r : Pairs T t s x u)
    (Φ : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → A) :
    ∑ z, edgeExchange B σ true s t (⟨t, r.1, u, r.2.1⟩, ⟨s, x, r.1, r.2.2⟩) z • Φ z =
      ∑ r' : Pairs T s t x u, exchangeGauge B σ t s x u r r' •
        Φ (⟨s, r'.1, u, r'.2.1⟩, ⟨t, x, r'.1, r'.2.2⟩) := by
  obtain ⟨X, k, j⟩ := r
  refine (Fintype.sum_of_injective (fun r' : Pairs T s t x u =>
    pairJunctions (⟨(x, u), r'⟩ : Σ p : M × M, Pairs T s t p.1 p.2))
    (pairJunctions_injective.comp sigma_mk_injective) _ _ (fun z hz => ?_) fun r' => ?_).symm
  · refine (congrArg (· • Φ z) (by_contra fun hne => hz ?_)).trans (zero_smul _ _)
    obtain ⟨⟨D, U⟩, a, b, h₁, h₂⟩ := exists_of_liftBlocks_ne_zero hne
    cases h₁
    exact ⟨b, h₂⟩
  · exact congrArg (· • _) (liftBlocks_apply (K := fun p : M × M => exchangeGauge B σ t s p.1 p.2)
      pairJunctions_injective pairJunctions_injective (x, u) ⟨X, k, j⟩ r').symm

/-- A sum over the fusions of a pair of junctions in one channel is one over junctions with the same
outer labels. -/
theorem sum_bondGauge_smul (B : T.Braiding) (σ : Bool) {s t w x u : M} (r : Pairs T t s x u)
    (i : T.V s t w) (f : ℂ → ℂ) (hf : f 0 = 0) (Φ : (Σ a b c, T.V a b c) → A) :
    ∑ l, f (bondGauge B t s true σ (⟨t, r.1, u, r.2.1⟩, ⟨s, x, r.1, r.2.2⟩) (⟨w, i⟩, l)) • Φ l =
      ∑ l : T.V w x u, f (gaugeAlong B σ t s x u r ⟨w, i, l⟩) • Φ ⟨w, x, u, l⟩ := by
  obtain ⟨X, k, j⟩ := r
  refine (Fintype.sum_of_injective (fun l : T.V w x u => (⟨w, x, u, l⟩ : Σ a b c, T.V a b c))
    (fun l l' h => by cases h; rfl) _ _ (fun l hl => ?_) fun l => ?_).symm
  · refine (congrArg (· • Φ l) ((congrArg f (by_contra fun hne => hl ?_)).trans hf)).trans
      (zero_smul _ _)
    obtain ⟨⟨D, U⟩, a, ⟨w', i', l'⟩, h₁, h₂⟩ := exists_of_liftBlocks_ne_zero hne
    cases h₁
    cases h₂
    exact ⟨l', rfl⟩
  · exact congrArg (f · • _) (liftBlocks_apply (K := fun p : M × M => gaugeAlong B σ t s p.1 p.2)
      pairJunctions_injective fusionJunction_injective (x, u) ⟨X, k, j⟩ ⟨w, i, l⟩).symm

/-- A pair of junctions that do not fit has no fusions. -/
theorem bondGauge_eq_zero (B : T.Braiding) (σ : Bool) {s t : M} {φ : Σ a b, T.V t a b}
    {ψ : Σ a b, T.V s a b} (h : φ.1 ≠ ψ.2.1) (l : (Σ u, T.V s t u) × (Σ a b c, T.V a b c)) :
    bondGauge B t s true σ (⟨t, φ⟩, ⟨s, ψ⟩) l = 0 := by
  refine by_contra fun hne => h ?_
  obtain ⟨⟨x, u⟩, ⟨y, k, j⟩, -, h, -⟩ := exists_of_liftBlocks_ne_zero hne
  cases h
  rfl

/-- A sum over the exchanges of a fused pair is one over its channel. -/
theorem sum_mul_crossBlock (B : T.Braiding) (σ : Bool) {t s x u : M} (f : Fusions T t s x u → ℂ)
    {p : M} (ν' : T.V s t p) (χ : T.V p x u) :
    ∑ l, f l * crossBlock B σ t s x u l ⟨p, ν', χ⟩ =
      ∑ ν, f ⟨p, ν, χ⟩ * B.exchangeMatrix σ t s p ν ν' := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single p, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_eq_single χ]
    · simp [crossBlock]
    · intro χ' hχ
      simp [crossBlock, Matrix.one_apply_ne hχ]
  · intro p' hp
    exact Finset.sum_eq_zero fun y _ => by simp [crossBlock, blockDiagonal'_apply_ne _ _ _ hp]

/-- A sum over the fused pairs to which a fused pair is exchanged is one over its channel. -/
theorem sum_crossBlock_smul (B : T.Braiding) (σ : Bool) {t s x u : M} (f : Fusions T s t x u → A)
    {p : M} (ν : T.V t s p) (χ : T.V p x u) :
    ∑ l, crossBlock B σ t s x u ⟨p, ν, χ⟩ l • f l =
      ∑ ν', B.exchangeMatrix σ t s p ν ν' • f ⟨p, ν', χ⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single p, Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun ν' _ => ?_
    rw [Fintype.sum_eq_single χ]
    · simp [crossBlock]
    · intro χ' hχ
      simp [crossBlock, Matrix.one_apply_ne hχ.symm]
  · intro p' hp
    exact Finset.sum_eq_zero fun y _ => by
      simp [crossBlock, blockDiagonal'_apply_ne _ _ _ hp.symm]

/-- Two matrices that act one after the other act as their product. -/
theorem sum_smul_sum_smul {l m n : Type*} [Fintype m] [Fintype n] (K : Matrix l m ℂ)
    (L : Matrix m n ℂ) (P : n → A) (i : l) :
    ∑ j, K i j • ∑ k, L j k • P k = ∑ k, (K * L) i k • P k := by
  simp only [Finset.smul_sum, ← mul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- The action of a matrix is undone by a left inverse. -/
theorem sum_smul_of_mul_eq_one {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    {K : Matrix l m ℂ} {K' : Matrix m l ℂ} (h : K' * K = 1) {P : l → A} {Q : m → A}
    (hP : ∀ j, P j = ∑ i, K j i • Q i) (i : m) : ∑ j, K' i j • P j = Q i := by
  simp only [hP]
  rw [sum_smul_sum_smul K' K Q i, h]
  simp [Matrix.one_apply, ite_smul]

/-- The product of two joined strings in terms of the gauge of a pair of junctions. -/
theorem joinedOp_eq {t s p x u : M} (W' : (Σ x y, T.V t x y) → A) (W : (Σ x y, T.V s x y) → A)
    (ν : T.V t s p) (χ : T.V p x u) :
    joinedOp W' W ν χ = ∑ r : Pairs T t s x u, (gaugeAgainst T t s x u)ᴴ ⟨p, ν, χ⟩ r •
      (W' ⟨r.1, u, r.2.1⟩ * W ⟨x, r.1, r.2.2⟩) := by
  unfold joinedOp
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [gaugeAgainst, conjTranspose_apply, of_apply, star_star]

/-- The braid statistics in terms of the exchange of a pair of junctions. -/
theorem hasBraidStatistics_iff {B : T.Braiding} {s t : M} {W : (Σ x y, T.V s x y) → A}
    {W' : (Σ x y, T.V t x y) → A} :
    HasBraidStatistics B W W' ↔ ∀ {x y u : M} (j : T.V s x y) (k : T.V t y u),
      W' ⟨y, u, k⟩ * W ⟨x, y, j⟩ = ∑ r, exchangeGauge B true t s x u ⟨y, k, j⟩ r •
        (W ⟨r.1, u, r.2.1⟩ * W' ⟨x, r.1, r.2.2⟩) := by
  have hE (x u : M) : exchangeGauge B true t s x u = gaugeAgainst T t s x u *
      (crossBlock B true t s x u * (gaugeAgainst T s t x u)ᴴ) :=
    Matrix.mul_assoc (gaugeAgainst T t s x u) (crossBlock B true t s x u)
      (gaugeAgainst T s t x u)ᴴ
  have hA (x u : M) : (gaugeAgainst T t s x u)ᴴ * gaugeAgainst T t s x u = 1 :=
    conjTranspose_mul_gaugeAgainst t s x u
  have hA' (x u : M) : gaugeAgainst T t s x u * (gaugeAgainst T t s x u)ᴴ = 1 := by
    have h := exchangeGauge_mul_conjTranspose B true t s x u
    have h' : gaugeAgainst T t s x u * (gaugeAgainst T t s x u)ᴴ * exchangeGauge B true t s x u =
        exchangeGauge B true t s x u := by
      rw [hE, Matrix.mul_assoc, ← Matrix.mul_assoc (gaugeAgainst T t s x u)ᴴ, hA, Matrix.one_mul]
    calc gaugeAgainst T t s x u * (gaugeAgainst T t s x u)ᴴ
        = gaugeAgainst T t s x u * (gaugeAgainst T t s x u)ᴴ *
          (exchangeGauge B true t s x u * (exchangeGauge B true t s x u)ᴴ) := by
          rw [h, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.mul_assoc, h', h]
  have hR {p x u : M} (ν : T.V t s p) (χ : T.V p x u) :
      ∑ ν' : T.V s t p, B.R t s p ν ν' • joinedOp W W' ν' χ =
        ∑ r : Pairs T s t x u,
          (crossBlock B true t s x u * (gaugeAgainst T s t x u)ᴴ) ⟨p, ν, χ⟩ r •
            (W ⟨r.1, u, r.2.1⟩ * W' ⟨x, r.1, r.2.2⟩) := by
    rw [← sum_smul_sum_smul (crossBlock B true t s x u), sum_crossBlock_smul]
    exact Finset.sum_congr rfl fun ν' _ =>
      congrArg (B.R t s p ν ν' • ·) (joinedOp_eq W W' ν' χ)
  have hZ {x u : M} (r : Pairs T t s x u) :
      ∑ f : Fusions T t s x u, gaugeAgainst T t s x u r f •
        ∑ ν' : T.V s t f.1, B.R t s f.1 f.2.1 ν' • joinedOp W W' ν' f.2.2 =
      ∑ r' : Pairs T s t x u, exchangeGauge B true t s x u r r' •
        (W ⟨r'.1, u, r'.2.1⟩ * W' ⟨x, r'.1, r'.2.2⟩) := by
    rw [hE, ← sum_smul_sum_smul (gaugeAgainst T t s x u)]
    exact Finset.sum_congr rfl fun f _ =>
      congrArg (gaugeAgainst T t s x u r f • ·) (hR f.2.1 f.2.2)
  constructor
  · intro h x y u j k
    have hf (f : Fusions T t s x u) :
        ∑ ν' : T.V s t f.1, B.R t s f.1 f.2.1 ν' • joinedOp W W' ν' f.2.2 =
          ∑ r : Pairs T t s x u, (gaugeAgainst T t s x u)ᴴ f r •
            (W' ⟨r.1, u, r.2.1⟩ * W ⟨x, r.1, r.2.2⟩) :=
      (h f.2.1 f.2.2).symm.trans (joinedOp_eq W' W f.2.1 f.2.2)
    have h₁ := sum_smul_of_mul_eq_one (hA' x u) hf (⟨y, k, j⟩ : Pairs T t s x u)
    exact h₁.symm.trans (hZ (⟨y, k, j⟩ : Pairs T t s x u))
  · intro h p x u ν χ
    have hr (r : Pairs T t s x u) : W' ⟨r.1, u, r.2.1⟩ * W ⟨x, r.1, r.2.2⟩ =
        ∑ f : Fusions T t s x u, gaugeAgainst T t s x u r f •
          ∑ ν' : T.V s t f.1, B.R t s f.1 f.2.1 ν' • joinedOp W W' ν' f.2.2 :=
      (h r.2.2 r.2.1).trans (hZ r).symm
    have h₁ := sum_smul_of_mul_eq_one (hA x u) hr (⟨p, ν, χ⟩ : Fusions T t s x u)
    exact (joinedOp_eq W' W ν χ).trans h₁

/-- Two strings that are exchanged by the exchanges of one edge have braid statistics. -/
theorem hasBraidStatistics_of_edgeExchange (B : T.Braiding)
    {W W' : M → (Σ a b c, T.V a b c) → A}
    (h : ∀ s t φ ψ, W' t φ * W s ψ =
      ∑ z, edgeExchange B true true s t (φ, ψ) z • (W s z.1 * W' t z.2)) (s t : M) :
    HasBraidStatistics B (fun ι : Σ x y, T.V s x y => W s ⟨s, ι⟩)
      fun ι : Σ x y, T.V t x y => W' t ⟨t, ι⟩ := by
  rw [hasBraidStatistics_iff]
  intro x y u j k
  exact (h ..).trans (sum_edgeExchange_smul B true (⟨y, k, j⟩ : Pairs T t s x u) fun z =>
    W s z.1 * W' t z.2)

/-- Strings that fuse by the gauges of an edge along the branching have fusion statistics. -/
theorem hasFusionStatistics_of_bondGauge (B : T.Braiding) (σ : Bool)
    {W : M → (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → A}
    (h : ∀ s t κ ι φ ψ, W t κ φ * W s ι ψ = ∑ i : (Σ u, T.V s t u), ∑ l', ∑ l,
      (star (bondGauge B t s true σ (κ, ι) (i, l')) * bondGauge B t s true σ (φ, ψ) (i, l)) •
        W i.1 l' l) :
    HasFusionStatistics fun s κ ι => W s ⟨s, κ⟩ ⟨s, ι⟩ := by
  have hW {s t x y u x' y' u' : M} (j : T.V s x y) (k : T.V t y u) (j' : T.V s x' y')
      (k' : T.V t y' u') :
      W t ⟨t, y', u', k'⟩ ⟨t, y, u, k⟩ * W s ⟨s, x', y', j'⟩ ⟨s, x, y, j⟩ =
        ∑ p, ∑ ν : T.V t s p, ∑ χ' : T.V p x' u', ∑ χ : T.V p x u,
          (T.F t s x' u' ⟨p, ν, χ'⟩ ⟨y', k', j'⟩ * star (T.F t s x u ⟨p, ν, χ⟩ ⟨y, k, j⟩)) •
            W p ⟨p, x', u', χ'⟩ ⟨p, x, u, χ⟩ := by
    have hA {x u : M} (r : Pairs T t s x u) {p : M} (i : T.V s t p) (χ : T.V p x u) :
        gaugeAlong B σ t s x u r ⟨p, i, χ⟩ =
          ∑ ν, star (T.F t s x u ⟨p, ν, χ⟩ r) * B.exchangeMatrix σ t s p ν i := by
      rw [gaugeAlong, Matrix.mul_apply, sum_mul_crossBlock]
      rfl
    have hX {p : M} (ν ν' : T.V t s p) :
        ∑ i, star (B.exchangeMatrix σ t s p ν' i) * B.exchangeMatrix σ t s p ν i =
          if ν = ν' then 1 else 0 := by
      have h := congrFun (congrFun (B.exchangeMatrix_mul_not σ t s p) ν) ν'
      rw [← B.conjTranspose_exchangeMatrix, Matrix.mul_apply, Matrix.one_apply] at h
      simpa only [conjTranspose_apply, mul_comm] using h
    have hG {p : M} (χ' : T.V p x' u') (χ : T.V p x u) :
        ∑ i : T.V s t p, star (gaugeAlong B σ t s x' u' ⟨y', k', j'⟩ ⟨p, i, χ'⟩) *
          gaugeAlong B σ t s x u ⟨y, k, j⟩ ⟨p, i, χ⟩ = ∑ ν : T.V t s p,
            T.F t s x' u' ⟨p, ν, χ'⟩ ⟨y', k', j'⟩ * star (T.F t s x u ⟨p, ν, χ⟩ ⟨y, k, j⟩) := by
      simp only [hA, star_sum, star_mul', star_star, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν' _ => (Finset.sum_comm.trans (Finset.sum_congr rfl
        fun ν _ => (Finset.sum_congr rfl fun i _ => mul_mul_mul_comm ..).trans
          (Finset.mul_sum ..).symm)).trans ?_
      simp only [hX]
      simp
    rw [h, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [mul_smul, ← Finset.smul_sum]
    have hs (i : T.V s t p) (Φ : (Σ a b c, T.V a b c) → A) :=
      sum_bondGauge_smul B σ (⟨y, k, j⟩ : Pairs T t s x u) i id rfl Φ
    have hs' (i : T.V s t p) (Φ : (Σ a b c, T.V a b c) → A) :=
      sum_bondGauge_smul B σ (⟨y', k', j'⟩ : Pairs T t s x' u') i star (star_zero _) Φ
    dsimp only [id] at hs hs'
    simp only [hs, hs']
    simp only [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun χ' _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun χ _ =>
      (Finset.sum_smul ..).symm.trans (congrArg (· • _) (hG χ' χ)))).trans ?_
    simp only [Finset.sum_smul]
    exact (Finset.sum_congr rfl fun χ' _ => Finset.sum_comm).trans Finset.sum_comm
  intro t s p x u ν χ x' y' u' k' j'
  have hA : (gaugeAgainst T t s x u)ᴴ * gaugeAgainst T t s x u = 1 :=
    conjTranspose_mul_gaugeAgainst t s x u
  have hQ (r : Pairs T t s x u) :
      W t ⟨t, y', u', k'⟩ ⟨t, r.1, u, r.2.1⟩ * W s ⟨s, x', y', j'⟩ ⟨s, x, r.1, r.2.2⟩ =
        ∑ f : Fusions T t s x u, gaugeAgainst T t s x u r f • ∑ χ' : T.V f.1 x' u',
          T.F t s x' u' ⟨f.1, f.2.1, χ'⟩ ⟨y', k', j'⟩ •
            W f.1 ⟨f.1, x', u', χ'⟩ ⟨f.1, x, u, f.2.2⟩ := by
    refine (hW r.2.2 r.2.1 j' k').trans ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ν _ =>
      Finset.sum_comm.trans (Finset.sum_congr rfl fun χ _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun χ' _ => ?_
    rw [mul_comm]
    exact mul_smul _ _ _
  have h₁ := sum_smul_of_mul_eq_one hA hQ (⟨p, ν, χ⟩ : Fusions T t s x u)
  rw [joinedOp_eq]
  exact h₁

end FurtherTheorems.WalkerWang
