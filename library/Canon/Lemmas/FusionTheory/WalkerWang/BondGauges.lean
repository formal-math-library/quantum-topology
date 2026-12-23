import Canon.Lemmas.FusionTheory.WalkerWang.BondPair
import Canon.Lemmas.FusionTheory.WalkerWang.LocalIdentities

/-!
# The gauges of the local identities

The gauges of a pair of junctions on one edge, read on junctions with their labels: the fusion
gauge is the gauge along the edge with the second string outer where the loop runs along the
branching, and the gauge against it with the first string outer where it runs against; the
exchange of two strings is a pass of the pair.

## Main definitions

* `FusionTheory.bondGauge`, `FusionTheory.bondWeight`: the fusion gauge and its weights.
* `FusionTheory.edgeExchange`: the exchange of two strings on an edge.

## Main results

* `FusionTheory.isBondGauge_bondGauge`, `FusionTheory.isExchangeGauge_edgeExchange`.
-/

open Matrix

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

open BondPair

/-! ### Blocks of matrices read through embeddings -/

section Lift

variable {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
  {R C : Type*} [DecidableEq R] [DecidableEq C]

/-- Blocks of matrices as one matrix between larger index types, zero off the blocks. -/
def liftBlocks (e : (Σ i, α i) → R) (f : (Σ i, β i) → C) (K : ∀ i, Matrix (α i) (β i) ℂ) :
    R → C → ℂ :=
  fun r c => ∑ i, ∑ a, ∑ b, if e ⟨i, a⟩ = r ∧ f ⟨i, b⟩ = c then K i a b else 0

variable {e : (Σ i, α i) → R} {f : (Σ i, β i) → C} {K : ∀ i, Matrix (α i) (β i) ℂ}

/-- A non-zero entry of `liftBlocks` lies in one of the blocks. -/
theorem exists_of_liftBlocks_ne_zero {r : R} {c : C} (h : liftBlocks e f K r c ≠ 0) :
    ∃ i a b, e ⟨i, a⟩ = r ∧ f ⟨i, b⟩ = c := by
  obtain ⟨i, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, a, b, (ite_ne_right_iff.1 h).1⟩

variable (he : Function.Injective e) (hf : Function.Injective f)
include he hf

/-- The entries of `liftBlocks` inside a block are those of the block. -/
theorem liftBlocks_apply (i : ι) (a : α i) (b : β i) :
    liftBlocks e f K (e ⟨i, a⟩) (f ⟨i, b⟩) = K i a b := by
  classical
  simp only [liftBlocks, he.eq_iff, hf.eq_iff]
  rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp),
    Finset.sum_eq_single a (fun a' _ ha => ?_) (by simp),
    Finset.sum_eq_single b (fun b' _ hb => ?_) (by simp), if_pos ⟨rfl, rfl⟩]
  · exact if_neg fun h => hb (eq_of_heq (Sigma.mk.inj_iff.1 h.2).2)
  · exact Finset.sum_eq_zero fun b _ => if_neg fun h => ha (eq_of_heq (Sigma.mk.inj_iff.1 h.1).2)
  · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      if_neg fun h => hj (congrArg Sigma.fst h.1)

/-- Blocks with orthonormal columns have orthonormal columns. -/
theorem sum_liftBlocks_col [Fintype R] [∀ i, DecidableEq (β i)] (hK : ∀ i, (K i)ᴴ * K i = 1)
    (i : ι) (b : β i) (c : C) :
    ∑ r, liftBlocks e f K r (f ⟨i, b⟩) * star (liftBlocks e f K r c) =
      if f ⟨i, b⟩ = c then 1 else 0 := by
  classical
  have key : ∀ r, liftBlocks e f K r (f ⟨i, b⟩) ≠ 0 → ∃ a, e ⟨i, a⟩ = r := fun r h => by
    obtain ⟨i', a, b', h₁, h₂⟩ := exists_of_liftBlocks_ne_zero h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (hf h₂)
    exact ⟨a, h₁⟩
  rw [← Fintype.sum_of_injective (fun a => e ⟨i, a⟩) (he.comp sigma_mk_injective)
    (fun a => K i a b * star (liftBlocks e f K (e ⟨i, a⟩) c)) _
    (fun r hr => mul_eq_zero_of_left (not_not.1 fun h => hr (key r h)) _)
    fun a => by rw [liftBlocks_apply he hf]]
  by_cases hc : ∃ b', f ⟨i, b'⟩ = c
  · obtain ⟨b', rfl⟩ := hc
    simp only [liftBlocks_apply he hf, hf.eq_iff, sigma_mk_injective.eq_iff]
    have h := congrFun (congrFun (hK i) b') b
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using h
  · rw [if_neg fun h => hc ⟨b, h⟩]
    refine Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ (star_eq_zero.2 ?_)
    by_contra h
    obtain ⟨i', a', b', h₁, h₂⟩ := exists_of_liftBlocks_ne_zero h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (he h₁)
    exact hc ⟨b', h₂⟩

/-- Blocks with orthonormal rows have orthonormal rows. -/
theorem sum_liftBlocks_row [Fintype C] [∀ i, DecidableEq (α i)] (hK : ∀ i, K i * (K i)ᴴ = 1)
    (i : ι) (a : α i) (r : R) :
    ∑ c, liftBlocks e f K (e ⟨i, a⟩) c * star (liftBlocks e f K r c) =
      if e ⟨i, a⟩ = r then 1 else 0 := by
  classical
  have key : ∀ c, liftBlocks e f K (e ⟨i, a⟩) c ≠ 0 → ∃ b, f ⟨i, b⟩ = c := fun c h => by
    obtain ⟨i', a', b, h₁, h₂⟩ := exists_of_liftBlocks_ne_zero h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (he h₁)
    exact ⟨b, h₂⟩
  rw [← Fintype.sum_of_injective (fun b => f ⟨i, b⟩) (hf.comp sigma_mk_injective)
    (fun b => K i a b * star (liftBlocks e f K r (f ⟨i, b⟩))) _
    (fun c hc => mul_eq_zero_of_left (not_not.1 fun h => hc (key c h)) _)
    fun b => by rw [liftBlocks_apply he hf]]
  by_cases hr : ∃ a', e ⟨i, a'⟩ = r
  · obtain ⟨a', rfl⟩ := hr
    simp only [liftBlocks_apply he hf, he.eq_iff, sigma_mk_injective.eq_iff]
    have h := congrFun (congrFun (hK i) a) a'
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  · rw [if_neg fun h => hr ⟨a, h⟩]
    refine Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ (star_eq_zero.2 ?_)
    by_contra h
    obtain ⟨i', a', b', h₁, h₂⟩ := exists_of_liftBlocks_ne_zero h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (hf h₂)
    exact hr ⟨a', h₁⟩

end Lift

/-! ### Pairs and channels as junctions -/

/-- A pair on an edge as two junctions, the outer one first. -/
def pairJunctions {x y : M} :
    (Σ p : M × M, Pairs T x y p.1 p.2) → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)
  | ⟨(D, U), X, j, k⟩ => (⟨x, X, U, j⟩, ⟨y, D, X, k⟩)

/-- A fused pair on an edge as a channel and one junction. -/
def fusionJunction {t s : M} :
    (Σ p : M × M, Fusions T t s p.1 p.2) → (Σ u, T.V t s u) × (Σ a b c, T.V a b c)
  | ⟨(D, U), w, al, g⟩ => (⟨w, al⟩, ⟨w, D, U, g⟩)

/-- A pair is determined by its two junctions. -/
theorem pairJunctions_injective {x y : M} :
    Function.Injective (pairJunctions (T := T) (x := x) (y := y)) := by
  rintro ⟨⟨D, U⟩, X, j, k⟩ ⟨⟨D', U'⟩, X', j', k'⟩ h
  cases h
  rfl

/-- A fused pair is determined by its channel and junction. -/
theorem fusionJunction_injective {t s : M} :
    Function.Injective (fusionJunction (T := T) (t := t) (s := s)) := by
  rintro ⟨⟨D, U⟩, w, al, g⟩ ⟨⟨D', U'⟩, w', al', g'⟩ h
  cases h
  rfl

variable (B : T.Braiding)

/-- The gauge of a fusion on an edge: the gauge along it in the sheet `h` where the loop runs
along, the gauge against it where the loop runs against. -/
noncomputable def bondGauge : T.BondGauge := fun s t o h =>
  match o with
  | true => liftBlocks pairJunctions fusionJunction fun p => gaugeAlong B h s t p.1 p.2
  | false => liftBlocks (Prod.swap ∘ pairJunctions) fusionJunction fun p =>
      gaugeAgainst T t s p.1 p.2

variable (T) in
/-- The weight of a bent junction. -/
noncomputable def bondWeight (_ : M) (o _ : Bool) (j : Σ a b c, T.V a b c) : ℝ :=
  T.qdim (junctionOld o j) / (T.qdim j.1 * T.qdim (junctionNew o j))

/-- The bending of the bond gauge of a string along the edge is an exchange times the gauge against.
-/
theorem bend_bondGauge_true {s X U : M} (h : Bool) (j : T.V s X U) (k : T.V (T.dual s) U X) :
    (bondGauge B).bend s true h ⟨s, X, U, j⟩ ⟨T.dual s, U, X, k⟩ =
      B.exchangeMatrix h s (T.dual s) T.one (T.cup s) (T.cupRev s) *
        gaugeAgainst T s (T.dual s) U U ⟨X, j, k⟩ ⟨T.one, T.cup s, T.unitR U⟩ :=
  (liftBlocks_apply pairJunctions_injective fusionJunction_injective (U, U)
    (⟨X, j, k⟩ : Pairs T s (T.dual s) U U)
    (⟨T.one, T.cupRev s, T.unitR U⟩ : Fusions T (T.dual s) s U U)).trans
    (gaugeAlong_vacuum B h (T.cupRev s) (T.cup s) j k)

/-- The bending of the bond gauge of a string against the edge is the gauge against. -/
theorem bend_bondGauge_false {s D X : M} (h : Bool) (j : T.V s D X) (k : T.V (T.dual s) X D) :
    (bondGauge B).bend s false h ⟨s, D, X, j⟩ ⟨T.dual s, X, D, k⟩ =
      gaugeAgainst T (T.dual s) s D D ⟨X, k, j⟩ ⟨T.one, T.cupRev s, T.unitR D⟩ :=
  liftBlocks_apply (Prod.swap_injective.comp pairJunctions_injective) fusionJunction_injective
    (D, D) (⟨X, k, j⟩ : Pairs T (T.dual s) s D D)
    (⟨T.one, T.cupRev s, T.unitR D⟩ : Fusions T (T.dual s) s D D)

/-- A non-zero entry of the bond gauge has matching labels at both junctions and channels. -/
theorem labels_bondGauge {s t : M} {o h : Bool} {j k : Σ a b c, T.V a b c} {i : Σ u, T.V t s u}
    {l : Σ a b c, T.V a b c} (hne : bondGauge B s t o h (j, k) (i, l) ≠ 0) :
    j.1 = s ∧ k.1 = t ∧ l.1 = i.1 ∧ junctionOld o j = junctionNew o k ∧
      junctionNew o l = junctionNew o j ∧ junctionOld o l = junctionOld o k := by
  cases o <;>
    obtain ⟨⟨D, U⟩, ⟨X, a, a'⟩, ⟨w, al, g⟩, h₁, h₂⟩ := exists_of_liftBlocks_ne_zero hne <;>
    cases h₁ <;> cases h₂ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The junctions that a bent junction meets. -/
theorem exists_of_bend_bondGauge_ne_zero {s : M} {o h : Bool} {j k : Σ a b c, T.V a b c}
    (hne : (bondGauge B).bend s o h j k ≠ 0) :
    ∃ (b c : M) (v : T.V s b c) (v' : T.V (T.dual s) c b),
      j = ⟨s, b, c, v⟩ ∧ k = ⟨T.dual s, c, b, v'⟩ := by
  obtain ⟨hj, hk, -, h1, -, h3⟩ := labels_bondGauge B hne
  rw [junctionOld_unitJunction] at h3
  obtain ⟨a, b, c, v⟩ := j
  obtain ⟨a', b', c', v'⟩ := k
  obtain rfl : a = s := hj
  obtain rfl : a' = T.dual a := hk
  cases o <;> obtain rfl := h1 <;> obtain rfl := h3 <;> exact ⟨_, _, v, v', rfl, rfl⟩

/-- The bent junctions of a junction have square norm its weight. -/
theorem sum_bend_bondGauge_row (s : M) (o h : Bool) (j j' : Σ a b c, T.V a b c) (hj : j.1 = s)
    (hj' : j'.1 = s) :
    ∑ k, (bondGauge B).bend s o h j k * star ((bondGauge B).bend s o h j' k) =
      if j = j' then (bondWeight T s o h j : ℂ) else 0 := by
  classical
  obtain ⟨a, b, c, v⟩ := j
  obtain rfl : a = s := hj
  rw [← Fintype.sum_of_injective (fun k : T.V (T.dual a) c b =>
      (⟨T.dual a, c, b, k⟩ : Σ a b c, T.V a b c)) (fun k k' h => by cases h; rfl)
    (fun k => (bondGauge B).bend a o h ⟨a, b, c, v⟩ ⟨T.dual a, c, b, k⟩ *
      star ((bondGauge B).bend a o h j' ⟨T.dual a, c, b, k⟩)) _ ?_ fun k => rfl]
  · by_cases hjj : ∃ v', j' = ⟨a, b, c, v'⟩
    · obtain ⟨v', rfl⟩ := hjj
      cases o
      · simp only [bend_bondGauge_false]
        rw [sum_gaugeAgainst_vacuum_outer]
        simp [bondWeight, junctionOld, junctionNew]
      · have hn := norm_exchangeMatrix_one B h (T.cupRev a) (T.cup a)
        simp only [bend_bondGauge_true, star_mul', mul_mul_mul_comm]
        rw [← Finset.mul_sum, sum_gaugeAgainst_vacuum_inner, Complex.star_def, Complex.mul_conj',
          hn]
        simp [bondWeight, junctionOld, junctionNew, T.qdim_dual]
    · rw [if_neg fun e => hjj ⟨v, e.symm⟩]
      refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (star_eq_zero.2 ?_)
      by_contra hne
      obtain ⟨b', c', w, w', h₁, h₂⟩ := exists_of_bend_bondGauge_ne_zero B hne
      cases h₂
      exact hjj ⟨w, h₁⟩
  · intro k hk
    refine mul_eq_zero_of_left ?_ _
    by_contra hne
    obtain ⟨b', c', w, w', h₁, h₂⟩ := exists_of_bend_bondGauge_ne_zero B hne
    cases h₁
    exact hk ⟨w', h₂.symm⟩

/-- Bent junctions are orthonormal for the inverse weights. -/
theorem sum_bend_bondGauge_col (s : M) (o h : Bool) (l l' : Σ a b c, T.V a b c)
    (hl : l.1 = T.dual s) (hl' : l'.1 = T.dual s) :
    ∑ j, star ((bondGauge B).bend s o h j l) * (bondGauge B).bend s o h j l' /
        (bondWeight T s o h j : ℂ) = if l = l' then 1 else 0 := by
  classical
  obtain ⟨a, c, b, v⟩ := l
  obtain rfl : a = T.dual s := hl
  rw [← Fintype.sum_of_injective (fun j : T.V s b c => (⟨s, b, c, j⟩ : Σ a b c, T.V a b c))
    (fun j j' h => by cases h; rfl)
    (fun j => star ((bondGauge B).bend s o h ⟨s, b, c, j⟩ ⟨T.dual s, c, b, v⟩) *
      (bondGauge B).bend s o h ⟨s, b, c, j⟩ l' / (bondWeight T s o h ⟨s, b, c, j⟩ : ℂ)) _ ?_
    fun j => rfl]
  · by_cases hll : ∃ v', l' = ⟨T.dual s, c, b, v'⟩
    · obtain ⟨v', rfl⟩ := hll
      have hs := (T.qdim_pos s).ne'
      have hb := (T.qdim_pos b).ne'
      have hc := (T.qdim_pos c).ne'
      cases o
      · simp only [bend_bondGauge_false, bondWeight, junctionOld, junctionNew, cond_false]
        rw [← Finset.sum_div, Finset.sum_congr rfl fun j _ => mul_comm (star _) _,
          sum_gaugeAgainst_vacuum_inner]
        split_ifs with hv hv' hv' <;> simp_all
      · have hn := norm_exchangeMatrix_one B h (T.cupRev s) (T.cup s)
        simp only [bend_bondGauge_true, bondWeight, junctionOld, junctionNew, cond_true, star_mul']
        rw [← Finset.sum_div, Finset.sum_congr rfl fun j _ =>
          (mul_mul_mul_comm _ _ _ _).trans (congr (congrArg _ (mul_comm _ _)) (mul_comm _ _)),
          ← Finset.mul_sum, sum_gaugeAgainst_vacuum_outer, T.qdim_dual, Complex.star_def,
          Complex.mul_conj', hn]
        split_ifs with hv hv' hv' <;> simp_all
    · rw [if_neg fun e => hll ⟨v, e.symm⟩]
      refine Finset.sum_eq_zero fun j _ => ?_
      suffices h0 : (bondGauge B).bend s o h ⟨s, b, c, j⟩ l' = 0 by simp [h0]
      by_contra hne
      obtain ⟨b', c', w, w', h₁, h₂⟩ := exists_of_bend_bondGauge_ne_zero B hne
      cases h₁
      exact hll ⟨w', h₂⟩
  · intro j hj
    suffices h0 : (bondGauge B).bend s o h j ⟨T.dual s, c, b, v⟩ = 0 by simp [h0]
    by_contra hne
    obtain ⟨b', c', w, w', h₁, h₂⟩ := exists_of_bend_bondGauge_ne_zero B hne
    cases h₂
    exact hj ⟨w, h₁.symm⟩

/-- The gauges of fusion are a bond gauge. -/
theorem isBondGauge_bondGauge : IsBondGauge (bondGauge B) (bondWeight T) where
  labels := labels_bondGauge B
  orthonormal s t o h := by
    rintro ⟨⟨w, al⟩, ⟨a, D, U, g⟩⟩ il' hil -
    obtain rfl : a = w := hil
    cases o
    · exact sum_liftBlocks_col (Prod.swap_injective.comp pairJunctions_injective)
        fusionJunction_injective (fun p => conjTranspose_mul_gaugeAgainst t s p.1 p.2) (D, U)
        (⟨a, al, g⟩ : Fusions T t s D U) il'
    · exact sum_liftBlocks_col pairJunctions_injective fusionJunction_injective
        (fun p => conjTranspose_mul_gaugeAlong B h s t p.1 p.2) (D, U)
        (⟨a, al, g⟩ : Fusions T t s D U) il'
  weight_pos _ _ _ _ _ := div_pos (T.qdim_pos _) (mul_pos (T.qdim_pos _) (T.qdim_pos _))
  bend_mul_star := sum_bend_bondGauge_row B
  star_bend_mul := sum_bend_bondGauge_col B

/-- The exchange of a string `t` and a string `s` on an edge: the pair with the outer one of them
passed in the sense `σ`. -/
noncomputable def edgeExchange (σ o : Bool) (s t : M) :
    (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ :=
  match o with
  | true => liftBlocks pairJunctions pairJunctions fun p => exchangeGauge B σ t s p.1 p.2
  | false => liftBlocks (Prod.swap ∘ pairJunctions) (Prod.swap ∘ pairJunctions) fun p =>
      exchangeGauge B σ s t p.1 p.2

/-- The exchanges are exchange gauges, whatever their sense. -/
theorem isExchangeGauge_edgeExchange (σ o : Bool) (s t : M) :
    IsExchangeGauge o s t (edgeExchange B σ o s t) where
  labels := by
    intro k j j' k' hne
    cases o <;>
      obtain ⟨⟨D, U⟩, ⟨X, a, a'⟩, ⟨X', e, e'⟩, h₁, h₂⟩ := exists_of_liftBlocks_ne_zero hne <;>
      cases h₁ <;> cases h₂ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  orthonormal := by
    rintro ⟨a, b, c, v⟩ ⟨a', b', c', v'⟩ k₀ j₀ hk hj hmid
    obtain rfl : a = t := hk
    obtain rfl : a' = s := hj
    cases o
    · obtain rfl : c = b' := hmid
      exact sum_liftBlocks_row (Prod.swap_injective.comp pairJunctions_injective)
        (Prod.swap_injective.comp pairJunctions_injective)
        (fun p => exchangeGauge_mul_conjTranspose B σ a' a p.1 p.2) (b, c')
        (⟨c, v', v⟩ : Pairs T a' a b c') (k₀, j₀)
    · obtain rfl : b = c' := hmid
      exact sum_liftBlocks_row pairJunctions_injective pairJunctions_injective
        (fun p => exchangeGauge_mul_conjTranspose B σ a a' p.1 p.2) (b', c)
        (⟨b, v, v'⟩ : Pairs T a a' b' c) (k₀, j₀)

end FusionTheory
