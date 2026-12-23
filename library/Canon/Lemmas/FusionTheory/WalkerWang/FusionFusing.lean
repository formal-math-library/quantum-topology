/-
Two strings on one visit at a fusion vertex fuse.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.ExchangeBend
import Canon.Lemmas.FusionTheory.WalkerWang.FusionVisit
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingTwist

/-!
# Two strings on one visit at a fusion vertex

At a fusion vertex the matrix of a visit is the transposed matrix of a mirrored walk of the dual
string, with the junctions bent one by one. Bending carries the pair of two junctions on an edge
to the pair of the dual junctions, and the gauge of fusion to itself, conjugated, times a
monodromy where the loop runs along the branching. The twists of the visits cancel the monodromy,
so the fusion of two ends at the mirrored splitting vertex is that of the strings at the fusion
vertex.

## Main definitions

* `FusionTheory.FusionVertex.channelBend`: the bending of a channel and one junction.
* `FusionTheory.FusionVertex.fusingPhase`: what bending the gauge of fusion costs.

## Main results

* `FusionTheory.FusionVertex.sum_bendJunction_mul_bondGauge`: bending the gauge of fusion.
* `FusionTheory.FusionVertex.sum_visitMatrix_mul_eq_fused`: the identity at a fusion vertex.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB Matrix
open scoped Kronecker

universe u

namespace FusionTheory

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V] [DecidableEq E] {T : FusionTheory M}

namespace FusionVertex

open SplittingVertex (Walk Visit Leg)

/-! ### Sums against blocks -/

/-- A sum against blocks lifted to larger index types. -/
theorem sum_mul_liftBlocks {ι R C : Type*} [Fintype ι] [DecidableEq R] [DecidableEq C] [Fintype R]
    {α β : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (e : (Σ i, α i) → R) (f : (Σ i, β i) → C) (K : ∀ i, Matrix (α i) (β i) ℂ) (H : R → ℂ)
    (z : C) :
    ∑ c, H c * liftBlocks e f K c z =
      ∑ i, ∑ b, ∑ a, if f ⟨i, b⟩ = z then H (e ⟨i, a⟩) * K i a b else 0 := by
  simp only [liftBlocks, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (e ⟨i, a⟩) (fun c _ hc => by simp [hc.symm]) (by simp)]
  simp

variable {s s' t t' : M}

/-- An entry of the bending at a junction of the dual string. -/
theorem bendJunction_eq_sum (q : T.V s' s T.one) (x v : M) (η : T.V s' v x)
    (j : Σ a b c, T.V a b c) :
    bendJunction q j ⟨s', v, x, η⟩ =
      ∑ ψ : T.V s x v, if ⟨s, x, v, ψ⟩ = j then T.junctionLeft q x v ψ η else 0 := by
  unfold bendJunction liftBlocks
  rw [Fintype.sum_eq_single (x, v)]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Fintype.sum_eq_single η fun η' h => if_neg fun e => h ?_]
    · simp
    · simpa using e.2
  · rintro ⟨x', v'⟩ h
    refine Finset.sum_eq_zero fun ψ _ => Finset.sum_eq_zero fun η' _ => if_neg fun e => h ?_
    exact Prod.ext (congrArg (fun a => a.2.2.1) e.2) (congrArg (fun a => a.2.1) e.2)

/-- Two indicators multiply to that of both. -/
theorem ite_mul_ite (P Q : Prop) [Decidable P] [Decidable Q] (z : ℂ) :
    ((if P then 1 else 0) * if Q then z else 0) = (if P ∧ Q then 1 else 0) * z := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- On the middles of the legs the bending of trees is the bending of the junction alone. -/
theorem kronecker_bendJunction_mul_pairAll (q : T.V s' s T.one) (l : Leg) :
    ((1 : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ) ⊗ₖ bendJunction q) *
        (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (pairAll T s' (l, true)) =
      (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (placeAll T s (l, true)) *
        blockDiagonal' fun K : M × M × M => bendTree q (l, true) K.1 K.2.1 K.2.2 := by
  ext X ⟨⟨u, a, c⟩, t⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (pairAll T s' (l, true) ⟨(u, a, c), t⟩)
    (fun Y _ hY => by rw [submatrix_one_right_apply, if_neg hY, mul_zero]) (by simp),
    submatrix_one_right_apply, if_pos rfl, mul_one, kroneckerMap_apply, Matrix.one_apply,
    Matrix.mul_apply,
    Fintype.sum_sigma, Fintype.sum_eq_single (u, a, c)
      fun K hK => Finset.sum_eq_zero fun t' _ => by rw [blockDiagonal'_apply_ne _ _ _ hK, mul_zero]]
  simp only [blockDiagonal'_apply_eq, submatrix_one_right_apply]
  obtain ⟨y, j⟩ := X
  cases l <;> obtain ⟨d, η, i⟩ := t <;>
    simp only [pairAll, placeAll, place, SplittingVertex.Tree.state, SplittingVertex.Tree.junction,
      bendTree, bendJunction_eq_sum]
  · rw [Finset.mul_sum]
    refine Fintype.sum_of_injective (fun ψ => (⟨d, ψ, i⟩ : Σ e, T.V s u e × T.V a c e))
      (fun ψ ψ' h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).1) _ _ (fun t hne => ?_)
      fun ψ => ?_
    · obtain ⟨d', ψ, i'⟩ := t
      refine mul_eq_zero_of_right _ (not_not.1 fun h => hne ?_)
      obtain rfl : d' = d := by_contra fun e => h (blockDiagonal'_apply_ne _ _ _ e)
      refine ⟨ψ, ?_⟩
      obtain rfl : i' = i := by_contra fun e => h (by
        simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply, e])
      rfl
    · refine (ite_mul_ite _ _ _).trans (congrArg₂ (· * ·) (if_congr ?_ rfl rfl) ?_)
      · exact ⟨fun h => Prod.ext h.1 h.2.symm,
          fun h => ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩⟩
      · simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply]
  · rw [Finset.mul_sum]
    refine Fintype.sum_of_injective (fun ψ => (⟨d, ψ, i⟩ : Σ e, T.V s e a × T.V e c u))
      (fun ψ ψ' h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).1) _ _ (fun t hne => ?_)
      fun ψ => ?_
    · obtain ⟨d', ψ, i'⟩ := t
      refine mul_eq_zero_of_right _ (not_not.1 fun h => hne ?_)
      obtain rfl : d' = d := by_contra fun e => h (blockDiagonal'_apply_ne _ _ _ e)
      refine ⟨ψ, ?_⟩
      obtain rfl : i' = i := by_contra fun e => h (by
        simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply, e])
      rfl
    · refine (ite_mul_ite _ _ _).trans (congrArg₂ (· * ·) (if_congr ?_ rfl rfl) ?_)
      · exact ⟨fun h => Prod.ext h.1 h.2.symm,
          fun h => ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩⟩
      · simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply]
  · rw [Finset.mul_sum]
    refine Fintype.sum_of_injective (fun ψ => (⟨d, ψ, i⟩ : Σ e, T.V s e c × T.V a e u))
      (fun ψ ψ' h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).1) _ _ (fun t hne => ?_)
      fun ψ => ?_
    · obtain ⟨d', ψ, i'⟩ := t
      refine mul_eq_zero_of_right _ (not_not.1 fun h => hne ?_)
      obtain rfl : d' = d := by_contra fun e => h (blockDiagonal'_apply_ne _ _ _ e)
      refine ⟨ψ, ?_⟩
      obtain rfl : i' = i := by_contra fun e => h (by
        simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply, e])
      rfl
    · refine (ite_mul_ite _ _ _).trans (congrArg₂ (· * ·) (if_congr ?_ rfl rfl) ?_)
      · exact ⟨fun h => Prod.ext h.1 h.2.symm,
          fun h => ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩⟩
      · simp [onJunction, blockDiagonal'_apply_eq, kroneckerMap_apply]

/-- Between walks from the middle of a leg to the middle of a leg the bendings of trees are
those of the junctions. -/
theorem bendMatrix_mul_transpose_matrix_mul (B : T.Braiding) (q : T.V s' s T.one) {a z : Leg}
    (w : Walk (a, true) (z, true)) :
    bendMatrix q (a, true) * (w.matrix B s')ᵀ * (bendMatrix q (z, true))ᴴ =
      ((1 : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ) ⊗ₖ bendJunction q) *
        (w.matrix B s')ᵀ *
        ((1 : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ) ⊗ₖ bendJunction q)ᴴ := by
  have key : ∀ l : Leg, bendMatrix q (l, true) *
      (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (pairAll T s' (l, true)) =
        ((1 : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ) ⊗ₖ bendJunction q) *
        (1 : Matrix (Pairs T) (Pairs T) ℂ).submatrix id (pairAll T s' (l, true)) := fun l => by
    rw [kronecker_bendJunction_mul_pairAll, bendMatrix, Matrix.mul_assoc, submatrix_pairAll_mul,
      Matrix.mul_one]
  have hz := congrArg conjTranspose (key z)
  simp only [conjTranspose_mul, conjTranspose_submatrix, conjTranspose_one] at hz
  rw [transpose_matrix_eq]
  simp only [Matrix.mul_assoc]
  rw [hz, ← Matrix.mul_assoc, key a, Matrix.mul_assoc]

/-! ### Bending the gauge of fusion -/

variable (B : T.Braiding) (qs : T.V s' s T.one) (qt : T.V t' t T.one)

/-- The bending of a channel of two strings and a junction of it. -/
noncomputable def channelBend (il : (Σ u, T.V t s u) × (Σ a b c, T.V a b c))
    (il' : (Σ u, T.V s' t' u) × (Σ a b c, T.V a b c)) : ℂ :=
  ∑ q : T.V il'.1.1 il.1.1 T.one,
    BondPair.fusionBend qs qt q il.1.2 il'.1.2 * bendJunction q il.2 il'.2

/-- What bending the gauge of fusion costs: the monodromy where the loop runs along. -/
noncomputable def fusingPhase (o h : Bool) (s t w : M) : ℂ :=
  bif o then B.monodromy h t s w else 1

/-- The bending of a channel on the junctions of one edge. -/
theorem channelBend_apply (D₀ U₀ : M) (l : BondPair.Fusions T t s D₀ U₀)
    (il' : (Σ u, T.V s' t' u) × (Σ a b c, T.V a b c)) :
    channelBend qs qt (fusionJunction ⟨(D₀, U₀), l⟩) il' =
      ∑ l' : BondPair.Fusions T s' t' U₀ D₀, if fusionJunction ⟨(U₀, D₀), l'⟩ = il' then
        BondPair.fusionsBend qs qt D₀ U₀ l l' else 0 := by
  obtain ⟨⟨v, a⟩, k⟩ := il'
  obtain ⟨w, al, g⟩ := l
  simp only [channelBend, fusionJunction]
  refine Eq.trans ?_ (Fintype.sum_of_injective
    (fun η : T.V v U₀ D₀ => (⟨v, a, η⟩ : BondPair.Fusions T s' t' U₀ D₀))
    (fun η η' h => (Prod.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2)
    (fun η => if (⟨v, U₀, D₀, η⟩ : Σ a b c, T.V a b c) = k then
      BondPair.fusionsBend qs qt D₀ U₀ ⟨w, al, g⟩ ⟨v, a, η⟩ else 0) _ (fun l' hl => ?_)
    fun η => if_congr ⟨fun h => congrArg (Prod.mk _) h, fun h => congrArg Prod.snd h⟩ rfl rfl)
  · simp only [BondPair.fusionsBend, Matrix.of_apply]
    by_cases hk : ∃ η, (⟨v, U₀, D₀, η⟩ : Σ a b c, T.V a b c) = k
    · obtain ⟨η, rfl⟩ := hk
      rw [Fintype.sum_eq_single η fun η' h => if_neg fun e => h (by simpa using e), if_pos rfl]
      refine Finset.sum_congr rfl fun q _ => congrArg (_ * ·) ?_
      rw [bendJunction_eq_sum, Fintype.sum_eq_single g fun g' h => if_neg fun e => h
        (by simpa using e), if_pos rfl]
    · refine (Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_).trans
        (Finset.sum_eq_zero fun η _ => if_neg fun e => hk ⟨η, e⟩).symm
      refine not_not.1 fun hne => hk ?_
      obtain ⟨⟨x, v'⟩, ψ, η, e₁, e₂⟩ := exists_of_liftBlocks_ne_zero hne
      cases e₁
      exact ⟨η, e₂⟩
  · obtain ⟨v', a', η⟩ := l'
    refine if_neg fun e => hl ?_
    cases e
    exact ⟨η, rfl⟩

/-- Bending two junctions of one edge is bending the pair. -/
theorem bendJunction_mul_bendJunction (D₀ U₀ : M) (jk : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
    (r' : BondPair.Pairs T s' t' U₀ D₀) :
    bendJunction qt jk.1 ⟨t', U₀, r'.1, r'.2.2⟩ * bendJunction qs jk.2 ⟨s', r'.1, D₀, r'.2.1⟩ =
      ∑ r : BondPair.Pairs T t s D₀ U₀, if pairJunctions ⟨(D₀, U₀), r⟩ = jk then
        BondPair.pairBend qs qt D₀ U₀ r r' else 0 := by
  obtain ⟨X, η, η'⟩ := r'
  rw [bendJunction_eq_sum, bendJunction_eq_sum, Finset.sum_mul_sum, Fintype.sum_sigma,
    Fintype.sum_eq_single X fun X' h => Finset.sum_eq_zero fun z _ => ?_,
    Fintype.sum_prod_type]
  · refine Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun χ _ => ?_
    simp only [pairJunctions, BondPair.pairBend, blockDiagonal'_apply_eq, Matrix.of_apply,
      Prod.ext_iff, ite_and]
    split_ifs <;> simp
  · simp [BondPair.pairBend, blockDiagonal'_apply_ne _ _ _ h]

/-- The bent pair into the bent gauge against the edge. -/
theorem pairBend_mul_gaugeAgainst (D₀ U₀ : M) :
    BondPair.pairBend qs qt D₀ U₀ * BondPair.gaugeAgainst T s' t' U₀ D₀ =
      (BondPair.gaugeAgainst T t s D₀ U₀).map star * BondPair.fusionsBend qs qt D₀ U₀ := by
  rw [BondPair.pairBend_eq, Matrix.mul_assoc, BondPair.conjTranspose_mul_gaugeAgainst,
    Matrix.mul_one]

/-- The bent pair into the bent gauge along the edge. -/
theorem pairBend_mul_gaugeAlong (h : Bool) (D₀ U₀ : M) :
    BondPair.pairBend qt qs D₀ U₀ * BondPair.gaugeAlong B h t' s' U₀ D₀ =
      (BondPair.gaugeAlong B h s t D₀ U₀).map star *
        (diagonal (fun l : BondPair.Fusions T t s D₀ U₀ => B.monodromy h t s l.1) *
          BondPair.fusionsBend qs qt D₀ U₀) := by
  have h1 : (BondPair.gaugeAlong B h s t D₀ U₀).map star *
      (BondPair.gaugeAlong B h s t D₀ U₀)ᵀ = 1 := by
    ext i j
    have h := congrArg star (congrFun (congrFun
      (BondPair.gaugeAlong_mul_conjTranspose B h s t D₀ U₀) i) j)
    simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using h
  have h2 := congrArg (fun N => (BondPair.gaugeAlong B h s t D₀ U₀).map star * N *
    BondPair.gaugeAlong B h t' s' U₀ D₀)
    (BondPair.gaugeAlong_transpose_mul_pairBend B qs qt h D₀ U₀)
  simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at h2
  rw [h2]
  simp only [Matrix.mul_assoc, BondPair.conjTranspose_mul_gaugeAlong, Matrix.mul_one]

/-- **Bending carries the gauge of fusion to itself**, conjugated, at the cost of a monodromy
where the loop runs along. -/
theorem sum_bendJunction_mul_bondGauge (o h : Bool) (j k : Σ a b c, T.V a b c)
    (il' : (Σ u, T.V s' t' u) × (Σ a b c, T.V a b c)) :
    ∑ c : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c),
        bendJunction qs j c.2 * bendJunction qt k c.1 * bondGauge B t' s' o h c il' =
      ∑ il : (Σ u, T.V t s u) × (Σ a b c, T.V a b c),
        fusingPhase B o h s t il.1.1 * star (bondGauge B s t o h (j, k) il) *
          channelBend qs qt il il' := by
  have hR : ∀ {α : M × M → Type u} [∀ p, Fintype (α p)]
      (e : (Σ p, α p) → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      (G : ∀ p, Matrix (α p) (BondPair.Fusions T t s p.1 p.2) ℂ),
      ∑ il : (Σ u, T.V t s u) × (Σ a b c, T.V a b c),
        fusingPhase B o h s t il.1.1 * star (liftBlocks e fusionJunction G (j, k) il) *
          channelBend qs qt il il' =
      ∑ D₀, ∑ U₀, ∑ r : α (D₀, U₀), ∑ b : BondPair.Fusions T s' t' U₀ D₀,
        if e ⟨(D₀, U₀), r⟩ = (j, k) ∧ fusionJunction ⟨(U₀, D₀), b⟩ = il' then
          ((G (D₀, U₀)).map star * (diagonal (fun l : BondPair.Fusions T t s D₀ U₀ =>
            fusingPhase B o h s t l.1) * BondPair.fusionsBend qs qt D₀ U₀)) r b else 0 := by
    intro α _ e G
    simp only [liftBlocks, star_sum, Finset.mul_sum, Finset.sum_mul,
      Fintype.sum_prod_type (α₁ := M)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U₀ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    by_cases he : e ⟨(D₀, U₀), r⟩ = (j, k)
    · simp only [he, true_and, Matrix.mul_apply (M := (G (D₀, U₀)).map star)]
      refine (Finset.sum_congr rfl fun l _ => ?_).trans
        ((Finset.sum_comm (f := fun (l : BondPair.Fusions T t s D₀ U₀)
          (b : BondPair.Fusions T s' t' U₀ D₀) => if fusionJunction ⟨(U₀, D₀), b⟩ = il' then
            fusingPhase B o h s t l.1 * star (G (D₀, U₀) r l) *
              BondPair.fusionsBend qs qt D₀ U₀ l b else 0)).trans
          (Finset.sum_congr rfl fun b _ => ?_))
      · refine (Finset.sum_eq_single (fusionJunction ⟨(D₀, U₀), l⟩)
          (fun il _ hne => by simp [hne.symm]) (by simp)).trans ?_
        rw [channelBend_apply, if_pos rfl, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => mul_ite ..|>.trans (by rw [mul_zero]; rfl)
      · split_ifs with hb
        · refine Finset.sum_congr rfl fun l _ => ?_
          rw [Matrix.map_apply, diagonal_mul]
          ring
        · simp
    · simp [he]
  cases o
  · refine Eq.trans ?_ (hR _ _).symm
    rw [show bondGauge B t' s' false h = liftBlocks (Prod.swap ∘ pairJunctions) fusionJunction
      (fun p => BondPair.gaugeAgainst T s' t' p.1 p.2) from rfl, sum_mul_liftBlocks,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D₀ _ => Finset.sum_congr rfl fun U₀ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : fusionJunction ⟨(U₀, D₀), b⟩ = il'
    · simp only [hb, if_true, and_true, fusingPhase, cond_false, diagonal_one, Matrix.one_mul,
        ← pairBend_mul_gaugeAgainst, Function.comp_apply]
      refine (Finset.sum_congr rfl fun r' _ => ?_).trans
        ((Finset.sum_comm (f := fun (r' : BondPair.Pairs T s' t' U₀ D₀)
          (r : BondPair.Pairs T t s D₀ U₀) => (if pairJunctions ⟨(D₀, U₀), r⟩ = (k, j) then
            BondPair.pairBend qs qt D₀ U₀ r r' else 0) *
              BondPair.gaugeAgainst T s' t' U₀ D₀ r' b)).trans
          (Finset.sum_congr rfl fun r _ => ?_))
      · simp only [pairJunctions, Prod.swap_prod_mk]
        rw [mul_comm (bendJunction qs j _), bendJunction_mul_bendJunction qs qt D₀ U₀ (k, j) r',
          Finset.sum_mul]
        rfl
      · simp [pairJunctions, Matrix.mul_apply, ite_mul, and_comm, Finset.sum_ite_irrel]
    · simp [hb]
  · refine Eq.trans ?_ (hR _ _).symm
    rw [show bondGauge B t' s' true h = liftBlocks pairJunctions fusionJunction
      (fun p => BondPair.gaugeAlong B h t' s' p.1 p.2) from rfl, sum_mul_liftBlocks,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D₀ _ => Finset.sum_congr rfl fun U₀ _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : fusionJunction ⟨(U₀, D₀), b⟩ = il'
    · simp only [hb, if_true, and_true, fusingPhase, cond_true, ← pairBend_mul_gaugeAlong]
      refine (Finset.sum_congr rfl fun r' _ => ?_).trans
        ((Finset.sum_comm (f := fun (r' : BondPair.Pairs T t' s' U₀ D₀)
          (r : BondPair.Pairs T s t D₀ U₀) => (if pairJunctions ⟨(D₀, U₀), r⟩ = (j, k) then
            BondPair.pairBend qt qs D₀ U₀ r r' else 0) *
              BondPair.gaugeAlong B h t' s' U₀ D₀ r' b)).trans
          (Finset.sum_congr rfl fun r _ => ?_))
      · simp only [pairJunctions]
        rw [bendJunction_mul_bendJunction qt qs D₀ U₀ (j, k) r', Finset.sum_mul]
        rfl
      · simp [pairJunctions, Matrix.mul_apply, ite_mul, Finset.sum_ite_irrel]
    · simp [hb]

/-- Channels bent to one channel and back are orthonormal. -/
theorem sum_channelBend_mul_star (i i₂ : Σ u, T.V t s u) (m m' : Σ a b c, T.V a b c)
    (G : M → (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ) :
    ∑ i' : Σ u, T.V s' t' u, ∑ l, ∑ l',
        channelBend qs qt (i, m) (i', l) * star (channelBend qs qt (i₂, m') (i', l')) *
          G i'.1 l l' =
      if i = i₂ then ∑ l, ∑ l', bendJunction (T.cupRev i.1) m l *
        star (bendJunction (T.cupRev i.1) m' l') * G (T.dual i.1) l l' else 0 := by
  obtain ⟨w, al⟩ := i
  obtain ⟨w₂, al₂⟩ := i₂
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (T.dual w)]
  swap
  · intro v hv
    have : IsEmpty (T.V v w T.one) := ⟨fun q => hv (T.eq_dual_of_V_one_left q)⟩
    simp [channelBend]
  by_cases hw : w = w₂
  · subst hw
    have := T.subsingleton_V_one (T.dual w) w
    simp only [channelBend, Fintype.sum_subsingleton _ (T.cupRev w), Sigma.mk.injEq, heq_eq_eq,
      true_and, star_mul']
    have h := congrFun (congrFun
      (BondPair.fusionBend_mul_conjTranspose qs qt (T.cupRev w)) al) al₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
    refine Eq.trans ?_ (mul_boole (al = al₂) _)
    rw [← h, Finset.mul_sum]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun l' _ => ?_
    ring
  · rw [if_neg fun e => hw (congrArg Sigma.fst e)]
    have : IsEmpty (T.V (T.dual w) w₂ T.one) :=
      ⟨fun q => hw (T.eq_of_V_one (T.cupRev w) q)⟩
    simp [channelBend]

/-- Two bent matrices one after the other, when the inner ones fuse. -/
theorem sum_bent_mul_bent {S J I : Type*} [Fintype S] [Fintype J] [Fintype I]
    (a₁ a₂ a₃ a₄ : J → ℂ) (f g : J → J → S → ℂ) (G G' : J × J → I × J → ℂ) (Q : I → J → J → ℂ)
    (H : ∀ c c' : J × J, ∑ y, g c.1 c'.1 y * f c.2 c'.2 y =
      ∑ i, ∑ l', ∑ l, star (G' c (i, l')) * G c' (i, l) * Q i l' l) :
    ∑ y, (∑ κ', ∑ κ, a₁ κ' * star (a₂ κ) * f κ κ' y) *
        (∑ μ', ∑ μ, a₃ μ' * star (a₄ μ) * g μ μ' y) =
      ∑ i, ∑ l, ∑ l', (∑ c, a₁ c.2 * a₃ c.1 * G c (i, l)) *
        star (∑ c, a₂ c.2 * a₄ c.1 * G' c (i, l')) * Q i l' l := by
  calc _ = ∑ c' : J × J, ∑ c : J × J, a₁ c'.2 * a₃ c'.1 * star (a₂ c.2 * a₄ c.1) *
        ∑ y, g c.1 c'.1 y * f c.2 c'.2 y := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_product', Finset.univ_product_univ]
        refine Fintype.sum_equiv
          { toFun := fun z => ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2), z.1)
            invFun := fun w => (w.2.2, (w.1.1, w.2.1.1), w.1.2, w.2.1.2)
            left_inv := fun z => rfl
            right_inv := fun w => rfl } _ _ fun z => ?_
        simp only [star_mul', Equiv.coe_fn_mk]
        ring
    _ = _ := by
        simp only [H, star_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_product',
          Finset.univ_product_univ]
        refine Fintype.sum_equiv
          { toFun := fun z => (z.2.2.1, z.2.2.2.2, z.2.2.2.1, z.2.1, z.1)
            invFun := fun w => (w.2.2.2.2, w.2.2.2.1, w.1, w.2.2.1, w.2.1)
            left_inv := fun z => rfl
            right_inv := fun w => rfl } _ _ fun z => ?_
        simp only [star_mul', Equiv.coe_fn_mk]
        ring

/-- Two bent gauges between the channels are the gauges on them. -/
theorem sum_bent_gauges (g g' : (Σ u, T.V t s u) × (Σ a b c, T.V a b c) → ℂ) (φ φ' : M → ℂ)
    (G : M → (Σ a b c, T.V a b c) → (Σ a b c, T.V a b c) → ℂ) :
    ∑ i' : Σ u, T.V s' t' u, ∑ l, ∑ l',
      (∑ il, φ il.1.1 * star (g il) * channelBend qs qt il (i', l)) *
        star (∑ il, φ' il.1.1 * star (g' il) * channelBend qs qt il (i', l')) * G i'.1 l l' =
      ∑ i : Σ u, T.V t s u, ∑ m, ∑ m', φ i.1 * star (φ' i.1) * (star (g (i, m)) * g' (i, m')) *
        ∑ l, ∑ l', bendJunction (T.cupRev i.1) m l *
          star (bendJunction (T.cupRev i.1) m' l') * G (T.dual i.1) l l' := by
  calc _ = ∑ i : Σ u, T.V t s u, ∑ m, ∑ m', ∑ i₂ : Σ u, T.V t s u,
        φ i.1 * star (φ' i₂.1) * (star (g (i, m)) * g' (i₂, m')) *
          ∑ i' : Σ u, T.V s' t' u, ∑ l, ∑ l',
            channelBend qs qt (i, m) (i', l) * star (channelBend qs qt (i₂, m') (i', l')) *
              G i'.1 l l' := by
        simp only [star_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_product',
          Finset.univ_product_univ]
        refine Fintype.sum_equiv
          { toFun := fun z => (z.2.2.2.2.1, z.2.2.2.2.2, z.2.2.2.1.2, z.2.2.2.1.1, z.1, z.2.1,
              z.2.2.1)
            invFun := fun w => (w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2, (w.2.2.2.1, w.2.2.1),
              w.1, w.2.1)
            left_inv := fun z => rfl
            right_inv := fun w => rfl } _ _ fun z => ?_
        simp only [star_mul', star_star, Equiv.coe_fn_mk]
        ring
    _ = _ := by
        simp only [sum_channelBend_mul_star, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]

/-! ### The identity -/

variable {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*}
  {L : Γ.PlaquetteSystem P} {r : D}

variable {x : Γ.SidePoint L.mid L.corner}

omit [DecidableEq V] [DecidableEq E] in
/-- The twists of two visits times the monodromy of the bent gauges is that of their channel. -/
theorem visitTwist_mul_fusingPhase (s t w : M) :
    visitTwist B Γ b L s x * visitTwist B Γ b L t x *
        fusingPhase B (exitAlong Γ b L x) (L.exitPoint x).2.2.1 s t w *
        star (fusingPhase B (entryAlong Γ b L x) x.2.2.1 s t w) = visitTwist B Γ b L w x := by
  have h : ∀ o, SplittingVertex.turnPhase B o w = SplittingVertex.turnPhase B o t *
      SplittingVertex.turnPhase B o s * B.monodromy o t s w :=
    fun o => (SplittingVertex.turnPhase_mul_monodromy B o t s w).symm
  unfold visitTwist fusingPhase
  cases exitAlong Γ b L x <;> cases entryAlong Γ b L x <;>
    simp only [cond_true, cond_false, one_mul, mul_one, star_one, h, star_mul'] <;> ring

omit [DecidableEq V] [DecidableEq E] in
/-- The entries of bent transposed matrices. -/
theorem kronecker_transpose_kronecker_apply (q : T.V s' s T.one)
    (K : Matrix (Pairs T) (Pairs T) ℂ) (y' y j' j : Σ a b c, T.V a b c) :
    (((1 : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ) ⊗ₖ bendJunction q) * Kᵀ *
        ((1 : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ) ⊗ₖ bendJunction q)ᴴ)
          (y', j') (y, j) =
      ∑ κ', ∑ κ, bendJunction q j' κ' * star (bendJunction q j κ) * K (y, κ) (y', κ') := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, conjTranspose_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Matrix.one_apply, ite_mul, one_mul, zero_mul, apply_ite star, star_zero,
    mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

omit [DecidableEq V] [DecidableEq E] in
/-- **Two strings on one visit at a fusion vertex fuse** when two ends on its mirrored walk do:
`H` is the identity at the mirrored splitting vertex, with the senses of the same edges. -/
theorem sum_visitMatrix_mul_eq_fused {s t : M}
    {v : Visit ⟨leg Γ r (L.exitPoint x).1, false, (L.exitPoint x).2.2.2.rev⟩
      ⟨leg Γ r x.1, false, x.2.2.2.rev⟩}
    (hv : ∀ {s s' : M} (q : T.V s' s T.one), T.visitMatrix B Γ b L s x =
      visitTwist B Γ b L s x •
        (bendMatrix q (leg Γ r (L.exitPoint x).1, true) * (v.midWalk.matrix B s')ᵀ *
          (bendMatrix q (leg Γ r x.1, true))ᴴ))
    (H : ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
      ∑ y', v.midWalk.matrix B (T.dual t) (y'', j') (y', j) *
          v.midWalk.matrix B (T.dual s) (y', k') (y, k) =
        ∑ i : Σ u, T.V (T.dual s) (T.dual t) u, ∑ l', ∑ l,
          star (bondGauge B (T.dual t) (T.dual s) (entryAlong Γ b L x) x.2.2.1 (j', k') (i, l')) *
            bondGauge B (T.dual t) (T.dual s) (exitAlong Γ b L x) (L.exitPoint x).2.2.1 (j, k)
              (i, l) *
            v.midWalk.matrix B i.1 (y'', l') (y, l))
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x (y', k') (y, k) =
      ∑ i : Σ u, T.V t s u, ∑ l', ∑ l,
        star (bondGauge B s t (exitAlong Γ b L x) (L.exitPoint x).2.2.1 (j', k') (i, l')) *
          bondGauge B s t (entryAlong Γ b L x) x.2.2.1 (j, k) (i, l) *
          T.visitMatrix B Γ b L i.1 x (y'', l') (y, l) := by
  have hK : ∀ w y' y j' j, T.visitMatrix B Γ b L w x (y', j') (y, j) = visitTwist B Γ b L w x *
      ∑ κ', ∑ κ, bendJunction (T.cupRev w) j' κ' * star (bendJunction (T.cupRev w) j κ) *
        v.midWalk.matrix B (T.dual w) (y, κ) (y', κ') := fun w y' y j' j => by
    rw [hv (T.cupRev w), Matrix.smul_apply, bendMatrix_mul_transpose_matrix_mul,
      kronecker_transpose_kronecker_apply, smul_eq_mul]
  have h₁ := sum_bent_mul_bent (bendJunction (T.cupRev s) j') (bendJunction (T.cupRev s) j)
    (bendJunction (T.cupRev t) k') (bendJunction (T.cupRev t) k)
    (fun κ κ' y' => v.midWalk.matrix B (T.dual s) (y', κ) (y'', κ'))
    (fun μ μ' y' => v.midWalk.matrix B (T.dual t) (y, μ) (y', μ'))
    (bondGauge B (T.dual t) (T.dual s) (exitAlong Γ b L x) (L.exitPoint x).2.2.1)
    (bondGauge B (T.dual t) (T.dual s) (entryAlong Γ b L x) x.2.2.1)
    (fun i l' l => v.midWalk.matrix B i.1 (y, l') (y'', l))
    fun c c' => H y y'' c.1 c'.1 c.2 c'.2
  simp only [sum_bendJunction_mul_bondGauge B (T.cupRev s) (T.cupRev t)] at h₁
  rw [sum_bent_gauges _ _ (fun il => bondGauge B s t _ _ (j', k') il)
    (fun il => bondGauge B s t _ _ (j, k) il) (fun w => fusingPhase B _ _ s t w)
    (fun w => fusingPhase B _ _ s t w) (fun w l l' => v.midWalk.matrix B w (y, l') (y'', l))] at h₁
  refine (Finset.sum_congr rfl fun y' _ => (congrArg₂ (· * ·) (hK s y'' y' j' j)
    (hK t y' y k' k)).trans (mul_mul_mul_comm _ _ _ _)).trans ?_
  rw [← Finset.mul_sum, h₁, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [hK, ← visitTwist_mul_fusingPhase B s t i.1]
  ring

end FusionVertex

end FusionTheory
