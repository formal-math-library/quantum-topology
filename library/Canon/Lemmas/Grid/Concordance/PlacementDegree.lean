/-
The Maslov grading and the total filtration of the generators of the grid complex, for arbitrary
placements of the two kinds of decorations.
-/
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.Grid.FilteredMonomial
import Canon.Lemmas.Grid.StabilizationKinds
import Canon.Lemmas.Grid.StabilizationMaslov
import Mathlib.GroupTheory.Perm.Fin

/-!
# Degrees for arbitrary placements of the decorations

The Maslov grading of a generator `U^m x` depends on the `O`s only, and twice the total
Alexander function plus `n - l` is the difference of the counts `Grid.maslovSum` of the `O`s and
of the `X`s.  The latter makes sense for any placement of one `X` in every column, also if an `X`
shares the square of an `O`, as in the intermediate step of a birth or a death.

## Main definitions

* `Grid.placementDegree`: the Maslov grading and twice the filtration level of a generator.
* `Grid.ShiftsPlacement`: a linear map shifts the first degree by a number and the second by at
  most a number.

## Main results

* `Grid.Diagram.weightedChainOp_shiftsPlacement`: the shift of a count of empty rectangles in
  which the variables of some columns are not recorded.
* `Grid.Diagram.monomialEquiv_mem_totalLevel_iff`: the levels of the total filtration.
-/

namespace Grid

variable {n n' n'' : ℕ}

/-- The Maslov grading and twice the filtration level, without its constant, of the generator
`U^m x` for the `O`s in the squares `(i, O i)` and the `X`s in the squares `(i, X i)`. -/
def placementDegree (O X : Fin n → Fin n) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) : ℤ × ℤ :=
  (maslovSum O g.1 + 1 - 2 * ∑ i, (g.2 i : ℤ),
    maslovSum O g.1 - maslovSum X g.1 - 2 * ∑ i, (g.2 i : ℤ))

/-- The map `f` shifts the first degree by `a` and the second by at most `b`. -/
def ShiftsPlacement {k : Type*} [CommRing k]
    (d : Equiv.Perm (Fin n) × (Fin n → ℕ) → ℤ × ℤ)
    (d' : Equiv.Perm (Fin n') × (Fin n' → ℕ) → ℤ × ℤ)
    (f : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)) (a b : ℤ) : Prop :=
  ∀ g, f (Finsupp.single g 1) ∈
    Finsupp.supported k k {g' | (d' g').1 = (d g).1 + a ∧ (d' g').2 ≤ (d g).2 + b}

namespace ShiftsPlacement

variable {k : Type*} [CommRing k] {d : Equiv.Perm (Fin n) × (Fin n → ℕ) → ℤ × ℤ}
  {d' : Equiv.Perm (Fin n') × (Fin n' → ℕ) → ℤ × ℤ}
  {d'' : Equiv.Perm (Fin n'') × (Fin n'' → ℕ) → ℤ × ℤ}
  {f g : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
    ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)}
  {h : ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k) →ₗ[k]
    ((Equiv.Perm (Fin n'') × (Fin n'' → ℕ)) →₀ k)} {a b a' b' : ℤ}

/-- A map that shifts the degrees carries a degree and a level into the shifted ones. -/
theorem apply_mem (hf : ShiftsPlacement d d' f a b) {M K : ℤ}
    {z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k}
    (hz : z ∈ Finsupp.supported k k {g | (d g).1 = M ∧ (d g).2 ≤ K}) :
    f z ∈ Finsupp.supported k k {g | (d' g).1 = M + a ∧ (d' g).2 ≤ K + b} := by
  refine Diagram.map_mem_supported_of_forall_single f (fun x hx => ?_) hz
  refine Finsupp.supported_mono (fun x' hx' => ?_) (hf x)
  exact ⟨by rw [hx'.1, hx.1], hx'.2.trans (by linarith [hx.2])⟩

/-- The shifts of a composite add up. -/
theorem comp (hh : ShiftsPlacement d' d'' h a' b') (hf : ShiftsPlacement d d' f a b) :
    ShiftsPlacement d d'' (h ∘ₗ f) (a + a') (b + b') := fun x => by
  rw [LinearMap.comp_apply]
  refine Finsupp.supported_mono (fun x' hx' => ?_) (hh.apply_mem (hf x))
  exact ⟨by rw [hx'.1, add_assoc], hx'.2.trans (add_assoc _ _ _).le⟩

/-- The shifts may be rewritten and the bound weakened. -/
theorem mono (hf : ShiftsPlacement d d' f a b) (ha : a = a') (hb : b ≤ b') :
    ShiftsPlacement d d' f a' b' := fun x => by
  refine Finsupp.supported_mono (fun x' hx' => ?_) (hf x)
  exact ⟨by rw [hx'.1, ha], hx'.2.trans (by linarith)⟩

/-- The sum of two maps with common shifts has these shifts. -/
theorem add (hf : ShiftsPlacement d d' f a b) (hg : ShiftsPlacement d d' g a b) :
    ShiftsPlacement d d' (f + g) a b := fun x => by
  rw [LinearMap.add_apply]
  exact Submodule.add_mem _ (hf x) (hg x)

/-- The difference of two maps with common shifts has these shifts. -/
theorem sub (hf : ShiftsPlacement d d' f a b) (hg : ShiftsPlacement d d' g a b) :
    ShiftsPlacement d d' (f - g) a b := fun x => by
  rw [LinearMap.sub_apply]
  exact Submodule.sub_mem _ (hf x) (hg x)

/-- A sum of maps with common shifts has these shifts. -/
theorem sum {ι : Type*} (s : Finset ι)
    (F : ι → ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k))
    (hF : ∀ i ∈ s, ShiftsPlacement d d' (F i) a b) :
    ShiftsPlacement d d' (∑ i ∈ s, F i) a b := fun x => by
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i hi => hF i hi x

/-- The identity shifts nothing. -/
theorem one (d : Equiv.Perm (Fin n) × (Fin n → ℕ) → ℤ × ℤ) :
    ShiftsPlacement d d
      (1 : Module.End k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)) 0 0 := fun x => by
  rw [Module.End.one_apply]
  exact Finsupp.single_mem_supported k 1 ⟨(add_zero _).symm, (add_zero _).ge⟩

/-- The powers of a map that keeps the grading and does not raise the level do the same. -/
theorem pow {K : Module.End k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)}
    (hK : ShiftsPlacement d d K 0 0) (i : ℕ) : ShiftsPlacement d d (K ^ i) 0 0 := by
  induction i with
  | zero => rw [pow_zero]; exact one d
  | succ i ih =>
    rw [pow_succ, Module.End.mul_eq_comp]
    exact (ih.comp hK).mono (add_zero 0) (le_of_eq (add_zero 0))

end ShiftsPlacement

/-- **The count of a placement across a rectangle**: `1 - 2 ∑ᵢ` of the multiplicities at the
decorations. -/
theorem maslovSum_src_sub_tgt (σ : Equiv.Perm (Fin n)) (r : EmptyRectB n) :
    maslovSum σ r.src - maslovSum σ r.tgt = 1 - 2 * ∑ i, r.rect.chain (i, σ i) := by
  have hn : 2 ≤ n := by
    have hne := r.rect.left_ne_right
    have h1 := r.rect.left.isLt
    have h2 := r.rect.right.isLt
    rw [ne_eq, Fin.ext_iff] at hne
    omega
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have hne : ∀ i, σ i ≠ (σ * finRotate (N + 2)) i := fun i h => by
    have h1 := σ.injective h
    rw [finRotate_apply] at h1
    simp at h1
  have h := (⟨σ, σ * finRotate (N + 2), hne⟩ : Diagram (N + 2)).maslov_src r
  rw [Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum] at h
  dsimp only at h
  linarith

namespace Diagram

variable (G : Diagram n) {k : Type*} [CommRing k]

/-- **The shift of a count of empty rectangles.**  If the recorded 2-chains have at the `O`s in
all the multiplicity of the rectangle less `o`, and the rectangle has in all at least `v` `X`s,
then the grading is shifted by `2 o - 1` and twice the level by at most `2 o - 2 v`. -/
theorem weightedChainOp_shiftsPlacement (w : EmptyRectB n → k) (cond : RectB n → Prop)
    [DecidablePred cond] (ch : RectB n → Fin n × Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (o v : ℤ)
    (hnn : ∀ r, cond r → ∀ i, 0 ≤ ch r (i, G.O i))
    (ho : ∀ r, cond r → ∑ i, ch r (i, G.O i) = ∑ i, r.chain (i, G.O i) - o)
    (hv : ∀ r, cond r → v ≤ ∑ i, r.chain (i, σ i)) :
    ShiftsPlacement (placementDegree G.O σ) (placementDegree G.O σ)
      (G.weightedChainOp k ∅ w cond ch) (2 * o - 1) (2 * o - 2 * v) := by
  rintro ⟨x, m⟩
  rw [weightedChainOp_single]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hx : r.src = x := (Finset.mem_filter.1 hr).2
  subst hx
  split_ifs with hc
  · refine Submodule.smul_mem _ _ ?_
    rw [chainTermOn, if_pos fun c hc => absurd hc (Finset.notMem_empty c)]
    refine Finsupp.single_mem_supported k _ ?_
    have he : ∑ i, ((G.chainExponent (ch r.rect) i : ℕ) : ℤ) = ∑ i, ch r.rect (i, G.O i) :=
      Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hnn _ hc i)
    have h1 := maslovSum_src_sub_tgt G.O r
    have h2 := maslovSum_src_sub_tgt σ r
    have h3 := ho _ hc
    have h4 := hv _ hc
    simp only [placementDegree, Set.mem_ofPred_eq, Pi.add_apply, Nat.cast_add,
      Finset.sum_add_distrib, he]
    constructor <;> linarith
  · exact zero_mem _

/-- The shift of the operator of the multiplicities `a` at the four cells of a block, if `v` of
the chosen cells of two columns lie in the counted rectangles. -/
theorem stabOp_shiftsPlacement (S : EmptyRectB n → ℤˣ) (p q : Fin n) (a : ℤ × ℤ × ℤ × ℤ)
    (σ : Equiv.Perm (Fin n)) {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) (v : ℤ)
    (hv : ∀ r : RectB n, G.kindOf p q r.chain = a →
      v ≤ r.chain (i₁, σ i₁) + r.chain (i₂, σ i₂)) :
    ShiftsPlacement (placementDegree G.O σ) (placementDegree G.O σ)
      (G.stabOp k S p q a) (2 * a.1 - 1) (2 * a.1 - 2 * v) := by
  have h01 : ∀ (r : RectB n) c, 0 ≤ r.chain c := fun r c => by
    rcases r.chain_eq_zero_or_eq_one c with h | h <;> simp [h]
  refine G.weightedChainOp_shiftsPlacement _ _ _ σ a.1 v (fun r _ i => ?_) (fun r hr => ?_)
    fun r hr => ?_
  · by_cases h : (i, G.O i) = (p, G.O p)
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]
      exact h01 r _
  · rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ (fun i => r.chain (i, G.O i)) (Finset.mem_univ p),
      Function.update_self, zero_add, add_comm, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Function.update_of_ne (fun h => (Finset.mem_erase.1 hi).1 (congrArg Prod.fst h)) _ _
  · refine (hv r hr).trans ?_
    rw [← Finset.sum_pair hne (f := fun i => r.chain (i, σ i))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h01 r _

/-! ### The grid complex -/

/-- The first degree is the Maslov grading. -/
theorem placementDegree_fst (X : Fin n → Fin n) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    (placementDegree G.O X g).1 = (G.generatorDegree g).1 := by
  unfold placementDegree generatorDegree
  rw [G.maslov_eq_maslovSum]

/-- Twice the total Alexander function plus `n - l` is the difference of the two counts. -/
theorem two_mul_totalAlexander_add (x : Equiv.Perm (Fin n)) :
    2 * G.totalAlexander x + ((n : ℤ) - Fintype.card G.Component) =
      maslovSum G.O x - maslovSum G.X x := by
  have h := G.maslov_sub_maslov_of_exchange ⟨G.X, G.O, fun i => (G.O_ne_X i).symm⟩ rfl x
  rw [← G.totalAlexander_cast x] at h
  rw [maslov_eq_maslovSum, maslov_eq_maslovSum, add_sub_add_right_eq_sub] at h
  exact_mod_cast h.symm

/-- A combination of the generators lies in a summand of the Maslov grading and a level of the
total filtration exactly if its generators have these degrees. -/
theorem monomialEquiv_mem_maslovPiece_inf_totalLevel_iff (d K : ℤ)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    (monomialEquiv n (ZMod 2) v ∈ G.maslovPiece (ZMod 2) d ∧
        monomialEquiv n (ZMod 2) v ∈ G.totalLevel K) ↔
      v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {g | (placementDegree G.O G.X g).1 = d ∧
        (placementDegree G.O G.X g).2 ≤ 2 * K + ((n : ℤ) - Fintype.card G.Component)} := by
  rw [G.monomialEquiv_mem_maslovPiece_iff, G.mem_totalLevel_iff,
    Finsupp.mem_supported, Finsupp.mem_supported]
  constructor
  · rintro ⟨h1, h2⟩ ⟨x, m⟩ hg
    refine ⟨(G.placementDegree_fst _ _).trans (h1 hg), ?_⟩
    have hm : Finsupp.equivFunOnFinite.symm m ∈ (monomialEquiv n (ZMod 2) v x).support := by
      rw [MvPolynomial.mem_support_iff, coeff_monomialEquiv]
      exact Finsupp.mem_support_iff.1 hg
    have h3 := h2 x _ hm
    have h4 := G.two_mul_totalAlexander_add x
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at h3
    simp only [placementDegree]
    linarith
  · intro h
    refine ⟨fun g hg => (G.placementDegree_fst G.X g).symm.trans (h hg).1, fun x m hm => ?_⟩
    have hg : (x, ⇑m) ∈ v.support := by
      rw [Finsupp.mem_support_iff, ← coeff_monomialEquiv]
      exact MvPolynomial.mem_support_iff.1 hm
    have h3 := (h hg).2
    have h4 := G.two_mul_totalAlexander_add x
    simp only [placementDegree] at h3
    linarith

/-- The coefficient at the top state, on the generators. -/
theorem topCoeff_monomialEquiv (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    G.topCoeff (monomialEquiv n (ZMod 2) v) = v (G.topState, 0) := by
  show MvPolynomial.constantCoeff (monomialEquiv n (ZMod 2) v G.topState) = _
  rw [MvPolynomial.constantCoeff_eq, coeff_monomialEquiv]
  rfl

/-- Over the field with two elements the count of all empty rectangles does not depend on the
signs. -/
theorem rectOp_zmod_two (S : EmptyRectB n → ℤˣ) :
    G.rectOp (ZMod 2) S ∅ = G.rectOp (ZMod 2) (fun _ => 1) ∅ := by
  unfold rectOp
  congr 1
  funext r
  rcases Int.units_eq_one_or (S r) with h | h <;> simp [h]

end Diagram

end Grid
