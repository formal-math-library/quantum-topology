/-
The two sides of a localisation graph as Hodge amplitudes of the vertices.
-/
import Canon.Lemmas.Homfly.FangZong.AmplitudeSpecialisation
import Canon.Lemmas.Homfly.FangZong.FixedPointSum
import Canon.Lemmas.Homfly.FangZong.VertexWeights
import Canon.Lemmas.LaurentSeries.ScaleVariable
import Mathlib.Analysis.Complex.Basic

/-!
# The sides of a localisation graph as amplitudes of vertices

With the discs and the ends of the edges as markings, a side of a graph of fixed maps is the sum
over the gatherings of markings into vertices, so it is the Hodge amplitude at the fixed point
after `ħ = i x`, which turns the signless series of the vertices into those of `q = e^x`.  With
the factors of the discs and of the edges it is the product of the amplitudes at the two fixed
points up to a constant.

## Main definitions

* `GromovWitten.TorusKnotBrane.firstMarking`, `GromovWitten.TorusKnotBrane.secondMarking`: the
  markings at `p₀` and `p₁`.
* `GromovWitten.TorusKnotBrane.framings`: the framings of the legs of a fixed point.

## Main results

* `GromovWitten.TorusKnotBrane.sideSum_eq_setPartitionSum`: sides as sums over gatherings.
* `GromovWitten.TorusKnotBrane.scaleVariable_hodgeAmplitude`: the sides.
* `GromovWitten.TorusKnotBrane.prod_mul_sides_eq`: the two sides with the discs and the edges.
-/

noncomputable section

open Finset BipartiteGraphSum Homfly.TorusKnot TopologicalVertex.HodgeSide
  TopologicalVertex.Continuation

namespace GromovWitten.TorusKnotBrane

variable {P Q : ℕ}

/-! ### Sides as gatherings -/

section Sides

variable {R : Type*} [CommRing R] {_ : Algebra ℚ R} {γ δ X : Type*} [Fintype X]

/-- A side is a sum over gatherings. -/
theorem sideSum_eq_setPartitionSum (φ : Multiset γ → R) (w : X → γ) :
    sideSum φ w = GraphSum.setPartitionSum φ w := by
  classical
  simp only [sideSum_eq, GraphSum.setPartitionSum, GraphSum.invFactorial, GraphSum.labelledSum,
    GraphSum.weight, GraphSum.valuesAt, legsAt]

/-- A side through a map of the values. -/
theorem sideSum_map (φ : Multiset δ → R) (g : γ → δ) (w : X → γ) :
    sideSum (fun M => φ (M.map g)) w = sideSum φ fun x => g (w x) := by
  classical
  simp only [sideSum_eq, legsAt, Multiset.map_map, Function.comp_def]

/-- A side under a homomorphism. -/
theorem map_sideSum {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (φ : Multiset γ → R)
    (w : X → γ) : f (sideSum φ w) = sideSum (fun M => f (φ M)) w := by
  classical
  simp only [sideSum_eq, map_sum, map_mul, map_prod]
  exact sum_congr rfl fun a _ => congrArg (· * _)
    (RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _)

omit [Fintype X] in
/-- The right values of a mixed family through a map, with the left ones. -/
theorem filterMap_add_map_filterMap (g : δ → γ) (M : Multiset (γ ⊕ δ)) :
    M.filterMap Sum.getLeft? + (M.filterMap Sum.getRight?).map g = M.map (Sum.elim id g) := by
  induction M using Multiset.induction with
  | empty => simp
  | cons x M ih =>
    cases x <;> simp [← ih, Multiset.filterMap_cons, Multiset.add_cons, Multiset.cons_add]

end Sides

variable (N : ℕ)

/-- The side at `p₀` is the side of the multisets of its flags. -/
theorem sideSum_firstVertex {X : Type*} [Fintype X] (K : Type*) [Field K] [Algebra ℚ K]
    (w : X → ℚ ⊕ Fin N) :
    sideSum (mixedWeight (firstVertex P Q K N)) w = PowerSeries.C
      (sideSum (vertexSeries P Q K 0) fun x => Sum.elim id (edgeFlag P Q N 0) (w x)) := by
  rw [map_sideSum, ← sideSum_map (fun M => PowerSeries.C (vertexSeries P Q K 0 M))
    (Sum.elim id (edgeFlag P Q N 0))]
  refine congrArg (sideSum · w) (funext fun M => ?_)
  rw [mixedWeight, firstVertex, filterMap_add_map_filterMap]

/-- The side at `p₁` is the side of the multisets of its flags. -/
theorem sideSum_secondVertex {X : Type*} [Fintype X] (K : Type*) [Field K] [Algebra ℚ K]
    (w : X → Fin N) :
    sideSum (secondVertex P Q K N) w = PowerSeries.C
      (sideSum (vertexSeries P Q K 1) fun x => edgeFlag P Q N 1 (w x)) := by
  rw [map_sideSum, ← sideSum_map (fun M => PowerSeries.C (vertexSeries P Q K 1 M))
    (edgeFlag P Q N 1)]
  rfl

/-! ### The change of variable -/

/-- The value of a vertex on markings. -/
theorem vertexValue_map_flagParameter (α : Fin 2) (h : ℕ) (M : Multiset (Fin 3 × ℕ)) :
    vertexValue P Q α h (M.map (flagParameter (tangentWeights P Q α))) =
      vertexNumber h (tangentWeights P Q α) M := by
  obtain ⟨e, he⟩ := TopologicalVertex.HodgeSide.exists_equiv_of_map_eq
    (v := fun j : Fin M.toList.length => flagParameter (tangentWeights P Q α) M.toList[j])
    (v' := (M.map (flagParameter (tangentWeights P Q α))).toList.get) (by
      rw [Fin.univ_val_map (List.get _), List.ofFn_get, Multiset.coe_toList]
      conv_rhs => rw [← map_univ_toList M, Multiset.map_map]
      rfl)
  rw [vertexValue, vertexNumber, ← flagNumber_comp_equiv h _ e]
  exact congrArg (flagNumber h _) (funext he)

/-- With `ħ = i x` a vertex loses its sign. -/
theorem scaleVariable_vertexSeries (α : Fin 2) (M : Multiset (Fin 3 × ℕ)) :
    LaurentSeries.scaleVariable Complex.I_ne_zero (laurentMap (algebraMap ℚ ℂ)
        (TopologicalVertex.HodgeSide.vertexSeries (tangentWeights P Q α) M)) =
      HahnSeries.C (Complex.I ^ M.card) *
        vertexSeries P Q ℂ α (M.map (flagParameter (tangentWeights P Q α))) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [TopologicalVertex.HodgeSide.vertexSeries, vertexSeries]
  rw [TopologicalVertex.HodgeSide.vertexSeries, if_neg hM, vertexSeries,
    if_neg (by simpa using hM), Multiset.card_map]
  simp only [vertexValue_map_flagParameter]
  ext n
  obtain ⟨k, rfl⟩ : ∃ k, n = k + ((M.card : ℤ) - 2) := ⟨n - ((M.card : ℤ) - 2), by ring⟩
  rw [LaurentSeries.scaleVariable_coeff]
  change _ * algebraMap ℚ ℂ (HahnSeries.coeff _ _) = _
  rw [HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe,
    smul_eq_mul]
  split_ifs with hk
  · simp
  lift k to ℕ using not_lt.1 hk
  rw [Int.natAbs_natCast, PowerSeries.coeff_mk]
  rcases Nat.even_or_odd k with hev | hodd
  · rw [if_pos hev]
    obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.1 hev
    rw [PowerSeries.coeff_expand_mul, PowerSeries.coeff_mk,
      Nat.mul_div_cancel_left _ two_pos, map_mul, map_pow, map_neg, map_one, Nat.cast_mul,
      Nat.cast_ofNat, zpow_add₀ Complex.I_ne_zero, zpow_sub₀ Complex.I_ne_zero, zpow_natCast,
      zpow_mul, zpow_natCast, zpow_ofNat, Complex.I_sq, pow_succ]
    have hsq : (-1 : ℂ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
    linear_combination (Complex.I ^ M.card *
      algebraMap ℚ ℂ (vertexNumber j (tangentWeights P Q α) M)) * hsq
  · rw [if_neg (Nat.not_even_iff_odd.2 hodd), map_zero, mul_zero,
      PowerSeries.coeff_expand_of_not_dvd _ _ _ (fun h => Nat.not_even_iff_odd.2 hodd
        (even_iff_two_dvd.2 h)), mul_zero]

/-- **A side is an amplitude**: with `ħ = i x` and the factors of the legs. -/
theorem scaleVariable_hodgeAmplitude (α : Fin 2) {H : Type*} [Fintype H] (v : H → Fin 3 × ℕ) :
    LaurentSeries.scaleVariable Complex.I_ne_zero (laurentMap (algebraMap ℚ ℂ)
        (hodgeAmplitude (tangentWeights P Q α) (univ.val.map v))) =
      HahnSeries.C ((-Complex.I) ^ Fintype.card H *
          algebraMap ℚ ℂ (∏ h, legWeight (tangentWeights P Q α) (v h).1 (v h).2)) *
        sideSum (vertexSeries P Q ℂ α) fun h => flagParameter (tangentWeights P Q α) (v h) := by
  classical
  rw [hodgeAmplitude_map, ← sideSum_map, ← sideSum_eq_setPartitionSum, map_mul, map_mul]
  set σ := (RingHomClass.toRingHom (LaurentSeries.scaleVariable Complex.I_ne_zero)).comp
    (laurentMap (algebraMap ℚ ℂ))
  have hC : ∀ a : ℚ, LaurentSeries.scaleVariable Complex.I_ne_zero
      (laurentMap (algebraMap ℚ ℂ) (HahnSeries.C a)) = HahnSeries.C (algebraMap ℚ ℂ a) := fun a => by
    rw [HahnSeries.C_apply, HahnSeries.C_apply, laurentMap_single,
      LaurentSeries.scaleVariable_single, zpow_zero, one_mul]
  rw [hC]
  refine (congrArg (HahnSeries.C _ * ·) (map_sideSum σ _ v)).trans ?_
  rw [sideSum_eq, sideSum_eq, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, mul_left_comm (HahnSeries.C _)]
  refine congrArg (algebraMap ℚ (LaurentSeries ℂ) (a.factorial : ℚ)⁻¹ * ·) ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun f _ => ?_
  have hs : ∀ M, σ (TopologicalVertex.HodgeSide.vertexSeries (tangentWeights P Q α) M) =
      HahnSeries.C (Complex.I ^ M.card) *
        vertexSeries P Q ℂ α (M.map (flagParameter (tangentWeights P Q α))) :=
    scaleVariable_vertexSeries α
  simp only [hs, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, sum_card_legsAt]
  rw [← mul_assoc, ← map_mul]
  refine congrArg (HahnSeries.C · * _) ?_
  rw [legProduct, Multiset.map_map, ← prod_eq_multiset_prod, Function.comp_def, prod_neg,
    card_univ, map_mul, map_pow, map_neg, map_one, neg_pow Complex.I]
  ring

/-! ### The markings -/

/-- The marking at `p₀` of a disc of winding `μ` or of an edge of degree `k`. -/
def firstMarking (Q : ℕ) : ℕ ⊕ ℕ → Fin 3 × ℕ :=
  Sum.elim (fun μ => (2, Q * μ)) fun k => (0, k)

/-- The marking at `p₁` of an edge of degree `k`. -/
def secondMarking (k : ℕ) : Fin 3 × ℕ :=
  (0, k)

/-- The framings of the legs at a fixed point. -/
def framings (P Q : ℕ) (α : Fin 2) : Fin 3 → ℚ := fun i =>
  tangentWeights P Q α (i + 1) / tangentWeights P Q α i

variable {n e : ℕ}

/-- **The two sides with the discs and the edges**: they are the amplitudes of the markings at the
two fixed points, given that these are the Hodge amplitudes where the edge factors do not
vanish. -/
theorem prod_mul_sides_eq (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (μ : Fin n → ℕ)
    (hμ : ∀ j, 0 < μ j) (d : Fin e → ℕ) (hd : ∀ x, 0 < d x)
    (h₀ : (∀ x, ¬P + Q ∣ d x) →
      hodgeAmplitude (tangentWeights P Q 0) (univ.val.map (firstMarking Q ∘ Sum.map μ d)) =
        markingAmplitude (framings P Q 0) (univ.val.map (firstMarking Q ∘ Sum.map μ d)))
    (h₁ : hodgeAmplitude (tangentWeights P Q 1) (univ.val.map (secondMarking ∘ d)) =
        markingAmplitude (framings P Q 1) (univ.val.map (secondMarking ∘ d))) :
    HahnSeries.C (algebraMap ℚ ℂ ((∏ j, diskFactor P Q (μ j)) *
        ∏ x, edgeContribution (tangentWeights P Q 0 0) (tangentWeights P Q 0 1)
          (tangentWeights P Q 0 2) (-1) (-1) (d x))) *
      (sideSum (vertexSeries P Q ℂ 0) (Sum.elim (fun j => 1 / (μ j : ℚ))
          fun x => tangentWeights P Q 0 0 / (d x : ℚ)) *
        sideSum (vertexSeries P Q ℂ 1) fun x => tangentWeights P Q 1 0 / (d x : ℚ)) =
      HahnSeries.C ((∏ j, (-1) ^ (P * μ j) * Complex.I / (μ j : ℂ)) *
          ∏ x, (-1) ^ d x / (d x : ℂ)) *
        LaurentSeries.scaleVariable Complex.I_ne_zero (laurentMap (algebraMap ℚ ℂ)
          (markingAmplitude (framings P Q 0) (univ.val.map (firstMarking Q ∘ Sum.map μ d)) *
            markingAmplitude (framings P Q 1) (univ.val.map (secondMarking ∘ d)))) := by
  rw [map_mul (laurentMap (algebraMap ℚ ℂ)), map_mul (LaurentSeries.scaleVariable _), ← h₁, scaleVariable_hodgeAmplitude]
  by_cases hdvd : ∀ x, ¬P + Q ∣ d x
  swap
  · push Not at hdvd
    obtain ⟨x, hx⟩ := hdvd
    have hl : ∏ y, legWeight (tangentWeights P Q 1) ((secondMarking ∘ d) y).1
        ((secondMarking ∘ d) y).2 = 0 :=
      prod_eq_zero (mem_univ x) ((legWeight_one_eq_zero_iff hP hQ hPQ (hd x)).2 hx)
    rw [hl, prod_eq_zero (mem_univ x) (edgeContribution_eq_zero_of_add_dvd hP hQ hPQ (hd x) hx)]
    simp
  rw [← h₀ hdvd, scaleVariable_hodgeAmplitude]
  have e1 : (fun h => flagParameter (tangentWeights P Q 0) ((firstMarking Q ∘ Sum.map μ d) h)) =
      Sum.elim (fun j => 1 / (μ j : ℚ)) fun x => tangentWeights P Q 0 0 / (d x : ℚ) := by
    funext h
    rcases h with j | x
    · exact flagParameter_disc hQ (μ j)
    · rfl
  rw [e1, show (fun x => flagParameter (tangentWeights P Q 1) ((secondMarking ∘ d) x)) =
    fun x => tangentWeights P Q 1 0 / (d x : ℚ) from rfl]
  set S₀ := sideSum (vertexSeries P Q ℂ 0)
    (Sum.elim (fun j => 1 / (μ j : ℚ)) fun x => tangentWeights P Q 0 0 / (d x : ℚ))
  set S₁ := sideSum (vertexSeries P Q ℂ 1) fun x => tangentWeights P Q 1 0 / (d x : ℚ)
  rw [mul_mul_mul_comm (HahnSeries.C _) S₀, ← mul_assoc (HahnSeries.C _) _ (S₀ * S₁), ← map_mul,
    ← map_mul]
  refine congrArg (HahnSeries.C · * _) ?_
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.prod_sum_type,
    prod_congr rfl fun j _ => diskFactor_eq_legWeight (P := P) hQ (hμ j),
    prod_congr rfl fun x _ => edgeContribution_eq_legWeight_mul (Q := Q) hP (hd x)]
  simp only [firstMarking, secondMarking, Function.comp_apply, Sum.map_inl, Sum.map_inr,
    Sum.elim_inl, Sum.elim_inr, prod_mul_distrib, prod_div_distrib, map_mul, map_div₀, map_prod,
    map_pow, map_neg, map_one, map_natCast, prod_const, card_univ, Fintype.card_fin, pow_succ]
  have hI : (-Complex.I) ^ n * Complex.I ^ n = 1 := by rw [← mul_pow]; simp
  have hI2 : (-Complex.I) ^ e * (-Complex.I) ^ e = (-1) ^ e := by rw [← mul_pow]; simp
  rw [pow_add]
  linear_combination
    (-((∏ j, (-1 : ℂ) ^ (P * μ j)) / (∏ j, (μ j : ℂ)) * ((∏ x, (-1 : ℂ) ^ d x) / ∏ x, (d x : ℂ)) *
      (∏ j, algebraMap ℚ ℂ (legWeight (tangentWeights P Q 0) 2 (Q * μ j))) *
      (∏ x, algebraMap ℚ ℂ (legWeight (tangentWeights P Q 0) 0 (d x))) *
      (∏ x, algebraMap ℚ ℂ (legWeight (tangentWeights P Q 1) 0 (d x))))) *
      ((-1) ^ e * hI + (-Complex.I) ^ n * Complex.I ^ n * hI2)

end GromovWitten.TorusKnotBrane

end
