/-
The maps of rings of a step of a crossing form a line.
-/
import Canon.Lemmas.FoamCategories.Comparison.CrossingSpanning

/-!
# Maps of rings between neighbouring webs of a crossing

A map of rings over the corners from `Γ_t` to a neighbour, of the degree of a step and taking rows
to rows, is read at the colourings of the neighbour.  Where the top left takes as many pigments of
the bottom right as possible it is given by one value.  Elsewhere, by descending induction, its
values are divisible by so many differences of pigments that their degree is too small unless
they vanish.  So modulo the rows these maps form a line.

## Main definitions

* `FoamCat.IsRowMap`: the maps of rings.

## Main results

* `FoamCat.IsRowMap.mem_rows_of_down`, `FoamCat.IsRowMap.mem_rows_of_up`: one value decides.
* `FoamCat.IsRowMap.exists_sub_smul_of_down`, `FoamCat.IsRowMap.exists_sub_smul_of_up`: the line.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

open SymModel

variable {k : Type} [Field k] [CharZero k] {a b : ℕ} {t t' : CrossingState a b} {D : ℤ}
  {r C : Finset (Fin (a + b))}

/-- A map of the rings of two webs of a crossing over the ring of the corners, raising the weight
by `D` and taking the rows into the ideal of the rows. -/
structure IsRowMap (t t' : CrossingState a b) (D : ℤ)
    (f₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k) :
    Prop where
  /-- It is linear over the ring of the corners. -/
  map_boundary : ∀ q p, f₀ ((crossingWeb a b t).boundaryInclusion k q * p) =
    (crossingWeb a b t').boundaryInclusion k q * f₀ p
  /-- It raises the weight by `D`. -/
  homogeneous : ∀ p e, IsWeightedHomogeneous MarkedWeb.varDegree p e →
    IsWeightedHomogeneous MarkedWeb.varDegree (f₀ p) (e + D)
  /-- It takes rows to rows. -/
  mem_rows : ∀ p ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k)),
    f₀ p ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k))

omit [CharZero k] in
/-- Combinations are such maps. -/
theorem IsRowMap.sub_smul
    {f₀ g₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k}
    (hf : IsRowMap t t' D f₀) (hg : IsRowMap t t' D g₀) (c : k) :
    IsRowMap t t' D (f₀ - c • g₀) where
  map_boundary q p := by
    rw [LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      hf.map_boundary, hg.map_boundary, mul_sub, mul_smul_comm]
  homogeneous p e hp := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply]
    exact (hf.homogeneous p e hp).sub ((weightedHomogeneousSubmodule k _ _).smul_mem c
      (hg.homogeneous p e hp))
  mem_rows p hp := sub_mem (hf.mem_rows p hp) (Submodule.smul_of_tower_mem _ c (hg.mem_rows p hp))

/-- Independent pigments exist. -/
theorem exists_algebraicIndependent_pigments (k : Type) [Field k] (n : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (x : Fin n → K), AlgebraicIndependent k x :=
  ⟨FractionRing (MvPolynomial (Fin n) k), inferInstance, inferInstance, _,
    (algebraicIndependent_X (Fin n) k).map'
      (f := IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k)
        (FractionRing (MvPolynomial (Fin n) k))) (IsFractionRing.injective _ _)⟩

omit [CharZero k] in
/-- Rows vanish at colourings. -/
theorem colourEval_eq_zero_of_mem (h : IsCrossingColouring t r C)
    {p : MvPolynomial (crossingWeb a b t).Var k}
    (hp : p ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k))) :
    colourEval k t r C p = 0 := by
  obtain ⟨K, _, _, x, hx⟩ := exists_algebraicIndependent_pigments k (a + b)
  refine hx.eq_zero_of_aeval_eq_zero _ ?_
  rw [← aeval_colourPoint_eq]
  induction hp using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    refine (crossingWeb a b t).aeval_colourPoint_rowRight _ h.isColouredAt h.card_colour
      (fun v => pairwise_disjoint_crossing_ins t _ v (fun s hs => ?_) fun v' _ => h.isColouredAt v')
      i
    rcases (isSource_crossingWeb_iff t s).1 hs with rfl | rfl <;> rfl
  | zero => exact map_zero _
  | add f g _ _ hf hg => rw [map_add, hf, hg, add_zero]
  | smul f g _ hg => rw [smul_eq_mul, map_mul, hg, mul_zero]

/-- The values at a colouring of the target, from those of the products of low degree. -/
theorem IsRowMap.colourEval_eq_zero
    {f₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k}
    (hf : IsRowMap t t' D f₀) (h : IsCrossingColouring t' r C)
    (hlow : ∀ r₀, IsCrossingColouring t r₀ C → ∀ g : Fin (b - t.1) → Option (Fin t.1),
      (∀ y i, g y = some i → (i : ℕ) < (t.1 : ℕ) - (C \ leftPigments a b).card) →
        colourEval k t' r C (f₀ (∏ y, lowerVar k t (g y))) = 0) :
    ∀ p, colourEval k t' r C (f₀ p) = 0 := by
  obtain ⟨K, _, _, x, hx⟩ := exists_algebraicIndependent_pigments k (a + b)
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h0 := apply_eq_zero_of_low hx.injective t h.card_top
    ((aeval x).toLinearMap ∘ₗ (colourEval k t' r C).toLinearMap ∘ₗ f₀) (fun q p => ?_)
    (fun p hp => ?_) fun r₀ hr₀ g hg => ?_
  · exact fun p => hx.eq_zero_of_aeval_eq_zero _ (LinearMap.congr_fun h0 p)
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hf.map_boundary, map_mul]
    congr 1
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
    refine congrArg (fun φ : _ →ₐ[k] K => φ q) (MvPolynomial.algHom_ext fun v => ?_)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MarkedWeb.boundaryInclusion, rename_X, colourEval,
      aeval_X, aeval_X]
    exact (map_elemOn (aeval (R := k) x).toRingHom X _ _).trans
      (congrArg (fun φ : Fin (a + b) → K => elemOn φ _ _) (funext fun i => aeval_X (R := k) x i))
  · simp [colourEval_eq_zero_of_mem h (hf.mem_rows p hp)]
  · simp [hlow r₀ hr₀ g hg]

/-- The pigments of the bottom right in the top left lie in the lower rung. -/
theorem IsCrossingColouring.top_sdiff_subset (h : IsCrossingColouring t r C) :
    C \ leftPigments a b ⊆ r := fun i hi => by
  obtain ⟨hiC, hiA⟩ := Finset.mem_sdiff.1 hi
  exact (Finset.mem_union.1 (h.subset hiC)).resolve_left hiA

/-- The sizes of the exchangeable parts. -/
theorem IsCrossingColouring.card_exchangeable (h : IsCrossingColouring t r C) :
    (r \ C).card = (t.1 : ℕ) - (C \ leftPigments a b).card ∧
      (C ∩ leftPigments a b).card = b - (C \ leftPigments a b).card := by
  constructor
  · have : r ∩ C = C \ leftPigments a b := by
      ext i
      have := @h.top_sdiff_subset _ _ _ _ _ i
      have := @Finset.disjoint_left.1 h.disjoint i
      simp only [Finset.mem_inter, Finset.mem_sdiff] at *
      tauto
    rw [← h.card_lower, ← this, ← Finset.card_sdiff_add_card_inter r C]
    omega
  · have := Finset.card_sdiff_add_card_inter C (leftPigments a b)
    have := h.card_top
    omega

omit [CharZero k] in
/-- **Exchange of a pigment of the top left for one of the lower rung.** -/
theorem IsCrossingColouring.exchange (h : IsCrossingColouring t r C) {z w : Fin (a + b)}
    (hz : z ∈ r \ C) (hw : w ∈ C ∩ leftPigments a b) :
    IsCrossingColouring t r (insert z (C.erase w)) ∧
      (insert z (C.erase w) \ leftPigments a b).card = (C \ leftPigments a b).card + 1 ∧
      ∀ p : MvPolynomial (crossingWeb a b t).Var k,
        rename (Function.update id z w) (colourEval k t r (insert z (C.erase w)) p) =
          rename (Function.update id z w) (colourEval k t r C p) := by
  obtain ⟨hzr, hzC⟩ := Finset.mem_sdiff.1 hz
  obtain ⟨hwC, hwA⟩ := Finset.mem_inter.1 hw
  have hzA : z ∉ leftPigments a b := fun hA => Finset.disjoint_left.1 h.disjoint hA hzr
  have hwr : w ∉ r := Finset.disjoint_left.1 h.disjoint hwA
  refine ⟨⟨h.disjoint, h.card_lower, ?_, ?_⟩, ?_, fun p => rename_colourEval_exchange ?_ p⟩
  · exact Finset.insert_subset (Finset.mem_union_right _ hzr)
      ((Finset.erase_subset _ _).trans h.subset)
  · rw [Finset.card_insert_of_notMem fun h' => hzC (Finset.mem_of_mem_erase h'),
      Finset.card_erase_of_mem hwC, h.card_top]
    have : 0 < b := h.card_top ▸ Finset.card_pos.2 ⟨w, hwC⟩
    omega
  · have e : insert z (C.erase w) \ leftPigments a b = insert z (C \ leftPigments a b) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      rcases eq_or_ne i z with rfl | hiz
      · simp [hzA]
      · rcases eq_or_ne i w with rfl | hiw <;> simp_all
    rw [e, Finset.card_insert_of_notMem fun h' => hzC (Finset.mem_sdiff.1 h').1]
  · rintro (s | s) <;> fin_cases s
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨hwC, hzC, rfl⟩)
    · refine Or.inr (Or.inr ⟨Finset.mem_compl.2 hzC, by simp [crossingColour, hwC], ?_⟩)
      ext i
      simp [crossingColour]
      rcases eq_or_ne i w with rfl | hiw
      · simpa using fun h' : i = z => hzC (h' ▸ hwC)
      · simp [hiw]
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ⟨by simp [crossingColour, hzr, hzC], by simp [crossingColour, hwC], ?_⟩)
      ext i
      simp [crossingColour]
      rcases eq_or_ne i w with rfl | hiw
      · simp [hwA, show i ≠ z from fun h' => hzC (h' ▸ hwC)]
      · simp [hiw]
        tauto

omit [CharZero k] in
/-- The differences of the exchangeable pigments divide a value that vanishes at all colourings
one exchange further. -/
theorem prod_dvd_colourEval (h : IsCrossingColouring t r C)
    {q : MvPolynomial (crossingWeb a b t).Var k}
    (hq : ∀ C₁, IsCrossingColouring t r C₁ →
      (C₁ \ leftPigments a b).card = (C \ leftPigments a b).card + 1 →
        colourEval k t r C₁ q = 0) :
    ∏ p ∈ (r \ C) ×ˢ (C ∩ leftPigments a b), (X p.1 - X p.2) ∣ colourEval k t r C q := by
  refine prod_dvd_of_rename_eq_zero ?_ _ subset_rfl fun p hp => ?_
  · exact (Finset.sdiff_disjoint (s := C) (t := r)).mono_right Finset.inter_subset_left
  · obtain ⟨hz, hw⟩ := Finset.mem_product.1 hp
    obtain ⟨h₁, hc, he⟩ := h.exchange (k := k) hz hw
    rw [← he q, hq _ h₁ hc, map_zero]

omit [CharZero k] in
/-- A value that vanishes one exchange further has large degree. -/
theorem le_weight_of_colourEval_ne_zero (h : IsCrossingColouring t r C)
    {q : MvPolynomial (crossingWeb a b t).Var k} {e : ℤ}
    (he : IsWeightedHomogeneous MarkedWeb.varDegree q e)
    (hq : ∀ C₁, IsCrossingColouring t r C₁ →
      (C₁ \ leftPigments a b).card = (C \ leftPigments a b).card + 1 →
        colourEval k t r C₁ q = 0)
    (h0 : colourEval k t r C q ≠ 0) :
    2 * ((((t.1 : ℕ) - (C \ leftPigments a b).card) *
      (b - (C \ leftPigments a b).card) : ℕ) : ℤ) ≤ e := by
  have hdeg := card_le_totalDegree_of_dvd (fun p hp => ?_) h0 (prod_dvd_colourEval h hq)
  · have htot := two_mul_totalDegree_le (isWeightedHomogeneous_colourEval t r C he) h0
    rw [Finset.card_product, h.card_exchangeable.1, h.card_exchangeable.2] at hdeg
    have : ((((t.1 : ℕ) - (C \ leftPigments a b).card) *
        (b - (C \ leftPigments a b).card) : ℕ) : ℤ) ≤ (colourEval k t r C q).totalDegree := by
      exact_mod_cast hdeg
    linarith
  · intro e'
    obtain ⟨hz, hw⟩ := Finset.mem_product.1 hp
    exact (Finset.mem_sdiff.1 hz).2 (e' ▸ (Finset.mem_inter.1 hw).1)

omit [CharZero k] in
/-- The weight of a product of variables of the lower rung. -/
theorem isWeightedHomogeneous_prod_lowerVar (t : CrossingState a b) {m : ℕ}
    (g : Fin m → Option (Fin t.1)) :
    IsWeightedHomogeneous MarkedWeb.varDegree (∏ y, lowerVar k t (g y))
      (2 * ((∑ y, (g y).elim 0 fun i => (i : ℕ) + 1 : ℕ) : ℤ)) := by
  rw [Nat.cast_sum, Finset.mul_sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun y _ => ?_
  cases g y with
  | none => simpa [lowerVar] using isWeightedHomogeneous_one k _
  | some i =>
    exact isWeightedHomogeneous_X k MarkedWeb.varDegree
      (⟨(Sum.inr (0 : Fin 4) : Fin 4 ⊕ Fin 4), i⟩ : (crossingWeb a b t).Var)

/-- The sum of the indices of `m` factors among `1, e_1, …, e_p`. -/
theorem sum_index_le {m c p : ℕ} {g : Fin m → Option (Fin c)}
    (hg : ∀ y i, g y = some i → (i : ℕ) < p) :
    ∑ y, ((g y).elim 0 fun i => (i : ℕ) + 1) ≤ p * m := by
  refine (Finset.sum_le_card_nsmul _ _ p fun y _ => ?_).trans (by simp [mul_comm])
  cases e : g y with
  | none => simp
  | some i => simpa using hg y i e

/-- **Downwards one value decides.** -/
theorem IsRowMap.mem_rows_of_down (hstep : (t'.1 : ℕ) + 1 = t.1)
    {f₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k}
    (hf : IsRowMap t t' (-2 * ((b - t.1 : ℕ) : ℤ)) f₀)
    (h1 : f₀ (lowerVar k t (some ⟨0, by omega⟩) ^ (b - (t.1 : ℕ))) ∈
      Ideal.span (Set.range ((crossingWeb a b t').rowRight k))) :
    ∀ p, f₀ p ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
  refine fun p => mem_span_rowRight_of_colourEval t' fun r C h => ?_
  suffices ∀ m r C, IsCrossingColouring t' r C → b - (C \ leftPigments a b).card = m →
      ∀ p, colourEval k t' r C (f₀ p) = 0 from this _ r C h rfl p
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r C h hm
    refine hf.colourEval_eq_zero h fun r₀ _ g hg => ?_
    by_contra h0
    have hj : (C \ leftPigments a b).card ≤ t'.1 :=
      h.card_lower ▸ Finset.card_le_card h.top_sdiff_subset
    have hb : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
    have hdeg := le_weight_of_colourEval_ne_zero h
      (hf.homogeneous _ _ (isWeightedHomogeneous_prod_lowerVar t g))
      (fun C₁ h₁ hc₁ => ih _ (by omega) r C₁ h₁ rfl _) h0
    set p := (t.1 : ℕ) - (C \ leftPigments a b).card with hp
    rw [show (t'.1 : ℕ) - (C \ leftPigments a b).card = p - 1 by omega] at hdeg
    have hsum := sum_index_le hg
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · have hp1 : p = 1 := by omega
      simp only [hp1, Nat.sub_self, zero_mul, Nat.cast_zero, mul_zero, one_mul] at hdeg hsum
      have heq : ∀ y, g y = some ⟨0, by omega⟩ := by
        intro y
        by_contra hne
        have hnone : g y = none := by
          cases e : g y with
          | none => rfl
          | some i =>
            have := hg y i e
            exact absurd (e.trans (congrArg some (Fin.ext (by simp only; omega)))) hne
        have hlt : ∑ y, ((g y).elim 0 fun i => (i : ℕ) + 1) < ∑ _y : Fin (b - t.1), 1 := by
          refine Finset.sum_lt_sum (fun y' _ => ?_) ⟨y, Finset.mem_univ y, by simp [hnone]⟩
          cases e : g y' with
          | none => simp
          | some i =>
            have := hg y' i e
            simp only [Option.elim_some]
            omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at hlt
        omega
      refine h0 (colourEval_eq_zero_of_mem h ?_)
      rwa [Finset.prod_congr rfl fun y _ => by rw [heq y], Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · have hlt : (p - 1) * (b - t.1) < (p - 1) * (b - (C \ leftPigments a b).card) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hle : ((∑ y, (g y).elim 0 fun i => (i : ℕ) + 1 : ℕ) : ℤ) ≤
          (((p - 1) * (b - t.1) + (b - t.1) : ℕ) : ℤ) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
        exact_mod_cast hsum
      rw [Nat.cast_add] at hle
      have : (((p - 1) * (b - t.1) : ℕ) : ℤ) <
          (((p - 1) * (b - (C \ leftPigments a b).card) : ℕ) : ℤ) := by exact_mod_cast hlt
      linarith

/-- **Upwards the values of one element decide.** -/
theorem IsRowMap.mem_rows_of_up (hstep : (t.1 : ℕ) + 1 = t'.1)
    {f₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k}
    (hf : IsRowMap t t' (2 * ((b - t.1 : ℕ) : ℤ)) f₀)
    (h1 : ∀ r C, IsCrossingColouring t' r C → (C \ leftPigments a b).card = t.1 →
      colourEval k t' r C (f₀ 1) = 0) :
    ∀ p, f₀ p ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
  refine fun p => mem_span_rowRight_of_colourEval t' fun r C h => ?_
  suffices ∀ m r C, IsCrossingColouring t' r C → b - (C \ leftPigments a b).card = m →
      ∀ p, colourEval k t' r C (f₀ p) = 0 from this _ r C h rfl p
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r C h hm
    refine hf.colourEval_eq_zero h fun r₀ h₀ g hg => ?_
    by_contra h0
    have hb : (t'.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t'.1.isLt
    have hj : (C \ leftPigments a b).card ≤ t.1 :=
      h₀.card_lower ▸ Finset.card_le_card h₀.top_sdiff_subset
    have hdeg := le_weight_of_colourEval_ne_zero h
      (hf.homogeneous _ _ (isWeightedHomogeneous_prod_lowerVar t g))
      (fun C₁ h₁ hc₁ => ih _ (by omega) r C₁ h₁ rfl _) h0
    set p := (t.1 : ℕ) - (C \ leftPigments a b).card with hp
    rw [show (t'.1 : ℕ) - (C \ leftPigments a b).card = p + 1 by omega] at hdeg
    have hsum := sum_index_le hg
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · have hnone : ∀ y, g y = none := fun y => by
        cases e : g y with
        | none => rfl
        | some i => have := hg y i e; omega
      refine h0 ?_
      rw [Finset.prod_congr rfl fun y _ => by rw [hnone y]]
      simp only [lowerVar, Finset.prod_const_one]
      exact h1 r C h (by omega)
    · have hlt : (p + 1) * (b - t.1) < (p + 1) * (b - (C \ leftPigments a b).card) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hle : ((∑ y, (g y).elim 0 fun i => (i : ℕ) + 1 : ℕ) : ℤ) ≤
          ((p * (b - t.1) : ℕ) : ℤ) := by exact_mod_cast hsum
      have : (((p + 1) * (b - t.1) : ℕ) : ℤ) <
          (((p + 1) * (b - (C \ leftPigments a b).card) : ℕ) : ℤ) := by exact_mod_cast hlt
      rw [Nat.succ_mul, Nat.cast_add] at this
      linarith

omit [CharZero k] in
/-- An element of weight zero is a scalar. -/
theorem eq_C_of_weight_zero {p : MvPolynomial (crossingWeb a b t).Var k}
    (hp : IsWeightedHomogeneous MarkedWeb.varDegree p 0) : ∃ c, p = MvPolynomial.C c := by
  refine ⟨p.coeff 0, MvPolynomial.ext _ _ fun μ => ?_⟩
  rw [coeff_C]
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · rw [if_neg (Ne.symm hμ)]
    by_contra hc
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.2 hμ
    have hw := hp hc
    rw [Finsupp.weight_apply, Finsupp.sum] at hw
    have : 0 < ∑ u ∈ μ.support, μ u • MarkedWeb.varDegree u :=
      Finset.sum_pos (fun u hu => nsmul_pos (by simp [MarkedWeb.varDegree])
        (Finsupp.mem_support_iff.1 hu)) ⟨v, hv⟩
    exact absurd hw this.ne'

/-- **The line, downwards.** -/
theorem IsRowMap.exists_sub_smul_of_down (hstep : (t'.1 : ℕ) + 1 = t.1)
    {f₀ g₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k}
    (hf : IsRowMap t t' (-2 * ((b - t.1 : ℕ) : ℤ)) f₀)
    (hg : IsRowMap t t' (-2 * ((b - t.1 : ℕ) : ℤ)) g₀)
    (hne : ∃ p, g₀ p ∉ Ideal.span (Set.range ((crossingWeb a b t').rowRight k))) :
    ∃ c : k, ∀ p, (f₀ - c • g₀) p ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
  have hv : IsWeightedHomogeneous MarkedWeb.varDegree
      (lowerVar k t (some ⟨0, by omega⟩) ^ (b - (t.1 : ℕ))) (2 * ((b - t.1 : ℕ) : ℤ)) := by
    convert isWeightedHomogeneous_prod_lowerVar (k := k) t (m := b - t.1)
      (fun _ => some ⟨0, by omega⟩) using 1
    · simp
    · simp
  obtain ⟨cf, hcf⟩ := eq_C_of_weight_zero (by simpa using hf.homogeneous _ _ hv)
  obtain ⟨cg, hcg⟩ := eq_C_of_weight_zero (by simpa using hg.homogeneous _ _ hv)
  have hcg0 : cg ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp⟩ := hne
    exact hp (hg.mem_rows_of_down hstep (by simp [hcg]) p)
  refine ⟨cf / cg, (hf.sub_smul hg _).mem_rows_of_down hstep ?_⟩
  simp [hcf, hcg, smul_eq_C_mul, ← map_mul, div_mul_cancel₀ _ hcg0]

/-- The sizes of the classes of pigments of a colouring. -/
theorem IsCrossingColouring.card_class (h : IsCrossingColouring t r C) (x y z : Bool) :
    (Finset.univ.filter fun i =>
        decide (i ∈ leftPigments a b) = x ∧ decide (i ∈ r) = y ∧ decide (i ∈ C) = z).card =
      match x, y, z with
      | true, true, _ => 0
      | true, false, true => b - (C \ leftPigments a b).card
      | true, false, false => a - (b - (C \ leftPigments a b).card)
      | false, true, true => (C \ leftPigments a b).card
      | false, true, false => (t.1 : ℕ) - (C \ leftPigments a b).card
      | false, false, true => 0
      | false, false, false => b - t.1 := by
  have hdis := h.disjoint
  have hsub := h.subset
  have hAr : ∀ i, i ∈ leftPigments a b → i ∉ r := fun _ hi => Finset.disjoint_left.1 hdis hi
  have hJr := h.top_sdiff_subset
  obtain ⟨hrC, hCA⟩ := h.card_exchangeable
  have hrB : r ⊆ (leftPigments a b)ᶜ := fun i hi => Finset.mem_compl.2 fun hA => hAr i hA hi
  rcases x <;> rcases y <;> rcases z
  · rw [show (b : ℕ) - t.1 = ((leftPigments a b)ᶜ \ r).card by
      rw [Finset.card_sdiff_of_subset hrB, card_compl_leftPigments, h.card_lower]]
    congr 1
    ext i
    have := @hJr i
    simp at *
    tauto
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => ?_)
    have := @hsub i
    simp at *
    tauto
  · dsimp only
    rw [← hrC]
    congr 1
    ext i
    have := hAr i
    simp
    tauto
  · dsimp only
    congr 1
    ext i
    have := @hJr i
    have := hAr i
    simp at *
    tauto
  · have := Finset.card_sdiff_add_card_inter (leftPigments a b) C
    rw [card_leftPigments, Finset.inter_comm (leftPigments a b) C, hCA] at this
    rw [show a - (b - (C \ leftPigments a b).card) = (leftPigments a b \ C).card by omega]
    congr 1
    ext i
    have := hAr i
    simp
    tauto
  · dsimp only
    rw [← hCA]
    congr 1
    ext i
    have := hAr i
    simp
    tauto
  all_goals
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ => ?_)
    have := hAr i
    simp
    tauto

/-- Colourings with as many forced pigments differ by a permutation of the pigments. -/
theorem IsCrossingColouring.exists_perm {r₁ C₁ : Finset (Fin (a + b))}
    (h : IsCrossingColouring t r C) (h₁ : IsCrossingColouring t r₁ C₁)
    (hcard : (C₁ \ leftPigments a b).card = (C \ leftPigments a b).card) :
    ∃ σ : Equiv.Perm (Fin (a + b)),
      (leftPigments a b).image σ = leftPigments a b ∧ r.image σ = r₁ ∧ C.image σ = C₁ := by
  let key : Finset (Fin (a + b)) → Finset (Fin (a + b)) → Fin (a + b) → Bool × Bool × Bool :=
    fun r C i => (decide (i ∈ leftPigments a b), decide (i ∈ r), decide (i ∈ C))
  have hfib : ∀ c, Nonempty ({i // key r C i = c} ≃ {i // key r₁ C₁ i = c}) := by
    rintro ⟨x, y, z⟩
    refine Fintype.card_eq.1 ?_
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e := h.card_class x y z
    have e₁ := h₁.card_class x y z
    rw [hcard] at e₁
    simp only [key, Prod.mk.injEq]
    exact e.trans e₁.symm
  let σ : Equiv.Perm (Fin (a + b)) := Equiv.ofFiberEquiv fun c => (hfib c).some
  have hσ : ∀ i, key r₁ C₁ (σ i) = key r C i := fun i => Equiv.ofFiberEquiv_map _ i
  have himage : ∀ {S S' : Finset (Fin (a + b))}, (∀ i, σ i ∈ S' ↔ i ∈ S) → S.image σ = S' :=
    fun {S S'} hS => Finset.ext fun j => by
      rw [Finset.mem_image]
      refine ⟨fun ⟨i, hi, e⟩ => e ▸ (hS i).2 hi, fun hj => ⟨σ.symm j, ?_, by simp⟩⟩
      rw [← hS]
      simpa using hj
  simp only [key, Prod.mk.injEq, decide_eq_decide] at hσ
  exact ⟨σ, himage fun i => (hσ i).1, himage fun i => (hσ i).2.1, himage fun i => (hσ i).2.2⟩

/-- **The line, upwards.** -/
theorem IsRowMap.exists_sub_smul_of_up (hstep : (t.1 : ℕ) + 1 = t'.1)
    {f₀ g₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k}
    (hf : IsRowMap t t' (2 * ((b - t.1 : ℕ) : ℤ)) f₀)
    (hg : IsRowMap t t' (2 * ((b - t.1 : ℕ) : ℤ)) g₀)
    (hne : ∃ p, g₀ p ∉ Ideal.span (Set.range ((crossingWeb a b t').rowRight k))) :
    ∃ c : k, ∀ p, (f₀ - c • g₀) p ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
  obtain ⟨r, C, h, hcard, hg1⟩ : ∃ r C, IsCrossingColouring t' r C ∧
      (C \ leftPigments a b).card = t.1 ∧ colourEval k t' r C (g₀ 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨p, hp⟩ := hne
    exact hp (hg.mem_rows_of_up hstep (fun r C hr hc => hall r C hr hc) p)
  have hhigh : ∀ {f₁ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k]
        MvPolynomial (crossingWeb a b t').Var k}, IsRowMap t t' (2 * ((b - t.1 : ℕ) : ℤ)) f₁ →
      ∀ C₁, IsCrossingColouring t' r C₁ →
        (C₁ \ leftPigments a b).card = (C \ leftPigments a b).card + 1 →
          colourEval k t' r C₁ (f₁ 1) = 0 := fun {f₁} hf₁ C₁ h₁ hc₁ => by
    refine hf₁.colourEval_eq_zero h₁ (fun r₀ h₀ => ?_) 1
    have := h₀.card_lower ▸ Finset.card_le_card h₀.top_sdiff_subset
    omega
  set P₀ := ∏ p ∈ (r \ C) ×ˢ (C ∩ leftPigments a b),
    (X p.1 - X p.2 : MvPolynomial (Fin (a + b)) k)
  have hval : ∀ {f₁ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k]
        MvPolynomial (crossingWeb a b t').Var k}, IsRowMap t t' (2 * ((b - t.1 : ℕ) : ℤ)) f₁ →
      ∃ u : k, colourEval k t' r C (f₁ 1) = MvPolynomial.C u * P₀ := fun {f₁} hf₁ => by
    obtain ⟨Q, hQ⟩ := prod_dvd_colourEval h (hhigh hf₁)
    rcases eq_or_ne (colourEval k t' r C (f₁ 1)) 0 with h0 | h0
    · exact ⟨0, by rw [h0, map_zero, zero_mul]⟩
    have hne' : ∀ p ∈ (r \ C) ×ˢ (C ∩ leftPigments a b), p.1 ≠ p.2 := fun p hp e => by
      obtain ⟨hz, hw⟩ := Finset.mem_product.1 hp
      exact (Finset.mem_sdiff.1 hz).2 (e ▸ (Finset.mem_inter.1 hw).1)
    have hP0 : P₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp e =>
      hne' p hp (X_injective (sub_eq_zero.1 e))
    have hQ0 : Q ≠ 0 := fun e => h0 (by rw [hQ, e, mul_zero])
    have htot := two_mul_totalDegree_le (isWeightedHomogeneous_colourEval t' r C
      (hf₁.homogeneous 1 0 (isWeightedHomogeneous_one k _))) h0
    have hP := card_le_totalDegree_of_dvd hne' hP0 dvd_rfl
    rw [Finset.card_product, h.card_exchangeable.1, h.card_exchangeable.2, hcard,
      show (t'.1 : ℕ) - t.1 = 1 by omega, one_mul] at hP
    rw [hQ, totalDegree_mul_of_isDomain hP0 hQ0] at htot
    have hQdeg : Q.totalDegree = 0 := by omega
    exact ⟨Q.coeff 0, by rw [hQ, mul_comm, ← totalDegree_eq_zero_iff_eq_C.1 hQdeg]⟩
  obtain ⟨u, hu⟩ := hval hf
  obtain ⟨v, hv⟩ := hval hg
  have hv0 : v ≠ 0 := fun e => hg1 (by rw [hv, e, map_zero, zero_mul])
  refine ⟨u / v, (hf.sub_smul hg _).mem_rows_of_up hstep fun r₁ C₁ h₁ hcard₁ => ?_⟩
  obtain ⟨σ, hσ, hσr, hσC⟩ := h.exists_perm h₁ (hcard₁.trans hcard.symm)
  rw [← hσr, ← hσC, ← rename_colourEval_perm t' hσ r C]
  refine (congrArg (rename σ) ?_).trans (map_zero _)
  rw [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, hu, hv, smul_eq_C_mul,
    ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hv0, sub_self]

end FoamCat

end
