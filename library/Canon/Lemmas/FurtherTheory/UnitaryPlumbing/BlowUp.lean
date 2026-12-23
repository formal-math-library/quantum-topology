/-
The U(N) invariant of a plumbed 3-manifold under blow-ups.
-/
import Canon.ChernSimons.UnitaryPlumbing.Chamber
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Inertia.Reindex

/-!
# A leaf of framing `±1`

A leaf of framing `ε = ±1` at a vertex, whose framing changes by `ε`, is a blow-up: the plumbed
3-manifold is the same.  The sum over the colours of the leaf is the value of an unknot of framing
`ε`, and the linking matrix gains one eigenvalue of the sign of `ε`.

## Main results

* `FurtherTheory.UnitaryPlumbing.IsBlowUpAt.value_eq`: the invariant does not change.
-/

noncomputable section

open Finset Matrix
open scoped Real

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

variable {N k s : ℕ} {Γ : Plumbing.Graph s} {Γ' : Plumbing.Graph (s + 1)} {v : Fin s} {ε : ℤ}

/-- `Γ'` is `Γ` with a new leaf of framing `ε` at `v`, whose framing changes by `ε`. -/
structure IsBlowUpAt (Γ : Plumbing.Graph s) (Γ' : Plumbing.Graph (s + 1)) (v : Fin s) (ε : ℤ) :
    Prop where
  /-- The old vertices are joined as before. -/
  adj_old : ∀ i j : Fin s, Γ'.graph.Adj i.castSucc j.castSucc ↔ Γ.graph.Adj i j
  /-- The new vertex is a leaf at `v`. -/
  adj_new : ∀ i : Fin s, Γ'.graph.Adj i.castSucc (Fin.last s) ↔ i = v
  /-- Only the framing of `v` changes. -/
  weight_old : ∀ i : Fin s, Γ'.weight i.castSucc = Γ.weight i + if i = v then ε else 0
  /-- The framing of the leaf. -/
  weight_new : Γ'.weight (Fin.last s) = ε

namespace IsBlowUpAt

/-- The linking matrix on old and new vertices. -/
theorem submatrix_linkingMatrix (h : IsBlowUpAt Γ Γ' v ε) (hε : ε = 1 ∨ ε = -1) :
    (Γ'.linkingMatrix.map (Int.cast : ℤ → ℝ)).submatrix finSumFinEquiv finSumFinEquiv =
      (fromBlocks 1 0 (Matrix.of fun _ j => (ε : ℝ) * (Pi.single v 1 : Fin s → ℝ) j) 1)ᵀ *
        fromBlocks (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)) 0 0
          (Matrix.diagonal fun _ : Fin 1 => (ε : ℝ)) *
        fromBlocks 1 0 (Matrix.of fun _ j => (ε : ℝ) * (Pi.single v 1 : Fin s → ℝ) j) 1 := by
  classical
  have hε2 : (ε : ℝ) * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  ext a b
  rcases a with i | i <;> rcases b with j | j
  · have hij : (i.castSucc = j.castSucc) ↔ i = j := Fin.castSucc_inj
    have h1 : ((ε : ℝ) * (Pi.single v 1 : Fin s → ℝ) i) *
        (ε * (ε * (Pi.single v 1 : Fin s → ℝ) j)) = if i = j ∧ i = v then (ε : ℝ) else 0 := by
      by_cases hi : i = v
      · by_cases hj : j = v
        · subst hi; subst hj; simp [hε2]
        · have : i ≠ j := fun e => hj (e ▸ hi)
          simp [hj, this]
      · simp [hi]
    change (((Γ'.linkingMatrix i.castSucc j.castSucc : ℤ) : ℝ)) = _
    simp only [Plumbing.Graph.linkingMatrix, Matrix.of_apply, hij, h.adj_old, h.weight_old]
    simp only [fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply, transpose_apply,
      Matrix.of_apply, Fin.sum_univ_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.map_apply, Matrix.mul_zero, add_zero, zero_add, diagonal_apply_eq]
    simp only [mul_assoc] at h1 ⊢
    rw [h1]
    by_cases e : i = j
    · subst e
      by_cases hi : i = v <;> simp [hi]
    · simp [e]
  · have hj : finSumFinEquiv (Sum.inr j : Fin s ⊕ Fin 1) = Fin.last s := by
      ext; simp [Subsingleton.elim j 0]
    rw [submatrix_apply, hj]
    change (((Γ'.linkingMatrix i.castSucc (Fin.last s) : ℤ) : ℝ)) = _
    by_cases hi : i = v <;>
      simp [Plumbing.Graph.linkingMatrix, h.adj_new, hi, Matrix.mul_apply, hε2,
        Fin.castSucc_ne_last, Subsingleton.elim j 0]
  · have hi : finSumFinEquiv (Sum.inr i : Fin s ⊕ Fin 1) = Fin.last s := by
      ext; simp [Subsingleton.elim i 0]
    rw [submatrix_apply, hi]
    change (((Γ'.linkingMatrix (Fin.last s) j.castSucc : ℤ) : ℝ)) = _
    by_cases hj : j = v <;>
      simp [Plumbing.Graph.linkingMatrix, h.adj_new, hj, Matrix.mul_apply, hε2,
        Γ'.graph.adj_comm (Fin.last s), (Fin.castSucc_ne_last _).symm, Subsingleton.elim i 0]
  · have hi : ∀ i, finSumFinEquiv (Sum.inr i : Fin s ⊕ Fin 1) = Fin.last s := fun i => by
      ext; simp [Subsingleton.elim i 0]
    rw [submatrix_apply, hi, hi]
    simp [Plumbing.Graph.linkingMatrix, h.weight_new, Subsingleton.elim i 0,
      Subsingleton.elim j 0]

/-- The linking matrix gains one eigenvalue of the sign of `ε`. -/
theorem inertia_eq (h : IsBlowUpAt Γ Γ' v ε) (hε : ε = 1 ∨ ε = -1) :
    (Γ'.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia =
        (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia + (if ε = 1 then 1 else 0) ∧
      (Γ'.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia =
        (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia + (if ε = 1 then 0 else 1) := by
  have hP : IsUnit (fromBlocks (1 : Matrix (Fin s) (Fin s) ℝ) 0
      (Matrix.of fun (_ : Fin 1) j => (ε : ℝ) * (Pi.single v 1 : Fin s → ℝ) j) 1).det := by
    rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
    exact isUnit_one
  have hB : (fromBlocks (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)) 0 0
      (Matrix.diagonal fun _ : Fin 1 => (ε : ℝ))).IsHermitian := by
    have hs : (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).IsHermitian := by
      ext i j
      simp [Γ.linkingMatrix_isSymm.apply i j]
    refine IsHermitian.fromBlocks hs (by simp) ?_
    ext i j
    simp [Subsingleton.elim i j]
  rw [← posInertia_submatrix_equiv finSumFinEquiv, ← negInertia_submatrix_equiv finSumFinEquiv,
    h.submatrix_linkingMatrix hε, hB.posInertia_congr _ hP, hB.negInertia_congr _ hP,
    posInertia_fromBlocks_zero, negInertia_fromBlocks_zero, posInertia_diagonal,
    negInertia_diagonal]
  rcases hε with rfl | rfl <;> norm_num

/-- The degrees of the old vertices and of the leaf. -/
theorem degree_eq (h : IsBlowUpAt Γ Γ' v ε) :
    (∀ i : Fin s, (Γ'.degree i.castSucc : ℤ) = Γ.degree i + if i = v then 1 else 0) ∧
      (Γ'.degree (Fin.last s) : ℤ) = 1 := by
  classical
  refine ⟨fun i => ?_, ?_⟩
  · rw [degree_eq_sum, degree_eq_sum, Fin.sum_univ_castSucc]
    simp only [h.adj_old, h.adj_new]
  · rw [degree_eq_sum, Fin.sum_univ_castSucc]
    simp [Γ'.graph.adj_comm (Fin.last s), h.adj_new]

open Classical in
/-- A product over the edges of the blow-up. -/
theorem prod_edges {M : Type*} [CommMonoid M] (h : IsBlowUpAt Γ Γ' v ε)
    (f : Fin (s + 1) → Fin (s + 1) → M) :
    ∏ e ∈ univ.filter fun e : Fin (s + 1) × Fin (s + 1) => e.1 < e.2 ∧ Γ'.graph.Adj e.1 e.2,
        f e.1 e.2 =
      (∏ e ∈ univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2,
        f e.1.castSucc e.2.castSucc) * f v.castSucc (Fin.last s) := by
  rw [prod_filter, prod_filter, Fintype.prod_prod_type, Fintype.prod_prod_type,
    Fin.prod_univ_castSucc]
  have hlast : ∀ b : Fin (s + 1), ¬ Fin.last s < b := fun b => not_lt.2 (Fin.le_last b)
  simp only [hlast, false_and, if_false, prod_const_one, mul_one]
  simp only [Fin.prod_univ_castSucc, h.adj_old, h.adj_new, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, true_and, prod_mul_distrib]
  congr 1
  exact Finset.prod_ite_eq' univ v (fun i => f i.castSucc (Fin.last s)) |>.trans (by simp)

end IsBlowUpAt

/-- A sum over colourings, the last vertex apart. -/
theorem finsum_mem_pi_snoc {X : Type*} {T : Fin (s + 1) → Set X} (hT : ∀ i, (T i).Finite)
    (F : (Fin (s + 1) → X) → ℂ) :
    ∑ᶠ α ∈ Set.univ.pi T, F α = ∑ᶠ α ∈ Set.univ.pi fun i : Fin s => T i.castSucc,
      ∑ᶠ b ∈ T (Fin.last s), F (Fin.snoc α b) := by
  have h1 : (Set.univ.pi T).Finite := Set.Finite.pi hT
  have h2 : (Set.univ.pi fun i : Fin s => T i.castSucc).Finite := Set.Finite.pi fun i => hT _
  rw [finsum_mem_eq_finite_toFinset_sum _ h1, finsum_mem_eq_finite_toFinset_sum _ h2]
  simp only [finsum_mem_eq_finite_toFinset_sum _ (hT (Fin.last s))]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun α => (Fin.init α, α (Fin.last s)))
    (fun p => Fin.snoc (α := fun _ => X) p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro α hα
    rw [Set.Finite.mem_toFinset] at hα
    simp only [mem_product, Set.Finite.mem_toFinset]
    exact ⟨fun i _ => hα i.castSucc (Set.mem_univ _), hα _ (Set.mem_univ _)⟩
  · rintro ⟨α, b⟩ hp
    simp only [mem_product, Set.Finite.mem_toFinset] at hp
    rw [Set.Finite.mem_toFinset]
    intro i _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hp.2
    · simpa using hp.1 j (Set.mem_univ _)
  · intro α _; exact Fin.snoc_init_self α
  · rintro ⟨α, b⟩ _; simp
  · intro α _; exact congrArg F (Fin.snoc_init_self α).symm

namespace IsBlowUpAt

/-- **The sum over the colours of the leaf** is the value of the unknot of framing `ε`. -/
theorem kirbySum_eq (h : IsBlowUpAt Γ Γ' v ε) (hε : ε = 1 ∨ ε = -1) (hl : 0 < k + N)
    (c : Fin (s + 1) → ℤ)
    (hc : Γ'.linkingMatrix.mulVec c (Fin.last s) ≡ Γ'.weight (Fin.last s) [ZMOD 2]) :
    chamberKirbySum N k Γ' c = chamberKirbySum N k (Plumbing.singleVertex ε) 1 *
      chamberKirbySum N k Γ fun i => c i.castSucc := by
  classical
  set S := unitarySMatrix N k (weylVector N) (weylVector N) with hS
  have hS0 : S ≠ 0 := vacuum_ne_zero hl
  have hfin : ∀ e, (unitaryChamber N k e).Finite := fun e => by
    rw [unitaryChamber_eq_image]
    exact (Set.toFinite _).image _
  have hpar : Even (c v.castSucc + c (Fin.last s) + 1) := by
    rw [linkingMatrix_mulVec, h.weight_new, Fin.sum_univ_castSucc] at hc
    simp only [Γ'.graph.adj_comm (Fin.last s), h.adj_new, SimpleGraph.irrefl, if_false, add_zero,
      Finset.sum_ite_eq', mem_univ, if_true] at hc
    obtain ⟨t, ht⟩ := hc.symm.dvd
    rcases hε with rfl | rfl
    · exact ⟨t + 1, by linarith⟩
    · exact ⟨t + c (Fin.last s), by linarith⟩
  rw [chamberKirbySum_unknot hl hε, chamberKirbySum, chamberKirbySum, unitaryKirbySum,
    unitaryKirbySum, finsum_mem_pi_snoc fun i => hfin _,
    finsum_mem_eq_finite_toFinset_sum _ (Set.Finite.pi fun i => hfin _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.Finite.pi fun i => hfin _), mul_sum]
  refine sum_congr rfl fun α hα => ?_
  rw [Set.Finite.mem_toFinset] at hα
  have hv0 : unitaryDimension N k (α v) ≠ 0 := unitaryDimension_ne_zero hl (hα v (Set.mem_univ _))
  have hθ0 : unitaryTwist N k (α v) ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨hdold, hdnew⟩ := h.degree_eq
  have hterm : ∀ b, (∏ u, unitaryDimension N k (Fin.snoc (α := fun _ => Fin N → ℝ) α b u)) *
      unitaryLinkValue N k Γ' (Fin.snoc α b) =
        ((∏ u, unitaryDimension N k (α u)) * unitaryLinkValue N k Γ α) *
          ((unitaryDimension N k (α v))⁻¹ * unitaryTwist N k (α v) ^ ε) *
          (unitarySMatrix N k (α v) b * unitaryTwist N k b ^ ε *
            unitarySMatrix N k (weylVector N) b) / S ^ 2 := fun b => by
    have hvert : (∏ u : Fin s, unitaryDimension N k (α u) ^ (1 - (Γ'.degree u.castSucc : ℤ)) *
        unitaryTwist N k (α u) ^ Γ'.weight u.castSucc) =
          ((unitaryDimension N k (α v))⁻¹ * unitaryTwist N k (α v) ^ ε) *
            ∏ u, unitaryDimension N k (α u) ^ (1 - (Γ.degree u : ℤ)) *
              unitaryTwist N k (α u) ^ Γ.weight u := by
      rw [← mul_prod_erase _ _ (mem_univ v), ← mul_prod_erase _ (fun u =>
        unitaryDimension N k (α u) ^ (1 - (Γ.degree u : ℤ)) * unitaryTwist N k (α u) ^ Γ.weight u)
        (mem_univ v), prod_congr rfl fun u hu => by
          rw [hdold, h.weight_old, if_neg (ne_of_mem_erase hu), if_neg (ne_of_mem_erase hu),
            add_zero, add_zero], hdold, h.weight_old, if_pos rfl, if_pos rfl, zpow_add₀ hθ0,
        show 1 - ((Γ.degree v : ℤ) + 1) = 1 - (Γ.degree v : ℤ) + -1 by ring, zpow_add₀ hv0,
        _root_.zpow_neg_one]
      ring
    rw [unitaryLinkValue, h.prod_edges fun i j => unitarySMatrix N k
      (Fin.snoc (α := fun _ => Fin N → ℝ) α b i) (Fin.snoc (α := fun _ => Fin N → ℝ) α b j) / S,
      Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, unitaryLinkValue]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hvert, hdnew, h.weight_new, sub_self, zpow_zero, one_mul,
      show unitaryDimension N k b = unitarySMatrix N k (weylVector N) b / S from rfl, ← hS]
    field_simp
  rw [finsum_mem_congr rfl fun b _ => hterm b]
  have hmul : ∀ f : (Fin N → ℝ) → ℂ, ∀ x : ℂ, ∑ᶠ b ∈ unitaryChamber N k
      (((k : ℤ) + 1) * c (Fin.last s)), x * f b / S ^ 2 = x * (∑ᶠ b ∈ unitaryChamber N k
      (((k : ℤ) + 1) * c (Fin.last s)), f b) / S ^ 2 := fun f x => by
    rw [finsum_mem_eq_finite_toFinset_sum _ (hfin _), finsum_mem_eq_finite_toFinset_sum _ (hfin _),
      mul_sum, sum_div]
  rw [hmul, sum_unitarySMatrix_twist hl hε (D := (N : ℤ) - 1 + ((k : ℤ) + 1) * c v.castSucc) ?_ ?_,
    show unitarySMatrix N k (weylVector N) (α v) = S * unitaryDimension N k (α v) from
      (mul_div_cancel₀ _ hS0).symm]
  · rw [_root_.zpow_neg, ← hS]
    have hθε : unitaryTwist N k (α v) ^ ε ≠ 0 := zpow_ne_zero _ hθ0
    field_simp
  · intro i
    obtain ⟨n, hn⟩ := (hα v (Set.mem_univ _)).2 i |>.2.2
    refine ⟨(i : ℤ) - ((N : ℤ) - 1) + n, ?_⟩
    rw [hn, weylVector]
    push_cast
    ring
  · obtain ⟨t, ht⟩ := hpar
    exact ⟨(N : ℤ) - 1 + ((k : ℤ) + 1) * t, by push_cast; linear_combination ((k : ℤ) + 1) * ht⟩

/-- The old graph is a forest if the new one is. -/
theorem isAcyclic (h : IsBlowUpAt Γ Γ' v ε) (hΓ' : Γ'.graph.IsAcyclic) : Γ.graph.IsAcyclic :=
  hΓ'.comap ⟨Fin.castSucc, fun {i j} hij => (h.adj_old i j).2 hij⟩ (Fin.castSucc_injective s)

/-- The determinants agree up to the sign `ε`. -/
theorem det_eq (h : IsBlowUpAt Γ Γ' v ε) (hε : ε = 1 ∨ ε = -1) :
    Γ'.linkingMatrix.det = ε * Γ.linkingMatrix.det := by
  have hdet := congrArg Matrix.det (h.submatrix_linkingMatrix hε)
  rw [det_submatrix_equiv_self, det_mul, det_mul, det_transpose, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₁₂, det_one, det_one, det_diagonal, ← Int.cast_det, ← Int.cast_det] at hdet
  have hdet' : ((Γ'.linkingMatrix.det : ℤ) : ℝ) = ((ε * Γ.linkingMatrix.det : ℤ) : ℝ) := by
    rw [hdet, Fin.prod_univ_one]
    push_cast
    ring
  exact_mod_cast hdet'

/-- A characteristic sublink of the new link restricts to one of the old link. -/
theorem characteristic (h : IsBlowUpAt Γ Γ' v ε) (hε : ε = 1 ∨ ε = -1) (c : Fin (s + 1) → ℤ)
    (hc : ∀ u, Γ'.linkingMatrix.mulVec c u ≡ Γ'.weight u [ZMOD 2]) (i : Fin s) :
    Γ.linkingMatrix.mulVec (fun i => c i.castSucc) i ≡ Γ.weight i [ZMOD 2] := by
  classical
  have h1 := (hc i.castSucc).dvd
  have h2 := (hc (Fin.last s)).dvd
  rw [linkingMatrix_mulVec, Fin.sum_univ_castSucc] at h1 h2
  simp only [h.adj_old, h.adj_new, h.weight_old, h.weight_new, Γ'.graph.adj_comm (Fin.last s),
    SimpleGraph.irrefl, if_false, add_zero, Finset.sum_ite_eq', mem_univ, if_true] at h1 h2
  rw [Int.modEq_iff_dvd, linkingMatrix_mulVec]
  by_cases hi : i = v
  · subst hi
    simp only [if_true] at h1
    obtain ⟨t₁, h1⟩ := h1
    obtain ⟨t₂, h2⟩ := h2
    rcases hε with rfl | rfl
    · exact ⟨t₁ - t₂, by linear_combination h1 - h2⟩
    · exact ⟨t₁ + t₂ + 1, by linear_combination h1 + h2⟩
  · simpa [hi] using h1

/-- **A blow-up does not change the invariant.** -/
theorem value_eq (h : IsBlowUpAt Γ Γ' v ε) (hε : ε = 1 ∨ ε = -1) (hl : 0 < k + N)
    {hΓ hΓ' hdet hdet'} (c : Fin (s + 1) → ℤ) {hc hc'} :
    unitaryPlumbingValue N k Γ' hΓ' hdet' c hc' =
      unitaryPlumbingValue N k Γ hΓ hdet (fun i => c i.castSucc) hc := by
  have h1 : chamberKirbySum N k (Plumbing.singleVertex 1) 1 ≠ 0 := by
    rw [chamberKirbySum_unknot hl (Or.inl rfl)]
    exact div_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _)) (vacuum_ne_zero hl)
  have h2 : chamberKirbySum N k (Plumbing.singleVertex (-1)) 1 ≠ 0 := by
    rw [chamberKirbySum_unknot hl (Or.inr rfl)]
    exact div_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _)) (vacuum_ne_zero hl)
  obtain ⟨hp, hn⟩ := h.inertia_eq hε
  rw [unitaryPlumbingValue_eq_chamber, unitaryPlumbingValue_eq_chamber,
    h.kirbySum_eq hε hl c (hc' _), hp, hn]
  rcases hε with rfl | rfl <;> norm_num <;> rw [pow_succ] <;> field_simp

end IsBlowUpAt

end FurtherTheory.UnitaryPlumbing

end
