/-
Zip is not zero at zero for a crossing of two strands.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CrossingRoundTrip
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.CurlZip

/-!
# Zip at zero

For `gl_2` zip and unzip at a crossing multiply each colouring with a thick edge by a square root
of `(x₁ - x₂)²`, which no symmetric polynomial is.  So where there are classes in the degrees `-1`
and `1` only, zip takes the lowest to a class that is not zero at `x₁ = x₂ = 0`.

* `GlFoam.StateSpace.exists_lowest`: the criterion for two foams.
* `GlFoam.DrawnDiagram.exists_diagonal`: zip and unzip at a crossing satisfy it.
* `GlFoam.CurlZip.exists_lowest`: the case of a positive curl.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open MvPolynomial

namespace StateSpace

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- A combination of foams out of the web as a functional on the state space. -/
noncomputable def pairWith (v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ) :
    StateSpace N ℚ Γ →ₗ[SymPoly N ℚ] SymPoly N ℚ :=
  Submodule.liftQ _ ((foamPairing N ℚ Γ).flip v) fun u hu => by
    simp [LinearMap.mem_ker.1 hu]

/-- Such a functional adds its degree to that of a class. -/
theorem isSymDegree_pairWith {v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ} {e j : ℤ}
    (hv : v ∈ foamSpanPart N Γ PlaneWeb.empty e) {x : StateSpace N ℚ Γ}
    (hx : x ∈ part N ℚ Γ j) : IsSymDegree (pairWith v x) (j + e) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, d, F, hp, hF, hd, rfl⟩ := hx
    rw [foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact isSymDegree_foamPairing (Submodule.subset_span ⟨p, d, F, hp, hF, hd, rfl⟩) hv
  | zero => rw [map_zero]; exact IsSymDegree.zero _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact fun s hs => hx s (MvPolynomial.support_smul hs)

/-- A functional after two foams is read from the colours. -/
theorem pairWith_foamMap_foamMap (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ)
    (v : FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ)
    (u : FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ) :
    symPolyMap N (pairWith v (foamMap N ℚ W' (foamMap N ℚ W (Submodule.Quotient.mk u)))) =
      Matrix.vecMul (colourRow N u) (combinationMatrix N (Finsupp.single W 1) *
        combinationMatrix N (Finsupp.single W' 1)) ⬝ᵥ colourColumn N v := by
  induction u using Finsupp.induction_linear with
  | zero => simp [colourRow_zero]
  | add u u' hu hu' =>
    simp only [Submodule.Quotient.mk_add, map_add, hu, hu', colourRow_add, Matrix.add_vecMul,
      add_dotProduct]
  | single F p =>
    rw [← Matrix.vecMul_vecMul, ← colourRow_stack, ← colourRow_stack, ← foamPairing_colour]
    congr 1
    have h : Finsupp.single F p = p • Finsupp.single F (1 : SymPoly N ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, Submodule.Quotient.mk_smul, map_smul, map_smul, ← foamClass, foamMap_foamClass,
      foamMap_foamClass, foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
      smul_eq_mul, mul_one]
    rfl

/-- A polynomial of negative degree is zero. -/
theorem eq_zero_of_isSymDegree {p : SymPoly N ℚ} {m : ℤ} (h : IsSymDegree p m) (hm : m < 0) :
    p = 0 :=
  Subtype.ext (MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun s hs => by
    have := h s hs
    omega))

/-- **The lowest class.**  If the web has, for `gl_2`, classes in the degrees `-1` and `1` and two
foams of degree one lead to another web and back with the matrix of a square root of
`(x₁ - x₂)²` at each colouring, then the classes of degree `-1` are the rational multiples of one,
and some functional has a constant term on its image. -/
theorem exists_lowest {Γ Γ' : PlaneWeb} (hΓ : HasDualFamilies 2 Γ)
    (hmoy : Γ.moyEvaluation 2 = LaurentPolynomial.T (-1) + LaurentPolynomial.T 1)
    (W : FoamBetween Γ Γ') (W' : FoamBetween Γ' Γ) (hW : W.toDecoratedFoam.IsHomogeneous)
    (hW' : W'.toDecoratedFoam.IsHomogeneous) (hd : W.toDecoratedFoam.degree 2 = 1)
    (hd' : W'.toDecoratedFoam.degree 2 = 1)
    (w : {γ // γ ∈ Γ.colourings 2} → FractionRing (MvPolynomial (Fin 2) ℚ))
    (hw : combinationMatrix 2 (Finsupp.single W 1) * combinationMatrix 2 (Finsupp.single W' 1) =
      Matrix.diagonal w)
    (hsq : ∀ γ, w γ ^ 2 = algebraMap (MvPolynomial (Fin 2) ℚ) _ ((X 0 - X 1) ^ 2)) :
    ∃ x ∈ part 2 ℚ Γ (-1),
      (∀ y ∈ part 2 ℚ Γ (-1), ∃ t : ℚ, y = algebraMap ℚ (SymPoly 2 ℚ) t • x) ∧
      ∃ φ : StateSpace 2 ℚ Γ' →ₗ[SymPoly 2 ℚ] SymPoly 2 ℚ,
        constantCoeff (φ (foamMap 2 ℚ W x)).1 ≠ 0 := by
  classical
  obtain ⟨n, d, u, v, hu, hv, hdet, hn⟩ := hΓ
  -- two families, in the degrees `-1` and `1`
  have hco : ∀ m : ℤ, ((Finset.univ.filter fun a => d a = m).card : ℤ) =
      (if (-1 : ℤ) = m then 1 else 0) + (if 1 = m then 1 else 0) := fun m => by
    have := congrArg (fun p : LaurentPolynomial ℤ => p.coeff m) (hmoy.symm.trans hn)
    simp only [LaurentPolynomial.T, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_single, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply,
      Finset.sum_boole] at this
    exact this.symm
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (Finset.univ.filter fun a => d a = -1).card = 1 by
    have h := hco (-1)
    norm_num at h
    exact_mod_cast h)
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (Finset.univ.filter fun a => d a = 1).card = 1 by
    have h := hco 1
    norm_num at h
    exact_mod_cast h)
  have hda : d a = -1 := (Finset.mem_filter.1 (ha.ge (Finset.mem_singleton_self a))).2
  have hdc : d c = 1 := (Finset.mem_filter.1 (hc.ge (Finset.mem_singleton_self c))).2
  have hac : ∀ i, i = a ∨ i = c := fun i => by
    rcases em (d i = -1) with h | h
    · exact .inl (Finset.mem_singleton.1 (ha.le (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)))
    refine .inr (Finset.mem_singleton.1 (hc.le (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)))
    by_contra h'
    have h0 := hco (d i)
    rw [if_neg (Ne.symm h), if_neg (Ne.symm h')] at h0
    have h1 : 0 < (Finset.univ.filter fun a => d a = d i).card :=
      Finset.card_pos.2 ⟨i, by simp⟩
    omega
  set x : StateSpace 2 ℚ Γ := Submodule.Quotient.mk (u a)
  have hx : x ∈ part 2 ℚ Γ (-1) := by
    refine foamSpanPart_induction (P := fun z => (Submodule.Quotient.mk z : StateSpace 2 ℚ Γ) ∈
      part 2 ℚ Γ (-1)) (by simp) (fun z z' hz hz' => ?_) (fun p m F hp hF hd => ?_) (hda ▸ hu a)
    · rw [Submodule.Quotient.mk_add]
      exact add_mem hz hz'
    · exact Submodule.subset_span ⟨p, m, F, hp, hF, hd, by
        rw [foamClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single_one]⟩
  -- the pairings of the lowest classes
  have low : ∀ {y}, y ∈ part 2 ℚ Γ (-1) → pairWith (v c) y = 0 ∧
      ∃ q : ℚ, pairWith (v a) y = algebraMap ℚ (SymPoly 2 ℚ) q := fun hy => by
    have h₁ := isSymDegree_pairWith (hv c) hy
    have h₂ := isSymDegree_pairWith (hv a) hy
    rw [hda, neg_neg, neg_add_cancel] at h₂
    exact ⟨eq_zero_of_isSymDegree h₁ (by omega), _, h₂.eq_algebraMap⟩
  obtain ⟨h10, q, hq⟩ := low hx
  have hq0 : q ≠ 0 := fun h => hdet (Matrix.det_eq_zero_of_row_eq_zero a fun i =>
    (hac i).elim (fun e => by rw [Matrix.of_apply, e]; exact hq.trans (by rw [h, map_zero]))
      (fun e => by rw [Matrix.of_apply, e]; exact h10))
  refine ⟨x, hx, fun y hy => ?_, (pairWith (v c)).comp (foamMap 2 ℚ W'), ?_⟩
  · -- a class of degree `-1` is found from one number
    obtain ⟨y1, q', hq'⟩ := low hy
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨q' / q, (Submodule.Quotient.eq _).2 (LinearMap.mem_ker.2 ?_)⟩
    set δ := z - algebraMap ℚ (SymPoly 2 ℚ) (q' / q) • u a
    have hδ : ∀ i, foamPairing 2 ℚ Γ δ (v i) = 0 := fun i => by
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero]
      rcases hac i with rfl | rfl
      · refine hq'.trans (Eq.trans ?_ (congrArg (_ * ·) hq).symm)
        rw [← map_mul, div_mul_cancel₀ _ hq0]
      · exact y1.trans (Eq.trans (mul_zero _).symm (congrArg (_ * ·) h10).symm)
    have hrow : colourRow 2 δ = 0 := (separates_of_det_ne_zero hdet hn).2 _ fun b => by
      rw [← foamPairing_colour, hδ, map_zero]
    refine LinearMap.ext fun g => symPolyMap_injective 2 ?_
    rw [foamPairing_colour, hrow, zero_dotProduct, LinearMap.zero_apply, map_zero]
  -- otherwise the square root would be symmetric
  set p : SymPoly 2 ℚ := pairWith (v c) (foamMap 2 ℚ W' (foamMap 2 ℚ W x))
  have hdeg : IsSymDegree p 0 := by
    have h := isSymDegree_pairWith (hv c)
      (foamMap_mem_part 2 ℚ W' hW' (foamMap_mem_part 2 ℚ W hW hx))
    rwa [hd, hd', hdc, show (-1 : ℤ) + 1 + 1 + -1 = 0 by norm_num] at h
  show constantCoeff p.1 ≠ 0
  intro h0
  have hp : p = 0 := by rw [hdeg.eq_algebraMap, h0, map_zero]
  have hmul : ∀ i, symPolyMap 2 (pairWith (v i) (foamMap 2 ℚ W' (foamMap 2 ℚ W x))) =
      ∑ γ, colourRow 2 (u a) γ * w γ * colourColumn 2 (v i) γ := fun i => by
    rw [pairWith_foamMap_foamMap, hw]
    simp [dotProduct, Matrix.vecMul_diagonal]
  set R := colourRow 2 (u a)
  set V₀ := colourColumn 2 (v a)
  set V₁ := colourColumn 2 (v c)
  have e0 : ∑ γ, R γ * w γ * V₁ γ = 0 := by
    rw [← hmul c, show pairWith (v c) _ = p from rfl, hp, map_zero]
  have e1 : ∑ γ, R γ * V₁ γ = 0 := by
    rw [← map_zero (symPolyMap 2), ← h10]
    exact (foamPairing_colour _ _).symm
  have e2 : ∑ γ, R γ * V₀ γ = symPolyMap 2 (algebraMap ℚ _ q) := by
    rw [← hq]
    exact (foamPairing_colour _ _).symm
  let e : {γ // γ ∈ Γ.colourings 2} ≃ Fin 2 := Fintype.equivFinOfCardEq
    (card_colourings_eq (d := ![-1, 1]) (by simpa [Fin.sum_univ_two] using hmoy))
  rw [← e.symm.sum_comp, Fin.sum_univ_two] at e0 e1 e2
  have hV : V₁ (e.symm 0) ≠ 0 ∨ V₁ (e.symm 1) ≠ 0 := by
    by_contra! h
    refine hdet (Matrix.det_eq_zero_of_column_eq_zero c fun i => symPolyMap_injective 2 ?_)
    rw [Matrix.of_apply, foamPairing_colour, map_zero, dotProduct, ← e.symm.sum_comp,
      Fin.sum_univ_two, show colourColumn 2 (v c) = V₁ from rfl, h.1, h.2, mul_zero, mul_zero,
      add_zero]
  obtain ⟨i, hi⟩ : ∃ γ, ∑ δ, R δ * w δ * V₀ δ = w γ * symPolyMap 2 (algebraMap ℚ _ q) := by
    simp only [← e.symm.sum_comp (fun δ => R δ * w δ * V₀ δ), Fin.sum_univ_two, ← e2]
    by_cases hr0 : R (e.symm 0) * V₁ (e.symm 0) = 0
    · rcases mul_eq_zero.1 hr0 with h | h
      · exact ⟨e.symm 1, by rw [h]; ring⟩
      · have h' : R (e.symm 1) = 0 := (mul_eq_zero.1 (by simpa [h] using e1)).resolve_right
          (hV.resolve_left (not_not.2 h))
        exact ⟨e.symm 0, by rw [h']; ring⟩
    · refine ⟨e.symm 0, ?_⟩
      have h' : w (e.symm 0) = w (e.symm 1) := sub_eq_zero.1 ((mul_eq_zero.1
        (show (w (e.symm 0) - w (e.symm 1)) * (R (e.symm 0) * V₁ (e.symm 0)) = 0 by
          linear_combination e0 - w (e.symm 1) * e1)).resolve_right hr0)
      rw [← h']
      ring
  set s := pairWith (v a) (foamMap 2 ℚ W' (foamMap 2 ℚ W x))
  have hs : symPolyMap 2 s = w i * symPolyMap 2 (algebraMap ℚ _ q) := (hmul a).trans hi
  have key : s.1 ^ 2 = (C q * (X 0 - X 1)) ^ 2 := by
    refine IsFractionRing.injective (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) ?_
    rw [map_pow, show algebraMap _ (FractionRing (MvPolynomial (Fin 2) ℚ)) s.1 = symPolyMap 2 s
      from rfl, hs, mul_pow, hsq, map_pow, map_pow, map_mul, mul_pow, mul_comm]
    rfl
  have hswap := s.2 (Equiv.swap 0 1)
  have hs2 : 2 * s.1 = 0 := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ key with h | h <;>
      · rw [h] at hswap ⊢
        simp only [map_mul, map_sub, map_neg, rename_C, rename_X, Equiv.swap_apply_left,
          Equiv.swap_apply_right] at hswap
        linear_combination -hswap
  have hs0 : s.1 = 0 := (mul_eq_zero.1 hs2).resolve_left two_ne_zero
  rw [hs0, zero_pow two_ne_zero, eq_comm, pow_eq_zero_iff two_ne_zero, mul_eq_zero,
    MvPolynomial.C_eq_zero, sub_eq_zero] at key
  rcases key with h | h
  · exact hq0 h
  · exact absurd (X_injective h) (by decide)

end StateSpace

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {r r' : D.State} {P Q : Fin 4 → ℝ × ℝ}

/-- The membrane of a step that some colouring goes through has degree one. -/
theorem degree_membrane_of_colourMatrix_ne_zero {c : Fin D.numCrossings}
    (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
    (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
      P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
    (hc : (r' c : ℕ) = r c + 1 ∨ (r c : ℕ) = r' c + 1) {γ γ'}
    (hne : FoamBetween.colourMatrix N (FoamBetween.membrane hs) γ γ' ≠ 0) :
    (FoamBetween.membrane hs).toDecoratedFoam.degree N = 1 := by
  obtain ⟨y, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact D.degree_membrane_resolution hs hP hc y
    ((D.isThinning_pieceThickness r).isFillable _
      ((FoamBetween.membrane hs).isColouring_bottomPigments y))
    ((D.isThinning_pieceThickness r').isFillable _
      ((FoamBetween.membrane hs).isColouring_topPigments y))

variable (hD : D.IsUncoloured) {c : Fin D.numCrossings}
  (hs : IsSquareStep (D.resolution r) (D.resolution r') P)
  (hs' : IsSquareStep (D.resolution r') (D.resolution r) Q)
  (hP : P = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
    P = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
  (hQ : Q = ![D.node c 5, D.node c 4, D.node c 7, D.node c 6] ∨
    Q = ![D.node c 6, D.node c 7, D.node c 4, D.node c 5])
  (hc : (r c : ℕ) = 1) (hc' : (r' c : ℕ) = 0)
  (hall : ∀ γ, (D.resolution r).IsColouring γ →
    ∃ γ', FoamBetween.colourMatrix 2 (FoamBetween.membrane hs) γ γ' ≠ 0)
include hD hP hQ hc hc' hall

/-- **Zip and unzip** at a crossing multiply a colouring by a square root of `(x₁ - x₂)²` and do
not mix. -/
theorem exists_diagonal : ∃ w : {γ // γ ∈ (D.resolution r).colourings 2} →
      FractionRing (MvPolynomial (Fin 2) ℚ),
    combinationMatrix 2 (Finsupp.single (FoamBetween.membrane hs) 1) *
        combinationMatrix 2 (Finsupp.single (FoamBetween.membrane hs') 1) = Matrix.diagonal w ∧
      ∀ γ, w γ ^ 2 = algebraMap (MvPolynomial (Fin 2) ℚ) _ ((X 0 - X 1) ^ 2) := by
  classical
  have x4 : D.pieceThickness r (.inr (c, 4)) = 1 ∧ D.pieceThickness r' (.inr (c, 4)) = 0 := by
    simp [pieceThickness_crossing hD hc, pieceThickness_smooth hD hc']
  have x3 : D.pieceThickness r' (.inr (c, 3)) = 1 ∧ D.pieceThickness r (.inr (c, 3)) = 0 := by
    simp [pieceThickness_crossing hD hc, pieceThickness_smooth hD hc']
  have hκ : ∀ {s : D.State} {ε : Fin (D.resolution s).numEdges → Finset (Fin 2)},
      (D.resolution s).IsColouring ε →
        D.IsPieceColouring (D.pieceThickness s) (D.pieceColour s ε) := fun {s ε} h => by
    rw [← webColour_pieceThickness]
    exact (isPieceColouring_webColour_iff (D.isThinning_pieceThickness s)).2 h
  have hf := (D.isThinning_pieceThickness r).isFillable (N := 2)
  have hf' := (D.isThinning_pieceThickness r').isFillable (N := 2)
  have main : ∀ γ : {γ // γ ∈ (D.resolution r).colourings 2}, ∃ z,
      (∀ δ, (FoamBetween.colourMatrix 2 (FoamBetween.membrane hs) *
        FoamBetween.colourMatrix 2 (FoamBetween.membrane hs')) γ.1 δ =
          if δ = γ.1 then z else 0) ∧
        z ^ 2 = algebraMap (MvPolynomial (Fin 2) ℤ) _ ((X 0 - X 1) ^ 2) := by
    intro γ
    obtain ⟨γ', hne⟩ := hall γ.1 (Finset.mem_filter.1 γ.2).2
    obtain ⟨hγ, hγ', a, ha⟩ := exists_change_of_colourMatrix_ne_zero hs
      (x := .inr (c, 4)) (by omega) hne
    have hne' := colourMatrix_membrane_ne_zero hs' (x := .inr (c, 4)) (by omega) hγ' hγ ha.symm
    refine ⟨FoamBetween.colourMatrix 2 (FoamBetween.membrane hs) γ.1 γ' *
      FoamBetween.colourMatrix 2 (FoamBetween.membrane hs') γ' γ.1, fun δ => ?_, ?_⟩
    · rw [Matrix.mul_apply, Finset.sum_eq_single γ']
      · by_cases hδ : δ = γ.1
        · rw [if_pos hδ, hδ]
        · rw [if_neg hδ]
          by_contra h
          obtain ⟨-, -, b, hb⟩ := exists_change_of_colourMatrix_ne_zero hs' (x := .inr (c, 4))
            (by omega) (right_ne_zero_of_mul h)
          exact hδ (D.pieceColour_injective
            (ha.symm.eq_of_one_zero (hκ hγ') hb x3.1 x3.2).symm)
      · intro ε _ hε
        by_contra h
        obtain ⟨-, -, b, hb⟩ := exists_change_of_colourMatrix_ne_zero hs (x := .inr (c, 4))
          (by omega) (left_ne_zero_of_mul h)
        exact hε (D.pieceColour_injective (ha.eq_of_one_zero (hκ hγ) hb x4.1 x4.2).symm)
      · exact fun h => absurd (Finset.mem_univ _) h
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 (((hκ hγ').card (.inr (c, 1))).trans
      (by simp [pieceThickness_smooth hD hc']))
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (((hκ hγ').card (.inr (c, 0))).trans
      (by simp [pieceThickness_smooth hD hc']))
    have e := congrFun (congrFun (SlabFoam.colourMatrix_toSlab (FoamBetween.membrane hs)
      hf hf') γ.1) γ'
    have e' := congrFun (congrFun (SlabFoam.colourMatrix_toSlab (FoamBetween.membrane hs')
      hf' hf) γ') γ.1
    have hpq := roundTrip_membrane_sq hD hs' hs hQ hP hc' hc (ne_of_eq_of_ne e' hne')
      (ne_of_eq_of_ne e hne) hp hq
    rw [mul_comm, e, e'] at hpq
    rw [hpq, ← map_pow]
    congr 1
    have hne2 : p ≠ q := fun h => mul_ne_zero hne hne' ((pow_eq_zero_iff two_ne_zero).1
      (by rw [hpq, h, sub_self, map_zero, zero_pow two_ne_zero]))
    fin_cases p <;> fin_cases q <;> first | exact absurd rfl hne2 | (simp <;> ring)
  choose z hz hsq using main
  refine ⟨fun γ => ratFunMap 2 ℚ (z γ), ?_, fun γ => ?_⟩
  · ext γ δ
    have h := congrArg (ratFunMap 2 ℚ) (hz γ δ.1)
    simp only [Matrix.mul_apply, map_sum, map_mul] at h
    rw [sum_labelling_eq_sum_colourings] at h
    · rw [Matrix.mul_apply]
      simp only [combinationMatrix_single, map_one, one_mul]
      refine h.trans ?_
      rcases eq_or_ne γ δ with rfl | hγδ
      · rw [if_pos rfl, Matrix.diagonal_apply_eq]
      · rw [if_neg fun e => hγδ (Subtype.ext e.symm), Matrix.diagonal_apply_ne _ hγδ, map_zero]
    · intro ε hε
      rw [show FoamBetween.colourMatrix 2 (FoamBetween.membrane hs) γ.1 ε = 0 from
        by_contra fun h' => hε (exists_change_of_colourMatrix_ne_zero hs (x := .inr (c, 4))
          (by omega) h').2.1, map_zero, zero_mul]
  · rw [← map_pow, hsq]
    simp [ratFunMap]

end DrawnDiagram

namespace CurlZip

open Witness DrawnDiagram ResolutionValues

variable {r r' : (curl true 1 one_pos).State} (hr : (r 0 : ℕ) = 1) (hr' : (r' 0 : ℕ) = 0)
include hr hr'

/-- The colourings with a thick edge are the two given ones. -/
theorem colouring_eq_thickColour
    (γ : {γ // γ ∈ ((curl true 1 one_pos).resolution r).colourings 2}) :
    ∃ b, (curl true 1 one_pos).pieceColour r γ.1 = thickColour b := by
  classical
  obtain ⟨γ₀, -, ⟨h₀, e₀⟩, -⟩ := exists_colourings hr hr' 0
  obtain ⟨γ₁, -, ⟨h₁, e₁⟩, -⟩ := exists_colourings hr hr' 1
  let f : Fin 2 → {γ // γ ∈ ((curl true 1 one_pos).resolution r).colourings 2} :=
    ![⟨γ₀, (mem_colourings _ _).2 h₀⟩, ⟨γ₁, (mem_colourings _ _).2 h₁⟩]
  have hf : ∀ b, (curl true 1 one_pos).pieceColour r (f b).1 = thickColour b := by
    intro b
    fin_cases b <;> assumption
  have hinj : Function.Injective f := fun a b hab => by
    have h := congrFun ((hf a).symm.trans ((congrArg
      (fun g => (curl true 1 one_pos).pieceColour r g.1) hab).trans (hf b))) (Sum.inl 1)
    simpa [thickColour] using h
  obtain ⟨b, hb⟩ := ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by rw [Fintype.card_fin, card_colourings_eq (d := ![-1, 1])
      (by simp [curl_thick r hr, Fin.sum_univ_two])]⟩).2 γ
  exact ⟨b, hb ▸ hf b⟩

/-- **Zip at zero.**  The classes of degree `-1` with a thick edge are the rational multiples of
one, and zip takes it to a class on which some functional has a constant term. -/
theorem exists_lowest {P Q : Fin 4 → ℝ × ℝ} {c : Fin (curl true 1 one_pos).numCrossings}
    (hs : IsSquareStep ((curl true 1 one_pos).resolution r) ((curl true 1 one_pos).resolution r') P)
    (hs' : IsSquareStep ((curl true 1 one_pos).resolution r')
      ((curl true 1 one_pos).resolution r) Q)
    (hP : P = ![(curl true 1 one_pos).node c 5, (curl true 1 one_pos).node c 4,
        (curl true 1 one_pos).node c 7, (curl true 1 one_pos).node c 6] ∨
      P = ![(curl true 1 one_pos).node c 6, (curl true 1 one_pos).node c 7,
        (curl true 1 one_pos).node c 4, (curl true 1 one_pos).node c 5])
    (hQ : Q = ![(curl true 1 one_pos).node c 5, (curl true 1 one_pos).node c 4,
        (curl true 1 one_pos).node c 7, (curl true 1 one_pos).node c 6] ∨
      Q = ![(curl true 1 one_pos).node c 6, (curl true 1 one_pos).node c 7,
        (curl true 1 one_pos).node c 4, (curl true 1 one_pos).node c 5]) :
    ∃ x ∈ StateSpace.part 2 ℚ ((curl true 1 one_pos).resolution r) (-1),
      (∀ y ∈ StateSpace.part 2 ℚ ((curl true 1 one_pos).resolution r) (-1), ∃ t : ℚ,
        y = algebraMap ℚ (SymPoly 2 ℚ) t • x) ∧
      ∃ φ : StateSpace 2 ℚ ((curl true 1 one_pos).resolution r') →ₗ[SymPoly 2 ℚ] SymPoly 2 ℚ,
        constantCoeff (φ (StateSpace.foamMap 2 ℚ (FoamBetween.membrane hs) x)).1 ≠ 0 := by
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim _ _
  have hD : (curl true 1 one_pos).IsUncoloured := fun _ => rfl
  have hall : ∀ γ, ((curl true 1 one_pos).resolution r).IsColouring γ →
      ∃ γ', FoamBetween.colourMatrix 2 (FoamBetween.membrane hs) γ γ' ≠ 0 := fun γ hγ => by
    obtain ⟨b, hb⟩ := colouring_eq_thickColour hr hr' ⟨γ, (mem_colourings _ _).2 hγ⟩
    obtain ⟨-, γ', -, hγ', hb'⟩ := exists_colourings hr hr' b
    exact ⟨γ', colourMatrix_ne_zero hr hr' hs b hγ hb hγ' hb'⟩
  obtain ⟨w, hw, hsq⟩ := exists_diagonal hD hs hs' hP hQ hr hr' hall
  obtain ⟨γ, γ', ⟨hγ, hb⟩, hγ', hb'⟩ := exists_colourings hr hr' 0
  have hne := colourMatrix_ne_zero hr hr' hs 0 hγ hb hγ' hb'
  obtain ⟨-, -, a, ha⟩ := exists_change_of_colourMatrix_ne_zero hs (x := .inr ((0 : Fin 1), 4))
    (by rw [curl_piece_thickness, curl_piece_thickness, hr, hr']; decide) hne
  have hne' := colourMatrix_membrane_ne_zero hs' (x := .inr ((0 : Fin 1), 4))
    (by rw [curl_piece_thickness, curl_piece_thickness, hr, hr']; decide) hγ' hγ ha.symm
  exact StateSpace.exists_lowest
    ((curl true 1 one_pos).hasDualFamilies_resolution_of_moves 2
      (isTraceInvariant_hasDualFamilies 2) (Brick.brickMoves_hasDualFamilies 2) r)
    (by simp [curl_thick r hr]) _ _ (isHomogeneous_membrane hs) (isHomogeneous_membrane hs')
    (degree_membrane_of_colourMatrix_ne_zero hs hP (.inr (by rw [hr, hr'])) hne)
    (degree_membrane_of_colourMatrix_ne_zero hs' hQ (.inl (by rw [hr, hr'])) hne')
    w hw hsq

end CurlZip

end GlFoam
