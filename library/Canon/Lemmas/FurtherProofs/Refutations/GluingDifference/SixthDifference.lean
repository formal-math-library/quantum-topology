/-
The state of a line of propagators as a polynomial in the parameter.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Variation.SameVariables
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FurtherProofs.Refutations.GluingDifference.Counting

/-!
# The sixth difference of a state along a line of propagators

With the propagator `η + t μ` the integrand of a graph is a polynomial in `t` whose degree is at
most the number of edges, with the integrand for `μ` as coefficient.  So the sixth difference of
the state is `6!` times the state for `μ` if its graphs have six edges, and zero if they have fewer.

## Main results

* `FurtherProofs.sum_range_alternating_eval`: the sixth difference of a polynomial.
* `FurtherProofs.exists_polynomial_wedgeValue`: a product of affine factors is a polynomial.
* `FurtherProofs.sixthDifference_feynmanState`: the sixth difference of the state.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

/-- The coefficients of the sixth difference. -/
def differenceCoefficient (t : ℕ) : ℝ :=
  (-1) ^ t * Nat.choose 6 t

/-- The sixth difference of a polynomial of degree at most six. -/
theorem sum_range_alternating_eval {p : Polynomial ℝ} (hp : p.natDegree ≤ 6) :
    ∑ t ∈ Finset.range 7, differenceCoefficient t * p.eval (t : ℝ) = 720 * p.coeff 6 := by
  simp only [p.eval_eq_sum_range' (Nat.lt_succ_of_le hp), differenceCoefficient,
    Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose]
  push_cast
  ring

section Wedge

variable {W σ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **A product of factors affine in a parameter is a polynomial in it**, of degree at most the
number of these factors, with the product of the linear parts as coefficient. -/
theorem exists_polynomial_wedgeValue (E : σ → Bool) (H : ℝ → σ → HomForm W) (H' : σ → HomForm W)
    (S : List σ)
    (hE : ∀ s ∈ S, E s = true → ∃ (d : ℕ) (a b : W [⋀^Fin d]→L[ℝ] ℝ),
      (∀ t, H t s = ⟨d, a + t • b⟩) ∧ H' s = ⟨d, b⟩)
    (hS : ∀ s ∈ S, E s = false → ∀ t, H t s = H' s) (pre : List (HomForm W)) {N : ℕ}
    (w : Fin N → W) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ S.countP E ∧
      p.coeff (S.countP E) = wedgeValue (pre ++ S.map H') w ∧
      ∀ t, p.eval t = wedgeValue (pre ++ S.map (H t)) w := by
  induction S generalizing pre with
  | nil => exact ⟨Polynomial.C (wedgeValue pre w), by simp, by simp, by simp⟩
  | cons s S ih =>
    replace ih := ih (fun s hs => hE s (List.mem_cons_of_mem _ hs))
      (fun s hs => hS s (List.mem_cons_of_mem _ hs))
    cases hs : E s with
    | false =>
      obtain ⟨p, h₁, h₂, h₃⟩ := ih (pre ++ [H' s])
      refine ⟨p, by simpa [hs] using h₁, by simpa [hs] using h₂, fun t => ?_⟩
      rw [h₃ t, List.map_cons, hS s List.mem_cons_self hs t]
      simp
    | true =>
      obtain ⟨d, a, b, h, h'⟩ := hE s List.mem_cons_self hs
      obtain ⟨p, h₁, h₂, h₃⟩ := ih (pre ++ [⟨d, a⟩])
      obtain ⟨q, k₁, k₂, k₃⟩ := ih (pre ++ [⟨d, b⟩])
      refine ⟨p + Polynomial.X * q, ?_, ?_, fun t => ?_⟩
      · rw [List.countP_cons_of_pos hs]
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (h₁.trans (Nat.le_succ _)) ?_)
        refine Polynomial.natDegree_mul_le.trans ?_
        have := Polynomial.natDegree_X_le (R := ℝ)
        omega
      · rw [List.countP_cons_of_pos hs, Polynomial.coeff_add, Polynomial.coeff_X_mul, k₂,
          Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le h₁), zero_add, List.map_cons,
          h']
        simp
      · rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, h₃, k₃, List.map_cons, h,
          wedgeValue_add, wedgeValue_smul]
        simp

end Wedge

section State

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {k : ℕ}
  {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- The slots of the edges. -/
def isEdgeSlot (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : GraphSlot V G τ l → Bool
  | Sum.inl _ => false
  | Sum.inr h => (P h).isLeft

/-- Every edge has one slot. -/
theorem countP_isEdgeSlot (hP : IsGraph V G τ l P) :
    (graphSlots V G τ l P).countP (isEdgeSlot P) = edgeCount V G τ l P := by
  classical
  have hins : (insertionList V G τ l).countP (fun h => (P h).isLeft && h.field.isLeft) =
      edgeCount V G τ l P := by
    rw [← card_ends hP true, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (nodup_insertionList.filter _)]
    congr 1
    ext h
    simp [mem_insertionList]
  rw [← hins, graphSlots, List.countP_append, List.countP_append, List.countP_map, List.countP_map,
    List.countP_map, List.countP_filter]
  simp only [Function.comp_def, isEdgeSlot, List.countP_false, Function.const_apply, zero_add]
  refine List.countP_congr fun h _ => ?_
  simp only [HalfEdge.hasFactor]
  cases (P h).isLeft <;> rcases h.field with i | i <;> simp

variable {χ : (r : G.Res) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ}
  {χ' : (r : G.Res) →
    (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ}

/-- The form at an edge is affine in the propagator. -/
theorem exists_affine_slotHom
    (η μ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (s : GraphSlot V G τ l)
    (hs : isEdgeSlot P s = true) :
    ∃ (d : ℕ) (a b : ConfigurationVector n k (boundaryCount G l) [⋀^Fin d]→L[ℝ] ℝ),
      (∀ t : ℝ, slotHom (G := G.withForms (fun p => η p + t • μ p) χ χ') P x y s =
        ⟨d, a + t • b⟩) ∧ slotHom (G := G.withForms μ χ χ') P x y s = ⟨d, b⟩ := by
  rcases s with s | h
  · simp [isEdgeSlot] at hs
  obtain ⟨h', e⟩ := Sum.isLeft_iff.1 hs
  refine ⟨n, (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin n]→L[ℝ] ℝ from η (h.point x y, h'.point x y)).compContinuousLinearMap
        ((h.pointDeriv y).prod (h'.pointDeriv y)),
    (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
      [⋀^Fin n]→L[ℝ] ℝ from μ (h.point x y, h'.point x y)).compContinuousLinearMap
        ((h.pointDeriv y).prod (h'.pointDeriv y)), fun t => ?_, ?_⟩
  · show (⟨insertionDegree (G := G.withForms (fun p => η p + t • μ p) χ χ') (P h),
      insertionFormAt (G := G.withForms (fun p => η p + t • μ p) χ χ') x y h (P h)⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l))) = _
    rw [e]
    rcases h with g | g <;> rcases h' with g' | g' <;> rfl
  · show (⟨insertionDegree (G := G.withForms μ χ χ') (P h),
      insertionFormAt (G := G.withForms μ χ χ') x y h (P h)⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l))) = _
    rw [e]
    rcases h with g | g <;> rcases h' with g' | g' <;> rfl

/-- The form of a boundary variable does not depend on the propagator. -/
theorem boundaryForm_withForms
    (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (a : Fin l.length) (z : N) :
    boundaryForm (G := G.withForms η χ χ') (l := l) a z = boundaryForm (G := G) a z := by
  unfold boundaryForm
  rcases hla : l.get a with ⟨c | c, v⟩ <;> rfl

/-- The form of a residual variable does not depend on the propagator. -/
theorem residualForm_withForms
    (η : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (a : Fin l.length) (x : M) :
    residualForm (G := G.withForms η χ χ') (l := l) a x =
      residualForm (G := G.withForms 0 χ χ') (l := l) a x := by
  unfold residualForm
  rcases hla : l.get a with ⟨(⟨_ | _, _, _⟩ | c), v⟩ <;> rfl

/-- The form at another slot does not depend on the propagator. -/
theorem slotHom_congr (hP : IsGraph V G τ l P)
    (η μ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N) (s : GraphSlot V G τ l)
    (hs : isEdgeSlot P s = false) :
    slotHom (G := G.withForms η χ χ') P x y s = slotHom (G := G.withForms μ χ χ') P x y s := by
  rcases s with (v | b) | h
  · rfl
  · refine (mk_castDegree_comp _ (boundaryForm_degree (G := G.withForms η χ χ')
      (isSome_block_boundaryPositions (G := G.withForms η χ χ') (l := l) b) (y b))
        (boundaryProjection n b)).trans (Eq.trans ?_ (mk_castDegree_comp _
          (boundaryForm_degree (G := G.withForms μ χ χ')
            (isSome_block_boundaryPositions (G := G.withForms μ χ χ') (l := l) b) (y b))
              (boundaryProjection n b)).symm)
    refine congrArg (fun A : HomForm (EuclideanSpace ℝ (Fin n)) =>
      (⟨A.1, A.2.compContinuousLinearMap (boundaryProjection n b)⟩ :
        HomForm (ConfigurationVector n k (boundaryCount G l)))) ?_
    exact (boundaryForm_withForms η _ _).trans (boundaryForm_withForms μ _ _).symm
  · rcases e : P h with h' | a
    · simp [isEdgeSlot, e] at hs
    · have hb := block_eq_none_of_isGraph hP h a e
      have key : ∀ θ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p
          [⋀^Fin n]→L[ℝ] ℝ, slotHom (G := G.withForms θ χ χ') P x y (Sum.inr h) =
            ⟨(residualForm (G := G.withForms θ χ χ') (l := l) a (HalfEdge.point (G := G) x y h)).1,
              (residualForm (G := G.withForms θ χ χ') (l := l) a
                (HalfEdge.point (G := G) x y h)).2.compContinuousLinearMap
                  (HalfEdge.pointDeriv (G := G) y h)⟩ := fun θ => by
        show (⟨insertionDegree (G := G.withForms θ χ χ') (P h),
          insertionFormAt (G := G.withForms θ χ χ') x y h (P h)⟩ :
            HomForm (ConfigurationVector n k (boundaryCount G l))) = _
        rw [e]
        refine Eq.trans ?_ (mk_castDegree_comp (residualForm (G := G.withForms θ χ χ') (l := l) a
          (HalfEdge.point (G := G) x y h)) (residualForm_degree (G := G.withForms θ χ χ') (l := l)
            hb _) (HalfEdge.pointDeriv (G := G) y h))
        exact congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun w => by
          simp only [insertionFormAt, residualFieldForm, dif_pos hb]
          rcases h with g | g <;> rfl)
      refine (key η).trans (Eq.trans (congrArg (fun A : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
        (⟨A.1, A.2.compContinuousLinearMap (HalfEdge.pointDeriv (G := G) y h)⟩ :
          HomForm (ConfigurationVector n k (boundaryCount G l)))) ?_) (key μ).symm)
      exact (residualForm_withForms η _ _).trans (residualForm_withForms μ _ _).symm

/-- The sixth difference of the integrand of a graph with at most six edges. -/
theorem sixthDifference_graphIntegrand (hP : IsGraph V G τ l P)
    (hedge : edgeCount V G τ l P ≤ 6)
    (η μ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) *
        graphIntegrand V (G.withForms (fun p => η p + (t : ℝ) • μ p) χ χ') τ l P x y w =
      if edgeCount V G τ l P = 6 then 720 * graphIntegrand V (G.withForms μ χ χ') τ l P x y w
      else 0 := by
  obtain ⟨H, hH⟩ : ∃ H : ((p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p
      [⋀^Fin n]→L[ℝ] ℝ) → GraphSlot V G τ l →
        HomForm (ConfigurationVector n k (boundaryCount G l)),
      ∀ θ s, H θ s = slotHom (G := G.withForms θ χ χ') P x y s := ⟨_, fun _ _ => rfl⟩
  have hval : ∀ θ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p
      [⋀^Fin n]→L[ℝ] ℝ, graphIntegrand V (G.withForms θ χ χ') τ l P x y w =
        ((graphSign P : ℤ) : ℂ) * (wedgeValue ((graphSlots V G τ l P).map (H θ)) w : ℂ) := fun θ =>
    (graphIntegrand_eq_graphSign (G := G.withForms θ χ χ') P ((isGraph_withForms _ _ _).2 hP)
      x y w).trans (congrArg₂
        (fun (σ : ℤˣ) (S : List (HomForm (ConfigurationVector n k (boundaryCount G l)))) =>
          ((σ : ℤ) : ℂ) * (wedgeValue S w : ℂ)) (graphSign_withForms _ _ _)
            ((congrArg (List.map (slotHom (G := G.withForms θ χ χ') P x y))
              (graphSlots_withForms _ _ _)).trans (List.map_congr_left fun s _ => (hH θ s).symm)))
  obtain ⟨p, h₁, h₂, h₃⟩ := exists_polynomial_wedgeValue (isEdgeSlot P)
    (fun t => H fun p => η p + t • μ p) (H μ) (graphSlots V G τ l P)
    (fun s _ hs => by simp only [hH]; exact exists_affine_slotHom η μ x y s hs)
    (fun s _ hs t => by simp only [hH]; exact slotHom_congr hP _ μ x y s hs) [] w
  rw [countP_isEdgeSlot hP] at h₁ h₂
  simp only [List.nil_append] at h₂ h₃
  have hsum := sum_range_alternating_eval (h₁.trans hedge)
  simp only [h₃] at hsum
  simp only [hval, mul_left_comm _ ((graphSign P : ℤ) : ℂ), ← Finset.mul_sum]
  have hcast : ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) *
      (wedgeValue ((graphSlots V G τ l P).map (H fun p => η p + (t : ℝ) • μ p)) w : ℂ) =
      ((720 * p.coeff 6 : ℝ) : ℂ) := by
    rw [← hsum]
    push_cast
    rfl
  rw [hcast]
  split_ifs with h6
  · rw [h6] at h₂
    rw [h₂]
    push_cast
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

variable [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

omit P τ in
open Classical in
/-- **The sixth difference of the state along a line of propagators**: `6!` times the state for the
direction of the line if all its graphs have six edges, and zero if they have fewer. -/
theorem sixthDifference_feynmanState {m : ℕ} (hm : m ≤ 6)
    (hedge : ∀ (τ : Fin k → V.Monomial) P, IsGraph V G τ l P → edgeCount V G τ l P = m)
    (η μ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ)
    (hconv : ∀ t : ℕ, FeynmanStateConverges V
      (G.withForms (fun p => η p + (t : ℝ) • μ p) χ χ') oM oN) :
    ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) • PowerSeries.coeff k
        (feynmanState V (G.withForms (fun p => η p + (t : ℝ) • μ p) χ χ') oM oN l) =
      if m = 6 then (720 : ℂ) • PowerSeries.coeff k
        (feynmanState V (G.withForms μ χ χ') oM oN l) else 0 := by
  classical
  have hmono : ∀ (a z : ℂ) (e : ℤ), a • hbarMonomial z e = hbarMonomial (a * z) e := fun a z e => by
    rw [hbarMonomial, hbarMonomial, map_mul, mul_assoc, LaurentPolynomial.smul_eq_C_mul]
  have hadd : ∀ {J : Type} (T : Finset J) (z : J → ℂ) (e : ℤ),
      ∑ j ∈ T, hbarMonomial (z j) e = hbarMonomial (∑ j ∈ T, z j) e := fun T z e => by
    simp only [hbarMonomial, map_sum, Finset.sum_mul]
  have key : ∀ (τ : Fin k → V.Monomial) P, IsGraph V G τ l P →
      ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) •
        graphWeight V (G.withForms (fun p => η p + (t : ℝ) • μ p) χ χ') oM oN τ l P =
      if m = 6 then (720 : ℂ) • graphWeight V (G.withForms μ χ χ') oM oN τ l P else 0 := by
    intro τ P hP
    have he := hedge τ P hP
    have hw : ∀ θ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p
        [⋀^Fin n]→L[ℝ] ℝ, graphWeight V (G.withForms θ χ χ') oM oN τ l P =
          hbarMonomial (graphConstant P * configurationIntegral oM oN
            (graphIntegrand V (G.withForms θ χ χ') τ l P)) (graphExponent P) := fun θ => rfl
    have hint := configurationIntegral_finsetSum (Finset.range 7)
      (fun (t : ℕ) (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
        (w : Fin (k * (n + 1) + boundaryCount G l * n) →
          ConfigurationVector n k (boundaryCount G l)) => (differenceCoefficient t : ℂ) *
        graphIntegrand V (G.withForms (fun p => η p + (t : ℝ) • μ p) χ χ') τ l P x y w)
      fun t _ => IsConfigurationIntegrable.mul_left (oM := oM) (oN := oN) _
        (hconv t k τ l P ((isGraph_withForms _ _ _).2 hP))
    have hI : ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) * configurationIntegral oM oN
        (graphIntegrand V (G.withForms (fun p => η p + (t : ℝ) • μ p) χ χ') τ l P) =
        if m = 6 then
          720 * configurationIntegral oM oN (graphIntegrand V (G.withForms μ χ χ') τ l P)
        else 0 := by
      refine (Finset.sum_congr rfl fun t _ => (configurationIntegral_mul_left oM oN _ _).symm).trans
        (hint.2.symm.trans ?_)
      refine (congrArg (configurationIntegral oM oN) (funext fun x => funext fun y =>
        funext fun w => sixthDifference_graphIntegrand hP (he ▸ hm) η μ x y w)).trans ?_
      rw [he]
      split_ifs
      · exact configurationIntegral_mul_left oM oN _ _
      · exact (congrArg (configurationIntegral oM oN) (funext fun x => funext fun y =>
          funext fun w =>
            (zero_mul (graphIntegrand V (G.withForms μ χ χ') τ l P x y w)).symm)).trans
              ((configurationIntegral_mul_left oM oN (0 : ℂ) _).trans (zero_mul _))
    simp only [hw, hmono, hadd, mul_left_comm _ (graphConstant P), ← Finset.mul_sum]
    rw [hI]
    split_ifs
    · rfl
    · simp [hbarMonomial]
  obtain ⟨W, hW⟩ : ∃ W : ((p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p
      [⋀^Fin n]→L[ℝ] ℝ) → (τ : Fin k → V.Monomial) →
        (HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) → LaurentPolynomial ℂ,
      ∀ θ τ P, W θ τ P = graphWeight V (G.withForms θ χ χ') oM oN τ l P :=
    ⟨_, fun _ _ _ => rfl⟩
  have hstate : ∀ θ : (p : M × M) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p
      [⋀^Fin n]→L[ℝ] ℝ, PowerSeries.coeff k (feynmanState V (G.withForms θ χ χ') oM oN l) =
        (k.factorial : ℂ)⁻¹ • ∑ τ : Fin k → V.Monomial,
          ∑ P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length,
            if IsGraph V G τ l P then W θ τ P else 0 := fun θ =>
    (coeff_feynmanState (G := G.withForms θ χ χ') oM oN k l).trans (congrArg _
      (Finset.sum_congr rfl fun τ _ => (Finset.sum_filter _ _).trans (Finset.sum_congr rfl
        fun P _ => if_congr (isGraph_withForms _ _ _) (hW θ τ P).symm rfl)))
  simp only [← hW] at key
  simp only [hstate, smul_comm _ (k.factorial : ℂ)⁻¹, ← Finset.smul_sum]
  have hsum : ∑ t ∈ Finset.range 7, (differenceCoefficient t : ℂ) • ∑ τ : Fin k → V.Monomial,
      ∑ P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length,
        (if IsGraph V G τ l P then W (fun p => η p + (t : ℝ) • μ p) τ P else 0) =
      if m = 6 then (720 : ℂ) • ∑ τ : Fin k → V.Monomial,
        ∑ P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length,
          (if IsGraph V G τ l P then W μ τ P else 0) else 0 := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun τ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun P _ => ?_)).trans
        (b := ∑ τ : Fin k → V.Monomial, ∑ P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length,
          if m = 6 then (720 : ℂ) • (if IsGraph V G τ l P then W μ τ P else 0) else 0) ?_
    · by_cases hP : IsGraph V G τ l P
      · simpa only [if_pos hP] using key τ P hP
      · simp [hP]
    · split_ifs <;> simp
  rw [hsum]
  split_ifs <;> simp

end State

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
