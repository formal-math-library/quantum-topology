/-
The element that glues two triples of flags along a side with given edge functions.
-/
import Canon.Lemmas.FockGoncharov.Atlas.TripleNormalForm
import Canon.Lemmas.FockGoncharov.Crossing

/-!
# Gluing two triples along a side

Two generic triples with two common flags have frames of the common side that differ by the class
of the crossing matrix of their edge functions.  For two triples and non-zero numbers there is one
element carrying the common flags to each other with these edge functions.

## Main statements

* `FockGoncharov.projFrame_crossing`, `FockGoncharov.edgeCoordinate_ne_zero`.
* `FockGoncharov.crossingElement_spec`: the gluing element.
-/

open Matrix
open scoped MatrixGroups

namespace FockGoncharov

variable {K : Type*} [Field K] {m : ℕ}

open Classical in
/-- The class of a crossing matrix. -/
noncomputable def crossClass (x : ℕ → K) : PGL(m, K) :=
  if h : (crossMatrix x : Matrix (Fin m) (Fin m) K).det ≠ 0 then
    ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero _ h) else 1

theorem crossMatrix_congr {x y : ℕ → K} (h : ∀ a, 0 < a → a < m → x a = y a) :
    (crossMatrix x : Matrix (Fin m) (Fin m) K) = crossMatrix y := by
  ext i j
  simp only [crossMatrix, Matrix.of_apply]
  split_ifs with hij
  · congr 1
    exact Finset.prod_congr rfl fun k hk =>
      h _ (Nat.succ_pos k) (by have := Finset.mem_range.1 hk; omega)
  · rfl

theorem crossClass_congr {x y : ℕ → K} (h : ∀ a, 0 < a → a < m → x a = y a) :
    (crossClass x : PGL(m, K)) = crossClass y := by
  have e := crossMatrix_congr (m := m) h
  unfold crossClass
  revert e
  generalize (crossMatrix x : Matrix (Fin m) (Fin m) K) = M
  rintro rfl
  rfl

theorem crossMatrix_eq (x : ℕ → K) :
    (crossMatrix x : Matrix (Fin m) (Fin m) K) = (revFrame : GL (Fin m) K) *
      Matrix.diagonal fun j : Fin m =>
        (-1) ^ (j.rev : ℕ) * ∏ k ∈ Finset.range (j : ℕ), x (k + 1) := by
  ext i j
  simp only [crossMatrix, revFrame, Matrix.of_apply, Matrix.mul_diagonal]
  split_ifs with hij
  · subst hij
    simp
  · simp

theorem crossMatrix_diag_ne_zero {x : ℕ → K} (hx : ∀ a, 0 < a → a < m → x a ≠ 0) (j : Fin m) :
    (-1 : K) ^ (j.rev : ℕ) * ∏ k ∈ Finset.range (j : ℕ), x (k + 1) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.2 fun k hk =>
    hx _ (Nat.succ_pos k) (by have := Finset.mem_range.1 hk; omega))

theorem det_crossMatrix_ne_zero {x : ℕ → K} (hx : ∀ a, 0 < a → a < m → x a ≠ 0) :
    (crossMatrix x : Matrix (Fin m) (Fin m) K).det ≠ 0 := by
  rw [crossMatrix_eq, det_mul, det_diagonal]
  exact mul_ne_zero ((isUnit_iff_isUnit_det _).1 (revFrame : GL (Fin m) K).isUnit).ne_zero
    (Finset.prod_ne_zero_iff.2 fun j _ => crossMatrix_diag_ne_zero hx j)

/-- The class of a crossing exchanges the standard flag and the opposite one. -/
theorem crossClass_smul {x : ℕ → K} (hx : ∀ a, 0 < a → a < m → x a ≠ 0) :
    (crossClass x : PGL(m, K)) • ((1 : GL (Fin m) K) : Flag K m) = (revFrame : GL (Fin m) K) ∧
      (crossClass x : PGL(m, K)) • ((revFrame : GL (Fin m) K) : Flag K m) = (1 : GL (Fin m) K) := by
  rw [crossClass, dif_pos (det_crossMatrix_ne_zero hx)]
  set N := GeneralLinearGroup.mkOfDetNeZero _ (det_crossMatrix_ne_zero hx)
  refine ⟨?_, ?_⟩
  · show ((N * 1 : GL (Fin m) K) : Flag K m) = _
    refine (QuotientGroup.eq.2 ?_).symm
    intro i j hij
    change j < i at hij
    show (((revFrame⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
      ((crossMatrix x : Matrix (Fin m) (Fin m) K) * (1 : Matrix (Fin m) (Fin m) K))) i j = 0
    rw [crossMatrix_eq, mul_one, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
    exact diagonal_apply_ne _ (ne_of_gt hij)
  · show ((N * revFrame : GL (Fin m) K) : Flag K m) = _
    refine (QuotientGroup.eq.2 ?_).symm
    intro i j hij
    change j < i at hij
    rw [inv_one, one_mul, Units.val_mul]
    show ((crossMatrix x : Matrix (Fin m) (Fin m) K) * (revFrame : GL (Fin m) K)) i j = 0
    rw [crossMatrix_eq, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [revFrame, Matrix.mul_diagonal, Matrix.of_apply]
    split_ifs with h1 h2
    · subst h1
      rw [Fin.rev_rev] at h2
      exact absurd h2.symm (ne_of_gt hij)
    all_goals simp

/-- The class of a crossing determines the edge functions. -/
theorem eq_of_crossClass_eq {x y : ℕ → K} (hx : ∀ a, 0 < a → a < m → x a ≠ 0)
    (hy : ∀ a, 0 < a → a < m → y a ≠ 0) (h : (crossClass x : PGL(m, K)) = crossClass y)
    {a : ℕ} (ha : 0 < a) (ham : a < m) : x a = y a := by
  rw [crossClass, dif_pos (det_crossMatrix_ne_zero hx), crossClass,
    dif_pos (det_crossMatrix_ne_zero hy), ProjGenLinGroup.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  have e : ∀ n (hn : n < m), (∏ k ∈ Finset.range n, x (k + 1)) * u =
      ∏ k ∈ Finset.range n, y (k + 1) := fun n hn => by
    have h1 := congrArg (fun M : GL (Fin m) K =>
      (M : Matrix (Fin m) (Fin m) K) (Fin.rev ⟨n, hn⟩) ⟨n, hn⟩) hu
    dsimp at h1
    erw [Matrix.mul_diagonal] at h1
    simp [crossMatrix, mul_assoc, -Fin.val_rev] at h1
    exact h1
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have e1 := e n (by omega)
  have e2 := e (n + 1) ham
  have hu1 : (u : K) = 1 := by simpa using e 0 (by omega)
  rw [hu1, mul_one] at e1 e2
  rw [Finset.prod_range_succ, Finset.prod_range_succ, e1] at e2
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun k hk =>
    hy _ (Nat.succ_pos k) (by have := Finset.mem_range.1 hk; omega)) e2

/-- The edge function on frames. -/
theorem edgeCoordinate_eq_frameEdgeRatio (g : Fin 3 → GL (Fin m) K) (t : GL (Fin m) K) {a : ℕ}
    (ha : 0 < a) (ham : a < m) :
    edgeCoordinate (fun i => ((![g 0, t, g 1, g 2] i : GL (Fin m) K) : Flag K m)) a =
      frameEdgeRatio (fun i => (g i : Matrix (Fin m) (Fin m) K)) t a := by
  rw [edgeCoordinate_mk, HigherTeichmuller.edgeXRatio]
  rw [wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega),
    wedgeMinor_four _ _ (by simp; omega), wedgeMinor_four _ _ (by simp; omega)]
  simp [frameEdgeRatio, frameMinor, prefixCols_succ]

theorem edgeCoordinate_smul (A : PGL(m, K)) (G : Fin 4 → Flag K m) (a : ℕ) :
    edgeCoordinate (fun i => A • G i) a = edgeCoordinate G a := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective A
  choose g hg using fun i => QuotientGroup.mk_surjective (G i)
  obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  show edgeCoordinate (fun i => ((A * g i : GL (Fin m) K) : Flag K m)) a = _
  rw [edgeCoordinate_mk, edgeCoordinate_mk]
  simp only [HigherTeichmuller.edgeXRatio, HigherTeichmuller.wedgeMinor_mul_left]
  have hA := ((Matrix.isUnit_iff_isUnit_det (A : Matrix (Fin m) (Fin m) K)).1 A.isUnit).ne_zero
  field_simp

theorem vertexCoordinate_smul (A : PGL(m, K)) (G : Fin 3 → Flag K m) (a : Fin 3 → ℕ) :
    vertexCoordinate (fun i => A • G i) a = vertexCoordinate G a := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective A
  choose g hg using fun i => QuotientGroup.mk_surjective (G i)
  obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  show vertexCoordinate (fun i => ((A * g i : GL (Fin m) K) : Flag K m)) a = _
  rw [vertexCoordinate_mk, vertexCoordinate_mk]
  simp only [HigherTeichmuller.vertexXRatio, HigherTeichmuller.wedgeMinor_mul_left]
  have hA := ((Matrix.isUnit_iff_isUnit_det (A : Matrix (Fin m) (Fin m) K)).1 A.isUnit).ne_zero
  field_simp

/-- A rotated generic triple is generic. -/
theorem IsGenericTriple.rotate {G : Fin 3 → Flag K m} (hG : IsGenericTriple G) (k : Fin 3) :
    IsGenericTriple fun i => G (k + i) := by
  choose g hg using fun i => QuotientGroup.mk_surjective (G i)
  obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  have h0 := (isGenericFrames_iff g).2 hG
  rw [← isGenericFrames_iff fun i => g (k + i)]
  fin_cases k
  · simpa using h0
  · convert h0.rotate using 1
    funext i
    fin_cases i <;> rfl
  · convert h0.rotate.rotate using 1
    funext i
    fin_cases i <;> rfl

/-- The frame of a generic triple takes its first two flags to the standard one and the opposite
one. -/
theorem projFrame_smul_first {G : Fin 3 → Flag K m} (hG : IsGenericTriple G) (hm : 0 < m) :
    projFrame G • G 0 = ((1 : GL (Fin m) K) : Flag K m) ∧
      projFrame G • G 1 = ((revFrame : GL (Fin m) K) : Flag K m) := by
  choose g hg using fun i => QuotientGroup.mk_surjective (G i)
  obtain rfl : G = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  have hgen := (isGenericFrames_iff g).2 hG
  rw [projFrame_mk g hm hgen]
  exact ⟨smul_eq_tableFrames g hgen 0, smul_eq_tableFrames g hgen 1⟩

variable {S S' : Fin 3 → Flag K m}

/-- **The two frames of a common side.** -/
theorem projFrame_crossing (hS : IsGenericTriple S) (hS' : IsGenericTriple S') (hm : 0 < m)
    (h0 : S' 0 = S 1) (h1 : S' 1 = S 0) :
    (∀ a, 0 < a → a < m → edgeCoordinate ![S 0, S' 2, S 1, S 2] a ≠ 0) ∧
      projFrame S' =
        crossClass (fun a => edgeCoordinate ![S 0, S' 2, S 1, S 2] a) * projFrame S := by
  choose g hg using fun i => QuotientGroup.mk_surjective (S i)
  obtain rfl : S = fun i => (g i : Flag K m) := funext fun i => (hg i).symm
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (S' 2)
  have hS'eq : S' = fun i => ((![g 1, g 0, t] i : GL (Fin m) K) : Flag K m) := by
    funext i
    fin_cases i
    exacts [h0, h1, ht.symm]
  subst hS'eq
  have hga := (isGenericFrames_iff g).2 hS
  have hgb := (isGenericFrames_iff ![g 1, g 0, t]).2 hS'
  have e3 : (fun i => (![g 1, g 0, t] i : Matrix (Fin m) (Fin m) K)) =
      ![(g 1 : Matrix (Fin m) (Fin m) K), (g 0 : Matrix (Fin m) (Fin m) K),
        (t : Matrix (Fin m) (Fin m) K)] := by
    funext i
    fin_cases i <;> rfl
  have he : ∀ a, 0 < a → a < m →
      edgeCoordinate ![(g 0 : Flag K m), (t : Flag K m), (g 1 : Flag K m), (g 2 : Flag K m)] a =
        frameEdgeRatio (fun i => (g i : Matrix (Fin m) (Fin m) K)) t a := fun a ha ham => by
    rw [← edgeCoordinate_eq_frameEdgeRatio g t ha ham]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hne : ∀ a, 0 < a → a < m →
      frameEdgeRatio (fun i => (g i : Matrix (Fin m) (Fin m) K)) t a ≠ 0 := by
    intro a ha ham
    have hb : ∀ p q, p + q + 1 = m → rowsDet (prefixCols (g 0 : Matrix (Fin m) (Fin m) K) p ++
        ([colVec (t : Matrix (Fin m) (Fin m) K) 0] ++
          prefixCols (g 1 : Matrix (Fin m) (Fin m) K) q)) ≠ 0 := by
      intro p q hpq h0'
      refine hgb q p 1 (by omega) ?_
      simp only [frameMinor, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        prefixCols_succ, prefixCols_zero, List.nil_append]
      have h2 := rowsDet_append_comm [] (prefixCols (g 1 : Matrix (Fin m) (Fin m) K) q)
        (prefixCols (g 0 : Matrix (Fin m) (Fin m) K) p)
        [colVec (t : Matrix (Fin m) (Fin m) K) 0] (by simp; omega)
      have h3 := rowsDet_move (prefixCols (g 0 : Matrix (Fin m) (Fin m) K) p)
        (prefixCols (g 1 : Matrix (Fin m) (Fin m) K) q) []
        (colVec (t : Matrix (Fin m) (Fin m) K) 0) (by simp; omega)
      simp only [List.nil_append, List.append_nil, List.singleton_append] at h2 h3 h0'
      rw [h3, mul_eq_zero, or_iff_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))] at h0'
      rw [h2, h0', mul_zero]
    rw [frameEdgeRatio]
    exact div_ne_zero (mul_ne_zero (hga _ _ _ (by omega)) (hb _ _ (by omega)))
      (mul_ne_zero (hga _ _ _ (by omega)) (hb _ _ (by omega)))
  have hev : (![g 1, g 0, t] 2 : GL (Fin m) K) = t := rfl
  simp only [hev]
  refine ⟨fun a ha ham => by rw [he a ha ham]; exact hne a ha ham, ?_⟩
  obtain ⟨κ, -, hcr⟩ := frameMatrix_crossing (t := (t : Matrix (Fin m) (Fin m) K)) hga (e3 ▸ hgb) hm
  rw [← e3] at hcr
  rw [projFrame_mk _ hm hgb, projFrame_mk _ hm hga, crossClass_congr (fun a ha ham => he a ha ham),
    crossClass, dif_pos (det_crossMatrix_ne_zero hne), projFrameOf,
    dif_pos (det_frameMatrix_ne_zero hgb), projFrameOf, dif_pos (det_frameMatrix_ne_zero hga),
    ← map_mul]
  exact frameMatrix_eq_smul (κ := κ) (by rw [Units.val_mul]; exact hcr) hm

/-- The element that glues the side of `S` to that of `S'` with edge functions `x`. -/
noncomputable def crossingElement (S S' : Fin 3 → Flag K m) (x : ℕ → K) : PGL(m, K) :=
  (projFrame S')⁻¹ * crossClass x * projFrame S

/-- **The gluing element.** -/
theorem crossingElement_spec (hS : IsGenericTriple S) (hS' : IsGenericTriple S') (hm : 0 < m)
    {x : ℕ → K} (hx : ∀ a, 0 < a → a < m → x a ≠ 0) :
    crossingElement S S' x • S 0 = S' 1 ∧ crossingElement S S' x • S 1 = S' 0 ∧
      ∀ a, 0 < a → a < m →
        edgeCoordinate ![S 0, (crossingElement S S' x)⁻¹ • S' 2, S 1, S 2] a = x a := by
  obtain ⟨hS0, hS1⟩ := projFrame_smul_first hS hm
  obtain ⟨hS0', hS1'⟩ := projFrame_smul_first hS' hm
  obtain ⟨hx0, hx1⟩ := crossClass_smul (m := m) hx
  have e0 : crossingElement S S' x • S 0 = S' 1 := by
    rw [crossingElement, mul_smul, mul_smul, hS0, hx0, ← hS1', inv_smul_smul]
  have e1 : crossingElement S S' x • S 1 = S' 0 := by
    rw [crossingElement, mul_smul, mul_smul, hS1, hx1, ← hS0', inv_smul_smul]
  set A := crossingElement S S' x
  refine ⟨e0, e1, fun a ha ham => ?_⟩
  obtain ⟨hne, h⟩ := projFrame_crossing hS (isGenericTriple_smul hS' A⁻¹) hm
    (by rw [← e1, inv_smul_smul]) (by rw [← e0, inv_smul_smul])
  have h2 : projFrame (fun i => A⁻¹ • S' i) = crossClass x * projFrame S := by
    rw [eq_mul_inv_of_mul_eq (projFrame_smul hS' A⁻¹ hm), inv_inv]
    simp only [A, crossingElement]
    group
  rw [h2] at h
  exact (eq_of_crossClass_eq hx hne (mul_right_cancel h) ha ham).symm

/-- **The gluing element is unique.** -/
theorem eq_crossingElement (hS : IsGenericTriple S) (hS' : IsGenericTriple S') (hm : 0 < m)
    {A : PGL(m, K)} (h0 : A • S 0 = S' 1) (h1 : A • S 1 = S' 0) :
    A = crossingElement S S' fun a => edgeCoordinate ![S 0, A⁻¹ • S' 2, S 1, S 2] a := by
  obtain ⟨-, h⟩ := projFrame_crossing hS (isGenericTriple_smul hS' A⁻¹) hm
    (by rw [← h1, inv_smul_smul]) (by rw [← h0, inv_smul_smul])
  have h2 := projFrame_smul hS' A⁻¹ hm
  rw [h] at h2
  rw [crossingElement, mul_assoc, eq_inv_mul_iff_mul_eq, ← h2]
  group

end FockGoncharov
