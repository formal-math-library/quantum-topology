/-
The flags fixed by a regular element with a fixed flag.
-/
import Canon.Lemmas.FockGoncharov.DualFlag

/-!
# The flags fixed by a regular element

An element of `PGL_m` that fixes a flag is upper triangular in a frame of that flag.  If its
diagonal entries there are pairwise different, it has exactly one fixed flag in each relative
position to the first one: the flags of its eigenvectors, in all orders.

## Main definitions and statements

* `GarsideBaxter.DonaldsonThomas.IsRegularAt A F`: `A` is triangular in a frame of `F`, with
  pairwise different diagonal entries.
* `GarsideBaxter.DonaldsonThomas.existsUnique_fixed_relativePosition`: the fixed flags.
-/

open Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas

variable {K : Type*} [Field K] {m : ℕ}

/-- `A` is upper triangular in some frame of `F`, with pairwise different diagonal entries. -/
def IsRegularAt (A : PGL(m, K)) (F : Flag K m) : Prop :=
  ∃ g a : GL (Fin m) K, (g : Flag K m) = F ∧ ProjGenLinGroup.mk a = A ∧
    (g⁻¹ * a * g ∈ borelUpper m K) ∧
    Function.Injective fun i => ((g⁻¹ * a * g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i i

/-- A flag is fixed exactly when its conjugated element is upper triangular. -/
theorem smul_mk_eq_iff {g a : GL (Fin m) K} :
    ProjGenLinGroup.mk a • (g : Flag K m) = g ↔ g⁻¹ * a * g ∈ borelUpper m K := by
  show ((a * g : GL (Fin m) K) : Flag K m) = g ↔ _
  rw [QuotientGroup.eq, ← inv_mem_iff]
  simp [mul_assoc]

/-- Regularity moves with a change of coordinates. -/
theorem IsRegularAt.smul {A : PGL(m, K)} {F : Flag K m} (h : IsRegularAt A F) (B : PGL(m, K)) :
    IsRegularAt (B * A * B⁻¹) (B • F) := by
  obtain ⟨g, a, rfl, rfl, hb, hd⟩ := h
  induction B using ProjGenLinGroup.induction_on with
  | mk u =>
    refine ⟨u * g, u * a * u⁻¹, rfl, by simp [map_mul, map_inv], ?_⟩
    rw [show (u * g)⁻¹ * (u * a * u⁻¹) * (u * g) = g⁻¹ * a * g by group]
    exact ⟨hb, hd⟩

/-- A matrix supported on a partial order `R` finer than `≤`, with pairwise different diagonal
entries, has a basis of eigenvectors supported on `R`. -/
theorem exists_eigenvectors {M : Matrix (Fin m) (Fin m) K} {R : Fin m → Fin m → Prop}
    (hle : ∀ i j, R i j → i ≤ j) (htrans : ∀ i j k, R i j → R j k → R i k)
    (hM : ∀ i j, ¬ R i j → M i j = 0) (hd : Function.Injective fun i => M i i) :
    ∃ C : Matrix (Fin m) (Fin m) K, (∀ i j, ¬ R i j → i ≠ j → C i j = 0) ∧ (∀ j, C j j = 1) ∧
      M * C = C * diagonal fun i => M i i := by
  classical
  have key : ∀ j, ∃ v : Fin m → K, v j = 1 ∧ (∀ i, ¬ R i j → i ≠ j → v i = 0) ∧
      M *ᵥ v = M j j • v := by
    intro j
    let p : Fin m → Prop := fun i => R i j ∧ i ≠ j
    let N : Matrix (Subtype p) (Subtype p) K :=
      Matrix.of fun i l => M i.1 l.1 - if i = l then M j j else 0
    have hN : N.BlockTriangular id := fun i l (h : l < i) => by
      have h' : ¬ R i.1 l.1 := fun hR => absurd (hle _ _ hR) (not_le.2 h)
      simp [N, hM _ _ h', h.ne']
    have hdet : IsUnit N.det := by
      rw [det_of_isUpperTriangular hN, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i _
      simpa [N, sub_ne_zero] using fun e => i.2.2 (hd e)
    let u := N⁻¹ *ᵥ fun i : Subtype p => -M i.1 j
    have hu : N *ᵥ u = fun i : Subtype p => -M i.1 j := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
    let v : Fin m → K := fun i => if h : p i then u ⟨i, h⟩ else if i = j then 1 else 0
    have hvj : v j = 1 := by simp [v, p]
    refine ⟨v, hvj, fun i h1 h2 => by simp [v, p, h1, h2], funext fun i => ?_⟩
    have hsum : (M *ᵥ v) i = (∑ l : Subtype p, M i l.1 * u l) + M i j := by
      show ∑ l, M i l * v l = _
      rw [← Fintype.sum_subtype_add_sum_subtype p]
      congr 1
      · exact Fintype.sum_congr _ _ fun l => by simp [v, l.2]
      · rw [Fintype.sum_eq_single ⟨j, fun h => h.2 rfl⟩]
        · simp [hvj]
        · intro l hl
          simp [v, l.2, show l.1 ≠ j from fun e => hl (Subtype.ext e)]
    rw [hsum, Pi.smul_apply, smul_eq_mul]
    by_cases hi : p i
    · have := congrFun hu ⟨i, hi⟩
      simp only [mulVec, dotProduct, N, of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
      rw [show v i = u ⟨i, hi⟩ by simp [v, hi]]
      linear_combination this
    · rw [Finset.sum_eq_zero fun (l : Subtype p) _ => ?_, zero_add]
      · by_cases hij : i = j
        · subst hij; rw [hvj, mul_one]
        · rw [hM i j fun h => hi ⟨h, hij⟩]
          simp [v, hi, hij]
      · rw [hM i l.1 fun h => ?_, zero_mul]
        by_cases hij : i = j
        · subst hij
          exact l.2.2 (le_antisymm (hle _ _ l.2.1) (hle _ _ h))
        · exact hi ⟨htrans _ _ _ h l.2.1, hij⟩
  choose v hv1 hv0 hv using key
  refine ⟨Matrix.of fun i j => v j i, fun i j => hv0 j i, hv1, ?_⟩
  ext i j
  rw [mul_diagonal, Matrix.mul_apply]
  exact (congrFun (hv j) i).trans (mul_comm _ _)

/-- A triangular matrix with pairwise different diagonal entries becomes diagonal in a basis of
the same flag. -/
theorem exists_borel_diagonal {a : GL (Fin m) K} {w : Equiv.Perm (Fin m)}
    (hb : a ∈ borelUpper m K) (hw : (permGL w)⁻¹ * a * permGL w ∈ borelUpper m K)
    (hd : Function.Injective fun i => (a : Matrix (Fin m) (Fin m) K) i i) :
    ∃ c ∈ borelUpper m K, (permGL w)⁻¹ * c * permGL w ∈ borelUpper m K ∧
      ((c⁻¹ * a * c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
        diagonal fun i => (a : Matrix (Fin m) (Fin m) K) i i := by
  have conj : ∀ (x : GL (Fin m) K) i j,
      (((permGL w)⁻¹ * x * permGL w : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j =
        (x : Matrix (Fin m) (Fin m) K) (w i) (w j) := fun x i j => by
    simp [permGL, Matrix.mul_apply, Matrix.one_apply]
  have hM : ∀ i j, ¬ (i ≤ j ∧ w⁻¹ i ≤ w⁻¹ j) → (a : Matrix (Fin m) (Fin m) K) i j = 0 := by
    intro i j h
    rcases not_and_or.1 h with h | h
    · exact hb (show j < i from not_le.1 h)
    · have := hw (show w⁻¹ j < w⁻¹ i from not_le.1 h)
      rw [conj] at this
      simpa using this
  obtain ⟨C, h0, h1, hC⟩ := exists_eigenvectors (M := (a : Matrix (Fin m) (Fin m) K))
    (R := fun i j => i ≤ j ∧ w⁻¹ i ≤ w⁻¹ j) (fun _ _ h => h.1)
    (fun _ _ _ h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩) hM hd
  have hCb : C.BlockTriangular id := fun i j (h : j < i) =>
    h0 i j (fun h' => absurd h'.1 (not_le.2 h)) h.ne'
  have hdet : C.det ≠ 0 := by rw [det_of_isUpperTriangular hCb]; simp [h1]
  let c := GeneralLinearGroup.mkOfDetNeZero C hdet
  refine ⟨c, hCb, fun i j (h : j < i) => ?_, ?_⟩
  · show (((permGL w)⁻¹ * c * permGL w : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) i j = 0
    rw [conj]
    exact h0 _ _ (fun h' => absurd (by simpa using h'.2) (not_le.2 h)) fun e =>
      h.ne' (w.injective e)
  · rw [mul_assoc, Units.val_mul, Units.val_mul, show ((a : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K) * (c : Matrix (Fin m) (Fin m) K) = C * _ from hC]
    exact Units.inv_mul_cancel_left c _

/-- A frame of the flag in which a regular element is diagonal. -/
theorem IsRegularAt.exists_diagonal {A : PGL(m, K)} {F : Flag K m} (h : IsRegularAt A F) :
    ∃ g a : GL (Fin m) K, ∃ d : Fin m → K, (g : Flag K m) = F ∧ ProjGenLinGroup.mk a = A ∧
      Function.Injective d ∧
      ((g⁻¹ * a * g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = diagonal d := by
  obtain ⟨g, a, rfl, rfl, hb, hd⟩ := h
  obtain ⟨c, hc, -, e⟩ := exists_borel_diagonal (w := 1) hb
    (by simpa [show permGL (K := K) (1 : Equiv.Perm (Fin m)) = 1 from
      Units.ext (Matrix.submatrix_id_id _)] using hb) hd
  refine ⟨g * c, a, _, QuotientGroup.mk_mul_of_mem g hc, rfl, hd, ?_⟩
  rw [show (g * c)⁻¹ * a * (g * c) = c⁻¹ * (g⁻¹ * a * g) * c by group]
  exact e

/-- A diagonal matrix stays diagonal after permuting the basis. -/
theorem permGL_conj_diagonal {x : GL (Fin m) K} {d : Fin m → K} (w : Equiv.Perm (Fin m))
    (h : (x : Matrix (Fin m) (Fin m) K) = diagonal d) :
    (((permGL w)⁻¹ * x * permGL w : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) =
      diagonal (d ∘ w) := by
  ext i j
  simp only [permGL, Units.val_mul, h]
  by_cases hij : i = j <;>
    simp [Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, hij]

/-- **A regular element fixes exactly one flag in each relative position to its flag.** -/
theorem existsUnique_fixed_relativePosition {A : PGL(m, K)} {F : Flag K m} (h : IsRegularAt A F)
    (w : Equiv.Perm (Fin m)) : ∃! F', A • F' = F' ∧ HasRelativePosition F F' w := by
  obtain ⟨g, a, d, rfl, rfl, hd, e⟩ := h.exists_diagonal
  refine ⟨((g * permGL w : GL (Fin m) K) : Flag K m),
    ⟨smul_mk_eq_iff.2 ?_, ⟨g, g * permGL w, rfl, rfl, mul_permGL g w⟩⟩, ?_⟩
  · rw [show (g * permGL w)⁻¹ * a * (g * permGL w) = (permGL w)⁻¹ * (g⁻¹ * a * g) * permGL w by
      group]
    show Matrix.BlockTriangular _ id
    rw [permGL_conj_diagonal w e]
    exact blockTriangular_diagonal _
  rintro F' ⟨hfix, g', g'', hg, rfl, he⟩
  obtain rfl : g'' = g' * permGL w := Units.ext (he.trans (mul_permGL g' w).symm)
  rw [smul_mk_eq_iff] at hfix
  have hb : g⁻¹ * g' ∈ borelUpper m K := QuotientGroup.eq.1 hg.symm
  set b := g⁻¹ * g' with hbdef
  set x := g⁻¹ * a * g with hxdef
  have hx : x ∈ borelUpper m K := by
    show Matrix.BlockTriangular _ id
    rw [e]
    exact blockTriangular_diagonal _
  set n := b⁻¹ * x * b with hndef
  have hn : n ∈ borelUpper m K := mul_mem (mul_mem (inv_mem hb) hx) hb
  have hnw : (permGL w)⁻¹ * n * permGL w ∈ borelUpper m K := by
    rwa [show (g' * permGL w)⁻¹ * a * (g' * permGL w) = (permGL w)⁻¹ * n * permGL w by
      simp only [hndef, hbdef, hxdef]; group] at hfix
  have hdiag : ∀ i, (n : Matrix (Fin m) (Fin m) K) i i = d i := fun i => by
    have hz : (b : Matrix (Fin m) (Fin m) K) * n = (x : Matrix (Fin m) (Fin m) K) * b := by
      rw [← Units.val_mul, ← Units.val_mul, show b * n = x * b by simp only [hndef]; group]
    have h1 := congrFun (congrFun hz i) i
    rw [Matrix.mul_apply, Finset.sum_eq_single i, e, diagonal_mul] at h1
    · have hbi : (b : Matrix (Fin m) (Fin m) K) i i ≠ 0 :=
        Finset.prod_ne_zero_iff.1 ((det_of_isUpperTriangular hb).symm.trans_ne
          ((Matrix.isUnit_iff_isUnit_det _).1 b.isUnit).ne_zero) i (Finset.mem_univ i)
      exact mul_left_cancel₀ hbi (h1.trans (mul_comm _ _))
    · intro l _ hl
      rcases hl.lt_or_gt with h | h
      · rw [hb (show id l < id i from h), zero_mul]
      · rw [hn (show id i < id l from h), mul_zero]
    · simp
  obtain ⟨c, hc, hcw, hcd⟩ := exists_borel_diagonal hn hnw (by simpa only [hdiag] using hd)
  have ht : ((b * c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K).IsDiag := fun i j hij => by
    have hz : (x : Matrix (Fin m) (Fin m) K) * ((b * c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
        = ((b * c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
          ((c⁻¹ * n * c : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := by
      rw [← Units.val_mul x, ← Units.val_mul (b * c)]
      exact congrArg _ (show x * (b * c) = (b * c) * (c⁻¹ * n * c) by simp only [hndef]; group)
    have h1 := congrFun (congrFun hz i) j
    simp only [e, hcd, hdiag] at h1
    rw [diagonal_mul, mul_diagonal] at h1
    by_contra h0
    exact hij (hd (mul_right_cancel₀ h0 (h1.trans (mul_comm _ _))))
  refine QuotientGroup.eq.2 ?_
  rw [show (g' * permGL w)⁻¹ * (g * permGL w) =
      ((permGL w)⁻¹ * c * permGL w) * ((permGL w)⁻¹ * (b * c)⁻¹ * permGL w) by
    simp only [hbdef]; group]
  refine mul_mem hcw ?_
  rw [show (permGL w)⁻¹ * (b * c)⁻¹ * permGL w = ((permGL w)⁻¹ * (b * c) * permGL w)⁻¹ by group]
  refine inv_mem ?_
  show Matrix.BlockTriangular _ id
  rw [permGL_conj_diagonal w (ht.diagonal_diag.symm)]
  exact blockTriangular_diagonal _

end GarsideBaxter.DonaldsonThomas
