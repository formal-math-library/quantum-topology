import Canon.Lemmas.FoamCategories.ColouredKR.CrossingRows
import Canon.Lemmas.FoamCategories.ColouredKR.RootReduction
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The maps of rings of a step of a crossing

A step from `Γ_t` to `Γ_(t-1)` moves a root `z` from the alphabets of the lower rung, the left
middle and the upper rung to that of the right middle, a step to `Γ_(t+1)` moves one back.  So a
polynomial in the alphabets of `Γ_t` becomes one in those of the next web and `z`; the reduced top
coefficient, after multiplying by the root polynomial of the top left corner in the second case,
is a map over the ring of the corners that takes the ideal of the rows into that of the next.

## Main results

* `FoamCat.downMap_mem`, `FoamCat.upMap_mem`: the ideals of the rows.
-/

open Polynomial

namespace FoamCat

variable {a b : ℕ} {k : Type} [CommRing k]

/-- The ideal of the second entries of the rows of a web of a crossing. -/
noncomputable def crossingRowIdeal (k : Type) [CommRing k] (t : CrossingState a b) :
    Ideal (MvPolynomial (crossingWeb a b t).Var k) :=
  Ideal.span (Set.range ((crossingWeb a b t).rowRight k))

/-- The constant coefficient of the generating polynomial of a segment is one. -/
theorem coeff_zero_crossingPoly (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) :
    (crossingPoly k t s).coeff 0 = 1 :=
  coeff_zero_segmentPoly _ _ _

/-- The degree of the generating polynomial of a segment is at most its colour. -/
theorem natDegree_crossingPoly_le (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) :
    (crossingPoly k t s).natDegree ≤ (crossingWeb a b t).colour s :=
  natDegree_segmentPoly_le _ _ _

/-- The root polynomial of a segment. -/
noncomputable def segmentRoots (k : Type) [CommRing k] (t : CrossingState a b)
    (s : Fin 4 ⊕ Fin 4) : (MvPolynomial (crossingWeb a b t).Var k)[X] :=
  rootPoly (crossingPoly k t s).coeff ((crossingWeb a b t).colour s)

/-- The root polynomial of a segment is monic. -/
theorem monic_segmentRoots (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) :
    (segmentRoots k t s).Monic :=
  (monic_rootPoly (coeff_zero_crossingPoly t s) _).1

/-- The degree of a generating polynomial of the first members of a sequence. -/
theorem natDegree_truncPoly_le {A : Type*} [CommRing A] (e : ℕ → A) (m : ℕ) :
    (truncPoly e (m + 1)).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

/-- The constant coefficient of a generating polynomial of the first members of a sequence. -/
theorem coeff_zero_truncPoly {A : Type*} [CommRing A] (e : ℕ → A) (m : ℕ) :
    (truncPoly e (m + 1)).coeff 0 = e 0 := by
  simp [truncPoly, coeff_X_pow]

/-- The map of rings given by the images of the generating polynomials of the segments. -/
noncomputable def segmentHom {A : Type*} [CommRing A] [Algebra k A] (t : CrossingState a b)
    (Q : Fin 4 ⊕ Fin 4 → A[X]) : MvPolynomial (crossingWeb a b t).Var k →ₐ[k] A :=
  MvPolynomial.aeval fun v => (Q v.1).coeff ((v.2 : ℕ) + 1)

/-- The images of the generating polynomials under such a map. -/
theorem map_crossingPoly_segmentHom {A : Type*} [CommRing A] [Algebra k A] (t : CrossingState a b)
    {Q : Fin 4 ⊕ Fin 4 → A[X]} {s : Fin 4 ⊕ Fin 4} (h0 : (Q s).coeff 0 = 1)
    (hdeg : (Q s).natDegree ≤ (crossingWeb a b t).colour s) :
    (crossingPoly k t s).map (segmentHom (k := k) t Q).toRingHom = Q s :=
  map_segmentPoly _ s h0 hdeg fun i => MvPolynomial.aeval_X _ (⟨s, i⟩ : (crossingWeb a b t).Var)

/-- The image of a segment with a root `z` added. -/
noncomputable def addRoot (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) :
    (MvPolynomial (crossingWeb a b t).Var k)[X][X] :=
  (crossingPoly k t s).map C * (1 + C X * X)

/-- The image of a segment with the root `z` taken out. -/
noncomputable def removeRoot (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) (m : ℕ) :
    (MvPolynomial (crossingWeb a b t).Var k)[X][X] :=
  truncPoly (dropRoot X fun i => C ((crossingPoly k t s).coeff i)) (m + 1)

/-- The substitution of a step downwards. -/
noncomputable def downImage (k : Type) [CommRing k] (t t' : CrossingState a b) :
    Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t').Var k)[X][X] :=
  Sum.elim (fun i => (crossingPoly k t' (Sum.inl i)).map C)
    ![addRoot t' (Sum.inr 0), addRoot t' (Sum.inr 1), removeRoot t' (Sum.inr 2) (b - t.1),
      addRoot t' (Sum.inr 3)]

/-- The substitution of a step upwards. -/
noncomputable def upImage (k : Type) [CommRing k] (t t' : CrossingState a b) :
    Fin 4 ⊕ Fin 4 → (MvPolynomial (crossingWeb a b t').Var k)[X][X] :=
  Sum.elim (fun i => (crossingPoly k t' (Sum.inl i)).map C)
    ![removeRoot t' (Sum.inr 0) t.1, removeRoot t' (Sum.inr 1) (a + t.1),
      addRoot t' (Sum.inr 2), removeRoot t' (Sum.inr 3) (a + t.1 - b)]

/-- The map of rings of a step downwards. -/
noncomputable def downMap (k : Type) [CommRing k] (t t' : CrossingState a b) :
    MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k :=
  (topCoeff (segmentRoots k t' (Sum.inr 2)) (b - t.1)).restrictScalars k ∘ₗ
    (segmentHom t (downImage k t t')).toLinearMap

/-- The map of rings of a step upwards. -/
noncomputable def upMap (k : Type) [CommRing k] (t t' : CrossingState a b) :
    MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k :=
  (topCoeff (segmentRoots k t' (Sum.inr 0)) t.1).restrictScalars k ∘ₗ
    LinearMap.mulRight k (segmentRoots k t' (Sum.inl 2)) ∘ₗ
      (segmentHom t (upImage k t t')).toLinearMap

/-- The constant coefficient and the degree of the image of a segment with a root added. -/
theorem addRoot_bounds (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) :
    (addRoot (k := k) t s).coeff 0 = 1 ∧
      (addRoot (k := k) t s).natDegree ≤ (crossingWeb a b t).colour s + 1 := by
  constructor
  · rw [addRoot, mul_coeff_zero, coeff_map, coeff_zero_crossingPoly, map_one, one_mul]
    simp
  · refine natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_map_le.trans (natDegree_crossingPoly_le t s)) ?_)
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- The constant coefficient and the degree of the image of a segment with a root taken out. -/
theorem removeRoot_bounds (t : CrossingState a b) (s : Fin 4 ⊕ Fin 4) (m : ℕ) :
    (removeRoot (k := k) t s m).coeff 0 = 1 ∧
      (removeRoot (k := k) t s m).natDegree ≤ m := by
  refine ⟨?_, natDegree_truncPoly_le _ _⟩
  rw [removeRoot, coeff_zero_truncPoly]
  simp [dropRoot, coeff_zero_crossingPoly]

/-- The constant coefficient and the degree of the image of a corner. -/
theorem corner_bounds (t t' : CrossingState a b) (i : Fin 4) :
    ((crossingPoly k t' (Sum.inl i)).map C).coeff 0 = 1 ∧
      ((crossingPoly k t' (Sum.inl i)).map C).natDegree ≤
        (crossingWeb a b t).colour (Sum.inl i) := by
  refine ⟨?_, natDegree_map_le.trans (natDegree_crossingPoly_le t' _)⟩
  rw [coeff_map, coeff_zero_crossingPoly, map_one]

/-- The images of the generating polynomials under a step downwards. -/
theorem map_crossingPoly_down {t t' : CrossingState a b} (h : (t'.1 : ℕ) + 1 = t.1)
    (s : Fin 4 ⊕ Fin 4) :
    (crossingPoly k t s).map (segmentHom (k := k) t (downImage k t t')).toRingHom =
      downImage k t t' s := by
  have ha := t.2
  have ha' := t'.2
  have hb : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  rcases s with i | i
  · exact map_crossingPoly_segmentHom t (corner_bounds t t' i).1 (corner_bounds t t' i).2
  · fin_cases i
    · exact map_crossingPoly_segmentHom t (addRoot_bounds t' (Sum.inr 0)).1
        ((addRoot_bounds t' (Sum.inr 0)).2.trans (show (t'.1 : ℕ) + 1 ≤ t.1 by omega))
    · exact map_crossingPoly_segmentHom t (addRoot_bounds t' (Sum.inr 1)).1
        ((addRoot_bounds t' (Sum.inr 1)).2.trans (show a + t'.1 + 1 ≤ a + t.1 by omega))
    · exact map_crossingPoly_segmentHom t (removeRoot_bounds t' (Sum.inr 2) _).1
        (removeRoot_bounds t' (Sum.inr 2) (b - t.1)).2
    · exact map_crossingPoly_segmentHom t (addRoot_bounds t' (Sum.inr 3)).1
        ((addRoot_bounds t' (Sum.inr 3)).2.trans
          (show a + t'.1 - b + 1 ≤ a + t.1 - b by omega))

/-- The images of the generating polynomials under a step upwards. -/
theorem map_crossingPoly_up {t t' : CrossingState a b} (h : (t.1 : ℕ) + 1 = t'.1)
    (s : Fin 4 ⊕ Fin 4) :
    (crossingPoly k t s).map (segmentHom (k := k) t (upImage k t t')).toRingHom =
      upImage k t t' s := by
  have hb : (t'.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t'.1.isLt
  rcases s with i | i
  · exact map_crossingPoly_segmentHom t (corner_bounds t t' i).1 (corner_bounds t t' i).2
  · fin_cases i
    · exact map_crossingPoly_segmentHom t (removeRoot_bounds t' (Sum.inr 0) _).1
        (removeRoot_bounds t' (Sum.inr 0) t.1).2
    · exact map_crossingPoly_segmentHom t (removeRoot_bounds t' (Sum.inr 1) _).1
        (removeRoot_bounds t' (Sum.inr 1) (a + t.1)).2
    · exact map_crossingPoly_segmentHom t (addRoot_bounds t' (Sum.inr 2)).1
        ((addRoot_bounds t' (Sum.inr 2)).2.trans (show b - t'.1 + 1 ≤ b - t.1 by omega))
    · exact map_crossingPoly_segmentHom t (removeRoot_bounds t' (Sum.inr 3) _).1
        (removeRoot_bounds t' (Sum.inr 3) (a + t.1 - b)).2

variable {A : Type*} [CommRing A] {t : CrossingState a b}
  (ψ : (MvPolynomial (crossingWeb a b t).Var k)[X] →+* A)

/-- The image of a segment with a root added. -/
theorem map_addRoot (s : Fin 4 ⊕ Fin 4) :
    (addRoot t s).map ψ = ((crossingPoly k t s).map (ψ.comp C)) * (1 + C (ψ X) * X) := by
  rw [addRoot, Polynomial.map_mul, Polynomial.map_map]
  simp

/-- Where a segment has the root `z`, putting it back undoes taking it out. -/
theorem one_add_mul_map_removeRoot {s : Fin 4 ⊕ Fin 4} {m : ℕ}
    (hm : (crossingWeb a b t).colour s = m + 1) (h : ψ (segmentRoots k t s) = 0) :
    (1 + C (ψ X) * X) * (removeRoot t s m).map ψ = (crossingPoly k t s).map (ψ.comp C) := by
  set e : ℕ → (MvPolynomial (crossingWeb a b t).Var k)[X] :=
    fun i => C ((crossingPoly k t s).coeff i) with he
  have htop : ψ (dropRoot X e (m + 1)) = 0 := by
    have hW : (rootPoly e (m + 1)).eval X = segmentRoots k t s := by
      rw [segmentRoots, hm, show e = ⇑C ∘ (crossingPoly k t s).coeff from rfl, ← map_rootPoly,
        eval_map, eval₂_C_X]
    rw [dropRoot_eq_eval, hW, map_mul, h, mul_zero]
  have hlast : (1 + C X * X) * removeRoot t s m =
      (crossingPoly k t s).map C - C (dropRoot X e (m + 1)) * X ^ (m + 1) := by
    rw [removeRoot, one_add_mul_truncPoly, ← he]
    congr 1
    rw [show e = fun i => ((crossingPoly k t s).map C).coeff i from
      funext fun i => (coeff_map C i).symm]
    refine truncPoly_coeff (lt_of_le_of_lt natDegree_map_le ?_)
    have := natDegree_crossingPoly_le (k := k) t s
    omega
  have := congrArg (Polynomial.map ψ) hlast
  simpa [Polynomial.map_map, htop] using this

/-- Where the rows vanish and the generating polynomial at `s` is the product of those at `s₁`
and `s₂`, the root polynomials multiply. -/
theorem segmentRoots_sub_mul_mem (t : CrossingState a b) {s s₁ s₂ : Fin 4 ⊕ Fin 4}
    (hc : (crossingWeb a b t).colour s =
      (crossingWeb a b t).colour s₁ + (crossingWeb a b t).colour s₂)
    (h : (crossingPoly k t s).map (Ideal.Quotient.mk (crossingRowIdeal k t)) =
      (crossingPoly k t s₁).map (Ideal.Quotient.mk (crossingRowIdeal k t)) *
        (crossingPoly k t s₂).map (Ideal.Quotient.mk (crossingRowIdeal k t))) :
    segmentRoots k t s - segmentRoots k t s₁ * segmentRoots k t s₂ ∈
      (crossingRowIdeal k t).map C := by
  set q := Ideal.Quotient.mk (crossingRowIdeal k t)
  rw [Ideal.mem_map_C_iff]
  intro i
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map]
  have hq : ∀ s, (segmentRoots k t s).map q =
      rootPoly ((crossingPoly k t s).map q).coeff ((crossingWeb a b t).colour s) := fun s => by
    rw [segmentRoots, map_rootPoly]
    congr 1
    funext j
    simp [coeff_map]
  rw [Polynomial.map_sub, Polynomial.map_mul, hq, hq, hq, hc, h,
    rootPoly_mul (natDegree_map_le.trans (natDegree_crossingPoly_le t s₁))
      (natDegree_map_le.trans (natDegree_crossingPoly_le t s₂)), sub_self, coeff_zero]

/-- The equations of the rows in a quotient that kills them. -/
theorem crossing_equations (t : CrossingState a b) {A : Type*} [CommRing A]
    (φ : MvPolynomial (crossingWeb a b t).Var k →+* A)
    (hφ : crossingRowIdeal k t ≤ RingHom.ker φ) :
    (crossingPoly k t (Sum.inr 1)).map φ =
        (crossingPoly k t (Sum.inl 0)).map φ * (crossingPoly k t (Sum.inr 0)).map φ ∧
      (crossingPoly k t (Sum.inr 0)).map φ * (crossingPoly k t (Sum.inr 2)).map φ =
        (crossingPoly k t (Sum.inl 1)).map φ ∧
      (crossingPoly k t (Sum.inl 2)).map φ * (crossingPoly k t (Sum.inr 3)).map φ =
        (crossingPoly k t (Sum.inr 1)).map φ ∧
      (crossingPoly k t (Sum.inl 3)).map φ =
        (crossingPoly k t (Sum.inr 3)).map φ * (crossingPoly k t (Sum.inr 2)).map φ :=
  (crossing_map_rowRight_eq_zero_iff t φ).1 fun r => hφ (Ideal.subset_span ⟨r, rfl⟩)

/-- The reduced coefficient of a member of the ideal of a modulus and of extended coefficients. -/
theorem topCoeff_mem {A : Type*} [CommRing A] {I : Ideal A} {W : A[X]} (hW : W.Monic) (n : ℕ)
    {p : A[X]} (hp : p ∈ I.map C ⊔ Ideal.span {W}) : topCoeff W n p ∈ I := by
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  rw [map_add, mul_comm g W, topCoeff_mul_self hW, add_zero, ← Ideal.Quotient.eq_zero_iff_mem,
    map_topCoeff _ hW, show x.map (Ideal.Quotient.mk I) = 0 from ?_, map_zero]
  ext i
  rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_map_C_iff.1 hx i

variable {t' : CrossingState a b}

/-- Where the rows of the next web and the root polynomial vanish, so does the image of a step
downwards of the ideal of the rows. -/
theorem down_segmentHom_eq_zero (h : (t'.1 : ℕ) + 1 = t.1)
    (φ : (MvPolynomial (crossingWeb a b t').Var k)[X] →+* A)
    (hI : crossingRowIdeal k t' ≤ RingHom.ker (φ.comp C))
    (hW : φ (segmentRoots k t' (Sum.inr 2)) = 0) {p : MvPolynomial (crossingWeb a b t).Var k}
    (hp : p ∈ crossingRowIdeal k t) : φ (segmentHom t (downImage k t t') p) = 0 := by
  have hb : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  obtain ⟨e₀, e₁, e₂, e₃⟩ := crossing_equations t' (φ.comp C) hI
  have hw := one_add_mul_map_removeRoot φ (s := Sum.inr 2) (m := b - t.1)
    (show b - t'.1 = b - t.1 + 1 by omega) hW
  have hle : crossingRowIdeal k t ≤
      RingHom.ker (φ.comp (segmentHom (k := k) t (downImage k t t')).toRingHom) := by
    rw [crossingRowIdeal, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    refine (crossing_map_rowRight_eq_zero_iff t _).2 ?_ r
    simp only [← Polynomial.map_map, map_crossingPoly_down h]
    simp only [downImage, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Polynomial.map_map,
      map_addRoot]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [e₀, mul_assoc]
    · rw [mul_assoc, hw, e₁]
    · rw [← mul_assoc, e₂]
    · rw [mul_assoc, hw, e₃]
  exact hle hp

/-- Where the rows of the next web and the root polynomials of the lower rung, the left middle
and the upper rung vanish, so does the image of a step upwards of the ideal of the rows. -/
theorem up_segmentHom_eq_zero (h : (t.1 : ℕ) + 1 = t'.1)
    (φ : (MvPolynomial (crossingWeb a b t').Var k)[X] →+* A)
    (hI : crossingRowIdeal k t' ≤ RingHom.ker (φ.comp C))
    (hR : φ (segmentRoots k t' (Sum.inr 0)) = 0) (hS : φ (segmentRoots k t' (Sum.inr 1)) = 0)
    (hU : φ (segmentRoots k t' (Sum.inr 3)) = 0) {p : MvPolynomial (crossingWeb a b t).Var k}
    (hp : p ∈ crossingRowIdeal k t) : φ (segmentHom t (upImage k t t') p) = 0 := by
  have hat := t.2
  obtain ⟨e₀, e₁, e₂, e₃⟩ := crossing_equations t' (φ.comp C) hI
  have hr := one_add_mul_map_removeRoot φ (s := Sum.inr 0) (m := t.1)
    (show (t'.1 : ℕ) = t.1 + 1 by omega) hR
  have hs := one_add_mul_map_removeRoot φ (s := Sum.inr 1) (m := a + t.1)
    (show a + t'.1 = a + t.1 + 1 by omega) hS
  have hu := one_add_mul_map_removeRoot φ (s := Sum.inr 3) (m := a + t.1 - b)
    (show a + t'.1 - b = a + t.1 - b + 1 by omega) hU
  have hle : crossingRowIdeal k t ≤
      RingHom.ker (φ.comp (segmentHom (k := k) t (upImage k t t')).toRingHom) := by
    rw [crossingRowIdeal, Ideal.span_le]
    rintro _ ⟨r, rfl⟩
    refine (crossing_map_rowRight_eq_zero_iff t _).2 ?_ r
    simp only [← Polynomial.map_map, map_crossingPoly_up h]
    simp only [upImage, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val, Polynomial.map_map,
      map_addRoot]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine sub_eq_zero.1 (eq_zero_of_one_add_mul (z := φ X) ?_)
      rw [mul_sub, hs, mul_left_comm, hr, e₀, sub_self]
    · rw [← mul_assoc, mul_comm _ (1 + C (φ X) * X), ← mul_assoc,
        mul_assoc _ _ (Polynomial.map _ _),
        mul_comm (Polynomial.map φ _) (Polynomial.map _ _), ← mul_assoc, mul_right_comm, hr, e₁]
    · refine sub_eq_zero.1 (eq_zero_of_one_add_mul (z := φ X) ?_)
      rw [mul_sub, mul_left_comm, hu, hs, e₂, sub_self]
    · rw [← mul_assoc, mul_right_comm, mul_comm _ (1 + C (φ X) * X), hu, e₃]
  exact hle hp

/-- A quotient of polynomials by an ideal that holds an extended ideal kills that ideal. -/
theorem le_ker_mk_comp_C {B : Type*} [CommRing B] {I : Ideal B} {J : Ideal B[X]}
    (hJ : I.map C ≤ J) : I ≤ RingHom.ker ((Ideal.Quotient.mk J).comp C) := fun x hx => by
  rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact hJ (Ideal.mem_map_of_mem C hx)

/-- A step downwards takes the ideal of the rows into that of the next web. -/
theorem downMap_mem (h : (t'.1 : ℕ) + 1 = t.1) {p : MvPolynomial (crossingWeb a b t).Var k}
    (hp : p ∈ crossingRowIdeal k t) : downMap k t t' p ∈ crossingRowIdeal k t' := by
  let J : Ideal (MvPolynomial (crossingWeb a b t').Var k)[X] :=
    (crossingRowIdeal k t').map C ⊔ Ideal.span {segmentRoots k t' (Sum.inr 2)}
  have hW : Ideal.Quotient.mk J (segmentRoots k t' (Sum.inr 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))
  refine topCoeff_mem (monic_segmentRoots t' _) _ (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  refine down_segmentHom_eq_zero h
    (A := (MvPolynomial (crossingWeb a b t').Var k)[X] ⧸ J) (Ideal.Quotient.mk J) ?_ hW hp
  exact le_ker_mk_comp_C (J := J) le_sup_left

/-- A step upwards takes the ideal of the rows into that of the next web. -/
theorem upMap_mem (h : (t.1 : ℕ) + 1 = t'.1) {p : MvPolynomial (crossingWeb a b t).Var k}
    (hp : p ∈ crossingRowIdeal k t) : upMap k t t' p ∈ crossingRowIdeal k t' := by
  have hat := t'.2
  obtain ⟨q₀, -, q₂, -⟩ := crossing_equations t' (Ideal.Quotient.mk (crossingRowIdeal k t'))
    (le_of_eq Ideal.mk_ker.symm)
  let W := segmentRoots k t' (Sum.inr 0)
  let M := segmentRoots k t' (Sum.inl 2)
  let J : Ideal (MvPolynomial (crossingWeb a b t').Var k)[X] :=
    (crossingRowIdeal k t').map C ⊔ Ideal.span {W}
  let J' : Ideal (MvPolynomial (crossingWeb a b t').Var k)[X] :=
    Submodule.comap (LinearMap.mulRight (MvPolynomial (crossingWeb a b t').Var k)[X] M) J
  have hJ : J ≤ J' := fun x hx => J.mul_mem_right M hx
  have hW : W ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hS : segmentRoots k t' (Sum.inr 1) ∈ J := by
    have h' : segmentRoots k t' (Sum.inr 1) - segmentRoots k t' (Sum.inl 0) * W ∈ J :=
      Ideal.mem_sup_left (segmentRoots_sub_mul_mem t'
        (show a + t'.1 = a + t'.1 from rfl) q₀)
    have h'' := J.add_mem h' (J.mul_mem_left (segmentRoots k t' (Sum.inl 0)) hW)
    rwa [sub_add_cancel] at h''
  have hU : segmentRoots k t' (Sum.inr 3) ∈ J' := by
    have h' : segmentRoots k t' (Sum.inr 1) - M * segmentRoots k t' (Sum.inr 3) ∈ J :=
      Ideal.mem_sup_left (segmentRoots_sub_mul_mem t'
        (show a + t'.1 = b + (a + t'.1 - b) by omega) q₂.symm)
    show segmentRoots k t' (Sum.inr 3) * M ∈ J
    have h'' := J.sub_mem hS h'
    rwa [sub_sub_cancel, mul_comm] at h''
  have h0 : ∀ x ∈ J', Ideal.Quotient.mk J' x = 0 := fun x hx =>
    Ideal.Quotient.eq_zero_iff_mem.2 hx
  refine topCoeff_mem (monic_segmentRoots t' _) _
    (show segmentHom t (upImage k t t') p ∈ J' from Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  refine up_segmentHom_eq_zero h
    (A := (MvPolynomial (crossingWeb a b t').Var k)[X] ⧸ J') (Ideal.Quotient.mk J') ?_
    (h0 _ (hJ hW)) (h0 _ (hJ hS)) (h0 _ hU) hp
  exact le_ker_mk_comp_C (J := J') (le_sup_left.trans hJ)

end FoamCat
