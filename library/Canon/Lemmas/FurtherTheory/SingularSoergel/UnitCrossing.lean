import Canon.Lemmas.FurtherTheory.SingularSoergel.SingleStrand
import Canon.Lemmas.Soergel.Singular.Base.UnitLetter
import Canon.Lemmas.Soergel.Singular.Homotopy
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The complexes of a crossing of colours one

The term `M_0` of a crossing of two strands of colour one has a point for every pair of values of
the two strands, and the differential vanishes there.  Up to scalars the differential is the only
map of its degree, and no map of internal degree zero goes the other way.

## Main results

* `FurtherTheory.SingularSoergel.exists_evaluation`.
* `FurtherTheory.SingularSoergel.exists_smul_positive`, `exists_smul_negative`.
* `FurtherTheory.SingularSoergel.eq_zero_positive`, `eq_zero_negative`.
-/

noncomputable section

namespace FurtherTheory.SingularSoergel

open Soergel.Singular Soergel.Singular.Unit Polynomial

variable {k : Type} [CommRing k]

theorem compZero_positiveD (m : CrossingModule k 1 1) :
    compZero (positiveD k 1 1 m) = squareDown k Nat.one_pos Nat.one_pos (compOne m) :=
  positiveD_castSucc k 1 1 m (0 : Fin 1)

theorem compOne_positiveD (m : CrossingModule k 1 1) : compOne (positiveD k 1 1 m) = 0 :=
  positiveD_last k 1 1 m

theorem compZero_negativeD (m : CrossingModule k 1 1) : compZero (negativeD k 1 1 m) = 0 :=
  negativeD_zero k 1 1 m

theorem compOne_negativeD (m : CrossingModule k 1 1) :
    compOne (negativeD k 1 1 m) = squareUp k Nat.one_pos Nat.one_pos (compZero m) :=
  negativeD_succ k 1 1 m (0 : Fin 1)

/-- The differential `M_1 → M_0` vanishes on `M_0`. -/
theorem positiveD_inclZero (x : SquareRing k 1 1 0) : positiveD k 1 1 (inclZero x) = 0 :=
  crossingModule_ext (by rw [compZero_positiveD, compOne_inclZero, map_zero, map_zero])
    (by rw [compOne_positiveD, map_zero])

/-- The sum of the variables of the two strands acts alike from both sides. -/
theorem crossingMul_leftValue_add (m : CrossingModule k 1 1) :
    crossingMul k 1 1 (fun i => leftValue k 1 1 i (.inl 0)) m +
        crossingMul k 1 1 (fun i => leftValue k 1 1 i (.inr 0)) m =
      crossingMul k 1 1 (fun i => rightValue k 1 1 i (.inl 0)) m +
        crossingMul k 1 1 (fun i => rightValue k 1 1 i (.inr 0)) m := by
  funext i
  refine (add_mul _ _ (m i)).symm.trans (Eq.trans ?_ (add_mul _ _ (m i)))
  rw [leftValue_add k (by omega)]

/-- The differential `M_1 → M_0` on the generator. -/
theorem positiveD_inclOne_one : positiveD k 1 1 (inclOne 1) =
    crossingMul k 1 1 (fun i => rightValue k 1 1 i (.inr 0)) (inclZero 1) -
      crossingMul k 1 1 (fun i => leftValue k 1 1 i (.inl 0)) (inclZero 1) :=
  (positiveD_single_succ (0 : Fin 1)).trans (sub_eq_sub_iff_add_eq_add.mpr
    ((add_comm _ _).trans ((crossingMul_leftValue_add _).trans (add_comm _ _))))

/-- A point of the term `M_0` of a crossing of colours one: the strands take the values `p` and
`q`. -/
theorem exists_point (p q : k) : ∃ φ : SquareRing k 1 1 0 →ₐ[k] k,
    (∀ y, φ (leftValue k 1 1 0 y) = Sum.elim (fun _ => p) (fun _ => q) y) ∧
      ∀ y, φ (rightValue k 1 1 0 y) = Sum.elim (fun _ => q) (fun _ => p) y := by
  let v : SquareGen 1 1 0 → k := fun g => match g with
    | .common _ => 0
    | .leftFirst _ => p
    | .leftSecond _ => q
    | .rightFirst _ => q
    | .rightSecond _ => p
  have hv : monicOf (fun r => v (.leftFirst r)) * monicOf (fun r => v (.leftSecond r)) =
      monicOf (fun r => v (.rightFirst r)) * monicOf (fun r => v (.rightSecond r)) := by
    simp [monicOf, v, mul_comm]
  refine ⟨squarePoint v hv, ?_, ?_⟩ <;>
    rintro (r | r) <;> obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _ <;>
    simp [leftValue, rightValue, leftImage, squarePoly, monicOf, squarePoint_mk, v]

/-- The differential from `M_1` vanishes at these points. -/
theorem exists_evaluation (p q : k) : ∃ φ : CrossingModule k 1 1 →ₗ[k] k,
    (∀ x m, φ (crossingMul k 1 1 (fun i => leftValue k 1 1 i x) m) =
      Sum.elim (fun _ => p) (fun _ => q) x * φ m) ∧
    (∀ x m, φ (crossingMul k 1 1 (fun i => rightValue k 1 1 i x) m) =
      Sum.elim (fun _ => q) (fun _ => p) x * φ m) ∧
    (∀ m, φ (positiveD k 1 1 m) = 0) ∧ φ (inclZero 1) = 1 := by
  obtain ⟨φ, hl, hr⟩ := exists_point p q
  refine ⟨φ.toLinearMap ∘ₗ compZero, fun x m => ?_, fun x m => ?_, fun m => ?_, ?_⟩
  · exact (map_mul φ _ _).trans (congrArg (· * _) (hl x))
  · exact (map_mul φ _ _).trans (congrArg (· * _) (hr x))
  · rw [LinearMap.comp_apply, compZero_positiveD, AlgHom.toLinearMap_apply]
    induction compOne m using squareRing_induction (k := k) le_rfl with
    | one => rw [Base.squareDown_one le_rfl, map_sub, hl, hr, Sum.elim_inl, Sum.elim_inr, sub_self]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul c x hx => rw [map_smul, map_smul, hx, smul_zero]
    | left y x hx => rw [squareDown_leftValue_mul, map_mul, hx, mul_zero]
    | right y x hx => rw [squareDown_rightValue_mul, map_mul, hx, mul_zero]
  · rw [LinearMap.comp_apply, compZero_inclZero, AlgHom.toLinearMap_apply, map_one]

/-! ### Homogeneous elements of small degree -/

/-- All variables of the two terms have degree two. -/
theorem squareWeight_eq_two {i : ℕ} (hi : i ≤ 1) (g : SquareGen 1 1 i) :
    squareWeight 1 1 i g = 2 := by
  rcases g with r | r | r | r | r <;> simp only [squareWeight] <;> omega

theorem two_mul_degree {i : ℕ} (hi : i ≤ 1) {f : MvPolynomial (SquareGen 1 1 i) k} {d : ℤ}
    (hf : MvPolynomial.IsWeightedHomogeneous (squareWeight 1 1 i) f d)
    {e : SquareGen 1 1 i →₀ ℕ} (he : f.coeff e ≠ 0) : 2 * (e.degree : ℤ) = d := by
  rw [← hf he, Finsupp.weight_apply, Finsupp.sum, Finsupp.degree_apply, Nat.cast_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => by rw [squareWeight_eq_two hi, nsmul_eq_mul, mul_comm]

/-- There is nothing in negative degrees. -/
theorem eq_zero_of_neg {i : ℕ} (hi : i ≤ 1) {d : ℤ} (hd : d < 0) {x : SquareRing k 1 1 i}
    (hx : x ∈ squarePiece k 1 1 i d) : x = 0 := by
  obtain ⟨f, hf, rfl⟩ := hx
  rw [show f = 0 from MvPolynomial.ext _ _ fun e => by
    by_contra he
    have := two_mul_degree hi hf he
    omega, map_zero]

/-- An element of degree `2 n` is a homogeneous polynomial of degree `n` in the variables. -/
theorem exists_isHomogeneous {i n : ℕ} (hi : i ≤ 1) {x : SquareRing k 1 1 i}
    (hx : x ∈ squarePiece k 1 1 i (2 * n)) : ∃ f : MvPolynomial (SquareGen 1 1 i) k,
      f.IsHomogeneous n ∧ Ideal.Quotient.mk (squareIdeal k 1 1 i) f = x := by
  obtain ⟨f, hf, rfl⟩ := hx
  refine ⟨f, fun e he => ?_, rfl⟩
  have := two_mul_degree hi hf he
  exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one e).symm.trans (by omega)

/-- In degree zero there are only constants. -/
theorem exists_smul_one {i : ℕ} (hi : i ≤ 1) {x : SquareRing k 1 1 i}
    (hx : x ∈ squarePiece k 1 1 i 0) : ∃ c : k, x = c • 1 := by
  obtain ⟨f, hf, rfl⟩ := exists_isHomogeneous (n := 0) hi hx
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr hf)]
  exact ⟨f.coeff 0, Algebra.algebraMap_eq_smul_one (A := SquareRing k 1 1 i) (f.coeff 0)⟩

/-- In degree two `M_0` is spanned by the variables of both sides. -/
theorem mem_span_of_mem {x : SquareRing k 1 1 0} (hx : x ∈ squarePiece k 1 1 0 2) :
    x ∈ Submodule.span k {leftValue k 1 1 0 (.inl 0), leftValue k 1 1 0 (.inr 0),
      rightValue k 1 1 0 (.inl 0)} := by
  obtain ⟨f, hf, rfl⟩ := exists_isHomogeneous (n := 1) zero_le_one hx
  rw [← MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    at hf
  refine (Submodule.map_span_le (Ideal.Quotient.mkₐ k (squareIdeal k 1 1 0)).toLinearMap _ _).mpr
    ?_ (Submodule.mem_map_of_mem hf)
  have h : ∀ g : Fin 0 → SquareGen 1 1 0, squarePoly k 1 1 0 g = 1 := squarePoly_of_zero k rfl
  have hl : ∀ y, leftValue k 1 1 0 y ∈ Submodule.span k {leftValue k 1 1 0 (.inl 0),
      leftValue k 1 1 0 (.inr 0), rightValue k 1 1 0 (.inl 0)} := by
    rintro (r | r) <;> obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _ <;>
      exact Submodule.subset_span (by simp)
  have hr : ∀ y, rightValue k 1 1 0 y ∈ Submodule.span k {leftValue k 1 1 0 (.inl 0),
      leftValue k 1 1 0 (.inr 0), rightValue k 1 1 0 (.inl 0)} := by
    rintro (r | r) <;> obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
    · exact Submodule.subset_span (by simp)
    · rw [← add_sub_cancel_left (rightValue k 1 1 0 (.inl 0)) (rightValue k 1 1 0 (.inr 0)),
        ← leftValue_add k zero_le_one]
      exact sub_mem (add_mem (hl _) (hl _)) (Submodule.subset_span (by simp))
  rintro _ ⟨g, rfl⟩
  change Ideal.Quotient.mk (squareIdeal k 1 1 0) (MvPolynomial.X g) ∈ _
  rcases g with r | r | r | r | r
  · exact r.elim0
  · convert hl (.inl ⟨r, by omega⟩) using 1
    simp only [leftValue, leftImage, Sum.elim_inl, h, one_mul, coeff_squarePoly]
    rfl
  · convert hl (.inr r) using 1
    simp only [leftValue, leftImage, Sum.elim_inr, coeff_squarePoly]
  · convert hr (.inl ⟨r, by omega⟩) using 1
    simp only [rightValue, leftImage, Sum.elim_inl, h, one_mul, coeff_squarePoly]
    rfl
  · convert hr (.inr r) using 1
    simp only [rightValue, leftImage, Sum.elim_inr, coeff_squarePoly]

/-- The elements of degree two of `M_0` on which the first variables of both sides agree are the
multiples of the difference of the variables of the two ends of a strand. -/
theorem exists_smul_of_alike {x : SquareRing k 1 1 0} (hx : x ∈ squarePiece k 1 1 0 2)
    (h : leftValue k 1 1 0 (.inl 0) * x = rightValue k 1 1 0 (.inl 0) * x) :
    ∃ c : k, x = c • (leftValue k 1 1 0 (.inr 0) - rightValue k 1 1 0 (.inl 0)) := by
  obtain ⟨α, β, γ, rfl⟩ := Submodule.mem_span_triple.mp (mem_span_of_mem hx)
  obtain ⟨φ, hl, hr⟩ := exists_point (1 : k) 0
  obtain ⟨ψ, hl', hr'⟩ := exists_point (0 : k) 1
  have h₁ := congrArg φ h
  have h₂ := congrArg ψ h
  rw [map_mul, map_mul, map_add, map_add, map_smul, map_smul, map_smul, hl, hl, hr] at h₁
  rw [map_mul, map_mul, map_add, map_add, map_smul, map_smul, map_smul, hl', hl', hr'] at h₂
  simp only [Sum.elim_inl, Sum.elim_inr, smul_eq_mul, mul_one, mul_zero, add_zero, one_mul,
    zero_mul, zero_add] at h₁ h₂
  exact ⟨β, by rw [h₁, zero_smul, zero_add, eq_neg_of_add_eq_zero_right h₂.symm, neg_smul,
    ← sub_eq_add_neg, ← smul_sub]⟩

/-! ### Maps of the complexes -/

/-- Bimodule maps that agree on the generators of the two terms are equal. -/
theorem linearMap_ext {V : Type*} [AddCommGroup V] [Module k V]
    {L R : Fin 1 ⊕ Fin 1 → V →ₗ[k] V} {f g : CrossingModule k 1 1 →ₗ[k] V}
    (hf : ∀ y m, f (crossingMul k 1 1 (fun i => leftValue k 1 1 i y) m) = L y (f m))
    (hf' : ∀ y m, f (crossingMul k 1 1 (fun i => rightValue k 1 1 i y) m) = R y (f m))
    (hg : ∀ y m, g (crossingMul k 1 1 (fun i => leftValue k 1 1 i y) m) = L y (g m))
    (hg' : ∀ y m, g (crossingMul k 1 1 (fun i => rightValue k 1 1 i y) m) = R y (g m))
    (h₀ : f (inclZero 1) = g (inclZero 1)) (h₁ : f (inclOne 1) = g (inclOne 1)) : f = g := by
  refine LinearMap.ext fun m => ?_
  rw [← inclZero_add_inclOne m, map_add, map_add]
  congr 1
  · induction compZero m using squareRing_induction (k := k) zero_le_one with
    | one => exact h₀
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul c x hx => rw [map_smul, map_smul, map_smul, hx]
    | left y x hx =>
      have := crossingMul_inclZero (fun i => leftValue k 1 1 i y) x
      exact (congrArg f this).symm.trans ((hf y _).trans ((congrArg (L y) hx).trans
        ((hg y _).symm.trans (congrArg g this))))
    | right y x hx =>
      have := crossingMul_inclZero (fun i => rightValue k 1 1 i y) x
      exact (congrArg f this).symm.trans ((hf' y _).trans ((congrArg (R y) hx).trans
        ((hg' y _).symm.trans (congrArg g this))))
  · induction compOne m using squareRing_induction (k := k) le_rfl with
    | one => exact h₁
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul c x hx => rw [map_smul, map_smul, map_smul, hx]
    | left y x hx =>
      have := crossingMul_inclOne (fun i => leftValue k 1 1 i y) x
      exact (congrArg f this).symm.trans ((hf y _).trans ((congrArg (L y) hx).trans
        ((hg y _).symm.trans (congrArg g this))))
    | right y x hx =>
      have := crossingMul_inclOne (fun i => rightValue k 1 1 i y) x
      exact (congrArg f this).symm.trans ((hf' y _).trans ((congrArg (R y) hx).trans
        ((hg' y _).symm.trans (congrArg g this))))

open Soergel.GradedBimoduleComplex Soergel.Internal

theorem inclZero_mem (σ c : Fin (min 1 1 + 1) → ℤ) :
    (inclZero 1 : CrossingModule k 1 1) ∈ crossingPiece k 1 1 σ c (0 - c 0) (σ 0) :=
  single_mem_placedPiece SetLike.GradedOne.one_mem

theorem inclOne_mem (σ c : Fin (min 1 1 + 1) → ℤ) :
    (inclOne 1 : CrossingModule k 1 1) ∈ crossingPiece k 1 1 σ c (0 - c 1) (σ 1) :=
  single_mem_placedPiece SetLike.GradedOne.one_mem

theorem compZero_mem {σ c : Fin (min 1 1 + 1) → ℤ} {p h : ℤ} {m : CrossingModule k 1 1}
    (hm : m ∈ crossingPiece k 1 1 σ c p h) :
    (h = σ 0 → compZero m ∈ squarePiece k 1 1 0 (p + c 0)) ∧ (h ≠ σ 0 → compZero m = 0) :=
  mem_placedPiece.mp hm 0

theorem compOne_mem {σ c : Fin (min 1 1 + 1) → ℤ} {p h : ℤ} {m : CrossingModule k 1 1}
    (hm : m ∈ crossingPiece k 1 1 σ c p h) :
    (h = σ 1 → compOne m ∈ squarePiece k 1 1 1 (p + c 1)) ∧ (h ≠ σ 1 → compOne m = 0) :=
  mem_placedPiece.mp hm 1

theorem isBimodHom_d {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    (M : Soergel.GradedBimoduleComplex k wl wr) : IsBimodHom M M 0 1 M.d :=
  ⟨M.d_xl_apply, M.d_xr_apply, fun p q m hm => by
    rw [add_zero]
    exact M.d_mem _ _ _ hm⟩

/-- The first variables of both sides agree on the generator of `M_1`. -/
theorem alike_inclOne :
    crossingMul k 1 1 (fun i => leftValue k 1 1 i (.inl 0)) (inclOne 1) =
      crossingMul k 1 1 (fun i => rightValue k 1 1 i (.inl 0)) (inclOne 1) := by
  rw [crossingMul_inclOne, crossingMul_inclOne]
  exact congrArg (fun x => inclOne (x * 1)) (leftValue_one_eq_rightValue k (.inl 0))

/-- The first variables of both sides agree on the image of the generator of `M_1`. -/
theorem alike_of_map {F : CrossingModule k 1 1 →ₗ[k] CrossingModule k 1 1}
    (hl : ∀ y m, F (crossingMul k 1 1 (fun i => leftValue k 1 1 i y) m) =
      crossingMul k 1 1 (fun i => leftValue k 1 1 i y) (F m))
    (hr : ∀ y m, F (crossingMul k 1 1 (fun i => rightValue k 1 1 i y) m) =
      crossingMul k 1 1 (fun i => rightValue k 1 1 i y) (F m)) :
    leftValue k 1 1 0 (.inl 0) * compZero (F (inclOne 1)) =
      rightValue k 1 1 0 (.inl 0) * compZero (F (inclOne 1)) :=
  congrArg compZero
    ((hl (.inl 0) _).symm.trans ((congrArg F alike_inclOne).trans (hr (.inl 0) _)))

/-- Up to scalars the differential of a positive crossing is the only map of its degree. -/
theorem exists_smul_positive {f : (positiveCrossing k 1 1).carrier →ₗ[k] _}
    (hf : IsBimodHom (positiveCrossing k 1 1) (positiveCrossing k 1 1) 0 1 f) :
    ∃ c : k, f = c • (positiveCrossing k 1 1).d := by
  let F : CrossingModule k 1 1 →ₗ[k] CrossingModule k 1 1 := f
  have h₀ : F (inclZero 1) ∈ crossingPiece k 1 1 _ _ _ _ := hf.mem _ _ _ (inclZero_mem _ _)
  have h₁ : F (inclOne 1) ∈ crossingPiece k 1 1 _ _ _ _ := hf.mem _ _ _ (inclOne_mem _ _)
  obtain ⟨c, hc⟩ := exists_smul_of_alike ((compZero_mem h₁).1 (by decide))
    (alike_of_map (F := F) hf.xl hf.xr)
  have hd := (isBimodHom_d (positiveCrossing k 1 1)).smul c
  refine ⟨c, linearMap_ext (f := F) hf.xl hf.xr hd.xl hd.xr ?_ ?_⟩
  · have h : F (inclZero 1) = 0 := crossingModule_ext
      (((compZero_mem h₀).2 (by decide)).trans (map_zero _).symm)
      (((compOne_mem h₀).2 (by decide)).trans (map_zero _).symm)
    exact h.trans ((congrArg (c • ·) (positiveD_inclZero 1)).trans (smul_zero c)).symm
  · change F (inclOne 1) = c • positiveD k 1 1 (inclOne 1)
    refine crossingModule_ext ?_ ?_
    · rw [hc, map_smul, compZero_positiveD, compOne_inclOne, Base.squareDown_one le_rfl]
    · rw [map_smul, compOne_positiveD, smul_zero]
      exact (compOne_mem h₁).2 (by decide)

/-- No map of degree zero goes against the differential of a positive crossing. -/
theorem eq_zero_positive {f : (positiveCrossing k 1 1).carrier →ₗ[k] _}
    (hf : IsBimodHom (positiveCrossing k 1 1) (positiveCrossing k 1 1) 0 (-1) f) : f = 0 := by
  let F : CrossingModule k 1 1 →ₗ[k] CrossingModule k 1 1 := f
  have h₀ : F (inclZero 1) ∈ crossingPiece k 1 1 _ _ _ _ := hf.mem _ _ _ (inclZero_mem _ _)
  have h₁ : F (inclOne 1) ∈ crossingPiece k 1 1 _ _ _ _ := hf.mem _ _ _ (inclOne_mem _ _)
  have hz := IsBimodHom.zero (positiveCrossing k 1 1) (positiveCrossing k 1 1) 0 (-1)
  refine linearMap_ext (f := F) hf.xl hf.xr hz.xl hz.xr ?_ ?_
  · exact crossingModule_ext (((compZero_mem h₀).2 (by decide)).trans (map_zero _).symm)
      ((eq_zero_of_neg le_rfl (by decide) ((compOne_mem h₀).1 (by decide))).trans (map_zero _).symm)
  · exact crossingModule_ext (((compZero_mem h₁).2 (by decide)).trans (map_zero _).symm)
      (((compOne_mem h₁).2 (by decide)).trans (map_zero _).symm)

/-- Up to scalars the differential of a negative crossing is the only map of its degree. -/
theorem exists_smul_negative {f : (negativeCrossing k 1 1).carrier →ₗ[k] _}
    (hf : IsBimodHom (negativeCrossing k 1 1) (negativeCrossing k 1 1) 0 1 f) :
    ∃ c : k, f = c • (negativeCrossing k 1 1).d := by
  let F : CrossingModule k 1 1 →ₗ[k] CrossingModule k 1 1 := f
  have h₀ : F (inclZero 1) ∈ crossingPiece k 1 1 _ _ _ _ := hf.mem _ _ _ (inclZero_mem _ _)
  have h₁ : F (inclOne 1) ∈ crossingPiece k 1 1 _ _ _ _ := hf.mem _ _ _ (inclOne_mem _ _)
  obtain ⟨c, hc⟩ := exists_smul_one le_rfl ((compOne_mem h₀).1 (by decide))
  have hd := (isBimodHom_d (negativeCrossing k 1 1)).smul c
  refine ⟨c, linearMap_ext (f := F) hf.xl hf.xr hd.xl hd.xr ?_ ?_⟩
  · change F (inclZero 1) = c • negativeD k 1 1 (inclZero 1)
    refine crossingModule_ext ?_ ?_
    · rw [map_smul, compZero_negativeD, smul_zero]
      exact (compZero_mem h₀).2 (by decide)
    · rw [hc, map_smul, compOne_negativeD, compZero_inclZero, Base.squareUp_one le_rfl]
  · change F (inclOne 1) = c • negativeD k 1 1 (inclOne 1)
    refine crossingModule_ext ?_ ?_
    · rw [map_smul, compZero_negativeD, smul_zero]
      exact (compZero_mem h₁).2 (by decide)
    · rw [map_smul, compOne_negativeD, compZero_inclOne, map_zero, smul_zero]
      exact (compOne_mem h₁).2 (by decide)

/-- No map of degree zero goes against the differential of a negative crossing. -/
theorem eq_zero_negative {f : (negativeCrossing k 1 1).carrier →ₗ[k] _}
    (hf : IsBimodHom (negativeCrossing k 1 1) (negativeCrossing k 1 1) 0 (-1) f) : f = 0 := by
  let F : CrossingModule k 1 1 →ₗ[k] CrossingModule k 1 1 := f
  have h₀ : F (inclZero 1) ∈ crossingPiece k 1 1 _ _ _ _ := hf.mem _ _ _ (inclZero_mem _ _)
  have h₁ : F (inclOne 1) ∈ crossingPiece k 1 1 _ _ _ _ := hf.mem _ _ _ (inclOne_mem _ _)
  have hz := IsBimodHom.zero (negativeCrossing k 1 1) (negativeCrossing k 1 1) 0 (-1)
  refine linearMap_ext (f := F) hf.xl hf.xr hz.xl hz.xr ?_ ?_
  · exact crossingModule_ext (((compZero_mem h₀).2 (by decide)).trans (map_zero _).symm)
      (((compOne_mem h₀).2 (by decide)).trans (map_zero _).symm)
  · refine crossingModule_ext (Eq.trans ?_ (map_zero _).symm)
      (((compOne_mem h₁).2 (by decide)).trans (map_zero _).symm)
    obtain ⟨c, hc⟩ := exists_smul_one zero_le_one ((compZero_mem h₁).1 (by decide))
    obtain ⟨φ, hl, hr⟩ := exists_point (1 : k) 0
    have h := congrArg φ (alike_of_map (F := F) hf.xl hf.xr)
    rw [hc, map_mul, map_mul, map_smul, map_one, hl, hr, Sum.elim_inl, Sum.elim_inl, one_mul,
      zero_mul, smul_eq_mul, mul_one] at h
    rw [hc, h, zero_smul]

end FurtherTheory.SingularSoergel
