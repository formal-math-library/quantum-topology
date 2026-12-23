/-
The trinion of SL₃ is holonomic.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.BracketGenerators
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Basic
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellAdjoin
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellBracket
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellGenerators
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CoordRelations
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.NilpotentTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PantsSymmetries
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.PairGenerators
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The trinion of `SL₃` is holonomic

A point with values in a field where an entry of the tensor is not zero is moved to the cell by a
shift of indices, and one where an entry of the cotensor is not zero by the duality as well.  On
the cell the brackets of the coordinates are invertible and the coordinates generate, so every
tangent vector is Hamiltonian.  Elsewhere the quadrics make the moments square zero, and tangent
vectors that kill the functions vanishing at the point move them in their orbits, which the
moments generate.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.isHolonomic_of_bracket_coord`: the property, for a
  bracket with the given values on the coordinates.
-/

noncomputable section

open MvPolynomial Function Matrix TrivSqZeroExt

namespace GarsideBaxter.MooreTachikawa

section General

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A} {K : Type} [Field K]
  [Algebra ℂ K] {φ : A →ₐ[ℂ] K} {δ : A →ₗ[ℂ] K}

/-- Hamiltonian tangent vectors are carried along automorphisms of the bracket. -/
theorem mem_span_of_comp (σ : A →ₐ[ℂ] A) (hσ : Surjective σ)
    (hbr : ∀ a b, σ (P.bracket a b) = P.bracket (σ a) (σ b))
    (h : δ ∘ₗ σ.toLinearMap ∈
      Submodule.span K (Set.range fun a ↦ (φ.comp σ).toLinearMap ∘ₗ P.bracket a)) :
    δ ∈ Submodule.span K (Set.range fun a ↦ φ.toLinearMap ∘ₗ P.bracket a) := by
  let R : (A →ₗ[ℂ] K) →ₗ[K] (A →ₗ[ℂ] K) :=
    { toFun := fun v ↦ v ∘ₗ σ.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hle : Submodule.span K (Set.range fun a ↦ (φ.comp σ).toLinearMap ∘ₗ P.bracket a) ≤
      (Submodule.span K (Set.range fun a ↦ φ.toLinearMap ∘ₗ P.bracket a)).map R := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨σ a, rfl⟩,
      LinearMap.ext fun b ↦ congrArg φ (hbr a b).symm⟩
  obtain ⟨v, hv, hv'⟩ := hle h
  rwa [LinearMap.ext fun b ↦ (by obtain ⟨b, rfl⟩ := hσ b; exact LinearMap.congr_fun hv'.symm b :
    δ b = v b)]

end General

namespace SlThree

variable {K : Type} [Field K] [Algebra ℂ K]

/-- Where the tensor vanishes the quadrics make the first moment square zero. -/
theorem Triple.Relations.moment_zero_mul_self {x : Triple K} (hx : x.Relations)
    (hQ : ∀ i j k, x.tensor i j k = 0) : x.moment 0 * x.moment 0 = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  set M := x.moment 0 with hM
  set p := (M * M).trace with hp
  have hsq : M * M = (p / 6) • 1 := Matrix.ext fun i i' ↦ by
    have h : ∑ k, (2 * ∑ j, x.tensor i j k * x.cotensor i' j k) = 0 := by simp [hQ]
    simp only [hx.sum_tensor_mul_cotensor] at h
    simp only [true_and, if_true, ← hM, ← hp, Fin.sum_univ_three] at h
    have h2 : x.moment 2 0 0 + x.moment 2 1 1 + x.moment 2 2 2 = 0 :=
      (Matrix.trace_fin_three _).symm.trans (hx.trace_moment 2)
    have h3 : (x.moment 2 * x.moment 2) 0 0 + (x.moment 2 * x.moment 2) 1 1 +
        (x.moment 2 * x.moment 2) 2 2 = p :=
      (Matrix.trace_fin_three _).symm.trans (hx.trace_sq_moment 2)
    rw [Matrix.smul_apply, one_apply, smul_eq_mul]
    split_ifs at h ⊢
    · linear_combination (-1 / 6 : K) * h - M i i' / 3 * h2 - (1 / 3 : K) * h3
    · linear_combination (-1 / 6 : K) * h - M i i' / 3 * h2
  have hc : M * (M * M) = (p / 6) • M := by rw [hsq, Matrix.mul_smul, Matrix.mul_one]
  rw [cube_eq_of_trace_eq_zero M (hx.trace_moment 0), ← hp] at hc
  have hd : M.det = 0 := by
    have h := congrArg Matrix.trace hc
    simp [Matrix.trace_add, Matrix.trace_smul, hx.trace_moment, hM] at h
    exact h
  rw [hd, zero_smul, add_zero, Algebra.smul_def (2⁻¹ : ℂ) p, map_inv₀, map_ofNat, ← sub_eq_zero,
    ← sub_smul, smul_eq_zero] at hc
  rcases hc with hc | hc
  · rw [hsq, show p = 0 by linear_combination 3 * hc]
    simp
  · rw [hc, mul_zero]

variable {P : PoissonAlgebra ℂ PantsFunctions} {φ : PantsFunctions →ₐ[ℂ] K}
  {δ : PantsFunctions →ₗ[ℂ] K}
  (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))

include hP

/-- Where tensor and cotensor vanish and the moments are square zero, the moments generate all
tangent vectors that kill the functions vanishing at the point. -/
theorem mem_span_of_moment (hδ : IsTangentAt φ δ) (hker : ∀ a, φ a = 0 → δ a = 0)
    (hQ : ∀ u, φ (coord (.tensor u)) = 0) (hQ' : ∀ u, φ (coord (.cotensor u)) = 0)
    (hsq : ∀ l, (Matrix.of fun i j ↦ φ (coord (.moment l i j))) *
      (Matrix.of fun i j ↦ φ (coord (.moment l i j))) = 0) :
    δ ∈ Submodule.span K (Set.range fun a ↦ φ.toLinearMap ∘ₗ P.bracket a) := by
  let M : Fin 3 → Matrix (Fin 3) (Fin 3) K := fun l ↦
    Matrix.of fun i j ↦ φ (coord (.moment l i j))
  let D : Fin 3 → Matrix (Fin 3) (Fin 3) K := fun l ↦
    Matrix.of fun i j ↦ δ (coord (.moment l i j))
  have hη : ∀ l, ∃ η, D l = M l * η - η * M l := fun l ↦ by
    rcases eq_or_ne (M l) 0 with h0 | h0
    · exact ⟨0, by
        rw [mul_zero, zero_mul, sub_zero]
        exact Matrix.ext fun i j ↦ hker _ (congrFun (congrFun h0 i) j)⟩
    · refine exists_commutator_of_mul_self_eq_zero (hsq l) h0 (Matrix.ext fun i j ↦ ?_) ?_
      · have h : δ (∑ k, coord (.moment l i k) * coord (.moment l k j)) = 0 :=
          hker _ (by
            simpa [map_sum, Matrix.mul_apply] using congrFun (congrFun (hsq l) i) j)
        simpa [map_sum, hδ _ _, Finset.sum_add_distrib, Matrix.mul_apply, M, D, add_comm] using h
      · have h : δ (∑ k, coord (.moment l k k)) = 0 := hker _ (by
          simpa [map_sum, Matrix.trace, M] using
            (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, (pow_two _).trans (hsq l)⟩).eq_zero)
        simpa [map_sum, Matrix.trace, D] using h
  choose η hη using hη
  let w : PantsFunctions →ₗ[ℂ] K := ∑ l, ∑ a, ∑ b,
    η l b a • (φ.toLinearMap ∘ₗ P.bracket (coord (.moment l a b)))
  have hw : w ∈ Submodule.span K (Set.range fun a ↦ φ.toLinearMap ∘ₗ P.bracket a) :=
    Submodule.sum_mem _ fun l _ ↦ Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [hδ.eq_of_adjoin (isTangentAt_of_mem_span hw) adjoin_range_coord ?_]
  · exact hw
  rintro _ ⟨x, rfl⟩
  have hψ : ∀ y, φ (Ideal.Quotient.mk pantsIdeal (X y)) = φ (coord y) := fun y ↦ rfl
  have hmk : ∀ (r : ℂ) q, φ (Ideal.Quotient.mk pantsIdeal (r • q)) =
      r • φ (Ideal.Quotient.mk pantsIdeal q) := fun r q ↦
    (congrArg φ (map_smul (Ideal.Quotient.mkₐ ℂ pantsIdeal) r q)).trans (map_smul φ r _)
  simp only [w, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, hP, smul_eq_mul]
  cases x with
  | moment l u v =>
    rw [show δ (coord (.moment l u v)) = (M l * η l - η l * M l) u v from
      congrFun (congrFun (hη l) u) v]
    simp [bracketTable, apply_ite (Ideal.Quotient.mk pantsIdeal), apply_ite φ, hψ, mul_sub,
      Finset.sum_sub_distrib, Matrix.mul_apply, M, mul_comm]
  | tensor u =>
    rw [hker _ (hQ u)]
    simp [bracketTable, apply_ite (Ideal.Quotient.mk pantsIdeal), apply_ite φ, hψ, hmk, hQ]
  | cotensor u =>
    rw [hker _ (hQ' u)]
    simp [bracketTable, apply_ite (Ideal.Quotient.mk pantsIdeal), apply_ite φ, hψ, hmk, hQ']

/-- Where `t` is not zero every tangent vector is Hamiltonian, as the coordinates of the cell and
the inverse of `t` generate. -/
theorem mem_span_of_cell (hδ : IsTangentAt φ δ) (ht : φ (coord (cellVar .t)) ≠ 0)
    (hgen : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (Φ : PantsFunctions →ₐ[ℂ] B) (r : B),
      r * Φ (coord (cellVar .t)) = 1 → ∀ x, Φ (coord x) ∈
        Algebra.adjoin ℂ (insert r (Set.range fun i ↦ Φ (coord (cellVar i))))) :
    δ ∈ Submodule.span K (Set.range fun a ↦ φ.toLinearMap ∘ₗ P.bracket a) := by
  let ψ : VarPolynomial →ₐ[ℂ] K := φ.comp (Ideal.Quotient.mkₐ ℂ pantsIdeal)
  let Gr : Matrix CellVar CellVar K :=
    Matrix.of fun k i ↦ ψ (bracketTable (cellVar k) (cellVar i))
  have hGr : IsUnit Gr := by
    refine mulVec_injective_iff_isUnit.1 fun c c' h ↦ sub_eq_zero.1
      (eq_zero_of_sum_mul_bracketTable ψ ht.isUnit fun k ↦ ?_)
    have h' := congrFun h k
    simp only [Gr, mulVec, dotProduct, Matrix.of_apply] at h'
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    simpa [mul_comm] using h'
  obtain ⟨c, hc⟩ := vecMul_surjective_iff_isUnit.2 hGr fun i ↦ δ (coord (cellVar i))
  let w : PantsFunctions →ₗ[ℂ] K :=
    ∑ k, c k • (φ.toLinearMap ∘ₗ P.bracket (coord (cellVar k)))
  have hw : w ∈ Submodule.span K (Set.range fun a ↦ φ.toLinearMap ∘ₗ P.bracket a) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hwδ := isTangentAt_of_mem_span hw
  have hcell : ∀ i, (δ - w) (coord (cellVar i)) = 0 := fun i ↦ by
    rw [LinearMap.sub_apply, sub_eq_zero, ← congrFun hc i]
    simp [w, hP, vecMul, dotProduct, Gr, ψ, Ideal.Quotient.mkₐ_eq_mk]
  let Φ : PantsFunctions →ₐ[ℂ] TrivSqZeroExt K K :=
    AlgHom.ofLinearMap
      { toFun := fun a ↦ inl (φ a) + inr ((δ - w) a)
        map_add' := fun a b ↦ by simp only [map_add, inl_add, inr_add]; abel
        map_smul' := fun r a ↦ by ext <;> simp [smul_sub] }
      (by
        have h := hδ 1 1
        have h' := hwδ 1 1
        rw [mul_one, map_one φ, one_mul, mul_one, right_eq_add] at h h'
        ext <;> simp [h, h'])
      fun a b ↦ by
        ext <;> simp [hδ a b, hwδ a b]
        ring
  have hΦ : ∀ a, Φ a = inl (φ a) + inr ((δ - w) a) := fun a ↦ rfl
  have hr : inl (φ (coord (cellVar .t)))⁻¹ * Φ (coord (cellVar .t)) = 1 := by
    rw [hΦ, hcell, inr_zero, add_zero, ← inl_mul, inv_mul_cancel₀ ht, inl_one]
  have hle : Algebra.adjoin ℂ (insert (inl (φ (coord (cellVar .t)))⁻¹)
      (Set.range fun i ↦ Φ (coord (cellVar i)))) ≤ (inlAlgHom ℂ K K).range := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨φ (coord (cellVar i)), by
        show inl (φ (coord (cellVar i))) = Φ (coord (cellVar i))
        rw [hΦ, hcell, inr_zero, add_zero]⟩
  rw [hδ.eq_of_adjoin hwδ adjoin_range_coord ?_]
  · exact hw
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hle (hgen _ Φ _ hr x)
  have hzero := congrArg TrivSqZeroExt.snd hy
  rw [hΦ] at hzero
  simpa [sub_eq_zero] using hzero.symm

omit hP

/-- The substitution induced on the functions on the trinion. -/
def pantsSubst (f : VarPolynomial →ₐ[ℂ] VarPolynomial) (hf : ∀ p ∈ pantsIdeal, f p ∈ pantsIdeal) :
    PantsFunctions →ₐ[ℂ] PantsFunctions :=
  Ideal.Quotient.liftₐ pantsIdeal ((Ideal.Quotient.mkₐ ℂ pantsIdeal).comp f) fun p hp ↦
    Ideal.Quotient.eq_zero_iff_mem.2 (hf p hp)

/-- A substitution that respects the table respects the bracket. -/
theorem map_bracket_pantsSubst
    (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))
    {f : VarPolynomial →ₐ[ℂ] VarPolynomial} (hf : ∀ p ∈ pantsIdeal, f p ∈ pantsIdeal)
    (h : ∀ x y, P.bracket (Ideal.Quotient.mk pantsIdeal (f (X x)))
        (Ideal.Quotient.mk pantsIdeal (f (X y))) =
      Ideal.Quotient.mk pantsIdeal (f (bracketTable x y))) (a b : PantsFunctions) :
    pantsSubst f hf (P.bracket a b) = P.bracket (pantsSubst f hf a) (pantsSubst f hf b) := by
  refine map_bracket_of_adjoin_eq_top P P _ adjoin_range_coord ?_ a b
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  rw [hP]
  exact (h x y).symm

/-- An index shift moves a point with a non-zero entry of the tensor to the cell. -/
theorem mem_span_of_tensor
    (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y))
    (hδ : IsTangentAt φ δ) {u : Fin 3 → Fin 3} (hu : φ (coord (.tensor u)) ≠ 0) :
    δ ∈ Submodule.span K (Set.range fun a ↦ φ.toLinearMap ∘ₗ P.bracket a) := by
  let σ : (Fin 3 → Fin 3) → PantsFunctions →ₐ[ℂ] PantsFunctions := fun k ↦
    pantsSubst (rename (shiftVar k)) fun _ ↦ rename_shiftVar_mem_pantsIdeal k
  have hσ : ∀ k x, σ k (coord x) = coord (shiftVar k x) := fun k x ↦
    congrArg (Ideal.Quotient.mk pantsIdeal) (rename_X _ x)
  have hinv : ∀ a, σ u (σ (-u) a) = a := fun a ↦ DFunLike.congr_fun
    (AlgHom.ext_of_adjoin_eq_top adjoin_range_coord (φ₁ := (σ u).comp (σ (-u)))
      (φ₂ := AlgHom.id ℂ _) (by
        rintro _ ⟨x, rfl⟩
        cases x <;> simp [hσ, shiftVar])) a
  refine mem_span_of_comp (σ u) (fun a ↦ ⟨_, hinv a⟩)
    (map_bracket_pantsSubst hP _ fun x y ↦ ?_)
    (mem_span_of_cell hP (fun a b ↦ by simpa using hδ (σ u a) (σ u b)) ?_
      fun _ _ _ Φ _ hr ↦ mem_adjoin_cell Φ hr)
  · rw [rename_X, rename_X, rename_shiftVar_bracketTable]
    exact hP _ _
  · simpa [hσ, cellVar, shiftVar] using hu

/-- **The trinion is holonomic** for every bracket with the table as its values on coordinates. -/
theorem isHolonomic_of_bracket_coord
    (hP : ∀ x y, P.bracket (coord x) (coord y) = Ideal.Quotient.mk pantsIdeal (bracketTable x y)) :
    IsHolonomic P := by
  intro K _ _ _ φ δ hδ hker
  by_cases hQ : ∀ u, φ (coord (.tensor u)) = 0
  swap
  · obtain ⟨u, hu⟩ := not_forall.1 hQ
    exact mem_span_of_tensor hP hδ hu
  by_cases hQ' : ∀ u, φ (coord (.cotensor u)) = 0
  swap
  · obtain ⟨u, hu⟩ := not_forall.1 hQ'
    let σ : PantsFunctions →ₐ[ℂ] PantsFunctions :=
      pantsSubst dualHom fun _ ↦ dualHom_mem_pantsIdeal
    have hσ : ∀ x, σ (coord x) = -coord (dualVar x) := fun x ↦
      (congrArg (Ideal.Quotient.mk pantsIdeal) (dualHom_X x)).trans (map_neg _ _)
    have hinv : ∀ a, σ (σ a) = a := fun a ↦ DFunLike.congr_fun
      (AlgHom.ext_of_adjoin_eq_top adjoin_range_coord (φ₁ := σ.comp σ) (φ₂ := AlgHom.id ℂ _) (by
        rintro _ ⟨x, rfl⟩
        cases x <;> simp [hσ, dualVar])) a
    refine mem_span_of_comp σ (fun a ↦ ⟨_, hinv a⟩) (map_bracket_pantsSubst hP _ fun x y ↦ ?_)
      (mem_span_of_tensor hP (u := u) (fun a b ↦ by simpa using hδ (σ a) (σ b)) ?_)
    · rw [dualHom_X, dualHom_X, dualHom_bracketTable, map_neg, map_neg]
      simpa [coord] using hP (dualVar x) (dualVar y)
    · simpa [hσ, dualVar] using hu
  refine mem_span_of_moment hP hδ hker hQ hQ' fun l ↦ ?_
  obtain ⟨h, h', h''⟩ := relations_ofCoord φ
  have h0 := h.moment_zero_mul_self fun i j k ↦ hQ _
  have h1 := h'.moment_zero_mul_self fun i j k ↦ hQ _
  have h2 := h''.moment_zero_mul_self fun i j k ↦ hQ _
  fin_cases l
  · exact h0
  · exact h1
  · exact h2

end SlThree

end GarsideBaxter.MooreTachikawa
