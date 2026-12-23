/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Algebra.IdempotentTrace
import Canon.Lemmas.KTheory.Banach.Idempotents
import Canon.Lemmas.KTheory.FiniteGroup
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.IndicatorClasses

/-!
# Twisted classes of finite spaces

Complex idempotent matrices of the same trace are equivalent.  So without symmetry a twisted class
of a finite space, for a twisting by the Hilbert space `ℂ`, is given by its ranks, and it is a sum
of multiples of the classes of the points.

## Main definitions

* `KTheory.CompactOperatorBundle.pointClass`: the class of a point.

## Main results

* `KTheory.equivariantK0.eq_zero_of_rankHom`: classes over a product of copies of `ℂ`.
* `KTheory.CompactOperatorBundle.eq_zero_of_rankAt`: classes over a finite space.
* `KTheory.CompactOperatorBundle.eq_sum_pointClass`: they are sums of classes of points.
-/

noncomputable section

open Matrix

namespace KTheory

/-- The matrix of a map of the images of two matrices. -/
def imageMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (e : LinearMap.range (toLin' A) →ₗ[ℂ] LinearMap.range (toLin' B)) : Matrix (Fin n) (Fin m) ℂ :=
  LinearMap.toMatrix' ((Submodule.subtype _).comp (e.comp (toLin' A).rangeRestrict))

/-- Those of an isomorphism and its inverse have the first matrix as product. -/
theorem imageMatrix_mul_imageMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hB : IsIdempotentElem B)
    (e : LinearMap.range (toLin' A) ≃ₗ[ℂ] LinearMap.range (toLin' B)) :
    imageMatrix B A e.symm * imageMatrix A B e = A := by
  rw [imageMatrix, imageMatrix, ← LinearMap.toMatrix'_comp]
  refine (congrArg LinearMap.toMatrix' (LinearMap.ext fun x => ?_)).trans
    (LinearMap.toMatrix'_toLin' A)
  obtain ⟨y, hy⟩ := (e ((toLin' A).rangeRestrict x)).2
  have h : (toLin' B).rangeRestrict (e ((toLin' A).rangeRestrict x) : _) =
      e ((toLin' A).rangeRestrict x) := Subtype.ext <| by
    change toLin' B _ = _
    rw [← hy, ← LinearMap.comp_apply, ← toLin'_mul, hB.eq]
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe, h,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Complex idempotent matrices of the same trace are equivalent. -/
theorem exists_mul_eq_of_trace_eq {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    {B : Matrix (Fin n) (Fin n) ℂ} (hA : IsIdempotentElem A) (hB : IsIdempotentElem B)
    (h : A.trace = B.trace) : ∃ (u : Matrix (Fin n) (Fin m) ℂ) (v : Matrix (Fin m) (Fin n) ℂ),
      v * u = A ∧ u * v = B := by
  rw [trace_eq_rank_of_isIdempotentElem hA, trace_eq_rank_of_isIdempotentElem hB, Nat.cast_inj] at h
  have e := LinearEquiv.ofFinrankEq (R := ℂ) (LinearMap.range (toLin' A))
    (LinearMap.range (toLin' B)) h
  exact ⟨_, _, imageMatrix_mul_imageMatrix hB e, imageMatrix_mul_imageMatrix hA e.symm⟩

/-- **Over a finite product of copies of `ℂ` a class without symmetry is given by its ranks.** -/
theorem equivariantK0.eq_zero_of_rankHom {K R ι : Type*} [Group K] [TopologicalSpace K]
    [Subsingleton K] [Semiring R] [Algebra ℂ R] {α : K →* (R →ₐ[ℂ] R)} (χ : ι → (R →ₐ[ℂ] ℂ))
    (hχ : Function.Bijective fun r i => χ i r) {z : equivariantK0 α}
    (hz : ∀ i, equivariantK0.rankHom (χ i) z = 0) : z = 0 := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of z
  have hP : ∀ (C : EquivariantIdempotent α) i, IsIdempotentElem (C.matrix.map (χ i)) :=
    fun C i => C.isIdempotentElem.map (χ i).mapMatrix
  have htr : ∀ (C : EquivariantIdempotent α) i, χ i C.matrix.trace = (C.matrix.map (χ i)).trace :=
    fun C i => by simp [Matrix.trace]
  have h : ∀ i, ∃ (u : Matrix (Fin Q.rank) (Fin P.rank) ℂ) (v : Matrix (Fin P.rank) (Fin Q.rank) ℂ),
      v * u = P.matrix.map (χ i) ∧ u * v = Q.matrix.map (χ i) := fun i => by
    refine exists_mul_eq_of_trace_eq (hP P i) (hP Q i) ?_
    have h₁ := hz i
    rwa [map_sub, rankHom_of, rankHom_of, sub_eq_zero, htr, htr] at h₁
  choose u v huv hvu using h
  choose w hw using hχ.surjective
  have hw' : ∀ f i, χ i (w f) = f i := fun f i => congrFun (hw f) i
  have hext : ∀ r s : R, (∀ i, χ i r = χ i s) → r = s := fun r s h => hχ.injective (funext h)
  refine sub_eq_zero.2 (of_eq_of_equivalent ⟨Matrix.of fun a b => w fun i => u i a b,
    Matrix.of fun a b => w fun i => v i a b, ?_, ?_, fun g => ?_, fun g => ?_⟩)
  · refine Matrix.ext fun a b => hext _ _ fun i => ?_
    rw [← Matrix.map_apply (f := χ i) (M := P.matrix), ← huv]
    simp [Matrix.mul_apply, hw']
  · refine Matrix.ext fun a b => hext _ _ fun i => ?_
    rw [← Matrix.map_apply (f := χ i) (M := Q.matrix), ← hvu]
    simp [Matrix.mul_apply, hw']
  · rw [Subsingleton.elim g 1]
    ext a b
    simp
  · rw [Subsingleton.elim g 1]
    ext a b
    simp

namespace CompactOperatorBundle

open QuantisationTheory.SurfaceCorrespondence

/-- The ranks of a class are integers. -/
theorem exists_int_rankAt {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
    (σ : CompactOperatorBundle G X ℂ P) (x : equivariantK0 σ.action) (p : P) :
    ∃ n : ℤ, σ.rankAt p x = n := by
  obtain ⟨A, B, rfl⟩ := exists_eq_of_sub_of x
  have h : ∀ C : EquivariantIdempotent σ.action,
      σ.rankAt p (equivariantK0.of C) = (C.matrix.map (σ.valueAt p)).rank := fun C => by
    have hC : IsIdempotentElem (C.matrix.map (σ.valueAt p)) :=
      C.isIdempotentElem.map (σ.valueAt p).mapMatrix
    rw [rankAt_of, ← trace_eq_rank_of_isIdempotentElem hC]
    simp [Matrix.trace]
  exact ⟨(A.matrix.map (σ.valueAt p)).rank - (B.matrix.map (σ.valueAt p)).rank,
    by rw [map_sub, h, h]; push_cast; rfl⟩

variable {K X P : Type*} [Group K] [TopologicalSpace K] [Subsingleton K] [TopologicalSpace X]
  [Finite X] [DiscreteTopology X] [MulAction K X] [ContinuousSMul K X] [TopologicalSpace P]
  [MulAction K P] (σ : CompactOperatorBundle K X ℂ P)

/-- The class of a point of a finite space. -/
def pointClass (i : X) : equivariantK0 σ.action :=
  indicatorClass σ {i} (isClopen_discrete _) fun g x => by rw [Subsingleton.elim g 1, one_smul]

/-- It has rank zero. -/
theorem augmentation_pointClass (i : X) : σ.augmentation (σ.pointClass i) = 0 :=
  FurtherNotions.TwistedPairing.augmentation_idempotentOfSection _ _ _ _

/-- Its rank is one at the point and zero elsewhere. -/
theorem rankAt_pointClass [DecidableEq X] (i : X) (p : P) :
    σ.rankAt p (σ.pointClass i) = if σ.proj p = i then 1 else 0 :=
  (rankAt_indicatorClass σ p).trans (Set.indicator_apply _ _ _)

omit [Subsingleton K] in
/-- A section over a finite space with a unit adjoined may have any values. -/
theorem exists_valueAt_eq (c : ℂ) (f : X → ℂ) : ∃ r : Unitization ℂ σ.sectionAlgebra,
    r.fst = c ∧ ∀ p, σ.valueAt p r = f (σ.proj p) := by
  classical
  have := Fintype.ofFinite X
  refine ⟨Unitization.inl c + ∑ i, (f i - c) •
    (indicatorSection σ {i} (isClopen_discrete _) : Unitization ℂ σ.sectionAlgebra), ?_, fun p => ?_⟩
  · have h : ∀ r : Unitization ℂ σ.sectionAlgebra, r.fst = Unitization.fstHom ℂ _ r := fun _ => rfl
    rw [h, map_add, map_sum]
    simp
  · rw [map_add, map_sum, Finset.sum_eq_single (σ.proj p)]
    · simp [valueAt_apply, indicatorSection]
    · intro i _ hi
      simp [valueAt_apply, indicatorSection, hi.symm]
    · simp

/-- **Over a finite space a twisted class without symmetry is given by its ranks.** -/
theorem eq_zero_of_rankAt {x : equivariantK0 σ.action} (hx : σ.augmentation x = 0)
    (h : ∀ p, σ.rankAt p x = 0) : x = 0 := by
  let s := Function.surjInv σ.surjective_proj
  have hs : ∀ p, σ.proj (s (σ.proj p)) = σ.proj p := fun p => Function.surjInv_eq _ _
  let χ : Option X → (Unitization ℂ σ.sectionAlgebra →ₐ[ℂ] ℂ)
    | none => Unitization.fstHom ℂ _
    | some x => σ.valueAt (s x)
  refine equivariantK0.eq_zero_of_rankHom χ ⟨fun r r' hr => ?_, fun f => ?_⟩ ?_
  · have h₀ : r.fst = r'.fst := congrFun hr none
    refine Unitization.ext h₀ (Subtype.ext (funext fun p => ContinuousLinearMap.ext_ring ?_))
    have h₁ : σ.valueAt _ r = σ.valueAt _ r' := congrFun hr (some (σ.proj p))
    rwa [valueAt_apply, valueAt_apply, h₀, add_right_inj, σ.apply_eq_of_proj_eq r.snd (hs p),
      σ.apply_eq_of_proj_eq r'.snd (hs p)] at h₁
  · obtain ⟨r, hr, hr'⟩ := σ.exists_valueAt_eq (f none) fun i => f (some i)
    refine ⟨r, funext fun i => ?_⟩
    cases i with
    | none => exact hr
    | some i => exact (hr' _).trans (congrArg (fun j => f (some j)) (Function.surjInv_eq _ _))
  · rintro (_ | i)
    · exact rankHom_fst_eq_zero σ hx
    · exact h (s i)

/-- **A twisted class of a finite space is a sum of multiples of the classes of the points.** -/
theorem eq_sum_pointClass [Fintype X] {x : equivariantK0 σ.action} (hx : σ.augmentation x = 0)
    {n : X → ℤ} (hn : ∀ p, σ.rankAt p x = n (σ.proj p)) : x = ∑ i, n i • σ.pointClass i := by
  classical
  refine sub_eq_zero.1 (σ.eq_zero_of_rankAt ?_ fun p => ?_)
  · simp [hx, augmentation_pointClass]
  · simp [hn, rankAt_pointClass]

end CompactOperatorBundle

end KTheory
