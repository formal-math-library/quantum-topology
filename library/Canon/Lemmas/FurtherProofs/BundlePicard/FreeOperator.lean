/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.WordLevel
import Canon.Lemmas.FurtherProofs.BundlePicard.FreeLetters

/-!
# Free words on the vacuum module

The free words in the letters of a group act on its vacuum module through the exponentials of their
root loops.

## Main definition and results

* `HopfAlgebra.CellDatum.VacuumModule.freeOperator`: the operator of a free word.
* `HopfAlgebra.CellDatum.VacuumModule.exists_freeOperator_vacuum`: words without pole.
* `HopfAlgebra.CellDatum.VacuumModule.apply_freeOperator_map`: polynomials in `t⁻¹`.
* `HopfAlgebra.CellDatum.VacuumModule.exists_freeOperator_eq`: approximation of words.
-/

noncomputable section

open HopfAlgebra TensorProduct Polynomial LieAlgebra.AffineLaurent Module.End
open AlgebraicGeometry (ArcGroup LoopGroup)
open LaurentSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.CellDatum.VacuumModule

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℕ}
  (N : D.VacuumModule hκ hκs ℓ)

section

variable [Algebra.FiniteType ℂ H] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]

/-- A word whose product has no pole multiplies the vacuum by a number. -/
theorem exists_wordApply_vacuum {A : Type} [CommRing A] [Algebra ℂ A] {ε : A →+* LaurentSeries ℂ}
    (hε : ∀ c : ℂ, ε (algebraMap ℂ A c) = HahnSeries.C c) {w : List (ι × A)}
    (h : ∀ a, ε ((D.word w).toAlgHom a) ∈ degreeGE 0) :
    ∃ c : ℂˣ, D.wordApply N.ρ (w.map (Prod.map id ε)) N.v₀ = c • N.v₀ := by
  let e : A →ₐ[ℂ] LaurentSeries ℂ := { ε with commutes' := hε }
  set j := HahnSeries.ofPowerSeriesAlg ℤ ℂ (A := ℂ)
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
  let ψ : H →ₐ[ℂ] PowerSeries ℂ := (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp
    ((e.comp (D.word w).toAlgHom).codRestrict j.range fun a => mem_degreeGE_zero_iff.1 (h a))
  have hψ : pointsMap ℂ H j (Points.ofAlgHom ℂ H ψ) = pointsMap ℂ H e (D.word w) :=
    Points.toAlgHom_injective (AlgHom.ext fun a =>
      congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply _))
  have hline (u : N.V) (hu : ∀ (n : ℕ) (x : PointDerivation ℂ H), modeMap N.ρ n x u = 0) :
      u ∈ Submodule.span ℂ {N.v₀} := N.mem_span u fun f hf x => by
    obtain ⟨M, hM⟩ := N.isSmooth u
    rw [loop_apply_eq_sum N.ρ (fun d hd => hM d x hd) (lo := 0) (hi := M) hf (by omega)]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Icc.1 hk).1
    rw [hu, smul_zero]
  obtain ⟨c, hc⟩ := D.exists_unit_wordVector N.isSmooth N.isVacuumModule hline
    (w := w.map (Prod.map id ε)) (w' := [])
    ((D.map_word e w).symm.trans (hψ.symm.trans (one_mul _).symm))
  rw [wordVector_eq_tmul, wordVector_eq_tmul, ← tmul_smul] at hc
  exact ⟨c, (TensorProduct.lid ℂ _).symm.injective hc⟩

end

/-- Root loops act locally nilpotently. -/
theorem exists_pow_rootLoop (i : ι) (f : LaurentSeries ℂ) (v : N.V) :
    ∃ k, (N.ρ.toLieHom (loop hκ hκs (f ⊗ₜ D.rootVector i)) ^ k) v = 0 :=
  D.exists_pow_rootLoop_eq_zero N.isSmooth N.isVacuumModule.exists_pow_apply_eq_zero i f v

variable {A : Type}

section

variable [AddCommGroup A] (f : A →+ LaurentSeries ℂ)

/-- The operator of a free word. -/
def freeOperator : FreeGroup (ι × A) →* (N.V ≃ₗ[ℂ] N.V) :=
  FreeGroup.lift fun p => locExpEquiv _ (N.exists_pow_rootLoop p.1 (f p.2))

/-- The operator of a letter. -/
theorem freeOperator_of (i : ι) (a : A) (v : N.V) : N.freeOperator f (.of (i, a)) v =
    LieAlgebra.expSum (N.ρ.toLieHom (loop hκ hκs (f a ⊗ₜ D.rootVector i))) v := by
  rw [freeOperator, FreeGroup.lift_apply_of]
  rfl

/-- The operator of a word. -/
theorem freeOperator_map_of (w : List (ι × A)) (v : N.V) :
    N.freeOperator f (w.map FreeGroup.of).prod v = D.wordApply N.ρ (w.map (Prod.map id f)) v := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.map_cons, List.prod_cons, map_mul, LinearEquiv.mul_apply, ih, freeOperator_of]
    rfl

/-- The operator of the inverse of a letter. -/
theorem freeOperator_of_neg (i : ι) (a : A) :
    N.freeOperator f (.of (i, -a)) = (N.freeOperator f (.of (i, a)))⁻¹ := by
  have h1 : N.ρ.toLieHom (loop hκ hκs (f (-a) ⊗ₜ D.rootVector i)) =
      -N.ρ.toLieHom (loop hκ hκs (f a ⊗ₜ D.rootVector i)) := by
    rw [map_neg, neg_tmul, ← map_neg]
    exact congrArg N.ρ.toLieHom (map_neg (loop hκ hκs) (f a ⊗ₜ D.rootVector i))
  refine LinearEquiv.ext fun v => ?_
  rw [freeOperator_of, h1, freeOperator, FreeGroup.lift_apply_of]
  rfl

/-- The operator of the letters of a free word. -/
theorem freeOperator_freeWord (x : FreeGroup (ι × A)) (v : N.V) :
    N.freeOperator f x v = D.wordApply N.ρ ((freeWord x).map (Prod.map id f)) v := by
  rw [← freeOperator_map_of, map_freeWord (N.freeOperator_of_neg f)]

/-- Near series have the same exponential at a vector. -/
theorem exists_expSum_eq (i : ι) (r : LaurentSeries ℂ) (v : N.V) :
    ∃ n : ℤ, ∀ s, s - r ∈ degreeGE n →
      LieAlgebra.expSum (N.ρ.toLieHom (loop hκ hκs (s ⊗ₜ D.rootVector i))) v =
        LieAlgebra.expSum (N.ρ.toLieHom (loop hκ hκs (r ⊗ₜ D.rootVector i))) v := by
  set T := N.ρ.toLieHom (loop hκ hκs (r ⊗ₜ D.rootVector i))
  obtain ⟨k, hk⟩ := N.exists_pow_rootLoop i r v
  choose n hn using fun j : Fin k => N.isSmooth ((T ^ (j : ℕ)) v)
  obtain ⟨M, hM⟩ := Finite.exists_le n
  refine ⟨M, fun s hs => finsum_congr fun j => congrArg _ ?_⟩
  have key (j : ℕ) :
      N.ρ.toLieHom (loop hκ hκs ((s - r) ⊗ₜ D.rootVector i)) ((T ^ j) v) = 0 := by
    rcases lt_or_ge j k with hj | hj
    · exact hn ⟨j, hj⟩ _ _ fun m hm => hs m (hm.trans_le (hM _))
    · rw [pow_map_zero_of_le hj hk, map_zero]
  induction j with
  | zero => rfl
  | succ j ih =>
    have h := key j
    rw [sub_tmul, map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    exact h

end

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

variable [CommRing A] [Algebra ℂ A] {e : A →ₐ[ℂ] LaurentSeries ℂ}

/-- **Words without pole act on finitely many vectors as words in letters of a dense ring.** -/
theorem exists_freeOperator_eq (he : ∀ (f : LaurentSeries ℂ) (n : ℤ), ∃ a, e a - f ∈ degreeGE n)
    {w : List (ι × LaurentSeries ℂ)} (hw : ∀ q ∈ w, q.2 ∈ degreeGE 0) {J : Type*} [Finite J]
    (u : J → N.V) : ∃ x ∈ Subgroup.closure
      {x : FreeGroup (ι × A) | ∃ i a, e a ∈ degreeGE 0 ∧ .of (i, a) = x},
      ∀ j, N.freeOperator (e : A →+ LaurentSeries ℂ) x (u j) = D.wordApply N.ρ w (u j) := by
  induction w with
  | nil => exact ⟨1, one_mem _, fun j => by rw [map_one]; rfl⟩
  | cons p w ih =>
    obtain ⟨x, hx, hxu⟩ := ih fun q hq => hw q (List.mem_cons_of_mem _ hq)
    choose n hn using fun j => N.exists_expSum_eq p.1 p.2 (D.wordApply N.ρ w (u j))
    obtain ⟨M, hM⟩ := Finite.exists_le n
    obtain ⟨a, ha⟩ := he p.2 (max 0 M)
    refine ⟨.of (p.1, a) * x, mul_mem (Subgroup.subset_closure ⟨p.1, a, ?_, rfl⟩) hx, fun j => ?_⟩
    · have h1 := add_mem (hw p List.mem_cons_self) (degreeGE_anti (le_max_left 0 M) ha)
      rwa [add_sub_cancel] at h1
    · rw [map_mul, LinearEquiv.mul_apply, hxu, freeOperator_of]
      exact hn j _ fun m hm => ha m (hm.trans_le ((hM j).trans (le_max_right _ _)))

/-- **A linear form that kills the loops in `t⁻¹`** does not see words in them. -/
theorem apply_freeOperator_map {χ : Module.Dual ℂ N.V}
    (hχ : ∀ (n : ℕ) (x : PointDerivation ℂ H) (v : N.V),
      χ (N.ρ.toLieHom (loop hκ hκs (HahnSeries.single (-n : ℤ) 1 ⊗ₜ x)) v) = 0)
    {p : A} (hp : e p = HahnSeries.single (-1) 1) (q : FreeGroup (ι × ℂ[X])) (v : N.V) :
    χ (N.freeOperator (e : A →+ LaurentSeries ℂ) (FreeGroup.map (Prod.map id (aeval p)) q) v) =
      χ v := by
  have h1 (b : ℂ[X]) (x : PointDerivation ℂ H) (v : N.V) :
      χ (N.ρ.toLieHom (loop hκ hκs (e (aeval p b) ⊗ₜ x)) v) = 0 := by
    induction b using Polynomial.induction_on' with
    | add b c hb hc => simp only [map_add, add_tmul, LinearMap.add_apply, hb, hc, add_zero]
    | monomial m a =>
      have h2 : e (aeval p (monomial m a)) = a • HahnSeries.single (-m : ℤ) 1 := by
        rw [← aeval_algHom_apply, hp, aeval_monomial, HahnSeries.single_pow, one_pow,
          LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, nsmul_eq_mul, mul_neg_one]
      rw [h2, ← smul_tmul', map_smul, map_smul, LinearMap.smul_apply, map_smul, hχ, smul_zero]
  induction q using FreeGroup.induction_on generalizing v with
  | C1 => rfl
  | of b =>
    obtain ⟨i, b⟩ := b
    obtain ⟨k, hk⟩ := N.exists_pow_rootLoop i (e (aeval p b)) v
    have h2 := N.freeOperator_of (e : A →+ LaurentSeries ℂ) i (aeval p b) v
    refine (congrArg χ h2).trans ?_
    refine (congrArg χ (LieAlgebra.expSum_eq_sum (pow_map_zero_of_le k.le_succ hk))).trans ?_
    rw [Finset.sum_range_succ', map_add, map_sum, Finset.sum_eq_zero fun n _ => ?_]
    · simp
    · rw [pow_succ', Module.End.mul_apply, map_smul, h1, smul_zero]
  | inv_of p ih => rw [← ih, ← LinearEquiv.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel]; rfl
  | mul x y hx hy => rw [map_mul, map_mul, LinearEquiv.mul_apply, hx, hy]

variable [Algebra.FiniteType ℂ H] [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)]

/-- **Words without pole multiply the vacuum by a number.** -/
theorem exists_freeOperator_vacuum {x : FreeGroup (ι × A)} (hx : x ∈ D.freeRegular e) :
    ∃ c : ℂˣ, N.freeOperator (e : A →+ LaurentSeries ℂ) x N.v₀ = c • N.v₀ := by
  rw [freeOperator_freeWord]
  refine N.exists_wordApply_vacuum (ε := (e : A →+* LaurentSeries ℂ))
    (fun c => (e.commutes c).trans (LaurentSeries.algebraMap_apply ℂ c)) fun a => ?_
  have h1 := toAlgHom_mem_degreeGE (Subgroup.mem_comap.1 hx) a
  have h2 : pointsMap ℂ H e (D.word (freeWord x)) = D.freePoint (e : A →+ LaurentSeries ℂ) x :=
    (D.map_word e _).trans (D.word_map_freeWord (e : A →+ LaurentSeries ℂ) x)
  rwa [← h2, Points.toAlgHom_pointsMap] at h1

end HopfAlgebra.CellDatum.VacuumModule
