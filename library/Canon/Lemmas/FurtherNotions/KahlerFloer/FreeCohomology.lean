import Canon.Lemmas.Algebra.IntegralSplitting
import Canon.Lemmas.FurtherNotions.KahlerFloer.SignedComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.BlockMatrix
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.CarriedComplex

/-!
# Cohomology over all fields and over all rings

The cohomology of a finite complex of free abelian groups is free over every commutative ring, if
its dimensions are the same over all fields.

## Main results

* `FurtherNotions.KahlerFloer.nonempty_gradedCohomology_equiv_of_fields`
* `FurtherNotions.KahlerFloer.nonempty_cohomologyOver_equiv_of_fields`
-/

open Module Matrix EmbeddedKahler SeidelSmith
open HeegaardFloer (CoherentOrientation)

namespace FurtherNotions.KahlerFloer

variable {X : Type*} [Fintype X]

/-- **A split complex** has the same cohomology over every ring. -/
theorem nonempty_gradedCohomology_equiv_of_splitting {M : Matrix X X ℤ} {P : ℤ → Matrix X X ℤ}
    {k : ℤ} {m : ℕ} {U : Matrix X (Fin m) ℤ} {V : Matrix (Fin m) X ℤ} {H W : Matrix X X ℤ}
    (hP : ∀ i, P i * P i = P i) (hVU : V * U = 1) (hPU : P k * U = U) (hBU : M * P k * U = 0)
    (hVA : V * (M * P (k - 1)) = 0) (h : P k = U * V + M * P (k - 1) * H + W * (M * P k))
    (R : Type*) [CommRing R] : Nonempty (gradedCohomology (M.map (Int.castRingHom R)).mulVecLin
      (fun i => LinearMap.range ((P i).map (Int.castRingHom R)).mulVecLin) k ≃ₗ[R]
        (Fin m → R)) := by
  set f := Int.castRingHom R
  have hmem : ∀ i v, v ∈ LinearMap.range ((P i).map f).mulVecLin ↔ (P i).map f *ᵥ v = v := by
    refine fun i v => ⟨?_, fun h => ⟨v, h⟩⟩
    rintro ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, hP]
  let g : ↥(LinearMap.range ((P k).map f).mulVecLin ⊓ LinearMap.ker (M.map f).mulVecLin) →ₗ[R]
    (Fin m → R) := (V.map f).mulVecLin ∘ₗ Submodule.subtype _
  have hsurj : Function.Surjective g := fun y => by
    have h1 : (P k).map f *ᵥ (U.map f *ᵥ y) = U.map f *ᵥ y := by
      rw [mulVec_mulVec, ← Matrix.map_mul, hPU]
    refine ⟨⟨U.map f *ᵥ y, (hmem k _).2 h1, LinearMap.mem_ker.2 ?_⟩, ?_⟩
    · rw [mulVecLin_apply, ← h1, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul,
        hBU, Matrix.map_zero _ (map_zero f), zero_mulVec]
    · change V.map f *ᵥ (U.map f *ᵥ y) = y
      rw [mulVec_mulVec, ← Matrix.map_mul, hVU, Matrix.map_one _ (map_zero f) (map_one f),
        one_mulVec]
  refine ⟨(Submodule.quotEquivOfEq _ _ ?_).trans (g.quotKerEquivOfSurjective hsurj)⟩
  ext ⟨x, hx, hx'⟩
  rw [Submodule.mem_comap, Submodule.mem_map, LinearMap.mem_ker]
  change (∃ y ∈ _, M.map f *ᵥ y = x) ↔ V.map f *ᵥ x = 0
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← (hmem _ y).1 hy, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul,
      Matrix.mul_assoc, hVA, Matrix.map_zero _ (map_zero f), zero_mulVec]
  · intro h1
    have h2 : M.map f *ᵥ x = 0 := hx'
    have h3 : (P k).map f *ᵥ x = x := (hmem k x).1 hx
    have h4 := congrArg (fun Z => Matrix.map Z f *ᵥ x) h
    simp only [Matrix.map_add f (map_add f), Matrix.map_mul, add_mulVec, ← mulVec_mulVec, h1, h2,
      h3, mulVec_zero, zero_add, add_zero] at h4
    exact ⟨_, LinearMap.mem_range_self _ _, h4.symm⟩

/-- The ranks of the differential in two neighbouring degrees and the dimension of the cohomology
between them add up to the dimension of the complex. -/
theorem rank_add_rank_add_finrank {K : Type*} [Field K] {M : Matrix X X K} {P : ℤ → Matrix X X K}
    (hM : M * M = 0) (hP : ∀ k, P (k + 1) * (M * P k) = M * P k) (k : ℤ) :
    (M * P k).rank + (M * P (k - 1)).rank + finrank K (gradedCohomology M.mulVecLin
      (fun i => LinearMap.range (P i).mulVecLin) k) = (P k).rank := by
  set C := fun i => LinearMap.range (P i).mulVecLin
  have hr : ∀ i, (C i).map M.mulVecLin = LinearMap.range (M * P i).mulVecLin := fun i => by
    rw [← LinearMap.range_comp, mulVecLin_mul]
  have h1 : finrank K (gradedCohomology M.mulVecLin C k) +
      finrank K (((C (k - 1)).map M.mulVecLin).comap (C k ⊓ LinearMap.ker M.mulVecLin).subtype) =
        finrank K ↥(C k ⊓ LinearMap.ker M.mulVecLin) :=
    Submodule.finrank_quotient_add_finrank _
  have h2 := LinearMap.finrank_range_add_finrank_ker (M.mulVecLin.domRestrict (C k))
  have h3 : (C (k - 1)).map M.mulVecLin ≤ C k ⊓ LinearMap.ker M.mulVecLin := by
    have h4 := hP (k - 1)
    rw [sub_add_cancel] at h4
    rw [hr]
    rintro _ ⟨w, rfl⟩
    refine ⟨⟨(M * P (k - 1)) *ᵥ w, ?_⟩, ?_⟩
    · rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h4]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec,
        ← mul_assoc, hM, zero_mul, zero_mulVec]
  rw [(Submodule.comapSubtypeEquivOfLe h3).finrank_eq, hr] at h1
  rw [LinearMap.range_domRestrict, hr, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h2
  change finrank K _ + finrank K _ + _ = finrank K (C k)
  rw [← h2, ← h1]
  ring

variable [DecidableEq X]

/-- The cohomology of the complex of functions on the finite set `X` with the differential `M` is
free over every ring if it has the same dimensions over all fields. -/
theorem nonempty_equiv_of_fields {M : Matrix X X ℤ} {deg : X → ℤ} (hM : M * M = 0)
    (hdeg : ∀ x y, M x y ≠ 0 → deg x = deg y + 1) {P : ℤ → Matrix X X ℤ}
    (hP : ∀ k, P k = diagonal fun x => if deg x = k then 1 else 0) {b : ℤ → ℕ}
    (hb : ∀ (K : Type) [Field K] (k : ℤ), finrank K (gradedCohomology
      (M.map (Int.castRingHom K)).mulVecLin
        (fun i => LinearMap.range ((P i).map (Int.castRingHom K)).mulVecLin) k) = b k)
    (R : Type*) [CommRing R] (k : ℤ) :
    Nonempty (gradedCohomology (M.map (Int.castRingHom R)).mulVecLin
      (fun i => LinearMap.range ((P i).map (Int.castRingHom R)).mulVecLin) k ≃ₗ[R]
        (Fin (b k) → R)) := by
  have hPP : ∀ k, P k * P k = P k := fun k => by simp [hP, diagonal_mul_diagonal]
  have hPM : ∀ k, P (k + 1) * (M * P k) = M * P k := fun k => by
    ext x y
    rw [hP, hP, diagonal_mul, mul_diagonal]
    by_cases h : M x y = 0
    · simp [h]
    · have := hdeg x y h
      by_cases h1 : deg y = k <;> simp [h1, this]
  have hrank : ∀ (K : Type) [Field K] (k : ℤ), ((M * P k).map (Int.castRingHom K)).rank +
      ((M * P (k - 1)).map (Int.castRingHom K)).rank + b k = Fintype.card {x // deg x = k} := by
    intro K _ k
    classical
    have h := rank_add_rank_add_finrank (M := M.map (Int.castRingHom K))
      (P := fun k => (P k).map (Int.castRingHom K))
      (by rw [← Matrix.map_mul, hM, Matrix.map_zero _ (map_zero _)])
      (fun k => by rw [← Matrix.map_mul, ← Matrix.map_mul, hPM]) k
    rw [hb, ← Matrix.map_mul, ← Matrix.map_mul] at h
    rw [h, hP, diagonal_map (map_zero _), rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp)
  -- so the ranks in all degrees are the same over all fields
  have key : ∀ (K K' : Type) [Field K] [Field K'] (k : ℤ),
      ((M * P k).map (Int.castRingHom K)).rank = ((M * P k).map (Int.castRingHom K')).rank := by
    intro K K' _ _ k
    obtain ⟨a, ha⟩ := (Set.finite_range deg).bddBelow
    have h0 : ∀ k < a, P k = 0 := fun k hk => by
      rw [hP, ← diagonal_zero]
      exact congrArg diagonal (funext fun x => if_neg fun h => (ha ⟨x, h⟩).not_gt hk)
    rcases lt_or_ge k (a - 1) with hk | hk
    · simp [h0 k (by omega)]
    · induction k, hk using Int.leInduction with
      | base => simp [h0 (a - 1) (by omega)]
      | succ k _ ih =>
        have h1 := hrank K (k + 1)
        have h2 := hrank K' (k + 1)
        rw [add_sub_cancel_right] at h1 h2
        omega
  have hH : ∀ k, ∃ H, M * P k * H * (M * P k) = M * P k := fun k =>
    exists_mul_mul_self _ fun p hp =>
      have := Fact.mk hp
      (key ℚ (ZMod p) k).le
  obtain ⟨H, hH'⟩ := hH (k - 1)
  obtain ⟨W, hW⟩ := hH k
  have hPM' := hPM (k - 1)
  rw [sub_add_cancel] at hPM'
  obtain ⟨m, U, V, H', W', h1, h2, h3, h4, h5⟩ := exists_splitting (hPP k) hPM'
    (by rw [mul_assoc, hPP]) (by rw [mul_assoc, hPM', ← mul_assoc, hM, zero_mul]) hH' hW
  obtain ⟨e⟩ := nonempty_gradedCohomology_equiv_of_splitting hPP h1 h2 h3 h4 h5 ℚ
  rw [← hb ℚ k, e.finrank_eq, finrank_fin_fun]
  exact nonempty_gradedCohomology_equiv_of_splitting hPP h1 h2 h3 h4 h5 R

/-- The complex of finite formal sums is that of functions. -/
theorem nonempty_equiv_function (c : X → X → ℤ) (deg : X → ℤ) (R : Type*) [CommRing R] (k : ℤ) :
    Nonempty (gradedCohomology (countMap fun x y => (c x y : R))
      (fun i => Finsupp.supported R R {x | deg x = i}) k ≃ₗ[R]
        gradedCohomology ((of c).map (Int.castRingHom R)).mulVecLin (fun i => LinearMap.range
          ((diagonal fun x => if deg x = i then (1 : ℤ) else 0).map
            (Int.castRingHom R)).mulVecLin) k) := by
  refine nonempty_gradedCohomology_equiv (Finsupp.linearEquivFunOnFinite R R X) (fun v => ?_)
    (fun k v => ?_) k
  · induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single y a =>
      funext x
      rw [Finsupp.linearEquivFunOnFinite_single, mulVecLin_apply, mulVec_single,
        Finsupp.linearEquivFunOnFinite_apply, Finsupp.linearCombination_single,
        finsum_eq_sum_of_fintype, Finsupp.smul_apply, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply, mul_comm]
  · rw [Finsupp.mem_supported']
    constructor
    · rintro ⟨w, hw⟩ x hx
      have h := congrFun hw x
      rw [mulVecLin_apply, diagonal_map (map_zero _), mulVec_diagonal,
        if_neg (show ¬deg x = k from hx), map_zero, zero_mul] at h
      exact h.symm
    · refine fun h => ⟨v, funext fun x => ?_⟩
      rw [mulVecLin_apply, diagonal_map (map_zero _), mulVec_diagonal]
      by_cases hx : deg x = k
      · simp [hx]
      · simp [hx, h x hx]

omit [Fintype X] [DecidableEq X] in
/-- **The cohomology of a finite complex is free over every ring** if it has the same dimensions
over all fields. -/
theorem nonempty_gradedCohomology_equiv_of_fields [Finite X] {c : X → X → ℤ} {deg : X → ℤ}
    (hdeg : ∀ x y, c x y ≠ 0 → deg x = deg y + 1)
    (hc : countMap (fun x y => (c x y : ℚ)) ∘ₗ countMap (fun x y => (c x y : ℚ)) = 0) {b : ℤ → ℕ}
    (hb : ∀ (K : Type) [Field K] (k : ℤ), finrank K (gradedCohomology
      (countMap fun x y => (c x y : K)) (fun i => Finsupp.supported K K {x | deg x = i}) k) = b k)
    (R : Type*) [CommRing R] (k : ℤ) : Nonempty (gradedCohomology (countMap fun x y => (c x y : R))
      (fun i => Finsupp.supported R R {x | deg x = i}) k ≃ₗ[R] (Fin (b k) → R)) := by
  classical
  have := Fintype.ofFinite X
  obtain ⟨e⟩ := nonempty_equiv_function c deg R k
  refine (nonempty_equiv_of_fields (M := of c) (deg := deg) (b := b) ?_ hdeg (fun k => rfl)
    (fun K _ k => ?_) R k).map e.trans
  · rw [countMap_eq_matrixMap, ← matrixMap_mul, LinearEquiv.map_eq_zero_iff] at hc
    refine Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_
    exact (Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      (hc.trans (Matrix.map_zero _ Int.cast_zero).symm)
  · obtain ⟨e⟩ := nonempty_equiv_function c deg K k
    rw [← hb K k, e.finrank_eq]

/-- **The Floer cohomology of data is free over every ring** if it has the same dimensions over all
fields. -/
theorem nonempty_cohomologyOver_equiv_of_fields {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y L₀ L₁ : Set E} {a₀ a₁ : E → ℝ}
    {D : FloerData Y η L₀ a₀ L₁ a₁} {o : CoherentOrientation {D.J} D.firstSet D.secondSet}
    (ho : D.differentialOver ℚ o ∘ₗ D.differentialOver ℚ o = 0) {b : ℤ → ℕ}
    (hb : ∀ (K : Type) [Field K] (k : ℤ), finrank K (D.cohomologyOver K o k) = b k)
    (R : Type) [CommRing R] (k : ℤ) :
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] (Fin (b k) → R)) := by
  have := finite_generator D
  choose deg hdeg hu using existsUnique_hasDegree D
  have hS : ∀ (R : Type) [CommRing R], (fun i => Finsupp.supported R R {x | D.HasDegree x i}) =
      fun i => Finsupp.supported R R {x | deg x = i} := fun R _ => funext fun i =>
    congrArg _ (Set.ext fun x => ⟨fun h => (hu x i h).symm, fun h => h ▸ hdeg x⟩)
  have key := nonempty_gradedCohomology_equiv_of_fields (b := b) (deg := deg)
    (c := fun x y => o.signedCount D.J x y fun _ => True)
    (fun x y h => (hu x _ (hasDegree_add_one_of_signedCount_ne_zero (hdeg y) h)).symm) ho
    (fun K _ k => by
      rw [← hS, ← hb K k]
      rfl) R k
  rw [← hS] at key
  exact key

end FurtherNotions.KahlerFloer
