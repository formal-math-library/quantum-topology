/-
A matrix weight module is a sum of simple highest weight modules.
-/
import Canon.Lemmas.QuantumInvariant.WeightModuleSemisimple
import Canon.QuantumInvariant.LinkValue

/-!
# Simple summands of a matrix weight module

Let `ρ` be a matrix module of the quantum group of a Cartan datum of finite type that is the sum
of its weight spaces, at a parameter that is not a root of unity. Complete reducibility gives
matrices `A j`, `B j`, for finitely many `j`, with `B j * A i = δ`, `∑ A j * B j = 1`, where `A j`
intertwines an irreducible highest weight module with `ρ`.

## Main results

* `FurtherTheory.Sl2LevelThree.exists_decomposition`: the decomposition.
-/

namespace FurtherTheory.Sl2LevelThree

open QuantumGroup QuantumInvariant IsLinkValue

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- An idempotent other than zero that commutes with the action fixes a singular weight vector
other than zero. -/
theorem exists_singular_fixed (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {Z : Matrix ι ι K} (hZZ : Z * Z = Z) (hZ : ∀ u, Commute Z (ρ u)) (hZ0 : Z ≠ 0) :
    ∃ (μ : I → ℤ) (z : ι → K), z ≠ 0 ∧ Z.mulVec z = z ∧ IsWeightVector C s ρ μ z ∧
      IsSingular C s ρ z := by
  classical
  by_contra hne
  apply hZ0
  have htop : LinearMap.ker (Matrix.toLin' Z) = ⊤ := by
    refine eq_top_of_forall_isSingular_mem h2 hC hq hW (fun u x hx => ?_) fun μ z hw hs => ?_
    · rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx ⊢
      rw [Matrix.mulVec_mulVec, (hZ u).eq, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    · rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      by_contra hz
      refine hne ⟨μ, Z.mulVec z, hz, by rw [Matrix.mulVec_mulVec, hZZ], fun i => ?_, fun i => ?_⟩
      · rw [Matrix.mulVec_mulVec, ← (hZ _).eq, ← Matrix.mulVec_mulVec, hw i, Matrix.mulVec_smul]
      · rw [Matrix.mulVec_mulVec, ← (hZ _).eq, ← Matrix.mulVec_mulVec, hs i, Matrix.mulVec_zero]
  exact Matrix.toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 htop)

/-- An idempotent other than zero that commutes with the action contains the projection onto a
simple highest weight summand. -/
theorem exists_simple_below (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    {Z : Matrix ι ι K} (hZZ : Z * Z = Z) (hZ : ∀ u, Commute Z (ρ u)) (hZ0 : Z ≠ 0) :
    ∃ (μ : I → ℤ) (d : ℕ) (ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
        Matrix (Fin d) (Fin d) K) (A : Matrix ι (Fin d) K) (B : Matrix (Fin d) ι K),
      0 < d ∧ IsHighestWeightSum C s ρ' (fun _ => μ) ∧ B * A = 1 ∧ Z * A = A ∧ B * Z = B ∧
      (∀ u, ρ u * A = A * ρ' u) ∧ (∀ u, B * ρ u = ρ' u * B) := by
  classical
  obtain ⟨μ, z, hz0, hzZ, hzw, hzs⟩ := exists_singular_fixed h2 hC hq hW hZZ hZ hZ0
  have hR : AddSubgroup.closure (Set.range (RootDatum.rootLattice C).root) = ⊤ :=
    addSubgroup_closure_range_single_one I
  have hfd : FiniteDimensional K (RepModule (columnRep ρ)) :=
    inferInstanceAs (FiniteDimensional K (ι → K))
  have hss := isSemisimpleModule_repModule_columnRep ρ h2 hC hq
  let e : (ι → K) ≃ₗ[K] RepModule (columnRep ρ) := RepModule.of (columnRep ρ)
  have hact : ∀ u (x : ι → K), u • e x = e ((ρ u).mulVec x) := fun u x => by
    rw [RepModule.smul_of, columnRep_apply]
  -- the simple submodule
  have hprim : Uq.IsPrimitive (s ^ C.index) (RootDatum.rootLattice C) (e z)
      (fun i => (((s ^ C.index) ^ ((C.d i : ℤ) * μ i) : Kˣ) : K)) (fun i => (μ i).toNat) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · rw [hact, hzs i, map_zero]
    · rw [hact, LatticeDatum.rootLattice_root, hzw i, map_smul]
    · rw [Int.toNat_of_nonneg (nonneg_of_isWeightVector_of_isSingular hq hW hz0 hzw hzs i),
        sq, ← Units.val_mul, ← zpow_add, two_mul]
  set N := Submodule.span (Uq K (s ^ C.index) (RootDatum.rootLattice C)) {e z} with hN
  have hsimple : IsSimpleModule (Uq K (s ^ C.index) (RootDatum.rootLattice C)) N :=
    Uq.isSimpleModule_span_singleton hC hq hR hprim fun h => hz0 (e.map_eq_zero_iff.1 h)
  obtain ⟨N', hN'⟩ := exists_isCompl N
  let π : RepModule (columnRep ρ) →ₗ[Uq K (s ^ C.index) (RootDatum.rootLattice C)]
      RepModule (columnRep ρ) := N.subtype ∘ₗ N.projectionOnto N' hN'
  have hπmem : ∀ v, π v ∈ N := fun v => Submodule.coe_mem _
  have hπid : ∀ v ∈ N, π v = v := fun v hv =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hN' ⟨v, hv⟩)
  let P₀ : Matrix ι ι K := LinearMap.toMatrix'
    (e.symm.toLinearMap ∘ₗ π.restrictScalars K ∘ₗ e.toLinearMap)
  have hP₀ : ∀ x, P₀.mulVec x = e.symm (π (e x)) := fun x => LinearMap.toMatrix'_mulVec _ _
  have hP₀comm : ∀ u, Commute P₀ (ρ u) := fun u => matrix_ext_of_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP₀, hP₀, ← hact, map_smul]
    refine e.injective ?_
    rw [e.apply_symm_apply, ← hact, e.apply_symm_apply]
  let P : Matrix ι ι K := P₀ * Z
  have hmemZ : ∀ v ∈ N, Z.mulVec (e.symm v) = e.symm v := by
    intro v hv
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [hact, e.symm_apply_apply, Matrix.mulVec_mulVec, (hZ u).eq, ← Matrix.mulVec_mulVec, hzZ]
  have hPmem : ∀ x, e (P.mulVec x) ∈ N := fun x => by
    rw [← Matrix.mulVec_mulVec, hP₀, e.apply_symm_apply]
    exact hπmem _
  have hPid : ∀ v ∈ N, P.mulVec (e.symm v) = e.symm v := fun v hv => by
    rw [← Matrix.mulVec_mulVec, hmemZ v hv, hP₀, e.apply_symm_apply, hπid v hv]
  have hPP : P * P = P := matrix_ext_of_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec]
    conv_rhs => rw [← e.symm_apply_apply (P.mulVec x), ← hPid _ (hPmem x), e.symm_apply_apply]
  have hP : ∀ u, Commute P (ρ u) := fun u => (hP₀comm u).mul_left (hZ u)
  have hZP : Z * P = P := matrix_ext_of_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, ← e.symm_apply_apply (P.mulVec x), hmemZ _ (hPmem x)]
  have hPZ : P * Z = P := by rw [show P * Z = P₀ * (Z * Z) from Matrix.mul_assoc _ _ _, hZZ]
  -- matrices in a basis of the summand
  let R : Submodule K (ι → K) := LinearMap.range (Matrix.toLin' P)
  let b := Module.finBasis K R
  have hRfix : ∀ v : R, P.mulVec (v : ι → K) = v := by
    rintro ⟨v, w, rfl⟩
    show P.mulVec (Matrix.toLin' P w) = Matrix.toLin' P w
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hPP]
  let A : Matrix ι (Fin (Module.finrank K R)) K :=
    LinearMap.toMatrix' (R.subtype ∘ₗ b.equivFun.symm.toLinearMap)
  let B : Matrix (Fin (Module.finrank K R)) ι K :=
    LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ (Matrix.toLin' P).rangeRestrict)
  have hA : ∀ x, A.mulVec x = ((b.equivFun.symm x : R) : ι → K) := fun x => by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hB : ∀ v, B.mulVec v = b.equivFun ((Matrix.toLin' P).rangeRestrict v) := fun v => by
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hBA : B * A = 1 := matrix_ext_of_mulVec fun x => by
    rw [← Matrix.mulVec_mulVec, hA, hB, Matrix.one_mulVec]
    refine (congrArg b.equivFun ?_).trans (b.equivFun.apply_symm_apply x)
    exact Subtype.ext ((Matrix.toLin'_apply _ _).trans (hRfix _))
  have hAB : A * B = P := matrix_ext_of_mulVec fun v => by
    rw [← Matrix.mulVec_mulVec, hB, hA, LinearEquiv.symm_apply_apply]
    rfl
  have hPA : P * A = A := by rw [← hAB, Matrix.mul_assoc, hBA, Matrix.mul_one]
  have hBP : B * P = B := by rw [← hAB, ← Matrix.mul_assoc, hBA, Matrix.one_mul]
  let ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
      Matrix (Fin (Module.finrank K R)) (Fin (Module.finrank K R)) K :=
    AlgHom.ofLinearMap
      { toFun := fun u => B * ρ u * A
        map_add' := fun u v => by rw [map_add, Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r u => by
          rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]
          rfl }
      (by show B * ρ 1 * A = 1; rw [map_one, Matrix.mul_one, hBA])
      (fun u v => by
        show B * ρ (u * v) * A = B * ρ u * A * (B * ρ v * A)
        calc B * ρ (u * v) * A = B * ρ u * (ρ v * (P * A)) := by
              rw [hPA, map_mul]; simp only [Matrix.mul_assoc]
          _ = B * ρ u * (P * (ρ v * A)) := by
              rw [← Matrix.mul_assoc (ρ v), ← (hP v).eq]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [← hAB]; simp only [Matrix.mul_assoc])
  have hρ' : ∀ u, ρ' u = B * ρ u * A := fun _ => rfl
  have hintA : ∀ u, ρ u * A = A * ρ' u := fun u => by
    rw [hρ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, (hP u).eq, Matrix.mul_assoc _ P, hPA]
  have hintB : ∀ u, B * ρ u = ρ' u * B := fun u => by
    rw [hρ', Matrix.mul_assoc, hAB, Matrix.mul_assoc, ← (hP u).eq, ← Matrix.mul_assoc, hBP]
  have hAmem : ∀ y, e (A.mulVec y) ∈ N := fun y => by
    rw [← hPA, ← Matrix.mulVec_mulVec]
    exact hPmem _
  have hAinj : ∀ y, y ≠ 0 → A.mulVec y ≠ 0 := fun y hy h => hy <| by
    rw [← Matrix.one_mulVec y, ← hBA, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have hPz : P.mulVec z = z := by
    simpa using hPid (e z) (Submodule.mem_span_singleton_self _)
  have hBz : B.mulVec z ≠ 0 := fun h => hz0 <| by
    rw [← hPz, ← hAB, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  refine ⟨μ, _, ρ', A, B, ?_, ⟨fun u a b h => absurd rfl h, fun _ => ⟨⟨B.mulVec z, hBz,
    fun b h => absurd rfl h, fun i => ?_, fun i => ?_⟩, fun y hy _ t _ => ?_⟩⟩, hBA, ?_, ?_,
    hintA, hintB⟩
  · refine Nat.pos_of_ne_zero fun h => ?_
    have : IsEmpty (Fin (Module.finrank K R)) := by rw [h]; infer_instance
    exact hBz (funext isEmptyElim)
  · rw [Matrix.mulVec_mulVec, ← hintB, ← Matrix.mulVec_mulVec, hzw i, Matrix.mulVec_smul]
  · rw [Matrix.mulVec_mulVec, ← hintB, ← Matrix.mulVec_mulVec, hzs i, Matrix.mulVec_zero]
  · have hy0 : e (A.mulVec y) ≠ 0 := fun h => hAinj y hy (e.map_eq_zero_iff.1 h)
    have hspan : Submodule.span (Uq K (s ^ C.index) (RootDatum.rootLattice C))
        {(⟨e (A.mulVec y), hAmem y⟩ : N)} = ⊤ :=
      (eq_bot_or_eq_top _).resolve_left fun h => hy0
        (congrArg Subtype.val (Submodule.span_singleton_eq_bot.1 h))
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1
      (hspan ▸ Submodule.mem_top : (⟨e (A.mulVec t), hAmem t⟩ : N) ∈ _)
    have h1 : (ρ u).mulVec (A.mulVec y) = A.mulVec t := e.injective <| by
      rw [← hact]
      exact congrArg Subtype.val hu
    refine ⟨u, ?_⟩
    rw [hρ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec, hBA,
      Matrix.one_mulVec]
  · rw [← hPA, ← Matrix.mul_assoc, hZP]
  · rw [← hBP, Matrix.mul_assoc, hPZ]

/-- A decomposition of an idempotent that commutes with the action into projections onto simple
highest weight summands. -/
theorem exists_decomposition_below (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (r : ℕ) : ∀ (Z : Matrix ι ι K), Z * Z = Z → (∀ u, Commute Z (ρ u)) →
    Module.finrank K (LinearMap.range (Matrix.toLin' Z)) ≤ r →
    ∃ (p : ℕ) (μ : Fin p → I → ℤ) (d : Fin p → ℕ)
      (ρ' : ∀ j, Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
        Matrix (Fin (d j)) (Fin (d j)) K)
      (A : ∀ j, Matrix ι (Fin (d j)) K) (B : ∀ j, Matrix (Fin (d j)) ι K),
      (∀ j, 0 < d j) ∧ (∀ j, IsHighestWeightSum C s (ρ' j) fun _ => μ j) ∧
      (∀ j, B j * A j = 1) ∧ (∀ i j, i ≠ j → B i * A j = 0) ∧ ∑ j, A j * B j = Z ∧
      (∀ j u, ρ u * A j = A j * ρ' j u) ∧ (∀ j, Z * A j = A j) ∧ ∀ j, B j * Z = B j := by
  induction r with
  | zero =>
    intro Z hZZ _ hr
    have hZ0 : Z = 0 := Matrix.toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1
      (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hr)))
    exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp [hZ0],
      fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | succ r ih =>
    intro Z hZZ hZ hr
    by_cases hZ0 : Z = 0
    · refine ih Z hZZ hZ ?_
      rw [hZ0, map_zero, LinearMap.range_zero, finrank_bot]
      exact Nat.zero_le r
    obtain ⟨μ₀, d₀, ρ₀, A₀, B₀, hd₀, hhw₀, hBA₀, hZA₀, hBZ₀, hintA₀, hintB₀⟩ :=
      exists_simple_below h2 hC hq hW hZZ hZ hZ0
    set Z' := Z - A₀ * B₀ with hZ'
    have hPcomm : ∀ u, Commute (A₀ * B₀) (ρ u) := fun u => by
      rw [Commute, SemiconjBy, Matrix.mul_assoc, hintB₀, ← Matrix.mul_assoc, ← hintA₀,
        Matrix.mul_assoc]
    have hZ'A₀ : Z' * A₀ = 0 := by
      rw [hZ', Matrix.sub_mul, hZA₀, Matrix.mul_assoc, hBA₀, Matrix.mul_one, sub_self]
    have hB₀Z' : B₀ * Z' = 0 := by
      rw [hZ', Matrix.mul_sub, hBZ₀, ← Matrix.mul_assoc, hBA₀, Matrix.one_mul, sub_self]
    have hZ'Z' : Z' * Z' = Z' := by
      conv_lhs => arg 2; rw [hZ']
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hZ'A₀, Matrix.zero_mul, sub_zero, hZ',
        Matrix.sub_mul, hZZ, Matrix.mul_assoc, hBZ₀]
    have hZZ' : Z * Z' = Z' := by rw [hZ', Matrix.mul_sub, hZZ, ← Matrix.mul_assoc, hZA₀]
    have hZ'Z : Z' * Z = Z' := by rw [hZ', Matrix.sub_mul, hZZ, Matrix.mul_assoc, hBZ₀]
    have hlt : LinearMap.range (Matrix.toLin' Z') < LinearMap.range (Matrix.toLin' Z) := by
      refine lt_of_le_of_ne ?_ fun heq => ?_
      · rw [← hZZ', Matrix.toLin'_mul]
        exact LinearMap.range_comp_le_range _ _
      · obtain ⟨i⟩ : Nonempty (Fin d₀) := ⟨⟨0, hd₀⟩⟩
        have hmem : A₀.mulVec (Pi.single i 1) ∈ LinearMap.range (Matrix.toLin' Z) := by
          refine ⟨A₀.mulVec (Pi.single i 1), ?_⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hZA₀]
        rw [← heq] at hmem
        obtain ⟨x, hx⟩ := hmem
        have h1 := congrArg B₀.mulVec hx
        rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hB₀Z', Matrix.zero_mulVec,
          Matrix.mulVec_mulVec, hBA₀, Matrix.one_mulVec] at h1
        simpa using congrFun h1 i
    obtain ⟨p, μ, d, ρ', A, B, hd, hhw, hBA, horth, hsum, hint, hZA, hBZ⟩ :=
      ih Z' hZ'Z' (fun u => (hZ u).sub_left (hPcomm u))
        (Nat.le_of_lt_succ (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt) hr))
    refine ⟨p + 1, Fin.cons μ₀ μ, Fin.cons d₀ d, Fin.cons ρ₀ ρ', Fin.cons A₀ A, Fin.cons B₀ B,
      Fin.cases hd₀ hd, Fin.cases hhw₀ hhw, Fin.cases hBA₀ hBA, ?_, ?_,
      Fin.cases hintA₀ hint, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero =>
        intro j hij
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          show B₀ * A j = 0
          rw [← hZA j, ← Matrix.mul_assoc, hB₀Z', Matrix.zero_mul]
      | succ i =>
        intro j hij
        induction j using Fin.cases with
        | zero =>
          show B i * A₀ = 0
          rw [← hBZ i, Matrix.mul_assoc, hZ'A₀, Matrix.mul_zero]
        | succ j => exact horth i j fun h => hij (congrArg Fin.succ h)
    · rw [Fin.sum_univ_succ]
      show A₀ * B₀ + ∑ j, A j * B j = Z
      rw [hsum, hZ']
      abel
    · refine Fin.cases hZA₀ fun j => ?_
      show Z * A j = A j
      rw [← hZA j, ← Matrix.mul_assoc, hZZ']
    · refine Fin.cases hBZ₀ fun j => ?_
      show B j * Z = B j
      rw [← hBZ j, Matrix.mul_assoc, hZ'Z]

/-- **A weight module is a sum of simple highest weight modules**, and the highest weights are
among its weights. -/
theorem exists_decomposition (h2 : (2 : K) ≠ 0) (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    ∃ (p : ℕ) (μ : Fin p → I → ℤ) (d : Fin p → ℕ)
      (ρ' : ∀ j, Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K]
        Matrix (Fin (d j)) (Fin (d j)) K)
      (A : ∀ j, Matrix ι (Fin (d j)) K) (B : ∀ j, Matrix (Fin (d j)) ι K),
      (∀ j, 0 < d j) ∧ (∀ j, IsHighestWeightSum C s (ρ' j) fun _ => μ j) ∧
      (∀ j, B j * A j = 1) ∧ (∀ i j, i ≠ j → B i * A j = 0) ∧ ∑ j, A j * B j = 1 ∧
      (∀ j u, ρ u * A j = A j * ρ' j u) ∧
      ∀ j, ∃ x : ι → K, x ≠ 0 ∧ IsWeightVector C s ρ (μ j) x ∧ IsSingular C s ρ x := by
  obtain ⟨p, μ, d, ρ', A, B, hd, hhw, hBA, horth, hsum, hint, -, -⟩ :=
    exists_decomposition_below h2 hC hq hW _ 1 (Matrix.one_mul 1) (fun u => Commute.one_left _)
      le_rfl
  refine ⟨p, μ, d, ρ', A, B, hd, hhw, hBA, horth, hsum, hint, fun j => ?_⟩
  obtain ⟨⟨z, hz, -, hzw, hzs⟩, -⟩ := (hhw j).2 ⟨0, hd j⟩
  refine ⟨(A j).mulVec z, fun h => hz ?_, fun i => ?_, fun i => ?_⟩
  · rw [← Matrix.one_mulVec z, ← hBA j, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · rw [Matrix.mulVec_mulVec, hint, ← Matrix.mulVec_mulVec, hzw i, Matrix.mulVec_smul]
  · rw [Matrix.mulVec_mulVec, hint, ← Matrix.mulVec_mulVec, hzs i, Matrix.mulVec_zero]

end FurtherTheory.Sl2LevelThree
