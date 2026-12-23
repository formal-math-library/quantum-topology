/-
The uniqueness of the quasi-K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiK
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKStep

/-!
# The quasi-K-matrix is unique

An element `∑ Υ_μ` of the completion `𝒰`, with `Υ_μ` in `U⁺_μ` and `Υ_0 = 1`, that carries every
`B̄_i` to `B_i` is determined (Balagović and Kolb, Proposition 6.1): the components of the identity
`B_i Υ = Υ B̄_i` in the single degrees are identities in `U`, as `O_int` separates the elements of
`U`, and they are the recursion for the skew derivations of the `Υ_μ`.

## Main results

* `FurtherTheorems.QuasiKMatrix.eq_zero_of_finsum_rho_eq_zero`: homogeneous elements of different
  degrees whose sum acts by zero vanish.
* `FurtherTheorems.QuasiKMatrix.isQuasiKFamily_unique`: the recursion has one solution at most.
* `FurtherTheorems.QuasiKMatrix.isQuasiKFamily_of_mul`: the components satisfy the recursion.
-/

universe u

namespace FurtherTheorems.QuasiKMatrix

open QuantumGroup QuantumGroup.OIntRep Finsupp

variable {I : Type*} [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

/-- The elements of `U⁺` have components in nonnegative degrees alone. -/
theorem eq_zero_of_mem_posSub_of_not_nonneg {u : Uq k q (RootDatum.rootLattice C)}
    (hu : u ∈ Uq.posSub q (RootDatum.rootLattice C)) {μ : I →₀ ℤ}
    (hμ : u ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ) (h : ¬ 0 ≤ μ) : u = 0 := by
  by_contra h0
  obtain ⟨ν, x, -, -, rfl⟩ := Uq.exists_wt_lift hu hμ h0
  refine h (Multiset.sum_nonneg fun y hy => ?_)
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
  rw [LatticeDatum.rootLattice_root]
  exact single_nonneg.2 zero_le_one

variable [Fintype I]

/-- Homogeneous elements of `U`, one of each degree, whose sum acts by zero on `O_int` vanish. -/
theorem eq_zero_of_finsum_rho_eq_zero [hfin : Fact C.IsFiniteType]
    [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)] (h2 : (2 : k) ≠ 0)
    {y : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)} {β : I →₀ ℤ}
    (hy : ∀ μ, y μ ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (μ + β))
    (hfs : ∀ (M : OIntRep C q) (v : M.V), (Function.support fun μ => M.ρ (y μ) v).Finite)
    (h : ∀ (M : OIntRep C q) (v : M.V), ∑ᶠ μ, M.ρ (y μ) v = 0) (μ : I →₀ ℤ) : y μ = 0 := by
  refine ofUq_injective h2 hfin.out ?_
  rw [map_zero]
  refine Subtype.ext (funext fun M => ext_weightPiece fun x v hv => ?_)
  change M.ρ (y μ) v = 0
  by_contra hne
  have hinj : Function.Injective fun ν : I →₀ ℤ => x + C.toWeight ⇑(ν + β) := fun ν ν' e =>
    add_right_cancel (DFunLike.coe_injective
      (CartanDatum.IsFiniteType.toWeight_injective hfin.out (add_left_cancel e)))
  refine hne ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
    ((iSupIndep_weightPiece M).comp hinj) (hfs M v).toFinset (fun ν => M.ρ (y ν) v)
    (fun ν _ => Uq.smul_mem_weightSpace_of_mem_gradedPart (V := RepModule M.ρ) (hy ν) hv) ?_ μ
    ((hfs M v).mem_toFinset.2 hne))
  rw [← finsum_eq_sum _ (hfs M v), h]

/-- The skew derivations of an element of `U⁺` are the coefficients of its commutator with
`F_i`. -/
theorem derRU_derLU_eq_of_mul_F_sub (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I)
    {u R L : Uq k q (RootDatum.rootLattice C)} (hu : u ∈ Uq.posSub q (RootDatum.rootLattice C))
    (hR : R ∈ Uq.posSub q (RootDatum.rootLattice C))
    (hL : L ∈ Uq.posSub q (RootDatum.rootLattice C))
    (h : u * Uq.F k q (RootDatum.rootLattice C) i - Uq.F k q (RootDatum.rootLattice C) i * u =
      Words.cst q C i • (R * Uq.K k q (RootDatum.rootLattice C) (single i 1) -
        Uq.K k q (RootDatum.rootLattice C) (single i (-1)) * L)) :
    Uq.derRU q (RootDatum.rootLattice C) i u = R ∧
      Uq.derLU q (RootDatum.rootLattice C) i u = L := by
  rw [Uq.mul_F_sub hq (Uq.eval_E_eq_zero_iff_mem_radical hC hq) i hu,
    LatticeDatum.rootLattice_root, ← single_neg] at h
  have h1 := smul_right_injective _ (Words.cst_ne_zero (k := k) (C := C) hq i) h
  have hR' := sub_mem (Uq.derRU_mem_posSub i u) hR
  have hL' := sub_mem (Uq.derLU_mem_posSub i u) hL
  have h3 : (Uq.derRU q (RootDatum.rootLattice C) i u - R) *
        Uq.K k q (RootDatum.rootLattice C) (single i 1) =
      Uq.K k q (RootDatum.rootLattice C) (single i (-1)) *
        (Uq.derLU q (RootDatum.rootLattice C) i u - L) := by
    rw [sub_mul, mul_sub]
    linear_combination (norm := abel) h1
  have hne : (single i (-1) : I →₀ ℤ) ≠ single i 1 := fun e => by
    have := DFunLike.congr_fun e i
    simp at this
  have h4 : Uq.derRU q (RootDatum.rootLattice C) i u - R = 0 := by
    refine Uq.eq_zero_of_mul_K_eq_add hR' (Uq.conjK_mem_posSub (single i (-1)) hL') (zero_mem _)
      (zero_mem _) hne hne hne ?_
    rw [h3, Uq.K_mul_eq_conjK_mul, zero_mul, add_zero, add_zero]
  refine ⟨sub_eq_zero.1 h4, sub_eq_zero.1 ?_⟩
  rw [h4, zero_mul] at h3
  have h5 := congrArg (Uq.K k q (RootDatum.rootLattice C) (single i 1) * ·) h3
  simpa [← mul_assoc, Uq.K_mul_K, ← single_add, Uq.K_zero] using h5.symm

variable {X : Set I} {τ : Equiv.Perm I} {w : List I} {c t : {i // i ∉ X} → k}

/-- The recursion of the quasi-K-matrix has at most one solution. -/
theorem isQuasiKFamily_unique (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    {Υ Υ' : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)}
    (h : Uq.IsQuasiKFamily k q C X τ w c t Υ) (h' : Uq.IsQuasiKFamily k q C X τ w c t Υ') :
    Υ = Υ' := by
  have key : ∀ (N : ℕ) μ, Uq.height μ ≤ (N : ℤ) → Υ μ = Υ' μ := by
    intro N
    induction N with
    | zero =>
      intro μ hμ
      by_cases h0 : 0 ≤ μ
      · obtain rfl := Uq.eq_zero_of_height_eq_zero h0
          (le_antisymm (by simpa using hμ) (Uq.height_nonneg h0))
        rw [h.apply_zero, h'.apply_zero]
      · rw [h.apply_of_not_nonneg μ h0, h'.apply_of_not_nonneg μ h0]
    | succ N ih =>
      intro μ hμ
      push_cast at hμ
      by_cases h0 : μ = 0
      · rw [h0, h.apply_zero, h'.apply_zero]
      refine sub_eq_zero.1 (Uq.eq_zero_of_mem_gradedPart_of_derRU_eq_zero hq
        (fun y hy => (Uq.eval_E_eq_zero_iff_mem_radical hC hq y).mpr hy)
        (sub_mem (h.mem_posSub μ) (h'.mem_posSub μ))
        (sub_mem (h.mem_gradedPart μ) (h'.mem_gradedPart μ)) h0 fun i => ?_)
      rw [map_sub, h.derRU_apply, h'.derRU_apply, sub_eq_zero]
      exact Uq.quasiKRight_congr (ih _ (Uq.height_sub_single_le hμ i)) fun hi =>
        ih _ (Uq.height_sub_satakeShift_le hadm hw hμ hi)
  exact funext fun μ => key (Uq.height μ).toNat μ (Int.self_le_toNat _)

/-- The two right hand sides of the recursion, combined as in a commutator with `F_i`. -/
theorem cst_smul_quasiK_sub (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
    (Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)) {i : I} (hi : i ∉ X) (μ : I →₀ ℤ) :
    let Ki := Uq.K k q (RootDatum.rootLattice C) (single i 1)
    let Ki' := Uq.K k q (RootDatum.rootLattice C) (single i (-1))
    let ν := μ - (single i 1 - C.thetaWord τ w (single i 1))
    Words.cst q C i • (Uq.quasiKRight k q C X τ w c t Υ μ i * Ki -
        Ki' * Uq.quasiKLeft k q C X τ w c t Υ μ i) =
      c ⟨i, hi⟩ • (Uq.braidImageE k q C w (τ i) * Ki' * Υ ν) -
        Uq.coidealBarCoeff k q C X τ w c i • (Υ ν * (Uq.coidealBarRoot k q C τ w i * Ki)) +
      (t ⟨i, hi⟩ • (Ki' * Υ (μ - single i 1)) - t ⟨i, hi⟩ • (Υ (μ - single i 1) * Ki)) := by
  intro Ki Ki' ν
  set Xi := Uq.braidImageE k q C w (τ i)
  obtain ⟨n, hn'⟩ : ∃ n : ℤ,
      (RootDatum.rootLattice C).pairing i (C.thetaWord τ w (single i 1)) = n := ⟨_, rfl⟩
  have hXi : Ki' * Xi = ((q ^ n : kˣ) : k) • (Xi * Ki') := by
    have hd : Xi ∈ Uq.gradedPart k q (RootDatum.rootLattice C) (C.wordProd w (single (τ i) 1)) :=
      (Uq.braidImageE_mem_posSub_and_gradedPart hC hq (hw.isReducedWord_append_singleton
        fun h' => hi ((hadm.apply_mem_iff i).1 h'))).2
    have hn : C.latticeForm (C.wordProd w (single (τ i) 1)) (single i (-1)) = n := by
      rw [← hn', ← Uq.latticeForm_single_left_eq_pairing, C.thetaWord_apply, mapDomain_single,
        single_neg, map_neg, map_neg, C.latticeForm_comm]
    rw [Uq.K_mul_of_mem_gradedPart hd, hn]
  have hcoef : ((q ^ (-n) : kˣ) : k) * c ⟨i, hi⟩ * ((q ^ n : kˣ) : k) = c ⟨i, hi⟩ := by
    rw [mul_right_comm, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_mul]
  have hcst : ∀ z : Uq k q (RootDatum.rootLattice C),
      Words.cst q C i • (-(Words.cst q C i)⁻¹ • z) = -z := fun z => by
    rw [smul_smul, mul_neg, mul_inv_cancel₀ (Words.cst_ne_zero hq i), neg_one_smul]
  rw [Uq.quasiKRight_of_notMem hi, Uq.quasiKLeft_of_notMem hi, hn', smul_mul_assoc, mul_smul_comm,
    smul_sub, hcst, hcst, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, ← mul_assoc Ki', hXi, smul_mul_assoc, smul_smul, hcoef, mul_assoc (Υ ν)]
  abel

section Completion

variable [hfin : Fact C.IsFiniteType] [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]
  {Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)} {Z : completion C q}

/-- **The recursion of the quasi-K-matrix.**  If an element `∑ Υ_μ` of `𝒰`, with `Υ_μ` in `U⁺_μ`
and `Υ_0 = 1`, carries every `B̄_i` to `B_i`, then its components satisfy the recursion. -/
theorem isQuasiKFamily_of_mul (h2 : (2 : k) ≠ 0) {σ : RatFunc ℚ →+* k} (hσ : σ RatFunc.X = q)
    (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w) (h1 : Υ 0 = 1)
    (hpos : ∀ μ, Υ μ ∈ Uq.posSub q (RootDatum.rootLattice C))
    (hgr : ∀ μ, Υ μ ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ)
    (hZ : ∀ (M : OIntRep C q) (v : M.V), Z.1 M v = ∑ᶠ μ, M.ρ (Υ μ) v)
    (hB : ∀ i, ofUq C q (Uq.coidealGen k q C X τ w c t i) * Z =
      Z * ofUq C q (Uq.coidealGenBar k q C X τ w c t i)) :
    Uq.IsQuasiKFamily k q C X τ w c t Υ := by
  have hC := hfin.out
  have hneg : ∀ μ, ¬ 0 ≤ μ → Υ μ = 0 := fun μ h =>
    eq_zero_of_mem_posSub_of_not_nonneg (hpos μ) (hgr μ) h
  have hfs := fun M : OIntRep C q => finite_support_rho hgr hneg M
  have hL : ∀ a (M : OIntRep C q) v, (ofUq C q a * Z).1 M v = ∑ᶠ μ, M.ρ (a * Υ μ) v :=
    fun a M v => by
      show M.ρ a (Z.1 M v) = _
      rw [hZ]
      simp only [map_mul, Module.End.mul_apply]
      exact (M.ρ a).toAddMonoidHom.map_finsum (hfs M v)
  have hR : ∀ a (M : OIntRep C q) v, (Z * ofUq C q a).1 M v = ∑ᶠ μ, M.ρ (Υ μ * a) v :=
    fun a M v => by
      show Z.1 M (M.ρ a v) = _
      simp only [hZ, map_mul, Module.End.mul_apply]
  have hfl : ∀ a (M : OIntRep C q) v, (Function.support fun μ => M.ρ (a * Υ μ) v).Finite :=
    fun a M v => (hfs M v).subset fun μ hμ h => hμ (by simp [Module.End.mul_apply, h])
  have hfr : ∀ a (M : OIntRep C q) v, (Function.support fun μ => M.ρ (Υ μ * a) v).Finite :=
    fun a M v => by simpa only [map_mul, Module.End.mul_apply] using hfs M (M.ρ a v)
  -- the components of the identity in the degrees `μ - α_i`
  have key : ∀ μ i, Υ μ * Uq.F k q (RootDatum.rootLattice C) i -
      Uq.F k q (RootDatum.rootLattice C) i * Υ μ =
        Words.cst q C i • (Uq.quasiKRight k q C X τ w c t Υ μ i *
            Uq.K k q (RootDatum.rootLattice C) (single i 1) -
          Uq.K k q (RootDatum.rootLattice C) (single i (-1)) *
            Uq.quasiKLeft k q C X τ w c t Υ μ i) := by
    intro μ i
    have hF : ∀ ν, Υ ν * Uq.F k q (RootDatum.rootLattice C) i -
        Uq.F k q (RootDatum.rootLattice C) i * Υ ν ∈
          Uq.gradedPart k q (RootDatum.rootLattice C) (ν + single i (-1)) := fun ν => by
      have hFi := Uq.F_mem_gradedPart k q (RootDatum.rootLattice C) i
      rw [LatticeDatum.rootLattice_root, ← single_neg] at hFi
      exact sub_mem (SetLike.mul_mem_graded (hgr ν) hFi)
        (add_comm (single i (-1)) ν ▸ SetLike.mul_mem_graded hFi (hgr ν))
    by_cases hi : i ∈ X
    · rw [Uq.quasiKRight_of_mem hi, Uq.quasiKLeft_of_mem hi, zero_mul, mul_zero, sub_zero,
        smul_zero]
      refine eq_zero_of_finsum_rho_eq_zero h2 hF (fun M v => ?_) (fun M v => ?_) μ
      · simp only [map_sub, LinearMap.sub_apply]
        exact ((hfr _ M v).union (hfl _ M v)).subset (Function.support_sub _ _)
      · simp only [map_sub, LinearMap.sub_apply]
        rw [finsum_sub_distrib (hfr _ M v) (hfl _ M v), ← hL, ← hR, sub_eq_zero]
        have h := hB i
        rw [Uq.coidealGen_of_mem hi, Uq.coidealGenBar_of_mem hi] at h
        rw [h]
    have hcst := cst_smul_quasiK_sub (c := c) (t := t) hC hq.out hadm hw Υ hi μ
    dsimp only at hcst
    have hX := (Uq.braidImageE_apply_mem (k := k) hσ hC hadm hw hi).2
    have hY := (Uq.coidealBarRoot_mem (k := k) hσ hC hadm hw hi).2
    set a := Uq.coidealBarCoeff k q C X τ w c i
    set F := Uq.F k q (RootDatum.rootLattice C) i
    set Ki := Uq.K k q (RootDatum.rootLattice C) (single i 1)
    set Ki' := Uq.K k q (RootDatum.rootLattice C) (single i (-1))
    set Xi := Uq.braidImageE k q C w (τ i)
    set Yi := Uq.coidealBarRoot k q C τ w i
    set β := single i 1 - C.thetaWord τ w (single i 1) with hβ
    let g := fun ν => a • (Υ ν * (Yi * Ki)) - c ⟨i, hi⟩ • (Xi * Ki' * Υ ν)
    let e := fun ν => t ⟨i, hi⟩ • (Υ ν * Ki) - t ⟨i, hi⟩ • (Ki' * Υ ν)
    have hfin : ∀ (r r' : k) (x x' : Uq k q (RootDatum.rootLattice C)) (M : OIntRep C q) (v : M.V),
        (Function.support fun ν => M.ρ (r • (Υ ν * x) - r' • (x' * Υ ν)) v).Finite :=
      fun r r' x x' M v => ((hfr x M v).union (hfl x' M v)).subset fun ν hν => by
        simp only [Set.mem_union, Function.mem_support, map_sub, map_smul, LinearMap.sub_apply,
          LinearMap.smul_apply] at hν ⊢
        by_contra h
        simp only [not_or, not_not] at h
        exact hν (by rw [h.1, h.2, smul_zero, smul_zero, sub_zero])
    have hK := fun γ => Uq.K_mem_gradedPart k q (RootDatum.rootLattice C) γ
    have hBi := hB i
    rw [Uq.coidealGen_of_notMem hi, Uq.coidealGenBar_of_notMem hi] at hBi
    have hsum : ∀ (M : OIntRep C q) (v : M.V), (Function.support fun ν =>
        M.ρ ((Υ ν * F - F * Υ ν) + g (ν - β) + e (ν - single i 1)) v).Finite ∧
          ∑ᶠ ν, M.ρ ((Υ ν * F - F * Υ ν) + g (ν - β) + e (ν - single i 1)) v = 0 := fun M v => by
      obtain ⟨hg, hg0⟩ := finsum_sub_shift_eq_zero (hfin a (c ⟨i, hi⟩) (Yi * Ki) (Xi * Ki') M v) β
      obtain ⟨he, he0⟩ := finsum_sub_shift_eq_zero
        (hfin (t ⟨i, hi⟩) (t ⟨i, hi⟩) Ki Ki' M v) (single i 1)
      have hy : ∀ ν, M.ρ ((Υ ν * F - F * Υ ν) + g (ν - β) + e (ν - single i 1)) v =
          M.ρ (Υ ν * (F + a • (Yi * Ki) + t ⟨i, hi⟩ • Ki)) v -
            M.ρ ((F + c ⟨i, hi⟩ • (Xi * Ki') + t ⟨i, hi⟩ • Ki') * Υ ν) v -
            (M.ρ (g ν) v - M.ρ (g (ν - β)) v) - (M.ρ (e ν) v - M.ρ (e (ν - single i 1)) v) :=
        fun ν => by
        simp only [← LinearMap.sub_apply, ← map_sub]
        congr 2
        simp only [g, e, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
        abel
      have hA := (hfr (F + a • (Yi * Ki) + t ⟨i, hi⟩ • Ki) M v).union
        (hfl (F + c ⟨i, hi⟩ • (Xi * Ki') + t ⟨i, hi⟩ • Ki') M v)
      have hA' := hA.subset (Function.support_sub _ _)
      simp only [hy]
      refine ⟨((hA'.union hg).union he).subset ((Function.support_sub _ _).trans
        (Set.union_subset_union_left _ (Function.support_sub _ _))), ?_⟩
      rw [finsum_sub_distrib ((hA'.union hg).subset (Function.support_sub _ _)) he,
        finsum_sub_distrib hA' hg]
      refine (congrArg₂ (· - ·) (congrArg₂ (· - ·) (finsum_sub_distrib (hfr _ M v) (hfl _ M v)) hg0)
        he0).trans ?_
      rw [sub_zero, sub_zero, ← hR, ← hL, hBi, sub_self]
    have h0 := eq_zero_of_finsum_rho_eq_zero h2 (β := single i (-1))
      (y := fun ν => (Υ ν * F - F * Υ ν) + g (ν - β) + e (ν - single i 1))
      (fun ν => add_mem (add_mem (hF ν) ?_) ?_) (fun M v => ?_) (fun M v => ?_) μ
    · rw [hcst]
      simp only [g, e] at h0
      linear_combination (norm := abel) h0
    · have hd : ν - β + (-C.thetaWord τ w (single i 1) + 0) = ν + single i (-1) := by
        rw [hβ, single_neg]; abel
      have hd' : -C.thetaWord τ w (single i 1) + 0 + (ν - β) = ν + single i (-1) := by
        rw [hβ, single_neg]; abel
      exact sub_mem (Submodule.smul_mem _ _
          (hd ▸ SetLike.mul_mem_graded (hgr _) (SetLike.mul_mem_graded hY (hK _))))
        (Submodule.smul_mem _ _
          (hd' ▸ SetLike.mul_mem_graded (SetLike.mul_mem_graded hX (hK _)) (hgr _)))
    · have hd : ν - single i 1 + 0 = ν + single i (-1) := by rw [single_neg]; abel
      have hd' : 0 + (ν - single i 1) = ν + single i (-1) := by rw [single_neg]; abel
      exact sub_mem
        (Submodule.smul_mem _ _ (hd ▸ SetLike.mul_mem_graded (hgr _) (hK _)))
        (Submodule.smul_mem _ _ (hd' ▸ SetLike.mul_mem_graded (hK _) (hgr _)))
    · exact (hsum M v).1
    · exact (hsum M v).2
  have hmem : ∀ μ i, Uq.quasiKRight k q C X τ w c t Υ μ i ∈ Uq.posSub q (RootDatum.rootLattice C) ∧
      Uq.quasiKLeft k q C X τ w c t Υ μ i ∈ Uq.posSub q (RootDatum.rootLattice C) := fun μ i => by
    by_cases hi : i ∈ X
    · rw [Uq.quasiKRight_of_mem hi, Uq.quasiKLeft_of_mem hi]
      exact ⟨zero_mem _, zero_mem _⟩
    rw [Uq.quasiKRight_of_notMem hi, Uq.quasiKLeft_of_notMem hi]
    exact ⟨Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (Uq.mul_mem_posSub (hpos _)
        (Uq.coidealBarRoot_mem hσ hC hadm hw hi).1)) (Submodule.smul_mem _ _ (hpos _))),
      Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ (Uq.mul_mem_posSub
        (Uq.braidImageE_apply_mem hσ hC hadm hw hi).1 (hpos _))) (Submodule.smul_mem _ _ (hpos _)))⟩
  exact ⟨h1, hpos, hgr, hneg,
    fun μ i => (derRU_derLU_eq_of_mul_F_sub hC hq.out i (hpos μ) (hmem μ i).1 (hmem μ i).2
      (key μ i)).1,
    fun μ i => (derRU_derLU_eq_of_mul_F_sub hC hq.out i (hpos μ) (hmem μ i).1 (hmem μ i).2
      (key μ i)).2⟩

end Completion

end FurtherTheorems.QuasiKMatrix
