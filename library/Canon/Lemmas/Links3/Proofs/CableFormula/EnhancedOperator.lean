/-
The modules of quantum `sl₂` whose crossing and closing weights form an enhanced operator.
-/
import Canon.Lemmas.Export.Invariant.CrossingNaturality
import Canon.Lemmas.Links3.Proofs.CableFormula.DecoratedTrace

/-!
# The enhanced Yang–Baxter operators of the modules of quantum `sl₂`

A strand that crosses itself once is a multiple of the straight strand when it carries an
irreducible module.  The factors depend on the dimension only, and they differ for different
dimensions.  Hence the crossing and the closing weights of a module form an enhanced Yang–Baxter
operator when the module is a multiple of one irreducible module, and in no other case.

## Main definitions

* `Published3.Links.EnhancedOperator.loopMatrix`: a strand that crosses itself once.
* `Published3.Links.EnhancedOperator.loopScalar`: its value on an irreducible module.
* `Published3.Links.EnhancedOperator.enhancedOperator`: the operator of a module whose loops are
  scalars.

## Main results

* `Published3.Links.EnhancedOperator.loopMatrix_sum`: the loops of a sum of irreducible modules.
* `Published3.Links.EnhancedOperator.exists_enhancedOperator_iff`: the modules that give an
  enhanced operator.
* `Published3.Links.EnhancedOperator.exists_closingMatrix_eq_iff`: the matrices that close braids
  are the tensor powers of the enhancement.
-/

open Matrix TensorProduct Finset
open scoped Kronecker

noncomputable section

namespace Published3.Links.EnhancedOperator

open Canon.QHolonomicity Canon.QHolonomicity.WeightModule Canon.CableFormula CrossingOperator
  BraidAction DecoratedTrace

variable {K : Type*} [Field K] {A : Kˣ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

variable (A) in
/-- A strand that crosses itself once, by a crossing of either sign, in a loop that is closed with
its weights. -/
def loopMatrix (pos : Bool) (M : WeightModule K ι) : Matrix ι ι K :=
  of fun a b => ∑ x, crossingMatrix A pos M (a, x) (b, x) * (((-A ^ 2) ^ (-M.wt x) : Kˣ) : K)

/-- The loop is the partial trace of the crossing with the closing weights. -/
theorem toMatrix_partialTrace {M : WeightModule K ι} {pos : Bool}
    {X : Module.End K ((ι → K) ⊗[K] (ι → K))}
    (hX : LinearMap.toMatrix ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι))
      ((Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)) X = crossingMatrix A pos M) :
    LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι)
        (LinearMap.partialTrace K (ι → K) (ι → K)
          (X * (closingEquiv A M).toLinearMap.lTensor (ι → K))) = loopMatrix A pos M := by
  have h := TensorProduct.toMatrix_map (Pi.basisFun K ι) (Pi.basisFun K ι) (Pi.basisFun K ι)
    (Pi.basisFun K ι) LinearMap.id (closingEquiv A M).toLinearMap
  rw [LinearMap.toMatrix_id, toMatrix_closingEquiv] at h
  ext a b
  rw [OpenStrand.partialTrace_eq_partialTraceRight,
    YangBaxter.toMatrix_partialTraceRight (Pi.basisFun K ι) (Pi.basisFun K ι), loopMatrix,
    Matrix.of_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [LinearMap.toMatrix_mul, hX, LinearMap.lTensor, h, ← diagonal_one,
    diagonal_kronecker_diagonal, mul_diagonal, one_mul]

variable (A) in
/-- The factor by which a loop of either sign changes a strand that carries the irreducible module
of dimension `N`. -/
def loopScalar (pos : Bool) (N : ℕ) : Kˣ :=
  (-1) ^ ((N : ℤ) - 1) * (if pos then A else A⁻¹) ^ ((N : ℤ) ^ 2 - 1)

/-- The factors of the two loops are inverse to each other. -/
theorem loopScalar_false (N : ℕ) : loopScalar A false N = (loopScalar A true N)⁻¹ := by
  have h : ((-1 : Kˣ) ^ ((N : ℤ) - 1))⁻¹ = (-1) ^ ((N : ℤ) - 1) := by
    rw [← _root_.inv_zpow, inv_neg, inv_one]
  rw [loopScalar, loopScalar, mul_inv, h, if_neg Bool.false_ne_true, if_pos rfl,
    _root_.inv_zpow]

/-- The diagonal entries of a crossing in which one strand carries the lowest vector, for a
positive crossing, or the highest one, for a negative crossing. -/
theorem crossingMatrix_apply_self (pos : Bool) (M : WeightModule K ι) {e : ι}
    (he : ∀ x, if pos then M.wt e ≤ M.wt x else M.wt x ≤ M.wt e) (x : ι) :
    crossingMatrix A pos M (e, x) (e, x) =
      if x = e then (((if pos then A else A⁻¹) ^ (M.wt e * M.wt e) : Kˣ) : K) else 0 := by
  have hx := he x
  cases pos
  · rw [if_neg Bool.false_ne_true] at hx
    have hk : ((M.dual.wt e - M.dual.wt x) / 2).toNat = 0 := by
      simp only [WeightModule.dual]
      omega
    simp only [crossingMatrix, braiding, Matrix.of_apply, Bool.false_eq_true, if_false, rMatrix, hk,
      braidingCoeff_zero, pow_zero, one_apply, one_mul]
    by_cases hxe : x = e
    · subst hxe
      simp [WeightModule.dual]
    · simp [hxe]
  · rw [if_pos rfl] at hx
    have hk : ((M.wt e - M.wt x) / 2).toNat = 0 := by omega
    simp only [crossingMatrix, braiding, Matrix.of_apply, if_true, rMatrix, hk,
      braidingCoeff_zero, pow_zero, one_apply, one_mul]
    by_cases hxe : x = e
    · subst hxe
      simp
    · simp [hxe]

/-- A loop on an irreducible module is a scalar. -/
theorem loopMatrix_irreducible (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool) (N : ℕ) :
    loopMatrix A pos (irreducible A N) = ((loopScalar A pos N : Kˣ) : K) • 1 := by
  set M := irreducible A N with hM
  have hoff : ∀ a b, a ≠ b → loopMatrix A pos M a b = 0 := by
    intro a b hab
    rw [loopMatrix, Matrix.of_apply]
    refine sum_eq_zero fun x _ => ?_
    by_contra h
    have hw := wt_eq_of_crossingMatrix_ne_zero (left_ne_zero_of_mul h)
    simp only [pairModule, WeightModule.reindex, tensor, Function.comp_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hw
    exact hab (injective_wt_irreducible A N (add_left_cancel hw))
  have hcut : ∀ a, loopMatrix A pos M a a =
      M.cutEntry A (localMatrix (crossingMatrix A pos M) (0 : Fin 1)) a := by
    intro a
    rw [cutEntry, loopMatrix, Matrix.of_apply]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin N)) _ _ fun w => ?_).symm
    rw [wt_power, Fin.sum_univ_one, mul_comm]
    congr 1
  have hconst : ∀ a b, loopMatrix A pos M a a = loopMatrix A pos M b b := fun a b => by
    rw [hcut, hcut]
    exact cutEntry_irreducible (preservesWeight_localMatrix
      (preservesWeight_crossingMatrix A pos M) 0) (commute_localMatrix_crossingMatrix hA pos N 0)
        a b
  have hend : ∀ e, (∀ x, if pos then M.wt e ≤ M.wt x else M.wt x ≤ M.wt e) →
      M.wt e = (if pos then 1 - (N : ℤ) else (N : ℤ) - 1) →
        loopMatrix A pos M e e = ((loopScalar A pos N : Kˣ) : K) := by
    intro e he hw
    rw [loopMatrix, Matrix.of_apply, sum_eq_single e (fun x _ hx => by
      rw [crossingMatrix_apply_self pos M he, if_neg hx, zero_mul]) (by simp),
      crossingMatrix_apply_self pos M he, if_pos rfl, ← Units.val_mul, hw, loopScalar]
    congr 1
    have hA2 : (-A ^ 2 : Kˣ) = (-1) * A ^ (2 : ℤ) := by rw [neg_one_mul, zpow_ofNat]
    rw [hA2, mul_zpow, ← _root_.zpow_mul, mul_left_comm]
    cases pos
    · have h1 : (-1 : Kˣ) ^ (-((N : ℤ) - 1)) = (-1) ^ ((N : ℤ) - 1) := by
        rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_neg, inv_one]
      simp only [Bool.false_eq_true, if_false, _root_.inv_zpow', ← _root_.zpow_add, h1]
      congr 2
      ring
    · simp only [if_true, ← _root_.zpow_add]
      congr 2 <;> ring
  have hex : ∀ a : Fin N, ∃ e, loopMatrix A pos M e e = ((loopScalar A pos N : Kˣ) : K) := by
    intro a
    have ha := a.isLt
    cases pos
    · refine ⟨⟨0, by omega⟩, hend _ (fun x => ?_) ?_⟩
      · simp only [hM, irreducible, Bool.false_eq_true, if_false]
        omega
      · simp [hM, irreducible]
    · refine ⟨⟨N - 1, by omega⟩, hend _ (fun x => ?_) ?_⟩
      · have := x.isLt
        simp only [hM, irreducible, if_true]
        omega
      · simp only [hM, irreducible, if_true]
        omega
  ext a b
  rw [Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hab
  · subst hab
    obtain ⟨e, he⟩ := hex a
    rw [hconst a e, he]
  · exact hoff a b hab

/-- A loop on a sum of irreducible modules. -/
theorem loopMatrix_sum {S : Type*} [Fintype S] [DecidableEq S]
    (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (pos : Bool) (d : S → ℕ) :
    loopMatrix A pos (WeightModule.sum fun s => irreducible A (d s)) =
      diagonal fun p => ((loopScalar A pos (d p.1) : Kˣ) : K) := by
  ext ⟨s, a⟩ ⟨t, b⟩
  set L := fun s => irreducible A (d s)
  have hzero : ∀ u (x : Fin (d u)), ¬ (s = u ∧ u = t) →
      crossingMatrix A pos (WeightModule.sum L) (⟨s, a⟩, ⟨u, x⟩) (⟨t, b⟩, ⟨u, x⟩) = 0 := by
    intro u x h
    cases pos
    · simp only [crossingMatrix, Matrix.of_apply, Bool.false_eq_true, if_false]
      rw [braiding_sum A false L L t u u s, dif_neg fun h' => h ⟨h'.2, h'.1⟩]
    · simp only [crossingMatrix, Matrix.of_apply, if_true]
      rw [braiding_sum A true L L u s t u, dif_neg h]
  rw [loopMatrix, Matrix.of_apply, Fintype.sum_sigma]
  by_cases hst : s = t
  · subst hst
    rw [sum_eq_single s (fun u _ hu => sum_eq_zero fun x _ => by
      rw [hzero u x fun h => hu h.2, zero_mul]) (by simp)]
    have hs : ∀ x, crossingMatrix A pos (WeightModule.sum L) (⟨s, a⟩, ⟨s, x⟩) (⟨s, b⟩, ⟨s, x⟩) =
        crossingMatrix A pos (L s) (a, x) (b, x) := fun x => by
      cases pos
      · simp only [crossingMatrix, Matrix.of_apply, Bool.false_eq_true, if_false]
        rw [braiding_sum A false L L s s s s, dif_pos ⟨rfl, rfl⟩]
      · simp only [crossingMatrix, Matrix.of_apply, if_true]
        rw [braiding_sum A true L L s s s s, dif_pos ⟨rfl, rfl⟩]
    have h := congrFun₂ (loopMatrix_irreducible hA pos (d s)) a b
    rw [loopMatrix, Matrix.of_apply, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero] at h
    simp only [hs]
    refine h.trans ?_
    rw [diagonal_apply]
    exact if_congr (by simp) rfl rfl
  · rw [diagonal_apply_ne _ fun h => hst (congrArg Sigma.fst h)]
    refine sum_eq_zero fun u _ => sum_eq_zero fun x _ => ?_
    rw [hzero u x fun h => hst (h.1.trans h.2), zero_mul]

/-- A loop that is a scalar on a module is the same scalar on an isomorphic module. -/
theorem loopMatrix_eq_smul {M : WeightModule K ι} {N : WeightModule K κ} {g : Matrix ι κ K}
    {f : Matrix κ ι K} {pos : Bool} (hgf : g * f = 1) (hfg : f * g = 1)
    (hC : crossingMatrix A pos M * (g ⊗ₖ g) = (g ⊗ₖ g) * crossingMatrix A pos N)
    (hμ : (diagonal fun i => (((-A ^ 2) ^ (-M.wt i) : Kˣ) : K)) * g =
      g * diagonal fun j => (((-A ^ 2) ^ (-N.wt j) : Kˣ) : K)) {θ : K}
    (hN : loopMatrix A pos N = θ • 1) : loopMatrix A pos M = θ • 1 := by
  let e := (Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)
  let e' := (Pi.basisFun K κ).tensorProduct (Pi.basisFun K κ)
  have hX := LinearMap.toMatrix_toLin e e (crossingMatrix A pos M)
  have hY := LinearMap.toMatrix_toLin e' e' (crossingMatrix A pos N)
  let u := Matrix.toLin (Pi.basisFun K κ) (Pi.basisFun K ι) g
  let v := Matrix.toLin (Pi.basisFun K ι) (Pi.basisFun K κ) f
  let G := (closingEquiv A N).toLinearMap
  have hu : LinearMap.toMatrix (Pi.basisFun K κ) (Pi.basisFun K ι) u = g :=
    LinearMap.toMatrix_toLin _ _ g
  have hv : LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K κ) v = f :=
    LinearMap.toMatrix_toLin _ _ f
  have hvu : v ∘ₗ u = LinearMap.id := by
    rw [← Matrix.toLin_mul, hfg, Matrix.toLin_one]
  have hXY : Matrix.toLin e e (crossingMatrix A pos M) ∘ₗ TensorProduct.map u u =
      TensorProduct.map u u ∘ₗ Matrix.toLin e' e' (crossingMatrix A pos N) := by
    refine (LinearMap.toMatrix e' e).injective ?_
    rw [LinearMap.toMatrix_comp e' e e, LinearMap.toMatrix_comp e' e' e, hX, hY,
      TensorProduct.toMatrix_map, hu, hC]
  have hG : u ∘ₗ G ∘ₗ v = (closingEquiv A M).toLinearMap := by
    refine (LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι)).injective ?_
    rw [LinearMap.toMatrix_comp _ (Pi.basisFun K κ), LinearMap.toMatrix_comp _ (Pi.basisFun K κ),
      hu, hv, toMatrix_closingEquiv, toMatrix_closingEquiv, ← Matrix.mul_assoc, ← hμ,
      Matrix.mul_assoc, hgf, Matrix.mul_one]
  have hT : YangBaxter.partialTraceRight K (κ → K) (κ → K)
      (Matrix.toLin e' e' (crossingMatrix A pos N) ∘ₗ LinearMap.lTensor (κ → K) G) = θ • 1 := by
    refine (LinearMap.toMatrix (Pi.basisFun K κ) (Pi.basisFun K κ)).injective ?_
    rw [map_smul, LinearMap.toMatrix_one, ← hN, ← toMatrix_partialTrace hY,
      OpenStrand.partialTrace_eq_partialTraceRight]
    rfl
  have h := Export.partialTraceRight_retract hvu hvu hXY G G hT
  rw [hG] at h
  rw [← toMatrix_partialTrace hX, OpenStrand.partialTrace_eq_partialTraceRight,
    ← LinearMap.toMatrix_one (Pi.basisFun K ι), ← map_smul]
  congr 1
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun h ((closingEquiv A M).symm x)
  rw [Module.End.mul_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply] at hx
  exact hx

/-- The crossing commutes with the closing weights of its two strands. -/
theorem commute_crossingEquiv_map (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) (M : WeightModule K ι) :
    Commute (crossingEquiv hA M).toLinearMap
      (TensorProduct.map (closingEquiv A M).toLinearMap (closingEquiv A M).toLinearMap) := by
  let e := (Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)
  refine (LinearMap.toMatrix e e).injective ?_
  rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, toMatrix_crossingEquiv,
    TensorProduct.toMatrix_map, toMatrix_closingEquiv, diagonal_kronecker_diagonal]
  ext x y
  rw [mul_diagonal, diagonal_mul, mul_comm]
  by_cases h : crossingMatrix A true M x y = 0
  · rw [h, mul_zero, mul_zero]
  · have hw := wt_eq_of_crossingMatrix_ne_zero h
    simp only [pairModule, WeightModule.reindex, tensor, Function.comp_apply, Equiv.prodComm_symm,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at hw
    congr 1
    rw [← Units.val_mul, ← Units.val_mul, ← _root_.zpow_add, ← _root_.zpow_add]
    congr 2
    omega

/-- The enhanced Yang–Baxter operator of a module of quantum `sl₂` on which the loops of both signs
are scalars: the crossing with the closing weights. -/
def enhancedOperator [Nonempty ι] (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {M : WeightModule K ι}
    (hM : M.HasCommutatorRelation A) {a b : Kˣ}
    (hpos : loopMatrix A true M = ((a * b : Kˣ) : K) • 1)
    (hneg : loopMatrix A false M = ((a⁻¹ * b : Kˣ) : K) • 1) :
    EnhancedYangBaxterOperator K (ι → K) where
  R := crossingEquiv hA M
  μ := closingEquiv A M
  a := a
  b := b
  yangBaxter := isYangBaxter_crossingEquiv hA hM
  commute_map_μ := commute_crossingEquiv_map hA M
  partialTrace_R := (LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι)).injective <| by
    rw [toMatrix_partialTrace (toMatrix_crossingEquiv hA M), hpos, map_smul,
      LinearMap.toMatrix_one]
  partialTrace_R_symm := (LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι)).injective <| by
    rw [toMatrix_partialTrace (toMatrix_crossingEquiv_symm hA M), hneg, map_smul,
      LinearMap.toMatrix_one]

/-- A matrix that intertwines two others in one direction has an inverse that does so in the other
direction. -/
theorem mul_eq_mul_of_inverse {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {g : Matrix α β K} {f : Matrix β α K} (hgf : g * f = 1) (hfg : f * g = 1) {X : Matrix α α K}
    {Y : Matrix β β K} (h : X * g = g * Y) : Y * f = f * X := by
  rw [← Matrix.one_mul (Y * f), ← hfg, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← h,
    Matrix.mul_assoc, hgf, Matrix.mul_one]

/-- Isomorphic modules have the same loops, when these are scalars. -/
theorem loopMatrix_eq_smul_iff {M : WeightModule K ι} {N : WeightModule K κ} (h : Isomorphic N M)
    (pos : Bool) (θ : K) : loopMatrix A pos M = θ • 1 ↔ loopMatrix A pos N = θ • 1 := by
  obtain ⟨g, f, hg, hgf, hfg⟩ := h
  have hC := crossingMatrix_mul_kronecker A hg pos
  have hμ : (diagonal fun i => (((-A ^ 2) ^ (-M.wt i) : Kˣ) : K)) * g =
      g * diagonal fun j => (((-A ^ 2) ^ (-N.wt j) : Kˣ) : K) := by
    ext i j
    rw [diagonal_mul, mul_diagonal, mul_comm]
    by_cases hij : g i j = 0
    · rw [hij, zero_mul, zero_mul]
    · rw [hg.1 i j hij]
  have hgf' : (g ⊗ₖ g) * (f ⊗ₖ f) = 1 := by rw [← mul_kronecker_mul, hgf, one_kronecker_one]
  have hfg' : (f ⊗ₖ f) * (g ⊗ₖ g) = 1 := by rw [← mul_kronecker_mul, hfg, one_kronecker_one]
  exact ⟨loopMatrix_eq_smul hfg hgf (mul_eq_mul_of_inverse hgf' hfg' hC)
    (mul_eq_mul_of_inverse hgf hfg hμ), loopMatrix_eq_smul hgf hfg hC hμ⟩

/-- The factors of the loops tell the dimensions of the irreducible modules apart. -/
theorem loopScalar_injective (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {m n : ℕ}
    (h : loopScalar A true m = loopScalar A true n) : m = n := by
  have hs : ∀ k : ℕ, loopScalar A true k ^ (2 : ℤ) = A ^ (2 * ((k : ℤ) ^ 2 - 1)) := fun k => by
    rw [loopScalar, if_pos rfl, mul_zpow, ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm _ (2 : ℤ),
      mul_comm _ (2 : ℤ), _root_.zpow_mul (-1 : Kˣ), zpow_ofNat, neg_one_sq, _root_.one_zpow,
      one_mul]
  have hinj : Function.Injective fun k : ℤ => A ^ k := by
    rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨k, hk, hk1⟩
    exact hA k hk.ne' (by rw [← Units.val_pow_eq_pow_val, hk1, Units.val_one])
  have h2 := hinj ((hs m).symm.trans ((congrArg (· ^ (2 : ℤ)) h).trans (hs n)))
  have h3 : (m : ℤ) ^ 2 = (n : ℤ) ^ 2 := by omega
  exact_mod_cast pow_left_injective two_ne_zero (by exact_mod_cast h3 : m ^ 2 = n ^ 2)

/-- **Enhancements of the crossing.** The crossing and the closing weights of a sum of irreducible
modules belong to an enhanced Yang–Baxter operator exactly when all summands have the same
dimension. -/
theorem exists_enhancedOperator_iff [Nonempty ι] (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    {M : WeightModule K ι} (hM : M.HasCommutatorRelation A) {T : Type*} [Fintype T]
    [DecidableEq T] {d : T → ℕ} (hd : ∀ t, d t ≠ 0)
    (h : Isomorphic (WeightModule.sum fun t => irreducible A (d t)) M) :
    (∃ S : EnhancedYangBaxterOperator K (ι → K),
      S.R = crossingEquiv hA M ∧ S.μ = closingEquiv A M) ↔ ∀ s t, d s = d t := by
  constructor
  · rintro ⟨S, hR, hμ⟩ s t
    have h1 := congrArg (LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι)) S.partialTrace_R
    rw [hR, hμ, toMatrix_partialTrace (toMatrix_crossingEquiv hA M), map_smul,
      LinearMap.toMatrix_one, loopMatrix_eq_smul_iff h, loopMatrix_sum hA] at h1
    have h2 : ∀ u, ((loopScalar A true (d u) : Kˣ) : K) = ((S.a * S.b : Kˣ) : K) := fun u => by
      have := congrFun₂ h1 ⟨u, ⟨0, Nat.pos_of_ne_zero (hd u)⟩⟩ ⟨u, ⟨0, Nat.pos_of_ne_zero (hd u)⟩⟩
      rwa [diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this
    exact loopScalar_injective hA (Units.ext ((h2 s).trans (h2 t).symm))
  · intro hst
    obtain ⟨N, hN⟩ : ∃ N, ∀ t, d t = N := by
      rcases isEmpty_or_nonempty T with hT | ⟨⟨t⟩⟩
      · exact ⟨0, fun t => hT.elim t⟩
      · exact ⟨d t, fun s => hst s t⟩
    have hl : ∀ pos, loopMatrix A pos M = ((loopScalar A pos N : Kˣ) : K) • 1 := fun pos => by
      rw [loopMatrix_eq_smul_iff h, loopMatrix_sum hA]
      simp only [hN, smul_one_eq_diagonal]
    exact ⟨enhancedOperator hA hM (a := loopScalar A true N) (b := 1) (by rw [hl, mul_one])
      (by rw [hl, mul_one, loopScalar_false]), rfl, rfl⟩

/-- An automorphism whose tensor powers have the matrices of the closing weights is given by these
weights. -/
theorem eq_closingEquiv {M : WeightModule K ι} {μ : (ι → K) ≃ₗ[K] (ι → K)}
    (h : closingMatrix A M 0 = LinearMap.toMatrix (labelBasis K ι 1) (labelBasis K ι 1)
      (PiTensorProduct.map fun _ => μ.toLinearMap)) : μ = closingEquiv A M := by
  have hentry : ∀ (ν : (ι → K) ≃ₗ[K] (ι → K)) (a b : ι),
      LinearMap.toMatrix (labelBasis K ι 1) (labelBasis K ι 1)
        (PiTensorProduct.map fun _ => ν.toLinearMap) (fun _ => a) (fun _ => b) =
          LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) ν.toLinearMap a b := by
    intro ν a b
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, labelBasis,
      Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
      Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_one]
  refine LinearEquiv.toLinearMap_injective
    ((LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι)).injective (Matrix.ext fun a b => ?_))
  rw [← hentry, ← h, closingMatrix_eq_toMatrix, hentry]

/-- **The closing matrix.** For a sum of irreducible modules of quantum `sl₂` the matrices that
close braids are the tensor powers of the enhancement of an enhanced Yang–Baxter operator with the
crossing of the module as its `R`-matrix exactly when all summands have the same dimension. -/
theorem exists_closingMatrix_eq_iff [Nonempty ι] (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    {M : WeightModule K ι} (hM : M.HasCommutatorRelation A) {T : Type*} [Fintype T]
    [DecidableEq T] {d : T → ℕ} (hd : ∀ t, d t ≠ 0)
    (h : Isomorphic (WeightModule.sum fun t => irreducible A (d t)) M) :
    (∃ S : EnhancedYangBaxterOperator K (ι → K), S.R = crossingEquiv hA M ∧
      ∀ m, closingMatrix A M m = LinearMap.toMatrix (labelBasis K ι (m + 1))
        (labelBasis K ι (m + 1)) (PiTensorProduct.map fun _ => S.μ.toLinearMap)) ↔
      ∀ s t, d s = d t := by
  rw [← exists_enhancedOperator_iff hA hM hd h]
  refine exists_congr fun S => and_congr_right fun _ => ⟨fun hS => eq_closingEquiv (hS 0), ?_⟩
  rintro hμ m
  rw [hμ, closingMatrix_eq_toMatrix]

end Published3.Links.EnhancedOperator

end
