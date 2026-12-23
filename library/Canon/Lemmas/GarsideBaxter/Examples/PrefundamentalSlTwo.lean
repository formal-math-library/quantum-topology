/-
The positive prefundamental modules of the Borel algebra of quantum affine sl(2).
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules
import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.GarsideBaxter.Examples.BorelTwistSlTwo

/-!
# The positive prefundamental modules for `sl(2)`

For `q` not a root of unity and `b ≠ 0` the space with basis `δ_j`, `j ≥ 0`, is a module over the
Borel algebra with `k δ_j = v^(-2j) δ_j`, `e_0 δ_j = b δ_(j+1)` and
`e δ_(j+1) = -[j+1] v^j / (v - v⁻¹) δ_j`: it is the limit at `μ = 0` of evaluation Verma modules
of weight `μ` at `b μ²`, with `k` rescaled by `μ⁻¹`.

## Main definitions

* `GarsideBaxter.SlTwo.prefundamentalRep`: the module.

## Main statements

* `GarsideBaxter.SlTwo.prefundamentalRep_phi`: every basis vector has a constant multiple of
  `1 - b z` as its ℓ-weight;
* `GarsideBaxter.SlTwo.prefundamental_isSimpleOfLWeight`, `prefundamental_isCategoryO`.
-/

open QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter.SlTwo

open QuantumGroup.CartanDatum (slTwo)

variable (q : ℂˣ)

/-- The coefficient of `e` at the parameter `μ`; at `μ = 0` it is `-[j+1] v^j / (v - v⁻¹)`. -/
noncomputable def raiseCoeff (μ : ℂ) (j : ℕ) : ℂ :=
  qInt (qPow slTwo q 0) ((j : ℤ) + 1) *
    (μ ^ 2 * ((qPow slTwo q 0 ^ (-(j : ℤ)) : ℂˣ) : ℂ) - ((qPow slTwo q 0 ^ (j : ℤ) : ℂˣ) : ℂ)) *
      ((qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ))⁻¹

/-- The operators of the family with parameters `s`, the eigenvalue of `k` at the top, and `μ`. -/
noncomputable def familyOp (b : ℂ) (s : ℂˣ) (μ : ℂ) : Letter → Module.End ℂ (ℕ →₀ ℂ)
  | .k t => Finsupp.lsum ℂ fun j : ℕ =>
      (((s * qPow slTwo q 0 ^ (-2 * (j : ℤ))) ^ (t : ℤ) : ℂˣ) : ℂ) • Finsupp.lsingle j
  | .e => Finsupp.lsum ℂ fun j : ℕ =>
      match j with
      | 0 => 0
      | j + 1 => raiseCoeff q μ j • Finsupp.lsingle j
  | .eZero => Finsupp.lsum ℂ fun j : ℕ => b • Finsupp.lsingle (j + 1)

/-- The action of the words. -/
noncomputable def familyWord (b : ℂ) (s : ℂˣ) (μ : ℂ) :
    FreeAlgebra ℂ Letter →ₐ[ℂ] Module.End ℂ (ℕ →₀ ℂ) :=
  FreeAlgebra.lift ℂ (familyOp q b s μ)

variable {q}

/-- The operator of `k` on a coordinate. -/
@[simp]
theorem familyOp_k_apply (b : ℂ) (s : ℂˣ) (μ : ℂ) (t : ℤˣ) (f : ℕ →₀ ℂ) (i : ℕ) :
    familyOp q b s μ (.k t) f i =
      (((s * qPow slTwo q 0 ^ (-2 * (i : ℤ))) ^ (t : ℤ) : ℂˣ) : ℂ) * f i := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single j c => rcases eq_or_ne j i with rfl | h <;> simp [familyOp, *]

/-- The operator of `e` on a coordinate. -/
@[simp]
theorem familyOp_e_apply (b : ℂ) (s : ℂˣ) (μ : ℂ) (f : ℕ →₀ ℂ) (i : ℕ) :
    familyOp q b s μ .e f i = raiseCoeff q μ i * f (i + 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single j c =>
    rcases j with _ | j
    · simp [familyOp]
    · rcases eq_or_ne j i with rfl | h <;> simp [familyOp, *]

/-- The operator of `e₀` has no coordinate zero. -/
@[simp]
theorem familyOp_eZero_zero (b : ℂ) (s : ℂˣ) (μ : ℂ) (f : ℕ →₀ ℂ) :
    familyOp q b s μ .eZero f 0 = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single j c => simp [familyOp]

/-- The operator of `e₀` on a positive coordinate. -/
@[simp]
theorem familyOp_eZero_succ (b : ℂ) (s : ℂˣ) (μ : ℂ) (f : ℕ →₀ ℂ) (i : ℕ) :
    familyOp q b s μ .eZero f (i + 1) = b * f i := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single j c => rcases eq_or_ne j i with rfl | h <;> simp [familyOp, *]

/-- The coordinates of a word depend on the parameters within any algebra of functions that
contains the parameters. -/
theorem familyWord_coord_mem {T : Type*} (𝒜 : Subalgebra ℂ (T → ℂ)) (b : ℂ) {s : T → ℂˣ}
    {μ : T → ℂ} (hs : ∀ t : ℤˣ, (fun x => ((s x ^ (t : ℤ) : ℂˣ) : ℂ)) ∈ 𝒜) (hμ : μ ∈ 𝒜)
    (w : FreeAlgebra ℂ Letter) :
    ∀ G : T → ℕ →₀ ℂ, (∀ i, (fun x => G x i) ∈ 𝒜) →
      ∀ i, (fun x => familyWord q b (s x) (μ x) w (G x) i) ∈ 𝒜 := by
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    intro G hG i
    simpa [Algebra.algebraMap_eq_smul_one, Pi.smul_def] using 𝒜.smul_mem (hG i) r
  | add w w' hw hw' =>
    intro G hG i
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply]
    exact 𝒜.add_mem (hw G hG i) (hw' G hG i)
  | mul w w' hw hw' =>
    intro G hG i
    simp only [map_mul, Module.End.mul_apply]
    exact hw _ (hw' G hG) i
  | grade1 y =>
    intro G hG i
    simp only [familyWord, FreeAlgebra.lift_ι_apply]
    cases y with
    | k t =>
      simp only [familyOp_k_apply, mul_zpow, Units.val_mul]
      exact 𝒜.mul_mem (𝒜.mul_mem (hs t) (𝒜.algebraMap_mem _)) (hG i)
    | e =>
      simp only [familyOp_e_apply, raiseCoeff, pow_two]
      exact 𝒜.mul_mem (𝒜.mul_mem (𝒜.mul_mem (𝒜.algebraMap_mem _)
        (𝒜.sub_mem (𝒜.mul_mem (𝒜.mul_mem hμ hμ) (𝒜.algebraMap_mem _))
          (𝒜.algebraMap_mem _))) (𝒜.algebraMap_mem _)) (hG (i + 1))
    | eZero =>
      rcases i with _ | i
      · simp only [familyOp_eZero_zero]
        exact 𝒜.zero_mem
      · simp only [familyOp_eZero_succ]
        exact 𝒜.mul_mem (𝒜.algebraMap_mem _) (hG i)

/-- The scaled restriction `δ_j ↦ μ^j δ_j` to `{0, …, n}` at `μ = v ^ n`. -/
noncomputable def gauge (q : ℂˣ) (n : ℕ) : (ℕ →₀ ℂ) →ₗ[ℂ] Fin (n + 1) → ℂ where
  toFun f i := ((qPow slTwo q 0 ^ n : ℂˣ) : ℂ) ^ (i : ℕ) * f i
  map_add' f g := by funext i; simp [mul_add]
  map_smul' c f := by funext i; simp [mul_left_comm]

variable (hv : (qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ) ≠ 0)

/-- The family at `μ = v ^ n`, `s = v ^ (l + n)` maps to a rescaled truncated Verma module. -/
theorem gauge_familyWord (b : ℂˣ) (l n : ℕ) (w : FreeAlgebra ℂ Letter) :
    ∀ f, truncRep hv n (b * (qPow slTwo q 0 ^ n) ^ 2)
        (affineWord q (twist (qPow slTwo q 0 ^ l) w)) (gauge q n f) =
      gauge q n (familyWord q b (qPow slTwo q 0 ^ (l + n))
        ((qPow slTwo q 0 ^ n : ℂˣ) : ℂ) w f) := by
  induction w using FreeAlgebra.induction with
  | grade0 r => intro f; simp [Algebra.algebraMap_eq_smul_one]
  | add w w' hw hw' => intro f; simp [hw, hw']
  | mul w w' hw hw' => intro f; simp [hw', hw]
  | grade1 y =>
    intro f
    set m : ℂˣ := qPow slTwo q 0 ^ n with hm
    have hg : gauge q n f = restrictFirst n fun i => (m : ℂ) ^ i * f i := rfl
    rw [hg]
    cases y with
    | k t =>
      simp only [twist, affineWord, affineLetter, FreeAlgebra.lift_ι_apply, map_smul,
        LinearMap.smul_apply, truncRep_restrictFirst, QuantumAffine.k, freeK, vermaRep_mk_ι]
      funext i
      simp [gauge, familyWord, vermaGen, vermaWeight, pow_add, mul_zpow, ← hm]
      ring
    | e =>
      simp only [twist, affineWord, affineLetter, FreeAlgebra.lift_ι_apply,
        truncRep_restrictFirst, x, freeX, vermaRep_mk_ι]
      funext i
      have hc : (m : ℂ) * vermaCoeff slTwo q m i = raiseCoeff q m i := by
        simp only [vermaCoeff, raiseCoeff, Units.val_mul, Units.val_inv_eq_inv_val]
        field_simp
      simp [gauge, familyWord, vermaGen, vermaRaise, ← hm, ← hc, pow_succ]
      ring
    | eZero =>
      simp only [twist, affineWord, affineLetter, FreeAlgebra.lift_ι_apply,
        truncRep_restrictFirst, eZero_slTwo, map_mul, Module.End.mul_apply, x, freeX,
        QuantumAffine.k, freeK, vermaRep_mk_ι]
      funext i
      rcases i with ⟨_ | i, hi⟩
      · simp [gauge, familyWord, vermaGen, vermaLower]
      · simp [gauge, familyWord, vermaGen, vermaLower, vermaPoint, vermaWeight, ← hm, pow_succ,
          Units.val_zpow_eq_zpow_val, neg_mul, zpow_neg]
        field_simp

/-- A polynomial in `s` and `s⁻¹` vanishing at the high powers of `v` is zero. -/
theorem eq_zero_of_laurent {f : ℂˣ → ℂ}
    (hf : f ∈ Algebra.adjoin ℂ {Units.val, fun s : ℂˣ => ((s⁻¹ : ℂˣ) : ℂ)}) {v : ℂˣ}
    (hv : ¬ IsOfFinOrder v) (n : ℕ) (h : ∀ m, f (v ^ (m + n)) = 0) : f = 0 := by
  obtain ⟨N, P, hP⟩ : ∃ (N : ℕ) (P : Polynomial ℂ), ∀ s : ℂˣ,
      (s : ℂ) ^ N * f s = P.eval (s : ℂ) := by
    clear h
    induction hf using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact ⟨0, Polynomial.X, fun s => by simp⟩
      · exact ⟨1, 1, fun s => by simp⟩
    | algebraMap r => exact ⟨0, Polynomial.C r, fun s => by simp⟩
    | add g g' _ _ hg hg' =>
      obtain ⟨N, P, hP⟩ := hg
      obtain ⟨N', P', hP'⟩ := hg'
      refine ⟨N + N', Polynomial.X ^ N' * P + Polynomial.X ^ N * P', fun s => ?_⟩
      simp [← hP, ← hP', pow_add]
      ring
    | mul g g' _ _ hg hg' =>
      obtain ⟨N, P, hP⟩ := hg
      obtain ⟨N', P', hP'⟩ := hg'
      refine ⟨N + N', P * P', fun s => ?_⟩
      simp [← hP, ← hP', pow_add]
      ring
  have hinj : Function.Injective fun m : ℕ => ((v ^ (m + n) : ℂˣ) : ℂ) := fun m m' e => by
    simpa using injective_pow_iff_not_isOfFinOrder.2 hv (Units.ext e)
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot _
    ((Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨m, rfl⟩
      change P.eval _ = 0
      rw [← hP, h, mul_zero]))
  funext s
  simpa [hP0, s.ne_zero] using hP s

variable (hq : ¬ IsOfFinOrder q)

include hq in
/-- `v` is no root of unity. -/
theorem qPow_not_isOfFinOrder : ¬ IsOfFinOrder (qPow slTwo q 0) :=
  fun h => hq (h.of_pow (CartanDatum.slTwo.d_pos 0).ne')

include hq in
/-- `v - v⁻¹ ≠ 0`. -/
theorem qPow_sub_inv_ne_zero : (qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ) ≠ 0 := fun h =>
  qPow_not_isOfFinOrder hq (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by
    rw [pow_two]; nth_rw 2 [Units.ext (sub_eq_zero.1 h)]; exact mul_inv_cancel _⟩)

include hq in
/-- The integers `[m]` are nonzero for `m ≠ 0`. -/
theorem qInt_qPow_ne_zero {m : ℤ} (hm : m ≠ 0) : qInt (qPow slTwo q 0) m ≠ 0 := by
  intro h
  have h1 := sub_inv_mul_qInt (qPow slTwo q 0) m
  rw [h, mul_zero, eq_comm, sub_eq_zero, Units.val_inj] at h1
  have h2 : qPow slTwo q 0 ^ (m + m) = 1 := by
    rw [zpow_add]
    nth_rw 1 [h1]
    rw [← zpow_add, neg_add_cancel, zpow_zero]
  exact qPow_not_isOfFinOrder hq (isOfFinOrder_iff_zpow_eq_one.2 ⟨m + m, by omega, h2⟩)

/-- A word vanishing in the Borel algebra is zero in the limit. -/
theorem familyWord_eq_zero (hq : ¬ IsOfFinOrder q) (b : ℂˣ) {w : FreeAlgebra ℂ Letter}
    (hw : borelWord q w = 0) : familyWord q b 1 0 w = 0 := by
  have hv := qPow_sub_inv_ne_zero hq
  have hvo := qPow_not_isOfFinOrder hq
  refine LinearMap.ext fun f => Finsupp.ext fun i => ?_
  rw [LinearMap.zero_apply, Finsupp.zero_apply]
  have key : ∀ n, i ≤ n → familyWord q b 1 ((qPow slTwo q 0 ^ n : ℂˣ) : ℂ) w f i = 0 := by
    intro n hn
    have h0 : (fun s : ℂˣ => familyWord q (b : ℂ) s ((qPow slTwo q 0 ^ n : ℂˣ) : ℂ) w f i) = 0 := by
      refine eq_zero_of_laurent ?_ hvo n fun l => ?_
      · refine familyWord_coord_mem (s := fun s : ℂˣ => s)
          (μ := fun _ => ((qPow slTwo q 0 ^ n : ℂˣ) : ℂ)) _ _ (fun t => ?_)
          (Subalgebra.algebraMap_mem _ ((qPow slTwo q 0 ^ n : ℂˣ) : ℂ)) w (fun _ => f)
          (fun j => Subalgebra.algebraMap_mem _ (f j)) i
        rcases Int.units_eq_one_or t with rfl | rfl
        · simp only [Units.val_one, zpow_one]
          exact Algebra.subset_adjoin (Set.mem_insert _ _)
        · simp only [Units.val_neg, Units.val_one, zpow_neg_one]
          exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
      · have h1 := congrFun (gauge_familyWord hv b l n w f) ⟨i, Nat.lt_succ_of_le hn⟩
        rw [truncRep_twist_eq_zero hv hq hw, LinearMap.zero_apply, Pi.zero_apply] at h1
        simpa [gauge] using h1.symm
    exact congrFun h0 1
  obtain ⟨P, hP⟩ : (fun μ : ℂ => familyWord q (b : ℂ) 1 μ w f i) ∈
      (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).range :=
    familyWord_coord_mem (s := fun _ : ℂ => (1 : ℂˣ)) (μ := fun μ : ℂ => μ)
      (Polynomial.aeval (R := ℂ) (id : ℂ → ℂ)).range _
      (fun t => ⟨1, by ext; simp⟩) ⟨Polynomial.X, by simp; rfl⟩ w (fun _ => f)
      (fun j => Subalgebra.algebraMap_mem _ (f j)) i
  have hev : ∀ μ : ℂ, familyWord q b 1 μ w f i = P.eval μ := fun μ => by
    simpa [Polynomial.aeval_pi_apply₂] using (congrFun hP μ).symm
  have hinj : Function.Injective fun m : ℕ => ((qPow slTwo q 0 ^ (m + i) : ℂˣ) : ℂ) :=
    fun m m' e => by
    simpa using injective_pow_iff_not_isOfFinOrder.2 hvo (Units.ext e)
  rw [hev, Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨m, rfl⟩
      exact (hev _).symm.trans (key _ (Nat.le_add_left ..)))), Polynomial.eval_zero]

include hq in
/-- Words with the same value in the Borel algebra act alike in the limit. -/
theorem familyWord_congr (b : ℂˣ) {w w' : FreeAlgebra ℂ Letter}
    (h : borelWord q w = borelWord q w') : familyWord q b 1 0 w = familyWord q b 1 0 w' := by
  have h0 := familyWord_eq_zero hq b (w := w + (-1 : ℂ) • w') (by
    rw [map_add, map_smul, h, neg_one_smul, add_neg_cancel])
  rw [map_add, map_smul] at h0
  refine LinearMap.ext fun f => ?_
  have h1 := LinearMap.congr_fun h0 f
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h1
  simpa [add_neg_eq_zero] using h1

/-- The positive prefundamental module of point `b`. -/
noncomputable def prefundamentalRep (b : ℂˣ) : borel slTwo q →ₐ[ℂ] Module.End ℂ (ℕ →₀ ℂ) :=
  AlgHom.ofLinearMap
    { toFun := fun x => familyWord q b 1 0 (Function.surjInv (borelWord_surjective q) x)
      map_add' := fun x y => by
        rw [← map_add]
        exact familyWord_congr hq b (by simp [Function.surjInv_eq (borelWord_surjective q)])
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← map_smul]
        exact familyWord_congr hq b (by simp [Function.surjInv_eq (borelWord_surjective q)]) }
    (by
      change familyWord q b 1 0 _ = 1
      rw [← map_one (familyWord q (b : ℂ) 1 0)]
      exact familyWord_congr hq b (by simp [Function.surjInv_eq (borelWord_surjective q)]))
    (fun x y => by
      change familyWord q b 1 0 _ = familyWord q b 1 0 _ * familyWord q b 1 0 _
      rw [← map_mul]
      exact familyWord_congr hq b (by simp [Function.surjInv_eq (borelWord_surjective q)]))

/-- Its values on words. -/
theorem prefundamentalRep_borelWord (b : ℂˣ) (w : FreeAlgebra ℂ Letter) :
    prefundamentalRep hq b (borelWord q w) = familyWord q b 1 0 w := by
  change familyWord q b 1 0 _ = _
  exact familyWord_congr hq b (by simp [Function.surjInv_eq (borelWord_surjective q)])

/-- The value at `k^{±1}`. -/
theorem prefundamentalRep_k (b : ℂˣ) (t : ℤˣ) (i : Fin 1) :
    prefundamentalRep hq b (Borel.k slTwo q t i) = familyOp q b 1 0 (.k t) := by
  rw [Fin.eq_zero i, show Borel.k slTwo q t 0 = borelWord q (FreeAlgebra.ι ℂ (.k t)) from
    Subtype.ext (by simp [borelWord, affineLetter, Borel.k]), prefundamentalRep_borelWord,
    familyWord, FreeAlgebra.lift_ι_apply]

/-- The value at `e`. -/
theorem prefundamentalRep_e (b : ℂˣ) (i : Fin 1) :
    prefundamentalRep hq b (Borel.e slTwo q i) = familyOp q b 1 0 .e := by
  rw [Fin.eq_zero i, show Borel.e slTwo q 0 = borelWord q (FreeAlgebra.ι ℂ .e) from
    Subtype.ext (by simp [borelWord, affineLetter, Borel.e]), prefundamentalRep_borelWord,
    familyWord, FreeAlgebra.lift_ι_apply]

/-- The value at `e_0`. -/
theorem prefundamentalRep_eZero (b : ℂˣ)
    (h : toLoop slTwo q (eZero slTwo q [] 0) ∈ borel slTwo q) :
    prefundamentalRep hq b ⟨_, h⟩ = familyOp q b 1 0 .eZero := by
  rw [show (⟨_, h⟩ : borel slTwo q) = borelWord q (FreeAlgebra.ι ℂ .eZero) from
    Subtype.ext (by simp [borelWord, affineLetter]), prefundamentalRep_borelWord,
    familyWord, FreeAlgebra.lift_ι_apply]

/-- The values on elements of the loop algebra that lie in the Borel algebra. -/
def HasValue (b : ℂˣ) (u : QuantumLoop slTwo q) (f : Module.End ℂ (ℕ →₀ ℂ)) : Prop :=
  ∃ h : u ∈ borel slTwo q, prefundamentalRep hq b ⟨u, h⟩ = f

/-- Products. -/
theorem HasValue.mul {b : ℂˣ} {u u' : QuantumLoop slTwo q} {f f' : Module.End ℂ (ℕ →₀ ℂ)}
    (h : HasValue hq b u f) (h' : HasValue hq b u' f') : HasValue hq b (u * u') (f * f') := by
  obtain ⟨hu, rfl⟩ := h
  obtain ⟨hu', rfl⟩ := h'
  exact ⟨mul_mem hu hu', map_mul (prefundamentalRep hq b) ⟨u, hu⟩ ⟨u', hu'⟩⟩

/-- Differences. -/
theorem HasValue.sub {b : ℂˣ} {u u' : QuantumLoop slTwo q} {f f' : Module.End ℂ (ℕ →₀ ℂ)}
    (h : HasValue hq b u f) (h' : HasValue hq b u' f') : HasValue hq b (u - u') (f - f') := by
  obtain ⟨hu, rfl⟩ := h
  obtain ⟨hu', rfl⟩ := h'
  exact ⟨sub_mem hu hu', map_sub (prefundamentalRep hq b) ⟨u, hu⟩ ⟨u', hu'⟩⟩

/-- Multiples. -/
theorem HasValue.smul {b : ℂˣ} {u : QuantumLoop slTwo q} {f : Module.End ℂ (ℕ →₀ ℂ)} (c : ℂ)
    (h : HasValue hq b u f) : HasValue hq b (c • u) (c • f) := by
  obtain ⟨hu, rfl⟩ := h
  exact ⟨Subalgebra.smul_mem _ hu c, map_smul (prefundamentalRep hq b) c ⟨u, hu⟩⟩

include hq in
/-- `[j+1] v^(-j) - [j] v^(1-j) = v^(-2j)`. -/
theorem qInt_step (j : ℕ) :
    qInt (qPow slTwo q 0) ((j : ℤ) + 1) * ((qPow slTwo q 0 ^ (-(j : ℤ)) : ℂˣ) : ℂ) -
      qInt (qPow slTwo q 0) (j : ℤ) * ((qPow slTwo q 0 ^ (1 - (j : ℤ)) : ℂˣ) : ℂ) =
      ((qPow slTwo q 0 ^ (-2 * (j : ℤ)) : ℂˣ) : ℂ) := by
  refine mul_left_cancel₀ (qPow_sub_inv_ne_zero hq) ?_
  rw [mul_sub, ← mul_assoc, ← mul_assoc, sub_inv_mul_qInt, sub_inv_mul_qInt]
  simp only [zpow_sub, zpow_add, zpow_neg, neg_mul, Units.val_mul, Units.val_inv_eq_inv_val,
    zpow_natCast, zpow_one, two_mul]
  field_simp
  ring

include hq in
/-- `(v - v⁻¹) E_j v^(-2j) = -[j+1] v^(-j)` at `μ = 0`. -/
theorem sub_inv_mul_raiseCoeff (j : ℕ) :
    ((qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ)) * raiseCoeff q 0 j *
        ((qPow slTwo q 0 ^ (-2 * (j : ℤ)) : ℂˣ) : ℂ) =
      -(qInt (qPow slTwo q 0) ((j : ℤ) + 1) * ((qPow slTwo q 0 ^ (-(j : ℤ)) : ℂˣ) : ℂ)) := by
  rw [show -(j : ℤ) = (j : ℤ) + -2 * (j : ℤ) by ring, zpow_add, Units.val_mul, raiseCoeff,
    zero_pow two_ne_zero, zero_mul, zero_sub]
  have hc := qPow_sub_inv_ne_zero hq
  rw [mul_comm ((qPow slTwo q 0 : ℂ) - _) (_ * _ * _), inv_mul_cancel_right₀ hc]
  ring

/-- The value at `x^-_1 = e_0 k`: `δ_j ↦ b v^(-2j) δ_(j+1)`. -/
theorem hasValue_xMinus_one (b : ℂˣ) :
    HasValue hq b (toLoop slTwo q (x slTwo q (-1) 0 1))
      (familyOp q b 1 0 .eZero * familyOp q b 1 0 (.k 1)) := by
  have h0 : toLoop slTwo q (eZero slTwo q [] 0) ∈ borel slTwo q :=
    Algebra.subset_adjoin (Or.inr (Or.inr ⟨[], 0, isHighestRootPath_nil, rfl⟩))
  rw [show toLoop slTwo q (x slTwo q (-1) 0 1) =
      toLoop slTwo q (eZero slTwo q [] 0) * toLoop slTwo q (QuantumAffine.k slTwo q 1 0) by
    rw [← map_mul, eZero_slTwo, mul_assoc,
      show QuantumAffine.k slTwo q (-1) 0 * QuantumAffine.k slTwo q 1 0 = 1 by
        simpa using k_mul_k_neg (C := slTwo) (q := q) (-1) 0, mul_one]]
  exact HasValue.mul hq ⟨h0, prefundamentalRep_eZero hq b h0⟩
    ⟨(Borel.k slTwo q 1 0).2, prefundamentalRep_k hq b 1 0⟩

/-- The powers of `c^{1/2}` are `1` in the loop algebra. -/
theorem toLoop_mk_freeCPow (n : ℤ) : toLoop slTwo q (mk slTwo q (freeCPow n)) = 1 := by
  have h1 : toLoop slTwo q (cHalf slTwo q 1) = 1 := by
    rw [← map_one (toLoop slTwo q)]
    exact RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩
  have h2 : toLoop slTwo q (cHalf slTwo q (-1)) = 1 := by
    have h := congrArg (toLoop slTwo q) (mk_eq_of_rel (C := slTwo) (q := q)
      (u := freeC 1 * freeC (-1)) (v := 1) (.inl ⟨1, rfl, rfl⟩))
    rwa [map_mul, map_mul, map_one, map_one, show mk slTwo q (freeC 1) = cHalf slTwo q 1 from rfl,
      h1,
      one_mul] at h
  unfold freeCPow
  split_ifs
  · rw [map_pow, map_pow, show mk slTwo q (freeC 1) = cHalf slTwo q 1 from rfl, h1, one_pow]
  · rw [map_pow, map_pow, show mk slTwo q (freeC (-1)) = cHalf slTwo q (-1) from rfl, h2, one_pow]

/-- In the loop algebra `φ^+_{n+1}` is a multiple of the commutator of `x^+_0` and
`x^-_(n+1)`. -/
theorem toLoop_phi_succ (hv : (qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ) ≠ 0) (n : ℕ) :
    toLoop slTwo q (phi slTwo q 1 0 (n + 1 : ℕ)) =
      ((qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ)) •
        (toLoop slTwo q (x slTwo q 1 0 0) * toLoop slTwo q (x slTwo q (-1) 0 (n + 1 : ℕ)) -
          toLoop slTwo q (x slTwo q (-1) 0 (n + 1 : ℕ)) * toLoop slTwo q (x slTwo q 1 0 0)) := by
  have hrel := congrArg (toLoop slTwo q) (mk_eq_of_rel (C := slTwo) (q := q)
    (u := freeX 1 0 0 * freeX (-1) 0 (n + 1 : ℕ) - freeX (-1) 0 (n + 1 : ℕ) * freeX 1 0 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨0, 0, ((n + 1 : ℕ) : ℤ), rfl, rfl⟩))
  have hneg : freePhi slTwo q (-1) 0 ((n + 1 : ℕ) : ℤ) = 0 := by
    rw [freePhi, if_neg]
    push_cast
    simp
    omega
  simp only [map_sub, map_mul, map_smul, toLoop_mk_freeCPow, one_mul, zero_add] at hrel
  simp only [hneg, map_zero, sub_zero] at hrel
  rw [x, x, hrel, smul_smul, mul_inv_cancel₀ hv, one_smul]
  rfl

/-- In the loop algebra `[h_1, x^-_r]` is a multiple of `x^-_(r+1)`. -/
theorem toLoop_h_one_bracket (r : ℤ) :
    toLoop slTwo q (h slTwo q 0 ⟨1, one_ne_zero⟩) * toLoop slTwo q (x slTwo q (-1) 0 r) -
        toLoop slTwo q (x slTwo q (-1) 0 r) * toLoop slTwo q (h slTwo q 0 ⟨1, one_ne_zero⟩) =
      ((((-1 : ℤˣ) : ℤ) : ℂ) * ((1 : ℤ) : ℂ)⁻¹ * qInt (qPow slTwo q 0) (slTwo.cartan 0 0)) •
        toLoop slTwo q (x slTwo q (-1) 0 (1 + r)) := by
  have hrel := congrArg (toLoop slTwo q) (mk_eq_of_rel (C := slTwo) (q := q)
    (u := freeH 0 ⟨1, one_ne_zero⟩ * freeX (-1) 0 r - freeX (-1) 0 r * freeH 0 ⟨1, one_ne_zero⟩)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨-1, 0, 0, ⟨1, one_ne_zero⟩, r, rfl, rfl⟩))
  simp only [map_sub, map_mul, map_smul, toLoop_mk_freeCPow, one_mul] at hrel
  simpa [h, x] using hrel

/-- `φ^+_1` is `-b v^(-2j)` at `j`. -/
theorem hasValue_phi_one (b : ℂˣ) :
    HasValue hq b (toLoop slTwo q (phi slTwo q 1 0 (1 : ℕ)))
      (-(b : ℂ) • familyOp q b 1 0 (.k 1)) := by
  have hv := qPow_sub_inv_ne_zero hq
  have he : HasValue hq b (toLoop slTwo q (x slTwo q 1 0 0)) (familyOp q b 1 0 .e) :=
    ⟨(Borel.e slTwo q 0).2, prefundamentalRep_e hq b 0⟩
  have hx := hasValue_xMinus_one hq b
  obtain ⟨hm, hval⟩ := ((he.mul hq hx).sub hq (hx.mul hq he)).smul hq
    ((qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ))
  have hphi := toLoop_phi_succ hv 0
  rw [zero_add] at hphi
  rw [hphi]
  refine ⟨hm, hval.trans (LinearMap.ext fun f => Finsupp.ext fun i => ?_)⟩
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, Finsupp.smul_apply,
    Finsupp.sub_apply, familyOp_e_apply, familyOp_eZero_succ, familyOp_k_apply, smul_eq_mul,
    Units.val_one, zpow_one, one_mul]
  have hstep := qInt_step hq i
  have hE := sub_inv_mul_raiseCoeff hq i
  rcases i with _ | i
  · rw [familyOp_eZero_zero, sub_zero]
    simp at hstep hE ⊢
    linear_combination (b : ℂ) * f 0 * hE
  · have hE' := sub_inv_mul_raiseCoeff hq i
    rw [familyOp_eZero_succ, familyOp_k_apply, familyOp_e_apply]
    simp only [Units.val_one, zpow_one, one_mul]
    rw [show (1 - ((i + 1 : ℕ) : ℤ)) = -(i : ℤ) by push_cast; ring] at hstep
    rw [show ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 by push_cast; ring] at hstep hE ⊢
    linear_combination (b : ℂ) * f (i + 1) * hE - (b : ℂ) * f (i + 1) * hE' -
      (b : ℂ) * f (i + 1) * hstep

/-- The higher `x^-_r` act as zero. -/
theorem hasValue_xMinus (b : ℂˣ) (n : ℕ) :
    HasValue hq b (toLoop slTwo q (x slTwo q (-1) 0 (n + 2 : ℕ))) 0 := by
  have hv := qPow_sub_inv_ne_zero hq
  set c : ℂ := (qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ)
  have hh : HasValue hq b (toLoop slTwo q (h slTwo q 0 ⟨1, one_ne_zero⟩))
      ((-(b : ℂ) * c⁻¹) • 1) := by
    obtain ⟨hm, hval⟩ := (HasValue.mul hq (b := b)
      (u := toLoop slTwo q (QuantumAffine.k slTwo q (-1) 0))
      ⟨(Borel.k slTwo q (-1) 0).2, prefundamentalRep_k hq b (-1) 0⟩
      (hasValue_phi_one hq b)).smul hq c⁻¹
    have hp : toLoop slTwo q (h slTwo q 0 ⟨1, one_ne_zero⟩) = c⁻¹ •
        (toLoop slTwo q (QuantumAffine.k slTwo q (-1) 0) *
          toLoop slTwo q (phi slTwo q 1 0 (1 : ℕ))) := by
      have h1 : phi slTwo q 1 0 ((1 : ℕ) : ℤ) =
          c • (QuantumAffine.k slTwo q 1 0 * h slTwo q 0 ⟨1, one_ne_zero⟩) := by
        rw [phi, freePhi, if_pos (by simp),
          show (((1 : ℤˣ) : ℤ) * ((1 : ℕ) : ℤ)).toNat = 1 from rfl]
        simp [expCoeff, Finset.sum_range_succ, QuantumAffine.k, h, map_smul, c, smul_smul, mul_comm]
      rw [h1, map_smul, mul_smul_comm, ← map_mul, ← mul_assoc,
        show QuantumAffine.k slTwo q (-1) 0 * QuantumAffine.k slTwo q 1 0 = 1 by
          simpa using k_mul_k_neg (C := slTwo) (q := q) (-1) 0, one_mul, smul_smul,
        inv_mul_cancel₀ hv, one_smul]
    rw [hp]
    refine ⟨hm, hval.trans (LinearMap.ext fun f => Finsupp.ext fun i => ?_)⟩
    simp
    field_simp
  set σ : ℂ := (((-1 : ℤˣ) : ℤ) : ℂ) * ((1 : ℤ) : ℂ)⁻¹ * qInt (qPow slTwo q 0) (slTwo.cartan 0 0)
  have hσ : σ ≠ 0 := by
    have := qInt_qPow_ne_zero hq (show (2 : ℤ) ≠ 0 by norm_num)
    simpa [σ, show slTwo.cartan 0 0 = 2 from slTwo.cartan_diag 0] using this
  have step : ∀ (r : ℕ) (f : Module.End ℂ (ℕ →₀ ℂ)),
      HasValue hq b (toLoop slTwo q (x slTwo q (-1) 0 (r : ℤ))) f →
        HasValue hq b (toLoop slTwo q (x slTwo q (-1) 0 ((r + 1 : ℕ) : ℤ))) 0 := by
    intro r f hf
    obtain ⟨hm, hval⟩ := ((hh.mul hq hf).sub hq (hf.mul hq hh)).smul hq σ⁻¹
    have hx' : toLoop slTwo q (x slTwo q (-1) 0 ((r + 1 : ℕ) : ℤ)) = σ⁻¹ •
        (toLoop slTwo q (h slTwo q 0 ⟨1, one_ne_zero⟩) * toLoop slTwo q (x slTwo q (-1) 0 (r : ℤ)) -
          toLoop slTwo q (x slTwo q (-1) 0 (r : ℤ)) *
            toLoop slTwo q (h slTwo q 0 ⟨1, one_ne_zero⟩)) := by
      rw [toLoop_h_one_bracket, smul_smul, inv_mul_cancel₀ hσ, one_smul]
      congr 2
      push_cast
      ring
    rw [hx']
    exact ⟨hm, hval.trans (LinearMap.ext fun g => by simp)⟩
  induction n with
  | zero => exact step 1 _ (by simpa using hasValue_xMinus_one hq b)
  | succ n ih => exact step _ _ ih

/-- The values at the `φ^+_n`: `v^(-2j)` times the coefficients of `1 - b z` at `j`. -/
theorem prefundamentalRep_phi (b : ℂˣ) (i : Fin 1) (n : ℕ) :
    HasValue hq b (toLoop slTwo q (phi slTwo q 1 i n))
      (PowerSeries.coeff n (Borel.prefundamentalLWeight (0 : Fin 1) b 1 0) •
        familyOp q b 1 0 (.k 1)) := by
  rw [Fin.eq_zero i]
  rcases n with _ | _ | n
  · rw [show ((0 : ℕ) : ℤ) = 0 from rfl, phi_zero]
    exact ⟨(Borel.k slTwo q 1 0).2, (prefundamentalRep_k hq b 1 0).trans
      (by simp [Borel.prefundamentalLWeight])⟩
  · simpa [Borel.prefundamentalLWeight] using hasValue_phi_one hq b
  · rw [toLoop_phi_succ (qPow_sub_inv_ne_zero hq)]
    have he : HasValue hq b (toLoop slTwo q (x slTwo q 1 0 0)) (familyOp q b 1 0 .e) :=
      ⟨(Borel.e slTwo q 0).2, prefundamentalRep_e hq b 0⟩
    obtain ⟨hm, hval⟩ := ((he.mul hq (hasValue_xMinus hq b n)).sub hq
      ((hasValue_xMinus hq b n).mul hq he)).smul hq
      ((qPow slTwo q 0 : ℂ) - ((qPow slTwo q 0)⁻¹ : ℂˣ))
    exact ⟨hm, hval.trans (LinearMap.ext fun g => by simp [Borel.prefundamentalLWeight])⟩

/-- A basis vector is a weight vector of weight `v^(-2j)`; the weights are distinct. -/
theorem prefundamental_mem_weightSpace (b : ℂˣ) (ω : Fin 1 → ℂˣ) (f : ℕ →₀ ℂ) :
    RepModule.of (prefundamentalRep hq b) f ∈
        Borel.weightSpace slTwo q (RepModule (prefundamentalRep hq b)) ω ↔
      ∀ j, f j ≠ 0 → qPow slTwo q 0 ^ (-2 * (j : ℤ)) = ω 0 := by
  simp only [Borel.weightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    Algebra.lsmul_coe, Fin.forall_fin_one, RepModule.smul_of, prefundamentalRep_k, ← map_smul,
    (RepModule.of (prefundamentalRep hq b)).injective.eq_iff, Finsupp.ext_iff, familyOp_k_apply,
    Finsupp.smul_apply, smul_eq_mul, Units.val_one, zpow_one, one_mul, mul_eq_mul_right_iff,
    Units.val_inj]
  exact forall_congr' fun j => by tauto

/-- The weights of the basis vectors are distinct. -/
theorem qPow_zpow_injective (hq : ¬ IsOfFinOrder q) {m n : ℕ}
    (h : qPow slTwo q 0 ^ (-2 * (m : ℤ)) = qPow slTwo q 0 ^ (-2 * (n : ℤ))) : m = n := by
  have := injective_zpow_iff_not_isOfFinOrder.2 (qPow_not_isOfFinOrder hq) h
  omega

/-- The module lies in category `O`. -/
theorem prefundamental_isCategoryO (b : ℂˣ) :
    Borel.IsCategoryO slTwo q (RepModule (prefundamentalRep hq b)) := by
  set of := RepModule.of (prefundamentalRep hq b)
  refine ⟨Submodule.eq_top_iff'.2 fun w => ?_, fun ω => ?_, {1}, fun ω hω => ?_⟩
  · obtain ⟨f, rfl⟩ := of.surjective w
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | single j c =>
      refine Submodule.mem_iSup_of_mem (fun _ => qPow slTwo q 0 ^ (-2 * (j : ℤ)))
        ((prefundamental_mem_weightSpace hq b _ _).2 fun k hk => ?_)
      rw [Finsupp.single_apply_ne_zero] at hk
      rw [hk.1]
  · by_cases h : ∃ j : ℕ, qPow slTwo q 0 ^ (-2 * (j : ℤ)) = ω 0
    · obtain ⟨j, hj⟩ := h
      refine Submodule.finiteDimensional_of_le
        (S₂ := Submodule.span ℂ {of (Finsupp.single j 1)}) fun w hw => ?_
      obtain ⟨f, rfl⟩ := of.surjective w
      refine Submodule.mem_span_singleton.2 ⟨f j, ?_⟩
      rw [← map_smul]
      refine congrArg _ (Finsupp.ext fun k => ?_)
      rcases eq_or_ne k j with rfl | hk
      · simp
      · have : f k = 0 := by
          by_contra hf
          exact hk (qPow_zpow_injective hq
            (((prefundamental_mem_weightSpace hq b ω f).1 hw k hf).trans hj.symm))
        simp [Finsupp.single_eq_of_ne hk, this]
    · refine Submodule.finiteDimensional_of_le (S₂ := ⊥) fun w hw => ?_
      obtain ⟨f, rfl⟩ := of.surjective w
      rw [show f = 0 from Finsupp.ext fun k => by_contra fun hk =>
        h ⟨k, (prefundamental_mem_weightSpace hq b ω f).1 hw k hk⟩, map_zero]
      exact Submodule.zero_mem _
  · obtain ⟨w, hw, hne⟩ := (Submodule.ne_bot_iff _).1 hω
    obtain ⟨f, rfl⟩ := of.surjective w
    obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 fun e : f = 0 => hne (by rw [e, map_zero])
    refine ⟨1, Finset.mem_singleton_self _, fun _ => j, funext fun i => ?_⟩
    rw [Fin.eq_zero i, ← (prefundamental_mem_weightSpace hq b ω f).1 hw j hj]
    simp only [Borel.weightCharacter, Pi.mul_apply, Pi.one_apply, one_mul, Pi.inv_apply,
      Pi.pow_apply, Fin.prod_univ_one, CartanDatum.slTwo.cartan_diag]
    rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, neg_mul]

/-- The module is `L(1 - b z)`: simple of highest ℓ-weight `1 - b z`. -/
theorem prefundamental_isSimpleOfLWeight (b : ℂˣ) :
    Borel.IsSimpleOfLWeight slTwo q (RepModule (prefundamentalRep hq b))
      (Borel.prefundamentalLWeight 0 b 1) := by
  have hv := qPow_sub_inv_ne_zero hq
  set of := RepModule.of (prefundamentalRep hq b)
  set top : RepModule (prefundamentalRep hq b) := of (Finsupp.single 0 1)
  have hE : ∀ j : ℕ, raiseCoeff q 0 j ≠ 0 := fun j => by
    have hv' := sub_ne_zero.1 hv
    rw [Units.val_inv_eq_inv_val] at hv'
    simp [raiseCoeff, hv', qInt_qPow_ne_zero hq (show (j : ℤ) + 1 ≠ 0 by omega),
      sub_eq_zero, (qPow slTwo q 0).ne_zero]
  have gen : ∀ W : Submodule (borel slTwo q) (RepModule (prefundamentalRep hq b)),
      top ∈ W → W = ⊤ := by
    intro W hW
    have hsmul : ∀ (c : ℂ) w, w ∈ W → c • w ∈ W := fun c w hw => by
      rw [← algebraMap_smul (borel slTwo q) c w]
      exact W.smul_mem _ hw
    have hbasis : ∀ j, of (Finsupp.single j 1) ∈ W := by
      intro j
      induction j with
      | zero => exact hW
      | succ j ih =>
        have h0 : toLoop slTwo q (eZero slTwo q [] 0) ∈ borel slTwo q :=
          Algebra.subset_adjoin (Or.inr (Or.inr ⟨[], 0, isHighestRootPath_nil, rfl⟩))
        have := hsmul (b : ℂ)⁻¹ _ (W.smul_mem ⟨_, h0⟩ ih)
        rw [RepModule.smul_of, prefundamentalRep_eZero, ← map_smul] at this
        convert this using 2
        simp [familyOp, b.ne_zero]
    refine Submodule.eq_top_iff'.2 fun w => ?_
    obtain ⟨f, rfl⟩ := of.surjective w
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact W.zero_mem
    | add f g hf hg => rw [map_add]; exact W.add_mem hf hg
    | single j c =>
      rw [← Finsupp.smul_single_one, map_smul]
      exact hsmul _ _ (hbasis j)
  have htop : top ≠ 0 := of.map_eq_zero_iff.not.2 (by simp)
  have : Nontrivial (RepModule (prefundamentalRep hq b)) := ⟨⟨top, 0, htop⟩⟩
  refine ⟨(isSimpleModule_iff _ _).2 ⟨fun W => or_iff_not_imp_left.2 fun hW => ?_⟩,
    GarsideBaxter.Borel.isHighestLWeight_of_generator htop
      (gen _ (Submodule.subset_span rfl)) (fun i => ?_) fun i n => ?_⟩
  · obtain ⟨w, hw, hne⟩ := (Submodule.ne_bot_iff _).1 hW
    obtain ⟨f, rfl⟩ := of.surjective w
    refine gen W ?_
    suffices ∀ (N : ℕ) (g : ℕ →₀ ℂ), of g ∈ W → g N ≠ 0 → (∀ j, N < j → g j = 0) → top ∈ W by
      have hf : f.support.Nonempty := Finsupp.support_nonempty_iff.2 fun e =>
        hne (by rw [e, map_zero])
      exact this (f.support.max' hf) f hw (Finsupp.mem_support_iff.1 (f.support.max'_mem hf))
        fun j hj => by_contra fun h =>
          (f.support.le_max' j (Finsupp.mem_support_iff.2 h)).not_gt hj
    intro N
    induction N with
    | zero =>
      intro g hg hN hsupp
      have := W.smul_mem (algebraMap ℂ (borel slTwo q) (g 0)⁻¹) hg
      rw [algebraMap_smul, ← map_smul] at this
      convert this using 2
      refine Finsupp.ext fun j => ?_
      rcases j with _ | j <;> simp [hN, hsupp]
    | succ N ih =>
      intro g hg hN hsupp
      have := W.smul_mem (Borel.e slTwo q 0) hg
      rw [RepModule.smul_of, prefundamentalRep_e] at this
      exact ih _ this (by simp [hE, hN]) fun j hj => by simp [hsupp (j + 1) (by omega)]
  · rw [RepModule.smul_of, prefundamentalRep_e]
    refine of.map_eq_zero_iff.2 (Finsupp.ext fun j => ?_)
    simp
  · obtain ⟨hm, hval⟩ := prefundamentalRep_phi hq b i n
    refine ⟨hm, ?_⟩
    rw [RepModule.smul_of, hval, Fin.eq_zero i, LinearMap.smul_apply, map_smul]
    refine congrArg _ (congrArg _ (Finsupp.ext fun j => ?_))
    rcases j with _ | j <;> simp

/-- The object of a representation on a nonzero space is nonzero. -/
instance nontrivial_cat {A W : Type} [Ring A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W]
    [Nontrivial W] (ρ : A →ₐ[ℂ] Module.End ℂ W) : Nontrivial (RepModule.cat ρ) :=
  (RepModule.toCat ρ).symm.toEquiv.nontrivial

/-- The number `2` is not a root of unity. -/
theorem two_not_isOfFinOrder : ¬ IsOfFinOrder (Units.mk0 (2 : ℂ) two_ne_zero) := fun h => by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) he
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, norm_pow, Complex.norm_ofNat,
    Units.val_one, norm_one] at h2
  exact absurd h2 (one_lt_pow₀ (by norm_num) hn.ne').ne'

end GarsideBaxter.SlTwo
