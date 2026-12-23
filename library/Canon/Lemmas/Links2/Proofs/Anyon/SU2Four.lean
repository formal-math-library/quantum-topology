import Canon.Lemmas.FusionMat.SU2Four
import Canon.Lemmas.Links2.AnyonModel.Realization
import Canon.Lemmas.Links2.Proofs.Anyon.SU2FourF
import Canon.Published2.AnyonModel.IsSU2

/-!
# The category `SU(2)₄`

The proofs construct the modular category `SU(2)₄` in coordinates, from a table of F-symbols and
R-symbols. It is a category of particles of the official anyon model `SU(2)_k` for `k = 4`.

## Main results

* `Published2.Links.SU2Four.rSymbol_eq`: the R-symbols of the proofs are the official ones.
* `Published2.Links.SU2Four.fSymbolInv_eq`, `rSymbolInv_eq`, `su2F_four_of_mem`: the tables of the
  inverse symbols and the table of codes give the official symbols, too.
* `Published2.Links.SU2Four.realization`: the simple objects of the proofs and the vectors of
  their fusion channels realise the official model.
* `Published2.Links.SU2Four.isSU2_model`: the category of the proofs is a category `SU(2)₄`.
-/

open FSymbol.SU2Four FSymbol.SU2Four.ZSqrt23

namespace Published2.Links.SU2Four

/-- The numbers `e^{kπi/12}`. -/
theorem rootOfUnity_eq {k : ℕ} (hk : k < 24) :
    rootOfUnity k = Complex.exp (Real.pi * Complex.I * k / 12) := by
  have h1 : rootOfUnity 1 = Complex.exp ((Real.pi / 12 : ℝ) * Complex.I) := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h : Real.pi / 12 = Real.pi / 3 - Real.pi / 4 := by ring
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, h, Real.cos_sub, Real.cos_pi_div_three,
        Real.cos_pi_div_four, Real.sin_pi_div_three, Real.sin_pi_div_four]
      simp [rootOfUnity, cosInt, cosTab, ev]
      ring
    · rw [Complex.exp_ofReal_mul_I_im, h, Real.sin_sub, Real.cos_pi_div_three,
        Real.cos_pi_div_four, Real.sin_pi_div_three, Real.sin_pi_div_four]
      simp [rootOfUnity, sinInt, cosInt, cosTab, ev]
      ring
  induction k with
  | zero =>
    apply Complex.ext <;> simp [rootOfUnity, sinInt, cosInt, cosTab, ev]
  | succ k ih =>
    rw [← rootOfUnity_mul (by omega) (by norm_num), ih (by omega), h1, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The exponents of the R-symbols. -/
theorem rExp_emod : ∀ a b c : Fin 5, fusion a b c →
    (a + b - c : ℕ) % 2 = 0 ∧ (c * (c + 2) - a * (a + 2) - b * (b + 2) + 12 * (a + b - c : ℕ) -
      2 * rExp a b c : ℤ) % 48 = 0 := by
  decide

/-- **The R-symbols of `SU(2)₄`** of the proofs are the official ones, for all labels. -/
theorem rSymbol_eq : rSymbol = AnyonModel.su2R 4 := by
  funext a b c
  by_cases h : fusion a b c
  swap
  · rw [rSymbol, if_neg h, AnyonModel.su2R, if_neg (by rwa [← fusion_eq])]
  obtain ⟨h2, h48⟩ := rExp_emod a b c h
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h2
  obtain ⟨n, hn⟩ := Int.dvd_of_emod_eq_zero h48
  rw [rSymbol, if_pos h, AnyonModel.su2R, if_pos (by rwa [← fusion_eq]),
    rootOfUnity_eq (rExp_lt _ _ _), hm, Nat.mul_div_cancel_left _ two_pos, ← Complex.exp_pi_mul_I,
    ← Complex.exp_nat_mul, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-n, ?_⟩
  rw [hm] at hn
  have hn' := congrArg (Int.cast : ℤ → ℂ) hn
  push_cast at hn' ⊢
  linear_combination -(Real.pi * Complex.I / 24) * hn'

/-- The inverse F-matrices of the proofs are the transposed official ones. -/
theorem fSymbolInv_eq (a b c u e f : Fin 5) :
    fSymbolInv a b c u f e = AnyonModel.su2F 4 a b c u e f :=
  congrFun (congrFun (congrFun (congrFun (congrFun (congrFun fSymbol_eq a) b) c) u) e) f

/-- The R-symbols of the inverse braiding are the conjugate official ones. -/
theorem rSymbolInv_eq (a b c : Fin 5) :
    rSymbolInv a b c = starRingEnd ℂ (AnyonModel.su2R 4 b a c) := by
  rw [← rSymbol_eq]
  rfl

/-- The Boolean test of the fusion rules of the proofs, for all natural numbers. -/
theorem fusB_eq_true_iff (a b c : ℕ) :
    fusB a b c = true ↔ a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4 ∧ TuraevViro.Admissible 6 a b c := by
  simp only [fusB, TuraevViro.Admissible, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq,
    Nat.even_iff]
  omega

/-- The test that the codes in the table of F-symbols are those of the packed table. -/
def entriesCheck : Bool :=
  fEntries.all fun p => decide (fCode (p.1 / 100000) (p.1 / 10000 % 10) (p.1 / 1000 % 10)
    (p.1 / 100 % 10) (p.1 / 10 % 10) (p.1 % 10) = p.2)

theorem entriesCheck_eq : entriesCheck = true := by
  decide +kernel

/-- An entry of the table of F-symbols gives the official F-symbol whose labels are the decimal
digits of the first number: it is the value with the code `k`. -/
theorem su2F_four_of_mem {a b c u e f : Fin 5} {k : ℕ}
    (h : ((100000 * a + 10000 * b + 1000 * c + 100 * u + 10 * e + f : ℕ), k) ∈ fEntries) :
    AnyonModel.su2F 4 a b c u e f = ((codeVal k).ev / 6 : ℝ) := by
  have hk := of_decide_eq_true (List.all_eq_true.1 entriesCheck_eq _ h)
  simp only at hk
  rw [← fSymbol_eq, fSymbol, fReal_eq, ← hk]
  exact congrArg (fun n => (((codeVal n).ev / 6 : ℝ) : ℂ)) (by congr 1 <;> omega)

/-- The braiding of the category of the proofs has the official R-symbols. -/
theorem realization_rSymbol : Model.realization.rSymbol = AnyonModel.su2R 4 := by
  rw [← rSymbol_eq]
  funext a b c
  by_cases h : fusion a b c
  · exact AnyonModel.Realization.rSymbol_eq _ (Model.realization_v_braiding a b c)
      (fusion_symm _ _ _ h)
  · rw [Model.realization.rSymbol_eq_zero h, rSymbol, if_neg h]

/-- The official anyon model `SU(2)_k` for `k = 4` in the category of the proofs: the particles are
its five simple objects, and the vectors are the basis vectors of their fusion channels. -/
noncomputable def realization :
    AnyonModel.Realization (AnyonModel.su2N 4) (AnyonModel.su2F 4) (AnyonModel.su2R 4) Model :=
  let ρ := AnyonModel.Realization.ofFSymbol Model.isFusion Model.realization
    Model.realization_generates
  { obj := Model.obj
    vertex := Model.realization.v
    isFusion := Model.isFusion
    simple_obj := ρ.simple_obj
    eq_of_iso := ρ.eq_of_iso
    exists_iso := ρ.exists_iso
    vertex_ne_zero_iff := by
      rw [← fusion_eq]
      exact ρ.vertex_ne_zero_iff
    exists_eq_smul := ρ.exists_eq_smul
    associator := by
      rw [← fusion_eq, ← fSymbol_eq, ← Model.realization_fSymbol]
      exact ρ.associator
    braiding := by
      rw [← fusion_eq, ← realization_rSymbol]
      exact ρ.braiding }

/-- The particles of the official model are the simple objects of the category of the proofs. -/
theorem realization_obj : realization.obj = Model.obj :=
  rfl

/-- The basis vectors of the official model are those of the category of the proofs. -/
theorem realization_vertex : realization.vertex = Model.realization.v :=
  rfl

/-- **The category `SU(2)₄`** of the proofs is a category of particles of the official anyon model
`SU(2)_k` for `k = 4`. -/
theorem isSU2_model : AnyonModel.IsSU2 4 Model :=
  ⟨realization⟩

end Published2.Links.SU2Four
