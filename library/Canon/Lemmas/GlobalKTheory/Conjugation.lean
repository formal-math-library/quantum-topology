import Canon.Lemmas.GlobalKTheory.Laws

/-!
# Complex conjugation on the spaces `C(Sym(ℂⁿ), Sⁿ)`

Conjugating the coefficients of polynomials is an antiunitary involution of the symmetric
algebra. Applied to every subspace of a configuration it is a continuous involution of each
level, commuting with the action, the multiplication and the unit points; so the configurations
fixed by it form a closed subset.
-/

open MvPolynomial
open scoped InnerProductSpace OnePoint Matrix

noncomputable section

namespace GlobalKTheory

open Config

namespace Fock

variable {n k : ℕ}

/-- Conjugation of the coefficients. -/
def conj (n : ℕ) : Fock n →ₛₗ[starRingEnd ℂ] Fock n where
  toFun f := poly.symm (MvPolynomial.map (starRingEnd ℂ) (poly f))
  map_add' f g := by simp
  map_smul' c f := by
    show MvPolynomial.map (starRingEnd ℂ) (c • poly f) =
      (starRingEnd ℂ c) • MvPolynomial.map (starRingEnd ℂ) (poly f)
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]

/-- Conjugation is multiplicative. -/
theorem conj_mul (f g : Fock n) : conj n (f * g) = conj n f * conj n g :=
  map_mul (MvPolynomial.map (starRingEnd ℂ)) (poly f) (poly g)

/-- Conjugation fixes `1`. -/
theorem conj_one : conj n 1 = 1 :=
  map_one (MvPolynomial.map (starRingEnd ℂ))

/-- Conjugation commutes with inclusions of variables. -/
theorem conj_incl (e : Fin n → Fin k) (f : Fock n) : conj k (incl e f) = incl e (conj n f) :=
  map_rename (starRingEnd ℂ) e (poly f)

/-- Conjugation commutes with real substitutions. -/
theorem conj_act (A : Matrix (Fin n) (Fin n) ℝ) (f : Fock n) :
    conj n (act A f) = act A (conj n f) := by
  show MvPolynomial.map (starRingEnd ℂ) (subst A (poly f)) =
    subst A (MvPolynomial.map (starRingEnd ℂ) (poly f))
  generalize poly f = g
  induction g using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add g g' hg hg' => simp only [map_add, hg, hg']
  | mul_X g i hg =>
    simp only [map_mul, hg]
    simp [subst]

/-- Conjugation is an involution. -/
theorem conj_conj (f : Fock n) : conj n (conj n f) = f := by
  refine MvPolynomial.ext _ _ fun α => ?_
  show coeff α (MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map (starRingEnd ℂ) (poly f))) = _
  rw [coeff_map, coeff_map, Complex.conj_conj]
  rfl

/-- Conjugation conjugates the inner product. -/
theorem inner_conj (f g : Fock n) : ⟪conj n f, conj n g⟫_ℂ = starRingEnd ℂ ⟪f, g⟫_ℂ := by
  classical
  show pairing (MvPolynomial.map (starRingEnd ℂ) (poly f))
    (MvPolynomial.map (starRingEnd ℂ) (poly g)) = starRingEnd ℂ (pairing (poly f) (poly g))
  rw [pairing_eq_sum _ (support_map_subset _ _), pairing, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [coeff_map, map_mul, Complex.conj_ofReal]

/-- Conjugation preserves the norm. -/
theorem norm_conj (f : Fock n) : ‖conj n f‖ = ‖f‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ f, inner_conj]
  simp

/-- Conjugation is continuous. -/
theorem continuous_conj (n : ℕ) : Continuous (conj n) :=
  (AddMonoidHomClass.isometry_of_norm (conj n) norm_conj).continuous

/-- Conjugation does not change the degree. -/
theorem conj_mem_degreeLE {j : ℕ} {f : Fock n} (hf : f ∈ degreeLE n j) : conj n f ∈ degreeLE n j :=
  le_trans (totalDegree_le_of_support_subset
    (show (MvPolynomial.map (starRingEnd ℂ) (poly f)).support ⊆ (poly f).support from
      support_map_subset _ _)) hf


end Fock


variable {n m k : ℕ}

/-- The configuration of the conjugate subspaces. -/
def conjConfig {M : Type*} {m₀ : M} (E : OrthogonalConfiguration (Fock n) M m₀) :
    OrthogonalConfiguration (Fock n) M m₀ where
  space a := (E.space a).map (Fock.conj n)
  space_basepoint := by rw [E.space_basepoint, Submodule.map_bot]
  pairwise_isOrtho a b hab := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨y, hy, rfl⟩
    rw [Fock.inner_conj, (E.pairwise_isOrtho (Ne.symm hab)).inner_eq hy hx, map_zero]
  finiteDimensional_iSup := by
    have := E.finiteDimensional_iSup
    have := (Submodule.fg_iff_finiteDimensional _).1
      (((Submodule.fg_iff_finiteDimensional (⨆ a, E.space a)).2 inferInstance).map (Fock.conj n))
    exact Submodule.finiteDimensional_of_le (S₂ := (⨆ a, E.space a).map (Fock.conj n))
      (iSup_le fun a => Submodule.map_mono (le_iSup E.space a))

/-- The conjugation `ψ` of `C(Sym(ℂⁿ), Sⁿ)`: every subspace is replaced by its conjugate, the
labels are kept. -/
def levelConj (E : Level n) : Level n := conjConfig E

/-- The value of the conjugation at a label. -/
theorem space_levelConj (E : Level n) (a : OnePoint (Fin n → ℝ)) :
    (levelConj E).space a = (E.space a).map (Fock.conj n) := rfl

/-- The conjugation has square the identity. -/
theorem levelConj_levelConj (E : Level n) : levelConj (levelConj E) = E := level_ext fun w => by
  rw [space_levelConj, space_levelConj]
  ext x
  simp [Fock.conj_conj]

/-- A configuration is fixed by the conjugation exactly when each of its subspaces is stable. -/
theorem levelConj_eq_self_iff (E : Level n) :
    levelConj E = E ↔ ∀ a, ∀ x ∈ E.space a, Fock.conj n x ∈ E.space a := by
  refine ⟨fun h a x hx => ?_, fun h => level_ext fun w => le_antisymm ?_ fun x hx => ?_⟩
  · rw [← h]
    exact Submodule.mem_map_of_mem hx
  · rintro _ ⟨x, hx, rfl⟩
    exact h _ x hx
  · exact ⟨_, h _ x hx, Fock.conj_conj x⟩

/-- The conjugation commutes with the orthogonal action. -/
theorem levelConj_levelAct (A : Matrix.orthogonalGroup (Fin n) ℝ) (E : Level n) :
    levelConj (levelAct A E) = levelAct A (levelConj E) := level_ext fun w => by
  rw [space_levelConj, space_levelAct, space_levelAct, space_levelConj]
  ext x
  simp [Fock.conj_act]

/-- The conjugation is multiplicative. -/
theorem levelConj_levelMul (h : n + m = k) (E : Level n) (F : Level m) :
    levelConj (levelMul h E F) = levelMul h (levelConj E) (levelConj F) := level_ext fun w => by
  rw [space_levelConj, space_levelMul, space_levelMul, space_levelConj, space_levelConj]
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩
    refine subspaceProduct_induction h (C := fun z => Fock.conj k z ∈ _) (fun x hx y hy => ?_)
      (fun u v hu hv => by rw [map_add]; exact Submodule.add_mem _ hu hv) hz
    rw [Fock.mulMap_apply, Fock.conj_mul, Fock.conj_incl, Fock.conj_incl, ← Fock.mulMap_apply]
    exact mulMap_mem_subspaceProduct h (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · refine subspaceProduct_induction h (C := fun z => z ∈ Submodule.map (Fock.conj k) _)
      (fun x hx y hy => ?_) (fun u v hu hv => Submodule.add_mem _ hu hv) hz
    obtain ⟨x, hx', rfl⟩ := hx
    obtain ⟨y, hy', rfl⟩ := hy
    refine ⟨Fock.mulMap h x y, mulMap_mem_subspaceProduct h hx' hy', ?_⟩
    rw [Fock.mulMap_apply, Fock.conj_mul, Fock.conj_incl, Fock.conj_incl, ← Fock.mulMap_apply]

/-- The conjugation of a class. -/
theorem levelConj_mk' {i : ℕ} (u : Fin i → OnePoint (Fin n → ℝ))
    (C : OrthogonalConfiguration (Fock n) (Option (Fin i)) none) :
    levelConj (LabelledConfiguration.mk' ∞ u C) =
      LabelledConfiguration.mk' ∞ u (conjConfig C) := by
  refine ext_off_base fun b hb => ?_
  rw [space_levelConj, space_mk' _ _ hb, space_mk' _ _ hb]
  simp only [Submodule.map_iSup]
  rfl

/-- The projection onto a conjugate subspace, through an orthonormal basis. -/
theorem projection_conjConfig {M : Type*} {m₀ : M} (W : Submodule ℂ (Fock n))
    [FiniteDimensional ℂ W] (C : OrthogonalConfiguration (Fock n) M m₀) (hC : ∀ a, C.space a ≤ W)
    (a : M) :
    (conjConfig C).projection a =
      ∑ b, ContinuousLinearMap.smulRight
        (innerSL ℂ (Fock.conj n (stdOrthonormalBasis ℂ W b : Fock n)))
        (Fock.conj n (C.projection a (stdOrthonormalBasis ℂ W b : Fock n))) := by
  ext x
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  refine projection_eq _ a (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
    ⟨_, projection_mem C a _, rfl⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [inner_sub_left, sum_inner]
  simp only [inner_smul_left, Fock.inner_conj, inner_projection C a _ hz, inner_conj_symm]
  conv_lhs => arg 1; rw [← Fock.sum_basis W (hC a hz), map_sum, inner_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [LinearMap.map_smulₛₗ, inner_smul_right, inner_conj_symm, mul_comm, sub_self]

/-- The conjugation is continuous. -/
theorem continuous_levelConj (n : ℕ) : Continuous (levelConj : Level n → Level n) := by
  refine (isCompactColimit_level n).continuous fun i => ?_
  have := Param.compactSpace (K := OnePoint (Fin n → ℝ)) (Fock.degreeLE n i) i
  refine continuousOn_range_of_comp (Param.continuous_point ∞ _) ?_
  have e : levelConj ∘ (fun p : Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i => p.point ∞) =
      fun p => LabelledConfiguration.mk' ∞ p.1 (conjConfig p.config) :=
    funext fun p => levelConj_mk' p.1 p.config
  rw [e]
  refine continuous_mk'_of (Fock.degreeLE n i) continuous_fst (fun p a => ?_) fun a => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Fock.conj_mem_degreeLE (p.config_le a hx)
  · simp only [fun p : Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i =>
      projection_conjConfig (Fock.degreeLE n i) p.config p.config_le a]
    exact continuous_finsetSum _ fun b _ => continuous_rankOne continuous_const
      ((Fock.continuous_conj n).comp ((Param.continuous_projection a).clm_apply continuous_const))

/-- The configurations fixed by the conjugation form a closed set. -/
theorem isClosed_setOf_levelConj_eq_self (n : ℕ) : IsClosed {E : Level n | levelConj E = E} :=
  isClosed_eq (continuous_levelConj n) continuous_id

end GlobalKTheory
