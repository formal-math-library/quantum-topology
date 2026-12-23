/-
Lines of vector bundles of any rank on finite covers of a curve.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.BinaryForm

/-!
# Lines on finite covers

On the curve of some finite extension a vector bundle has a line whose relative degree is as near to
its slope as one likes. The proof goes by induction on the rank: a line of the bundle and one of the
quotient by it span a plane, which has a line of almost their mean degree. It is nearer to the slope
than the first line by a fixed factor.

## Main results

* `CurveField.hasLine`: lines of almost the slope.
* `CurveField.HasLine.of_pull`, `CurveField.HasLine.of_restrict`, `CurveField.HasLine.of_quotient`.
-/

open AlgebraicSet Module TensorProduct

universe u

namespace CurveField

/-- A map sends an inverse image to a space if it sends its generators there. -/
theorem apply_mem_of_mem_pull {k K K' V V' W' : Type*} [Field k] [Field K] [Field K'] [Algebra k K]
    [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [IsCurveField k K] [FiniteDimensional K K']
    [IsAlgClosed k] [AddCommGroup V] [Module k V] [Module K V] [AddCommGroup V'] [Module k V']
    [Module K V'] [Module K' V'] [IsScalarTower k K' V'] [AddCommGroup W'] [Module k W']
    [Module K' W'] [IsScalarTower k K' W'] {L : Place k K → Submodule k V} {ι : V →ₗ[K] V'}
    (φ : V' →ₗ[K'] W') {y : Place k K'} {M : Submodule k W'}
    (h : ∀ f ∈ y.ring, ∀ v ∈ L (below K y), f • φ (ι v) ∈ M) {v : V'} (hv : v ∈ pull ι L y) :
    φ v ∈ M := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, v, hv, rfl⟩ := hv
    rw [map_smul]
    exact h f hf v hv
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
  | smul c v _ hv =>
    rw [← algebraMap_smul K' c, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ c hv

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsCurveField k K] [IsAlgClosed k]
  {V : Type u} [AddCommGroup V] [Module k V] [Module K V] {L : Place k K → Submodule k V}

/-- Lines of smaller degree. -/
theorem HasLine.mono {q q' : ℚ} (h : HasLine L q) (hq : q' ≤ q) : HasLine L q' := by
  obtain ⟨K', V', _, _, _, _, _, _, _, _, _, _, _, ι, v, hι, hv, h⟩ := h
  exact ⟨K', V', _, _, _, inferInstance, inferInstance, _, _, _, _, inferInstance, inferInstance,
    ι, v, hι, hv, (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans h⟩

/-- The lines on a finite extension of a finite extension. -/
theorem HasLine.of_pull {K' V' : Type u} [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] [FiniteDimensional K K'] [IsCurveField k K'] [AddCommGroup V']
    [Module k V'] [Module K V'] [Module K' V'] [IsScalarTower k K' V'] [IsScalarTower K K' V']
    {ι : V →ₗ[K] V'} (hι : IsBaseChange K' ι) {q : ℚ}
    (h : HasLine (pull ι L : Place k K' → Submodule k V') (finrank K K' * q)) : HasLine L q := by
  obtain ⟨K'', V'', _, _, _, _, _, _, _, _, _, _, _, ι', v, hι', hv, h⟩ := h
  let _ : Algebra K K'' := ((algebraMap K' K'').comp (algebraMap K K')).toAlgebra
  have _ : IsScalarTower K K' K'' := .of_algebraMap_eq' rfl
  have _ : IsScalarTower k K K'' := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k K' K'', IsScalarTower.algebraMap_apply k K K']
    rfl
  let _ : Module K V'' := Module.compHom V'' (algebraMap K K'')
  have _ : IsScalarTower K K'' V'' := .of_algebraMap_smul fun _ _ => rfl
  have _ : IsScalarTower K K' V'' := .of_algebraMap_smul fun c w => by
    rw [← algebraMap_smul K'' (algebraMap K K' c), ← algebraMap_smul K'' c]
    rfl
  have : FiniteDimensional K K'' := .trans K K' K''
  refine ⟨K'', V'', _, _, _, inferInstance, inferInstance, _, _, _, _, inferInstance, inferInstance,
    ι'.restrictScalars K ∘ₗ ι, v, hι.comp hι', hv, ?_⟩
  rw [← pull_pull, ← finrank_mul_finrank K K' K'', Nat.cast_mul, mul_comm (finrank K K' : ℚ),
    mul_assoc]
  exact h

variable [CharZero k] [IsScalarTower k K V] [FiniteDimensional K V]

/-- The lines of the bundle itself. -/
theorem hasLine_of_ne_zero (hL : IsLatticeFamily L) {v : V} (hv : v ≠ 0) :
    HasLine L (bundleDegree (restrict L (K ∙ v))) := by
  have hι : IsBaseChange K (LinearMap.id : V →ₗ[K] V) := IsBaseChange.ofEquiv (.refl K V)
  refine ⟨K, V, _, _, _, inferInstance, inferInstance, _, _, _, _, inferInstance, inferInstance,
    LinearMap.id, v, hι, hv, ?_⟩
  have h := bundleDegree_restrict_pull hL hι (K ∙ v)
  rw [LinearMap.id_coe, Set.image_id, Submodule.span_coe_eq_restrictScalars,
    Submodule.restrictScalars_self] at h
  exact_mod_cast h.ge

omit [CharZero k] in
/-- The lines of a subbundle. -/
theorem HasLine.of_restrict (hL : IsLatticeFamily L) {W : Submodule K V} {q : ℚ}
    (h : HasLine (restrict L W) q) : HasLine L q := by
  obtain ⟨K', W', _, _, _, _, _, _, _, _, _, _, _, ι', v, hι', hv, h⟩ := h
  have : IsCurveField k K' := isCurveField_of_finiteDimensional k K K'
  let ι : V →ₗ[K] K' ⊗[K] V := TensorProduct.mk K K' V 1
  have hι : IsBaseChange K' ι := TensorProduct.isBaseChange K V K'
  obtain ⟨r, hr⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let φ : W' →ₗ[K'] K' ⊗[K] V := hι'.lift (ι ∘ₗ W.subtype)
  have hφ : ∀ w, φ (ι' w) = ι w := hι'.lift_eq _
  have hinj : (hι.lift (ι' ∘ₗ r)) ∘ₗ φ = LinearMap.id := hι'.algHom_ext _ _ fun w => by
    rw [LinearMap.comp_apply, hφ, hι.lift_eq]
    exact congrArg ι' (LinearMap.congr_fun hr w)
  have : FiniteDimensional K' W' := .of_basis (hι'.basis (finBasis K W))
  have hφv : φ v ≠ 0 := fun h0 => hv <| by
    rw [← LinearMap.id_apply (R := K') v, ← hinj, LinearMap.comp_apply, h0, map_zero]
  refine ⟨K', K' ⊗[K] V, _, _, _, inferInstance, inferInstance, _, _, _, _, inferInstance,
    inferInstance, ι, φ v, hι, hφv, h.trans (Int.cast_le.2 ?_)⟩
  exact bundleDegree_restrict_span_le ((hL.restrict W).pull hι') (hL.pull hι) φ
    (fun y w hw => apply_mem_of_mem_pull φ (fun f hf w hw => hφ w ▸ smul_mem_pull hf hw) hw) hφv

/-- **A line of a bundle and one of the quotient** span a plane, which has lines of almost their
mean degree. -/
theorem HasLine.of_quotient (hL : IsLatticeFamily L) {v : V} (hv : v ≠ 0) {q q' : ℚ}
    (h : HasLine (quotient L (K ∙ v)) q')
    (hq : q < (bundleDegree (restrict L (K ∙ v)) + q') / 2) : HasLine L q := by
  obtain ⟨K', Q', _, _, _, _, _, _, _, _, _, _, _, ι', w, hι', hw, h⟩ := h
  have : IsCurveField k K' := isCurveField_of_finiteDimensional k K K'
  let ι : V →ₗ[K] K' ⊗[K] V := TensorProduct.mk K K' V 1
  have hι : IsBaseChange K' ι := TensorProduct.isBaseChange K V K'
  have hL' : IsLatticeFamily (pull ι L : Place k K' → Submodule k (K' ⊗[K] V)) := hL.pull hι
  set l := K' ∙ ι v with hl
  have : FiniteDimensional K' Q' := .of_basis (hι'.basis (finBasis K (V ⧸ (K ∙ v))))
  have hι0 : ι v ≠ 0 := fun h0 => hv <| (finBasis K V).ext_elem fun i =>
    (algebraMap K K').injective (by rw [← hι.basis_repr_comp_apply, h0]; simp)
  -- the quotient of the inverse image is the inverse image of the quotient
  let ψ : Q' →ₗ[K'] (K' ⊗[K] V) ⧸ l := hι'.lift
    ((K ∙ v).liftQ (l.mkQ.restrictScalars K ∘ₗ ι) (by
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero l).2 (Submodule.mem_span_singleton_self _)))
  have hψ : ∀ x, ψ (ι' ((K ∙ v).mkQ x)) = l.mkQ (ι x) := fun x => hι'.lift_eq _ _
  have hψw : ψ w ≠ 0 := fun h0 => hw <| by
    have h1 : l.liftQ (hι.lift (ι' ∘ₗ (K ∙ v).mkQ)) (by
        rw [hl, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hι.lift_eq]
        exact (congrArg ι' ((Submodule.Quotient.mk_eq_zero _).2
          (Submodule.mem_span_singleton_self v))).trans (map_zero ι')) ∘ₗ ψ = LinearMap.id :=
      hι'.algHom_ext _ _ fun u => by
        obtain ⟨x, rfl⟩ := (K ∙ v).mkQ_surjective u
        rw [LinearMap.comp_apply, hψ]
        exact hι.lift_eq _ x
    rw [← LinearMap.id_apply (R := K') w, ← h1, LinearMap.comp_apply, h0, map_zero]
  have h1 := bundleDegree_restrict_span_le ((hL.quotient (K ∙ v)).pull hι') (hL'.quotient l) ψ
    (fun y w hw => apply_mem_of_mem_pull ψ (fun f hf w hw => by
      obtain ⟨x, hx, rfl⟩ := hw
      exact ⟨f • ι x, smul_mem_pull hf hx, (map_smul l.mkQ f _).trans (congrArg _ (hψ x).symm)⟩) hw)
      hψw
  refine .of_pull hι (.of_restrict hL' (W := (K' ∙ ψ w).comap l.mkQ) (hasLine_of_finrank_eq_two
    (hL'.restrict _) ?_ ?_))
  · rw [finrank_comap_mkQ, finrank_span_singleton hι0, finrank_span_singleton hψw]
  · have h2 := bundleDegree_restrict_pull hL hι (K ∙ v)
    have h3 : Submodule.span K' (ι '' (K ∙ v)) = l := by
      refine le_antisymm (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.subset_span ⟨v, Submodule.mem_span_singleton_self v, rfl⟩))
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, ← algebraMap_smul K' c]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have h4 : (0 : ℚ) < finrank K K' := Nat.cast_pos.2 finrank_pos
    have h5 := h.trans (Int.cast_le.2 h1)
    have h6 := mul_lt_mul_of_pos_left hq h4
    rw [h3] at h2
    rw [← bundleDegree_restrict_quotient hL', h2]
    push_cast at h5 h6 ⊢
    linarith

/-- Lines of almost the slope of a bundle, by induction on its rank. -/
theorem hasLine_of_finrank_eq (n : ℕ) : ∀ {K V : Type u} [Field K] [Algebra k K] [IsCurveField k K]
    [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [FiniteDimensional K V]
    {L : Place k K → Submodule k V} (_ : IsLatticeFamily L) (_ : finrank K V = n + 1) {q : ℚ}
    (_ : q < bundleDegree L / (n + 1)), HasLine L q := by
  induction n with
  | zero =>
    intro K V _ _ _ _ _ _ _ _ L hL hn q hq
    have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 : K ∙ v = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv, hn])
    have h2 : bundleDegree (restrict L ⊤) = bundleDegree L := by
      rw [bundleDegree, bundleDegree, chi_restrict_top hL, finrank_top]
    refine (hasLine_of_ne_zero hL hv).mono ?_
    rw [h1, h2]
    simpa using hq.le
  | succ n ih =>
    intro K V _ _ _ _ _ _ _ _ L hL hn q hq
    -- from one line to a better one
    have h1 : ∀ d q : ℚ, HasLine L d → q < (d + (bundleDegree L - d) / (n + 1)) / 2 →
        HasLine L q := by
      intro d q hd hq
      obtain ⟨K', V', _, _, _, _, _, _, _, _, _, _, _, ι, v, hι, hv, h⟩ := hd
      have : IsCurveField k K' := isCurveField_of_finiteDimensional k K K'
      have : FiniteDimensional K' V' := .of_basis (hι.basis (finBasis K V))
      have hL' : IsLatticeFamily (pull ι L : Place k K' → Submodule k V') := hL.pull hι
      have hrank : finrank K' (V' ⧸ (K' ∙ v)) = n + 1 := by
        have h1 := (K' ∙ v).finrank_quotient_add_finrank
        rw [finrank_span_singleton hv, finrank_eq_card_basis (hι.basis (finBasis K V)),
          Fintype.card_fin, hn] at h1
        omega
      have h2 := bundleDegree_restrict_add_quotient hL' (K' ∙ v)
      rw [bundleDegree_pull hL hι] at h2
      have h3 : (bundleDegree (quotient (pull ι L : Place k K' → Submodule k V') (K' ∙ v)) : ℚ) =
          finrank K K' * bundleDegree L -
            bundleDegree (restrict (pull ι L : Place k K' → Submodule k V') (K' ∙ v)) := by
        rw [eq_sub_iff_add_eq']
        exact_mod_cast h2
      have h4 : (0 : ℚ) < finrank K K' := Nat.cast_pos.2 finrank_pos
      set e : ℚ := (bundleDegree (restrict (pull ι L : Place k K' → Submodule k V') (K' ∙ v)) : ℚ)
      set m : ℚ := (finrank K K' : ℚ)
      have hn0 : (0 : ℚ) < n + 1 := by positivity
      have h5 : 2 * m * q - e < (m * bundleDegree L - e) / (n + 1) := by
        rw [lt_div_iff₀ hn0]
        have h6 : 2 * q * (n + 1) < d * n + bundleDegree L := by
          have h7 := mul_lt_mul_of_pos_right hq (mul_pos two_pos hn0)
          field_simp at h7
          linarith
        have h7 := mul_lt_mul_of_pos_left h6 h4
        have h8 := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℚ) n)
        linarith
      obtain ⟨q', h6, h7⟩ := exists_between h5
      refine .of_pull hι (.of_quotient hL' hv (ih (hL'.quotient _) hrank (h3 ▸ h7)) ?_)
      change m * q < (e + q') / 2
      linarith
    -- the gap to the slope shrinks by a fixed factor
    have : Nontrivial V := nontrivial_of_finrank_pos (R := K) (by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    set s : ℚ := bundleDegree L / (n + 1 + 1) with hs
    have hD : (bundleDegree L : ℚ) = s * (n + 1 + 1) := by
      rw [hs, div_mul_cancel₀ _ (by positivity)]
    set d : ℚ := (bundleDegree (restrict L (K ∙ v)) : ℚ)
    have hG : 0 < |s - d| + 1 := by positivity
    have h2 : ∀ j : ℕ, HasLine L (s - (3 / 4) ^ j * (|s - d| + 1)) := fun j => by
      induction j with
      | zero =>
        refine (hasLine_of_ne_zero hL hv).mono ?_
        have := le_abs_self (s - d)
        rw [pow_zero, one_mul]
        linarith
      | succ j ih =>
        refine h1 _ _ ih ?_
        have h3 : 0 < (3 / 4 : ℚ) ^ j * (|s - d| + 1) := by positivity
        rw [pow_succ, mul_right_comm, hD]
        set t : ℚ := (3 / 4 : ℚ) ^ j * (|s - d| + 1)
        have h4 : (s * (n + 1 + 1) - (s - t)) / (n + 1) = s + t / (n + 1) := by
          field_simp
          ring
        have h5 : 0 < t / (n + 1) := by positivity
        rw [h4]
        linarith
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (y := (3 / 4 : ℚ))
      (div_pos (sub_pos.2 (by push_cast at hq; exact hq)) hG) (by norm_num)
    rw [lt_div_iff₀ hG] at hj
    exact (h2 j).mono (by linarith)

/-- **Lines of almost the slope of a bundle** exist on finite extensions. -/
theorem hasLine (hL : IsLatticeFamily L) [Nontrivial V] {q : ℚ}
    (hq : q < bundleDegree L / finrank K V) : HasLine L q := by
  have h : finrank K V = finrank K V - 1 + 1 := (Nat.succ_pred finrank_pos.ne').symm
  refine hasLine_of_finrank_eq (finrank K V - 1) hL h ?_
  rw [h] at hq
  exact_mod_cast hq

end CurveField
