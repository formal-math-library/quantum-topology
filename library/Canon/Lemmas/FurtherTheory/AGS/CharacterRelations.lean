import Canon.Lemmas.FurtherTheory.AGS.FlatHolonomy
import Canon.Lemmas.FurtherTheory.AGS.MarkedProjection

/-!
# The projections of the loops of a surface

In a modular category the quantum characters of the loop around the cilium and of the loops around
the marked points are central and multiply by the fusion rules.  So the projections `χ^a` of these
loops are central orthogonal idempotents with sum `1`, and `χ^a` imposes on the invariant elements
the relations that give the quantum characters the values of the class `a`.

## Main results

* `AGS.quantumCharacter_surface`: the quantum characters.
* `DefectTQFT.characterProjection_surface`: the projections.
* `DefectTQFT.invariantMul_characterProjection_eq_iff`: the relations that they impose.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat FurtherTheory.AGS

namespace AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The product of invariant elements is associative. -/
theorem invariantMul_assoc (x y z : 𝟙_ C ⟶ A) :
    invariantMul (invariantMul x y) z = invariantMul x (invariantMul y z) := by
  have h1 : (invariantMul x y ⊗ₘ z) = (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫ μ[A] ▷ A := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [invariantMul]
  have h2 : (x ⊗ₘ invariantMul y z) = 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ (y ⊗ₘ z)) ≫ A ◁ μ[A] := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [invariantMul]
  conv_lhs => rw [invariantMul, h1]
  conv_rhs => rw [invariantMul, h2]
  simp only [Category.assoc, MonObj.mul_assoc]
  rw [associator_naturality_assoc]
  monoidal

end AGS

namespace DefectTQFT

open _root_.AGS

section Projections

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {A : C} [IsAlgClosed k] [Fintype (TensorCat.SimpleClass C)]

/-- **The projection reads off a class.** If the characters of `M` are those of the class `x`,
the projection at `a` is `u` for `a = x` and `0` otherwise. -/
theorem characterProjection_of_character [DecidableEq (TensorCat.SimpleClass C)]
    (h : IsModular k θ) (M : Monodromy A) (x : TensorCat.SimpleClass C) (u : 𝟙_ C ⟶ A)
    (hM : ∀ b : TensorCat.SimpleClass C,
      quantumTrace θ M b.out = (sMatrix k θ x b / ribbonScalarDim k θ x.out) • u)
    (a : TensorCat.SimpleClass C) :
    characterProjection k θ M a = if a = x then u else 0 := by
  rw [characterProjection]
  simp only [hM]
  exact smul_smul_finsum_sPairing_dual h a x u

/-- In a modular category the projections add up to the character of the unit object. -/
theorem sum_characterProjection [IsFusion k C]
    (h : IsModular k θ) (M : Monodromy A) :
    ∑ a : TensorCat.SimpleClass C, characterProjection k θ M a =
      quantumTrace θ M (SimpleClass.unit k C).out := by
  classical
  have hD : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
  have hs : ∀ b : TensorCat.SimpleClass C, ∑ a : TensorCat.SimpleClass C,
      ribbonScalarDim k θ a.out * endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) =
        if b = SimpleClass.unit k C then premodularDim k θ else 0 := fun b => by
    obtain ⟨j⟩ := SimpleClass.nonempty_dual_out_iso k b ((b.out)ᘁ : C)
    simp only [fun a : TensorCat.SimpleClass C =>
      show endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) =
          sMatrix k θ a (SimpleClass.dual k b) by rw [sMatrix, sPairing_congr θ (Iso.refl _) j],
      h.1.2.sum_ribbonScalarDim_mul_sMatrix k (h.isUnit_det_sMatrix k)]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · rw [← SimpleClass.dual_dual k b, e, SimpleClass.dual_unit]
    · rw [e, SimpleClass.dual_unit]
  simp only [characterProjection, finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, hs]
  rw [Finset.sum_eq_single (SimpleClass.unit k C) (fun b _ hb => by simp [if_neg hb])
    fun hx => absurd (Finset.mem_univ _) hx, if_pos rfl, inv_mul_cancel₀ hD, one_smul]

omit [BraidedCategory C] [RightRigidCategory C] [IsAlgClosed k]
  [Fintype (TensorCat.SimpleClass C)] in
/-- The product of invariant elements is bilinear. -/
theorem invariantMul_sum_smul [MonoidalPreadditive C] [MonoidalLinear k C] [MonObj A] {ι : Type*}
    [Fintype ι] (f g : ι → k) (u v : ι → (𝟙_ C ⟶ A)) :
    invariantMul (∑ i, f i • u i) (∑ j, g j • v j) =
      ∑ i, ∑ j, (f i * g j) • invariantMul (u i) (v j) := by
  simp only [invariantMul, MonoidalCategory.tensorHom_def, sum_whiskerRight, whiskerLeft_sum,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [_root_.mul_comm]

/-- The characters are recovered from the projections. -/
theorem quantumTrace_eq_sum [IsFusion k C] (h : IsModular k θ) (M : Monodromy A)
    (b : TensorCat.SimpleClass C) :
    quantumTrace θ M b.out = ∑ x : TensorCat.SimpleClass C,
      (sMatrix k θ x b / ribbonScalarDim k θ x.out) • characterProjection k θ M x := by
  classical
  have hD : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
  have ho : ∀ b' : TensorCat.SimpleClass C, ∑ x : TensorCat.SimpleClass C,
      sMatrix k θ x b * endScalar k (sPairing θ x.out ((b'.out)ᘁ : C)) =
        if b' = b then premodularDim k θ else 0 := fun b' => by
    rw [← sum_sPairing_dual_mul_sMatrix h b' b]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm, sMatrix_symm k θ b x]
    congr 1
    have hs := h.1.2.dualSMatrix_symm k (θ := θ) x b'
    simp only [dualSMatrix_apply] at hs
    rw [sPairing_symm θ x.out ((b'.out)ᘁ : C), sPairing_symm θ b'.out ((x.out)ᘁ : C)]
    exact hs.symm
  simp only [characterProjection, finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ x b' : TensorCat.SimpleClass C,
      sMatrix k θ x b / ribbonScalarDim k θ x.out * ((premodularDim k θ)⁻¹ *
        (ribbonScalarDim k θ x.out * endScalar k (sPairing θ x.out ((b'.out)ᘁ : C)))) =
      (premodularDim k θ)⁻¹ *
        (sMatrix k θ x b * endScalar k (sPairing θ x.out ((b'.out)ᘁ : C))) := fun x b' => by
    have := ribbonScalarDim_ne_zero k θ x.out
    field_simp
  simp only [e, ← Finset.mul_sum, ho]
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp [if_neg hb])
    fun hx => absurd (Finset.mem_univ _) hx, if_pos rfl, inv_mul_cancel₀ hD, one_smul]

variable [DecidableEq (TensorCat.SimpleClass C)]

/-- If the characters of `M` multiply by the fusion rules, the projections are orthogonal
idempotents. -/
theorem invariantMul_characterProjection [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFusion k C] [MonObj A] (h : IsModular k θ) (M : Monodromy A)
    (hM : ∀ b b' : TensorCat.SimpleClass C,
      invariantMul (quantumTrace θ M b.out) (quantumTrace θ M b'.out) =
        ∑ w : TensorCat.SimpleClass C,
          (fusionCoeff k b.out b'.out w.out : k) • quantumTrace θ M w.out)
    (a a' : TensorCat.SimpleClass C) :
    invariantMul (characterProjection k θ M a) (characterProjection k θ M a') =
      if a = a' then characterProjection k θ M a else 0 := by
  have hv : ∀ b b' : TensorCat.SimpleClass C,
      invariantMul (quantumTrace θ M b.out) (quantumTrace θ M b'.out) =
        ∑ x : TensorCat.SimpleClass C, (sMatrix k θ x b / ribbonScalarDim k θ x.out *
          (sMatrix k θ x b' / ribbonScalarDim k θ x.out)) • characterProjection k θ M x := by
    intro b b'
    rw [hM b b']
    simp only [quantumTrace_eq_sum k h M, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => congrArg (· • _) ?_
    have := ribbonScalarDim_ne_zero k θ x.out
    rw [div_mul_div_comm, sMatrix_mul_sMatrix k θ h.1.2.1 x b b']
    simp only [mul_div, ← Finset.sum_div]
    field_simp
  have ha : ∀ a x : TensorCat.SimpleClass C, ∑ b : TensorCat.SimpleClass C,
      (premodularDim k θ)⁻¹ * (ribbonScalarDim k θ a.out *
        endScalar k (sPairing θ a.out ((b.out)ᘁ : C))) *
          (sMatrix k θ x b / ribbonScalarDim k θ x.out) = if a = x then 1 else 0 := by
    intro a x
    simp only [_root_.mul_assoc, ← Finset.mul_sum, mul_div, ← Finset.sum_div,
      sum_sPairing_dual_mul_sMatrix h a x]
    have := ribbonScalarDim_ne_zero k θ x.out
    have hD : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
    split_ifs with e
    · subst e; field_simp
    · simp
  have hc : ∀ c : TensorCat.SimpleClass C, characterProjection k θ M c =
      ∑ b : TensorCat.SimpleClass C, ((premodularDim k θ)⁻¹ * (ribbonScalarDim k θ c.out *
        endScalar k (sPairing θ c.out ((b.out)ᘁ : C)))) • quantumTrace θ M b.out := fun c => by
    simp only [characterProjection, finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
  set P := characterProjection k θ M with hP
  rw [hc a, hc a', invariantMul_sum_smul]
  trans ∑ x : TensorCat.SimpleClass C,
      ((if a = x then (1 : k) else 0) * if a' = x then (1 : k) else 0) • P x
  · simp only [← ha, Finset.sum_mul_sum, Finset.sum_smul, hv, Finset.smul_sum, smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    ring
  · by_cases e : a = a'
    · subst e
      simp [ite_smul, hc]
    · rw [if_neg e]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases e' : a = x
        · subst e'; simp [Ne.symm e]
        · simp [e']

end Projections

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] {θ κ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
  (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

include h in
/-- **The quantum characters of a surface are central and obey the fusion rules**: those of the loop
around the cilium and those of the loop around each marked point. -/
theorem _root_.AGS.quantumCharacter_surface (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ}
    {M N : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (hN : N = M ∨ ∃ j, N = loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))
    (a b : TensorCat.SimpleClass C) :
    invariantMul (quantumCharacter κ N a.out) (quantumCharacter κ N b.out) =
        ∑ c : TensorCat.SimpleClass C, (fusionCoeff k a.out b.out c.out : k) •
          quantumCharacter κ N c.out ∧
      quantumCharacter κ N (SimpleClass.unit k C).out = η[(graphAlgebra F g m).X] ∧
      ∀ x, invariantMul (quantumCharacter κ N a.out) x =
        invariantMul x (quantumCharacter κ N a.out) := by
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  have h0 : ∀ x : TensorCat.SimpleClass C,
      sMatrix k θ x (SimpleClass.unit k C) / ribbonScalarDim k θ x.out = 1 := fun x => by
    rw [sMatrix_symm, sMatrix_unit_left, div_self (ribbonScalarDim_ne_zero k θ x.out)]
  have h1 : ∀ K, labelOperator k act K η[(graphAlgebra F g m).X] = 𝟙 _ := fun K => by
    show (λ_ _).inv ≫ η[(graphAlgebra F g m).X] ▷ _ ≫ act _ = _
    rw [ha.one_comp, Iso.inv_hom_id]
  rcases hN with rfl | ⟨j, rfl⟩
  · refine ⟨ha.bijective_labelOperator.1 (funext fun K => ?_),
      ha.bijective_labelOperator.1 (funext fun K => ?_), ha.central_boundary hκ hM _⟩
    · show labelOperator k act K _ = labelOperator k act K _
      simp only [ha.labelOperator_mul, map_sum, map_smul, ha.labelOperator_boundary hκ hM]
      exact loop_comp_loop h.1.2.1 a b _
    · show labelOperator k act K _ = labelOperator k act K _
      rw [ha.labelOperator_boundary hκ hM, h1]
      obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) (labelSpace F g K)
      simp only [loopAround_eq_sum (k := k) h.1.2.1 D, h0, one_smul]
      exact D.total
  · have hq : ∀ c : TensorCat.SimpleClass C, quantumCharacter κ
        (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j)) c.out =
          quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) c.out := by
      intro c
      rw [quantumCharacter_eq_quantumTrace hκ, loopMonodromy_eq_scale hM.1, Monodromy.scale_scale,
        add_neg_cancel, Monodromy.scale_zero]
    have hm : ∀ K (c : TensorCat.SimpleClass C), labelOperator k act K (quantumTrace θ
      (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) c.out) = _ := ha.marked j
    simp only [hq]
    refine ⟨ha.bijective_labelOperator.1 (funext fun K => ?_),
      ha.bijective_labelOperator.1 (funext fun K => ?_), ha.central_marked j a⟩
    · show labelOperator k act K _ = labelOperator k act K _
      simp only [ha.labelOperator_mul, map_sum, map_smul, hm, Linear.comp_smul,
        Category.comp_id, smul_smul, ← Finset.sum_smul]
      congr 1
      have hd := ribbonScalarDim_ne_zero k θ (K j).out
      have e := sMatrix_mul_sMatrix k θ h.1.2.1 (K j) a b
      simp only [div_eq_mul_inv, ← _root_.mul_assoc, ← Finset.sum_mul]
      field_simp
      rw [← e, _root_.mul_comm]
    · show labelOperator k act K _ = labelOperator k act K _
      rw [hm, h1, h0, one_smul]

include h in
/-- **The projections `χ^a` of a surface are central orthogonal idempotents with sum `1`**: those of
the loop around the cilium and those of the loop around each marked point. -/
theorem characterProjection_surface [DecidableEq (TensorCat.SimpleClass C)]
    (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ}
    {M N : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (hN : N = M ∨ ∃ j, N = loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))
    {χ : TensorCat.SimpleClass C → (𝟙_ C ⟶ (graphAlgebra F g m).X)}
    (hχ : ∀ a, χ a = characterProjection k θ (Monodromy.scale κ 1 N) a) :
    (∀ a b, invariantMul (χ a) (χ b) = if a = b then χ a else 0) ∧
      ∑ a, χ a = η[(graphAlgebra F g m).X] ∧
      ∀ a x, invariantMul (χ a) x = invariantMul x (χ a) := by
  obtain rfl := funext hχ
  have hq := quantumCharacter_surface h F hκ hM hN
  simp only [quantumCharacter_eq_quantumTrace hκ] at hq
  refine ⟨invariantMul_characterProjection k h _ fun a b => (hq a b).1,
    (sum_characterProjection k h _).trans (hq (SimpleClass.unit k C) (SimpleClass.unit k C)).2.1,
    fun a x => ?_⟩
  have hx := fun b => (hq b b).2.2 x
  simp only [characterProjection, finsum_eq_sum_of_fintype, invariantMul,
    MonoidalCategory.tensorHom_def, sum_whiskerRight, whiskerLeft_sum,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul] at hx ⊢
  simp only [hx]

include h in
/-- **The projection `χ^a` imposes the relations `Φ^a`**: it fixes an invariant element `x` exactly
when the quantum characters `c^b` of the loop have on `x` the values `s_{a b} / d(a)`. -/
theorem invariantMul_characterProjection_eq_iff (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ}
    {M N : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (hN : N = M ∨ ∃ j, N = loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))
    (a : TensorCat.SimpleClass C) (x : 𝟙_ C ⟶ (graphAlgebra F g m).X) :
    invariantMul x (characterProjection k θ (Monodromy.scale κ 1 N) a) = x ↔
      ∀ b : TensorCat.SimpleClass C, invariantMul x (quantumCharacter κ N b.out) =
        (sMatrix k θ a b / ribbonScalarDim k θ a.out) • x := by
  classical
  have ho := (characterProjection_surface h F hκ hM hN fun _ => rfl).1
  simp only [quantumCharacter_eq_quantumTrace hκ]
  refine ⟨fun e b => ?_, fun e => ?_⟩
  · have hl := isLinearMap_invariantMul k (characterProjection k θ (Monodromy.scale κ 1 N) a)
    have hc : invariantMul (characterProjection k θ (Monodromy.scale κ 1 N) a)
        (quantumTrace θ (Monodromy.scale κ 1 N) b.out) =
          (sMatrix k θ a b / ribbonScalarDim k θ a.out) •
            characterProjection k θ (Monodromy.scale κ 1 N) a := by
      rw [quantumTrace_eq_sum k h, ← IsLinearMap.mk'_apply hl, map_sum]
      simp only [map_smul, IsLinearMap.mk'_apply, ho, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [← e, invariantMul_assoc, hc, (isLinearMap_invariantMul k x).map_smul]
  · rw [← characterProjection_scalarFamily_mul, characterProjection_of_character k h _ a x
      (fun b => (quantumTrace_scalarFamily_mul θ x _ b.out).trans (e b)), if_pos rfl]

end DefectTQFT
