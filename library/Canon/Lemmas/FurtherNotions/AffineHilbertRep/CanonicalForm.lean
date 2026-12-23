import Canon.Lemmas.FurtherNotions.AffineHilbertRep.CellForm

/-!
# The canonical form on cell modules

The product of two diagrams `D`, `D'` from `t` to `n` points is the coefficient of `D* ∘ D'` at the
generator of the cell module `W_{t,z}(t)`.

## Main definitions

* `FurtherNotions.generatorCoeff`: the coefficient at the generator.
* `FurtherNotions.canonicalForm`: the form, conjugate linear in the first variable.

## Main results

* `FurtherNotions.canonicalForm_act`: the reflected diagram is adjoint to the diagram.
-/

namespace FurtherNotions

open AnnularTL

variable {t n p : ℕ} {z : ℂˣ} {δ : ℝ}

/-- The position of the outer point that is joined to the first inner point, zero if there is no
inner point. -/
def firstPos (D : Diagram t n) : ℤ :=
  if h : 0 < t then (D.arc (Sum.inl (0, ⟨0, h⟩))).elim Point.pos Point.pos else 0

/-- The position for a rotation. -/
theorem firstPos_rotation (ht : 0 < t) (c : ℤ) : firstPos (Diagram.rotation t c) = c := by
  rw [firstPos, dif_pos ht, Diagram.rotation_arc_inl]
  show Point.pos _ = c
  rw [Point.pos_shift]
  simp [Point.pos]

/-- The coefficient at the generator. -/
noncomputable def generatorCoeff (t : ℕ) (z : ℂˣ) : CellModule t z t →ₗ[ℂ] ℂ :=
  (cellRelations t z t).liftQ
    (Finsupp.linearCombination ℂ fun D : CellDiagram t t => ((z ^ firstPos D.diagram : ℂˣ) : ℂ)) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨ht, D, D', hD, rfl⟩
      obtain ⟨c, hc⟩ := Diagram.exists_eq_rotation D.diagram ht D.throughCount_eq
      rw [hc, (Diagram.rotation_comp_rotation 1 c).1] at hD
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, one_smul]
      rw [hD, hc, firstPos_rotation ht, firstPos_rotation ht, smul_eq_mul, ← Units.val_mul,
        ← zpow_one_add, add_comm, sub_self])

/-- Every vector at `t` points is a multiple of the generator. -/
theorem generatorCoeff_smul (v : CellModule t z t) :
    generatorCoeff t z v • CellModule.value z (Diagram.id t) = v := by
  have h : (LinearMap.toSpanSingleton ℂ _ (CellModule.value z (Diagram.id t))).comp
      (generatorCoeff t z) = LinearMap.id := CellModule.hom_ext fun D => by
    have hD : generatorCoeff t z (CellModule.classOf z D) = ((z ^ firstPos D.diagram : ℂˣ) : ℂ) :=
      (Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _)
    rw [LinearMap.comp_apply, hD, LinearMap.toSpanSingleton_apply, LinearMap.id_apply,
      ← CellModule.value_coe]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have h0 : D.diagram = Diagram.id 0 := by
        rw [Diagram.eq_concentric D.diagram, D.loops_eq]
        exact Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) rfl
      rw [h0, firstPos, dif_neg (lt_irrefl 0), zpow_zero, Units.val_one, one_smul]
    · obtain ⟨c, hc⟩ := Diagram.exists_eq_rotation D.diagram ht D.throughCount_eq
      rw [hc, firstPos_rotation ht, ← CellForm.value_shiftInner_zpow ht,
        ← (Diagram.comp_rotation _ c).1, Diagram.id_comp]
  exact congr($h v)

/-- The coefficient of the generator itself. -/
theorem generatorCoeff_id : generatorCoeff t z (CellModule.value z (Diagram.id t)) = 1 := by
  have h : (Diagram.id t).throughCount = t := (Diagram.throughCount_eq_iff _).2 fun _ => rfl
  have h0 : firstPos (Diagram.id t) = 0 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rfl
    · rw [← Diagram.rotation_zero, firstPos_rotation ht]
  refine (congrArg _ (CellModule.value_coe (z := z) ⟨Diagram.id t, h, rfl⟩)).trans
    ((Finsupp.linearCombination_single ℂ (1 : ℂ) _).trans ?_)
  rw [one_smul, h0, zpow_zero, Units.val_one]

/-- The product with a diagram: the coefficient of its reflection applied to a vector. -/
noncomputable def gram (δ : ℝ) (z : ℂˣ) (D : Diagram t n) : CellModule t z n →ₗ[ℂ] ℂ :=
  (generatorCoeff t z).comp (CellModule.act δ z D.adjoint)

/-- Composing with an outer diagram has the reflected diagram as its adjoint. -/
theorem gram_comp (a : Diagram n p) (D : Diagram t n) (w : CellModule t z p) :
    (δ : ℂ) ^ a.circles D * gram δ z (a.comp D) w =
      gram δ z D (CellModule.act δ z a.adjoint w) := by
  have h := congr($(CellModule.act_comp (z := z) (t := t) δ D.adjoint a.adjoint) w)
  rw [Diagram.circles_adjoint, ← Diagram.adjoint_comp, LinearMap.smul_apply] at h
  exact ((congrArg (generatorCoeff t z) h).trans (map_smul _ _ _)).symm

/-- The product with a diagram in which fewer than `t` curves join the circles is zero. -/
theorem gram_eq_zero {D : Diagram t n} (h : D.throughCount ≠ t) : gram δ z D = 0 := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun h0 => h (by
    subst h0
    exact (Diagram.throughCount_eq_iff _).2 fun x => x.2.elim0)
  refine LinearMap.ext fun w => ?_
  rw [gram, LinearMap.comp_apply, CellForm.act_adjoint_eq_zero _ ht h, map_zero,
    LinearMap.zero_apply]

/-- Turning the inner circle by one point multiplies the product by `z⁻¹`. -/
theorem gram_comp_rotation (ht : 0 < t) (D : Diagram t n) :
    gram δ z (D.comp (Diagram.rotation t 1)) = (z : ℂ)⁻¹ • gram δ z D := by
  refine LinearMap.ext fun w => ?_
  have h := congr($(CellModule.act_comp (z := z) (t := t) δ (Diagram.rotation t 1).adjoint
    D.adjoint) w)
  rw [Diagram.circles_adjoint, (Diagram.comp_rotation D 1).2, pow_zero, one_smul,
    ← Diagram.adjoint_comp, LinearMap.comp_apply, CellForm.adjoint_rotation,
    CellForm.act_rotation _ ht, zpow_neg_one, Units.val_inv_eq_inv_val] at h
  exact (congrArg (generatorCoeff t z) h).symm.trans (map_smul _ _ _)

/-- A closed curve around the hole multiplies the product by `z + z⁻¹`. -/
theorem gram_deleteLoops (D : Diagram t n) :
    gram δ z D = ((z : ℂ) + (z⁻¹ : ℂˣ)) ^ D.loops • gram δ z D.deleteLoops := by
  refine CellModule.hom_ext fun E => ?_
  rw [gram, LinearMap.comp_apply, LinearMap.smul_apply, gram, LinearMap.comp_apply,
    CellModule.act_classOf, CellModule.act_classOf, map_smul, map_smul, smul_comm]
  refine congrArg (_ • ·) ?_
  rw [← map_smul]
  refine congrArg _ ?_
  by_cases h : (D.adjoint.comp E.diagram).throughCount = t
  · rw [CellModule.value, dif_pos h, CellModule.value,
      dif_pos (show (D.deleteLoops.adjoint.comp E.diagram).throughCount = t from h), smul_smul,
      ← pow_add]
    refine congrArg₂ (· • ·) (congrArg (_ ^ ·) ?_) rfl
    show E.diagram.loops + D.loops + Gluing.essentialCircles D.adjoint E.diagram =
      D.loops + (E.diagram.loops + 0 + Gluing.essentialCircles D.adjoint E.diagram)
    omega
  · rw [CellModule.value, dif_neg h, CellModule.value,
      dif_neg (show ¬ (D.deleteLoops.adjoint.comp E.diagram).throughCount = t from h), smul_zero]

/-- The products with combinations of diagrams. -/
noncomputable def gramSum (δ : ℝ) (t : ℕ) (z : ℂˣ) (n : ℕ) :
    (CellDiagram t n →₀ ℂ) →ₗ⋆[ℂ] CellModule t z n →ₗ[ℂ] ℂ where
  toFun c := c.sum fun D a => (starRingEnd ℂ) a • gram δ z D.diagram
  map_add' c c' := Finsupp.sum_add_index' (fun D => by simp) fun D a b => by rw [map_add, add_smul]
  map_smul' a c := by
    rw [Finsupp.sum_smul_index' fun D => by simp, Finsupp.smul_sum]
    simp only [smul_eq_mul, map_mul, mul_smul]

/-- The products with one diagram. -/
theorem gramSum_single (D : CellDiagram t n) :
    gramSum δ t z n (Finsupp.single D 1) = gram δ z D.diagram := by
  show (Finsupp.single D (1 : ℂ)).sum (fun D a => (starRingEnd ℂ) a • gram δ z D.diagram) = _
  rw [Finsupp.sum_single_index (by simp), map_one, one_smul]

/-- The canonical form on the cell modules. -/
noncomputable def canonicalForm (δ : ℝ) (hz : 0 < t → ‖(z : ℂ)‖ = 1) (n : ℕ) :
    CellModule t z n →ₗ⋆[ℂ] CellModule t z n →ₗ[ℂ] ℂ :=
  (cellRelations t z n).liftQ (gramSum δ t z n) (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨ht, D, D', hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smulₛₗ, gramSum_single, gramSum_single, hD,
      gram_comp_rotation ht, Complex.inv_eq_conj (hz ht), sub_self])

/-- The form on the class of a diagram. -/
theorem canonicalForm_value (hz : 0 < t → ‖(z : ℂ)‖ = 1)
    (hr : (starRingEnd ℂ) ((z : ℂ) + (z⁻¹ : ℂˣ)) = (z : ℂ) + (z⁻¹ : ℂˣ)) (D : Diagram t n) :
    canonicalForm δ hz n (CellModule.value z D) = gram δ z D := by
  by_cases h : D.throughCount = t
  · rw [CellModule.value, dif_pos h, map_smulₛₗ, map_pow, hr, gram_deleteLoops]
    exact congrArg (_ • ·) (gramSum_single _)
  · rw [CellModule.value, dif_neg h, map_zero, gram_eq_zero h]

/-- The form on combinations of diagrams. -/
theorem canonicalForm_mk (hz : 0 < t → ‖(z : ℂ)‖ = 1) (c c' : CellDiagram t n →₀ ℂ) :
    canonicalForm δ hz n (Submodule.Quotient.mk c) (Submodule.Quotient.mk c') =
      c.sum fun D a => c'.sum fun D' b => (starRingEnd ℂ) a * b *
        ((δ : ℂ) ^ D.diagram.adjoint.circles D'.diagram *
          generatorCoeff t z (CellModule.value z (D.diagram.adjoint.comp D'.diagram))) := by
  have h1 : ∀ D D' : CellDiagram t n, gram δ z D.diagram (CellModule.classOf z D') =
      (δ : ℂ) ^ D.diagram.adjoint.circles D'.diagram *
        generatorCoeff t z (CellModule.value z (D.diagram.adjoint.comp D'.diagram)) :=
    fun D D' => by
      rw [gram, LinearMap.comp_apply, CellModule.act_classOf, map_smul, smul_eq_mul]
  have h2 : (Submodule.Quotient.mk c' : CellModule t z n) =
      c'.sum fun D' b => b • CellModule.classOf z D' := by
    conv_lhs => rw [← Finsupp.sum_single c']
    refine (map_finsuppSum (cellRelations t z n).mkQ c' _).trans (Finsupp.sum_congr fun D' _ => ?_)
    rw [CellModule.classOf, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rfl
  show (c.sum fun D a => (starRingEnd ℂ) a • gram δ z D.diagram) _ = _
  rw [Finsupp.sum, LinearMap.sum_apply, h2]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [LinearMap.smul_apply, map_finsuppSum, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun D' _ => ?_
  rw [map_smul, h1, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The reflected diagram is adjoint to the diagram. -/
theorem canonicalForm_act (hz : 0 < t → ‖(z : ℂ)‖ = 1)
    (hr : (starRingEnd ℂ) ((z : ℂ) + (z⁻¹ : ℂˣ)) = (z : ℂ) + (z⁻¹ : ℂˣ)) (a : Diagram n p)
    (v : CellModule t z n) (w : CellModule t z p) :
    canonicalForm δ hz p (CellModule.act δ z a v) w =
      canonicalForm δ hz n v (CellModule.act δ z a.adjoint w) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, h, h']
  | single D b =>
    have hD : (Submodule.Quotient.mk (Finsupp.single D b) : CellModule t z n) =
        b • CellModule.value z D.diagram := by
      rw [CellModule.value_coe, CellModule.classOf, ← Submodule.Quotient.mk_smul,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hD, map_smul, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, LinearMap.smul_apply,
      CellModule.act_value, map_smulₛₗ, LinearMap.smul_apply, canonicalForm_value hz hr,
      canonicalForm_value hz hr, map_pow, Complex.conj_ofReal]
    exact congrArg ((starRingEnd ℂ) b • ·) (gram_comp a D.diagram w)

/-- The form is one at the generator. -/
theorem canonicalForm_id (hz : 0 < t → ‖(z : ℂ)‖ = 1)
    (hr : (starRingEnd ℂ) ((z : ℂ) + (z⁻¹ : ℂˣ)) = (z : ℂ) + (z⁻¹ : ℂˣ)) :
    canonicalForm δ hz t (CellModule.value z (Diagram.id t))
      (CellModule.value z (Diagram.id t)) = 1 := by
  rw [canonicalForm_value hz hr, gram, Diagram.adjoint_id, CellModule.act_id]
  exact generatorCoeff_id

/-- An invariant form that is one at the generator is the canonical one. -/
theorem eq_canonicalForm (hz : 0 < t → ‖(z : ℂ)‖ = 1)
    {B : ∀ n, CellModule t z n →ₗ⋆[ℂ] CellModule t z n →ₗ[ℂ] ℂ}
    (hB : ∀ (n p : ℕ) (a : Diagram n p) (v : CellModule t z n) (w : CellModule t z p),
      B p (CellModule.act δ z a v) w = B n v (CellModule.act δ z a.adjoint w))
    (h1 : B t (CellModule.value z (Diagram.id t)) (CellModule.value z (Diagram.id t)) = 1) (n : ℕ) :
    B n = canonicalForm δ hz n := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h,
      h']
  | single D b =>
    have hD : (Submodule.Quotient.mk (Finsupp.single D b) : CellModule t z n) =
        b • CellModule.classOf z D := by
      rw [CellModule.classOf, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul,
        mul_one]
    rw [hD, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, LinearMap.smul_apply]
    refine congrArg ((starRingEnd ℂ) b • ·) ?_
    have h2 := hB t n D.diagram (CellModule.value z (Diagram.id t)) w
    rw [CellModule.act_value, Diagram.circles_id_right, pow_zero, one_smul, Diagram.comp_id,
      CellModule.value_coe, ← generatorCoeff_smul (CellModule.act δ z D.diagram.adjoint w),
      map_smul, h1, smul_eq_mul, mul_one] at h2
    exact h2.trans (congr($(gramSum_single D) w)).symm

end FurtherNotions
