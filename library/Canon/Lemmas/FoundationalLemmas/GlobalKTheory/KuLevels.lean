import Canon.AlgebraicTopology.KTheory.Global.Connective
import Canon.Lemmas.GlobalKTheory.Examples
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The levels of connective global K-theory

Properties of the spaces `C(Sym(ℂⁿ), Sⁿ)` and of their structure maps: the levels above zero are
connected, the level zero is `S⁰` by the unit, labelled lines depend continuously on their labels
(they add up when labels collide and disappear at infinity), the product of symmetric algebras in
disjoint variables is an isometric isomorphism, and a rotation moves a line as it moves its label.
-/

open MvPolynomial GlobalKTheory
open scoped InnerProductSpace OnePoint Matrix TensorProduct

noncomputable section

namespace FoundationalLemmas.KuLevels

variable {n p k r : ℕ}

/-- A configuration of labelled subspaces is in the connected component of the empty one: push
all labels to infinity. -/
theorem mem_connectedComponent_base (E : Level (n + 1)) :
    E ∈ connectedComponent (levelBase (n + 1) : Level (n + 1)) := by
  obtain ⟨i, l, C, hC, -⟩ := Config.exists_mk'_eq E
  have hc : Continuous fun m : Fin i → OnePoint (Fin (n + 1) → ℝ) =>
      (LabelledConfiguration.mk' ∞ m C : Level (n + 1)) :=
    haveI := C.finiteDimensional_iSup
    Config.continuous_mk'_of (k := fun m => m) (F := fun _ => C) (⨆ a, C.space a) continuous_id
      (fun _ a => le_iSup C.space a) fun _ => continuous_const
  have hbase : LabelledConfiguration.mk' ∞ (fun _ => ∞) C = (levelBase (n + 1) : Level (n + 1)) :=
    level_ext fun w => by
      rw [Config.space_mk' _ _ (OnePoint.coe_ne_infty w)]
      simp only [(OnePoint.infty_ne_coe w), iSup_false, iSup_bot]
      exact (space_empty (w : OnePoint (Fin (n + 1) → ℝ))).symm
  exact (isPreconnected_range hc).subset_connectedComponent ⟨_, hbase⟩ ⟨l, hC⟩

/-- The levels `ku(ℝⁿ)` for `n ≥ 1` are connected. -/
theorem connectedSpace_level (n : ℕ) : ConnectedSpace (Level (n + 1)) :=
  connectedSpace_iff_connectedComponent.2
    ⟨levelBase (n + 1), Set.eq_univ_of_forall mem_connectedComponent_base⟩

/-- Two configurations of `C(Sym(ℂ⁰), S⁰)` agree when they agree at the point other than
infinity. -/
theorem level_zero_ext {E F : Level 0}
    (h : E.space ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) =
      F.space ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) : E = F :=
  level_ext fun w => by rw [Subsingleton.elim w 0]; exact h

/-- The unit `S⁰ → ku(0)` is bijective: the only subspaces of `Sym(0) = ℂ` are `0` and `ℂ`. -/
theorem bijective_unitPoint_zero : Function.Bijective (unitPoint 0) := by
  have hline : (ℂ ∙ (1 : Fock 0)) = ⊤ := Submodule.eq_top_iff'.2 fun f => by
    refine Submodule.mem_span_singleton.2 ⟨coeff 0 (Fock.poly f), ?_⟩
    show coeff 0 (Fock.poly f) • (1 : MvPolynomial (Fin 0) ℂ) = Fock.poly f
    rw [smul_eq_C_mul, mul_one]
    exact (eq_C_of_isEmpty _).symm
  have hone : (unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))).space
      ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = ⊤ := by
    rw [space_unitPoint, if_pos rfl, hline]
  have hinf : (unitPoint 0 ∞).space ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = ⊥ := by
    rw [unitPoint_infty]
    exact space_empty ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  have htb : (⊤ : Submodule ℂ (Fock 0)) ≠ ⊥ := fun e =>
    one_ne_zero (α := MvPolynomial (Fin 0) ℂ)
      ((Submodule.mem_bot ℂ).1 (e.le (Submodule.mem_top : (1 : Fock 0) ∈ _)))
  refine ⟨fun v w hvw => ?_, fun E => ?_⟩
  · have h := congrArg (fun E : Level 0 => E.space ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) hvw
    induction v using OnePoint.rec with
    | infty =>
      induction w using OnePoint.rec with
      | infty => rfl
      | coe w =>
        rw [Subsingleton.elim w 0] at h
        exact absurd (hone.symm.trans (h.symm.trans hinf)) htb
    | coe v =>
      induction w using OnePoint.rec with
      | infty =>
        rw [Subsingleton.elim v 0] at h
        exact absurd (hone.symm.trans (h.trans hinf)) htb
      | coe w => rw [Subsingleton.elim v w]
  · by_cases h : E.space ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = ⊥
    · exact ⟨∞, level_zero_ext (hinf.trans h.symm)⟩
    · refine ⟨((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)), level_zero_ext (hone.trans ?_)⟩
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      refine (Submodule.eq_top_iff'.2 fun f => ?_).symm
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hline.ge (Submodule.mem_top (x := x)))
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 (hline.ge (Submodule.mem_top (x := f)))
      have hc : c ≠ 0 := fun hc => hx0 (by rw [hc, zero_smul])
      simpa [smul_smul, hc] using Submodule.smul_mem _ (d / c) hx

/-- The unit `S⁰ → ku(0)` is a homeomorphism. -/
theorem isHomeomorph_unitPoint_zero : IsHomeomorph (unitPoint 0) := by
  have := GlobalKTheory.t2Space_level 0
  exact isHomeomorph_iff_continuous_bijective.2
    ⟨continuous_unitPoint 0, bijective_unitPoint_zero⟩

/-- Lines through fixed orthogonal elements, with labels in the sphere. -/
theorem continuous_mk'_lineFamily (v : Fin r → Fock n)
    (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0) :
    Continuous fun m : Fin r → OnePoint (Fin n → ℝ) =>
      (LabelledConfiguration.mk' ∞ m (lineFamily v hv) : Level n) :=
  haveI := (lineFamily v hv).finiteDimensional_iSup
  Config.continuous_mk'_of (k := fun m => m) (F := fun _ => lineFamily v hv)
    (⨆ a, (lineFamily v hv).space a) continuous_id
    (fun _ a => le_iSup (lineFamily v hv).space a) fun _ => continuous_const

/-- Labelled lines depend continuously on their labels, also where labels collide. -/
theorem continuous_labelledLines (v : Fin r → Fock n) (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0) :
    Continuous fun m : Fin r → Fin n → ℝ => (labelledLines v hv m : Level n) :=
  (continuous_mk'_lineFamily v hv).comp
    (continuous_pi fun a => OnePoint.continuous_coe.comp (continuous_apply a))

/-- Lines whose common label runs to infinity tend to the empty configuration. -/
theorem tendsto_labelledLines_base (v : Fin r → Fock n)
    (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0) :
    Filter.Tendsto (fun w : Fin n → ℝ => (labelledLines v hv fun _ => w : Level n))
      (Filter.coclosedCompact _) (nhds (levelBase n)) := by
  have hbase : LabelledConfiguration.mk' ∞ (fun _ => ∞) (lineFamily v hv) =
      (levelBase n : Level n) :=
    level_ext fun w => by
      rw [Config.space_mk' _ _ (OnePoint.coe_ne_infty w)]
      simp only [(OnePoint.infty_ne_coe w), iSup_false, iSup_bot]
      exact (space_empty (w : OnePoint (Fin n → ℝ))).symm
  rw [← hbase]
  exact ((continuous_mk'_lineFamily v hv).tendsto _).comp
    (tendsto_pi_nhds.2 fun _ => OnePoint.tendsto_coe_infty)

/-- Lines with one label add up to the span of their elements at that label. -/
theorem space_labelledLines_const (v : Fin r → Fock n) (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0)
    (w : Fin n → ℝ) :
    (labelledLines v hv fun _ => w).space (w : OnePoint (Fin n → ℝ)) =
      Submodule.span ℂ (Set.range v) := by
  rw [space_labelledLines, Submodule.span_range_eq_iSup]
  simp

/-- Orthogonal nonzero lines at one label give a subspace of dimension their number; in
particular there are points of `ku` with a plane at a single label. -/
theorem finrank_space_labelledLines_const (v : Fin r → Fock n)
    (hv : ∀ a b, a ≠ b → ⟪v a, v b⟫_ℂ = 0) (h0 : ∀ a, v a ≠ 0) (w : Fin n → ℝ) :
    Module.finrank ℂ ↥((labelledLines v hv fun _ => w).space (w : OnePoint (Fin n → ℝ))) = r := by
  rw [space_labelledLines_const, finrank_span_eq_card
    (linearIndependent_of_ne_zero_of_inner_eq_zero h0 fun a b hab => hv a b hab), Fintype.card_fin]

/-- The product in disjoint variables on the tensor product of the symmetric algebras. -/
def mulTensor (h : n + p = k) : Fock n ⊗[ℂ] Fock p →ₗ[ℂ] Fock k :=
  TensorProduct.lift (Fock.mulMap h)

/-- The product in disjoint variables preserves inner products. -/
theorem inner_mulTensor (h : n + p = k) (x y : Fock n ⊗[ℂ] Fock p) :
    ⟪mulTensor h x, mulTensor h y⟫_ℂ = ⟪x, y⟫_ℂ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul c d =>
      rw [mulTensor, TensorProduct.lift.tmul, TensorProduct.lift.tmul, Fock.inner_mulMap,
        TensorProduct.inner_tmul]
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]

/-- `Sym(ℂⁿ) ⊗ Sym(ℂᵖ) → Sym(ℂᵏ)` is onto for `n + p = k`. -/
theorem surjective_mulTensor (h : n + p = k) : Function.Surjective (mulTensor h) := by
  intro f
  show f ∈ LinearMap.range (mulTensor h)
  subst h
  change MvPolynomial (Fin (n + p)) ℂ at f
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c • ((1 : Fock n) ⊗ₜ[ℂ] (1 : Fock p)), ?_⟩
    rw [map_smul, mulTensor, TensorProduct.lift.tmul, Fock.mulMap_apply, map_one, map_one, mul_one]
    show c • (1 : MvPolynomial (Fin (n + p)) ℂ) = C c
    rw [smul_eq_C_mul, mul_one]
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | mul_X f i hf =>
    obtain ⟨z, hz⟩ := hf
    let T : Fock n ⊗[ℂ] Fock p →ₗ[ℂ] Fock n ⊗[ℂ] Fock p :=
      Fin.addCases (motive := fun _ => _)
        (fun a => TensorProduct.map (LinearMap.mulRight ℂ (varPow a 1)) LinearMap.id)
        (fun b => TensorProduct.map LinearMap.id (LinearMap.mulRight ℂ (varPow b 1))) i
    refine ⟨T z, ?_⟩
    have key : mulTensor rfl ∘ₗ T =
        LinearMap.mulRight ℂ (Fock.poly.symm (X i) : Fock (n + p)) ∘ₗ mulTensor rfl := by
      refine TensorProduct.ext' fun a b => ?_
      induction i using Fin.addCases with
      | left j =>
        simp only [T, Fin.addCases_left, LinearMap.comp_apply, TensorProduct.map_tmul, mulTensor,
          TensorProduct.lift.tmul, Fock.mulMap_apply, LinearMap.mulRight_apply, LinearMap.id_apply,
          map_mul]
        rw [mul_right_comm]
        congr 1
        show rename (Fock.inlIdx rfl) ((X j : MvPolynomial (Fin n) ℂ) ^ 1) = X _
        rw [pow_one, rename_X]
        rfl
      | right j =>
        simp only [T, Fin.addCases_right, LinearMap.comp_apply, TensorProduct.map_tmul, mulTensor,
          TensorProduct.lift.tmul, Fock.mulMap_apply, LinearMap.mulRight_apply, LinearMap.id_apply,
          map_mul]
        rw [mul_assoc]
        congr 2
        show rename (Fock.inrIdx rfl) ((X j : MvPolynomial (Fin p) ℂ) ^ 1) = X _
        rw [pow_one, rename_X]
        rfl
    exact (LinearMap.congr_fun key z).trans (congrArg (· * _) hz)

/-- The isometric isomorphism `Sym(ℂⁿ) ⊗ Sym(ℂᵖ) ≅ Sym(ℂⁿ⁺ᵖ)` through which `ku` multiplies. -/
theorem exists_isometryEquiv_mulMap (h : n + p = k) :
    ∃ e : Fock n ⊗[ℂ] Fock p ≃ₗᵢ[ℂ] Fock k, ∀ a b, e (a ⊗ₜ b) = Fock.mulMap h a b := by
  obtain ⟨f, hf⟩ : ∃ f : Fock n ⊗[ℂ] Fock p →ₗᵢ[ℂ] Fock k, ∀ x, f x = mulTensor h x :=
    ⟨(mulTensor h).isometryOfInner (inner_mulTensor h), fun _ => rfl⟩
  have hs : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := surjective_mulTensor h y
    exact ⟨x, (hf x).trans hx⟩
  refine ⟨LinearIsometryEquiv.ofSurjective f hs, fun a b => ?_⟩
  rw [LinearIsometryEquiv.coe_ofSurjective, hf, mulTensor, TensorProduct.lift.tmul]

/-- A quarter turn sends `X₀` to `X₁` and `X₁` to `-X₀`. -/
theorem act_quarterTurn (A : Matrix.orthogonalGroup (Fin 2) ℝ) (hA : A.1 = !![0, -1; 1, 0]) :
    Fock.act A.1 (varPow (0 : Fin 2) 1 + varPow 1 1) =
      varPow (1 : Fin 2) 1 - varPow 0 1 := by
  have h0 : Fock.subst A.1 ((X 0 : MvPolynomial (Fin 2) ℂ) ^ 1) = X 1 ^ 1 := by
    simp [Fock.subst, hA]
  have h1 : Fock.subst A.1 ((X 1 : MvPolynomial (Fin 2) ℂ) ^ 1) =
      (-1 : ℂ) • (X 0 : MvPolynomial (Fin 2) ℂ) ^ 1 := by
    simp [Fock.subst, hA]
  have e0 : Fock.act A.1 (varPow (0 : Fin 2) 1) = varPow 1 1 := h0
  have e1 : Fock.act A.1 (varPow (1 : Fin 2) 1) = (-1 : ℂ) • varPow 0 1 := h1
  rw [map_add, e0, e1, neg_one_smul, ← sub_eq_add_neg]

/-- A quarter turn moves the line of `X₀ + X₁` at `(1, 0)` to the line of `X₁ - X₀` at
`(0, 1)`. -/
theorem space_act_quarterTurn (A : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hA : A.1 = !![0, -1; 1, 0]) :
    (levelAct A (labelledLines (r := 1) (fun _ => varPow (0 : Fin 2) 1 + varPow 1 1)
        (fun x y h => absurd (Subsingleton.elim x y) h) fun _ => ![1, 0])).space
      ((![0, 1] : Fin 2 → ℝ) : OnePoint (Fin 2 → ℝ)) =
      ℂ ∙ (varPow (1 : Fin 2) 1 - varPow 0 1) := by
  rw [space_levelAct, space_labelledLines]
  have hl : A.1ᵀ *ᵥ ![0, 1] = ![1, 0] := by
    rw [hA]
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  simp only [hl, iSup_unique]
  rw [Submodule.map_span, Set.image_singleton]
  simp only [AlgHom.toLinearMap_apply, act_quarterTurn A hA]

end FoundationalLemmas.KuLevels
