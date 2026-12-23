/-
The span of the quantum characters of the loop around the cilium.
-/
import Canon.Lemmas.FurtherTheory.AGS.MarkedInclusion
import Canon.Lemmas.FurtherTheory.AGS.MarkedProjection
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The span of the quantum characters of the loop around the cilium

In a modular category the quantum characters `c(a)` of the loop around the cilium of the standard
graph of genus `g` with `m` marked points multiply by the fusion rules.  So they span an image of
the fusion algebra.  Its characters are those of the classes of simple objects that occur in an
object `F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m`, and so it is a copy of the fusion algebra only if every class does.

## Main results

* `FurtherProofs.ModuliAlgebra.sum_smul_quantumCharacter_eq_zero_iff`: the linear relations of the
  quantum characters.
* `FurtherProofs.ModuliAlgebra.finrank_span_quantumCharacter`: the dimension of their span.
* `FurtherProofs.ModuliAlgebra.linearIndependent_quantumCharacter`: with a marked point they are
  linearly independent.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory TensorCat
open _root_.AGS FurtherTheory.AGS

namespace FurtherProofs.ModuliAlgebra

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [Fintype (TensorCat.SimpleClass C)] [MonoidalPreadditive C] [MonoidalLinear k C]
  {θ κ : 𝟭 C ≅ 𝟭 C}

/-- A combination of loops around `W` vanishes exactly when it takes the value `0` at the classes
that occur in `W`. -/
theorem sum_smul_loopAround_eq_zero_iff (hθ : IsTwist θ) (W : C)
    (v : TensorCat.SimpleClass C → k) :
    ∑ a, v a • loopAround θ a.out W = 0 ↔
      ∀ x : TensorCat.SimpleClass C, Nontrivial (x.out ⟶ W) → ∑ a, v a * sMatrix k θ x a = 0 := by
  have key : ∀ (x : TensorCat.SimpleClass C) (f : x.out ⟶ W),
      f ≫ ∑ a, v a • loopAround θ a.out W =
        ((∑ a, v a * sMatrix k θ x a) / ribbonScalarDim k θ x.out) • f := fun x f => by
    have hf : ∀ a : TensorCat.SimpleClass C, f ≫ loopAround θ a.out W =
        (sMatrix k θ x a / ribbonScalarDim k θ x.out) • f := fun a => by
      have h : f ≫ loopAround θ a.out W = loopAround θ a.out x.out ≫ f :=
        @Pivotal.encircle_naturality C _ _ _ a.out (a.outᘁ : C) _ (twistedPairing θ a.out) x.out W f
      rw [h, loopAround_simple (k := k) hθ x a, Linear.smul_comp, Category.id_comp]
    simp only [Preadditive.comp_sum, Linear.comp_smul, hf, smul_smul, ← Finset.sum_smul]
    rw [Finset.sum_div]
    simp only [mul_div_assoc]
  constructor
  · rintro h x hx
    obtain ⟨f, hf⟩ := exists_ne (0 : x.out ⟶ W)
    have h' := key x f
    rw [h, comp_zero] at h'
    exact (div_eq_zero_iff.1 ((smul_eq_zero.1 h'.symm).resolve_right hf)).resolve_right
      (ribbonScalarDim_ne_zero k θ x.out)
  · intro h
    obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) W
    rw [← D.total_comp (∑ a, v a • loopAround θ a.out W)]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : D.ι j ≠ 0 := fun h0 => by
      have := D.ι_π j
      rw [h0, zero_comp] at this
      exact Simple.not_isZero _ ((IsZero.iff_id_eq_zero _).2 this.symm)
    rw [key, h _ ⟨_, _, hj⟩]
    simp

variable [HasFiniteBiproducts C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C}
  {g m : ℕ} {M : Monodromy (graphAlgebra F g m).X}

/-- **The linear relations of the quantum characters of the loop around the cilium** are those of
the columns of the S-matrix, in the rows of the classes that occur in an object
`F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m`. -/
theorem sum_smul_quantumCharacter_eq_zero_iff (h : IsModular k θ) (hκ : κ ≪≫ κ = θ.symm)
    (hM : IsBoundaryMonodromy κ F g m M) (v : TensorCat.SimpleClass C → k) :
    ∑ a, v a • quantumCharacter κ M a.out = 0 ↔
      ∀ x : TensorCat.SimpleClass C,
        (∃ K : Fin m → TensorCat.SimpleClass C, Nontrivial (x.out ⟶ labelSpace F g K)) →
          ∑ a, v a * sMatrix k θ x a = 0 := by
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  have hop : ∀ K, labelOperator k act K (∑ a, v a • quantumCharacter κ M a.out) =
      ∑ a, v a • loopAround θ a.out (labelSpace F g K) := fun K => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [map_smul, ha.labelOperator_boundary hκ hM]
  have h0 : ∑ a, v a • quantumCharacter κ M a.out = 0 ↔
      ∀ K, ∑ a, v a • loopAround θ a.out (labelSpace F g K) = 0 :=
    ⟨fun h0 K => by rw [← hop, h0, map_zero], fun h0 => ha.bijective_labelOperator.1
      (funext fun K => (hop K).trans ((h0 K).trans (map_zero _).symm))⟩
  rw [h0]
  exact ⟨fun h' x ⟨K, hK⟩ => (sum_smul_loopAround_eq_zero_iff h.1.2.1 _ v).1 (h' K) x hK,
    fun h' K => (sum_smul_loopAround_eq_zero_iff h.1.2.1 _ v).2 fun x hK => h' x ⟨K, hK⟩⟩

/-- **The dimension of the span of the quantum characters of the loop around the cilium** is the
number of classes of simple objects that occur in an object `F^g ⊗ X₁ ⊗ ⋯ ⊗ X_m`. -/
theorem finrank_span_quantumCharacter (h : IsModular k θ) (hκ : κ ≪≫ κ = θ.symm)
    (hM : IsBoundaryMonodromy κ F g m M) :
    Module.finrank k (Submodule.span k (Set.range fun a : TensorCat.SimpleClass C =>
      quantumCharacter κ M a.out)) =
      Nat.card {x : TensorCat.SimpleClass C //
        ∃ K : Fin m → TensorCat.SimpleClass C, Nontrivial (x.out ⟶ labelSpace F g K)} := by
  classical
  let T := {x : TensorCat.SimpleClass C //
    ∃ K : Fin m → TensorCat.SimpleClass C, Nontrivial (x.out ⟶ labelSpace F g K)}
  let c : (TensorCat.SimpleClass C → k) →ₗ[k] (𝟙_ C ⟶ (graphAlgebra F g m).X) :=
    Fintype.linearCombination k fun a => quantumCharacter κ M a.out
  let r : (TensorCat.SimpleClass C → k) →ₗ[k] (T → k) :=
    LinearMap.funLeft k k (Subtype.val : T → TensorCat.SimpleClass C) ∘ₗ
      (sMatrix k θ).mulVecLin
  have hS : Function.Surjective (sMatrix k θ).mulVecLin := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (h.isUnit_det_sMatrix k))
  have hr : Function.Surjective r :=
    (LinearMap.funLeft_surjective_of_injective k k _ Subtype.val_injective).comp hS
  have hker : LinearMap.ker c = LinearMap.ker r := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Fintype.linearCombination_apply,
      sum_smul_quantumCharacter_eq_zero_iff h hκ hM, funext_iff, Subtype.forall]
    refine forall₂_congr fun x _ => ?_
    simp [r, Matrix.mulVec, dotProduct, LinearMap.funLeft_apply, mul_comm]
  have hrange : LinearMap.range c =
      Submodule.span k (Set.range fun a : TensorCat.SimpleClass C => quantumCharacter κ M a.out) :=
    Fintype.range_linearCombination k _
  rw [← hrange, ← c.quotKerEquivRange.finrank_eq,
    (Submodule.quotEquivOfEq _ _ hker).finrank_eq, (r.quotKerEquivOfSurjective hr).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

section MarkedPoint

omit [RightRigidCategory C] [IsAlgClosed k] [Fintype (TensorCat.SimpleClass C)]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

variable (k) in
include k in
/-- With a marked point every class of simple objects occurs. -/
theorem exists_nontrivial_hom_labelSpace (F : CoendAlgebra C) (g m : ℕ)
    (x : TensorCat.SimpleClass C) : ∃ K : Fin (m + 1) → TensorCat.SimpleClass C,
      Nontrivial (x.out ⟶ labelSpace F g K) := by
  let u := TensorCat.SimpleClass.unit k C
  obtain ⟨e⟩ : Nonempty (u.out ≅ 𝟙_ C) := SimpleClass.nonempty_unit_out_iso k
  have htensor : ∀ {W X : C}, (∃ (i : 𝟙_ C ⟶ W) (r : W ⟶ 𝟙_ C), i ≫ r = 𝟙 _) →
      (∃ (i : 𝟙_ C ⟶ X) (r : X ⟶ 𝟙_ C), i ≫ r = 𝟙 _) →
        ∃ (i : 𝟙_ C ⟶ W ⊗ X) (r : W ⊗ X ⟶ 𝟙_ C), i ≫ r = 𝟙 _ := by
    rintro W X ⟨i, r, h⟩ ⟨i', r', h'⟩
    exact ⟨(λ_ _).inv ≫ (i ⊗ₘ i'), (r ⊗ₘ r') ≫ (λ_ _).hom, by simp [h, h']⟩
  have hpow : ∀ g : ℕ, ∃ (i : 𝟙_ C ⟶ GluingPattern.tensorPow F.X g) (r : _ ⟶ 𝟙_ C),
      i ≫ r = 𝟙 _ := fun g => by
    induction g with
    | zero => exact ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩
    | succ g ih => exact htensor ih ⟨F.one, exists_counit F⟩
  have hspace : ∀ m : ℕ, ∃ (i : 𝟙_ C ⟶ markedSpace F g fun _ : Fin m => u.out) (r : _ ⟶ 𝟙_ C),
      i ≫ r = 𝟙 _ := fun m => by
    induction m with
    | zero => exact hpow g
    | succ m ih => exact htensor ih ⟨e.inv, e.hom, e.inv_hom_id⟩
  obtain ⟨i, r, h⟩ := hspace m
  refine ⟨Fin.snoc (fun _ => u) x, ?_⟩
  have hK : labelSpace F g (Fin.snoc (fun _ => u) x : Fin (m + 1) → TensorCat.SimpleClass C) =
      (markedSpace F g fun _ : Fin m => u.out) ⊗ x.out := by
    show markedSpace F g (fun j : Fin m => _) ⊗ _ = _
    simp
  rw [hK]
  refine ⟨(λ_ _).inv ≫ i ▷ x.out, 0, fun h0 => ?_⟩
  have h1 : 𝟙 x.out = ((λ_ _).inv ≫ i ▷ x.out) ≫ r ▷ x.out ≫ (λ_ _).hom := by
    simp [← comp_whiskerRight_assoc, h]
  rw [h0, zero_comp] at h1
  exact Simple.not_isZero _ ((IsZero.iff_id_eq_zero _).2 h1)

end MarkedPoint

/-- **With a marked point the quantum characters of the loop around the cilium are linearly
independent**, so they span a copy of the fusion algebra. -/
theorem linearIndependent_quantumCharacter {M : Monodromy (graphAlgebra F g (m + 1)).X}
    (h : IsModular k θ) (hκ : κ ≪≫ κ = θ.symm) (hM : IsBoundaryMonodromy κ F g (m + 1) M) :
    LinearIndependent k fun a : TensorCat.SimpleClass C => quantumCharacter κ M a.out := by
  refine linearIndependent_iff_card_eq_finrank_span.2 ?_
  rw [Set.finrank, finrank_span_quantumCharacter h hκ hM, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun x =>
    exists_nontrivial_hom_labelSpace k F g m x)).symm

end FurtherProofs.ModuliAlgebra
