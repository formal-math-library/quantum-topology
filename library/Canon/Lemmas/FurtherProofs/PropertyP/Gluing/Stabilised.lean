/-
Fredholm operators made invertible by finite dimensional spaces.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Stabilised operators

An operator with finitely many further unknowns and equations.  If it is invertible, the operator is
a Fredholm operator and its index is the number of further equations minus that of further unknowns.
Every Fredholm operator becomes invertible in this way.

## Main definition

* `FurtherProofs.PropertyP.stabilised T B C`: the operator `(x, u) ↦ (T x + B u, C x)`.

## Main results

* `FurtherProofs.PropertyP.isFredholm_of_prod`,
  `FurtherProofs.PropertyP.isFredholm_of_stabilised`: the index.
* `FurtherProofs.PropertyP.exists_isInvertible_stabilised`: the existence.
-/

open Module Submodule
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E F U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The operator `T` with the further unknowns `u` and the further equations `C x = 0`. -/
def stabilised (T : E →L[ℝ] F) (B : U →L[ℝ] F) (C : E →L[ℝ] W) : E × U →L[ℝ] F × W :=
  (T.coprod B).prod (C ∘L .fst ℝ E U)

@[simp]
theorem stabilised_apply (T : E →L[ℝ] F) (B : U →L[ℝ] F) (C : E →L[ℝ] W) (x : E × U) :
    stabilised T B C x = (T x.1 + B x.2, C x.1) := rfl

/-- **The index** of the part from `E` to `F` of an invertible operator from `E × U` to `F × W`. -/
theorem isFredholm_of_prod [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    {S : E × U →L[ℝ] F × W} (hS : S.IsInvertible) :
    IsFredholm (.fst ℝ F W ∘L S ∘L .inl ℝ E U) ∧
      (.fst ℝ F W ∘L S ∘L .inl ℝ E U : E →L[ℝ] F).toLinearMap.index =
        (finrank ℝ W : ℤ) - finrank ℝ U := by
  obtain ⟨S, rfl⟩ := hS
  set T : E →L[ℝ] F := .fst ℝ F W ∘L (S : E × U →L[ℝ] F × W) ∘L .inl ℝ E U
  have h2 (y : F × W) : T (S.symm y).1 + (S (0, (S.symm y).2)).1 = y.1 := by
    have h1 : S (S.symm y) = S ((S.symm y).1, 0) + S (0, (S.symm y).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact (congrArg Prod.fst h1).symm.trans (congrArg Prod.fst (S.apply_symm_apply y))
  have h3 (x : E) : S.symm (T x, 0) = (x, 0) - S.symm (0, (S (x, 0)).2) := by
    rw [eq_sub_iff_add_eq, ← map_add, S.symm_apply_eq]
    simp [T]
  refine ⟨.of_isQuasiInverse (v := .fst ℝ E U ∘L S.symm ∘L .inl ℝ F W) ⟨?_, ?_⟩, ?_⟩
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
    have h4 := (LinearMap.HasFiniteRange.of_finite_dom (f := -(LinearMap.fst ℝ E U ∘ₗ
      S.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.inr ℝ F W))).comp_right
        (LinearMap.snd ℝ F W ∘ₗ S.toLinearEquiv.toLinearMap ∘ₗ LinearMap.inl ℝ E U)
    refine (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun x => ?_)).mpr h4
    simp [h3]
  · refine LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.2 ?_
    have h4 := (LinearMap.HasFiniteRange.of_finite_dom (f := -(LinearMap.fst ℝ F W ∘ₗ
      S.toLinearEquiv.toLinearMap ∘ₗ LinearMap.inr ℝ E U))).comp_right
        (LinearMap.snd ℝ E U ∘ₗ S.symm.toLinearEquiv.toLinearMap ∘ₗ LinearMap.inl ℝ F W)
    exact (congrArg LinearMap.HasFiniteRange (LinearMap.ext fun y => sub_eq_iff_eq_add.2
      (eq_neg_add_of_add_eq ((add_comm _ _).trans (h2 (y, 0)))))).mpr h4
  · set i := LinearMap.inl ℝ E U
    set π := LinearMap.fst ℝ F W ∘ₗ S.toLinearEquiv.toLinearMap
    have hi : Function.Injective i := LinearMap.inl_injective
    have hπ : Function.Surjective π := Prod.fst_surjective.comp S.surjective
    have ei : ((E × U) ⧸ i.range) ≃ₗ[ℝ] U :=
      (Submodule.quotEquivOfEq _ _ (LinearMap.range_inl ℝ E U)).trans
        ((LinearMap.snd ℝ E U).quotKerEquivOfSurjective Prod.snd_surjective)
    have eπ : π.ker ≃ₗ[ℝ] W := (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, LinearMap.ker_fst]
      rfl)).trans
      ((S.symm.toLinearEquiv.submoduleMap (LinearMap.inr ℝ F W).range).symm.trans
        (LinearEquiv.ofInjective _ LinearMap.inr_injective).symm)
    have : FiniteDimensional ℝ i.ker := by
      rw [LinearMap.ker_eq_bot.2 hi]
      infer_instance
    have := Module.Finite.equiv ei.symm
    have := Module.Finite.equiv eπ.symm
    have : FiniteDimensional ℝ (F ⧸ π.range) := by
      rw [LinearMap.range_eq_top.2 hπ]
      infer_instance
    have hT : T.toLinearMap = π ∘ₗ i := rfl
    rw [hT, LinearMap.index_comp, LinearMap.index_of_injective hi, LinearMap.index_of_surjective hπ,
      ei.finrank_eq, eπ.finrank_eq, sub_eq_add_neg]

variable {T : E →L[ℝ] F} {B : U →L[ℝ] F} {C : E →L[ℝ] W}

/-- **The index from a stabilisation.** -/
theorem isFredholm_of_stabilised [FiniteDimensional ℝ U] [FiniteDimensional ℝ W]
    (h : (stabilised T B C).IsInvertible) :
    IsFredholm T ∧ T.toLinearMap.index = (finrank ℝ W : ℤ) - finrank ℝ U := by
  have h1 : .fst ℝ F W ∘L stabilised T B C ∘L .inl ℝ E U = T :=
    ContinuousLinearMap.ext fun x => by simp
  exact h1 ▸ isFredholm_of_prod h

/-- **Every Fredholm operator becomes invertible** with finitely many further unknowns and
equations.  These may be chosen from a dense subspace and from functionals which separate the points
of the kernel. -/
theorem exists_isInvertible_stabilised [CompleteSpace E] [CompleteSpace F] (hT : IsFredholm T)
    {D : Submodule ℝ F} (hD : Dense (D : Set F)) {D' : Submodule ℝ (E →L[ℝ] ℝ)}
    (hD' : ∀ x, T x = 0 → (∀ φ ∈ D', φ x = 0) → x = 0) :
    ∃ (m n : ℕ) (b : Fin m → F) (c : Fin n → E →L[ℝ] ℝ), (∀ i, b i ∈ D) ∧ (∀ j, c j ∈ D') ∧
      (stabilised T (∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).smulRight
        (b i)) (.pi c)).IsInvertible := by
  have := hT.finite_ker
  have : FiniteDimensional ℝ (F ⧸ T.range) := hT.finite_coker
  have : IsClosed (T.range : Set F) := hT.isClosed_range
  have h1 : D.map T.range.mkQ = ⊤ := by
    have h2 : Dense (D.map T.range.mkQ : Set (F ⧸ T.range)) := by
      rw [map_coe]
      exact T.range.mkQ_surjective.denseRange.dense_image continuous_quot_mk hD
    exact SetLike.coe_injective
      ((D.map T.range.mkQ).closed_of_finiteDimensional.closure_eq.symm.trans h2.closure_eq)
  let ρ : (E →L[ℝ] ℝ) →ₗ[ℝ] Dual ℝ T.ker :=
    (Submodule.dualRestrict T.ker) ∘ₗ ContinuousLinearMap.coeLM ℝ
  have h2 : D'.map ρ = ⊤ := by
    have h3 : (D'.map ρ).dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
      Subtype.ext (hD' x x.2 fun φ hφ => (mem_dualCoannihilator x).1 hx _ (mem_map_of_mem hφ))
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D'.map ρ), h3, dualAnnihilator_bot]
  set e := finBasis ℝ (F ⧸ T.range)
  set f := finBasis ℝ T.ker
  have h3 (i : Fin (finrank ℝ (F ⧸ T.range))) : ∃ b ∈ D, T.range.mkQ b = e i := by
    have h4 : e i ∈ D.map T.range.mkQ := h1 ▸ mem_top
    exact h4
  have h4 (i : Fin (finrank ℝ T.ker)) : ∃ c ∈ D', ρ c = f.coord i := by
    have h4 : f.coord i ∈ D'.map ρ := h2 ▸ mem_top
    exact h4
  choose b hb hb' using h3
  choose c hc hc' using h4
  refine ⟨_, _, b, c, hb, hc, ?_⟩
  set B : (Fin (finrank ℝ (F ⧸ T.range)) → ℝ) →L[ℝ] F := ∑ i, (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (finrank ℝ (F ⧸ T.range)) => ℝ) i).smulRight (b i)
  have h5 (u : Fin (finrank ℝ (F ⧸ T.range)) → ℝ) : T.range.mkQ (B u) = e.equivFun.symm u := by
    simp [B, hb', Basis.equivFun_symm_apply]
  have h6 (x : T.ker) : ContinuousLinearMap.pi c x = f.equivFun x :=
    funext fun j => DFunLike.congr_fun (hc' j) x
  have hbij : Function.Bijective (stabilised T B (.pi c)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
    · have h7 : T x.1 + B x.2 = 0 := congrArg Prod.fst hx
      have h8 : ContinuousLinearMap.pi c x.1 = 0 := congrArg Prod.snd hx
      have h9 : x.2 = 0 := by
        refine e.equivFun.symm.injective ?_
        rw [← h5, map_zero, eq_neg_of_add_eq_zero_right h7]
        exact (Submodule.Quotient.mk_eq_zero _).2 (neg_mem ⟨x.1, rfl⟩)
      rw [h9, map_zero, add_zero] at h7
      have h10 : f.equivFun ⟨x.1, h7⟩ = 0 := (h6 _).symm.trans h8
      exact Prod.ext (congrArg Subtype.val (f.equivFun.map_eq_zero_iff.1 h10)) h9
    · obtain ⟨x, hx⟩ : y.1 - B (e.equivFun (T.range.mkQ y.1)) ∈ T.range :=
        (Submodule.Quotient.mk_eq_zero _).1 (by
          show T.range.mkQ _ = 0
          rw [map_sub, h5, LinearEquiv.symm_apply_apply, sub_self])
      set k : T.ker := f.equivFun.symm (y.2 - ContinuousLinearMap.pi c x)
      refine ⟨(x + k, e.equivFun (T.range.mkQ y.1)), Prod.ext ?_ ?_⟩
      · have h7 : T k = 0 := k.2
        have h8 : T x = y.1 - B (e.equivFun (T.range.mkQ y.1)) := hx
        show T (x + k) + B (e.equivFun (T.range.mkQ y.1)) = _
        rw [map_add, h7, add_zero, h8, sub_add_cancel]
      · show ContinuousLinearMap.pi c (x + k) = _
        rw [map_add, h6, LinearEquiv.apply_symm_apply, add_sub_cancel]
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2),
    ContinuousLinearMap.ext fun _ => rfl⟩

end FurtherProofs.PropertyP
