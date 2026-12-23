import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Sections
import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Frames of sections are local on the parameters

A linear map that is bijective after inverting each of elements generating the unit ideal is
bijective.  As sections of a twist without first cohomology commute with changes of parameters,
sections that form a frame over each part of such a cover form a frame.

Original citation: Faltings, Stable G-bundles and projective connections.
See more: Stacks Project, Tag 00EO; Wang, The moduli stack of G-bundles, arXiv:1104.4828, Lemma
4.1.2, Remark 4.1.7 (after Faltings, 1993).

## Main results

* `LanglandsSpectral.surjective_of_baseChange_away`,
  `LanglandsSpectral.injective_of_baseChange_away`: the
  properties of linear maps.
* `LanglandsSpectral.surjective_cech_of_span`,
  `LanglandsSpectral.isFrame_of_span`: the properties of families.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace LanglandsSpectral

open LinearMap

variable {R : Type u} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {F : M →ₗ[R] N} {s : Set R} (hs : Ideal.span s = ⊤)

/-- Extension of scalars to a localisation is the map of localised modules. -/
theorem map_mk_baseChange_away (r : R) :
    IsLocalizedModule.map (.powers r) (TensorProduct.mk R (Localization.Away r) M 1)
      (TensorProduct.mk R (Localization.Away r) N 1) F =
        (F.baseChange (Localization.Away r)).restrictScalars R :=
  IsLocalizedModule.linearMap_ext (.powers r) (TensorProduct.mk R (Localization.Away r) M 1)
    (TensorProduct.mk R (Localization.Away r) N 1)
    ((IsLocalizedModule.map_comp _ _ _ _).trans (LinearMap.ext fun _ ↦ rfl))

include hs in
/-- A linear map that is surjective on each part of a cover is surjective. -/
theorem surjective_of_baseChange_away
    (h : ∀ r ∈ s, Function.Surjective (F.baseChange (Localization.Away r))) :
    Function.Surjective F :=
  surjective_of_isLocalized_span s hs _ (fun r ↦ TensorProduct.mk R (Localization.Away r.1) M 1) _
    (fun r ↦ TensorProduct.mk R (Localization.Away r.1) N 1) F fun r ↦ by
    rw [map_mk_baseChange_away]
    exact h r r.2

include hs in
/-- A linear map that is injective on each part of a cover is injective. -/
theorem injective_of_baseChange_away
    (h : ∀ r ∈ s, Function.Injective (F.baseChange (Localization.Away r))) :
    Function.Injective F :=
  injective_of_isLocalized_span s hs _ (fun r ↦ TensorProduct.mk R (Localization.Away r.1) M 1) _
    (fun r ↦ TensorProduct.mk R (Localization.Away r.1) N 1) F fun r ↦ by
    rw [map_mk_baseChange_away]
    exact h r r.2

end LanglandsSpectral

namespace LanglandsSpectral

open Fintype

variable {R : Type u} [CommRing R] {ι : Type*} [Fintype ι]

/-- The combinations with values in a submodule are the combinations in the module. -/
theorem coe_linearCombination {M : Type*} [AddCommGroup M] [Module R M] {K : Submodule R M}
    (v : ι → K) (x : ι → R) :
    (Fintype.linearCombination R v x : M) = Fintype.linearCombination R (fun i ↦ (v i : M)) x := by
  simp [Fintype.linearCombination_apply]

/-- Elements that form a basis on each part of a cover form a basis. -/
theorem bijective_linearCombination_of_span [DecidableEq ι] {M : Type*} [AddCommGroup M]
    [Module R M] {s : Set R} (hs : Ideal.span s = ⊤) (v : ι → M)
    (h : ∀ r ∈ s, ∃ (M' : Type u) (_ : AddCommGroup M') (_ : Module (Localization.Away r) M')
      (e : Localization.Away r ⊗[R] M ≃ₗ[Localization.Away r] M'),
      Function.Bijective (Fintype.linearCombination (Localization.Away r) fun i ↦ e (1 ⊗ₜ v i))) :
    Function.Bijective (Fintype.linearCombination R v) := by
  have key : ∀ r ∈ s, Function.Bijective
      ((Fintype.linearCombination R v).baseChange (Localization.Away r)) := by
    intro r hr
    obtain ⟨M', _, _, e, he⟩ := h r hr
    let A := Localization.Away r
    let b := (Pi.basisFun R ι).baseChange A
    have hb : Fintype.linearCombination A (fun i ↦ e (1 ⊗ₜ v i)) ∘ₗ b.equivFun.toLinearMap =
        e.toLinearMap ∘ₗ (Fintype.linearCombination R v).baseChange A :=
      b.ext fun i ↦ by
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
          show b.equivFun (b i) = Pi.single i 1 from funext fun j ↦ by
            simp [Pi.single_apply, eq_comm]]
        simp [b, A, Fintype.linearCombination_apply_single]
    refine (Function.Bijective.of_comp_iff' e.bijective _).1 ?_
    rw [← LinearEquiv.coe_coe, ← LinearMap.coe_comp, ← hb, LinearMap.coe_comp]
    exact he.comp b.equivFun.bijective
  exact ⟨LanglandsSpectral.injective_of_baseChange_away hs fun r hr ↦ (key r hr).1,
    LanglandsSpectral.surjective_of_baseChange_away hs fun r hr ↦ (key r hr).2⟩

end LanglandsSpectral

namespace LanglandsSpectral

open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R}
  {s : Set R}

/-- Surjectivity of the Čech map is local on the parameters. -/
theorem surjective_cech_of_span (hc : FDComod.IsComatrix (k := k) c) (hs : Ideal.span s = ⊤)
    {m : ℤ} (h : ∀ r ∈ s, ∃ (T' : TwoChartTorsor H C (Localization.Away r))
      (_ : Hom (IsScalarTower.toAlgHom k R (Localization.Away r)) T T'),
      Function.Surjective (T'.cech c m)) : Function.Surjective (T.cech c m) := by
  refine T.surjective_cechBase_iff.1 (surjective_of_baseChange_away hs fun r hr y ↦ ?_)
  obtain ⟨T', h', hT'⟩ := h r hr
  obtain ⟨e, e', -, he⟩ := Hom.exists_cechEquiv (m := m) h' hc
  obtain ⟨x, hx⟩ := T'.surjective_cechBase_iff.2 hT' (e' y)
  exact ⟨e.symm x, e'.injective (by rw [← he, e.apply_symm_apply, hx])⟩

/-- A frame is a basis of the kernel of the Čech map. -/
theorem bijective_linearCombination_of_isFrame {m : ℤ} {a : ℕ}
    (v : Fin a → LinearMap.ker (T.cechBase c m)) (hv : T.IsFrame c m fun i ↦ (v i).1) :
    Function.Bijective (Fintype.linearCombination R v) := by
  obtain ⟨hinj, hrange⟩ := T.isFrame_iff.1 hv
  refine ⟨fun x y hxy ↦ hinj ?_, fun y ↦ ?_⟩
  · rw [← coe_linearCombination, hxy, coe_linearCombination]
  · obtain ⟨x, hx⟩ := hrange.ge y.2
    exact ⟨x, Subtype.ext ((coe_linearCombination v x).trans hx)⟩

set_option maxHeartbeats 400000 in -- unifying the module structures on the rows is slow
/-- Sections whose images form a frame form a basis after extension of the parameters. -/
theorem exists_bijective_linearCombination {R' : Type u} [CommRing R'] [Algebra k R']
    [Algebra R R'] [IsScalarTower k R R'] {T' : TwoChartTorsor H C R'}
    (h' : Hom (IsScalarTower.toAlgHom k R R') T T') (hc : FDComod.IsComatrix (k := k) c) {m : ℤ}
    (hT : Function.Surjective (T.cech c m)) {a : ℕ}
    (v : Fin a → LinearMap.ker (T.cechBase c m))
    (hv : T'.IsFrame c m (h'.mapPair ∘ fun i ↦ (v i).1)) :
    ∃ (M' : Type u) (_ : AddCommGroup M') (_ : Module R' M')
      (e : R' ⊗[R] LinearMap.ker (T.cechBase c m) ≃ₗ[R'] M'),
      Function.Bijective (Fintype.linearCombination R' fun i ↦ e (1 ⊗ₜ v i)) := by
  obtain ⟨e, he⟩ := h'.exists_sectionsEquiv hc hT
  refine ⟨LinearMap.ker (T'.cechBase c m), Submodule.addCommGroup _, Submodule.module _, e, ?_⟩
  have hb : ∀ x : T'.P₀.rows c × T'.P₁.rows c, T'.baseSMul c 1 x = x := fun x ↦ by
    simp [baseSMul, ← Algebra.TensorProduct.one_def]
  have hval : (fun i ↦ (e (1 ⊗ₜ v i)).1) = h'.mapPair ∘ fun i ↦ (v i).1 :=
    funext fun i ↦ (he 1 (v i)).trans (hb _)
  exact bijective_linearCombination_of_isFrame _ (hval ▸ hv)

/-- **Frames are local on the parameters.** -/
theorem isFrame_of_span (hc : FDComod.IsComatrix (k := k) c) (hs : Ideal.span s = ⊤) {m : ℤ}
    (hT : Function.Surjective (T.cech c m)) {a : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : ∀ i, v i ∈ T.sections c m)
    (h : ∀ r ∈ s, ∃ (T' : TwoChartTorsor H C (Localization.Away r))
      (h : Hom (IsScalarTower.toAlgHom k R (Localization.Away r)) T T'),
      T'.IsFrame c m (h.mapPair ∘ v)) : T.IsFrame c m v := by
  let vK : Fin a → LinearMap.ker (T.cechBase c m) := fun i ↦
    ⟨v i, LinearMap.mem_ker.2 ((T.cechBase_apply (v i)).trans (LinearMap.mem_ker.1 (hv i)))⟩
  have key := bijective_linearCombination_of_span hs vK fun r hr ↦ by
    obtain ⟨T', h', hT'⟩ := h r hr
    exact exists_bijective_linearCombination h' hc hT vK hT'
  refine T.isFrame_iff.2 ⟨fun x y hxy ↦ key.1 (Subtype.ext ?_), le_antisymm ?_ fun x hx ↦ ?_⟩
  · rwa [coe_linearCombination, coe_linearCombination]
  · rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact (vK i).2
  · obtain ⟨w, hw⟩ := key.2 ⟨x, hx⟩
    exact ⟨w, (coe_linearCombination vK w).symm.trans (congrArg Subtype.val hw)⟩

end LanglandsSpectral

end
