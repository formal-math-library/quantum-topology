/-
Kernel and cokernel of a linear map which is realised by a Fredholm operator.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces
import Mathlib.Algebra.Module.LinearMap.Index

/-!
# The index of realised maps

A linear map `D` on a space of good sections may be realised by a Fredholm operator `L` between
Banach spaces.  Then `D` has the kernel of `L`, and good sections represent the cokernel of `L`.

## Main definition

* `FurtherProofs.InstantonKnot.WeakSpaces.congr`: isomorphic Banach spaces.

## Main results

* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.exists_kernel_cokernel`: bases of the kernel
  and of a complement of the range.
* `FurtherProofs.InstantonKnot.WeakSpaces.Realises.surjective_iff`: surjective maps.
-/

open Set Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot.WeakSpaces

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X} (P : WeakSpaces U E F) {D : X → X}
  {L : E →L[ℝ] F}

/-- Good sections represent the cokernel of a Fredholm operator. -/
theorem surjective_mkQ_value (hL : IsFredholm L) :
    Function.Surjective (L.range.mkQ ∘ₗ P.value) := by
  have : FiniteDimensional ℝ (F ⧸ L.range) := hL.finite_coker
  have : IsClosed (L.range : Set F) := hL.isClosed_range
  have h1 : IsClosed (LinearMap.range (L.range.mkQ ∘ₗ P.value) : Set (F ⧸ L.range)) :=
    Submodule.closed_of_finiteDimensional _
  have h2 : DenseRange (L.range.mkQ ∘ₗ P.value) :=
    L.range.mkQ_surjective.denseRange.comp P.denseRange_value continuous_quot_mk
  exact range_eq_univ.1 (h1.closure_eq.symm.trans h2.closure_range)

variable {P}

/-- **Kernel and cokernel** of a map which is realised by a Fredholm operator. -/
theorem Realises.exists_kernel_cokernel (h : P.Realises D L) (hL : IsFredholm L) :
    ∃ (k m : ℕ) (v : Fin k → U) (z : Fin m → U), (k : ℤ) - m = L.toLinearMap.index ∧
      LinearIndependent ℝ v ∧ (∀ j, D (v j) = 0) ∧
      (∀ u : U, D u = 0 → u ∈ Submodule.span ℝ (range v)) ∧
      ∀ y : U, ∃! c : Fin m → ℝ, ∃ u : U, D u = (y - ∑ j, c j • z j : U) := by
  have := hL.finite_ker
  have : FiniteDimensional ℝ (F ⧸ L.range) := hL.finite_coker
  let b := finBasis ℝ L.ker
  have hb (j) : L (b j) = P.value 0 := (b j).2.trans (map_zero _).symm
  choose v hv hv' using fun j => h.exists_good (b j) 0 (hb j)
  let e := finBasis ℝ (F ⧸ L.range)
  choose z hz using fun j => P.surjective_mkQ_value hL (e j)
  refine ⟨_, _, v, z, rfl, ?_, hv', fun u hu => ?_, fun y => ?_⟩
  · refine LinearIndependent.of_comp P.value ?_
    have h1 : P.value ∘ v = (P.incl.toLinearMap ∘ₗ L.ker.subtype) ∘ b :=
      funext fun j => (hv j).symm
    rw [h1]
    exact b.linearIndependent.map' _
      (LinearMap.ker_eq_bot.2 (P.incl_injective.comp Subtype.val_injective))
  · obtain ⟨x, hx, hx'⟩ := h.exists_weak u 0 hu
    set w : L.ker := ⟨x, hx'.trans (map_zero _)⟩
    have h1 : u = ∑ j, b.repr w j • v j := P.value_injective <| by
      have h2 := congrArg (P.incl.toLinearMap ∘ₗ L.ker.subtype) (b.sum_repr w)
      rw [map_sum] at h2 ⊢
      refine (hx.symm.trans h2.symm).trans (Finset.sum_congr rfl fun j _ => ?_)
      rw [map_smul, map_smul, ← hv]
      rfl
    rw [h1]
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h1 (c : Fin _ → ℝ) : (∃ u : U, D u = (y - ∑ j, c j • z j : U)) ↔
        L.range.mkQ (P.value y) = ∑ j, c j • e j := by
      have h2 : L.range.mkQ (P.value (y - ∑ j, c j • z j)) =
          L.range.mkQ (P.value y) - ∑ j, c j • e j := by
        simp only [map_sub, map_sum, map_smul, ← hz]
        rfl
      rw [← sub_eq_zero, ← h2, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨x, -, hx⟩ := h.exists_weak u _ hu
        exact ⟨x, hx⟩
      · rintro ⟨x, hx⟩
        obtain ⟨u, -, hu⟩ := h.exists_good x _ hx
        exact ⟨u, hu⟩
    simp only [h1]
    refine ⟨e.repr (L.range.mkQ (P.value y)), (e.sum_repr _).symm, fun c hc => ?_⟩
    rw [hc]
    exact (e.repr_sum_self c).symm

/-- **Surjective maps** are realised by surjective operators. -/
theorem Realises.surjective_iff (h : P.Realises D L) (hL : IsFredholm L) :
    (∀ f : U, ∃ u : U, D u = f) ↔ Function.Surjective L := by
  refine ⟨fun hD f => ?_, fun hS f => ?_⟩
  · obtain ⟨w, hw⟩ := P.surjective_mkQ_value hL (L.range.mkQ f)
    obtain ⟨u, hu⟩ := hD w
    obtain ⟨x, -, hx⟩ := h.exists_weak u w hu
    have h1 : P.value w - f ∈ L.range := (Submodule.Quotient.eq _).1 hw
    have h2 := sub_mem (show P.value w ∈ L.range from ⟨x, hx⟩) h1
    rwa [sub_sub_cancel] at h2
  · obtain ⟨x, hx⟩ := hS (P.value f)
    obtain ⟨u, -, hu⟩ := h.exists_good x f hx
    exact ⟨u, hu⟩

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {e : E' ≃L[ℝ] E} {f : F' ≃L[ℝ] F}

variable (P e f) in
/-- The good sections in isomorphic Banach spaces. -/
def congr : WeakSpaces U E' F' where
  value := f.symm.toLinearEquiv.toLinearMap ∘ₗ P.value
  incl := f.symm.toContinuousLinearMap ∘L P.incl ∘L e.toContinuousLinearMap
  value_injective := f.symm.injective.comp P.value_injective
  incl_injective := f.symm.injective.comp (P.incl_injective.comp e.injective)
  denseRange_value := f.symm.surjective.denseRange.comp P.denseRange_value f.symm.continuous

theorem apply_value_congr (u : U) : f ((P.congr e f).value u) = P.value u :=
  f.apply_symm_apply _

theorem apply_incl_congr (x : E') : f ((P.congr e f).incl x) = P.incl (e x) :=
  f.apply_symm_apply _

/-- **Isomorphic operators** realise the same maps. -/
theorem Realises.congr (h : P.Realises D L) {L' : E' →L[ℝ] F'} (hL : ∀ x, f (L' x) = L (e x)) :
    (P.congr e f).Realises D L' where
  isLinearMap := h.isLinearMap
  exists_weak u w hu := by
    obtain ⟨x, hx, hx'⟩ := h.exists_weak u w hu
    refine ⟨e.symm x, f.injective ?_, f.injective ?_⟩
    · rw [apply_incl_congr, apply_value_congr, e.apply_symm_apply, hx]
    · rw [hL, apply_value_congr, e.apply_symm_apply, hx']
  exists_good x w hw := by
    obtain ⟨u, hu, hu'⟩ := h.exists_good (e x) w (by rw [← hL, hw, apply_value_congr])
    exact ⟨u, f.injective (by rw [apply_incl_congr, apply_value_congr, hu]), hu'⟩

end FurtherProofs.InstantonKnot.WeakSpaces
