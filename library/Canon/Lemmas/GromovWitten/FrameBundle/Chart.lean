/-
Charts of the space of subspaces up to a finite group.
-/
import Canon.Lemmas.GromovWitten.FrameBundle.Slice
import Canon.Lemmas.GromovWitten.Orbibundle.Basic

/-!
# Charts of the space of subspaces up to a group

## Main definitions

* `GromovWitten.slicePoint`: the subspaces of a slice, with vectors.

## Main results

* `GromovWitten.isOpenMap_slicePoint`.
-/

open Set Topology Filter

noncomputable section

namespace GromovWitten

variable {W Γ : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Group Γ]
  (ρ : Γ →* (W ≃L[ℂ] W)) {v : ℕ} {κ : Type} {F : InjectiveMap W v} {R : W →L[ℂ] (Fin v → ℂ)}
  (hR : ∀ y, R (F.1 y) = y)

include hR in
/-- A left inverse of `F` is one of all maps of the slice. -/
theorem leftInverse_add (A : SliceSpace R) (y : Fin v → ℂ) : R (F.1 y + A.1 y) = y := by
  rw [map_add, hR, A.2, add_zero]

/-- The image of a map of the slice, with vectors. -/
def slicePoint (p : SliceSpace R × (κ → Fin v → ℂ)) : FrameSpace ρ v κ :=
  .mk ρ ⟨F.1 + p.1.1, Function.LeftInverse.injective (leftInverse_add hR p.1)⟩ p.2

theorem continuous_slicePoint : Continuous (slicePoint ρ hR (κ := κ)) :=
  (FrameSpace.isOpenQuotientMap_mk ρ v κ).continuous.comp
    (((continuous_const.add (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd)

/-- The slice is open. -/
theorem isOpenMap_slicePoint : IsOpenMap (slicePoint ρ hR (κ := κ)) := by
  refine isOpenMap_iff_nhds_le.2 fun p => ?_
  let q : InjectiveMap W v × (κ → Fin v → ℂ) :=
    (⟨F.1 + p.1.1, Function.LeftInverse.injective (leftInverse_add hR p.1)⟩, p.2)
  let T : InjectiveMap W v × (κ → Fin v → ℂ) → ((Fin v → ℂ) →L[ℂ] (Fin v → ℂ)) :=
    fun a => R.comp a.1.1
  have hT : Continuous T := by fun_prop
  have hTq : T q = 1 := ContinuousLinearMap.ext (leftInverse_add hR p.1)
  -- the part of a map that the left inverse sends to zero
  let P : ((Fin v → ℂ) →L[ℂ] W) → SliceSpace R := fun X => ⟨X - F.1.comp (R.comp X), fun y => by
    change R (X y - F.1 (R (X y))) = 0
    rw [map_sub, hR, sub_self]⟩
  have hP : Continuous P := by fun_prop
  let θ : InjectiveMap W v × (κ → Fin v → ℂ) → SliceSpace R × (κ → Fin v → ℂ) := fun a =>
    (P (a.1.1.comp (Ring.inverse (T a))), fun k => T a (a.2 k))
  have hθ : Tendsto θ (𝓝 q) (𝓝 p) := by
    have h1 : ContinuousAt (Ring.inverse ∘ T) q := .comp (by
      rw [hTq]
      exact NormedRing.inverse_continuousAt 1) hT.continuousAt
    have h2 : ContinuousAt θ q := .prodMk (hP.continuousAt.comp
      (ContinuousAt.clm_comp (by fun_prop) h1)) (by fun_prop)
    convert h2.tendsto using 2
    refine Prod.ext (Subtype.ext (ContinuousLinearMap.ext fun y => ?_)) (funext fun k => ?_)
    · change _ = F.1 (Ring.inverse (T q) y) + p.1.1 (Ring.inverse (T q) y) -
        F.1 (R (F.1 (Ring.inverse (T q) y) + p.1.1 (Ring.inverse (T q) y)))
      rw [leftInverse_add hR, hTq, Ring.inverse_one]
      exact (add_sub_cancel_left _ _).symm
    · change _ = T q (p.2 k)
      rw [hTq]
      rfl
  have hu : ∀ᶠ a in 𝓝 q, IsUnit (T a) := hT.continuousAt.eventually (by
    rw [hTq]
    exact Units.isOpen.mem_nhds isUnit_one)
  have h : (slicePoint ρ hR ∘ θ) =ᶠ[𝓝 q] fun a => .mk ρ a.1 a.2 := by
    filter_upwards [hu] with a ⟨u, hu⟩
    have h1 : ∀ y, u.1 (u⁻¹.1 y) = y := DFunLike.congr_fun u.mul_inv
    refine FrameSpace.mk_eq_mk_iff.2 ⟨1, ContinuousLinearEquiv.unitsEquiv ℂ _ u⁻¹, fun y => ?_,
      fun k => ?_⟩
    · rw [map_one]
      change F.1 y + (a.1.1 (Ring.inverse (T a) y) -
        F.1 (T a (Ring.inverse (T a) y))) = a.1.1 (u⁻¹.1 y)
      rw [← hu, Ring.inverse_unit, h1, add_sub_cancel]
    · change u⁻¹.1 (T a (a.2 k)) = a.2 k
      rw [← hu]
      exact DFunLike.congr_fun u.inv_mul (a.2 k)
  rw [show slicePoint ρ hR p = FrameSpace.mk ρ q.1 q.2 from rfl,
    ← (FrameSpace.isOpenQuotientMap_mk ρ v κ).map_nhds_eq q, ← map_congr h, ← map_map]
  exact map_mono hθ

/-- The choice of a slice at an injective map. -/
structure FrameSlice (F : InjectiveMap W v) where
  /-- A left inverse. -/
  leftInverse : W →L[ℂ] (Fin v → ℂ)
  leftInverse_apply : ∀ y, leftInverse (F.1 y) = y
  leftInverse_rho : ∀ γ x, leftInverse (ρ γ.1 x) = rangeRep ρ F γ (leftInverse x)
  /-- The slice. -/
  source : Set (SliceSpace leftInverse)
  isOpen_source : IsOpen source
  convex_source : Convex ℝ source
  zero_mem : 0 ∈ source
  rep_mem : ∀ γ, ∀ A ∈ source, sliceRep ρ leftInverse_rho γ A ∈ source
  rho_eq_iff : ∀ A ∈ source, ∀ A' ∈ source, ∀ (γ : Γ) (C : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ)),
    (∀ y, ρ γ (F.1 y + A.1 y) = F.1 (C y) + A'.1 (C y)) ↔ ∃ h : γ ∈ rangeStabilizer ρ F,
      rangeRep ρ F ⟨γ, h⟩ = C ∧ sliceRep ρ leftInverse_rho ⟨γ, h⟩ A = A'
  /-- Coordinates of the slice. -/
  coord : (Fin (v * (Module.finrank ℂ W - v)) → ℂ) ≃L[ℂ] SliceSpace leftInverse

namespace FrameSlice

variable (F) in
theorem nonempty [FiniteDimensional ℂ W] [Finite Γ] : Nonempty (FrameSlice ρ F) := by
  obtain ⟨R, hR, hρ⟩ := exists_invariant_leftInverse ρ F
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := exists_slice ρ hR hρ
  exact ⟨⟨R, hR, hρ, N, h1, h2, h3, h4, h5,
    .ofFinrankEq ((Module.finrank_fin_fun ℂ).trans (finrank_sliceSpace F hR).symm)⟩⟩

variable {ρ} (S : FrameSlice ρ F)

/-- Two points of the slice are equal when the elements that preserve the image relate them. -/
theorem slicePoint_eq_iff {A A' : SliceSpace S.leftInverse} (hA : A ∈ S.source)
    (hA' : A' ∈ S.source) {y y' : κ → Fin v → ℂ} :
    slicePoint ρ S.leftInverse_apply (A, y) = slicePoint ρ S.leftInverse_apply (A', y') ↔
      ∃ γ, sliceRep ρ S.leftInverse_rho γ A = A' ∧ ∀ k, rangeRep ρ F γ (y k) = y' k := by
  refine FrameSpace.mk_eq_mk_iff.trans ⟨?_, ?_⟩
  · rintro ⟨γ, C, h, hC⟩
    obtain ⟨hγ, rfl, h'⟩ := (S.rho_eq_iff A hA A' hA' γ C).1 h
    exact ⟨⟨γ, hγ⟩, h', hC⟩
  · rintro ⟨γ, h, hC⟩
    exact ⟨γ.1, _, (S.rho_eq_iff A hA A' hA' γ.1 _).2 ⟨γ.2, rfl, h⟩, hC⟩

/-- The action on the coordinates of the slice. -/
def act : rangeStabilizer ρ F →* ((Fin (v * (Module.finrank ℂ W - v)) → ℂ) ≃L[ℂ]
    (Fin (v * (Module.finrank ℂ W - v)) → ℂ)) :=
  (ContinuousLinearEquiv.unitsEquiv ℂ _).toMonoidHom.comp (MonoidHom.toHomUnits
    { toFun γ := (S.coord.symm : _ →L[ℂ] _).comp
        ((sliceRep ρ S.leftInverse_rho γ).comp (S.coord : _ →L[ℂ] _))
      map_one' := ContinuousLinearMap.ext fun u => by
        rw [map_one]
        exact S.coord.symm_apply_apply u
      map_mul' γ γ' := ContinuousLinearMap.ext fun u => by
        rw [map_mul]
        exact congrArg (fun z => S.coord.symm (sliceRep ρ S.leftInverse_rho γ z))
          (S.coord.apply_symm_apply _).symm })

theorem coord_act (γ : rangeStabilizer ρ F) (u : Fin (v * (Module.finrank ℂ W - v)) → ℂ) :
    S.coord (S.act γ u) = sliceRep ρ S.leftInverse_rho γ (S.coord u) :=
  S.coord.apply_symm_apply _

end FrameSlice

end GromovWitten
