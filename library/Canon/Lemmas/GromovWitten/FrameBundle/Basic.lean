/-
The subspaces of a representation of a finite group, up to the group.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The subspaces of a representation, up to the group

Let a group act linearly on a vector space `W`.  The injective linear maps `ℂ^v → W`, up to
coordinates of `ℂ^v` and up to the group, are the subspaces of `W` of dimension `v` up to the group.
With a vector of `ℂ^v` they form the tautological bundle.

## Main definitions

* `GromovWitten.FrameSpace`: the subspaces with a family of vectors, up to the group.
-/

open Set Topology

noncomputable section

namespace GromovWitten

/-- The injective linear maps from `ℂ^v`. -/
abbrev InjectiveMap (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W] (v : ℕ) : Type :=
  {F : (Fin v → ℂ) →L[ℂ] W // Function.Injective F}

variable {W Γ : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Group Γ] (ρ : Γ →* (W ≃L[ℂ] W))
  (v : ℕ) (κ : Type)

/-- Injective maps with vectors, up to coordinates and up to the group. -/
def frameSetoid : Setoid (InjectiveMap W v × (κ → Fin v → ℂ)) where
  r p p' := ∃ (γ : Γ) (A : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ)),
    (∀ y, ρ γ (p.1.1 y) = p'.1.1 (A y)) ∧ ∀ k, A (p.2 k) = p'.2 k
  iseqv := by
    refine ⟨fun F => ⟨1, 1, fun y => ?_, fun _ => rfl⟩, ?_, ?_⟩
    · rw [map_one]
      rfl
    · rintro F F' ⟨γ, A, h, h'⟩
      refine ⟨γ⁻¹, A.symm, fun y => ?_, fun k => A.symm_apply_eq.2 (h' k).symm⟩
      rw [map_inv]
      refine (ρ γ).symm_apply_eq.2
        ((congrArg F'.1.1 (A.apply_symm_apply y)).symm.trans (h _).symm)
    · rintro F F' F'' ⟨γ, A, h, hA⟩ ⟨γ', A', h', hA'⟩
      refine ⟨γ' * γ, A.trans A', fun y => ?_, fun k => (congrArg A' (hA k)).trans (hA' k)⟩
      rw [map_mul]
      exact (congrArg (ρ γ') (h y)).trans (h' _)

/-- The **subspaces** of dimension `v` with a family of vectors, up to the group. -/
def FrameSpace : Type :=
  Quotient (frameSetoid ρ v κ)

namespace FrameSpace

instance : TopologicalSpace (FrameSpace ρ v κ) :=
  inferInstanceAs (TopologicalSpace (Quotient _))

variable {v κ}

/-- The image of an injective map, with vectors. -/
def mk (F : InjectiveMap W v) (y : κ → Fin v → ℂ) : FrameSpace ρ v κ :=
  Quotient.mk (frameSetoid ρ v κ) (F, y)

variable {ρ}

theorem mk_eq_mk_iff {F F' : InjectiveMap W v} {y y' : κ → Fin v → ℂ} :
    mk ρ F y = mk ρ F' y' ↔ ∃ (γ : Γ) (A : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ)),
      (∀ y, ρ γ (F.1 y) = F'.1 (A y)) ∧ ∀ k, A (y k) = y' k :=
  Quotient.eq (r := frameSetoid ρ v κ)

theorem exists_mk (x : FrameSpace ρ v κ) : ∃ F y, mk ρ F y = x := by
  obtain ⟨⟨F, y⟩, rfl⟩ := Quotient.mk_surjective x
  exact ⟨F, y, rfl⟩

variable (ρ v κ) in
/-- The projection to the subspaces up to the group is open. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap fun p : InjectiveMap W v × (κ → Fin v → ℂ) =>
    mk ρ p.1 p.2 := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun O hO => ?_⟩
  let T : Γ × ((Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ)) → InjectiveMap W v × (κ → Fin v → ℂ) →
      InjectiveMap W v × (κ → Fin v → ℂ) := fun a p =>
    (⟨((ρ a.1 : W →L[ℂ] W).comp p.1.1).comp (a.2.symm : (Fin v → ℂ) →L[ℂ] (Fin v → ℂ)),
      (ρ a.1).injective.comp (p.1.2.comp a.2.symm.injective)⟩, fun k => a.2 (p.2 k))
  have hT : ∀ a, Continuous (T a) := fun a => by fun_prop
  change IsOpen (Quotient.mk (frameSetoid ρ v κ) ⁻¹' (Quotient.mk (frameSetoid ρ v κ) '' O))
  convert isOpen_iUnion fun a => hO.preimage (hT a) using 1
  ext p
  rw [mem_preimage, mem_iUnion]
  constructor
  · rintro ⟨p', hp', h⟩
    obtain ⟨γ, A, h1, h2⟩ := Quotient.exact h.symm
    refine ⟨(γ, A), mem_of_eq_of_mem (s := O) (Prod.ext (Subtype.ext (ContinuousLinearMap.ext
      fun y => ?_)) (funext h2)) hp'⟩
    exact (h1 _).trans (congrArg p'.1.1 (A.apply_symm_apply y))
  · rintro ⟨a, ha⟩
    exact ⟨_, ha, Quotient.sound (Setoid.symm' _ ⟨a.1, a.2, fun y =>
      congrArg (fun z => ρ a.1 (p.1.1 z)) (a.2.symm_apply_apply y).symm, fun _ => rfl⟩)⟩

end FrameSpace

end GromovWitten
