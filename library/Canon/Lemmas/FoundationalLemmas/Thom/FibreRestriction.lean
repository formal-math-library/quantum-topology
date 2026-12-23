/-
The restrictions of a class of a vector bundle to two fibres joined inside a trivialization.
-/
import Canon.Lemmas.RelativeCohomology.Collapse
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.RelativeCohomology.LineBundle
import Mathlib.Topology.VectorBundle.Basic

/-!
# Fibres joined inside a trivialization

If two points of the base are joined by a path inside the base set of a linear trivialization,
the trivialization carries the path to a homotopy between the two inclusions of the model fibre.
So a class of `H^m(E, E₀; A)` restricts to zero on one of the two fibre pairs exactly when it
restricts to zero on the other.

## Main results

* `FoundationalLemmas.Thom.map_fiberInclusion_eq_zero_iff_of_path`
-/

universe u w v

open AlgebraicTopology AlgebraicTopology.relativeCohomology Bundle

namespace FoundationalLemmas.Thom

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] {B F : Type u}
  {E : B → Type u} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (TotalSpace.proj : TotalSpace F E → B))
  [e.IsLinear ℝ]

/-- The inverse of a trivialization at a point of its base set, as a map of the model fibre into
the total space. -/
noncomputable def modelFibreMap {b : B} (hb : b ∈ e.baseSet) : C(F, TotalSpace F E) :=
  (fiberInclusion F E b).comp ⟨(e.continuousLinearEquivAt ℝ b hb).symm,
    (e.continuousLinearEquivAt ℝ b hb).symm.continuous⟩

/-- The model fibre map sends the vectors other than zero to the deleted space. -/
theorem mapsTo_modelFibreMap {b : B} (hb : b ∈ e.baseSet) :
    Set.MapsTo (modelFibreMap e hb) ({0}ᶜ : Set F) (deletedSpace F E) :=
  fun _ hv => (map_ne_zero_iff _ (e.continuousLinearEquivAt ℝ b hb).symm.injective).2 hv

/-- A class restricts to zero on a fibre pair exactly when it does on the model fibre pair. -/
theorem map_modelFibreMap_eq_zero_iff {b : B} (hb : b ∈ e.baseSet) (m : ℕ)
    (u : relativeCohomology R (TotalSpace F E) A (deletedSpace F E) m) :
    map R A m (modelFibreMap e hb) (mapsTo_modelFibreMap e hb) u = 0 ↔
      (map R A m (fiberInclusion F E b) (mapsTo_fiberInclusion F E b) u :
        relativeCohomology R (E b) A ({0}ᶜ : Set (E b)) m) = 0 := by
  let L := e.continuousLinearEquivAt ℝ b hb
  let L₀ : C(E b, F) := ⟨L, L.continuous⟩
  let L₁ : C(F, E b) := ⟨L.symm, L.symm.continuous⟩
  have h₀ : Set.MapsTo L₀ ({0}ᶜ : Set (E b)) ({0}ᶜ : Set F) :=
    fun _ hv => (map_ne_zero_iff _ L.injective).2 hv
  have h₁ : Set.MapsTo L₁ ({0}ᶜ : Set F) ({0}ᶜ : Set (E b)) :=
    fun _ hv => (map_ne_zero_iff _ L.symm.injective).2 hv
  rw [show map R A m (modelFibreMap e hb) (mapsTo_modelFibreMap e hb) u =
      map R A m L₁ h₁ (map R A m (fiberInclusion F E b) (mapsTo_fiberInclusion F E b) u) from
    (map_map R A m (fiberInclusion F E b) L₁ (mapsTo_fiberInclusion F E b) h₁ u _).symm]
  exact map_eq_zero_iff _ (bijective_map_of_inverse R A m L₁ L₀ h₁ h₀
    (ContinuousMap.ext L.apply_symm_apply) (ContinuousMap.ext L.symm_apply_apply)).1

/-- **Fibres joined inside a trivialization.**  A class of `H^m(E, E₀; A)` restricts to zero on
the fibre pair over one end of a path in the base set exactly when it does over the other end. -/
theorem map_fiberInclusion_eq_zero_iff_of_path {b b' : B} (γ : Path b b')
    (hγ : ∀ t, γ t ∈ e.baseSet) (m : ℕ)
    (u : relativeCohomology R (TotalSpace F E) A (deletedSpace F E) m) :
    (map R A m (fiberInclusion F E b) (mapsTo_fiberInclusion F E b) u :
        relativeCohomology R (E b) A ({0}ᶜ : Set (E b)) m) = 0 ↔
      (map R A m (fiberInclusion F E b') (mapsTo_fiberInclusion F E b') u :
        relativeCohomology R (E b') A ({0}ᶜ : Set (E b')) m) = 0 := by
  have hb : b ∈ e.baseSet := γ.source ▸ hγ 0
  have hb' : b' ∈ e.baseSet := γ.target ▸ hγ 1
  rw [← map_modelFibreMap_eq_zero_iff R A e hb, ← map_modelFibreMap_eq_zero_iff R A e hb']
  let H : C(unitInterval × F, TotalSpace F E) :=
    ⟨fun p => TotalSpace.mk' F (γ p.1) (e.symm (γ p.1) p.2),
      e.continuousOn_symm.comp_continuous
        (((map_continuous γ).comp continuous_fst).prodMk continuous_snd)
        fun p => ⟨hγ p.1, trivial⟩⟩
  rw [map_eq_of_homotopy R A m (mapsTo_modelFibreMap e hb) (mapsTo_modelFibreMap e hb') H]
  · intro v
    change TotalSpace.mk' F (γ 0) (e.symm (γ 0) v) = _
    rw [γ.source]
    rfl
  · intro v
    change TotalSpace.mk' F (γ 1) (e.symm (γ 1) v) = _
    rw [γ.target]
    rfl
  · intro t v hv
    exact (map_ne_zero_iff _ (e.continuousLinearEquivAt ℝ (γ t) (hγ t)).symm.injective).2 hv

end FoundationalLemmas.Thom
