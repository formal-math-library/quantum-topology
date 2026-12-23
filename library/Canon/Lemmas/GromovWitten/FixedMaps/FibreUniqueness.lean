/-
A torus bundle is determined by its fibres.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssembledMap
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundleIso

/-!
# A torus bundle is determined by its fibres

If there are stable maps with a numbered graph, then only one torus bundle has given natural
representations as its fibres, up to isomorphism.  So these have an equivariant Euler class.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.HasFibres.exists_isIso`
* `GromovWitten.FixedMaps.TorusBundle.HasFibres.eulerClass_eq`
-/

open GromovWitten.TorusKnotBrane

namespace GromovWitten.FixedMaps.TorusBundle.HasFibres

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {E : NaturalRepresentation Γ m} {B B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
  [Nonempty (AssembledMap Γ m)] (hB : B.HasFibres E) (hB' : B'.HasFibres E)
include hB hB'

/-- **Torus bundles with the same fibres are isomorphic.** -/
theorem exists_isIso : ∃ δ : ∀ C, B.fibre C ≃ₗ[ℂ] B'.fibre C, IsIso δ := by
  obtain ⟨ε, h1, h2, h3⟩ := hB
  obtain ⟨ε', h1', h2', h3'⟩ := hB'
  obtain ⟨A₀⟩ := ‹Nonempty (AssembledMap Γ m)›
  choose f i j hA using exists_isAssembly (N := numPoints Γ m) (fun _ hv => (if_neg hv).symm)
    fun v hv => A₀.isAssembly.exists_slotVertex_eq hv
  let A (C) : AssembledMap Γ m := ⟨C, f C, i C, j C, hA C⟩
  refine ⟨fun C => (ε (A C)).symm ≪≫ₗ ε' (A C), fun C x => ?_, fun {C C'} u hu x => ?_,
    fun {C D k} H x x₀ => ?_⟩
  · obtain ⟨y, rfl⟩ := (ε (A C)).surjective x
    rw [← h1 (A C) y]
    simpa using h1' (A C) y
  · obtain ⟨H, hH, hi, hj⟩ := (hA C).exists_isIso (hA C') (φ := fun v => (u v).toEquiv)
      fun v _ => ⟨u v, hu v, rfl⟩
    let I : (A C).Iso (A C') := ⟨H, u, hH, hu, hi, hj⟩
    obtain ⟨y, rfl⟩ := (ε (A C)).surjective x
    rw [← h2 I y]
    simpa using h2' I y
  · have h4 := h3' (A := A C) (D := fun k => A (D k)) H (fun k => (ε (A (D k))).symm (x k))
      ((ε (A C)).symm x₀)
    rw [h3 H] at h4
    simpa using h4.symm

/-- **Torus bundles with the same fibres have the same equivariant Euler class.** -/
theorem eulerClass_eq (hg : ∀ v, 2 < 2 * (Γ.genus v : ℕ) + numPoints Γ m v) :
    B.eulerClass hg = B'.eulerClass hg := by
  obtain ⟨δ, hδ⟩ := hB.exists_isIso hB'
  exact hδ.eulerClass_eq hg

end GromovWitten.FixedMaps.TorusBundle.HasFibres
