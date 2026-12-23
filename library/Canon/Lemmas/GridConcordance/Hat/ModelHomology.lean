/-
The homology of a finite model of the hat complex of a grid diagram.
-/
import Canon.Lemmas.GridConcordance.Hat.Homology
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The homology of a finite model of `Ĉ(G)`

A finite-dimensional complex that is chain homotopy equivalent to `Ĉ(G)` has one more dimension
of cycles than of boundaries.

## Main results

* `GridConcordance.finrank_ker_eq_finrank_range_add_one`
-/

open Module Grid

namespace GridConcordance

variable {m : ℕ} (G : Diagram (m + 2)) (i : Fin (m + 2))

/-- A finite-dimensional complex chain homotopy equivalent to `Ĉ(G)` has cycles of one dimension
more than its boundaries. -/
theorem finrank_ker_eq_finrank_range_add_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {δ : V →ₗ[ZMod 2] V} (hδ : δ ∘ₗ δ = 0)
    (f : ((Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples (m + 2) i) →ₗ[ZMod 2] V)
    (g : V →ₗ[ZMod 2] ((Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples (m + 2) i))
    (h : ((Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)) ⧸
      Diagram.IsHatTau.varMultiples (m + 2) i) →ₗ[ZMod 2]
        ((Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)) ⧸
          Diagram.IsHatTau.varMultiples (m + 2) i))
    (h' : V →ₗ[ZMod 2] V)
    (hf : f ∘ₗ (Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2) = δ ∘ₗ f)
    (hg : g ∘ₗ δ = (Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2) ∘ₗ g)
    (hgf : (Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2) ∘ₗ h +
      h ∘ₗ (Diagram.IsHatTau.differential G i).restrictScalars (ZMod 2) = g ∘ₗ f - LinearMap.id)
    (hfg : δ ∘ₗ h' + h' ∘ₗ δ = f ∘ₗ g - LinearMap.id) :
    finrank (ZMod 2) (LinearMap.ker δ) = finrank (ZMod 2) (LinearMap.range δ) + 1 := by
  obtain ⟨z, -, hdz, hz⟩ := exists_cycle_hatAugmentation_eq_one G i
  have hle : LinearMap.range δ ≤ LinearMap.ker δ := by
    rintro _ ⟨v, rfl⟩
    exact LinearMap.congr_fun hδ v
  let ψ : LinearMap.ker δ →ₗ[ZMod 2] ZMod 2 :=
    hatAugmentation G i ∘ₗ g ∘ₗ (LinearMap.ker δ).subtype
  have hψ : ∀ v, ψ v = hatAugmentation G i (g v.1) := fun _ => rfl
  have hker : LinearMap.ker ψ = (LinearMap.range δ).comap (LinearMap.ker δ).subtype := by
    ext ⟨v, hv⟩
    rw [LinearMap.mem_ker, hψ]
    have hdgv : Diagram.IsHatTau.differential G i (g v) = 0 := by
      have := LinearMap.congr_fun hg v
      simp only [LinearMap.comp_apply, LinearMap.mem_ker.1 hv, map_zero] at this
      exact this.symm
    refine (exists_differential_eq_iff G i hdgv).symm.trans ⟨fun ⟨b, hb⟩ => ?_, ?_⟩
    · refine ⟨f b - h' v, ?_⟩
      have h1 := LinearMap.congr_fun hfg v
      have h2 : δ (f b) = f (g v) := by
        rw [← hb]
        exact (LinearMap.congr_fun hf b).symm
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.mem_ker.1 hv, map_zero, add_zero, LinearMap.id_apply] at h1
      rw [map_sub, h1, h2, sub_sub_cancel]
      rfl
    · rintro ⟨w, hw⟩
      exact ⟨g w, by rw [← show δ w = v from hw]; exact (LinearMap.congr_fun hg w).symm⟩
  have hfz : f z ∈ LinearMap.ker δ := by
    rw [LinearMap.mem_ker]
    refine (LinearMap.congr_fun hf z).symm.trans ?_
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hdz, map_zero]
  have hsurj : Function.Surjective ψ := fun a => ⟨a • ⟨f z, hfz⟩, by
    have h1 := congrArg (hatAugmentation G i) (LinearMap.congr_fun hgf z)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.restrictScalars_apply, hdz, map_zero, add_zero, LinearMap.id_apply, map_sub,
      hatAugmentation_differential, hz] at h1
    rw [map_smul, hψ, sub_eq_zero.1 h1.symm, smul_eq_mul, mul_one]⟩
  rw [← LinearMap.finrank_range_add_finrank_ker ψ, LinearMap.range_eq_top.2 hsurj, finrank_top,
    finrank_self, hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
  ring

end GridConcordance
