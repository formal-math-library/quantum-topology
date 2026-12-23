/-
Diffeomorphisms that are isotopic to the identity.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Isotopy
import Canon.Lemmas.Links2.Proofs.Manifold.RigidSet
import Canon.Published2.AmbientIsotopy.Supported
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The ends of isotopies of a three-manifold

The proofs call a diffeomorphism `h` of a 3-manifold the end of an isotopy when for every set an
ambient isotopy carries it onto its image under `h` (`Bridge.Stable.IsIsotopyEnd`). The isotopy may
depend on the set. As some set is carried onto itself by the identity only, this says that `h`
itself is the end of an ambient isotopy with compact support.

## Main statements

* `Published2.Links.Heegaard.isIsotopyEnd_iff`: in every second-countable 3-manifold.
* `Published2.Links.Heegaard.isIsotopyEnd_iff_of_compactSpace`: in a compact 3-manifold the support
  may be left out.
-/

open Cardinal Set
open scoped Manifold ContDiff

namespace Published2.Links.Heegaard

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A nonempty open set of a 3-manifold has at least as many points as there are real numbers. -/
theorem continuum_le_mk {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) : 𝔠 ≤ mk U := by
  obtain ⟨x, hx⟩ := hne
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have h := continuum_le_cardinal_of_isOpen ℝ (e.isOpen_inter_preimage_symm hU)
    ⟨e x, e.map_source (mem_chart_source _ x), by
      rwa [mem_preimage, e.left_inv (mem_chart_source _ x)]⟩
  have hi : Function.Injective fun y : (e.target ∩ e.symm ⁻¹' U : Set _) =>
      (⟨e.symm y, y.2.2⟩ : U) := fun y z hyz =>
    Subtype.ext (e.symm.injOn y.2.1 z.2.1 (congrArg Subtype.val hyz))
  have h' := Cardinal.lift_mk_le_lift_mk_of_injective hi
  rw [Cardinal.lift_uzero] at h'
  exact (Cardinal.continuum_le_lift.2 h).trans h'

/-- **The ends of isotopies of the proofs** are the diffeomorphisms that are isotopic to the
identity with compact support, in every second-countable Hausdorff 3-manifold. -/
theorem isIsotopyEnd_iff [T2Space M] [SecondCountableTopology M] (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    Bridge.Stable.IsIsotopyEnd h ↔ AmbientIsotopy.IsIsotopicToIdIn (𝓡 3) univ h := by
  constructor
  · intro hh
    obtain ⟨A, hA⟩ := RigidSet.exists_eq_refl (X := M) fun U hU => continuum_le_mk hU
    obtain ⟨Φ, h1, h0, ⟨K, hK, hKΦ⟩, hΦ⟩ := hh A
    let F : AmbientIsotopy (𝓡 3) M := ⟨Φ, h1, h0⟩
    refine ⟨F, ⟨K, subset_univ K, hK, fun t x hx => congrArg Prod.snd (hKΦ t x hx)⟩,
      funext fun x => ?_⟩
    have hF : ((F.stage 1).trans h.symm).toHomeomorph = Homeomorph.refl M := hA _ (by
      have h2 : F.stage 1 '' A = h '' A := hΦ
      show (h.symm ∘ F.stage 1) '' A = A
      rw [image_comp, h2, ← image_comp]
      simp)
    exact (h.symm_apply_eq.1 (congrArg (· x) hF)).trans rfl
  · rintro ⟨F, ⟨K, -, hK, hKF⟩, hF⟩ A
    refine ⟨F.track, F.fst_track, F.track_zero, ⟨K, hK, fun t x hx => ?_⟩,
      congrArg (· '' A) hF⟩
    rw [F.track_apply, hKF t x hx]

/-- In a compact Hausdorff 3-manifold the ends of isotopies of the proofs are the diffeomorphisms
that are isotopic to the identity. -/
theorem isIsotopyEnd_iff_of_compactSpace [T2Space M] [CompactSpace M] (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    Bridge.Stable.IsIsotopyEnd h ↔ AmbientIsotopy.IsIsotopicToId (𝓡 3) h := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  refine (isIsotopyEnd_iff h).trans ⟨fun ⟨F, _, hF⟩ => ⟨F, hF⟩, fun ⟨F, hF⟩ => ⟨F, ?_, hF⟩⟩
  exact ⟨univ, subset_rfl, isCompact_univ, fun _ x hx => (hx (mem_univ x)).elim⟩

end Published2.Links.Heegaard
