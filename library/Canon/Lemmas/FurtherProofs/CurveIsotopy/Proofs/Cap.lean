/-
Filling an end of a surface by a point.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Bridge.Proofs.TQFT.Copies

/-!
# Filling an end of a surface

A punctured plane in a surface that runs out of every compact set at its puncture is completed to
a plane by one more point of a larger surface.

## Main results

* `FurtherProofs.CurveIsotopy.exists_cap`
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Canon
open scoped Manifold ContDiff

namespace FurtherProofs.CurveIsotopy

variable {F : Type} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]

/-- A punctured plane in an open part of a surface that comes near no point of it at the puncture
becomes a plane in the surface with one point more. -/
theorem exists_cap {A : Set F} (hA : IsOpen A) {φ : EuclideanSpace ℝ (Fin 2) → F}
    (hφA : ∀ v ≠ 0, φ v ∈ A) (hφ : ∀ v ≠ 0, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ v)
    (hi : InjOn φ {0}ᶜ) (hend : ∀ a ∈ A, ∃ W ∈ 𝓝 a, ∀ᶠ v in 𝓝[≠] 0, φ v ∉ W) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) X) (_ : IsManifold (𝓡 2) ∞ X) (j : F → X)
      (d : EuclideanSpace ℝ (Fin 2) → X), (∀ a ∈ A, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j a) ∧
        InjOn j A ∧ IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d ∧ Injective d ∧
        (∀ v ≠ 0, d v = j (φ v)) ∧ j '' A = {d 0}ᶜ := by
  classical
  let O : Opens F := ⟨A, hA⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  let a₀ : O := ⟨φ v₀, hφA v₀ hv₀⟩
  let f : EuclideanSpace ℝ (Fin 2) → O := fun v => if h : φ v ∈ A then ⟨φ v, h⟩ else a₀
  have hf : ∀ v ≠ 0, (f v : F) = φ v := fun v hv => by
    simp only [f, dif_pos (hφA v hv)]
  have hfev : ∀ v ≠ 0, Subtype.val ∘ f =ᶠ[𝓝 v] φ := fun v hv => by
    filter_upwards [isOpen_ne.mem_nhds hv] with w hw using hf w hw
  have hfd : ∀ v ≠ 0, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ f v := fun v hv =>
    (O.isLocalDiffeomorph_val (f v)).of_comp
      (IsInducing.subtypeVal.continuousAt_iff.2
        ((hφ v hv).contMDiffAt.continuousAt.congr (hfev v hv).symm))
      ((hφ v hv).congr_of_eventuallyEq (hfev v hv))
  have hfi : InjOn f {0}ᶜ := fun v hv w hw h => hi hv hw (by rw [← hf v hv, ← hf w hw, h])
  let Φ := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (I := 𝓡 2) (J := 𝓡 2) (n := ∞)
    (f := f) (U := {0}ᶜ) (fun v => hfd v v.2) hfi isOpen_compl_singleton
  have hΦ : ∀ v, Φ v = f v := fun v => rfl
  have hΦs : ∀ v, v ∈ Φ.source ↔ v ≠ 0 := fun v => Iff.rfl
  have : T2Space (OpenGluing Φ) := OpenGluing.t2Space fun a ha b hb => by
    obtain ⟨W, hW, hWφ⟩ := hend a a.2
    obtain rfl : b = 0 := not_not.1 fun h => hb ((hΦs b).2 h)
    rw [eventually_nhdsWithin_iff] at hWφ
    exact ⟨Subtype.val ⁻¹' W, continuous_subtype_val.continuousAt.preimage_mem_nhds hW, _, hWφ,
      fun x hx hxs hxW => hx hxs (by rwa [← hf x hxs])⟩
  have : SecondCountableTopology (OpenGluing Φ) := by
    have hl := OpenGluing.isOpenEmbedding_left (Φ := Φ)
    have hr := OpenGluing.isOpenEmbedding_right (Φ := Φ)
    have : ∀ i : Bool, SecondCountableTopology
        (bif i then range (OpenGluing.left Φ) else range (OpenGluing.right Φ) : Set _) := by
      rintro (_ | _)
      exacts [hr.isEmbedding.toHomeomorph.symm.secondCountableTopology,
        hl.isEmbedding.toHomeomorph.symm.secondCountableTopology]
    refine secondCountableTopology_of_countable_cover
      (U := fun i : Bool => bif i then range (OpenGluing.left Φ) else range (OpenGluing.right Φ))
      (by rintro (_ | _); exacts [hr.isOpen_range, hl.isOpen_range]) (eq_univ_of_forall fun x => ?_)
    rcases OpenGluing.exists_left_or_right x with ⟨a, rfl⟩ | ⟨b, -, rfl⟩
    exacts [mem_iUnion.2 ⟨true, mem_range_self a⟩, mem_iUnion.2 ⟨false, mem_range_self b⟩]
  let j : F → OpenGluing Φ := fun x =>
    if h : x ∈ A then OpenGluing.left Φ ⟨x, h⟩ else OpenGluing.right Φ 0
  have hj : ∀ a : O, j a = OpenGluing.left Φ a := fun a => dif_pos a.2
  refine ⟨OpenGluing Φ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    j, OpenGluing.right Φ, fun a ha => ?_, fun a ha b hb h => ?_,
    OpenGluing.isLocalDiffeomorph_right, OpenGluing.right_injective, fun v hv => ?_, ?_⟩
  · exact (O.isLocalDiffeomorph_val ⟨a, ha⟩).of_comp_right
      ((OpenGluing.isLocalDiffeomorph_left (Φ := Φ) ⟨a, ha⟩).congr_of_eventuallyEq
        (.of_forall hj))
  · rw [hj ⟨a, ha⟩, hj ⟨b, hb⟩] at h
    exact congrArg Subtype.val (OpenGluing.left_injective h)
  · rw [OpenGluing.right_of_mem ((hΦs v).2 hv), ← hf v hv, hj, hΦ]
  · ext x
    constructor
    · rintro ⟨a, ha, rfl⟩ h
      rw [hj ⟨a, ha⟩] at h
      exact (hΦs 0).1 (OpenGluing.left_eq_right_iff.1 h).1 rfl
    · intro hx
      rcases OpenGluing.exists_left_or_right x with ⟨a, rfl⟩ | ⟨b, hb, rfl⟩
      · exact ⟨a, a.2, hj a⟩
      · exact absurd (congrArg _ (not_not.1 fun h => hb ((hΦs b).2 h))) hx

end FurtherProofs.CurveIsotopy
