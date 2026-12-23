/-
Charts of the discs of gluing data in which the stabilisers commute with the reflection.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscModel.Model
import Canon.Lemmas.Kleinian.Gluing.SphereQuasiconformal

/-!
# Charts of the discs

The quasiconformal model carries the stabiliser of a disc to isometries preserving the upper half
of the sphere.  These preserve the extended real line, so they commute with the reflection.  The
same model gives the quasidisc chart of the disc.

## Main results

* `Kleinian.Gluing.sphereMap_conjSphere_of_image_eq`: they commute with the reflection.
* `Kleinian.Gluing.GluingData.IsValid.exists_discCharts`: the charts.
* `Kleinian.Gluing.nonempty_quasidiscChart_of_hasFiniteArea`: the quasidisc chart of a disc.
-/

open Complex Function Hyperbolic Set Topology
open Kleinian.Deformation Kleinian.Teichmueller
open Kleinian.Uniformisation (conjSphere conjSphere_conjSphere upperSphere lowerSphere)
open scoped MatrixGroups OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

/-- The reflection fixes the extended real line. -/
theorem conjSphere_eq_self_of_mem_frontier {p : OnePoint ℂ} (hp : p ∈ frontier upperSphere) :
    conjSphere p = p := by
  rw [Uniformisation.isOpen_upperSphere.frontier_eq] at hp
  exact Uniformisation.conjSphere_eq_self hp.2 (Uniformisation.closure_upperSphere_subset hp.1)

/-- A Möbius transformation preserving the extended real line commutes with the reflection. -/
theorem moebiusAtInfinity_conjSphere_of_mapsTo {A : SL(2, ℂ)}
    (h : MapsTo (moebiusAtInfinity A) (frontier upperSphere) (frontier upperSphere))
    (x : OnePoint ℂ) :
    moebiusAtInfinity A (conjSphere x) = conjSphere (moebiusAtInfinity A x) := by
  set B := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A
  have hBA : ∀ p, conjSphere (moebiusAtInfinity A p) = moebiusAtInfinity B (conjSphere p) :=
    fun p => conjSphere_moebiusAtInfinity_map A p
  have key : ∀ p, p ∉ upperSphere → p ∉ lowerSphere →
      moebiusAtInfinity B p = moebiusAtInfinity A p := fun p hu hl => by
    have hp : p ∈ frontier upperSphere := by
      rw [Uniformisation.isOpen_upperSphere.frontier_eq]
      exact ⟨Uniformisation.mem_closure_upperSphere hl, hu⟩
    have h1 := hBA p
    rw [conjSphere_eq_self_of_mem_frontier (h hp), conjSphere_eq_self_of_mem_frontier hp] at h1
    exact h1.symm
  have hmk : (B : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = A := by
    refine eq_of_three ?_ ?_ ?_ <;> rw [sphereMoebius_mk, sphereMoebius_mk] <;>
      refine key _ ?_ ?_ <;> simp [upperSphere, lowerSphere]
  rw [hBA x, ← sphereMoebius_mk B, hmk, sphereMoebius_mk]

/-- **An isometry preserving the upper half commutes with the reflection.** -/
theorem sphereMap_conjSphere_of_image_eq {e : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : sphereMap e '' upperSphere = upperSphere) (x : OnePoint ℂ) :
    sphereMap e (conjSphere x) = conjSphere (sphereMap e x) := by
  have hfr : MapsTo (sphereMap e) (frontier upperSphere) (frontier upperSphere) := fun p hp => by
    have h' := mem_image_of_mem (sphereHomeomorph e) hp
    rw [(sphereHomeomorph e).image_frontier] at h'
    change sphereMap e p ∈ frontier (sphereMap e '' upperSphere) at h'
    rwa [h] at h'
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection e
  · rw [funext (sphereMap_moebius A)] at hfr ⊢
    exact moebiusAtInfinity_conjSphere_of_mapsTo hfr x
  · have he : ∀ p, sphereMap (moebius A * reflection) p = moebiusAtInfinity A (conjSphere p) :=
      fun p => by
        rw [sphereMap_mul, sphereMap_moebius, sphereMap_reflection, ← conjSphere_eq_map]
    rw [he, he]
    refine moebiusAtInfinity_conjSphere_of_mapsTo (fun p hp => ?_) _
    simpa only [he, conjSphere_eq_self_of_mem_frontier hp] using hfr hp

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- **The charts of the discs.**  Each disc of valid data is the image of the upper half under a
quasiconformal homeomorphism in which its stabiliser, reversing elements included, commutes with
the reflection. -/
theorem IsValid.exists_discCharts (hv : 𝒢.IsValid) :
    ∃ Ψ : J → OnePoint ℂ ≃ₜ OnePoint ℂ, ∀ j, IsSphereQuasiconformal (Ψ j) ∧
      Ψ j '' upperSphere = 𝒢.U j ∧
      ∀ h ∈ 𝒢.stab j, ∀ x, (Ψ j).symm (sphereMap h (Ψ j (conjSphere x))) =
        conjSphere ((Ψ j).symm (sphereMap h (Ψ j x))) := by
  choose k F B h₀ h₁ hF himg hequiv using fun j =>
    exists_discModel (hv.discrete (𝒢.piece j)) (hv.isJordanDisc j) (hv.finiteArea j)
  refine ⟨fun j => (F j).onePointCongr.trans (Uniformisation.moebiusHomeomorph (B j)), fun j =>
    ⟨⟨k j, F j, B j, h₀ j, h₁ j, hF j, fun x => rfl⟩, himg j, fun h hh x => ?_⟩⟩
  obtain ⟨e, -, heu, he⟩ := hequiv j h hh
  beta_reduce
  rw [← he, ← he, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  exact sphereMap_conjSphere_of_image_eq heu x

end GluingData

/-- **The quasidisc chart of a disc** in every normalisation in which it is a plane set. -/
theorem nonempty_quasidiscChart_of_hasFiniteArea
    {G : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hG : DiscreteTopology (G.comap moebius))
    {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) (hfa : HasFiniteArea G U) (c : SL(2, ℂ))
    {d : Set ℂ} (hd : moebiusAtInfinity c '' U = (↑) '' d) : Nonempty (QuasidiscChart d) := by
  obtain ⟨k, F, B, hk0, hk1, hF, himg, -⟩ := exists_discModel hG hU hfa
  refine nonempty_quasidiscChart hk0 hk1 hF (c * B) ?_
  rw [← hd, ← himg, image_image, image_image]
  refine image_congr fun z _ => ?_
  rw [Homeomorph.trans_apply, Uniformisation.moebiusHomeomorph_apply, moebiusAtInfinity_mul]
  rfl

end Kleinian.Gluing
