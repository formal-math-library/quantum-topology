/-
The manifold without points and the empty current, for embedded contact homology with integer
coefficients.
-/
import Canon.EmbeddedContact.Homology
import Canon.FloerApplications.TaubesIsomorphism.Orientation

/-!
# The manifold without points

The three-manifold without points has no closed Reeb orbits, so its orientation data choose
nothing; its only orbit set and its only current are empty.  On any manifold the empty current has
no sign.

## Main results

* `FarFloer.Taubes.EmptyManifold.not_hasCurrentSign_zero`: the empty current has no sign.
* `FarFloer.Taubes.EmptyManifold.orientationData`: orientation data.
* `FarFloer.Taubes.EmptyManifold.unparametrisedModuli_eq_empty`: no current has index one.
-/

noncomputable section

namespace FarFloer.Taubes.EmptyManifold

open scoped Manifold ContDiff
open Set EmbeddedContact

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- No choices give the empty current a sign: no border with one equation and no unknown frames the
operator on the zero space. -/
theorem not_isGivenSign_zero (d : OrientationData α J) (p m : Set M →₀ ℕ) (σ : ℤ) :
    ¬ IsGivenSign d p m 0 σ := by
  rintro ⟨-, u, b, -, ⟨-, -, hb, -⟩, hm, hn, -⟩
  have : IsEmpty (Fin b.m) := hm ▸ Fin.isEmpty'
  have : IsEmpty ↥(0 : Set (ℝ × M) →₀ ℕ).support :=
    ⟨fun ⟨_, hi⟩ => Finsupp.mem_support_iff.1 hi rfl⟩
  obtain ⟨-, -, hadd, -, hsol⟩ := hb
  have h0 : (0 : SectionAlong u) ∈ normalSections α J u := fun k => isEmptyElim k
  have hQ : b.Q 0 = 0 := by simpa using hadd 0 h0 0 h0
  obtain ⟨x, ⟨-, hx⟩, -⟩ := hsol 0 (fun k => isEmptyElim k) fun _ => 1
  have e := congrFun (congrArg Prod.snd hx) ⟨0, hn ▸ zero_lt_one⟩
  simp only [SingularInstanton.Border.extend] at e
  rw [Subsingleton.elim x.1 0, Subsingleton.elim x.2 0] at e
  simp [hQ] at e

/-- The empty current has no sign. -/
theorem not_hasCurrentSign_zero (d : OrientationData α J) (p m : Set M →₀ ℕ) (σ : ℤ) :
    ¬ HasCurrentSign d p m 0 σ :=
  fun h => not_isGivenSign_zero d p m σ h.1

/-- The empty orbit set is a generator of class zero. -/
theorem exists_generator_zero :
    ∃ g : Generator α (0 : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)), g.1 = 0 :=
  ⟨⟨0, ⟨fun C hC => absurd hC (by simp), fun C _ => by simp⟩,
    0, fun C hC => absurd hC (by simp), by simp⟩, rfl⟩

end

/-- The manifold without points, a three-manifold. -/
local instance chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Empty :=
  ChartedSpace.empty _ Empty

variable [IsManifold (𝓡 3) ∞ Empty]
  {α : (x : Empty) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : Empty) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- There are no closed orbits. -/
theorem reebOrbits_eq_empty : Manifold3.reebOrbits α = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro C ⟨γ, -⟩
  exact (γ 0).elim

variable (α J) in
/-- Orientation data: nothing is chosen. -/
def orientationData : OrientationData α J where
  start _ := none
  period _ := 0
  frame _ x := x.elim
  framing _ _ := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  order := @linearOrderOfSTO _ WellOrderingRel inferInstance (Classical.decRel _)
  isReebOrbit C hC := (notMem_empty C (reebOrbits_eq_empty ▸ hC)).elim
  isFrame C hC := (notMem_empty C (reebOrbits_eq_empty ▸ hC)).elim
  isFraming C hC := (notMem_empty C (reebOrbits_eq_empty ▸ hC)).elim
  isCanonical C hC := (notMem_empty C (reebOrbits_eq_empty ▸ hC)).elim

/-- A generator is the empty orbit set. -/
theorem generator_eq_zero
    {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Empty)}
    (g : Generator α Γ) : g.1 = 0 := by
  rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro C hC
  exact (reebOrbits_eq_empty ▸ g.2.1.1 C hC : C ∈ (∅ : Set (Set Empty)))

/-- A current is empty. -/
theorem eq_zero_of_isCurrent {p m : Set Empty →₀ ℕ} {𝒞 : Set (ℝ × Empty) →₀ ℕ}
    (h : IsCurrent α J p m 𝒞) : 𝒞 = 0 := by
  obtain ⟨u, hu, -⟩ := h
  rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  obtain ⟨-, -, -, -, -, -, -, z, -⟩ := hu ⟨S, hS⟩
  exact ((u ⟨S, hS⟩).map z).2.elim

/-- The empty current is a current from the empty orbit set to itself. -/
theorem isCurrent_zero : IsCurrent α J 0 0 0 := by
  have : IsEmpty ↥(0 : Set (ℝ × Empty) →₀ ℕ).support :=
    ⟨fun ⟨_, hi⟩ => Finsupp.mem_support_iff.1 hi rfl⟩
  exact ⟨fun i => isEmptyElim i,
    isEmptyElim, isEmptyElim, fun _ => 0, fun _ => 0, isEmptyElim, by simp, by simp⟩

/-- No current of index one joins orbit sets: the empty one has index zero. -/
theorem unparametrisedModuli_eq_empty (hJ : IsCompatibleStructure α J) :
    unparametrisedModuli α J 0 0 = ∅ := by
  have : IsEmpty ↥(0 : Set (ℝ × Empty) →₀ ℕ).support :=
    ⟨fun ⟨_, hi⟩ => Finsupp.mem_support_iff.1 hi rfl⟩
  rw [eq_empty_iff_forall_notMem]
  rintro _ ⟨𝒞, ⟨hC, hI⟩, -⟩
  rw [eq_zero_of_isCurrent hC] at hI
  refine zero_ne_one ((hI 0).1 ⟨hJ, fun _ => 0, Bundle.contMDiff_zeroSection ℝ
    (TangentSpace (𝓡 3)), fun x => x.elim, fun i => isEmptyElim i,
    ⟨isEmptyElim, isEmptyElim, fun _ => 0, fun _ => 0, isEmptyElim, by simp, by simp⟩,
    isEmptyElim, fun i => isEmptyElim i, fun _ _ => 0, isEmptyElim, fun i => isEmptyElim i,
    by simp, by simp [indexValue, coverSum]⟩)

end FarFloer.Taubes.EmptyManifold

end
