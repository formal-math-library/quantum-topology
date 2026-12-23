/-
Holomorphic discs carried by a diffeomorphism between parts of two manifolds.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ModuliQuotient
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs

/-!
# Carried discs

A diffeomorphism between open sets that carries one path of structures to another carries
holomorphic discs to holomorphic discs.  A bijection between the discs of two families of classes
that commutes with translations gives one between their unparametrised discs.

## Main definitions

* `FurtherTheory.FloerNaturality.carriedDisc T u`: the disc carried by a partial map.

## Main results

* `FurtherTheory.FloerNaturality.isHolomorphicDisk_iff_of_intertwines`: holomorphic discs.
* `FurtherTheory.FloerNaturality.nonempty_sigma_equiv_of_bijOn`: unparametrised discs.
-/

open Set Metric HeegaardFloer

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

section Maps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
/-- A disc carried by a map defined near its values; it is constant with no significance when a
value is outside the domain of the map. -/
def carriedDisc (T : OpenPartialHomeomorph X Y) (u : C(closedBall (0 : ℂ) 1, X)) :
    C(closedBall (0 : ℂ) 1, Y) :=
  if h : ∀ z, u z ∈ T.source then ⟨fun z => T (u z), T.continuousOn.comp_continuous u.continuous h⟩
  else .const _ (T (u ⟨0, mem_closedBall_self zero_le_one⟩))

variable {T : OpenPartialHomeomorph X Y} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The values of the carried disc. -/
theorem carriedDisc_apply (h : ∀ z, u z ∈ T.source) (z : closedBall (0 : ℂ) 1) :
    carriedDisc T u z = T (u z) := by
  rw [carriedDisc, dif_pos h]
  rfl

/-- A disc after a map of the disc is carried to the carried disc after the map. -/
theorem carriedDisc_comp (h : ∀ z, u z ∈ T.source)
    (τ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) :
    carriedDisc T (u.comp τ) = (carriedDisc T u).comp τ :=
  ContinuousMap.ext fun z => (carriedDisc_apply (u := u.comp τ) (fun _ => h _) z).trans
    (carriedDisc_apply h (τ z)).symm

/-- Discs in the domain with the same image are equal. -/
theorem eq_of_carriedDisc_eq (h : ∀ z, u z ∈ T.source) {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : ∀ z, v z ∈ T.source) (he : carriedDisc T u = carriedDisc T v) : u = v :=
  ContinuousMap.ext fun z => T.injOn (h z) (hv z) (by
    rw [← carriedDisc_apply h, he, carriedDisc_apply hv])

end Maps

section Intertwined

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X X' : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [TopologicalSpace X'] [ChartedSpace E X'] {T : OpenPartialHomeomorph X X'}
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Holomorphic discs are carried to holomorphic discs**, and back, by a map between open sets
that carries one path to the other. -/
theorem isHolomorphicDisk_iff_of_intertwines (hd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T T.source)
    (hd' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ T.symm T.target)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ T.source, ∀ v : E,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T x (J s x v) = J' s (T x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T x v))
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : ∀ z, u z ∈ T.source) {v : C(closedBall (0 : ℂ) 1, X')}
    (hv : ∀ z, v z = T (u z)) :
    IsHolomorphicDisk 𝓘(ℝ, E) J' v ↔ IsHolomorphicDisk 𝓘(ℝ, E) J u := by
  have hmem : ∀ z, diskExtension u z ∈ T.source := fun z => by
    simp only [diskExtension]
    split_ifs <;> exact hu _
  have hext : diskExtension v = fun z => T (diskExtension u z) := by
    funext z
    simp only [diskExtension]
    split_ifs <;> exact hv _
  have hT : T.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) :=
    ⟨hd.mdifferentiableOn (by simp), hd'.mdifferentiableOn (by simp)⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension v) (ball 0 1) ↔
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (ball 0 1) := by
    rw [hext]
    refine ⟨fun h => ?_, fun h => hd.comp h fun z _ => hmem z⟩
    exact (hd'.comp h fun z _ => T.map_source (hmem z)).congr fun z _ => (T.left_inv (hmem z)).symm
  have hder : ∀ z ∈ ball (0 : ℂ) 1,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (ball 0 1) →
      ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension v) z w =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z w) := fun z hz h w => by
    rw [hext]
    exact DFunLike.congr_fun (mfderiv_comp z (hT.mdifferentiableAt (hmem z))
      (((h z hz).contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))) w
  have hJ' : ∀ z, ∀ {e e' : E}, e = e' → J' (stripCoordinate z) (diskExtension v z) e =
      J' (stripCoordinate z) (T (diskExtension u z)) e' := fun z e e' he =>
    congrArg₂ (fun (p : X') (w : E) => J' (stripCoordinate z) p w) (congrFun hext z) he
  refine ⟨fun h => ⟨hsm.1 h.1, fun z hz => ?_⟩, fun h => ⟨hsm.2 h.1, fun z hz => ?_⟩⟩
  · have hi := hJ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ (hmem z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z (1 : ℂ))
    refine (hT.mfderiv_injective (hmem z)) ((hder z hz (hsm.1 h.1) _).symm.trans ?_)
    exact (h.2 z hz).trans ((hJ' z (hder z hz (hsm.1 h.1) _)).trans hi.symm)
  · have hi := hJ _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ (hmem z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z (1 : ℂ))
    exact (hder z hz h.1 _).trans ((congrArg _ (h.2 z hz)).trans
      (hi.trans (hJ' z (hder z hz h.1 _)).symm))

end Intertwined

section Orbits

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {X X' : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  [TopologicalSpace X'] [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X']
  {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {J' : ℝ → ∀ x : X', TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x} {Tα Tβ : Set X}
  {Tα' Tβ' : Set X'} {x y : X} {x' y' : X'} {P : WhitneyClass Tα Tβ x y → Prop}
  {Q : WhitneyClass Tα' Tβ' x' y' → Prop}
  {F : C(closedBall (0 : ℂ) 1, X) → C(closedBall (0 : ℂ) 1, X')}

/-- **Unparametrised discs correspond** under a bijection of the discs of two families of classes
that commutes with translations. -/
theorem nonempty_sigma_equiv_of_bijOn
    (hF : BijOn F {u | ∃ φ, P φ ∧ u ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ}
      {u | ∃ ψ, Q ψ ∧ u ∈ moduliSpace 𝓘(ℝ, E') J' Tα' Tβ' x' y' ψ})
    (hcomm : ∀ φ, P φ → ∀ u ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ, ∀ (c : ℝ) (hc : |c| < 1),
      F (u.comp (diskTranslation c hc)) = (F u).comp (diskTranslation c hc)) :
    Nonempty ((Σ φ : {φ // P φ}, unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ.1) ≃
      Σ ψ : {ψ // Q ψ}, unparametrizedModuli 𝓘(ℝ, E') J' Tα' Tβ' x' y' ψ.1) := by
  have hmem : ∀ {φ u v}, u ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ → IsTranslate u v →
      v ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ := fun {φ u v} hu h => by
    obtain ⟨τ, rfl⟩ := FloerAnalysis.GLUB.exists_translate_eq h
    exact FloerAnalysis.translate_mem_moduliSpace hu τ
  have himage : ∀ φ, P φ → ∀ u ∈ moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ,
      F '' {v | IsTranslate u v} = {v | IsTranslate (F u) v} := fun φ hφ u hu => by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, hc, rfl⟩ := hw.exists_eq_comp_diskTranslation
      exact hcomm φ hφ u hu c hc ▸ isTranslate_comp_diskTranslation _ hc
    · intro hv
      obtain ⟨c, hc, rfl⟩ := hv.exists_eq_comp_diskTranslation
      exact ⟨_, isTranslate_comp_diskTranslation u hc, hcomm φ hφ u hu c hc⟩
  obtain ⟨e⟩ := FloerAnalysis.Stab.nonempty_sigma_equiv (J := J) P
  obtain ⟨e'⟩ := FloerAnalysis.Stab.nonempty_sigma_equiv (J := J') Q
  suffices h : BijOn (image F) {O | ∃ φ, P φ ∧ O ∈ unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ}
      {O | ∃ ψ, Q ψ ∧ O ∈ unparametrizedModuli 𝓘(ℝ, E') J' Tα' Tβ' x' y' ψ} from
    ⟨(e.trans h.equiv).trans e'.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro - ⟨φ, hφ, u, hu, rfl⟩
    obtain ⟨ψ, hψ, hu'⟩ := hF.mapsTo ⟨φ, hφ, hu⟩
    exact ⟨ψ, hψ, F u, hu', himage φ hφ u hu⟩
  · rintro - ⟨φ, hφ, u, hu, rfl⟩ - ⟨φ', hφ', u', hu', rfl⟩ he
    obtain ⟨w, hw, hwu⟩ := he.subset ⟨u, IsTranslate.refl u, rfl⟩
    rw [hF.injOn ⟨φ', hφ', hmem hu' hw⟩ ⟨φ, hφ, hu⟩ hwu] at hw
    exact hw.setOf_eq
  · rintro - ⟨ψ, hψ, v, hv, rfl⟩
    obtain ⟨u, ⟨φ, hφ, hu⟩, rfl⟩ := hF.surjOn ⟨ψ, hψ, hv⟩
    exact ⟨_, ⟨φ, hφ, u, hu, rfl⟩, himage φ hφ u hu⟩

end Orbits

end FurtherTheory.FloerNaturality

end
