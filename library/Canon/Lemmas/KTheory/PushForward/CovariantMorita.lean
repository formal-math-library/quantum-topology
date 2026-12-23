/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.MoritaEquivalence
import Canon.Lemmas.KTheory.FHT.TwistedRepresentation
import Canon.Lemmas.KTheory.PushForward.PointTwistings
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.CovariantOperators
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.TubePairing

/-!
# Morita equivalences of twistings from their cocycles

Two twistings of a compact, simply connected space with a fixed point, for a compact, simply
connected group, are Morita equivalent if the cocycles of their frames differ by a coboundary, after
multiplication with twistings of points.

## Main results

* `KTheory.CompactOperatorBundle.nonempty_moritaEquivalence_of_multiples`: Morita equivalences from
  isomorphisms of multiples.
* `KTheory.CompactOperatorBundle.exists_isBundleMap_of_frames`: isomorphisms of multiples from
  cocycles.
-/

noncomputable section

open Topology Set AngleCocycle

namespace KTheory.CompactOperatorBundle

open FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section multiples

variable {G X H₁ H₂ K P₁ P₂ Q₁ Q₂ Q₀ A₁ A₂ B₁ B₂ : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace Q₁] [MulAction G Q₁] [TopologicalSpace Q₂] [MulAction G Q₂]
  [TopologicalSpace Q₀] [MulAction G Q₀] [TopologicalSpace A₁] [MulAction G A₁]
  [TopologicalSpace A₂] [MulAction G A₂] [TopologicalSpace B₁] [MulAction G B₁]
  [TopologicalSpace B₂] [MulAction G B₂] {σ₁ : CompactOperatorBundle G X H₁ P₁}
  {σ₂ : CompactOperatorBundle G X H₂ P₂}
  {κ₁ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₁}
  {κ₂ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₂}
  {σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀}
  {α : CompactOperatorBundle G X K A₁} {β : CompactOperatorBundle G X K A₂}
  {α' : CompactOperatorBundle G X K B₁} {β' : CompactOperatorBundle G X K B₂}

/-- **Twistings are Morita equivalent** if they become isomorphic after multiplication with
twistings of points with invariant frames and with one other twisting of a point. -/
theorem nonempty_moritaEquivalence_of_multiples {q₁ : Q₁} (hq₁ : ∀ g : G, g • q₁ = q₁) {q₂ : Q₂}
    (hq₂ : ∀ g : G, g • q₂ = q₂) (ν₁ : Pairing σ₁ κ₁ α EquivariantMap.fst)
    (ν₂ : Pairing σ₂ κ₂ β EquivariantMap.fst) (μ₁ : Pairing α σ₀ α' EquivariantMap.fst)
    (μ₂ : Pairing β σ₀ β' EquivariantMap.fst) {F : B₁ → B₂} (hF : IsBundleMap α' β' id F)
    {T : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : K × K => T q.1 q.2)).topologicalClosure = ⊤) :
    Nonempty (MoritaEquivalence σ₁ σ₂) := by
  have hp : IsHomeomorph (EquivariantMap.fst : EquivariantMap G
      (WithTrivialAction G PUnit.{1} × WithTrivialAction G PUnit.{1}) _).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨R, _, _, W, ⟨κ⟩⟩ := exists_pairing_of_tensor κ₂ σ₀ hT hd EquivariantMap.fst hp
  obtain ⟨ρ₂, -⟩ := Pairing.exists_isAssociated (g' := EquivariantMap.fst) ν₂ μ₂ κ hp
    fun _ _ _ => rfl
  obtain ⟨E, hE, -⟩ := exists_isBundleMap_of_smul_eq κ₁ κ₂ hq₁ hq₂ id
  obtain ⟨ρ₁, -⟩ := Pairing.exists_isAssociated (g' := EquivariantMap.fst) ν₁ μ₁
    (κ.mapSource (f' := EquivariantMap.fst) hE σ₀.isBundleMap_id fun _ => rfl) hp fun _ _ _ => rfl
  obtain ⟨w, hw, -⟩ := W.existsUnique_isSplitRepresentationClass
    (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const
  obtain ⟨q, -, χ, -, -, -, hχ⟩ := IsSplitRepresentationClass.exists_isRepresentationClass
    (c := ⟨w, hw.augmentation_eq_zero⟩) hw
  exact ⟨{
    Fibre := K
    Frames := B₂
    stable := β'
    left :=
      { Space := K
        Frames := R
        point := W
        frame := q
        character := χ
        unit := ⟨w, hw.augmentation_eq_zero⟩
        isRepresentationClass_unit := hχ
        pairing := ρ₁.mapTarget hF fun _ => rfl }
    pairing := ρ₂ }⟩

end multiples

section frames

variable {G X K A₁ A₂ κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace A₁] [MulAction G A₁] [TopologicalSpace A₂] [MulAction G A₂] [Fintype κ]
  {A : κ → Set X}

/-- **Twistings with cohomologous cocycles** become isomorphic after multiplication with one
twisting of a point. -/
theorem exists_isBundleMap_of_frames (hK : ¬ FiniteDimensional ℂ K)
    (hline : HasTrivialLineBundles (G × X)) {x₀ : X} (hx₀ : ∀ g : G, g • x₀ = x₀)
    (α : CompactOperatorBundle G X K A₁) (β : CompactOperatorBundle G X K A₂)
    (hA : ∀ i, IsOpen (A i)) (hcov : ∀ x, ∃ i, x ∈ A i) (D₁ D₂ : FrameOperators G K A)
    (h : IsTrivial₂ A fun a b d x => D₁.cocycle a b d x - D₂.cocycle a b d x)
    {s : κ → X → A₁} (hs : ∀ i, ContinuousOn (s i) (A i)) (hs' : ∀ i, ∀ x ∈ A i, α.proj (s i x) = x)
    (hs'' : ∀ i j g, ∀ x ∈ A i, g • x ∈ A j →
      α.act (s j (g • x)) (D₁.move i j g x) = g • s i x)
    {t : κ → X → A₂} (ht : ∀ i, ContinuousOn (t i) (A i)) (ht' : ∀ i, ∀ x ∈ A i, β.proj (t i x) = x)
    (ht'' : ∀ i j g, ∀ x ∈ A i, g • x ∈ A j →
      β.act (t j (g • x)) (D₂.move i j g x) = g • t i x) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
      (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀)
      (B₁ : Type) (_ : TopologicalSpace B₁) (_ : MulAction G B₁)
      (α' : CompactOperatorBundle G X K B₁) (_ : Pairing α σ₀ α' EquivariantMap.fst)
      (B₂ : Type) (_ : TopologicalSpace B₂) (_ : MulAction G B₂)
      (β' : CompactOperatorBundle G X K B₂) (_ : Pairing β σ₀ β' EquivariantMap.fst)
      (F : B₁ → B₂), IsBundleMap α' β' id F := by
  obtain ⟨T, D, R, Ω, hT, hd, hD, hR, hΩ, hΩ'⟩ :=
    exists_covariantOperators hK hline hx₀ hA hcov D₁ D₂ h
  have hp : ∀ e (M : unitary (K →L[ℂ] K)) γ, D.hom (phase e * M, R γ) =
      phase e * D.hom (M, R γ) := fun e M γ => by
    have h := D.map_phase e 0 M (R γ)
    rwa [phase_zero, one_mul, add_zero] at h
  obtain ⟨Q₀, _, _, σ₀, B₂, _, _, β', μ₂, B₁, _, _, α', μ₁, ⟨ν⟩⟩ := exists_tubePairing α β
    (EquivariantMap.fst : EquivariantMap G (X × WithTrivialAction G PUnit.{1}) X) hT hd D hD R hR
    (A := fun i => Prod.fst ⁻¹' A i) (fun i => (hA i).preimage continuous_fst) (fun y => hcov y.1)
    (s := fun i y => s i y.1) (fun i => (hs i).comp continuous_fst.continuousOn fun y hy => hy)
    (fun i y hy => hs' i _ hy)
    (t := fun i y => t i y.1) (fun i => (ht i).comp continuous_fst.continuousOn fun y hy => hy)
    (fun i y hy => ht' i _ hy) (Ω := fun i y => Ω i y.1)
    (fun i => (hΩ i).comp continuous_fst.continuousOn fun y hy => hy)
    fun i j γ y hi hj u v hu hv => by
      obtain ⟨e, he⟩ := hΩ' i j γ y.1 hi hj
      obtain ⟨e₁, h₁⟩ := α.exists_phase_of_act_eq (hu.trans (hs'' i j γ y.1 hi hj).symm)
      obtain ⟨e₂, h₂⟩ := β.exists_phase_of_act_eq (hv.trans (ht'' i j γ y.1 hi hj).symm)
      refine ⟨e₁ + e - e₂, ?_⟩
      change Ω j (γ • y.1) * D.hom (u, R γ) = phase _ * (D.hom (v, R γ) * Ω i y.1)
      rw [h₁, h₂, hp, hp, mul_phase_mul, he, ← mul_assoc, ← phase_add, mul_assoc (phase e₂),
        ← mul_assoc (phase (e₁ + e - e₂)), ← phase_add, sub_add_cancel]
  obtain ⟨F, -, hF, -⟩ := exists_isBundleMap_of_pairing β' α' ν
  have h₀ : ∀ g : G, g • (WithTrivialAction.mk PUnit.unit : WithTrivialAction G PUnit.{1}) =
      WithTrivialAction.mk PUnit.unit := fun _ => rfl
  refine ⟨Q₀, _, _, σ₀, B₁, _, _, α', μ₁, B₂, _, _, β', μ₂,
    fun p => (F (p, WithTrivialAction.mk PUnit.unit)).1.2, ?_, fun p => ?_, fun p u => ?_,
    fun g p => ?_⟩
  · exact continuous_snd.comp (continuous_subtype_val.comp (hF.continuous_map.comp
      (continuous_id.prodMk continuous_const)))
  · refine (F _).2.symm.trans ?_
    exact congrArg Prod.fst (hF.proj_map (p, WithTrivialAction.mk PUnit.unit))
  · exact congrArg (fun z => z.1.2) (hF.map_act (p, WithTrivialAction.mk PUnit.unit) u)
  · exact congrArg (fun z => z.1.2) (hF.map_smul g (p, WithTrivialAction.mk PUnit.unit))

end frames

end KTheory.CompactOperatorBundle
