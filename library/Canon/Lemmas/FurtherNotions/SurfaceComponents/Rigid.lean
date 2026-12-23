/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.CircleBlocks
import Canon.Lemmas.FurtherNotions.SurfaceComponents.Automorphisms
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SuspendedMap
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Bracketing
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StablePull

/-!
# Automorphisms of twistings pulled back from circles

The exterior power of a twisting, pulled back to a compact simply connected space without line
bundles, is a multiple of a suspended twisting of this space.  So its automorphisms, and those of
its multiples, fix all classes.

## Main results

* `FurtherNotions.SurfaceComponents.isRigid_pulledTwisting`: automorphisms fix all classes.
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting Topology

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section blocks

variable (Γ Y : Type) [Group Γ] [TopologicalSpace Y] [MulAction Γ Y] (d a : ℕ)

/-- The suspension coordinates of all circles at once as those of each circle. -/
def suspensionBlocks : EquivariantMap Γ ((Y × WithTrivialAction Γ (EuclideanSpace ℝ
    (Fin (d * a)))) × WithTrivialAction Γ PUnit.{1})
      (Y × WithTrivialAction Γ (Fin a → EuclideanSpace ℝ (Fin d))) :=
  ⟨⟨fun q => (q.1.1, WithTrivialAction.mk (vectorBlocks d a q.1.2.out)),
    (continuous_fst.comp continuous_fst).prodMk
      ((vectorBlocks d a).continuous.comp (continuous_snd.comp continuous_fst))⟩, fun _ _ => rfl⟩

/-- It is a homeomorphism. -/
theorem isHomeomorph_suspensionBlocks : IsHomeomorph (suspensionBlocks Γ Y d a).1 :=
  ((IsHomeomorph.id (X := Y)).prodMap (vectorBlocks d a).isHomeomorph).comp
    (Homeomorph.prodUnique _ _).isHomeomorph

end blocks

variable {G Γ Y K P F Q R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ] [TopologicalSpace Y] [MulAction Γ Y] [ContinuousSMul Γ Y]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {d a : ℕ} (T : PowerSystem τ d)
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  [TopologicalSpace Q] [MulAction (Fin a → G) Q] [TopologicalSpace R] [MulAction (Fin a → G) R]
  {τ₀ : CompactOperatorBundle (Fin a → G) (Fin a → Conjugation G) F Q}
  {σ : CompactOperatorBundle (Fin a → G) (WithTrivialAction (Fin a → G) PUnit.{1}) K R}
  (ρ : Pairing (τ₀.suspension (d * a)) σ (T.twisting a)
    ((circlesMap G d a).compMap EquivariantMap.fst))
  {φ : Γ →ₜ* (Fin a → G)} (h : EquivariantMap Γ Y (Along φ (Fin a → Conjugation G)))

include ρ in
/-- **A pulled back power is a multiple** of a suspended twisting. -/
theorem exists_pulledSuspension : ∃ (S : Type) (_ : TopologicalSpace S) (_ : MulAction Γ S)
    (β : CompactOperatorBundle Γ Y F S) (S' : Type) (_ : TopologicalSpace S') (_ : MulAction Γ S')
    (σ' : CompactOperatorBundle Γ (WithTrivialAction Γ PUnit.{1}) K S'),
      Nonempty (Pairing (β.prodSpace (WithTrivialAction Γ (EuclideanSpace ℝ (Fin (d * a))))) σ'
        (pulledTwisting h T) (suspensionBlocks Γ Y d a)) := by
  let e₀ : EquivariantMap Γ (WithTrivialAction Γ PUnit.{1})
      (Along φ (WithTrivialAction (Fin a → G) PUnit.{1})) :=
    ⟨⟨fun _ => default, continuous_const⟩, fun _ _ => Subsingleton.elim _ _⟩
  let β := (τ₀.along φ).pullback h
  let E := WithTrivialAction Γ (EuclideanSpace ℝ (Fin (d * a)))
  have hβ : IsBundleMapAlong φ.toMonoidHom (β.prodSpace E) (τ₀.suspension (d * a))
      (fun y => ((h.1 y.1).out, WithTrivialAction.mk y.2.out))
      fun q => ⟨(((h.1 q.1.1.1).out, WithTrivialAction.mk q.2.out), q.1.1.2.out), q.1.2⟩ :=
    { continuous_map := (((h.1.continuous.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd).prodMk
            (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun _ _ => rfl
      map_smul := fun u q => Subtype.ext (Prod.ext (Prod.ext (h.2 u q.1.1.1) rfl) rfl) }
  exact ⟨_, _, _, β, _, _, _, (σ.along φ).pullback e₀,
    ⟨ρ.pullAlong hβ (σ.isBundleMapAlong_pullback φ e₀) fun _ => rfl⟩⟩

variable [IsTopologicalGroup Γ] [CompactSpace Γ] [SimplyConnectedSpace Γ]
  [LocallyPathConnectedSpace Γ] [CompactSpace Y] [T2Space Y] [SimplyConnectedSpace Y]
  [LocallyPathConnectedSpace Y] {V K' K'' S A : Type} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [T2Space V] [ContinuousSMul ℝ V] [MulAction Γ V] [ContinuousSMul Γ V]
  [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K'] [Nontrivial K']
  [NormedAddCommGroup K''] [InnerProductSpace ℂ K''] [CompleteSpace K''] [Nontrivial K'']
  [TopologicalSpace S] [MulAction Γ S] [TopologicalSpace A] [MulAction Γ A]
  {σ₀ : CompactOperatorBundle Γ (WithTrivialAction Γ PUnit.{1}) K' S}
  {α : CompactOperatorBundle Γ (Y × WithTrivialAction Γ (Fin a → EuclideanSpace ℝ (Fin d))) K'' A}

include ρ in
/-- **Automorphisms of pulled back powers** and of their multiples fix all classes. -/
theorem isRigid_pulledTwisting (hline : AngleCocycle.HasTrivialLineBundles Y)
    (hV : ∀ (g : Γ) (t : ℝ) (v : V), g • (t • v) = t • (g • v))
    (μ : Pairing (pulledTwisting h T) σ₀ α EquivariantMap.fst) : IsRigid (α.prodSpace V) := by
  obtain ⟨S, _, _, β, S', _, _, σ', ⟨κ⟩⟩ := exists_pulledSuspension T ρ h
  obtain ⟨S'', _, _, σ'', ⟨μ'⟩⟩ := exists_pairing_of_tensor σ' σ₀ μ.inner_tensor μ.dense_tensor
    EquivariantMap.fst (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨ν, -⟩ := Pairing.exists_isAssociated κ μ μ' (g' := suspensionBlocks Γ Y d a)
    (Homeomorph.prodUnique _ _).isHomeomorph fun _ _ _ => rfl
  have : ContinuousSMul ℝ (WithTrivialAction Γ (EuclideanSpace ℝ (Fin (d * a)))) :=
    inferInstanceAs (ContinuousSMul ℝ (EuclideanSpace ℝ (Fin (d * a))))
  exact isRigid_of_pairing hline (fun _ _ _ => rfl) hV (isHomeomorph_suspensionBlocks Γ Y d a) ν

end FurtherNotions.SurfaceComponents
