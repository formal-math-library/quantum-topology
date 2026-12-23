/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.ThomCoordinates
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StablePull

/-!
# Multiples of pulled back classes

A twisting may be multiplied by one of a point with an invariant frame.  The multiple of a pulled
back class is the pull-back of the multiple, also for another group.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_pulledMultiple`: multiples of pulled back classes.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G K X Y Z Y₀ H F P Q R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Y] [CompactSpace Y] [MulAction K Y] [ContinuousSMul K Y]
  [TopologicalSpace Y₀] [MulAction K Y₀] [ContinuousSMul K Y₀]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  [TopologicalSpace R] [MulAction G R] {τ : CompactOperatorBundle G X H P}
  {σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) F Q}
  {T : CompactOperatorBundle G Z F R} {b : ℕ} {c : EquivariantMap G (Suspended G X b) Z}

/-- **Multiples of pulled back classes** are pulled back. -/
theorem Pairing.exists_pulledMultiple
    (ρ : Pairing (τ.suspension b) σ T (c.compMap EquivariantMap.fst))
    {q : Q} (hq : ∀ g : G, g • q = q) {u : equivariantK0 σ.action}
    (hu : σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u) (φ : K →ₜ* G)
    (f : EquivariantMap K Y (Along φ X))
    {e : EquivariantMap K Y₀ (Suspended K Y b)} (he : IsProperMap e.1)
    (r : EquivariantMap K Y₀ (Along φ Z)) (hr : IsProperMap r.1)
    (h : ∀ y, (r.1 y).out = c.1 ((f.1 (e.1 y).1).out, WithTrivialAction.mk (e.1 y).2.out)) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : MulAction K S)
      (B : CompactOperatorBundle K (WithTrivialAction K PUnit.{1}) F S) (s : S)
      (v : equivariantK0 B.action)
      (μ : Pairing ((((τ.along φ).pullback f).suspension b).pullback e) B
        ((T.along φ).pullback r) EquivariantMap.fst),
      (∀ k : K, k • s = s) ∧ B.IsSplitRepresentationClass (1 : K →* Matrix (Fin 1) (Fin 1) ℂ) v ∧
      ∀ (x : τ.TwistedKDegree b) z, ρ.IsProduct x.1 u z →
        μ.IsProduct (((((τ.along φ).pullback f).suspension b).isBundleMap_pullback
          e).isBundleMapAlong_id.pullClass he continuous_id
            (τ.pullbackClass φ f b x).1) v
          ((T.along φ).pullbackK0 r hr (T.alongK0 φ z)) := by
  let e₀ : EquivariantMap K (WithTrivialAction K PUnit.{1})
      (Along φ (WithTrivialAction G PUnit.{1})) :=
    ⟨⟨fun _ => default, continuous_const⟩, fun _ _ => Subsingleton.elim _ _⟩
  have hσ := σ.isBundleMapAlong_pullback φ e₀
  have hpt := isProperMap_of_unique fun x => (e₀.1 x).out
  have hs := ((τ.along φ).isBundleMap_pullback f).suspension f.1.continuous b
  have h₀ := FurtherNotions.TwistedDegree.isBundleMapAlong_out hs
  have he' := (((τ.along φ).pullback f).suspension b).isBundleMapAlong_pullback_id e
  have h₁ : IsBundleMapAlong φ.toMonoidHom ((((τ.along φ).pullback f).suspension b).pullback e)
      (τ.suspension b) (fun y => ((f.1 (e.1 y).1).out, WithTrivialAction.mk (e.1 y).2.out)) _ :=
    ⟨h₀.continuous_map.comp he'.continuous_map, fun p => (h₀.proj_map _).trans
      (congrArg (fun y => ((f.1 y.1).out, WithTrivialAction.mk y.2.out)) (he'.proj_map p)),
      fun p w => h₀.map_act p.1.2 w, fun k p => h₀.map_smul k p.1.2⟩
  refine ⟨_, _, _, (σ.along φ).pullback e₀, ⟨(default, Along.mk φ q), Subsingleton.elim _ _⟩,
    hσ.pullClass hpt φ.continuous u, ρ.pullAlong h₁ hσ fun y => h y.1, fun k => ?_,
    hu.pullClass hσ hpt φ.continuous, fun x z hz => ?_⟩
  · exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (congrArg (Along.mk φ) (hq (φ k))))
  · have hf : IsProperMap f.1 := f.1.continuous.isProperMap
    have hT := T.isBundleMapAlong_pullback φ r
    have hg := (hf.prodMap isProperMap_id).comp he
    have hx : h₁.pullClass hg φ.continuous x.1 = he'.pullClass he
        continuous_id (τ.pullbackClass φ f b x).1 :=
      (h₀.pullClass_pullClass (hf.prodMap isProperMap_id) φ.continuous he'
        he continuous_id h₁ hg φ.continuous (fun _ => rfl) (fun _ => rfl)
          x.1).symm.trans (congrArg (he'.pullClass he continuous_id)
            (FurtherNotions.TwistedDegree.k0Map_eq_pullClass hs (hf.prodMap isProperMap_id) x.1)).symm
    exact hz.pullClass_eq (Homeomorph.prodUnique _ _).isHomeomorph
      (μ' := ρ.pullAlong h₁ hσ (f' := EquivariantMap.fst) fun y => h y.1)
      (h₂ := hσ) (hg₂ := hpt) (h₀ := hT) (hg := hr) rfl rfl (fun _ _ => rfl) hx rfl
        (T.pullClass_eq_pullbackK0 φ r hr z)

end KTheory.CompactOperatorBundle
