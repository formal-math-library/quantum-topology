/-
The classes of maps to tautological bundles.
-/
import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.SphereLine
import Canon.Lemmas.GromovWitten.ChernClass.Frames.BundleMap
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Join
import Canon.Lemmas.GromovWitten.ChernClass.Unique

/-!
# The classes of maps to tautological bundles

Unordered linear forms on the fibres of a complex vector bundle over an orbifold give a map to a
tautological bundle, which has exactly one family of Chern classes and one class at infinity.  These
are natural.

## Main definitions

* `GromovWitten.IsFrameMap`: the map to the tautological bundle.
* `GromovWitten.frameDisc`, `GromovWitten.frameChern`: the classes of the tautological bundle.

## Main results

* `GromovWitten.IsFrameMap.pullback_frameChern`, `GromovWitten.IsFrameMap.relativeMap_frameDisc`:
  naturality.
-/

open Set Function Topology AlgebraicTopology ProjectiveCompletion ModuliIntersectionData

noncomputable section

namespace GromovWitten

section Tautological

variable {W W' Γ Γ' : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] [Group Γ] [Group Γ'] {ρ : Γ →* (W ≃L[ℂ] W)} {ρ' : Γ' →* (W' ≃L[ℂ] W')} {r : ℕ}
  [Finite Γ] [Finite Γ'] [FiniteDimensional ℂ W] [FiniteDimensional ℂ W']

/-- A tautological bundle in a larger one. -/
theorem isBundleMap_along (T : RepEmbedding ρ ρ') :
    IsBundleMap (frameBundle ρ r).proj (frameBundle ρ' r).proj (FrameSpace.along T Unit)
      (FrameSpace.along T Empty) where
  map_smul := FrameSpace.along_scale T
  zero_smul_eq _ := FrameSpace.scale_zero_eq_of_along T
  proj_eq := FrameSpace.proj_along T

variable (ρ r)

theorem existsUnique_frameChern : ∃! c, IsChernClasses (frameBundle ρ r).proj r c :=
  have := FrameSpace.t2Space ρ (v := r) (κ := Empty)
  have := FrameSpace.compactSpace ρ (v := r) (κ := Empty)
  (frameBundle ρ r).existsUnique_isChernClasses fun _ => rfl

/-- The Chern classes of the tautological bundle. -/
def frameChern : ℕ → ComplexCohomology (FrameSpace ρ r Empty) :=
  (existsUnique_frameChern ρ r).choose

theorem existsUnique_frameDisc : ∃! z : relativeCohomology ℂ _ ℂ
    (finitePart (frameBundle ρ (r + 1)).Total) 2, IsDiscClass z :=
  have := FrameSpace.t2Space ρ (v := r + 1) (κ := Empty)
  (frameBundle ρ (r + 1)).existsUnique_isDiscClass fun _ => rfl

/-- The class at infinity of the tautological bundle. -/
def frameDisc : relativeCohomology ℂ _ ℂ (finitePart (frameBundle ρ (r + 1)).Total) 2 :=
  (existsUnique_frameDisc ρ r).choose

theorem isChernClasses_frameChern : IsChernClasses (frameBundle ρ r).proj r (frameChern ρ r) :=
  (existsUnique_frameChern ρ r).choose_spec.1

theorem isDiscClass_frameDisc : IsDiscClass (frameDisc ρ r) :=
  (existsUnique_frameDisc ρ r).choose_spec.1

variable {ρ r}

theorem pullback_along_frameChern (T : RepEmbedding ρ ρ') (j : ℕ) :
    ComplexCohomology.pullback (FrameSpace.along T Empty) (frameChern ρ' r j) = frameChern ρ r j :=
  congrFun ((existsUnique_frameChern ρ r).unique
    (ComplementaryLemmas.ChernCharacter.isChernClasses_pullback (isBundleMap_along T).map_smul
      (isBundleMap_along T).zero_smul_eq (isChernClasses_frameChern ρ r).1
      (isBundleMap_along T).proj_eq (isChernClasses_frameChern ρ' r))
    (isChernClasses_frameChern ρ r)) j

theorem relativeMap_along_frameDisc (T : RepEmbedding ρ ρ') :
    (isBundleMap_along T).relativeMap (frameDisc ρ' r) = frameDisc ρ r :=
  (existsUnique_frameDisc ρ r).unique ((isDiscClass_frameDisc ρ' r).map _ _ _)
    (isDiscClass_frameDisc ρ r)

end Tautological

section FrameMap

variable {V B V' B' κ κ' : Type} [TopologicalSpace V] [TopologicalSpace B] [TopologicalSpace V']
  [TopologicalSpace B'] [MulAction ℂ V] [MulAction ℂ V'] [Fintype κ] [Fintype κ'] {r : ℕ}
  {ι ι' : Type} {U : ι → Type} {U' : ι' → Type} [∀ i, TopologicalSpace (U i)]
  [∀ i, TopologicalSpace (U' i)] {p : C(V, B)} {φ : ∀ i, C(U i, B)}
  {ψ : ∀ i, C(U i × (Fin r → ℂ), V)} {p' : C(V', B')} {ψ' : ∀ i, C(U' i × (Fin r → ℂ), V')}

/-- **The map to the tautological bundle** given by unordered linear forms. -/
structure IsFrameMap (p : C(V, B)) (ψ : ∀ i, C(U i × (Fin r → ℂ), V)) (f : V → Unordered κ)
    (F : C(V, (frameBundle (permRep κ) r).Total)) (F₀ : C(B, FrameSpace (permRep κ) r Empty)) :
    Prop extends IsBundleMap p (frameBundle (permRep κ) r).proj F F₀ where
  eq_mk : ∀ i u (A : InjectiveMap (κ → ℂ) r), (∀ y, f (ψ i (u, y)) = .mk (A.1 y)) →
    ∀ y, F (ψ i (u, y)) = FrameSpace.mk (permRep κ) A fun _ => y

theorem IsOrbibundleAtlas.exists_isFrameMap (h : IsOrbibundleAtlas p φ ψ) {f : C(V, Unordered κ)}
    (hf : IsFibrewiseLinear ψ f) : ∃ F F₀, IsFrameMap p ψ f F F₀ := by
  obtain ⟨F, F₀, h1, h2, h3, h4⟩ := h.exists_frameMap hf
  exact ⟨F, F₀, ⟨h1, h2, h3⟩, h4⟩

namespace IsFrameMap

variable {f : V → Unordered κ} {F : C(V, (frameBundle (permRep κ) r).Total)}
  {F₀ : C(B, FrameSpace (permRep κ) r Empty)} {f' : V' → Unordered κ'}
  {F' : C(V', (frameBundle (permRep κ') r).Total)} {F₀' : C(B', FrameSpace (permRep κ') r Empty)}
  {M : C(V, V')} {m : C(B, B')}

/-- The maps to the tautological bundles are natural. -/
theorem apply_eq (hF : IsFrameMap p ψ f F F₀) (hF' : IsFrameMap p' ψ' f' F' F₀')
    (h : IsOrbibundleAtlas p φ ψ) (hf : IsFibrewiseLinear ψ f)
    (T : RepEmbedding (permRep κ) (permRep κ')) (hT : ∀ x a, f x = .mk a → f' (M x) = .mk (T.map a))
    (hM : ∀ i u, ∃ i' u', ∀ y, M (ψ i (u, y)) = ψ' i' (u', y)) (x : V) :
    F' (M x) = FrameSpace.along T Unit (F x) := by
  obtain ⟨i, u, y, rfl⟩ := h.exists_eq x
  obtain ⟨A, hA, hfA⟩ := hf i u
  obtain ⟨i', u', hM⟩ := hM i u
  let A' : InjectiveMap (κ → ℂ) r := ⟨LinearMap.toContinuousLinearMap A, hA⟩
  rw [hF.eq_mk i u A' hfA, hM]
  exact hF'.eq_mk i' u' (T.frame A') (fun y => (congrArg f' (hM y)).symm.trans (hT _ _ (hfA y))) y

/-- The Chern classes of the tautological bundles are pulled back to the same classes. -/
theorem pullback_frameChern (hF : IsFrameMap p ψ f F F₀) (hF' : IsFrameMap p' ψ' f' F' F₀')
    (h : IsOrbibundleAtlas p φ ψ) (hf : IsFibrewiseLinear ψ f)
    (T : RepEmbedding (permRep κ) (permRep κ')) (hT : ∀ x a, f x = .mk a → f' (M x) = .mk (T.map a))
    (hM : ∀ i u, ∃ i' u', ∀ y, M (ψ i (u, y)) = ψ' i' (u', y)) (hm : IsBundleMap p p' M m) (j : ℕ) :
    ComplexCohomology.pullback m (ComplexCohomology.pullback F₀' (frameChern (permRep κ') r j)) =
      ComplexCohomology.pullback F₀ (frameChern (permRep κ) r j) := by
  have e : F₀'.comp m = (FrameSpace.along T Empty).comp F₀ := ContinuousMap.ext fun b => by
    obtain ⟨x, rfl⟩ := h.isOpenQuotientMap.surjective b
    exact (congrArg F₀' (hm.proj_eq x)).symm.trans ((hF'.proj_eq _).symm.trans
      ((congrArg _ (hF.apply_eq hF' h hf T hT hM x)).trans ((FrameSpace.proj_along T _).trans
        (congrArg _ (hF.proj_eq x)))))
  rw [← pullback_along_frameChern T]
  refine (singularCohomologyRingMap_map ..).trans ((congrArg (fun g => ComplexCohomology.pullback g
    (frameChern (permRep κ') r j)) e).trans (singularCohomologyRingMap_map ..).symm)

end IsFrameMap

end FrameMap

section Disc

variable {V B V' B' κ κ' : Type} [TopologicalSpace V] [TopologicalSpace B] [TopologicalSpace V']
  [TopologicalSpace B'] [MulAction ℂ V] [MulAction ℂ V'] [Fintype κ] [Fintype κ'] {r : ℕ}
  {ι ι' : Type} {U : ι → Type} {U' : ι' → Type} [∀ i, TopologicalSpace (U i)]
  [∀ i, TopologicalSpace (U' i)] {p : C(V, B)} {φ : ∀ i, C(U i, B)}
  {ψ : ∀ i, C(U i × (Fin (r + 1) → ℂ), V)} {p' : C(V', B')}
  {ψ' : ∀ i, C(U' i × (Fin (r + 1) → ℂ), V')} {f : V → Unordered κ}
  {F : C(V, (frameBundle (permRep κ) (r + 1)).Total)}
  {F₀ : C(B, FrameSpace (permRep κ) (r + 1) Empty)} {f' : V' → Unordered κ'}
  {F' : C(V', (frameBundle (permRep κ') (r + 1)).Total)}
  {F₀' : C(B', FrameSpace (permRep κ') (r + 1) Empty)} {M : C(V, V')} {m : C(B, B')}

namespace IsFrameMap

/-- The classes at infinity of the tautological bundles are pulled back to the same class. -/
theorem relativeMap_frameDisc (hF : IsFrameMap p ψ f F F₀) (hF' : IsFrameMap p' ψ' f' F' F₀')
    (h : IsOrbibundleAtlas p φ ψ) (hf : IsFibrewiseLinear ψ f)
    (T : RepEmbedding (permRep κ) (permRep κ')) (hT : ∀ x a, f x = .mk a → f' (M x) = .mk (T.map a))
    (hM : ∀ i u, ∃ i' u', ∀ y, M (ψ i (u, y)) = ψ' i' (u', y)) (hm : IsBundleMap p p' M m) :
    hm.relativeMap (hF'.toIsBundleMap.relativeMap (frameDisc (permRep κ') r)) =
      hF.toIsBundleMap.relativeMap (frameDisc (permRep κ) r) := by
  have h1 := hF'.toIsBundleMap.comp hm
  rw [← relativeMap_along_frameDisc T, IsBundleMap.relativeMap_relativeMap _ _ h1 fun _ => rfl]
  exact (IsBundleMap.relativeMap_relativeMap (V' := (frameBundle (permRep κ) (r + 1)).Total)
    (isBundleMap_along T) hF.toIsBundleMap h1 (hF.apply_eq hF' h hf T hT hM) _).symm

end IsFrameMap

end Disc

end GromovWitten
