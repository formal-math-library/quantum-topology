/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.RestrictTower
import Canon.Lemmas.KTheory.Sections.Product
import Canon.Lemmas.KTheory.Sections.Slice

/-!
# The suspended groups over an induced space

A slice for a twisting on `X` is one for the twisting on `X × Y` when the groups act trivially
on `Y`, so the restriction to a slice is an isomorphism on every suspended equivariant `K_0`.

## Main results

* `KTheory.CompactOperatorBundle.suspendedSliceMap`: restriction to a slice on suspended groups.
* `KTheory.CompactOperatorBundle.bijective_suspendedSliceMap`: the isomorphism.
-/

open Matrix Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P X' P' K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MulAction K X] [ContinuousSMul K X] [MulAction K P]
  [TopologicalSpace X'] [MulAction K X'] [ContinuousSMul K X']
  [TopologicalSpace P'] [MulAction K P'] {τ' : CompactOperatorBundle K X' H P'}
  {φ : K →* G} {hφ : Continuous φ} {hX : ∀ (k : K) (x : X), k • x = φ k • x}
  {hP : ∀ (k : K) (p : P), k • p = φ k • p} {s : X' → X} {F : P' → P}
  (hb : IsBundleMap τ' (τ.comapGroup φ hφ hX hP) s F) (Y : Type*) [TopologicalSpace Y]

omit [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup K] [CompactSpace K] in
/-- Restriction to a slice is continuous. -/
theorem continuous_sliceMap (hs : IsProperMap s) : Continuous (sliceMap hb hs) :=
  (hb.continuous_pullback hs).comp (τ.continuous_restrictGroup φ hφ hX hP)

/-- **Restriction to a slice on the suspended groups.** -/
def suspendedSliceMap (hs : IsProperMap s) :
    (τ.sectionsAction.zeroAtInfty Y).k0 →+ (τ'.sectionsAction.zeroAtInfty Y).k0 :=
  AlgAction.suspendedRestrict (isEquivariant_sliceMap hb hs) (continuous_sliceMap hb hs) Y

variable [T2Space X] [LocallyCompactSpace X] [T2Space Y] [LocallyCompactSpace Y]

/-- A fixed matrix over the suspended slice is the restriction of exactly one fixed matrix over
the suspension, for trivial actions on the suspending space. -/
theorem existsUnique_map_mapValues_sliceMap_eq [MulAction G Y] [ContinuousSMul G Y]
    [MulAction K Y] [ContinuousSMul K Y] (hG : ∀ (g : G) (y : Y), g • y = y)
    (hK : ∀ (k : K) (y : Y), k • y = y) (hs : IsClosedEmbedding s)
    (hsurj : ∀ x, ∃ (g : G) (y : X'), g • s y = x)
    (hfib : ∀ (g : G) (y y' : X'), g • s y = s y' → g ∈ Set.range φ) {m n : ℕ}
    {π' : G →* Matrix (Fin m) (Fin m) ℂ} {π : G →* Matrix (Fin n) (Fin n) ℂ}
    (hπ' : Continuous π') (hπ : Continuous π)
    (u : Matrix (Fin m) (Fin n) C₀(Y, τ'.Sections))
    (hu : ∀ k, (τ'.sectionsAction.zeroAtInfty Y).twist (π'.comp φ) (π.comp φ) k u = u) :
    ∃! a : Matrix (Fin m) (Fin n) C₀(Y, τ.Sections),
      (∀ g, (τ.sectionsAction.zeroAtInfty Y).twist π' π g a = a) ∧
        a.map (mapValues Y (sliceMap hb hs.isProperMap)
          (continuous_sliceMap hb hs.isProperMap)) = u := by
  have hX' : ∀ (k : K) (z : X × Y), k • z = φ k • z := fun k z =>
    Prod.ext (hX k z.1) ((hK k z.2).trans (hG _ z.2).symm)
  have hP' : ∀ (k : K) (z : P × Y), k • z = φ k • z := fun k z =>
    Prod.ext (hP k z.1) ((hK k z.2).trans (hG _ z.2).symm)
  have hB : IsBundleMap (τ'.prodSpace Y) ((τ.prodSpace Y).comapGroup φ hφ hX' hP')
      (Prod.map s id) (Prod.map F id) :=
    ⟨hb.continuous_map.prodMap continuous_id, fun q => Prod.ext (hb.proj_map q.1) rfl,
      fun q v => Prod.ext (hb.map_act q.1 v) rfl, fun k q => Prod.ext (hb.map_smul k q.1) rfl⟩
  have hS : IsClosedEmbedding (Prod.map s (id : Y → Y)) := hs.prodMap .id
  have hc : (τ.prodSpace Y).sectionsAction.IsEquivariant (τ.sectionsAction.zeroAtInfty Y)
      (τ.curry Y) := fun g f => ZeroAtInftyContinuousMap.ext fun z => Sections.ext fun p => by
    simp [sectionsAction, AlgAction.zeroAtInfty, hG]
  have hc' : (τ.sectionsAction.zeroAtInfty Y).IsEquivariant (τ.prodSpace Y).sectionsAction
      (τ.uncurry Y) := fun g f => Sections.ext fun q => by
    simp [sectionsAction, AlgAction.zeroAtInfty, hG]
  have hd : (τ'.sectionsAction.zeroAtInfty Y).IsEquivariant (τ'.prodSpace Y).sectionsAction
      (τ'.uncurry Y) := fun k f => Sections.ext fun q => by
    simp [sectionsAction, AlgAction.zeroAtInfty, hK]
  obtain ⟨a, ⟨ha, haf⟩, huniq⟩ := existsUnique_map_sliceMap_eq π' π hB hS
    (fun z => by
      obtain ⟨g, y, hy⟩ := hsurj z.1
      exact ⟨g, (y, z.2), Prod.ext hy (hG g z.2)⟩)
    (fun g y y' h => hfib g y.1 y'.1 (congrArg Prod.fst h)) hπ' hπ (u.map (τ'.uncurry Y))
    (fun k => by rw [← hd.map_twist, hu])
  refine ⟨a.map (τ.curry Y), ⟨fun g => by rw [← hc.map_twist, ha],
    Matrix.ext fun i j => ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun p => ?_⟩, ?_⟩
  · exact congrArg (fun M : Matrix (Fin m) (Fin n) (τ'.prodSpace Y).Sections => M i j (p, y)) haf
  · rintro b ⟨hb₁, hb₂⟩
    rw [← huniq (b.map (τ.uncurry Y)) ⟨fun g => by rw [← hc'.map_twist, hb₁],
      Matrix.ext fun i j => Sections.ext fun q => ?_⟩]
    · ext i j : 2
      simp
    · exact congrArg (fun M : Matrix (Fin m) (Fin n) C₀(Y, τ'.Sections) => M i j q.2 q.1) hb₂

include hb in
/-- **The suspended groups over an induced space are those over the slice.** -/
theorem bijective_suspendedSliceMap (hs : IsClosedEmbedding s)
    (hsurj : ∀ x, ∃ (g : G) (y : X'), g • s y = x)
    (hfib : ∀ (g : G) (y y' : X'), g • s y = s y' → g ∈ Set.range φ)
    (hsum : HasRestrictedSummands φ) :
    Function.Bijective (suspendedSliceMap hb Y hs.isProperMap) := by
  let _ : MulAction G Y := { smul := fun _ y => y, one_smul := fun _ => rfl,
                             mul_smul := fun _ _ _ => rfl }
  let _ : MulAction K Y := { smul := fun _ y => y, one_smul := fun _ => rfl,
                             mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul G Y := ⟨continuous_snd⟩
  have : ContinuousSMul K Y := ⟨continuous_snd⟩
  have hind := AlgAction.isInducedMap_of_twist (α := τ.sectionsAction.zeroAtInfty Y)
    (β := τ'.sectionsAction.zeroAtInfty Y) (φ := φ)
    (f := mapValues Y (sliceMap hb hs.isProperMap) (continuous_sliceMap hb hs.isProperMap))
    (fun k f => (AlgAction.IsEquivariant.mapValues (X := Y)
      (isEquivariant_sliceMap hb hs.isProperMap)
      (continuous_sliceMap hb hs.isProperMap)) k f)
    fun _ _ π' π hπ' hπ u hu => existsUnique_map_mapValues_sliceMap_eq hb Y (fun _ _ => rfl)
      (fun _ _ => rfl) hs hsurj hfib hπ' hπ u hu
  exact AlgAction.k0Map_k0Restrict_bijective hφ _ hind hsum

end KTheory.CompactOperatorBundle
