/-
Sutured instanton and monopole homology do not depend on the closure.
-/
import Canon.Lemmas.GaugeAnalysis.Closure.Exists
import Canon.Lemmas.GaugeAnalysis.CritFinite.ClosedFinite
import Canon.Lemmas.InstantonFloer.Admissible.SameParity
import Canon.Lemmas.InstantonFloer.Admissible.StandardCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.EmptyHomology
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.Closures
import Canon.MonopoleFloer.SuturedHomology

/-!
# Independence of the closure

By the laws of instanton homology and those of monopole homology the homology groups of a balanced
sutured manifold do not depend on the closure.

## Main results

* `InstantonKnot.suturedHomology_eq_maxGenEigenspace`: sutured instanton homology as a whole
  eigenspace of the surface.
* `InstantonKnot.nonempty_linearEquiv_closures_of_laws`: independence of the closure.
-/

open scoped Manifold ContDiff
open Set Module Sutured
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M Y Y' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [CompactSpace Y'] {oY' : Manifold.Orientation (𝓡 3) Y'}

/-- **Sutured instanton homology is a whole eigenspace** of the surface, since for the other
eigenvalue of the point those of the surface are imaginary. -/
theorem suturedHomology_eq_maxGenEigenspace (L : Laws) (hγ : γ.IsBalanced) {C : γ.Closure oY}
    (hg : 2 ≤ C.genus) {w : Set Y} (hw : MeetsOddly C.fibreSurface w) {a : FloerData oY w}
    (d : OrientationData a) :
    d.suturedHomology C.fibreSurface =
      End.maxGenEigenspace (d.muOfMap C.dual) (2 * (C.genus : ℂ) - 2) := by
  have := connectedSpace_of_isBalanced C hγ
  let A : Marked := .ofClosure C hw isCircleMap_neg_one
  have : FiniteDimensional ℂ d.homology := Marked.finiteDimensional_homology (A := A) d
  obtain ⟨g, hgC, ht⟩ := exists_isOfType_dual hγ C
  obtain ⟨h, -⟩ := exists_isOddSurface_closure C hw hgC ht
  have hS : ∀ x ∈ End.maxGenEigenspace (d.muOfMap C.dual) (2 * (C.genus : ℂ) - 2),
      d.muPoint x ∈ End.maxGenEigenspace (d.muOfMap C.dual) (2 * (C.genus : ℂ) - 2) :=
    End.mapsTo_maxGenEigenspace_of_comm (L.commute_muPoint (A := A) d h.toIsCircleMap) _
  rw [d.suturedHomology_closure hw]
  refine inf_eq_left.2 ?_
  rw [Submodule.eq_iSup_inf_genEigenspace ⊤ hS (End.iSup_maxGenEigenspace_eq_top _)]
  refine iSup_le fun p => ?_
  by_cases hp : p = 2
  · exact hp ▸ inf_le_right
  by_contra h0
  obtain ⟨-, k, -, hk⟩ := L.exists_eq_two_mul_I (A := A) h d hp fun h1 => h0 (h1.le.trans bot_le)
  have h2 : 2 * (C.genus : ℝ) - 2 = 0 := by simpa using congrArg Complex.re hk
  have h3 : 2 * C.genus - 2 = 0 := by exact_mod_cast h2
  omega

/-- Sutured instanton homology does not depend on the closure. -/
theorem nonempty_suturedHomology_equiv_closures (L : Laws) (hγ : γ.IsBalanced) (C : γ.Closure oY)
    (C' : γ.Closure oY') (hg : 2 ≤ C.genus) (hC : C.HasNonseparatingCurve) (hg' : 2 ≤ C'.genus)
    (hC' : C'.HasNonseparatingCurve) {w : Set Y} {w' : Set Y'} (hw : MeetsOddly C.fibreSurface w)
    (hw' : MeetsOddly C'.fibreSurface w')
    (h : MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w C'.inclM w') {a : FloerData oY w}
    (d : OrientationData a) {a' : FloerData oY' w'} (d' : OrientationData a') :
    Nonempty (↥(d.suturedHomology C.fibreSurface) ≃ₗ[ℂ] ↥(d'.suturedHomology C'.fibreSurface)) := by
  have := connectedSpace_of_isBalanced C hγ
  have := connectedSpace_of_isBalanced C' hγ
  rcases isEmpty_or_nonempty M with hM | hM
  · have h1 := finrank_suturedHomology_of_isEmpty L hγ C (by omega) hw d
    have h2 := finrank_suturedHomology_of_isEmpty L hγ C' (by omega) hw' d'
    have := finite_of_finrank_pos (h1.symm ▸ one_pos)
    have := finite_of_finrank_pos (h2.symm ▸ one_pos)
    exact ⟨.ofFinrankEq _ _ (h1.trans h2.symm)⟩
  · exact nonempty_suturedHomology_equiv hw hw'
      ((joined_closures hγ C C' hg hC hg' hC' hw hw' h).hasSameSummands L) d d'

open MonopoleKnot MonopoleFloer

/-- The monopole homology of the empty manifold is `ℤ`. -/
theorem nonempty_equiv_int_of_isEmpty [IsEmpty M] (L : MonopoleKnot.Laws) (hγ : γ.IsBalanced)
    (C : γ.Closure oY) (hg : 2 ≤ C.genus) {V : ModuleCat.{0} ℤ} (hV : C.IsMonopoleHomology V) :
    Nonempty (V ≃ₗ[ℤ] ℤ) := by
  have := connectedSpace_of_isBalanced C hγ
  obtain ⟨S, _, _, _, g, s, f, -, q, ζ, hgC, -, hq, hζ, hζq, hs⟩ :=
    exists_isMappingTorusMap_closure C
  obtain ⟨W, hW, ⟨e⟩⟩ :=
    L.exists_isHomologySum_mappingTorus s.isOfType (by omega) hq hζ hζq
  have h1 : {t | HasChernValue oY t C.dual (2 * g - 2)} =
      {t | HasChernValue oY t ζ (2 * g - 2)} := ext fun t =>
    ⟨fun h => hasChernValue_of_sameClassOn h hζ hs,
      fun h => hasChernValue_of_sameClassOn h ⟨C.contMDiff_dual, C.norm_dual⟩ hs.symm⟩
  rw [C.isMonopoleHomology_iff, ← hgC, h1, ← structuresWith_one] at hV
  rw [← structuresWith_one] at hW
  obtain ⟨e'⟩ := L.nonempty_equiv_of_diffeomorph (.refl (𝓡 3) Y ∞) (.id oY) (η := ζ)
    (θ := fun _ => 1) (by omega) hV.2.2 hW
  exact ⟨e'.trans e⟩

/-- **Independence of the closure** from the laws of the two theories. -/
theorem nonempty_linearEquiv_closures_of_laws (L : Laws) (L' : MonopoleKnot.Laws)
    (γ : SuturedManifold o) (hγ : γ.IsBalanced) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y),
        2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧ IsStandardCurve C w) ∧
      ∀ (Y Y' : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
        [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
        [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [CompactSpace Y']
        (oY : Manifold.Orientation (𝓡 3) Y) (oY' : Manifold.Orientation (𝓡 3) Y')
        (C : γ.Closure oY) (C' : γ.Closure oY'),
        2 ≤ C.genus → C.HasNonseparatingCurve → 2 ≤ C'.genus → C'.HasNonseparatingCurve →
          ((∃ w, IsOddCurve C w) ∧
            (∀ w, IsOddCurve C w →
              (∃ a : FloerData oY w, Nonempty (OrientationData a)) ∧
              ∀ (a : FloerData oY w) (d : OrientationData a),
                FiniteDimensional ℂ ↥(d.suturedHomology C.fibreSurface) ∧
                  d.suturedHomology C.fibreSurface =
                    Module.End.maxGenEigenspace (d.mu C.fibreSurface) (2 * (C.genus : ℂ) - 2)) ∧
            ∀ (w : Set Y) (w' : Set Y'),
              IsStandardCurve C w ∧ IsStandardCurve C' w' ∨
                IsOddCurve C w ∧ IsOddCurve C' w' ∧
                  MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w C'.inclM w' →
              ∀ (a : FloerData oY w) (a' : FloerData oY' w')
                (d : OrientationData a) (d' : OrientationData a'),
                Nonempty (↥(d.suturedHomology C.fibreSurface) ≃ₗ[ℂ]
                  ↥(d'.suturedHomology C'.fibreSurface))) ∧
          ((∃ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V) ∧
            ∀ V V' : ModuleCat.{0} ℤ, C.IsMonopoleHomology V → C'.IsMonopoleHomology V' →
              Nonempty (V ≃ₗ[ℤ] V')) := by
  refine ⟨GaugeAnalysis.Closure.exists_closure_genus_curve γ hγ, ?_⟩
  intro Y Y' _ _ _ _ _ _ _ _ _ _ oY oY' C C' hg hC hg' hC'
  have := connectedSpace_of_isBalanced C hγ
  have := connectedSpace_of_isBalanced C' hγ
  have odd {w : Set Y} (h : IsOddCurve C w) := h.meetsOddly
  refine ⟨⟨?_, fun w hw => ⟨L.exists_data (.ofClosure C (odd hw) isCircleMap_neg_one), fun a d =>
      ⟨?_, suturedHomology_eq_maxGenEigenspace L hγ hg (odd hw) d⟩⟩, fun w w' h a a' d d' => ?_⟩,
    L'.exists_isMonopoleHomology C hg (C.isConnected_surface hγ.2.2), fun V V' hV hV' => ?_⟩
  · have h : ∃ w, MeetsOddly C.fibreSurface w := by
      rcases isEmpty_or_nonempty M with hM | hM
      exacts [exists_meetsOddly_of_isEmpty hγ C, exists_meetsOddly hγ C (by omega)]
    exact h.imp fun w hw => hw.isOddCurve
  · have : FiniteDimensional ℂ d.homology :=
      Marked.finiteDimensional_homology (A := .ofClosure C (odd hw) isCircleMap_neg_one) d
    infer_instance
  · obtain ⟨hw, hw', h⟩ : MeetsOddly C.fibreSurface w ∧ MeetsOddly C'.fibreSurface w' ∧
        MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) (𝓡 3) C.inclM w C'.inclM w' :=
      h.elim (fun h => ⟨odd h.1.isOddCurve, h.2.isOddCurve.meetsOddly,
        meetSurfacesWithSameParity_of_isStandardCurve h.1 h.2⟩) fun h =>
        ⟨odd h.1, h.2.1.meetsOddly, h.2.2⟩
    exact nonempty_suturedHomology_equiv_closures L hγ C C' hg hC hg' hC' hw hw' h d d'
  · rcases isEmpty_or_nonempty M with hM | hM
    · obtain ⟨e⟩ := nonempty_equiv_int_of_isEmpty L' hγ C hg hV
      obtain ⟨e'⟩ := nonempty_equiv_int_of_isEmpty L' hγ C' hg' hV'
      exact ⟨e.trans e'.symm⟩
    · exact L'.nonempty_equiv_closures hγ C C' hg hC hg' hC' hV hV'

end FurtherProofs.InstantonKnot
