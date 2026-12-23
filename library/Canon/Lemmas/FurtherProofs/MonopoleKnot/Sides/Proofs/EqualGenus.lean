/-
Homology of a closure with the genus of one that has a visible surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.VisibleClosures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.Closures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Visible.Proofs.CrossingTheory

/-!
# Closures of one genus

Closures of one genus differ by regluing along the surface.  So instanton and monopole homology do
not vanish on a closure if the surface of another one of the same genus is visible.

## Main results

* `InstantonKnot.IsVisible.suturedHomology_ne_bot_of_genus_eq`: instanton homology.
* `InstantonKnot.IsVisible.nontrivial_of_genus_eq`: monopole homology.
-/

open scoped Manifold ContDiff
open Set Sutured
open InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M Y Z : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
  [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] [CompactSpace Z] {oZ : Manifold.Orientation (𝓡 3) Z}

/-- Sutured instanton homology does not vanish if a closure of the same genus has a visible
surface. -/
theorem IsVisible.suturedHomology_ne_bot_of_genus_eq {D : γ.Closure oZ} (h : IsVisible D)
    (L : Laws) (hγ : γ.IsBalanced) (i : Fin γ.numAnnuli) (C : γ.Closure oY)
    (hCD : C.genus = D.genus) (h0 : 0 < C.genus) {w : Set Y} (hw : MeetsOddly C.fibreSurface w)
    {a : FloerData oY w} (d : OrientationData a) : d.suturedHomology C.fibreSurface ≠ ⊥ := by
  have := connectedSpace_of_isBalanced C hγ
  have := connectedSpace_of_isBalanced D hγ
  obtain ⟨g, η, Ψ, hg, hη, hs, hr⟩ := exists_areReglued_of_genus_eq hγ i C D hCD
  obtain ⟨g', hg', ht⟩ := exists_isOfType_dual hγ C
  obtain rfl : g = g' := by exact_mod_cast hg.trans hg'.symm
  obtain ⟨g', hgD, htD⟩ := exists_isOfType_dual hγ D
  obtain rfl : g = g' := by exact_mod_cast (hg.trans hCD).trans hgD.symm
  obtain ⟨h1, he⟩ := exists_isOddSurface_closure C hw hg ht
  obtain ⟨η', κ, hκ, -, hη', -, -, -, hj⟩ := hr.exists_joined (by omega) h1 isClosed_empty
    fun _ h => h.elim
  obtain ⟨κ', hκ', hj'⟩ := hκ.exists_joined_of_sameClassOn oZ ⟨D.contMDiff_dual, D.norm_dual⟩
    (fun y hy => mfderiv_ne_zero hy (D.dual_regular y hy)) htD (hs.trans hη')
  have hw' : MeetsOddly D.fibreSurface κ' := ⟨hκ'.isTransverseCurve, hκ'.odd_ncard⟩
  obtain ⟨a', ⟨d'⟩⟩ := L.exists_data (.ofClosure D hw' isCircleMap_neg_one)
  obtain ⟨h2, he'⟩ := exists_isOddSurface_closure D hw' hgD htD
  obtain ⟨e⟩ := nonempty_suturedHomology_equiv hw hw'
    (Marked.Joined.hasSameSummands L (he ▸ hj.trans _ _ _ (he' ▸ hj'))) d d'
  refine fun h3 => h.suturedHomology_ne_bot L hγ hw' d' ?_
  have : Subsingleton (d.suturedHomology C.fibreSurface) := (Submodule.subsingleton_iff_eq_bot).2 h3
  exact (Submodule.subsingleton_iff_eq_bot).1 e.symm.toEquiv.subsingleton

/-- Sutured monopole homology does not vanish if a closure of the same genus has a visible
surface. -/
theorem IsVisible.nontrivial_of_genus_eq {D : γ.Closure oZ} (h : IsVisible D)
    (L : MonopoleKnot.Laws) (hγ : γ.IsBalanced) (i : Fin γ.numAnnuli) (C : γ.Closure oY)
    (hCD : C.genus = D.genus) (h0 : 2 ≤ C.genus) {V : ModuleCat.{0} ℤ}
    (hV : C.IsMonopoleHomology V) : Nontrivial V := by
  have := connectedSpace_of_isBalanced C hγ
  have := connectedSpace_of_isBalanced D hγ
  obtain ⟨U, hU⟩ := L.exists_isMonopoleHomology D (hCD ▸ h0) (D.isConnected_surface hγ.2.2)
  obtain ⟨e⟩ := L.nonempty_equiv_of_genus_eq hγ i C D hCD h0 hV hU
  have hk : 2 * D.genus - 2 ≠ 0 := by omega
  obtain ⟨K, hK, hKD⟩ := h L.isSurfaceTheory L.isCrossingTheory ∅ trivial
  obtain ⟨W, hW, hW0⟩ := L.exists_nontrivial hK ⟨D.contMDiff_dual, D.norm_dual⟩ hk
    (by rw [hKD, complexity_dual hγ])
  obtain ⟨f⟩ := L.nonempty_equiv_of_diffeomorph (.refl (𝓡 3) Z ∞) (.id oZ) (η := D.dual)
    (θ := fun _ => 1) (a := 0) hk (V := U) (V' := W)
    ((MonopoleKnot.structuresWith_one oZ D.dual _).symm ▸ hU.isHomologySum)
    ((MonopoleKnot.structuresWith_one oZ D.dual _).symm ▸ hW)
  have : Nontrivial W := by
    by_contra hn
    have := not_nontrivial_iff_subsingleton.1 hn
    exact not_subsingleton (TensorProduct ℤ ℂ W) inferInstance
  exact (e.trans f).toEquiv.nontrivial

end FurtherProofs.InstantonKnot
