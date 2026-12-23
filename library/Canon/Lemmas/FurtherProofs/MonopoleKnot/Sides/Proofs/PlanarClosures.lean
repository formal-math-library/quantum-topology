/-
Sutured homology of taut sutured manifolds does not vanish.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.EqualGenus
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.InsertedVisible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.OpenedVisible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SeamVisible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SplitClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.WithoutBalls
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Visible.Proofs.VisibleClosures
import Canon.Lemmas.Surface.DiscClassification

/-!
# Closures of taut sutured manifolds

If the auxiliary surface of a closure is planar, then no curve on it is non-separating, and the
surface of the closure is visible in another way.  One cuts the closure open along its surface, with
flipped annuli along the boundary of the auxiliary surface, and glues the closure of a product into
the cut, whose map to the circle splits into two smaller ones.  So the homology of taut sutured
manifolds does not vanish for any closure whose auxiliary surface lies in no disc.

## Main results

* `MonopoleKnot.Sides.isVisible_closure`: closures with planar auxiliary surface.
* `MonopoleKnot.Sides.suturedHomology_ne_bot_of_isTaut`: instanton homology.
* `MonopoleKnot.Sides.nontrivial_monopoleHomology_of_isTaut`: monopole homology.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP InstantonKnot Canon.Sutured

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {d : Discs 0 γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h}

/-- **The surface of a closure with planar auxiliary surface is visible.** -/
theorem isVisible_closure [CompactSpace S.Y] (ht : γ.IsTaut) (hγ : γ.IsBalanced)
    (hn : 2 ≤ γ.numAnnuli)
    (hp : ∀ x ∈ γ.rPlus, ¬ Nonempty (connectedComponentIn γ.rPlus x ≃ₜ closedBall (0 : ℂ) 1))
    (hT : γ.tori = ∅) (hg : 2 ≤ (S.closure hT).genus) : IsVisible (S.closure hT) := by
  have := connectedSpace_of_isBalanced (S.closure hT) hγ
  obtain ⟨k, s, e, F, δ, H, -⟩ := exists_isSide S hT
  obtain ⟨g, hgC, hgt⟩ := exists_isOfType_dual hγ (S.closure hT)
  have h1 : {y | F y = 1} = {y | (S.closure hT).dual y = 1} := ext fun y => H.dual_eq_one_iff.symm
  rw [← h1] at hgt
  have := E.compactSpace γ.isSide_rPlus
  have hF := H.isConnectedFibre hgt (by omega)
  obtain ⟨T, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := exists_isCollar hF.contMDiff hF.norm_eq_one
    hF.mfderiv_ne_zero hF.isConnected
  obtain ⟨oT, hoT⟩ := exists_orientation_of_collar S.orientation
    (hJ.exists_openCollar hρ hF.contMDiff.continuous hF.norm_eq_one).1
  obtain ⟨r, hr, q, q', P, hq, hq', hP, hV⟩ := H.exists_passesOver ht hγ hn hp hJ
  obtain ⟨N, _, _, _, _, _, _, oN, u, k', a, b, D, θ, σ, c, HN, HS⟩ :=
    exists_isClassSplitting oT hq hq'
  obtain ⟨oN, huo⟩ := exists_preserves_right oT oN HN.isLocalDiffeomorph
  apply H.isVisible hT
  intro B odd hB hX w hw
  exact hB.exists_apply_eq_complexity hX oT S.orientation oN hF hJ hρ hr hoT hP
    (hV hB.isVisibility) HN huo HS hw

section Closures

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- The auxiliary surface of a closure with planar auxiliary surface has at least two boundary
circles, or it is a disc. -/
theorem two_le_numAnnuli (hγ : γ.IsBalanced) (C : γ.Closure oY) (hg : 2 ≤ C.genus)
    (h0 : C.genusT = 0) (hD : ¬ ∃ D : Set Y, Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) ∧
      (∀ y ∈ D, C.dual y = 1) ∧ C.inclT '' {p | (p.1 : ℝ) = 1} ⊆ D) : 2 ≤ γ.numAnnuli := by
  by_contra! hn
  have h2 := C.isOfType
  have h3 := C.genus_eq
  rw [h0] at h2 h3
  obtain hn | hn : γ.numAnnuli = 0 ∨ γ.numAnnuli = 1 := by omega
  · have : IsEmpty M := not_nonempty_iff.1 fun _ => by
      obtain ⟨i⟩ := nonempty_annuli hγ
      exact absurd i.2 (by omega)
    rw [hn, AlgebraicTopology.eulerCharacteristic_of_isEmpty] at h3
    norm_num at h3
    omega
  · rw [hn] at h2
    obtain ⟨e⟩ := h2.nonempty_homeomorph_closedBall
    obtain ⟨e'⟩ := Surface.isOfType_closedBall_complex.nonempty_homeomorph_closedBall
    have : CompactSpace C.T := e.symm.compactSpace
    let i : C.T → Y := fun y => C.inclT (⟨1, by norm_num⟩, y)
    have hi : IsClosedEmbedding i := (C.inclT.continuous.comp (by fun_prop)).isClosedEmbedding
      fun y y' h => congrArg Prod.snd (C.injOn_inclT_plus (by norm_num) (by norm_num) h)
    refine hD ⟨range i, ⟨hi.isEmbedding.toHomeomorph.symm.trans (e.trans e'.symm)⟩, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact (C.dual_eq_one _).2 (.inr ⟨_, rfl, rfl⟩)
    · rintro _ ⟨⟨t, y⟩, ht, rfl⟩
      exact ⟨y, congrArg C.inclT (Prod.ext (Subtype.ext ht.symm) rfl)⟩

omit [CompactSpace Y] in
/-- A closure without a non-separating curve on the auxiliary surface, which lies in no disc, has
the genus of one with a visible surface, when balls are taken out of the sutured manifold. -/
theorem exists_isVisible (ht : γ.IsTaut) (hγ : γ.IsBalanced) (C : γ.Closure oY) (hg : 2 ≤ C.genus)
    (hC : ¬ C.HasNonseparatingCurve)
    (hD : ¬ ∃ D : Set Y, Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) ∧ (∀ y ∈ D, C.dual y = 1) ∧
      C.inclT '' {p | (p.1 : ℝ) = 1} ⊆ D) :
    ∃ (U : TopologicalSpace.Opens M) (_ : CompactSpace U) (hU : IsClosed (U : Set M))
      (C₀ : (FarFloer.Sutured.restrictPart γ U hU).Closure oY) (Z : Type) (_ : TopologicalSpace Z)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z) (_ : IsManifold (𝓡 3) ∞ Z) (_ : T2Space Z)
      (_ : CompactSpace Z) (oZ : Manifold.Orientation (𝓡 3) Z)
      (D : (FarFloer.Sutured.restrictPart γ U hU).Closure oZ),
      (FarFloer.Sutured.restrictPart γ U hU).IsBalanced ∧
      0 < (FarFloer.Sutured.restrictPart γ U hU).numAnnuli ∧ C₀.dual = C.dual ∧
        C₀.genus = C.genus ∧ C₀.genus = D.genus ∧ IsVisible D := by
  have h0 : C.genusT = 0 := by
    by_contra h0
    obtain ⟨c, hc, hd, hT⟩ := C.isOfType.exists_isEmbedding_isConnected_compl (by omega)
    exact hC (C.hasNonseparatingCurve_of_isConnected_compl hγ.2.2 c hc hd hT)
  obtain ⟨U, _, hU, ht', hγ', hp, -, hcl⟩ := exists_restrictPart_of_isTaut ht hγ oY
  obtain ⟨C₀, hd, hgT, hsub⟩ := hcl C
  have hs : C₀.genus = C.genus := by
    rw [SuturedManifold.Closure.genus, SuturedManifold.Closure.genus,
      ← show {y | C.dual y = 1} = C.surface from ext C.dual_eq_one,
      ← show {y | C₀.dual y = 1} = C₀.surface from ext C₀.dual_eq_one, hd]
  rw [h0] at hgT
  have hn := two_le_numAnnuli hγ' C₀ (hs ▸ hg) hgT fun ⟨D, h1, h2, h3⟩ =>
    hD ⟨D, h1, hd ▸ h2, hsub.trans h3⟩
  have hT := tori_eq_empty_of_meets_annuli hγ'.2.2
  obtain ⟨K⟩ := exists_boundaryCollar U
  obtain ⟨d, ⟨B⟩⟩ := exists_bulk K (FarFloer.Sutured.restrictPart γ U hU) 0
  obtain ⟨E⟩ := exists_endSurface _ (FarFloer.Sutured.restrictPart γ U hU).isSide_rPlus d
  obtain ⟨E'⟩ := exists_endSurface _ (FarFloer.Sutured.restrictPart γ U hU).isSide_rMinus d
  obtain ⟨q, hq, hr⟩ := d.exists_mem_body_forall_ne_rim
  obtain ⟨h, hh, ⟨S⟩⟩ := exists_seam B E E' hγ'.2.2 hγ'.2.1 q
  have := S.compactSpace hT
  have hSg : C₀.genus = (S.closure hT).genus := by
    rw [C₀.genus_eq, (S.closure hT).genus_eq, hgT]
    rfl
  exact ⟨U, _, hU, C₀, S.Y, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, S.orientation, S.closure hT, hγ', by omega, hd, hs, hSg,
    isVisible_closure ht' hγ' hn hp hT (hSg ▸ hs ▸ hg)⟩

open InstantonFloer.Admissible

/-- **Sutured instanton homology of taut manifolds does not vanish** for any closure whose auxiliary
surface lies in no disc of the surface. -/
theorem suturedHomology_ne_bot_of_isTaut (L : InstantonKnot.Laws) (ht : γ.IsTaut)
    (hγ : γ.IsBalanced) (C : γ.Closure oY) (hg : 2 ≤ C.genus)
    (hD : ¬ ∃ D : Set Y, Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) ∧ (∀ y ∈ D, C.dual y = 1) ∧
      C.inclT '' {p | (p.1 : ℝ) = 1} ⊆ D) {w : Set Y} (hw : MeetsOddly C.fibreSurface w)
    {a : FloerData oY w} (d : OrientationData a) : d.suturedHomology C.fibreSurface ≠ ⊥ := by
  by_cases hC : C.HasNonseparatingCurve
  · exact suturedHomology_ne_bot L hγ (hasVisibleClosures hγ ht) C hg hC hw d
  obtain ⟨U, _, hU, C₀, Z, _, _, _, _, _, oZ, D, hγ', hn, hd, hgC, hCD, hv⟩ :=
    exists_isVisible ht hγ C hg hC hD
  have hR : C₀.fibreSurface = C.fibreSurface :=
    Subtype.ext (congrArg (fun θ => ({y | θ y = 1}, θ)) hd)
  rw [← hR]
  exact hv.suturedHomology_ne_bot_of_genus_eq L hγ' ⟨0, hn⟩ C₀ hCD (by omega) (hR ▸ hw) d

/-- **Sutured monopole homology of taut manifolds does not vanish** for any closure whose auxiliary
surface lies in no disc of the surface. -/
theorem nontrivial_monopoleHomology_of_isTaut (L : Laws) (ht : γ.IsTaut) (hγ : γ.IsBalanced)
    (C : γ.Closure oY) (hg : 2 ≤ C.genus)
    (hD : ¬ ∃ D : Set Y, Nonempty (D ≃ₜ closedBall (0 : ℂ) 1) ∧ (∀ y ∈ D, C.dual y = 1) ∧
      C.inclT '' {p | (p.1 : ℝ) = 1} ⊆ D) {V : ModuleCat.{0} ℤ} (hV : C.IsMonopoleHomology V) :
    Nontrivial V := by
  by_cases hC : C.HasNonseparatingCurve
  · open Sutured in
    have := connectedSpace_of_isBalanced C hγ
    rcases isEmpty_or_nonempty M with hM | hM
    · obtain ⟨e⟩ := nonempty_equiv_int_of_isEmpty L hγ C hg hV
      exact e.toEquiv.nontrivial
    obtain ⟨i⟩ := nonempty_annuli hγ
    obtain ⟨n, hn⟩ := hasVisibleClosures hγ ht
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hg)
    -- a closure with a visible surface, whose genus is that of a multiple of the surface
    obtain ⟨Z, _, _, _, _, _, oZ, D, hDn, hDv⟩ :=
      hn (C.genusT + (n + 1) * (k + 1)) (by nlinarith)
    have := connectedSpace_of_isBalanced D hγ
    have h1 : (D.genusT : ℤ) = C.genusT + (n + 1 : ℕ) * (C.genus - 1) := by
      rw [hDn, show C.genus - 1 = k + 1 by linarith]
      push_cast
      ring
    have hgD : 2 ≤ D.genus := by
      have h2 := C.genus_eq
      have h3 := D.genus_eq
      have h4 : 0 ≤ ((n + 1 : ℕ) : ℤ) * (C.genus - 1) := mul_nonneg (by positivity) (by linarith)
      linarith
    obtain ⟨U, hU⟩ := L.exists_isMonopoleHomology D hgD (D.isConnected_surface hγ.2.2)
    obtain ⟨e⟩ := L.nonempty_equiv_of_genusT_eq hγ i C hC hg (Nat.succ_pos n) D h1 hV hU
    have hv : IsVisible D := hDv
    have := hv.nontrivial_of_genus_eq L hγ i D rfl (by omega) hU
    exact e.toEquiv.nontrivial
  obtain ⟨U, _, hU, C₀, Z, _, _, _, _, _, oZ, D, hγ', hn, hd, hgC, hCD, hv⟩ :=
    exists_isVisible ht hγ C hg hC hD
  have hR : C₀.fibreSurface = C.fibreSurface :=
    Subtype.ext (congrArg (fun θ => ({y | θ y = 1}, θ)) hd)
  exact hv.nontrivial_of_genus_eq L hγ' ⟨0, hn⟩ C₀ hCD (by omega)
    ((congrArg (MonopoleFloer.IsCheckHomologySum oY · V) hR).mpr hV)

end Closures

end FurtherProofs.MonopoleKnot.Sides
