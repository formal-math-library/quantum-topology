/-
Closures of a knot of every genus with a visible Seifert surface, in monopole homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.Visibility
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.VisibleClosure
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Context
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Visible.Proofs.HandledFibre
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Visible.Proofs.SurfaceTheory

/-!
# Closures of every genus with a visible surface

A closure of a knot by an annulus gets handles.  Its surface and the capped Seifert surface together
make the fibre of the squeezed angle, on which some structure with non-zero monopole homology takes
the largest value that the genus allows.  So it does on both surfaces.

## Main results

* `MonopoleKnot.Laws.exists_knotClosure`
-/

noncomputable section

open Set Function Topology Filter
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis GaugeAnalysis.KnotClosure
open GaugeAnalysis.KnotExterior
open Manifold (FlatTorus)
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ
  connectedSpace_knotClosure

/-- **Every knot has closures of every genus in which a Seifert surface of least genus is visible.**
-/
theorem Laws.exists_knotClosure (La : Laws) (K : _root_.Knot.Link (𝓡 3) SphereThree 1) {n : ℕ}
    (hn : 0 < n) : ∃ G : _root_.Sutured.KnotClosure K, G.closure.genus = n + 1 ∧
      Surface.IsOfType {y | G.cappedDual y = 1} (_root_.Knot.genus K + 1) 0 0 ∧
      (∀ y, G.cappedDual y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G.cappedDual y ≠ 0) ∧
      ∃ k, IsChernFunction G.Y G.orientation ∅ k ∧ k G.closure.dual = 2 * n ∧
        k G.cappedDual = 2 * _root_.Knot.genus K := by
  obtain ⟨k, F, τ, P, φ, L, T, ψ, hX, hT, ho, hF, hS, hg, hFg, hψ, rfl⟩ :=
    exists_isSurfaceExterior_of_knot K
  set g := _root_.Knot.genus (L.mapDiffeo ψ)
  suffices h : ∃ G : _root_.Sutured.KnotClosure L, G.closure.genus = n + 1 ∧
      Surface.IsOfType {y | G.cappedDual y = 1} (g + 1) 0 0 ∧
      (∀ y, G.cappedDual y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G.cappedDual y ≠ 0) ∧
      ∃ k, IsChernFunction G.Y G.orientation ∅ k ∧ k G.closure.dual = 2 * n ∧
        k G.cappedDual = 2 * g by
    obtain ⟨G, h⟩ := h
    exact ⟨mapClosure G hψ, h⟩
  have h := isSeifertMap_surfaceAngle T hX hT ho hF
  -- the gluing
  obtain ⟨S, _, _, _, oF, N, J, hJ⟩ := exists_isHandledTorus n
  obtain ⟨P', Q, η, -, ⟨hQ, hQ'⟩, -, -, ⟨hη, -⟩, ⟨hg1, hg2, hg3⟩, -⟩ :=
    hJ.exists_marked oF h.pos h.le_one
  have hηc : IsCircleMap η := by
    refine ⟨(hQ'.contMDiff_comp_iff hQ.surjective).1 ?_, fun y => ?_⟩
    · rw [show η ∘ Q = fun q => -(q.2 : ℂ) from funext fun q => hη q.1 q.2]
      exact (contDiff_neg.contMDiff.comp contMDiff_coe_sphere).comp contMDiff_snd
    · obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective y
      rw [hη, norm_neg, Circle.norm_coe]
  have hu₁ := isLocalDiffeomorph_middleCollar T
  have hu₂ := hJ.isLocalDiffeomorph_handleCollar hQ'
  have : PathConnectedSpace (Manifold.FlatTorus 2) :=
    Manifold.FlatTorus.proj_surjective.pathConnectedSpace Manifold.FlatTorus.continuous_proj
  obtain ⟨oS, hoS⟩ := exists_preserves_left (Manifold.FlatTorus.orientation 2)
    (exists_orientation T (Manifold.sphereOrientation 3)).choose hu₁
  obtain ⟨oP, hoP⟩ := exists_preserves_right oS P'.orientation hu₂
  obtain ⟨Z, _, _, _, oZ, v₁, v₂, Ψ, _, _, X⟩ := exists_isCrossGluing oS _ oP
    (hu₁.isLocalHomeomorph.isOpenEmbedding_of_injective (injective_middleCollar T))
    (hu₂.isLocalHomeomorph.isOpenEmbedding_of_injective (hJ.injective_handleCollar hQ.injective))
    hu₁ hu₂ hoS hoP
  obtain ⟨D, hD, hDd, hD1, -, hD2⟩ := exists_handledClosure h.preservesOrientation
    (preserves_seifertClosure h) hn hJ hQ hQ' X hηc hη
  replace hD2 := hD2 h hg1.toIsCircleMap (fun y hy => hg1.ne_one_or.elim
    (fun h1 => absurd hy (h1 y)) fun h1 => hg1.angularForm_ne_zero (h1.mfderiv_ne_zero y hy))
      hg2 hg3
  let G : _root_.Sutured.KnotClosure L :=
    { M := Shell T
      orientationM := shellOrientation T (Manifold.sphereOrientation 3)
      sutures := meridianSutures T (Manifold.sphereOrientation 3) h.preservesOrientation
      inclusion := Shell.val
      Y := Z
      orientation := oZ
      closure := D
      seifertSurface := toSphereThree '' F.carrier
      cappedDual := _
      isKnotExterior := isKnotExterior_meridianSutures h.preservesOrientation
      genus_pos := by rw [hD]; positivity
      hasNonseparatingCurve := hD1
      isSeifertCapping := hD2 }
  have hZ : ConnectedSpace Z := connectedSpace_knotClosure G
  -- the context
  obtain ⟨x, C, A, c⟩ := exists_isCollapse T hX hT hJ hQ hQ' X
  obtain ⟨R, hR, hR₁, hR₂⟩ := exists_twist_closedAngle T hX hT
  obtain ⟨P, ε, ρ, h', E, ⟨hP, hPe, hPs, hPf⟩, H, hcopy⟩ := exists_isSqueezedAngle T hX hT hg hFg
  obtain ⟨m, hm, hE⟩ := c.exists_isContext hX hT H hR hR₁ hR₂ hJ hQ hQ'.contMDiff.continuous X
    (isOddSurface_closedAngle hX hT ho hF hS).isOfType (by omega)
  obtain ⟨k, hk, hkE⟩ := La.isSurfaceTheory.isVisibility.isInductive.holdsOver hP hPe hPs hPf Z oZ
    _ _ _ _ hm (c.hasCopiesOf hQ.surjective X H hR₂ hcopy) oZ ∅ trivial
  have hka := hk.isAdditive
  -- the maps are pulled back
  have hang : IsCircleMap (closedAngle T φ ∘ C) :=
    ⟨(contMDiff_closedAngle T hX hT).comp c.contMDiff, fun _ => norm_closedAngle T hX hT _⟩
  have hdual : D.dual = surfaceDual T ∘ C := by
    refine hDd.trans (funext fun z => ?_)
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z
    · simp [(c.apply_inl y).1]
    · obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective y
      obtain ⟨q, h1, h2, h3, h4⟩ := c.apply_inr y b
      simp [h1, hη, surfaceDual_inr_of_re_nonpos T h3, h4]
  have hcap : G.cappedDual = fun z => collapse 1 ((closedAngle T φ ∘ C) z) := by
    have h1 {w : ℂ} (hw : w.re ≤ 0) : collapse 1 w = -1 := collapse_of_re_le one_pos (by simpa)
    refine funext fun z => ?_
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z
    · simp [G, (c.apply_inl y).1, cappedDual_surfaceAngle T hX hT]
    · obtain ⟨⟨y, b⟩, rfl⟩ := hQ.surjective y
      obtain ⟨q, h2, h3, -⟩ := c.apply_inr y b
      rw [comp_apply, h2, closedAngle_inr T hX hT, h3]
      refine (congrArg (Sum.elim _ _) (Ψ.symm_apply_apply _)).trans ?_
      by_cases hy : y ∈ J '' Nᶜ
      · obtain ⟨p, hp, rfl⟩ := hy
        obtain h4 | ⟨h4, h5⟩ := c.first_or p hp
        · exact (hg2 p hp b).trans (by rw [h4])
        · exact (hg2 p hp b).trans ((h1 h4).trans (h1 h5).symm)
      · exact (hg3 y hy b).trans (by rw [c.first_handle y hy, h1 (by simp)])
  -- the surfaces
  have hreg (y) (hy : D.dual y = 1) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) D.dual y ≠ 0 :=
    mfderiv_ne_zero_of_angularForm_ne_zero (D.dual_regular y hy)
  have hreg' (y) (hy : G.cappedDual y = 1) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G.cappedDual y ≠ 0 := by
    obtain ⟨_, _, -, -, -, ⟨-, -, -, h1⟩, -⟩ := G.isSeifertCapping
    exact mfderiv_ne_zero_of_angularForm_ne_zero (h1 y hy)
  have hs : {z | D.dual z = 1} = D.surface := ext D.dual_eq_one
  have hDc : IsCircleMap D.dual := ⟨D.contMDiff_dual, D.norm_dual⟩
  obtain ⟨b, hb⟩ := exists_isOfType_fibre oZ hDc hreg (hs ▸ D.isConnected_surface
    (meets_annuli_of_isKnotExterior (isKnotExterior_meridianSutures h.preservesOrientation)))
  obtain rfl : b = n + 1 := by
    have h1 := hb.eulerCharacteristic_eq_of_compact.2
    have h2 := hD
    rw [hs] at h1
    rw [_root_.Sutured.SuturedManifold.Closure.genus, h1] at h2
    omega
  have ht : Surface.IsOfType {y | G.cappedDual y = 1} (g + 1) 0 0 :=
    h.isOfType_fibre_handles hS hJ hQ hQ' X hg2 hg3
  -- the values
  obtain ⟨i, hi, hi'⟩ := La.exists_int_abs_le hk hDc hb (by omega) hreg
  obtain ⟨j, hj, hj'⟩ := La.exists_int_abs_le hk (isCircleMap_cappedDual G) ht (by omega) hreg'
  have hsum : k (E ∘ R ∘ C) = k G.cappedDual + k D.dual := by
    have h1 : closedAngle T φ ∘ R ∘ C = fun z =>
        Complex.exp (Real.pi * Complex.I) * ((closedAngle T φ ∘ C) z * D.dual z) := by
      rw [Complex.exp_pi_mul_I, hdual]
      exact funext fun z => (hR _).trans (neg_one_mul _).symm
    have h2 : IsCircleMap fun _ : Z => Complex.exp (Real.pi * Complex.I) := .exp contMDiff_const
    have h3 : IsCircleMap (closedAngle T φ ∘ R ∘ C) := h1 ▸ h2.mul (hang.mul hDc)
    rw [hka.congr h3 ⟨hm.contMDiff, hm.norm_eq_one⟩ (fun z => H.angle_eq_one _) fun z hz =>
        (R.continuous.comp c.contMDiff.continuous).continuousAt.eventually (H.eventually_eq _ hz),
      h1, hka.mul h2 (hang.mul hDc), hka.mul hang hDc, hka.exp contMDiff_const, zero_add,
      hka.eq_of_sameClassOn hang (isCircleMap_cappedDual G) (by
        rw [hcap]; exact sameClassOn_collapse hang)]
  have hχ : complexity (E ∘ R ∘ C) = 2 * (g + n) := by
    rw [complexity, hE.eulerCharacteristic_eq_of_compact.2]
    push_cast
    ring
  have hij : j + i = 2 * (g + n) := by
    rw [hkE, hj, hi, hχ] at hsum
    exact_mod_cast hsum.symm
  have := abs_le.1 hi'
  have := abs_le.1 hj'
  refine ⟨G, hD, ht, hreg', k, hk, hi.trans ?_, hj.trans ?_⟩
  · exact_mod_cast (by omega : i = 2 * n)
  · exact_mod_cast (by omega : j = 2 * g)

end FurtherProofs.MonopoleKnot
