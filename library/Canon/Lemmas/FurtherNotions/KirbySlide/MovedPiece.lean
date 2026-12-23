/-
Embedded pieces moved by isotopies of the manifold.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Box
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Pages
import Canon.Lemmas.FurtherNotions.KirbySlide.Piece

/-!
# Moving embedded pieces

An isotopy of the manifold moves a piece that is embedded beside a framed link, together with the
link and with all framed links in the piece.  A family of diffeomorphisms with compact support in
the piece is read as an isotopy of the manifold.

## Main results

* `FurtherNotions.KirbyIsotopy.exists_isIsotopyEnd_of_isSupportedFamily`: isotopies in a chart.
* `FurtherNotions.KirbyIsotopy.IsIsotopyEnd.exists_image`: the image of a framed link.
* `FurtherNotions.KirbySlide.IsPiece.isIsotopyEnd_comp`: the image of a piece.
-/

open Set Function TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace KirbyIsotopy

open Manifold

/-- **Isotopies in a chart.**  A family of diffeomorphisms supported in an open set of a vector
space, read through a parametrisation of an open set of a manifold, is an isotopy of the
manifold. -/
theorem exists_isIsotopyEnd_of_isSupportedFamily [T2Space M] {χ : F → M} {O : Set F}
    (hO : IsOpen O) (hχ : ∀ z ∈ O, IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ χ z) (hi : InjOn χ O)
    {Θ : ℝ → F → F} (hΘ : IsSupportedFamily O Θ) :
    ∃ f : M → M, IsIsotopyEnd I (χ '' O) f ∧ ∀ z ∈ O, f (χ z) = χ (Θ 1 z) := by
  obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΘ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C', hC', hCO', hid'⟩ := id hΘ'
  have hs := contMDiff_implantOn (V := ℝ) hO hχ hi hC hCO hΘ.1 hid fun t z hz => hΘ.mapsTo t hz
  have hs' := contMDiff_implantOn (V := ℝ) hO hχ hi hC' hCO' hΘ'.1 hid'
    fun t z hz => hΘ'.mapsTo t hz
  have hinv' : ∀ {A B : ℝ → F → F} (t : ℝ), IsSupportedFamily O B → (∀ z, A t (B t z) = z) →
      ∀ y, implantOn χ O (A t) (implantOn χ O (B t) y) = y := by
    intro A B t hB hAB y
    by_cases hy : y ∈ χ '' O
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply hi _ hz, implantOn_apply hi _ (hB.mapsTo t hz), hAB]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  let Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M) :=
    { toFun p := (p.1, implantOn χ O (Θ p.1) p.2)
      invFun p := (p.1, implantOn χ O (Θ' p.1) p.2)
      left_inv p := Prod.ext rfl (hinv' p.1 hΘ (fun z => (hinv p.1 z).1) p.2)
      right_inv p := Prod.ext rfl (hinv' p.1 hΘ' (fun z => (hinv p.1 z).2) p.2)
      contMDiff_toFun := contMDiff_fst.prodMk hs
      contMDiff_invFun := contMDiff_fst.prodMk hs' }
  refine ⟨implantOn χ O (Θ 1), ⟨Φ, fun _ => rfl, fun x => Prod.ext rfl ?_, ⟨χ '' C,
    image_mono hCO, ?_, fun t x hx => Prod.ext rfl (implantOn_of_notMem_image hi (hid t) hx)⟩,
    fun _ => rfl⟩, fun z hz => implantOn_apply hi _ hz⟩
  · exact implantOn_of_notMem_image (C := ∅) hi (fun z _ => hΘ.2.1 z) (by simp)
  · exact hC.image_of_continuousOn fun z hz =>
      (hχ z (hCO hz)).contMDiffAt.continuousAt.continuousWithinAt

/-- An isotopy of the manifold moves a framed link to an isotopic one. -/
theorem IsIsotopyEnd.exists_image [IsManifold I ∞ M] [T2Space M] {U : Set M} {f : M → M}
    (hf : IsIsotopyEnd I U f) (L : FramedLink I M) :
    ∃ L' : FramedLink I M, (L' : Set M) = f '' L ∧ L.IsotopicB L' := by
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  obtain ⟨-, L', hL', h⟩ := KirbyFullness.exists_isotopicB_of_isIsotopyEnd hf hb hL
  refine ⟨L', ?_, h⟩
  rw [hL', bandSet_comp]
  exact congrArg (image f) hL.symm

end KirbyIsotopy

namespace KirbySlide.IsPiece

open KirbyIsotopy

variable {p : F → M} {V : Opens F} {C C' : FramedLink I M}

/-- An isotopy of the manifold moves a piece and the link beside it. -/
theorem isIsotopyEnd_comp (h : IsPiece p V C) {U : Set M} {f : M → M} (hf : IsIsotopyEnd I U f)
    (hC : (C' : Set M) = f '' C) : IsPiece (f ∘ p) V C' := by
  obtain ⟨Θ, rfl⟩ := hf.exists_diffeomorph
  refine ⟨Θ.contMDiff.comp_contMDiffOn h.contMDiffOn, fun z hz => ?_,
    hf.injective.injOn.comp h.injOn (mapsTo_univ _ _), ?_⟩
  · rw [mfderiv_comp z (Θ.contMDiff.mdifferentiable (by simp) _)
      ((h.contMDiffOn.contMDiffAt (V.isOpen.mem_nhds hz)).mdifferentiableAt (by simp))]
    exact (Θ.mfderivToContinuousLinearEquiv (by simp) (p z)).injective.comp
      (h.injective_mfderiv z hz)
  · rw [hC, image_comp]
    exact (disjoint_image_iff hf.injective).2 h.disjoint

/-- A piece of full dimension is parametrised by local diffeomorphisms. -/
theorem isLocalDiffeomorphAt [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    (h : IsPiece p V C) (hF : Module.finrank ℝ F = Module.finrank ℝ E) {z : F} (hz : z ∈ V) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ p z := by
  have hi := h.injective_mfderiv z hz
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ⟨hi, ?_⟩
  · filter_upwards [V.isOpen.mem_nhds hz] with w hw
    exact h.contMDiffOn.contMDiffAt (V.isOpen.mem_nhds hw)
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := F) (V₂ := E) hF
      (f := (mfderiv 𝓘(ℝ, F) I p z : F →L[ℝ] E).toLinearMap)).1 hi

end KirbySlide.IsPiece

end FurtherNotions

end
