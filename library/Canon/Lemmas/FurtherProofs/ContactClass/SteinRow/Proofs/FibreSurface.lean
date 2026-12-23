/-
A closed fibre of a submersion to the circle as a Riemann surface.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.DoubleSurface
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.Manifold.GluedManifold

/-!
# Closed fibres as Riemann surfaces

A fibre of genus `g` of a submersion of a closed oriented three-manifold to the circle is the image
of a smooth embedding of a Riemann surface.

## Main results

* `FurtherProofs.ContactClass.exists_riemannSurface_fibre`
-/

open Set Function Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {f : N → ℂ}

/-- **A closed fibre** of a submersion to the circle is a Riemann surface. -/
theorem exists_riemannSurface_fibre (o : Manifold.Orientation (𝓡 3) N)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ x, ‖f x‖ = 1)
    (hreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x ≠ 0) {g : ℕ}
    (hg : Surface.IsOfType ↥{x | f x = 1} g 0 0) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : CompactSpace S) (_ : ConnectedSpace S) (ι : S → N), ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι ∧
      (∀ q, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι q)) ∧ Injective ι ∧ range ι = {x | f x = 1} ∧
      Surface.IsOfType S g 0 0 := by
  let L : Knot.Link (𝓡 3) N 0 :=
    { toFun := fun i => i.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0
      injective' := fun i => i.elim0 }
  let T : Knot.Tube L :=
    { toFun := fun i => i.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_injective' := fun i => i.elim0
      injective' := fun i => i.elim0
      core' := fun i => i.elim0 }
  obtain ⟨X, _, _, _, _, _, ι, C, ⟨oX⟩, hι, hιs, hdι, hr, -⟩ :=
    FarFloer.Contact.exists_doubleSurface (T := T) (π := f) o
      (fun x _ => ⟨hf x, h1 x, hreg x⟩) fun i => i.elim0
  have hr' : range ι = {x | f x = 1 ∨ f x = -1} := by
    rw [hr]
    ext x
    simp
  have hfι : Continuous (f ∘ ι) := hf.continuous.comp hι.continuous
  let A : TopologicalSpace.Opens X := ⟨ι ⁻¹' {x | f x = 1}, by
    have hco : ι ⁻¹' {x | f x = 1} = ((f ∘ ι) ⁻¹' {-1})ᶜ := by
      ext y
      have hy : f (ι y) = 1 ∨ f (ι y) = -1 := hr'.le (mem_range_self y)
      constructor
      · intro h h'
        have h2 : (1 : ℂ) = -1 := h.symm.trans h'
        norm_num at h2
      · exact fun h => hy.resolve_right h
    rw [hco]
    exact (isClosed_singleton.preimage hfι).isOpen_compl⟩
  have hAi : ι '' A = {x | f x = 1} := by
    rw [show (A : Set X) = ι ⁻¹' {x | f x = 1} from rfl, image_preimage_eq_inter_range, hr',
      inter_eq_left]
    exact fun x hx => Or.inl hx
  have hA : Surface.IsOfType A g 0 0 := hg.of_homeomorph
    ((hι.homeomorphImage A).trans (Homeomorph.setCongr hAi)).symm
  obtain ⟨S, _, _, _, _, _, _, _, -, Φ, -, hS, -⟩ :=
    FloerAnalysis.Diag.exists_generic_complexStructure hA (oX.restrictOpens A) finite_empty
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    fun q => ι (Φ q), hιs.comp (contMDiff_subtype_val.comp Φ.contMDiff), fun q => ?_,
    hι.injective.comp (Subtype.val_injective.comp Φ.injective), ?_, hS⟩
  · have h2 := (Φ.isLocalDiffeomorph q).comp _ _
      (isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := ∞) A (Φ q))
    have h3 := mfderiv_comp q (g := ι) (f := fun q => (Φ q : X))
      ((hιs _).mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp))
    rw [show (fun q => ι (Φ q)) = ι ∘ fun q => (Φ q : X) from rfl, h3]
    exact (hdι _).comp (h2.mfderivToContinuousLinearEquiv (by simp)).injective
  · rw [← hAi, show (fun q => ι (Φ q)) = ι ∘ (fun a : A => (a : X)) ∘ Φ from rfl, range_comp]
    exact congrArg (image ι) ((Φ.surjective.range_comp _).trans Subtype.range_coe)

end FurtherProofs.ContactClass
