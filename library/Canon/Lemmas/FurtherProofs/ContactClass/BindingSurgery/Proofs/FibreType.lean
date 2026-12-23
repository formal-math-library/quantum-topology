/-
The genus of the fibre of a submersion to the circle depends on its class only.
-/
import Canon.Lemmas.CircleFibration.CoverCohomology
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.DoubleSurface
import Canon.Lemmas.FurtherTheory.OddTheory.SurfaceHomology.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.CircleBundle

/-!
# The genus of the fibre of a submersion to the circle

Two submersions of a closed oriented three-manifold to the circle whose quotient has a continuous
logarithm have the same infinite cyclic covering, which is the product of the line with a fibre of
each.  So if one has a connected fibre of genus `g`, so has the other.

## Main results

* `FurtherProofs.ContactClass.exists_isOfType_of_isConnected`: a connected fibre is a closed
  surface of some genus.
* `FurtherProofs.ContactClass.isOfType_fibre_of_mul_exp`: the genus depends on the class only.
-/

open Set Filter Module Topology Bruschlinsky
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {f : N → ℂ}

/-- A connected fibre of a submersion to the circle is a closed surface of some genus. -/
theorem exists_isOfType_of_isConnected (o : Manifold.Orientation (𝓡 3) N)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ x, ‖f x‖ = 1)
    (hreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x ≠ 0) (hc : IsConnected {x | f x = 1}) :
    ∃ g, Surface.IsOfType ↥{x | f x = 1} g 0 0 := by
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
  obtain ⟨X, _, _, _, _, _, ι, C, ⟨oX⟩, hι, -, -, hr, -⟩ := FarFloer.Contact.exists_doubleSurface
    (T := T) (π := f) o (fun x _ => ⟨hf x, h1 x, hreg x⟩) fun i => i.elim0
  have hr' : range ι = {x | f x = 1 ∨ f x = -1} := by
    rw [hr]
    ext x
    simp
  set A : Set X := ι ⁻¹' {x | f x = 1} with hA
  have hAi : ι '' A = {x | f x = 1} := by
    rw [hA, image_preimage_eq_inter_range, hr', inter_eq_left]
    exact fun x hx => Or.inl hx
  have hfι : Continuous (f ∘ ι) := hf.continuous.comp hι.continuous
  have hAc : IsClopen A := by
    refine ⟨isClosed_singleton.preimage hfι, ?_⟩
    have hco : A = ((f ∘ ι) ⁻¹' {-1})ᶜ := by
      ext y
      have hy : f (ι y) = 1 ∨ f (ι y) = -1 := hr'.le (mem_range_self y)
      constructor
      · intro h h'
        have h2 : (1 : ℂ) = -1 := h.symm.trans h'
        norm_num at h2
      · exact fun h => hy.resolve_right h
    rw [hco]
    exact (isClosed_singleton.preimage hfι).isOpen_compl
  have hAp : IsPreconnected A := by
    rw [← hι.isInducing.isPreconnected_image, hAi]
    exact hc.2
  obtain ⟨_, ⟨x, hx, rfl⟩⟩ : (ι '' A).Nonempty := hAi ▸ hc.1
  obtain ⟨g, hg⟩ := FurtherTheory.OddTheory.exists_isOfType_connectedComponent
    { carrier := X, orientation := oX } x
  have hAx : connectedComponent x = A :=
    Subset.antisymm (hAc.connectedComponent_subset hx) (hAp.subset_connectedComponent hx)
  exact ⟨g, hg.of_homeomorph ((Homeomorph.setCongr hAx).trans
    ((hι.homeomorphImage A).trans (Homeomorph.setCongr hAi)))⟩

/-- The classes of maps to the circle of a product with the line are those of the other factor. -/
def sndEquiv (A : Type*) [TopologicalSpace A] : H1 A ≃ₗ[ℤ] H1 (ℝ × A) :=
  LinearEquiv.ofBijective (pullback (ContinuousMap.snd : C(ℝ × A, A)))
    ⟨Function.LeftInverse.injective (g := pullback (⟨fun y => (0, y), by fun_prop⟩ : C(A, ℝ × A)))
      fun a => by rw [← pullback_comp]; exact pullback_id a, pullback_snd_surjective A⟩

/-- **The genus of the fibre depends on the class only.**  If one of two submersions to the circle
whose quotient has a continuous logarithm has a fibre that is a closed surface of genus `g`, so has
the other. -/
theorem isOfType_fibre_of_mul_exp (o : Manifold.Orientation (𝓡 3) N)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ x, ‖f x‖ = 1)
    (hreg : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x ≠ 0) {f' : N → ℂ}
    (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f') (h1' : ∀ x, ‖f' x‖ = 1)
    (hreg' : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f' x ≠ 0) {v : N → ℝ} (hv : Continuous v)
    (hfv : ∀ x, f x = f' x * Complex.exp (v x * Complex.I)) {g : ℕ}
    (hg : Surface.IsOfType ↥{x | f' x = 1} g 0 0) : Surface.IsOfType ↥{x | f x = 1} g 0 0 := by
  let F : C(N, Circle) := ⟨fun x => ⟨f x, mem_sphere_zero_iff_norm.2 (h1 x)⟩,
    hf.continuous.subtype_mk _⟩
  let F' : C(N, Circle) := ⟨fun x => ⟨f' x, mem_sphere_zero_iff_norm.2 (h1' x)⟩,
    hf'.continuous.subtype_mk _⟩
  have hF := exists_trivialization_of_submersion (f := F) hf hreg
  have hF' := exists_trivialization_of_submersion (f := F') hf' hreg'
  have := hg.connectedSpace
  obtain ⟨⟨x', hx'⟩⟩ : Nonempty ↥{x | f' x = 1} := inferInstance
  obtain ⟨Φ', -, -⟩ := CircleBundle.exists_isUnwrapping F' hF' x'
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ = 1 := by
    obtain ⟨Ψ, _, hΨ⟩ := CircleBundle.exists_isUnwrapping F hF x'
    have h2 := (Ψ.symm (0, ⟨x', rfl⟩)).2
    rw [← hΨ.fst_apply, Homeomorph.apply_symm_apply] at h2
    exact ⟨_, (congrArg Subtype.val h2).trans (by simp)⟩
  obtain ⟨Φ, -, -⟩ := CircleBundle.exists_isUnwrapping F hF x₀
  have hset : F ⁻¹' {F x₀} = {x | f x = 1} := by
    ext x
    exact Subtype.ext_iff.trans (by rw [show ((F x₀ : Circle) : ℂ) = 1 from hx₀]; rfl)
  have hset' : F' ⁻¹' {F' x'} = {x | f' x = 1} := by
    ext x
    exact Subtype.ext_iff.trans (by rw [show ((F' x' : Circle) : ℂ) = 1 from hx']; rfl)
  let e : ℝ × ↥{x | f x = 1} ≃ₜ ℝ × ↥{x | f' x = 1} :=
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.setCongr hset.symm)).trans (Φ.symm.trans
      ((CircleBundle.unwrappedCongr F' F ⟨v, hv⟩ fun x => Subtype.ext (by
        rw [Circle.coe_mul, Circle.coe_exp]; exact hfv x)).symm.trans
        (Φ'.trans ((Homeomorph.refl ℝ).prodCongr (Homeomorph.setCongr hset')))))
  have hcon : ConnectedSpace ↥{x | f x = 1} := by
    have h2 : ConnectedSpace (ℝ × ↥{x | f x = 1}) :=
      e.symm.surjective.connectedSpace e.symm.continuous
    exact (Prod.snd_surjective (α := ℝ)).connectedSpace continuous_snd
  obtain ⟨g', hg'⟩ := exists_isOfType_of_isConnected o hf h1 hreg
    (isConnected_iff_connectedSpace.2 hcon)
  have hr := (((sndEquiv _).trans (pullbackEquiv e.symm)).trans (sndEquiv _).symm).finrank_eq
  rw [hg'.finrank_H1.2.2 rfl, hg.finrank_H1.2.2 rfl] at hr
  rwa [show g = g' by omega]

end FurtherProofs.ContactClass
