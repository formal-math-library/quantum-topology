/-
Charts of the 3-sphere around a link and a meridian disk.
-/
import Canon.InstantonFloer.Meridian
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Lemmas.InstantonFloer.MeridianDisk
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Charts around a meridian disk

A link of the 3-sphere and a meridian disk of it miss a point of the sphere. Read in the
stereographic chart from that point they are a link of `ℝ³` and a meridian disk of it.

## Main results

* `FurtherProofs.SingularDetection.exists_meridianDisk_of_comp`: disks read through an immersion.
* `FurtherProofs.SingularDetection.exists_chart_meridianDisk`: the chart.
-/

open Function Set Metric Manifold SingularInstanton
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

section Pullback

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}
  {k : Knot.Link (𝓡 3) M n} {L : Knot.Link (𝓡 3) M' n} {i : Fin n} {t : ℝ}
  {v : TangentSpace (𝓡 3) (L i t)}

/-- A smooth map of the plane which an injective smooth map, carrying one link to another, carries
to a meridian disk of the second link is a meridian disk of the first. -/
theorem exists_meridianDisk_of_comp (D : MeridianDisk L i t v) {f : M → M'}
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hi : Injective f) (hL : ∀ j s, f (k j s) = L j s) {D₀ : ℂ → M}
    (hD₀ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ D₀) (hD : ∀ w, f (D₀ w) = D w) :
    ∃ (v₀ : TangentSpace (𝓡 3) (k i t)) (D' : MeridianDisk k i t v₀), ∀ w, D' w = D₀ w := by
  have h0 : D₀ 0 = k i t := hi (by rw [hD, hL, D.apply_zero])
  have hd : ∀ w u, (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D w : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) u =
      (mfderiv (𝓡 3) (𝓡 3) f (D₀ w) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        ((mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D₀ w : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) u) := fun w u => by
    have h := mfderiv_comp w (hf.mdifferentiableAt (by simp)) (hD₀.mdifferentiableAt (by simp))
    rw [show f ∘ D₀ = D from funext hD] at h
    exact congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ u) h
  have hl : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      (mfderiv (𝓡 3) (𝓡 3) f (k i t) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (k i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) := by
    rw [← MeridianDisk.mfderiv_comp_link_apply_one k i t hf]
    exact congrArg (fun g => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (1 : ℝ)) (funext fun s => (hL i s).symm)
  exact ⟨(mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D₀ 0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℂ),
    { toFun := D₀
      contMDiff' := hD₀
      mfderiv_injective' := fun w hw u u' h => D.mfderiv_injective hw
        ((hd w u).trans ((congrArg _ h).trans (hd w u').symm))
      injOn' := fun w hw w' hw' h => D.injOn hw hw' (by rw [← hD, h, hD])
      apply_zero' := h0
      eq_zero_of_apply_eq' := fun w hw j s h => D.eq_zero_of_apply_eq hw (by rw [← hD, h, hL])
      mfderiv_ne' := fun w h => D.mfderiv_ne w (by
        refine (hd 0 w).trans (Eq.trans ?_ hl.symm)
        rw [h0]
        exact congrArg _ h)
      mfderiv_one' := rfl }, fun _ => rfl⟩

end Pullback

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n}
  {t : ℝ} {v : TangentSpace (𝓡 3) (L i t)}

/-- **Charts around a meridian disk**: a link of the 3-sphere and a meridian disk come from a link
of `ℝ³` and a meridian disk, by a diffeomorphism onto the complement of a point. -/
theorem exists_chart_meridianDisk (D : MeridianDisk L i t v) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (v₀ : TangentSpace (𝓡 3) (k i t))
      (D₀ : MeridianDisk k i t v₀), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧ Injective f ∧
        (∀ j s, f (k j s) = L j s) ∧ ∀ w, f (D₀ w) = D w := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let G (o : Option (Fin n)) (w : ℂ) : EuclideanSpace ℝ (Fin 4) :=
    o.elim (D w : EuclideanSpace ℝ (Fin 4)) fun j => L j w.re
  have hG : ∀ o, ContDiff ℝ 1 (G o) := by
    rintro (_ | j)
    · exact (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp D.contMDiff)).of_le (by simp)
    · exact ((contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (L.contMDiff j))).comp
        Complex.reCLM.contDiff).of_le (by simp)
  obtain ⟨p, hp, -, hpG⟩ := GeneralPosition.exists_mem_sphere_notMem_range hG
    (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]; norm_num)
    (x := EuclideanSpace.single 0 1) (by simp) one_pos
  let φ := stereographic' 3 (⟨p, by simpa using hp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    IsManifold.subset_maximalAtlas ⟨_, rfl⟩
  have hD : ∀ w, D w ∈ φ.source := fun w => by
    rw [stereographic'_source]
    exact fun h => hpG none ⟨w, congrArg Subtype.val h⟩
  have hL : ∀ j s, L j s ∈ φ.source := fun j s => by
    rw [stereographic'_source]
    exact fun h => hpG (some j) ⟨s, congrArg Subtype.val h⟩
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ.symm := fun x =>
    ⟨⟨φ.symm.toPartialEquiv, φ.symm.open_source, φ.symm.open_target,
      contMDiffOn_symm_of_mem_maximalAtlas hφ, contMDiffOn_of_mem_maximalAtlas hφ⟩,
      by simp [φ], fun _ _ => rfl⟩
  have hi : Injective φ.symm := injOn_univ.1 (by simpa [φ] using φ.symm.injOn)
  have hφD : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ fun w => φ (D w) :=
    (contMDiffOn_of_mem_maximalAtlas hφ).comp_contMDiff D.contMDiff hD
  have hφL : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => φ (L j s) := fun j =>
    (contMDiffOn_of_mem_maximalAtlas hφ).comp_contMDiff (L.contMDiff j) (hL j)
  let k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
    { toFun := fun j s => φ (L j s)
      contMDiff' := hφL
      periodic' := fun j s => congrArg φ (L.periodic j s)
      mfderiv_ne_zero' := fun j s h => L.mfderiv_ne_zero j s (by
        have h1 := mfderiv_comp s (hf.contMDiff.mdifferentiableAt (by simp))
          ((hφL j).mdifferentiableAt (by simp))
        rw [h, show φ.symm ∘ (fun s => φ (L j s)) = L j from
          funext fun s => φ.left_inv (hL j s)] at h1
        exact h1.trans (ContinuousLinearMap.comp_zero _))
      injective' := fun j j' s s' h => L.injective (φ.injOn (hL j s) (hL j' s') h) }
  obtain ⟨v₀, D₀, hD₀⟩ := exists_meridianDisk_of_comp (k := k) D hf.contMDiff hi
    (fun j s => φ.left_inv (hL j s)) hφD fun w => φ.left_inv (hD w)
  exact ⟨φ.symm, k, v₀, D₀, hf, hi, fun j s => φ.left_inv (hL j s), fun w => by
    rw [hD₀]
    exact φ.left_inv (hD w)⟩

end FurtherProofs.SingularDetection

end
