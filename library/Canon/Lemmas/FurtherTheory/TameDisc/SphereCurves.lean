/-
Jordan curves on the sphere: all are images of the equator under homeomorphisms of the sphere.
-/
import Canon.Lemmas.FurtherTheory.TameDisc.Basic
import Canon.Lemmas.Jordan.ArcFamilyTransport
import Canon.Lemmas.Jordan.PlaneSchoenflies

/-!
# Jordan curves on the sphere

A Jordan curve on the sphere misses a point, and so it is a Jordan curve of the plane.  By the
theorem of Schoenflies it is the image of the equator under a homeomorphism of the sphere.

## Main results

* `FurtherTheory.TameDisc.exists_notMem_of_isJordanCurve`: it does not fill the sphere.
* `FurtherTheory.TameDisc.exists_homeomorph_image_equator_eq`: it is an image of the equator.
-/

open Jordan Metric Set Topology

noncomputable section

namespace FurtherTheory.TameDisc

/-- A Jordan curve does not fill the sphere. -/
theorem exists_notMem_of_isJordanCurve {c : Set Sphere} (hc : IsJordanCurve c) : ∃ o, o ∉ c := by
  obtain ⟨γ, hγ, hi, rfl⟩ := hc
  by_contra! hall
  let e : Circle ≃ₜ Sphere := hγ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective γ ⟨hi, hall⟩)
  obtain ⟨h, -⟩ := exists_homeomorph_onePoint_sphere (e 1)
  let f : ℂ → ℂ := fun z => e.symm (h z)
  have hf : Continuous f := continuous_subtype_val.comp
    (e.symm.continuous.comp (h.continuous.comp OnePoint.continuous_coe))
  have hfi : f.Injective := Subtype.val_injective.comp
    (e.symm.injective.comp (h.injective.comp OnePoint.coe_injective))
  have hopen := Complex.isOpen_image_of_continuousOn_of_injOn isOpen_univ hf.continuousOn hfi.injOn
  have hsub : f '' univ ⊆ sphere 0 1 := by
    rintro _ ⟨z, -, rfl⟩
    exact mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)
  have := interior_mono hsub (hopen.interior_eq.symm ▸ mem_image_of_mem f (mem_univ 0))
  rwa [interior_sphere _ one_ne_zero] at this

/-- A Jordan curve on the sphere is a Jordan curve of the plane. -/
theorem exists_isJordanCurve_plane {c : Set Sphere} (hc : IsJordanCurve c) :
    ∃ (e : OnePoint ℂ ≃ₜ Sphere) (J : Set ℂ), IsJordanCurve J ∧ (fun z : ℂ => e z) '' J = c := by
  obtain ⟨o, ho⟩ := exists_notMem_of_isJordanCurve hc
  obtain ⟨γ, hγ, hi, rfl⟩ := hc
  obtain ⟨e, he⟩ := exists_homeomorph_onePoint_sphere o
  have hemb : IsEmbedding fun z : ℂ => e z :=
    e.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have hmem : ∀ u, γ u ∈ range fun z : ℂ => e z := fun u => by
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1
      (fun h : e.symm (γ u) = OnePoint.infty => ho ⟨u, by rw [← he, ← h, e.apply_symm_apply]⟩)
    exact ⟨z, by simp only [hz, e.apply_symm_apply]⟩
  have hval : ∀ u, e (hemb.toHomeomorph.symm ⟨γ u, hmem u⟩ : ℂ) = γ u := fun u =>
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨γ u, hmem u⟩)
  refine ⟨e, _, ⟨fun u => hemb.toHomeomorph.symm ⟨γ u, hmem u⟩,
    hemb.toHomeomorph.symm.continuous.comp (hγ.subtype_mk _), fun u v h => hi ?_, rfl⟩, ?_⟩
  · exact (hval u).symm.trans ((congrArg (fun z : ℂ => e z) h).trans (hval v))
  · rw [← range_comp]
    exact congrArg range (funext hval)

/-- The equator is a Jordan curve. -/
theorem isJordanCurve_equator : IsJordanCurve {y : Sphere | y.1 2 = 0} := by
  have hn (u : Circle) :
      !₂[(u : ℂ).re, (u : ℂ).im, 0] ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    have h := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp
    nlinarith
  refine ⟨fun u => ⟨_, hn u⟩, ?_, fun u v h => ?_, ?_⟩
  · refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i <;> simp <;> fun_prop
  · have h' := congrArg Subtype.val h
    refine Circle.ext (Complex.ext ?_ ?_)
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h'
    · simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h'
  · ext y
    refine ⟨fun ⟨u, hu⟩ => hu ▸ by simp, fun h2 => ?_⟩
    have h1 : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := by
      have := mem_sphere_zero_iff_norm.1 y.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three, mem_ofPred.1 h2] at this
      simpa using this
    refine ⟨⟨⟨y.1 0, y.1 1⟩, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext ?_⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]
      nlinarith
    · ext i
      fin_cases i
      · simp
      · simp
      · simpa using (mem_ofPred.1 h2).symm

/-- **Every Jordan curve on the sphere is the image of the equator** under a homeomorphism of the
sphere. -/
theorem exists_homeomorph_image_equator_eq {c : Set Sphere} (hc : IsJordanCurve c) :
    ∃ g : Sphere ≃ₜ Sphere, g '' {y | y.1 2 = 0} = c := by
  obtain ⟨e, J, hJ, hE⟩ := exists_isJordanCurve_plane isJordanCurve_equator
  obtain ⟨e', J', hJ', rfl⟩ := exists_isJordanCurve_plane hc
  obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
  obtain ⟨Ψ', hΨ'⟩ := hJ'.exists_homeomorph_image_eq_sphere
  refine ⟨(e.symm.trans (Ψ.trans Ψ'.symm).onePointCongr).trans e', ?_⟩
  have hG : (Ψ.trans Ψ'.symm) '' J = J' := by
    rw [← Ψ'.injective.image_injective.eq_iff, hΨ', ← hΨ, ← image_comp]
    exact image_congr fun z _ => by simp
  rw [← hE, ← hG, ← image_comp, ← image_comp]
  exact image_congr fun z _ => by simp

end FurtherTheory.TameDisc

end
