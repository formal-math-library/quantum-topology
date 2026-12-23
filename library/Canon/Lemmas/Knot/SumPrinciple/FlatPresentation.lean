/-
The flat presentation of a presented sphere.
-/
import Canon.Lemmas.Knot.ConeOpen
import Canon.Lemmas.Knot.ConePunctured
import Canon.Lemmas.Knot.SumPrinciple.PresentedSphere
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The flat presentation of a presented sphere

A presented sphere `S` of `ℝ³` is the image of the unit sphere under a homeomorphism `H` of `ℝ³`
that is an orientation-preserving diffeomorphism off the origin.  Composing `H` with a Möbius
transformation that carries the plane `x₀ = 0` to the unit sphere minus a point gives a map `G`
that is an orientation-preserving diffeomorphism of the complement of two points onto the
complement of two points, under which `S` corresponds to the plane, and which preserves the
isotopy classes of links.  This transports every question about knots and the sphere `S` to the
flat model of knots and the plane.

The Möbius transformation is the inversion in the sphere of centre `e₀ = (1, 0, 0)` and radius
`√2`, which exchanges the plane `x₀ = 0` and the unit sphere minus `e₀`, followed by a linear
isometry of determinant `-1` taking `e₀` to a prescribed point of the unit sphere.

## Main results

* `Knot.det_fderiv_inversion_neg`: the Jacobian determinant of an inversion is negative.
* `Knot.norm_inversion_single_eq_one_iff`: the inversion exchanges plane and sphere.
* `Knot.IsPresentedSphere.exists_flat`: the flat presentation.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set EuclideanGeometry

namespace Knot

section Reflection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The reflection in the hyperplane orthogonal to a nonzero vector has determinant `-1`. -/
theorem det_reflection_orthogonal_span_singleton {v : F} (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : F →ₗ[ℝ] F) = -1 := by
  have h1 := (ℝ ∙ v)ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  exact h1

/-- The Jacobian determinant of the inversion in a sphere is negative off the centre. -/
theorem det_fderiv_inversion_neg {c x : F} {R : ℝ} (hR : R ≠ 0) (hx : x ≠ c) :
    (fderiv ℝ (inversion c R) x).det < 0 := by
  rw [(hasFDerivAt_inversion hx).fderiv]
  have hk : 0 < (R / dist x c) ^ 2 := by
    have : dist x c ≠ 0 := dist_ne_zero.mpr hx
    positivity
  rw [ContinuousLinearMap.det]
  rw [show (((R / dist x c) ^ 2 • ((ℝ ∙ (x - c))ᗮ.reflection : F →L[ℝ] F) : F →L[ℝ] F) :
      F →ₗ[ℝ] F) = (R / dist x c) ^ 2 • ((ℝ ∙ (x - c))ᗮ.reflection.toLinearEquiv : F →ₗ[ℝ] F)
    from rfl, LinearMap.det_smul, det_reflection_orthogonal_span_singleton (sub_ne_zero.mpr hx)]
  have := pow_pos hk (Module.finrank ℝ F)
  linarith

end Reflection

/-- For every unit vector `c` of `ℝ³` there is a linear isometry of negative determinant that
takes the first vector of the standard basis to `c`. -/
theorem exists_linearIsometryEquiv_det_neg {c : EuclideanSpace ℝ (Fin 3)} (hc : ‖c‖ = 1) :
    ∃ ρ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      LinearMap.det (ρ.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) < 0
        ∧ ρ (EuclideanSpace.single 0 1) = c := by
  by_cases h : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = c
  · have hv : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ≠ 0 := by
      intro h0
      have := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h0
      simp at this
    refine ⟨(ℝ ∙ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))ᗮ.reflection, ?_, ?_⟩
    · rw [det_reflection_orthogonal_span_singleton hv]
      norm_num
    · rw [← h]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp [EuclideanSpace.inner_single_left]
  · have hv : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - c ≠ 0 := sub_ne_zero.mpr h
    refine ⟨(ℝ ∙ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) - c))ᗮ.reflection, ?_, ?_⟩
    · rw [det_reflection_orthogonal_span_singleton hv]
      norm_num
    · apply Submodule.reflection_sub
      rw [hc]
      simp

/-- The inversion in the sphere of centre `e₀ = (1, 0, 0)` and radius `√2` takes `-e₀` to the
origin. -/
theorem inversion_single_neg :
    inversion (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (√2)
      (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 := by
  have h1 : dist (-EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 2 := by
    rw [dist_eq_norm, show -EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) =
      (-2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) by module, norm_smul]
    simp
  have h2 : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [inversion, h1, h2, vsub_eq_sub, vadd_eq_add]
  module

/-- **The inversion exchanges the plane and the sphere.**  The inversion in the sphere of centre
`e₀ = (1, 0, 0)` and radius `√2` takes a point `x ≠ e₀` to the unit sphere exactly when `x` lies
on the plane `x₀ = 0`. -/
theorem norm_inversion_single_eq_one_iff {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
    ‖inversion (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (√2) x‖ = 1 ↔ x 0 = 0 := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he₀
  set v : EuclideanSpace ℝ (Fin 3) := x - e₀ with hv
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hx
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hk : (√2 / ‖v‖) ^ 2 = 2 / ‖v‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hinner : ⟪v, e₀⟫ = x 0 - 1 := by
    rw [he₀, EuclideanSpace.inner_single_right]
    simp [hv, he₀]
  have he₀n : ‖e₀‖ = 1 := by simp [he₀]
  have hsq : ‖inversion e₀ (√2) x‖ ^ 2 = 4 / ‖v‖ ^ 2 * x 0 + 1 := by
    rw [inversion, dist_eq_norm, vsub_eq_sub, vadd_eq_add, ← hv, hk, norm_add_sq_real, norm_smul,
      real_inner_smul_left, hinner, he₀n, Real.norm_of_nonneg (by positivity)]
    field_simp
    ring
  have hpos : 0 < 4 / ‖v‖ ^ 2 := by positivity
  constructor
  · intro h
    rw [h] at hsq
    have h1 : 4 / ‖v‖ ^ 2 * x 0 = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hpos.ne'
    · exact h2
  · intro h
    rw [h, mul_zero, zero_add] at hsq
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

/-- **The flat presentation of a presented sphere.**  Let `S` be a presented sphere of `ℝ³` and
`Q` a set with dense complement that does not contain `S`.  Then there are a map `G` and two
points `a`, `b` such that `G` is smooth and injective on the complement of `{a, b}`, with positive
Jacobian determinant, the points that `G` sends into `S` are those of the plane `x₀ = 0`, the
image of the complement of `{a, b}` contains `Q`, every link that misses `a` and `b` is isotopic
to its image under `G`, and every link inside `Q` is the image under `G` of a link that misses `a`
and `b`. -/
theorem IsPresentedSphere.exists_flat {S Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPresentedSphere S) (hQ : Dense Qᶜ) (hQS : ¬S ⊆ Q) :
    ∃ (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (a b : EuclideanSpace ℝ (Fin 3)),
      ContDiffOn ℝ ∞ G {a, b}ᶜ ∧ Set.InjOn G {a, b}ᶜ ∧
      (∀ x ∉ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))), 0 < (fderiv ℝ G x).det) ∧
      (∀ x ∉ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))), G x ∈ S ↔ x 0 = 0) ∧
      Q ⊆ G '' {a, b}ᶜ ∧
      (∀ (n : ℕ) (L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∀ i t, L i t ∉ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))) →
        (∀ i t, L' i t = G (L i t)) → L'.IsotopicB L) ∧
      ∀ (n : ℕ) (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
        (∀ i t, L' i t ∈ Q) →
        ∃ L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
          (∀ i t, L i t ∉ ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))) ∧
          ∀ i t, G (L i t) = L' i t := by
  obtain ⟨O, hO, hOne, hH⟩ := hS
  obtain ⟨p₀, hp₀O, hp₀Q⟩ := hQ.inter_open_nonempty O hO hOne
  obtain ⟨H, hH0, hHS, hHs, hHd⟩ := hH p₀ hp₀O
  -- a point of the unit sphere whose image is not in `Q`
  obtain ⟨c₀, hc₀, hc₀Q⟩ : ∃ c₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, H c₀ ∉ Q := by
    by_contra hcon
    push Not at hcon
    apply hQS
    rw [← hHS]
    rintro _ ⟨c, hc, rfl⟩
    exact hcon c hc
  have hc₀n : ‖c₀‖ = 1 := by simpa using hc₀
  obtain ⟨ρ, hρdet, hρe⟩ := exists_linearIsometryEquiv_det_neg hc₀n
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he₀
  have hR : (√2 : ℝ) ≠ 0 := by positivity
  set ι : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := inversion e₀ (√2) with hι
  have hιι : ∀ x, ι (ι x) = x := inversion_inversion e₀ hR
  have hιinj : Function.Injective ι := inversion_injective e₀ hR
  have hιe : ∀ x, ι x = e₀ ↔ x = e₀ := fun x => inversion_eq_center hR
  have hιneg : ι (-e₀) = 0 := inversion_single_neg
  have hιz : ∀ x, ι x = 0 ↔ x = -e₀ := by
    intro x
    constructor
    · intro h
      exact hιinj (h.trans hιneg.symm)
    · rintro rfl
      exact hιneg
  have hιs : ∀ x, x ≠ e₀ → ContDiffAt ℝ ∞ ι x := fun x hx =>
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx
  -- the Möbius transformation
  set N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => ρ (ι x) with hN
  have hNs : ∀ x, x ≠ e₀ → ContDiffAt ℝ ∞ N x := fun x hx =>
    ρ.contDiff.contDiffAt.comp x (hιs x hx)
  have hNinj : Function.Injective N := ρ.injective.comp hιinj
  have hNd : ∀ x, x ≠ e₀ → 0 < (fderiv ℝ N x).det := by
    intro x hx
    have hd : HasFDerivAt ι (fderiv ℝ ι x) x :=
      (hasFDerivAt_inversion hx).differentiableAt.hasFDerivAt
    have h1 : fderiv ℝ N x = (ρ.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)).comp (fderiv ℝ ι x) :=
      ((ρ.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp x hd).fderiv
    rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos_of_neg_of_neg hρdet (det_fderiv_inversion_neg hR hx)
  have hN0 : ∀ x, N x = 0 ↔ x = -e₀ := by
    intro x
    rw [← hιz x]
    exact ρ.map_eq_zero_iff
  have hNe : ∀ x, N x = c₀ ↔ x = e₀ := by
    intro x
    rw [← hιe x, ← hρe]
    exact ρ.injective.eq_iff
  have hNn : ∀ x, x ≠ e₀ → (‖N x‖ = 1 ↔ x 0 = 0) := by
    intro x hx
    rw [← norm_inversion_single_eq_one_iff hx]
    simp only [hN, LinearIsometryEquiv.norm_map]
    exact Iff.rfl
  have hmem : ∀ x, x ∉ ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 3))) ↔ x ≠ -e₀ ∧ x ≠ e₀ := by
    intro x
    simp
  have hopen : IsOpen ({-e₀, e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) :=
    (Set.toFinite _).isClosed.isOpen_compl
  have hHat : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ H y := fun y hy =>
    hHs.contDiffAt (isOpen_compl_singleton.mem_nhds hy)
  -- the flat presentation
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => H (N x) with hG
  have hGat : ∀ x, x ∉ ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 3))) → ContDiffAt ℝ ∞ G x := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := (hmem x).mp hx
    exact (hHat (N x) fun h => hxa ((hN0 x).mp h)).comp x (hNs x hxb)
  have hGs : ContDiffOn ℝ ∞ G {-e₀, e₀}ᶜ := fun x hx => (hGat x hx).contDiffWithinAt
  have hGinj : Set.InjOn G {-e₀, e₀}ᶜ := fun x _ y _ hxy => hNinj (H.injective hxy)
  have hGd : ∀ x ∉ ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 3))), 0 < (fderiv ℝ G x).det := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := (hmem x).mp hx
    have hNx : N x ≠ 0 := fun h => hxa ((hN0 x).mp h)
    have h1 : fderiv ℝ G x = (fderiv ℝ H (N x)).comp (fderiv ℝ N x) :=
      fderiv_comp x ((hHat (N x) hNx).differentiableAt (by simp))
        ((hNs x hxb).differentiableAt (by simp))
    rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hHd _ hNx) (hNd x hxb)
  have hGS : ∀ x ∉ ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 3))), G x ∈ S ↔ x 0 = 0 := by
    intro x hx
    obtain ⟨-, hxb⟩ := (hmem x).mp hx
    rw [← hHS, hG]
    simp only
    rw [H.injective.mem_set_image, mem_sphere_zero_iff_norm, hNn x hxb]
  have hGQ : Q ⊆ G '' {-e₀, e₀}ᶜ := by
    intro q hq
    have hy0 : H.symm q ≠ 0 := by
      intro h
      apply hp₀Q
      rw [← hH0, ← h, H.apply_symm_apply]
      exact hq
    have hyc : H.symm q ≠ c₀ := by
      intro h
      apply hc₀Q
      rw [← h, H.apply_symm_apply]
      exact hq
    refine ⟨ι (ρ.symm (H.symm q)), ?_, ?_⟩
    · rw [mem_compl_iff, hmem]
      constructor
      · intro h
        have h1 : N (ι (ρ.symm (H.symm q))) = 0 := (hN0 _).mpr h
        simp only [hN, hιι, LinearIsometryEquiv.apply_symm_apply] at h1
        exact hy0 h1
      · intro h
        have h1 : N (ι (ρ.symm (H.symm q))) = c₀ := (hNe _).mpr h
        simp only [hN, hιι, LinearIsometryEquiv.apply_symm_apply] at h1
        exact hyc h1
    · simp only [hG, hN, hιι, LinearIsometryEquiv.apply_symm_apply, H.apply_symm_apply]
  refine ⟨G, -e₀, e₀, hGs, hGinj, hGd, hGS, hGQ, ?_, ?_⟩
  · intro n L L' hL hL'
    have hLa : ∀ i t, L i t ≠ -e₀ := fun i t => ((hmem _).mp (hL i t)).1
    have hLb : ∀ i t, L i t ≠ e₀ := fun i t => ((hmem _).mp (hL i t)).2
    have hNon : ContDiffOn ℝ ∞ N {e₀}ᶜ := fun x hx => (hNs x hx).contDiffWithinAt
    obtain ⟨L₁, hL₁⟩ := Link.exists_eq_comp_of_injOn isOpen_compl_singleton hNon
      hNinj.injOn (fun x hx => (hNd x hx).ne') L hLb
    have h1 : L₁.IsotopicB L := Link.isotopic_of_injOn_compl_singleton e₀ hNon hNinj.injOn
      (fun x hx => hNd x hx) L L₁ hLb hL₁
    have h2 : L'.IsotopicB L₁ := Link.isotopic_of_injOn_compl_singleton 0 hHs H.injective.injOn
      (fun x hx => hHd x hx) L₁ L' (fun i t => by
        rw [hL₁ i t]
        exact fun h => hLa i t ((hN0 _).mp h)) fun i t => by rw [hL' i t, hL₁ i t]
    exact h2.trans h1
  · intro n L' hL'
    exact Link.exists_comp_eq_of_forall_mem_image hopen hGs hGinj (fun x hx => (hGd x hx).ne') L'
      fun i t => hGQ (hL' i t)

end Knot
