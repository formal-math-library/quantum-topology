/-
The circles of the clasp model and the official Hopf link in the 3-sphere.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.ClasperClasp.SphereModel
import Canon.Published2.HopfLink.Sphere

/-!
# The circles of the clasp model

`Canon.ClaspModel` identifies space with the 3-sphere less a point by a stereographic projection.
Its two round circles `circleA` and `circleB` are the two components of the official Hopf link of
the 3-sphere.

## Main results

* `Published2.Links.ClaspModel.image_circleA`, `image_circleB`: the circles are the components.
* `Published2.Links.ClaspModel.isOpenEmbedding_toSphere`, `range_toSphere`: space is the sphere less
  a point.
-/

open Canon.ClaspModel Metric Published2.HopfLink Topology

noncomputable section

namespace Published2.Links.ClaspModel

/-- A pair of complex numbers as a vector with four real coordinates. -/
def coord : ℂ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 4) where
  toFun q := !₂[q.1.re, q.1.im, q.2.re, q.2.im]
  invFun p := (⟨p 0, p 1⟩, ⟨p 2, p 3⟩)
  left_inv _ := rfl
  right_inv p := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    have h : ∀ f g : EuclideanSpace ℝ (Fin 4) → ℝ, Continuous f → Continuous g →
        Continuous fun p => (⟨f p, g p⟩ : ℂ) := fun f g hf hg =>
      Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
    exact (h _ _ (by fun_prop) (by fun_prop)).prodMk (h _ _ (by fun_prop) (by fun_prop))

/-- A pair lies in the unit sphere of `ℂ²` exactly when its coordinates lie in that of `ℝ⁴`. -/
theorem coord_mem_sphere {q : ℂ × ℂ} : coord q ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔
    q ∈ unitPairs := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, one_pow]
  show q.1.re ^ 2 + q.1.im ^ 2 + q.2.re ^ 2 + q.2.im ^ 2 = 1 ↔
    Complex.normSq q.1 + Complex.normSq q.2 = 1
  rw [Complex.normSq_apply, Complex.normSq_apply]
  ring_nf

/-- The inverse stereographic projection of the clasp model, with values in the 3-sphere. -/
def toSphere (x : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨coord (toPair x), coord_mem_sphere.2 (toPair_mem x)⟩

/-- The point of the 3-sphere that is missing in space. -/
def spherePole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨coord pole, coord_mem_sphere.2 (by
    simp only [unitPairs, Set.mem_ofPred_eq, pole, Complex.normSq_ofReal]
    linear_combination two_mul_halfRoot_sq)⟩

/-- Space is the 3-sphere less a point. -/
theorem range_toSphere : Set.range toSphere = {spherePole}ᶜ := by
  refine Set.ext fun p => ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩ h
    exact toPair_ne_pole x (coord.injective (congrArg Subtype.val h))
  · obtain ⟨p, hp⟩ := p
    obtain ⟨q, rfl⟩ := coord.surjective p
    exact ⟨ofPair q, Subtype.ext (congrArg coord (toPair_ofPair (coord_mem_sphere.1 hp)
      fun e => h (Subtype.ext (congrArg coord e))))⟩

/-- The identification of space with a part of the 3-sphere is an open embedding. -/
theorem isOpenEmbedding_toSphere : IsOpenEmbedding toSphere := by
  have hinj : Function.LeftInverse
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ofPair (coord.symm p)) toSphere :=
    fun x => (congrArg ofPair (coord.symm_apply_apply _)).trans (ofPair_toPair x)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((coord.continuous.comp contDiff_toPair.continuous).subtype_mk _) hinj.injective fun U hU => ?_
  have hcont : ContinuousOn
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ofPair (coord.symm p)) {spherePole}ᶜ :=
    fun p hp => by
      rw [← range_toSphere] at hp
      obtain ⟨x, rfl⟩ := hp
      refine (ContinuousAt.comp (g := ofPair) ?_
        (coord.symm.continuous.comp continuous_subtype_val).continuousAt).continuousWithinAt
      exact (contDiffAt_ofPair (den_ne_zero (toPair_mem x) (toPair_ne_pole x))).continuousAt
  have himage : toSphere '' U = {spherePole}ᶜ ∩
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ofPair (coord.symm p)) ⁻¹' U := by
    rw [← range_toSphere]
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (congrArg (· ∈ U) (hinj x)).mpr hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (congrArg (· ∈ U) (hinj x)).mp hx, rfl⟩
  rw [himage]
  exact hcont.isOpen_inter_preimage isOpen_compl_singleton hU

/-- A complex number of length one is a pair of a cosine and a sine. -/
theorem exists_cos_sin {z : ℂ} (hz : Complex.normSq z = 1) :
    ∃ t : ℝ, Real.cos t = z.re ∧ Real.sin t = z.im := by
  obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff z).1 (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, hz, one_pow])
  exact ⟨t, by rw [← ht, Complex.exp_ofReal_mul_I_re], by rw [← ht, Complex.exp_ofReal_mul_I_im]⟩

/-- The horizontal circle of space is the first component of the official Hopf link. -/
theorem toSphere_mem_range_zero_iff {x : EuclideanSpace ℝ (Fin 3)} :
    toSphere x ∈ Set.range (sphereLink 0) ↔ x ∈ circleA := by
  constructor
  · rintro ⟨t, ht⟩
    have h := fun i => congrArg
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.1 i) ht
    exact Complex.ext (h 2).symm (h 3).symm
  · intro h
    have h' : (toPair x).2 = 0 := h
    obtain ⟨t, hc, hs⟩ := exists_cos_sin (z := (toPair x).1) (by
      simpa [unitPairs, h'] using toPair_mem x)
    refine ⟨t, Subtype.ext ?_⟩
    show !₂[Real.cos t, Real.sin t, 0, 0] =
      !₂[(toPair x).1.re, (toPair x).1.im, (toPair x).2.re, (toPair x).2.im]
    rw [h', hc, hs, Complex.zero_re, Complex.zero_im]

/-- The vertical circle of space is the second component of the official Hopf link. -/
theorem toSphere_mem_range_one_iff {x : EuclideanSpace ℝ (Fin 3)} :
    toSphere x ∈ Set.range (sphereLink 1) ↔ x ∈ circleB := by
  constructor
  · rintro ⟨t, ht⟩
    have h := fun i => congrArg
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.1 i) ht
    exact Complex.ext (h 0).symm (h 1).symm
  · intro h
    have h' : (toPair x).1 = 0 := h
    obtain ⟨t, hc, hs⟩ := exists_cos_sin (z := (toPair x).2) (by
      simpa [unitPairs, h'] using toPair_mem x)
    refine ⟨t, Subtype.ext ?_⟩
    show !₂[0, 0, Real.cos t, Real.sin t] =
      !₂[(toPair x).1.re, (toPair x).1.im, (toPair x).2.re, (toPair x).2.im]
    rw [h', hc, hs, Complex.zero_re, Complex.zero_im]

/-- The missing point is on neither component. -/
theorem range_sphereLink_subset (i : Fin 2) : Set.range (sphereLink i) ⊆ Set.range toSphere := by
  rw [range_toSphere]
  rintro _ ⟨t, rfl⟩ h
  have h' := fun j => congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => p.1 j)
    (Set.mem_singleton_iff.1 h)
  have hr : halfRoot ≠ 0 := fun e => by simpa [e] using two_mul_halfRoot_sq
  fin_cases i
  · exact hr (h' 2).symm
  · exact hr (h' 0).symm

/-- **The horizontal circle** of the clasp model is the first component of the official Hopf link of
the 3-sphere, in the identification of space with the sphere less a point. -/
theorem image_circleA : toSphere '' circleA = Set.range (sphereLink 0) := by
  refine Set.ext fun p => ⟨?_, fun hp => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact toSphere_mem_range_zero_iff.2 hx
  · obtain ⟨x, rfl⟩ := range_sphereLink_subset 0 hp
    exact ⟨x, toSphere_mem_range_zero_iff.1 hp, rfl⟩

/-- **The vertical circle** of the clasp model is the second component of the official Hopf link of
the 3-sphere, in the identification of space with the sphere less a point. -/
theorem image_circleB : toSphere '' circleB = Set.range (sphereLink 1) := by
  refine Set.ext fun p => ⟨?_, fun hp => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact toSphere_mem_range_one_iff.2 hx
  · obtain ⟨x, rfl⟩ := range_sphereLink_subset 1 hp
    exact ⟨x, toSphere_mem_range_one_iff.1 hp, rfl⟩

end Published2.Links.ClaspModel

end
