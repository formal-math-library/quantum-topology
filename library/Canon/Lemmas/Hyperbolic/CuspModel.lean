/-
The model of a rank two cusp, the projection of a complete hyperbolic structure, and isometries
that are translations in a Möbius coordinate.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.MoebiusHeight
import Canon.Lemmas.Hyperbolic.GlideReflection
import Canon.Lemmas.Hyperbolic.PicardAction
import Canon.Lemmas.Topology.ProperlyDiscontinuous
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle


/-!
# Model cusps

This file collects what the tests of cusp neighbourhoods need, stated for explicit subsets and
coordinates.

* `Hyperbolic.CompleteStructure.proj_eq_iff_exists_mem`, `proj_isCoveringMap`, `proj_continuous`,
  `proj_isOpenMap`, `proj_surj`: the projection `H³ → X` of a complete hyperbolic structure.
* `Hyperbolic.cuspModel w₁ w₂ h`: the orbit space of `H³` by the translations by `m w₁ + n w₂`,
  the model of a rank two cusp; `Hyperbolic.rankOneModel`, the orbit space by the translations by
  the integers.
* `Hyperbolic.dilationMatrix a ha`: the matrix whose Poincaré extension is `(z, t) ↦ (a z, a t)`.
* `Hyperbolic.eq_conj_translation`, `Hyperbolic.zpow_mul_zpow_conj_translation_eq_one`,
  `Hyperbolic.lower_left_eq_zero_of_translation_smul`, `Hyperbolic.translation_vector_eq`:
  isometries that are translations in a Möbius coordinate.
* `Hyperbolic.circleLoop f`: the closed curve `e^{2πis} ↦ f s` of a curve `f` of period one.
* `Hyperbolic.CompleteStructure.exists_mem_mul_eq_mul_of_homotopy`: closed curves of the quotient
  that are freely homotopic lift to curves equivariant under conjugate elements of the group.
* `Hyperbolic.CompleteStructure.norm_le_norm_of_mul_eq_mul`: conjugate elements that are
  translations in the coordinates of two closed horoballs with the same image have translation
  vectors of the same length.
* `Hyperbolic.picardModel`: the orbit space of the congruence subgroup of level `2 + i` of the
  Picard group; `Hyperbolic.picard_image_eq_or_disjoint`, `Hyperbolic.picard_mem_and_image_eq_iff`:
  the closed horoball of height one about the point at infinity is mapped onto itself or off
  itself by each element of this group, and is preserved exactly by the translations by the
  multiples of `2 + i`.
-/

open Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-! ### The projection of a complete hyperbolic structure -/

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The projection identifies two points of `H³` exactly when an element of the group maps the
first to the second. -/
theorem proj_eq_iff_exists_mem {p q : UpperHalfSpace} :
    S.proj p = S.proj q ↔ ∃ γ ∈ S.Γ, γ p = q := by
  unfold proj
  rw [S.homeomorph.symm.injective.eq_iff, Quotient.eq]
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨(γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹, S.Γ.inv_mem γ.2, ?_⟩
    exact (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm_apply_apply q
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨⟨γ⁻¹, S.Γ.inv_mem hγ⟩, ?_⟩
    exact γ.symm_apply_apply p

/-- The projection `H³ → X` is a covering map. -/
theorem proj_isCoveringMap : IsCoveringMap S.proj := by
  have h1 : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun γ => γ.1.isometry⟩
  have h2 : ProperlyDiscontinuousSMul S.Γ UpperHalfSpace :=
    properlyDiscontinuousSMul_of_finite_closedBall fun c r =>
      ((S.properlyDiscontinuous c r).preimage Subtype.val_injective.injOn).subset
        fun γ hγ => ⟨γ.2, hγ⟩
  have h3 : IsCancelSMul S.Γ UpperHalfSpace :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ p h => Subtype.ext (S.free γ γ.2 p h)
  exact ((isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := S.Γ) (E := UpperHalfSpace)).homeomorph_comp S.homeomorph.symm).isCoveringMap

/-- The projection `H³ → X` is continuous. -/
theorem proj_continuous : Continuous S.proj :=
  S.proj_isCoveringMap.continuous

/-- The projection `H³ → X` is an open map. -/
theorem proj_isOpenMap : IsOpenMap S.proj :=
  S.proj_isCoveringMap.isLocalHomeomorph.isOpenMap

/-- The projection `H³ → X` is surjective. -/
theorem proj_surj : Function.Surjective S.proj := fun x => by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (S.homeomorph x)
  refine ⟨p, ?_⟩
  unfold proj
  rw [hp, Homeomorph.symm_apply_apply]

/-! ### Lifting closed curves and their homotopies -/

/-- The projection is invariant under the group. -/
theorem proj_apply_of_mem {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (p : UpperHalfSpace) : S.proj (γ p) = S.proj p :=
  (S.proj_eq_iff_exists_mem.2 ⟨γ, hγ, rfl⟩).symm

/-- If the elements of the group preserve heights, a point projects into the image of the set of
the points whose height lies in `s` exactly when its height lies in `s`. -/
theorem proj_mem_image_setOf_t_mem_iff (hΓ : ∀ γ ∈ S.Γ, ∀ p : UpperHalfSpace, (γ p).t = p.t)
    (s : Set ℝ) (p : UpperHalfSpace) : S.proj p ∈ S.proj '' {q | q.t ∈ s} ↔ p.t ∈ s := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    obtain ⟨γ, hγ, rfl⟩ := S.proj_eq_iff_exists_mem.1 hqp
    rw [hΓ γ hγ]
    exact hq
  · exact fun hp => ⟨p, hp, rfl⟩

/-- If the elements of the group preserve heights, a point projects into the image of the closed
horoball `{(z, t) | a ≤ t}` exactly when its height is at least `a`. -/
theorem proj_mem_image_setOf_le_t_iff (hΓ : ∀ γ ∈ S.Γ, ∀ p : UpperHalfSpace, (γ p).t = p.t)
    (a : ℝ) (p : UpperHalfSpace) : S.proj p ∈ S.proj '' {q | a ≤ q.t} ↔ a ≤ p.t :=
  S.proj_mem_image_setOf_t_mem_iff hΓ (Set.Ici a) p

/-- If the elements of the group preserve heights, a point projects into the image of the open
horoball `{(z, t) | a < t}` exactly when its height is greater than `a`. -/
theorem proj_mem_image_setOf_lt_t_iff (hΓ : ∀ γ ∈ S.Γ, ∀ p : UpperHalfSpace, (γ p).t = p.t)
    (a : ℝ) (p : UpperHalfSpace) : S.proj p ∈ S.proj '' {q | a < q.t} ↔ a < p.t :=
  S.proj_mem_image_setOf_t_mem_iff hΓ (Set.Ioi a) p

/-- If the elements of the group preserve heights, the images of the closed horoballs of two
positive heights about the point at infinity are different. -/
theorem proj_image_setOf_le_t_eq_iff (hΓ : ∀ γ ∈ S.Γ, ∀ p : UpperHalfSpace, (γ p).t = p.t)
    {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    S.proj '' {q | a ≤ q.t} = S.proj '' {q | a' ≤ q.t} ↔ a = a' := by
  refine ⟨fun heq => ?_, fun heq => by rw [heq]⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 : S.proj (UpperHalfSpace.mk 0 a ha) ∈ S.proj '' {q | a ≤ q.t} :=
      (S.proj_mem_image_setOf_le_t_iff hΓ a _).2 le_rfl
    rw [heq, S.proj_mem_image_setOf_le_t_iff hΓ] at h1
    exact absurd h1 (not_le.2 hlt)
  · have h1 : S.proj (UpperHalfSpace.mk 0 a' ha') ∈ S.proj '' {q | a' ≤ q.t} :=
      (S.proj_mem_image_setOf_le_t_iff hΓ a' _).2 le_rfl
    rw [← heq, S.proj_mem_image_setOf_le_t_iff hΓ] at h1
    exact absurd h1 (not_le.2 hlt)

/-- Lifting a homotopy of closed curves: if a curve `σ` in `H³` is equivariant under the unit
translation of the parameter and an element `γ` of the group, and a homotopy of curves of period
one starts at the projection of `σ`, then the other end of the homotopy is the projection of a
curve that is equivariant under the same element `γ`. -/
theorem exists_lift_of_periodic_homotopy {σ : ℝ → UpperHalfSpace} (hσ : Continuous σ)
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) (hσγ : ∀ s, σ (s + 1) = γ (σ s))
    (K : C(unitInterval × ℝ, X)) (hK : ∀ t s, K (t, s + 1) = K (t, s))
    (hK0 : ∀ s, K (0, s) = S.proj (σ s)) :
    ∃ ρ : ℝ → UpperHalfSpace, Continuous ρ ∧ (∀ s, ρ (s + 1) = γ (ρ s)) ∧
      ∀ s, S.proj (ρ s) = K (1, s) := by
  have cov := S.proj_isCoveringMap
  have hL : ∀ x, S.proj (cov.liftHomotopy K ⟨σ, hσ⟩ hK0 x) = K x := fun x =>
    congrFun (cov.liftHomotopy_lifts K ⟨σ, hσ⟩ hK0) x
  have hL0 : ∀ s, cov.liftHomotopy K ⟨σ, hσ⟩ hK0 (0, s) = σ s := fun s =>
    cov.liftHomotopy_zero K ⟨σ, hσ⟩ hK0 s
  have hAB : (fun x : unitInterval × ℝ => cov.liftHomotopy K ⟨σ, hσ⟩ hK0 (x.1, x.2 + 1)) =
      fun x => γ (cov.liftHomotopy K ⟨σ, hσ⟩ hK0 x) := by
    refine cov.eq_of_comp_eq ?_ ?_ ?_ (0, 0) ?_
    · exact (cov.liftHomotopy K ⟨σ, hσ⟩ hK0).continuous.comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const))
    · exact γ.continuous.comp (cov.liftHomotopy K ⟨σ, hσ⟩ hK0).continuous
    · funext x
      change S.proj (cov.liftHomotopy K ⟨σ, hσ⟩ hK0 (x.1, x.2 + 1)) =
        S.proj (γ (cov.liftHomotopy K ⟨σ, hσ⟩ hK0 x))
      rw [hL, hK, S.proj_apply_of_mem hγ, hL]
    · change cov.liftHomotopy K ⟨σ, hσ⟩ hK0 (0, 0 + 1) = γ (cov.liftHomotopy K ⟨σ, hσ⟩ hK0 (0, 0))
      rw [hL0, hL0, hσγ]
  exact ⟨fun s => cov.liftHomotopy K ⟨σ, hσ⟩ hK0 (1, s),
    (cov.liftHomotopy K ⟨σ, hσ⟩ hK0).continuous.comp (continuous_const.prodMk continuous_id),
    fun s => congrFun hAB (1, s), fun s => hL (1, s)⟩

/-- Two equivariant curves in `H³` with the same projection differ by an element of the group,
which conjugates the two elements under which the curves are equivariant. -/
theorem exists_mem_mul_eq_mul_of_proj_eq {ρ ρ' : ℝ → UpperHalfSpace} (hρ : Continuous ρ)
    (hρ' : Continuous ρ') {γ γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (hγ' : γ' ∈ S.Γ) (hργ : ∀ s, ρ (s + 1) = γ (ρ s)) (hργ' : ∀ s, ρ' (s + 1) = γ' (ρ' s))
    (h : ∀ s, S.proj (ρ s) = S.proj (ρ' s)) :
    ∃ δ ∈ S.Γ, γ * δ = δ * γ' := by
  obtain ⟨δ, hδ, h0⟩ := S.proj_eq_iff_exists_mem.1 (h 0).symm
  refine ⟨δ, hδ, ?_⟩
  have heq : ρ = fun s => δ (ρ' s) := by
    refine S.proj_isCoveringMap.eq_of_comp_eq hρ (δ.continuous.comp hρ') ?_ 0 h0.symm
    funext s
    change S.proj (ρ s) = S.proj (δ (ρ' s))
    rw [S.proj_apply_of_mem hδ, h]
  have h1 : ((γ * δ)⁻¹ * (δ * γ')) (ρ' 0) = ρ' 0 := by
    have e : (δ * γ') (ρ' 0) = (γ * δ) (ρ' 0) := by
      change δ (γ' (ρ' 0)) = γ (δ (ρ' 0))
      rw [← hργ' 0, ← congrFun heq (0 + 1), ← congrFun heq 0, hργ]
    change (γ * δ)⁻¹ ((δ * γ') (ρ' 0)) = ρ' 0
    rw [e]
    exact (γ * δ).symm_apply_apply (ρ' 0)
  have h2 := S.free _ (S.Γ.mul_mem (S.Γ.inv_mem (S.Γ.mul_mem hγ hδ)) (S.Γ.mul_mem hδ hγ')) _ h1
  exact (inv_mul_eq_one.1 h2)

/-- Freely homotopic closed curves have conjugate deck transformations: if two closed curves of
`X` that are the projections of curves `σ`, `σ'` of `H³`, equivariant under the elements `γ`,
`γ'` of the group, are both freely homotopic to a third closed curve, then `γ` and `γ'` are
conjugate in the group. -/
theorem exists_mem_mul_eq_mul_of_homotopy {σ σ' : ℝ → UpperHalfSpace} (hσ : Continuous σ)
    (hσ' : Continuous σ') {γ γ' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    (hγ' : γ' ∈ S.Γ) (hσγ : ∀ s, σ (s + 1) = γ (σ s)) (hσγ' : ∀ s, σ' (s + 1) = γ' (σ' s))
    (H H' : C(Circle × unitInterval, X)) (h0 : ∀ u, H (u, 0) = H' (u, 0))
    (h1 : ∀ s : ℝ, H (Circle.exp (2 * Real.pi * s), 1) = S.proj (σ s))
    (h1' : ∀ s : ℝ, H' (Circle.exp (2 * Real.pi * s), 1) = S.proj (σ' s)) :
    ∃ δ ∈ S.Γ, γ * δ = δ * γ' := by
  have hper : ∀ s : ℝ, Circle.exp (2 * Real.pi * (s + 1)) = Circle.exp (2 * Real.pi * s) := by
    intro s
    rw [mul_add, mul_one]
    exact Circle.periodic_exp _
  have hc : Continuous fun x : unitInterval × ℝ =>
      ((Circle.exp (2 * Real.pi * x.2), unitInterval.symm x.1) : Circle × unitInterval) :=
    (Circle.exp.continuous.comp (continuous_const.mul continuous_snd)).prodMk
      (unitInterval.continuous_symm.comp continuous_fst)
  obtain ⟨ρ, hρ, hργ, hρH⟩ := S.exists_lift_of_periodic_homotopy hσ hγ hσγ
    (H.comp ⟨_, hc⟩) (fun t s => by
      change H (Circle.exp (2 * Real.pi * (s + 1)), unitInterval.symm t) =
        H (Circle.exp (2 * Real.pi * s), unitInterval.symm t)
      rw [hper]) (fun s => by
      change H (Circle.exp (2 * Real.pi * s), unitInterval.symm 0) = _
      rw [unitInterval.symm_zero, h1])
  obtain ⟨ρ', hρ', hργ', hρH'⟩ := S.exists_lift_of_periodic_homotopy hσ' hγ' hσγ'
    (H'.comp ⟨_, hc⟩) (fun t s => by
      change H' (Circle.exp (2 * Real.pi * (s + 1)), unitInterval.symm t) =
        H' (Circle.exp (2 * Real.pi * s), unitInterval.symm t)
      rw [hper]) (fun s => by
      change H' (Circle.exp (2 * Real.pi * s), unitInterval.symm 0) = _
      rw [unitInterval.symm_zero, h1'])
  refine S.exists_mem_mul_eq_mul_of_proj_eq hρ hρ' hγ hγ' hργ hργ' fun s => ?_
  rw [hρH, hρH']
  change H (Circle.exp (2 * Real.pi * s), unitInterval.symm 1) =
    H' (Circle.exp (2 * Real.pi * s), unitInterval.symm 1)
  rw [unitInterval.symm_one, h0]

end CompleteStructure

/-! ### Model structures -/

/-- The model of a rank two cusp: the complete hyperbolic structure of the orbit space of `H³` by
the group generated by the translations by two complex numbers that are linearly independent over
`ℝ`. -/
def cuspModel (w₁ w₂ : ℂ) (h : LinearIndependent ℝ ![w₁, w₂]) :
    CompleteStructure (MulAction.orbitRel.Quotient
      (Subgroup.closure {translation w₁, translation w₂}) UpperHalfSpace) where
  Γ := Subgroup.closure {translation w₁, translation w₂}
  free := eq_one_of_mem_closure_pair_translation_of_fixed w₁ w₂
  properlyDiscontinuous := finite_closure_pair_translation_closedBall_inter h
  homeomorph := Homeomorph.refl _

/-- The model of a rank one cusp: the complete hyperbolic structure of the orbit space of `H³` by
the group generated by the translation by `1`. -/
def rankOneModel : CompleteStructure (MulAction.orbitRel.Quotient
    (Subgroup.zpowers (translation 1)) UpperHalfSpace) where
  Γ := Subgroup.zpowers (translation 1)
  free := eq_one_of_mem_zpowers_translation_of_fixed (by simp)
  properlyDiscontinuous := finite_zpowers_translation_closedBall_inter (by simp)
  homeomorph := Homeomorph.refl _

/-- An isometry of `H³` that preserves heights maps the set of the points whose height lies in `s`
onto itself. -/
theorem image_setOf_t_mem_of_forall_t_eq (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hγ : ∀ p, (γ p).t = p.t) (s : Set ℝ) : γ '' {p | p.t ∈ s} = {p | p.t ∈ s} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    change (γ p).t ∈ s
    rw [hγ]
    exact hp
  · intro hq
    refine ⟨γ.symm q, ?_, γ.apply_symm_apply q⟩
    have h := hγ (γ.symm q)
    rw [γ.apply_symm_apply] at h
    change (γ.symm q).t ∈ s
    rw [← h]
    exact hq

/-- An isometry of `H³` that preserves heights maps each closed horoball `{(z, t) | a ≤ t}` onto
itself. -/
theorem image_setOf_le_t_of_forall_t_eq (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hγ : ∀ p, (γ p).t = p.t) (a : ℝ) : γ '' {p | a ≤ p.t} = {p | a ≤ p.t} :=
  image_setOf_t_mem_of_forall_t_eq γ hγ (Set.Ici a)

/-- An isometry of `H³` that preserves heights maps each open horoball `{(z, t) | a < t}` onto
itself. -/
theorem image_setOf_lt_t_of_forall_t_eq (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hγ : ∀ p, (γ p).t = p.t) (a : ℝ) : γ '' {p | a < p.t} = {p | a < p.t} :=
  image_setOf_t_mem_of_forall_t_eq γ hγ (Set.Ioi a)

/-- The closure of the open horoball with coordinate `g` is the closed horoball with coordinate
`g`. -/
theorem closure_image_smul_setOf_one_lt_t (g : SpecialLinearGroup (Fin 2) ℂ) :
    closure ((fun p : UpperHalfSpace => g • p) '' {p | 1 < p.t}) =
      (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} := by
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have ho : IsOpenMap fun p : UpperHalfSpace => p.t :=
    isOpenMap_snd.comp isOpenEmbedding_coords.isOpenMap
  have hcl : closure {p : UpperHalfSpace | 1 < p.t} = {p | 1 ≤ p.t} := by
    have h := ho.preimage_closure_eq_closure_preimage ht (Set.Ioi 1)
    rw [closure_Ioi] at h
    exact h.symm
  rw [← hcl]
  exact ((Homeomorph.smul g).image_closure {p : UpperHalfSpace | 1 < p.t}).symm

/-! ### Dilations -/

/-- The diagonal matrix of `SL(2, ℂ)` with entries `√a` and `1 / √a`, for `a > 0`: its Poincaré
extension is the dilation `(z, t) ↦ (a z, a t)`. -/
def dilationMatrix (a : ℝ) (ha : 0 < a) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![(Real.sqrt a : ℂ), 0; 0, (Real.sqrt a : ℂ)⁻¹], by
    have h : (Real.sqrt a : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 ha).ne'
    rw [det_fin_two_of]
    field_simp
    ring⟩

theorem dilationMatrix_lower_left (a : ℝ) (ha : 0 < a) : (dilationMatrix a ha) 1 0 = 0 := rfl

theorem dilationMatrix_upper_left (a : ℝ) (ha : 0 < a) :
    (dilationMatrix a ha) 0 0 = (Real.sqrt a : ℂ) := rfl

theorem dilationMatrix_upper_right (a : ℝ) (ha : 0 < a) : (dilationMatrix a ha) 0 1 = 0 := rfl

theorem normSq_dilationMatrix_upper_left (a : ℝ) (ha : 0 < a) :
    Complex.normSq ((dilationMatrix a ha) 0 0) = a := by
  rw [dilationMatrix_upper_left, Complex.normSq_ofReal, Real.mul_self_sqrt ha.le]

theorem dilationMatrix_upper_left_sq (a : ℝ) (ha : 0 < a) :
    (dilationMatrix a ha) 0 0 ^ 2 = (a : ℂ) := by
  rw [dilationMatrix_upper_left, ← Complex.ofReal_pow, Real.sq_sqrt ha.le]

/-- The dilation by `a` multiplies heights by `a`. -/
theorem dilationMatrix_smul_t (a : ℝ) (ha : 0 < a) (p : UpperHalfSpace) :
    (dilationMatrix a ha • p).t = a * p.t := by
  rw [smul_t_of_lower_left_eq_zero _ (dilationMatrix_lower_left a ha),
    normSq_dilationMatrix_upper_left]

/-- The dilation by `a` multiplies the complex coordinate by `a`. -/
theorem dilationMatrix_smul_z (a : ℝ) (ha : 0 < a) (p : UpperHalfSpace) :
    (dilationMatrix a ha • p).z = a * p.z := by
  rw [smul_z_of_lower_left_eq_zero _ (dilationMatrix_lower_left a ha),
    dilationMatrix_upper_left_sq, dilationMatrix_upper_right, mul_zero, add_zero]

/-- The dilation by `a` maps the closed horoball of height one onto the closed horoball of
height `a`. -/
theorem image_dilationMatrix_smul (a : ℝ) (ha : 0 < a) :
    (fun p : UpperHalfSpace => dilationMatrix a ha • p) '' {p | 1 ≤ p.t} = {p | a ≤ p.t} := by
  rw [image_smul_setOf_one_le_t _ (dilationMatrix_lower_left a ha),
    normSq_dilationMatrix_upper_left]

/-- In the coordinate of the dilation by `a`, the translation by `b` is the translation by
`b / a`. -/
theorem translation_dilationMatrix_smul (a : ℝ) (ha : 0 < a) (b : ℂ) (p : UpperHalfSpace) :
    translation b (dilationMatrix a ha • p) =
      dilationMatrix a ha • UpperHalfSpace.mk (p.z + b / a) p.t p.t_pos := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  apply UpperHalfSpace.ext
  · rw [translation_apply_z, dilationMatrix_smul_z, dilationMatrix_smul_z, mk_z]
    field_simp
  · rw [translation_apply_t, dilationMatrix_smul_t, dilationMatrix_smul_t, mk_t]

/-- Dividing two complex numbers that are linearly independent over `ℝ` by a nonzero real number
keeps them linearly independent. -/
theorem linearIndependent_pair_div {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) {a : ℝ}
    (ha : a ≠ 0) : LinearIndependent ℝ ![w₁ / a, w₂ / a] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h1 : (s / a) • w₁ + (t / a) • w₂ = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_div] at hst ⊢
    rw [← hst]
    field_simp
  obtain ⟨hs, ht⟩ := h (s / a) (t / a) h1
  exact ⟨by simpa [ha] using hs, by simpa [ha] using ht⟩

/-- A combination of two complex numbers that are linearly independent over `ℝ`, with integer
coefficients not both zero, is not zero. -/
theorem int_combination_ne_zero {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂]) {m n : ℤ}
    (hmn : m ≠ 0 ∨ n ≠ 0) : (m : ℂ) * w₁ + n * w₂ ≠ 0 := by
  intro h0
  rw [LinearIndependent.pair_iff] at h
  obtain ⟨hm, hn⟩ := h (m : ℝ) (n : ℝ) (by simpa using h0)
  rcases hmn with hm' | hn'
  · exact hm' (by exact_mod_cast hm)
  · exact hn' (by exact_mod_cast hn)

/-! ### Isometries that are translations in a Möbius coordinate -/

/-- An isometry that in the coordinate `g` is the translation by `w` is the conjugate of that
translation by the Möbius transformation `g`. -/
theorem eq_conj_translation {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {g : SpecialLinearGroup (Fin 2) ℂ} {w : ℂ}
    (h : ∀ p : UpperHalfSpace, γ (g • p) = g • UpperHalfSpace.mk (p.z + w) p.t p.t_pos) :
    γ = moebius g * translation w * (moebius g)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  exact IsometryEquiv.ext fun p => h p

/-- Conjugates of two translations commute. -/
theorem commute_conj_translation (A : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w₁ w₂ : ℂ) :
    Commute (A * translation w₁ * A⁻¹) (A * translation w₂ * A⁻¹) := by
  have h : Commute (translation w₁) (translation w₂) := by
    unfold Commute SemiconjBy
    rw [← translation_add, ← translation_add, add_comm]
  unfold Commute SemiconjBy at h ⊢
  calc A * translation w₁ * A⁻¹ * (A * translation w₂ * A⁻¹)
      = A * (translation w₁ * translation w₂) * A⁻¹ := by group
    _ = A * (translation w₂ * translation w₁) * A⁻¹ := by rw [h]
    _ = A * translation w₂ * A⁻¹ * (A * translation w₁ * A⁻¹) := by group

/-- Integer powers of a translation. -/
theorem translation_zpow (w : ℂ) (m : ℤ) : translation w ^ m = translation (m * w) := by
  have h := map_zpow translationHom (Multiplicative.ofAdd w) m
  rw [← ofAdd_zsmul] at h
  simpa [translationHom] using h.symm

/-- An isometry is the translation by `b` exactly when it sends each point `(z, t)` to
`(z + b, t)`. -/
theorem eq_translation_iff {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {b : ℂ} :
    γ = translation b ↔ ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + b) p.t p.t_pos :=
  ⟨fun h p => by rw [h]; rfl, fun h => IsometryEquiv.ext fun p => h p⟩

/-- The group generated by the translations by `w₁` and `w₂` consists of the isometries
`(z, t) ↦ (z + m w₁ + n w₂, t)` with `m`, `n` integers. -/
theorem mem_closure_pair_translation_iff {w₁ w₂ : ℂ} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    γ ∈ Subgroup.closure {translation w₁, translation w₂} ↔
      ∃ m n : ℤ, ∀ p : UpperHalfSpace,
        γ p = UpperHalfSpace.mk (p.z + (m * w₁ + n * w₂)) p.t p.t_pos := by
  rw [mem_closure_pair_translation]
  exact exists_congr fun m => exists_congr fun n => eq_translation_iff

/-- The group generated by the translation by `b` consists of the isometries
`(z, t) ↦ (z + n b, t)` with `n` an integer. -/
theorem mem_zpowers_translation_iff {b : ℂ} {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    γ ∈ Subgroup.zpowers (translation b) ↔
      ∃ n : ℤ, ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + n * b) p.t p.t_pos := by
  rw [Subgroup.mem_zpowers_iff]
  refine exists_congr fun n => ?_
  rw [translation_zpow, eq_comm]
  exact eq_translation_iff

/-- Conjugates of the translations by two complex numbers that are linearly independent over `ℝ`
generate a free abelian group of rank two: a product of powers is trivial only if both exponents
vanish. -/
theorem zpow_mul_zpow_conj_translation_eq_one {w₁ w₂ : ℂ} (h : LinearIndependent ℝ ![w₁, w₂])
    (A : UpperHalfSpace ≃ᵢ UpperHalfSpace) (m n : ℤ)
    (hmn : (A * translation w₁ * A⁻¹) ^ m * (A * translation w₂ * A⁻¹) ^ n = 1) :
    m = 0 ∧ n = 0 := by
  rw [conj_zpow, conj_zpow, translation_zpow, translation_zpow] at hmn
  have h1 : translation (m * w₁ + n * w₂) = 1 := by
    rw [translation_add]
    calc translation (m * w₁) * translation (n * w₂)
        = A⁻¹ * (A * translation (m * w₁) * A⁻¹ * (A * translation (n * w₂) * A⁻¹)) * A := by
          group
      _ = 1 := by rw [hmn]; group
  have h2 : (m : ℂ) * w₁ + n * w₂ = 0 := by
    have h3 := congrArg (fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
      (γ (UpperHalfSpace.mk 0 1 one_pos)).z) h1
    simpa using h3
  rw [LinearIndependent.pair_iff] at h
  obtain ⟨hm, hn⟩ := h (m : ℝ) (n : ℝ) (by simpa using h2)
  exact ⟨by exact_mod_cast hm, by exact_mod_cast hn⟩

/-- If a translation is, in the coordinate `g`, a translation by a nonzero vector, then `g` is
upper triangular: it fixes the point at infinity. -/
theorem lower_left_eq_zero_of_translation_smul {g : SpecialLinearGroup (Fin 2) ℂ} {b w : ℂ}
    (hw : w ≠ 0)
    (h : ∀ p : UpperHalfSpace, translation b (g • p) =
      g • UpperHalfSpace.mk (p.z + w) p.t p.t_pos) : g 1 0 = 0 :=
  lower_left_eq_zero_of_forall_smul_t_eq g hw fun p => by
    rw [← h p, translation_apply_t]

/-- If the translation by `b` is, in the upper triangular coordinate `g` with upper left entry
`a`, the translation by `w`, then `b = a² w`. -/
theorem translation_vector_eq {g : SpecialLinearGroup (Fin 2) ℂ} (hc : g 1 0 = 0) {b w : ℂ}
    (h : ∀ p : UpperHalfSpace, translation b (g • p) =
      g • UpperHalfSpace.mk (p.z + w) p.t p.t_pos) : b = g 0 0 ^ 2 * w := by
  have h1 := congrArg UpperHalfSpace.z (h (UpperHalfSpace.mk 0 1 one_pos))
  rw [translation_apply_z, smul_z_of_lower_left_eq_zero g hc,
    smul_z_of_lower_left_eq_zero g hc] at h1
  simp only [mk_z, mul_zero, zero_add] at h1
  linear_combination h1

/-- The horizontal line `s ↦ (z₀ + s w, 1)` is a continuous curve in `H³`. -/
theorem continuous_horizontalLine (z₀ w : ℂ) :
    Continuous fun s : ℝ => UpperHalfSpace.mk (z₀ + s * w) 1 one_pos :=
  Continuous.subtype_mk (by fun_prop) _

/-- An isometry that in the coordinate `g` is the translation by `w` moves the point of parameter
`s` of the horizontal line `s ↦ g (z₀ + s w, 1)` to the point of parameter `s + 1`. -/
theorem smul_horizontalLine_add_one {g : SpecialLinearGroup (Fin 2) ℂ}
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w : ℂ}
    (h : ∀ p : UpperHalfSpace, γ (g • p) = g • UpperHalfSpace.mk (p.z + w) p.t p.t_pos) (z₀ : ℂ)
    (s : ℝ) :
    g • UpperHalfSpace.mk (z₀ + ((s + 1 : ℝ) : ℂ) * w) 1 one_pos =
      γ (g • UpperHalfSpace.mk (z₀ + s * w) 1 one_pos) := by
  rw [h]
  congr 1
  apply UpperHalfSpace.ext
  · rw [mk_z, mk_z, mk_z]
    push_cast
    ring
  · rfl

/-! ### Closed curves from periodic curves -/

/-- The closed curve on the circle that a curve `f` of period one defines: the point
`e^{2πis}` is sent to `f s`. For a general `f` the parameter `s` is taken in `(-1/2, 1/2]`. -/
def circleLoop {X : Type*} (f : ℝ → X) (u : Circle) : X :=
  f (Complex.arg (u : ℂ) / (2 * Real.pi))

/-- The closed curve of a curve of period one passes through `f s` at the point `e^{2πis}`. -/
theorem circleLoop_exp {X : Type*} {f : ℝ → X} (hper : Function.Periodic f 1) (s : ℝ) :
    circleLoop f (Circle.exp (2 * Real.pi * s)) = f s := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * s)))
  unfold circleLoop
  have h2 : Complex.arg ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ) / (2 * Real.pi)
      = s + m * 1 := by
    rw [hm]
    field_simp
  rw [h2]
  exact hper.int_mul m s

/-- A map on the circle that passes through `f s` at the point `e^{2πis}`, for every `s`, is the
closed curve of `f`. -/
theorem eq_circleLoop {X : Type*} {f : ℝ → X} {c : Circle → X}
    (hc : ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) = f s) : c = circleLoop f := by
  funext u
  have hpi := Real.pi_pos
  have h := hc (Complex.arg (u : ℂ) / (2 * Real.pi))
  have e : 2 * Real.pi * (Complex.arg (u : ℂ) / (2 * Real.pi)) = Complex.arg (u : ℂ) := by
    field_simp
  rw [e, Circle.exp_arg] at h
  exact h

/-- The closed curve of a continuous curve of period one is continuous. -/
theorem continuous_circleLoop {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    (hper : Function.Periodic f 1) : Continuous (circleLoop f) := by
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap fun u => ⟨_, Circle.exp_arg u⟩
  rw [hq.continuous_iff]
  have h : circleLoop f ∘ Circle.exp = fun x : ℝ => f (x / (2 * Real.pi)) := by
    funext x
    have hpi := Real.pi_pos
    have hx : x = 2 * Real.pi * (x / (2 * Real.pi)) := by field_simp
    change circleLoop f (Circle.exp x) = _
    rw [hx, circleLoop_exp hper]
    congr 1
    field_simp
  rw [h]
  exact hf.comp (continuous_id.div_const _)

/-! ### Displacement of translations and conjugate cusps -/

/-- The displacement of a horizontal translation: the points `(z, t)` and `(z + w, t)` are at
hyperbolic distance `d` with `cosh d = 1 + |w|² / (2 t²)`. -/
theorem cosh_dist_mk_add (p : UpperHalfSpace) (w : ℂ) :
    Real.cosh (dist p (UpperHalfSpace.mk (p.z + w) p.t p.t_pos)) =
      1 + Complex.normSq w / (2 * p.t ^ 2) := by
  have e : p.z - (p.z + w) = -w := by ring
  rw [cosh_dist, mk_z, mk_t, e, Complex.normSq_neg, sub_self]
  ring

/-- A distance preserving map of `H³` that conjugates the translation by `w'` to the translation
by `w` multiplies heights by `|w| / |w'|`. -/
theorem norm_mul_t_eq_of_conj_translation {ψ : UpperHalfSpace → UpperHalfSpace}
    (hψ : ∀ p q, dist (ψ p) (ψ q) = dist p q) {w w' : ℂ}
    (h : ∀ p : UpperHalfSpace, ψ (UpperHalfSpace.mk (p.z + w') p.t p.t_pos) =
      UpperHalfSpace.mk ((ψ p).z + w) (ψ p).t (ψ p).t_pos) (p : UpperHalfSpace) :
    ‖w‖ * p.t = ‖w'‖ * (ψ p).t := by
  have e := congrArg Real.cosh (hψ p (UpperHalfSpace.mk (p.z + w') p.t p.t_pos))
  rw [h p, cosh_dist_mk_add, cosh_dist_mk_add] at e
  have hp := p.t_pos
  have hq := (ψ p).t_pos
  have e2 : Complex.normSq w * p.t ^ 2 = Complex.normSq w' * (ψ p).t ^ 2 := by
    field_simp at e
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← mul_pow, ← mul_pow] at e2
  exact (pow_left_inj₀ (mul_nonneg (norm_nonneg _) hp.le) (mul_nonneg (norm_nonneg _) hq.le)
    two_ne_zero).1 e2

/-- The elements of the group generated by two isometries that are translations in the
coordinate `g` preserve the heights of this coordinate. -/
theorem inv_smul_apply_t_of_mem_closure {g : SpecialLinearGroup (Fin 2) ℂ}
    {γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w₁ w₂ : ℂ}
    (h₁ : ∀ p : UpperHalfSpace, γ₁ (g • p) = g • UpperHalfSpace.mk (p.z + w₁) p.t p.t_pos)
    (h₂ : ∀ p : UpperHalfSpace, γ₂ (g • p) = g • UpperHalfSpace.mk (p.z + w₂) p.t p.t_pos)
    {η : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hη : η ∈ Subgroup.closure {γ₁, γ₂})
    (p : UpperHalfSpace) : (g⁻¹ • η (g • p)).t = p.t := by
  induction hη using Subgroup.closure_induction generalizing p with
  | mem x hx =>
    rcases hx with rfl | hx
    · rw [h₁, inv_smul_smul, mk_t]
    · rw [Set.mem_singleton_iff.1 hx, h₂, inv_smul_smul, mk_t]
  | one =>
    change (g⁻¹ • g • p).t = p.t
    rw [inv_smul_smul]
  | mul x y _ _ hx hy =>
    change (g⁻¹ • x (y (g • p))).t = p.t
    rw [← smul_inv_smul g (y (g • p)), hx, hy]
  | inv x _ hx =>
    have h := hx (g⁻¹ • x⁻¹ (g • p))
    rw [smul_inv_smul] at h
    change (g⁻¹ • x (x.symm (g • p))).t = _ at h
    rw [x.apply_symm_apply, inv_smul_smul] at h
    exact h.symm

/-- The elements of the group generated by two isometries that are translations in the
coordinate `g` are translations in this coordinate. -/
theorem exists_translation_of_mem_closure {g : SpecialLinearGroup (Fin 2) ℂ}
    {γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w₁ w₂ : ℂ}
    (h₁ : ∀ p : UpperHalfSpace, γ₁ (g • p) = g • UpperHalfSpace.mk (p.z + w₁) p.t p.t_pos)
    (h₂ : ∀ p : UpperHalfSpace, γ₂ (g • p) = g • UpperHalfSpace.mk (p.z + w₂) p.t p.t_pos)
    {η : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hη : η ∈ Subgroup.closure {γ₁, γ₂}) :
    ∃ b : ℂ, ∀ p : UpperHalfSpace, η (g • p) = g • UpperHalfSpace.mk (p.z + b) p.t p.t_pos := by
  induction hη using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨w₁, h₁⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨w₂, h₂⟩
  | one =>
    refine ⟨0, fun p => ?_⟩
    change g • p = _
    congr 1
    apply UpperHalfSpace.ext
    · rw [mk_z, add_zero]
    · rfl
  | mul x y _ _ hx hy =>
    obtain ⟨bx, hbx⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨b + bx, fun p => ?_⟩
    change x (y (g • p)) = _
    rw [hb, hbx]
    congr 1
    apply UpperHalfSpace.ext
    · rw [mk_z, mk_z, mk_z, add_assoc]
    · rfl
  | inv x _ hx =>
    obtain ⟨b, hb⟩ := hx
    refine ⟨-b, fun p => ?_⟩
    have h := hb (UpperHalfSpace.mk (p.z + -b) p.t p.t_pos)
    have e : UpperHalfSpace.mk ((UpperHalfSpace.mk (p.z + -b) p.t p.t_pos).z + b)
        (UpperHalfSpace.mk (p.z + -b) p.t p.t_pos).t
        (UpperHalfSpace.mk (p.z + -b) p.t p.t_pos).t_pos = p := by
      apply UpperHalfSpace.ext
      · rw [mk_z, mk_z]
        ring
      · rfl
    rw [e] at h
    rw [← h]
    exact x.symm_apply_apply _

/-- The elements of the group generated by two isometries that are the translations by `w₁` and
`w₂` in the coordinate `g` are the isometries that are the translations by the integer
combinations `m w₁ + n w₂` in this coordinate. -/
theorem mem_closure_pair_iff_of_translation {g : SpecialLinearGroup (Fin 2) ℂ}
    {γ₁ γ₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {w₁ w₂ : ℂ}
    (h₁ : ∀ p : UpperHalfSpace, γ₁ (g • p) = g • UpperHalfSpace.mk (p.z + w₁) p.t p.t_pos)
    (h₂ : ∀ p : UpperHalfSpace, γ₂ (g • p) = g • UpperHalfSpace.mk (p.z + w₂) p.t p.t_pos)
    {η : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    η ∈ Subgroup.closure {γ₁, γ₂} ↔ ∃ m n : ℤ, ∀ p : UpperHalfSpace,
      η (g • p) = g • UpperHalfSpace.mk (p.z + (m * w₁ + n * w₂)) p.t p.t_pos := by
  have e₁ := eq_conj_translation h₁
  have e₂ := eq_conj_translation h₂
  constructor
  · intro hη
    have hle : Subgroup.closure {γ₁, γ₂} ≤
        (Subgroup.closure {translation w₁, translation w₂}).comap
          (MulAut.conj (moebius g)⁻¹).toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro x (rfl | hx)
      · rw [SetLike.mem_coe, Subgroup.mem_comap]
        refine Subgroup.subset_closure (Or.inl ?_)
        rw [e₁]
        simp [mul_assoc]
      · rw [Set.mem_singleton_iff.1 hx, SetLike.mem_coe, Subgroup.mem_comap]
        refine Subgroup.subset_closure (Or.inr ?_)
        rw [e₂]
        simp [mul_assoc]
    obtain ⟨m, n, hmn⟩ := mem_closure_pair_translation.1 (Subgroup.mem_comap.1 (hle hη))
    refine ⟨m, n, fun p => ?_⟩
    have h3 : η = moebius g * translation (m * w₁ + n * w₂) * (moebius g)⁻¹ := by
      rw [← hmn]
      simp [mul_assoc]
    rw [h3]
    change moebius g (translation _ ((moebius g)⁻¹ (moebius g p))) = _
    rw [show (moebius g)⁻¹ (moebius g p) = p from (moebius g).symm_apply_apply p]
    rfl
  · rintro ⟨m, n, h⟩
    have h3 := eq_conj_translation h
    have h4 : η = γ₁ ^ m * γ₂ ^ n := by
      rw [h3, e₁, e₂, conj_zpow, conj_zpow, translation_zpow, translation_zpow, translation_add]
      group
    rw [h4]
    have m₁ : γ₁ ∈ Subgroup.closure {γ₁, γ₂} := Subgroup.subset_closure (Set.mem_insert _ _)
    have m₂ : γ₂ ∈ Subgroup.closure {γ₁, γ₂} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    exact (Subgroup.closure {γ₁, γ₂}).mul_mem ((Subgroup.closure {γ₁, γ₂}).zpow_mem m₁ m)
      ((Subgroup.closure {γ₁, γ₂}).zpow_mem m₂ n)

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- Comparison of two closed horoballs with the same image. Let the closed horoball `B` with
coordinate `g` be precisely invariant under the group, the elements that preserve it preserving
the heights of the coordinate `g`, and let the image of `B` in the quotient lie in the image of
the closed horoball `B'` with coordinate `g'`. If an element `δ` of the group maps the points of
height `t` of the coordinate `g'` to points of height `r t` of the coordinate `g`, then `r ≤ 1`:
the horoball `δ B'` is not strictly inside `B`. -/
theorem scale_le_one_of_proj_image_subset {g g' : SpecialLinearGroup (Fin 2) ℂ}
    {δ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hδ : δ ∈ S.Γ) {r : ℝ}
    (hinv : ∀ η ∈ S.Γ,
      η '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) =
          (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} ∨
        Disjoint (η '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}))
          ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}))
    (hstab : ∀ η ∈ S.Γ,
      η '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) =
          (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} →
        ∀ p : UpperHalfSpace, (g⁻¹ • η (g • p)).t = p.t)
    (hsub : S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) ⊆
      S.proj '' ((fun p : UpperHalfSpace => g' • p) '' {p | 1 ≤ p.t}))
    (hscale : ∀ q : UpperHalfSpace, (g⁻¹ • δ (g' • q)).t = r * q.t) : r ≤ 1 := by
  by_contra hr1
  rw [not_le] at hr1
  have hp : g • UpperHalfSpace.mk 0 1 one_pos ∈
      (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} :=
    ⟨UpperHalfSpace.mk 0 1 one_pos, le_refl (1 : ℝ), rfl⟩
  obtain ⟨q, ⟨q₀, hq₀, rfl⟩, hq⟩ := hsub ⟨_, hp, rfl⟩
  have hq₀' : 1 ≤ q₀.t := hq₀
  obtain ⟨η, hη, hηp⟩ := S.proj_eq_iff_exists_mem.1 hq.symm
  have hmem : (δ * η) (g • UpperHalfSpace.mk 0 1 one_pos) ∈
      (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} := by
    change δ (η (g • UpperHalfSpace.mk 0 1 one_pos)) ∈ _
    rw [hηp, ← smul_inv_smul g (δ (g' • q₀))]
    refine ⟨_, ?_, rfl⟩
    change 1 ≤ (g⁻¹ • δ (g' • q₀)).t
    rw [hscale]
    nlinarith
  have hfix : (δ * η) '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) =
      (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} := by
    rcases hinv (δ * η) (S.Γ.mul_mem hδ hη) with h | h
    · exact h
    · exact absurd hmem (Set.disjoint_left.1 h ⟨_, hp, rfl⟩)
  have h := hstab (δ * η) (S.Γ.mul_mem hδ hη) hfix (UpperHalfSpace.mk 0 1 one_pos)
  change (g⁻¹ • δ (η (g • UpperHalfSpace.mk 0 1 one_pos))).t = _ at h
  rw [hηp, hscale, mk_t] at h
  nlinarith

/-- Conjugate translations of two closed horoballs with the same image. Let the closed horoball
with coordinate `g` be precisely invariant under the group, the elements that preserve it
preserving the heights of the coordinate `g`, and let its image in the quotient lie in the image
of the closed horoball with coordinate `g'`. If two elements of the group that are conjugate in
the group are the translations by `w` and by `w'` in the coordinates `g` and `g'`, then
`|w| ≤ |w'|`. -/
theorem norm_le_norm_of_mul_eq_mul {g g' : SpecialLinearGroup (Fin 2) ℂ}
    {γ γ' δ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hδ : δ ∈ S.Γ) (hconj : γ * δ = δ * γ')
    {w w' : ℂ} (hw : w ≠ 0) (hw' : w' ≠ 0)
    (hγ : ∀ p : UpperHalfSpace, γ (g • p) = g • UpperHalfSpace.mk (p.z + w) p.t p.t_pos)
    (hγ' : ∀ p : UpperHalfSpace, γ' (g' • p) = g' • UpperHalfSpace.mk (p.z + w') p.t p.t_pos)
    (hinv : ∀ η ∈ S.Γ,
      η '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) =
          (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} ∨
        Disjoint (η '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}))
          ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}))
    (hstab : ∀ η ∈ S.Γ,
      η '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) =
          (fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t} →
        ∀ p : UpperHalfSpace, (g⁻¹ • η (g • p)).t = p.t)
    (hsub : S.proj '' ((fun p : UpperHalfSpace => g • p) '' {p | 1 ≤ p.t}) ⊆
      S.proj '' ((fun p : UpperHalfSpace => g' • p) '' {p | 1 ≤ p.t})) :
    ‖w‖ ≤ ‖w'‖ := by
  have hψ : ∀ p q : UpperHalfSpace,
      dist (g⁻¹ • δ (g' • p)) (g⁻¹ • δ (g' • q)) = dist p q := fun p q => by
    rw [dist_smul, δ.dist_eq, dist_smul]
  have hint : ∀ p : UpperHalfSpace,
      g⁻¹ • δ (g' • UpperHalfSpace.mk (p.z + w') p.t p.t_pos) =
        UpperHalfSpace.mk ((g⁻¹ • δ (g' • p)).z + w) (g⁻¹ • δ (g' • p)).t
          (g⁻¹ • δ (g' • p)).t_pos := fun p => by
    have e : δ (γ' (g' • p)) = γ (δ (g' • p)) := congrFun (congrArg DFunLike.coe hconj.symm) _
    rw [← hγ' p, e, ← smul_inv_smul g (δ (g' • p)), hγ, inv_smul_smul, inv_smul_smul]
  have hscale := norm_mul_t_eq_of_conj_translation hψ hint
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hn' : 0 < ‖w'‖ := norm_pos_iff.2 hw'
  have h := S.scale_le_one_of_proj_image_subset hδ (r := ‖w‖ / ‖w'‖) hinv hstab hsub fun q => by
    have := hscale q
    field_simp
    linarith
  exact (div_le_one hn').1 h

end CompleteStructure

/-! ### The cusp at infinity of a congruence subgroup of the Picard group -/

/-- The orbit space of `H³` by the congruence subgroup of level `2 + i` of the Picard group, with
its complete hyperbolic structure. -/
def picardModel :
    CompleteStructure (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace) where
  Γ := Picard.isomGamma
  free := Picard.eq_one_of_mem_isomGamma_of_fixed
  properlyDiscontinuous := Picard.finite_closedBall_inter
  homeomorph := Homeomorph.refl _

namespace Picard

/-- A Gaussian integer that is invertible and congruent to `1` modulo `2 + i` is `1`. -/
theorem eq_one_of_mul_eq_one_of_red5 {x y : GaussianInt} (hxy : x * y = 1) (hx : red5 x = 1) :
    x = 1 := by
  have h1 := congrArg Zsqrtd.re hxy
  have h2 := congrArg Zsqrtd.im hxy
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_one, Zsqrtd.im_one] at h1 h2
  have h3 : (x.re * x.re + x.im * x.im) * (y.re * y.re + y.im * y.im) = 1 := by
    linear_combination (x.re * y.re - x.im * y.im + 1) * h1 + (x.re * y.im + x.im * y.re) * h2
  have h4 : x.re * x.re + x.im * x.im = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h | h
    · exact h
    · nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im]
  have hre : -1 ≤ x.re ∧ x.re ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg x.im, mul_self_nonneg (x.re - 1),
      mul_self_nonneg (x.re + 1)]
  have him : -1 ≤ x.im ∧ x.im ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg x.re, mul_self_nonneg (x.im - 1),
      mul_self_nonneg (x.im + 1)]
  rw [red5_apply] at hx
  obtain ⟨a, b⟩ := x
  simp only at h4 hre him hx
  obtain ⟨ha1, ha2⟩ := hre
  obtain ⟨hb1, hb2⟩ := him
  interval_cases a <;> interval_cases b <;> simp_all <;> first | rfl | (exfalso; revert hx; decide)

/-- A translation matrix whose entry is a multiple of `2 + i` lies in the congruence subgroup. -/
theorem transl_mem_Gamma {b : GaussianInt} (hb : red5 b = 0) : transl b ∈ Gamma := by
  rw [mem_Gamma_iff]
  exact ⟨map_one _, hb, map_zero _, map_one _⟩

/-- A matrix of the congruence subgroup with vanishing lower left entry is a translation matrix,
whose entry is a multiple of `2 + i`. -/
theorem eq_transl_of_mem_Gamma {G : SpecialLinearGroup (Fin 2) GaussianInt} (hG : G ∈ Gamma)
    (hc : G 1 0 = 0) : G = transl (G 0 1) ∧ red5 (G 0 1) = 0 := by
  obtain ⟨h00, h01, -, h11⟩ := (mem_Gamma_iff G).1 hG
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by
    have := G.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [hc, mul_zero, sub_zero] at hdet
  have ha : G 0 0 = 1 := eq_one_of_mul_eq_one_of_red5 hdet h00
  have hd : G 1 1 = 1 := eq_one_of_mul_eq_one_of_red5 (by rw [mul_comm]; exact hdet) h11
  refine ⟨?_, h01⟩
  apply Subtype.ext
  funext i j
  fin_cases i <;> fin_cases j
  · exact ha
  · rfl
  · exact hc
  · exact hd

/-- The isometry of a translation matrix of the Picard group is the horizontal translation by its
entry. -/
theorem moebius_toSL_transl (b : GaussianInt) :
    moebius (toSL (transl b)) = translation (GaussianInt.toComplex b) := by
  apply IsometryEquiv.ext
  intro p
  rw [moebius_apply]
  apply UpperHalfSpace.ext
  · rw [transl_smul_z, translation_apply_z]
  · rw [transl_smul_t, translation_apply_t]

/-- A nonzero Gaussian integer that is a multiple of `2 + i` has norm at least two. -/
theorem two_le_norm_of_red5_eq_zero {c : GaussianInt} (hc : c ≠ 0) (h5 : red5 c = 0) :
    2 ≤ c.norm := by
  have hpos := GaussianInt.norm_pos.2 hc
  by_contra hlt
  have h1 : c.re * c.re + c.im * c.im = 1 := by
    have h := Zsqrtd.norm_def c
    rw [h] at hpos hlt
    linarith
  have hre : -1 ≤ c.re ∧ c.re ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg c.im, mul_self_nonneg (c.re - 1),
      mul_self_nonneg (c.re + 1)]
  have him : -1 ≤ c.im ∧ c.im ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg c.re, mul_self_nonneg (c.im - 1),
      mul_self_nonneg (c.im + 1)]
  rw [red5_apply] at h5
  obtain ⟨a, b⟩ := c
  simp only at h1 hre him h5
  obtain ⟨ha1, ha2⟩ := hre
  obtain ⟨hb1, hb2⟩ := him
  interval_cases a <;> interval_cases b <;> simp_all <;> (revert h5; decide)

/-- A matrix of the congruence subgroup of level `2 + i` of the Picard group that does not fix the
point at infinity moves the closed horoball of height one off itself. -/
theorem disjoint_image_of_lower_left_ne_zero {G : SpecialLinearGroup (Fin 2) GaussianInt}
    (hG : G ∈ Gamma) (hc : G 1 0 ≠ 0) :
    Disjoint ((fun p : UpperHalfSpace => toSL G • p) '' {p | 1 ≤ p.t}) {p | 1 ≤ p.t} := by
  have hc' : toSL G 1 0 ≠ 0 := by
    rw [toSL_apply]
    exact fun h => hc (GaussianInt.toComplex_eq_zero.1 h)
  have hN : 2 ≤ Complex.normSq (toSL G 1 0) := by
    rw [toSL_apply, ← GaussianInt.intCast_real_norm]
    have h := two_le_norm_of_red5_eq_zero hc ((mem_Gamma_iff G).1 hG).2.2.1
    exact_mod_cast h
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hq
  have h := smul_t_le_of_lower_left_ne_zero (toSL G) hc' p hp
  have hq' : 1 ≤ (toSL G • p).t := hq
  have h1 : 1 / Complex.normSq (toSL G 1 0) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num) hN
  linarith

end Picard

/-- Each element of the congruence subgroup of level `2 + i` of the Picard group maps the closed
horoball of height one about the point at infinity onto itself or off itself. -/
theorem picard_image_eq_or_disjoint {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ Picard.isomGamma) :
    γ '' {p : UpperHalfSpace | 1 ≤ p.t} = {p | 1 ≤ p.t} ∨
      Disjoint (γ '' {p : UpperHalfSpace | 1 ≤ p.t}) {p | 1 ≤ p.t} := by
  obtain ⟨G, hG, rfl⟩ := hγ
  by_cases hc : G 1 0 = 0
  · left
    obtain ⟨hGt, -⟩ := Picard.eq_transl_of_mem_Gamma hG hc
    rw [MonoidHom.comp_apply, hGt, Picard.moebius_toSL_transl]
    exact image_setOf_le_t_of_forall_t_eq _ (fun p => translation_apply_t _ p) 1
  · right
    exact Picard.disjoint_image_of_lower_left_ne_zero hG hc

/-- The elements of the congruence subgroup of level `2 + i` of the Picard group that preserve
the closed horoball of height one about the point at infinity are the translations by the
multiples of `2 + i`: they form the group generated by the translations by `2 + i` and by
`-1 + 2 i`. -/
theorem picard_mem_and_image_eq_iff (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    γ ∈ Picard.isomGamma ∧ γ '' {p : UpperHalfSpace | 1 ≤ p.t} = {p | 1 ≤ p.t} ↔
      γ ∈ Subgroup.closure {translation (2 + Complex.I), translation (-1 + 2 * Complex.I)} := by
  have h21 : Picard.red5 ⟨2, 1⟩ = 0 := by
    rw [Picard.red5_apply]
    decide
  constructor
  · rintro ⟨⟨G, hG, rfl⟩, himg⟩
    by_cases hc : G 1 0 = 0
    · obtain ⟨hGt, hb⟩ := Picard.eq_transl_of_mem_Gamma hG hc
      obtain ⟨w, hw⟩ := Picard.exists_eq_mul_of_red5_eq_zero hb
      rw [MonoidHom.comp_apply, hGt, Picard.moebius_toSL_transl, hw]
      refine mem_closure_pair_translation.2 ⟨w.re, w.im, ?_⟩
      congr 1
      rw [map_mul, GaussianInt.toComplex_def, GaussianInt.toComplex_def]
      push_cast
      linear_combination (w.im : ℂ) * Complex.I_mul_I
    · exfalso
      have hd := Picard.disjoint_image_of_lower_left_ne_zero hG hc
      have hmem : UpperHalfSpace.mk 0 2 two_pos ∈ {p : UpperHalfSpace | 1 ≤ p.t} := by
        change (1 : ℝ) ≤ 2
        norm_num
      have hmem' := hmem
      rw [← himg] at hmem'
      exact Set.disjoint_left.1 hd hmem' hmem
  · intro hγ
    obtain ⟨m, n, rfl⟩ := mem_closure_pair_translation.1 hγ
    refine ⟨⟨Picard.transl (⟨2, 1⟩ * ⟨m, n⟩), Picard.transl_mem_Gamma (by
      rw [map_mul, h21, zero_mul]), ?_⟩,
      image_setOf_le_t_of_forall_t_eq _ (fun p => translation_apply_t _ p) 1⟩
    rw [MonoidHom.comp_apply, Picard.moebius_toSL_transl]
    congr 1
    rw [map_mul, GaussianInt.toComplex_def, GaussianInt.toComplex_def]
    push_cast
    linear_combination (n : ℂ) * Complex.I_mul_I

/-- The complex numbers `2 + i` and `-1 + 2 i` are linearly independent over the real numbers. -/
theorem linearIndependent_two_add_I :
    LinearIndependent ℝ ![(2 : ℂ) + Complex.I, -1 + 2 * Complex.I] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg Complex.re hst
  have h2 := congrArg Complex.im hst
  simp at h1 h2
  constructor <;> nlinarith

end Hyperbolic
