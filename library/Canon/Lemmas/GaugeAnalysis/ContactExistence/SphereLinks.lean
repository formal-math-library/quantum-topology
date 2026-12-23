/-
Contact forms of the three-sphere that are positive along a given link.
-/
import Canon.Lemmas.GaugeAnalysis.ContactExistence.Perturbation
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold3.SphereBook

/-!
# Contact forms positive along a link

Every link of the three-sphere is carried by a diffeomorphism to one that winds positively about
the circle `y₀ = y₁ = 0`, and along such a link the form
`a (y₀ dy₁ - y₁ dy₀) + c (y₂ dy₃ - y₃ dy₂)` is positive for large `a`.  With `c = ±1` it is a
contact form of either orientation.

## Main results

* `GaugeAnalysis.ContactExistence.exists_isContactForm_link`: for either orientation there is a
  contact form that is positive along a given link.
-/

open Set Filter Module Manifold3.ContactSanity
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis.ContactExistence

/-- The form `a (y₀ dy₁ - y₁ dy₀) + c (y₂ dy₃ - y₃ dy₂)` of four-space, which is linear in `y`. -/
def planesForm (a c : ℝ) : E4 →L[ℝ] E4 [⋀^Fin 1]→L[ℝ] ℝ :=
  a • ((EuclideanSpace.proj (0 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 1) -
      (EuclideanSpace.proj (1 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 0)) +
    c • ((EuclideanSpace.proj (2 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 3) -
      (EuclideanSpace.proj (3 : Fin 4) : E4 →L[ℝ] ℝ).smulRight (dy 2))

/-- The restriction of `planesForm a c` to the three-sphere. -/
def weightedForm (a c : ℝ) : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (planesForm a c)

/-- The value of the weighted form. -/
theorem weightedForm_apply (a c : ℝ) (x : S3) (w : Fin 1 → TangentSpace (𝓡 3) x) :
    weightedForm a c x w = a * ((x : E4) 0 * img x (w 0) 1 - (x : E4) 1 * img x (w 0) 0) +
      c * ((x : E4) 2 * img x (w 0) 3 - (x : E4) 3 * img x (w 0) 2) :=
  rfl

/-- The exterior derivative of the weighted form. -/
theorem extDeriv_weightedForm (a c : ℝ) (x : S3) (u v : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) (weightedForm a c) x ![u, v] =
      2 * a * (img x u 0 * img x v 1 - img x u 1 * img x v 0) +
        2 * c * (img x u 2 * img x v 3 - img x u 3 * img x v 2) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have h : ∀ p q : E4, _root_.extDeriv (⇑(planesForm a c)) (x : E4) ![p, q] =
      2 * a * (p 0 * q 1 - p 1 * q 0) + 2 * c * (p 2 * q 3 - p 3 * q 2) := by
    intro p q
    rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ,
      (planesForm a c).hasFDerivAt.fderiv]
    simp [planesForm, dy]
    ring
  have hs : Manifold.IsSmoothForm 𝓘(ℝ, E4) (M := E4) (planesForm a c) :=
    (Manifold.isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 (planesForm a c).contDiff
  rw [weightedForm, Manifold.extDeriv_pullback hs contMDiff_coe_sphere, Manifold.pullback_apply,
    Manifold.extDeriv_self (E := E4) (V := ℝ) (k := 1) (planesForm a c)]
  refine Eq.trans (congrArg (_root_.extDeriv (⇑(planesForm a c)) (x : E4)) ?_)
    (h (img x u) (img x v))
  funext i
  fin_cases i <;> rfl

/-- The contact volume of the weighted form is `2 a c` times the volume form of the sphere. -/
theorem contactVolume_weightedForm (a c : ℝ) (x : S3)
    (b : Basis (Fin (finrank ℝ Space3)) ℝ (TangentSpace (𝓡 3) x)) :
    contactVolume (weightedForm a c) x (frame b) =
      2 * a * c * frameDet x (img x (frame b 0)) (img x (frame b 1)) (img x (frame b 2)) := by
  have hv : frame b = ![frame b 0, frame b 1, frame b 2] := by funext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]
  rw [contactVolume, Manifold.wedgeOne_apply_two]
  simp only [ContinuousLinearMap.mul_apply']
  rw [extDeriv_weightedForm, extDeriv_weightedForm, extDeriv_weightedForm, weightedForm_apply,
    weightedForm_apply, weightedForm_apply, frameDet, Manifold3.det_basisFun_fin_four]
  simp only [Matrix.cons_val]
  ring

/-- The weighted form is smooth. -/
theorem isSmoothForm_weightedForm (a c : ℝ) :
    Manifold.IsSmoothForm (𝓡 3) (weightedForm a c) :=
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  ((Manifold.isSmoothForm_self_iff (V := ℝ) (k := 1) _).2 (planesForm a c).contDiff).pullback
    contMDiff_coe_sphere

/-- With positive weights the weighted form is contact for the standard orientation. -/
theorem isContactForm_weightedForm {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Manifold3.IsContactForm (Manifold.sphereOrientation 3) (weightedForm a c) := by
  refine isContactForm_iff.2 ⟨isSmoothForm_weightedForm a c, fun x b hb => ?_⟩
  rw [contactVolume_weightedForm]
  exact mul_pos (by positivity) (frameDet_pos hb)

/-- With weights of opposite signs the weighted form is contact for the opposite orientation. -/
theorem isContactForm_weightedForm_neg {a c : ℝ} (ha : 0 < a) (hc : c < 0) :
    Manifold3.IsContactForm (-Manifold.sphereOrientation 3) (weightedForm a c) := by
  refine isContactForm_iff.2 ⟨isSmoothForm_weightedForm a c, fun x b hb => ?_⟩
  obtain ⟨b₀, h₀⟩ := exists_positive_basis (Manifold.sphereOrientation 3) x
  have hd : b₀.det b < 0 := by
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (b₀.isUnit_det b).ne_zero
    have e := ((Basis.orientation_eq_iff_det_pos b₀ b).2 h).symm.trans h₀
    exact Module.Ray.ne_neg_self _ (e.symm.trans hb)
  rw [apply_frame_eq _ b b₀, contactVolume_weightedForm]
  exact mul_pos_of_neg_of_neg hd
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hc) (frameDet_pos h₀))

/-- A link of the three-sphere is carried by a diffeomorphism to one that winds positively about
the circle `y₀ = y₁ = 0`. -/
theorem exists_diffeomorph_braided {n : ℕ} (K : Knot.Link (𝓡 3) S3 n) :
    ∃ D : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, ∀ i t,
      0 < (D (K i t) : E4) 0 * deriv (fun s => (D (K i s) : E4)) t 1 -
        (D (K i t) : E4) 1 * deriv (fun s => (D (K i s) : E4)) t 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun i (t : ℝ) => (K i t : E4))
    (fun i => (Knot.Link.contDiff_coe_sphere K i).of_le (by simp)) (by simp)
    (x := (Knot.spherePole : E4)) (by simp) one_pos
  have hpN' : p ≠ -(Knot.spherePole : E4) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ (Knot.spherePole : E4), norm_smul] at hpN
    simp at hpN
  obtain ⟨R, -, hR1, -, -, -⟩ := InnerProductGeometry.exists_rotation_path
    (N := (Knot.spherePole : E4)) (p := p) (by simp) hp1 hpN'
  have hmiss : ∀ i t, K.rotate (R 1) i t ≠ Knot.spherePole := fun i t h => by
    refine hp i ⟨t, (R 1).injective ?_⟩
    rw [hR1, ← h]
    exact (Knot.Link.coe_rotate_apply K (R 1) i t).symm
  obtain ⟨L, hL, -⟩ := Knot.Link.exists_toSphere_eq (K.rotate (R 1)) hmiss
  obtain ⟨L', hiso, hang⟩ := Knot.Link.exists_isotopic_braided L
  obtain ⟨ψ, -, -, hψ⟩ := Knot.Link.IsotopicB.exists_diffeomorph_family_sphere
    (Knot.Link.IsotopicB.toSphere hiso)
  let D₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
    { toEquiv := Manifold.sphereEquiv (R 1)
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv (R 1)).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv (R 1).symm).of_le le_top }
  refine ⟨D₀.trans (ψ 1), fun i t => ?_⟩
  have hD : ∀ s, (D₀.trans (ψ 1)) (K i s) = Knot.stereoInv (L' i s) := fun s => by
    have h := hψ i s
    rw [hL] at h
    exact h
  simp only [hD]
  set f : ℝ → ℝ := fun s => 2 / (‖L' i s‖ ^ 2 + 1) with hfdef
  have hL' : Differentiable ℝ (L' i) :=
    (contMDiff_iff_contDiff.1 (L'.contMDiff i)).differentiable (by simp)
  have hcoe : Differentiable ℝ (fun s => (Knot.stereoInv (L' i s) : E4)) :=
    (Knot.Link.contDiff_coe_sphere L'.toSphere i).differentiable (by simp)
  have hf : DifferentiableAt ℝ f t :=
    ((differentiableAt_const 2).div ((((hL' t).norm_sq ℝ)).add_const 1)
      (by positivity))
  have hk : ∀ k : Fin 4, ∀ j : Fin 3, (fun s => (Knot.stereoInv (L' i s) : E4) k) =
        (fun s => f s * L' i s j) →
      deriv (fun s => (Knot.stereoInv (L' i s) : E4)) t k =
        deriv f t * L' i t j + f t * deriv (L' i) t j := by
    intro k j h
    have h1 := (Knot.hasDerivAt_euclidean_iff.1 (hcoe t).hasDerivAt) k
    have h2 := hf.hasDerivAt.mul (Knot.hasDerivAt_euclidean_iff.1 (hL' t).hasDerivAt j)
    exact h1.unique (h ▸ h2)
  have h0 : ∀ s, (Knot.stereoInv (L' i s) : E4) 0 = f s * L' i s 0 := fun s => by
    rw [Knot.stereoInv_apply]
    simp [f]
    ring
  have h1 : ∀ s, (Knot.stereoInv (L' i s) : E4) 1 = f s * L' i s 1 := fun s => by
    rw [Knot.stereoInv_apply]
    simp [f]
    ring
  rw [hk 0 0 (funext h0), hk 1 1 (funext h1), h0 t, h1 t]
  refine lt_of_lt_of_eq (mul_pos (pow_pos (show 0 < f t by positivity) 2) (hang i t)) ?_
  ring

/-- On a closed curve that winds positively about one coordinate plane, the winding about the
other is at most a multiple of that winding. -/
theorem exists_bound_turning {y : ℝ → E4} (hy : ContDiff ℝ 1 y)
    (hper : Function.Periodic y (2 * Real.pi))
    (hP : ∀ t, 0 < y t 0 * deriv y t 1 - y t 1 * deriv y t 0) :
    ∃ C, ∀ t, |y t 2 * deriv y t 3 - y t 3 * deriv y t 2| ≤
      C * (y t 0 * deriv y t 1 - y t 1 * deriv y t 0) := by
  have hperd : Function.Periodic (deriv y) (2 * Real.pi) := fun s => by
    rw [← deriv_comp_add_const, (funext hper : (fun t => y (t + 2 * Real.pi)) = y)]
  have hc := hy.continuous
  have hc' := hy.continuous_deriv le_rfl
  set g : ℝ → ℝ := fun t => (y t 2 * deriv y t 3 - y t 3 * deriv y t 2) /
    (y t 0 * deriv y t 1 - y t 1 * deriv y t 0) with hg
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (f := g) (Continuous.div (by fun_prop) (by fun_prop) fun t => (hP t).ne').continuousOn
  have hpg : Function.Periodic g (2 * Real.pi) := fun t => by simp only [hg, hper t, hperd t]
  refine ⟨C, fun t => ?_⟩
  obtain ⟨s, hs, hst⟩ := hpg.exists_mem_Ico₀ Real.two_pi_pos t
  have h := hC s (Ico_subset_Icc_self hs)
  rw [← hst, Real.norm_eq_abs, hg, abs_div, abs_of_pos (hP t), div_le_iff₀ (hP t)] at h
  exact h

/-- For either orientation of the three-sphere and every link there is a contact form that is
positive along the link. -/
theorem exists_isContactForm_link {n : ℕ} (K : Knot.Link (𝓡 3) S3 n)
    (o : Manifold.Orientation (𝓡 3) S3) :
    ∃ α, Manifold3.IsContactForm o α ∧
      ∀ i t, 0 < α (K i t) fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : ConnectedSpace S3 := Subtype.connectedSpace
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  obtain ⟨D, hD⟩ := exists_diffeomorph_braided K
  let y : Fin n → ℝ → E4 := fun i s => (D (K i s) : E4)
  have hy : ∀ i, ContDiff ℝ ∞ (y i) := fun i => contMDiff_iff_contDiff.1
    (contMDiff_coe_sphere.comp (D.contMDiff.comp (K.contMDiff i)))
  have hper : ∀ i, Function.Periodic (y i) (2 * Real.pi) := fun i s => by
    simp only [y, K.periodic i s]
  let P : Fin n → ℝ → ℝ := fun i t => y i t 0 * deriv (y i) t 1 - y i t 1 * deriv (y i) t 0
  let Q : Fin n → ℝ → ℝ := fun i t => y i t 2 * deriv (y i) t 3 - y i t 3 * deriv (y i) t 2
  have hbdd : ∀ i, ∃ C, ∀ t, |Q i t| ≤ C * P i t := fun i =>
    exists_bound_turning ((hy i).of_le (by simp)) (hper i) (hD i)
  choose C hC using hbdd
  obtain ⟨a, ha, haC⟩ : ∃ a : ℝ, 0 < a ∧ ∀ i, C i < a :=
    ⟨∑ j, |C j| + 1, by positivity, fun i => ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i))).trans_lt
        (lt_add_one _)⟩
  -- the value along the link
  have hval : ∀ c : ℝ, |c| = 1 → ∀ i t,
      0 < Manifold.pullback (𝓡 3) (𝓡 3) D (weightedForm a c) (K i t)
        (fun _ => mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)) := by
    intro c hc i t
    rw [Manifold.pullback_apply, weightedForm_apply]
    have himg : img (D (K i t)) (mfderiv (𝓡 3) (𝓡 3) D (K i t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ))) = deriv (y i) t := by
      have hK := (K.contMDiff i t).mdifferentiableAt (by simp)
      have hDm := (D.contMDiff (K i t)).mdifferentiableAt (by simp)
      have h1 := mfderiv_comp_apply t hDm hK (1 : ℝ)
      have h2 := mfderiv_comp_apply t
        ((contMDiff_coe_sphere (D (K i t))).mdifferentiableAt one_ne_zero) (hDm.comp t hK) (1 : ℝ)
      rw [h1, mfderiv_eq_fderiv] at h2
      exact h2.symm
    rw [himg]
    have hQ : -|Q i t| ≤ c * Q i t := by
      have := neg_abs_le (c * Q i t)
      rwa [abs_mul, hc, one_mul] at this
    have hlt : C i * P i t < a * P i t := mul_lt_mul_of_pos_right (haC i) (hD i t)
    change 0 < a * P i t + c * Q i t
    linarith [hC i t]
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg o (Manifold.sphereOrientation 3)
    (by simp : (1 : WithTop ℕ∞) ≤ ∞) isPreconnected_univ
    (fun x _ => D.isLocalDiffeomorph x) with h | h
  · exact ⟨_, isContactForm_pullback (isContactForm_weightedForm ha one_pos) D.contMDiff
      fun x => h x trivial, hval 1 abs_one⟩
  · exact ⟨_, isContactForm_pullback (isContactForm_weightedForm_neg ha neg_one_lt_zero) D.contMDiff
      fun x => h x trivial, hval (-1) (by simp)⟩

end GaugeAnalysis.ContactExistence
