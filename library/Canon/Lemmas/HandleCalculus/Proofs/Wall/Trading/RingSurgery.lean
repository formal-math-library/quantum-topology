/-
The surgery on a circle of minima.
-/
import Canon.Lemmas.Bordism.GluckCriterion.TwoTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleExtension
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Interior

/-!
# Surgery on a circle of minima

A function which near a circle depends only on the distance from it and has its minimum there is
read on the surgered manifold, where the circle has become a two-sphere of minima, and is tilted
along the sphere: it gets one point of index zero and one of index two, and keeps its other
critical points with their indices.

## Main results

* `HandleCalculus.Wall.exists_surgeryFunction`.
-/

open Set Filter Function Metric Topology Canon
open Manifold.CircleSurgery (circleVector retraction_smul retraction_coe toSphere toPlane
  toSphere_toPlane coe_toSphere)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Two-dimensional Euclidean space. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The function in the tube as one of the squared distance `s`. -/
private def tubeProfile (b C A s : ℝ) : ℝ := b + C * (s / (1 + A * s))

/-- The tilted function on the tube about the sphere. -/
private def sphereHeight (b C A : ℝ) (p : SphereModel) : ℝ :=
  tubeProfile b C A (‖p.2‖ ^ 2) +
    Real.smoothTransition (2 - ‖p.2‖ ^ 2) * ((p.1 : EuclideanSpace ℝ (Fin 3)) 2 - 1)

variable {b C A : ℝ}

/-- Along a ray the profile increases. -/
private theorem exists_deriv_tubeProfile (hC : 0 < C) (hA : 0 < A) {s : ℝ} (hs : 0 < s) :
    ∃ d, 0 < d ∧ HasDerivAt (fun t => tubeProfile b C A (t ^ 2 * s)) d 1 := by
  have hd : 1 + A * ((1 : ℝ) ^ 2 * s) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * s) (2 * s) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).fun_pow 2).mul_const s
  refine ⟨_, ?_, ((h1.fun_div ((h1.const_mul A).const_add 1) hd).const_mul C).const_add b⟩
  simp only [one_pow, one_mul]
  have : 0 < 1 + A * s := by positivity
  refine mul_pos hC (div_pos ?_ (by positivity))
  nlinarith

/-- A function with nonzero derivative along a curve is not critical there. -/
private theorem not_isCriticalPoint_of_curve {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℝ} {γ : ℝ → M} {t d : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (hd : HasDerivAt (fun s => f (γ s)) d t)
    (hne : d ≠ 0) : ¬ IsCriticalPoint I f (γ t) := fun hc => by
  have hf0 : HasMFDerivAt I 𝓘(ℝ, ℝ) f (γ t) 0 := hc.2 ▸ hc.1.hasMFDerivAt
  have h0 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => f (γ s)) t 0 :=
    (hf0.comp t hγ.hasMFDerivAt).congr_mfderiv (by simp)
  have h1 : HasFDerivAt (fun s => f (γ s)) (0 : ℝ →L[ℝ] ℝ) t := h0.hasFDerivAt
  have h2 := h1.hasDerivAt.unique hd
  simp at h2
  exact hne h2.symm

/-- The tilted function has no critical point off the sphere. -/
private theorem not_isCriticalPoint_sphereHeight (hC : 0 < C) (hA : 0 < A) {p : SphereModel}
    (hp : p.2 ≠ 0) :
    ¬ IsCriticalPoint ((𝓡 2).prod (𝓡 2)) (sphereHeight b C A) p := by
  set s := ‖p.2‖ ^ 2
  have hs : 0 < s := by positivity
  obtain ⟨d, hd, hP⟩ := exists_deriv_tubeProfile (b := b) hC hA hs
  have hst := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 - (1 : ℝ) ^ 2 * s)).hasDerivAt
  have hX := hst.comp (1 : ℝ)
    ((((hasDerivAt_id (1 : ℝ)).fun_pow 2).mul_const s).const_sub 2)
  have hD := hP.add (hX.mul_const ((p.1 : EuclideanSpace ℝ (Fin 3)) 2 - 1))
  have hu : (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 1 :=
    (le_abs_self _).trans ((PiLp.norm_apply_le _ 2).trans_eq (norm_eq_of_mem_sphere p.1))
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 2))
      (fun t : ℝ => ((p.1, t • p.2) : SphereModel)) 1 :=
    mdifferentiableAt_const.prodMk
      (differentiableAt_id.smul_const p.2).mdifferentiableAt
  have := not_isCriticalPoint_of_curve (f := sphereHeight b C A) hγ
    (hD.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [sphereHeight, norm_smul, mul_pow, s])) (ne_of_gt (add_pos_of_pos_of_nonneg hd
      (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        Real.smoothTransition.monotone.deriv_nonneg (by simp; positivity)) (by linarith))))
  simpa using this

/-- On the sphere only the poles are critical. -/
private theorem eq_pole_of_isCriticalPoint {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu : IsCriticalPoint ((𝓡 2).prod (𝓡 2)) (sphereHeight b C A) (u, 0)) :
    u = toSphere 0 ∨ u = -toSphere 0 := by
  by_cases hs : (u : EuclideanSpace ℝ (Fin 3)) 2 = -1
  · refine .inr (Subtype.ext ?_)
    have h1 := norm_eq_of_mem_sphere u
    have h2 := EuclideanSpace.real_norm_sq_eq (u : EuclideanSpace ℝ (Fin 3))
    rw [h1, Fin.sum_univ_three, hs] at h2
    rw [coe_neg_sphere, coe_toSphere]
    ext i
    fin_cases i <;> simp [hs] <;>
      nlinarith [sq_nonneg ((u : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((u : EuclideanSpace ℝ (Fin 3)) 1)]
  obtain ⟨q, rfl⟩ : ∃ q, toSphere q = u := ⟨_, toSphere_toPlane hs⟩
  by_cases hq : q = 0
  · exact .inl (by rw [hq])
  exfalso
  set s := ‖q‖ ^ 2
  have hs0 : 0 < s := by positivity
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * s) (2 * s) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).fun_pow 2).mul_const s
  have hD := (((hasDerivAt_const (1 : ℝ) (2 : ℝ)).fun_div (h1.const_add 1)
    (by positivity)).add_const (b - 2))
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡 2))
      (fun t : ℝ => ((toSphere (t • q), 0) : SphereModel)) 1 :=
    (((Manifold.CircleSurgery.contMDiff_toSphere _).mdifferentiableAt (by simp)).comp (1 : ℝ)
      (differentiableAt_id.smul_const q).mdifferentiableAt).prodMk mdifferentiableAt_const
  refine not_isCriticalPoint_of_curve (f := sphereHeight b C A) hγ
    (hD.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)) ?_ (by simpa using hu)
  · have h3 := Manifold.CircleSurgery.toSphere_third (t • q)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h3
    simp only [sphereHeight, tubeProfile, s, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Real.smoothTransition.one_of_one_le one_le_two, sub_zero,
      zero_div, mul_zero, add_zero, one_mul]
    linarith
  · simp only [one_pow, one_mul]
    refine ne_of_lt (div_neg_of_neg_of_pos ?_ (by positivity))
    linarith

/-- A function which in a parametrisation at the origin is a normal form has that index. -/
private theorem hasMorseIndex_of_parametrisation {N : Type*} [TopologicalSpace N]
    [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N] {g : N → ℝ} {G : E4 → N} {i : ℕ} (hi : i ≤ 4)
    (hG : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G 0)
    (hg : ∀ᶠ x in 𝓝 (0 : E4), g (G x) = g (G 0) + ∑ l, morseSign i l * x l ^ 2) :
    HasMorseIndex 4 g (G 0) i := by
  obtain ⟨Φ, h0, hΦ⟩ := hG
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.eventually_nhds_iff.1 hg
  set V := Φ.toPartialEquiv '' (Φ.source ∩ O)
  have hV : IsOpen V := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter hOo) inter_subset_left
  have hat : Φ.symm.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas (𝓡 4) ∞ N :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ Φ.contMDiffOn_invFun
      Φ.contMDiffOn_toFun
  refine ⟨hi, Φ.symm.toOpenPartialHomeomorph.restr V, restr_mem_maximalAtlas' hat hV, ?_, ?_,
    fun x hx => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hV, hΦ h0]
    exact ⟨Φ.map_source h0, ⟨0, ⟨h0, h0O⟩, rfl⟩⟩
  · rw [OpenPartialHomeomorph.restr_apply, hΦ h0]
    exact Φ.left_inv h0
  · rw [OpenPartialHomeomorph.restr_source' _ _ hV] at hx
    obtain ⟨w, ⟨hw, hwO⟩, rfl⟩ := hx.2
    rw [OpenPartialHomeomorph.restr_apply]
    have : Φ.symm.toOpenPartialHomeomorph (Φ.toPartialEquiv w) = w := Φ.left_inv hw
    rw [this]
    exact (congrArg g (hΦ hw)).symm.trans (hO w hwO)

/-- A function which pulls back along a local diffeomorphism to another has its index there. -/
private theorem hasMorseIndex_of_comp {M N : Type*} [TopologicalSpace M] [ChartedSpace E4 M]
    [TopologicalSpace N] [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N]
    {F : M → ℝ} {g : N → ℝ} {h : M → N} {z : M} {i : ℕ}
    (hh : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ h z) (heq : g ∘ h =ᶠ[𝓝 z] F)
    (hF : HasMorseIndex 4 F z i) : HasMorseIndex 4 g (h z) i := by
  obtain ⟨hi, χ, hat, hz, hz0, hval⟩ := hF
  have h0 : (0 : E4) ∈ χ.target := hz0 ▸ χ.map_source hz
  have hsymm : χ.symm 0 = z := by rw [← hz0, χ.left_inv hz]
  have hG : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (h ∘ χ.symm) 0 :=
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hat h0)
      (by rw [hsymm]; exact hh)
  have key := hasMorseIndex_of_parametrisation (g := g) hi hG ?_
  · rwa [comp_apply, hsymm] at key
  have hc : ContinuousAt χ.symm 0 := χ.continuousAt_symm h0
  filter_upwards [hc.eventually (hsymm.symm ▸ heq), χ.open_target.mem_nhds h0] with x hx hxt
  have hz' : g (h z) = F z := heq.self_of_nhds
  rw [comp_apply, comp_apply, hsymm, hz']
  rw [show g (h (χ.symm x)) = F (χ.symm x) from hx, hval _ (χ.map_target hxt), χ.right_inv hxt]

/-- The identification of two planes with four-space. -/
private def planesEquiv : (E2 × E2) ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1 0, q.1 1, q.2 0, q.2 1]
      invFun := fun x => (!₂[x 0, x 1], !₂[x 2, x 3])
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp
      left_inv := fun q => by
        refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

/-- The poles have indices two and zero. -/
private theorem hasMorseIndex_pole {N : Type*} [TopologicalSpace N] [ChartedSpace E4 N]
    [IsManifold (𝓡 4) ∞ N] {g : N → ℝ} {S : SphereModel → N}
    (hS : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ S)
    (hgS : ∀ p, g (S p) = sphereHeight b C A p) (hC : 0 < C) (hA : 0 < A) :
    HasMorseIndex 4 g (S (toSphere 0, 0)) 2 ∧ HasMorseIndex 4 g (S (-toSphere 0, 0)) 0 := by
  set r₁ : ℝ := √2
  set r₂ : ℝ := √(C / A)
  set m : E2 ≃L[ℝ] E2 :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (√A) (Real.sqrt_ne_zero'.2 hA))
  set L : E2 × E2 → E4 := fun q => planesEquiv (squash r₁ q.1, squash r₂ (m q.2)) with hL
  have hr₂ : 0 < r₂ := Real.sqrt_pos.2 (div_pos hC hA)
  have hLd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ L := fun q => by
    refine IsLocalDiffeomorphAt.comp (g := planesEquiv)
      (f := Prod.map (squash r₁) (squash r₂ ∘ m)) _ _
      ((isLocalDiffeomorph_squash (Real.sqrt_pos.2 two_pos) q.1).prodMap
        (IsLocalDiffeomorphAt.comp _ _ (m.toDiffeomorph.isLocalDiffeomorph q.2)
          (isLocalDiffeomorph_squash hr₂ _))) ?_
    have h : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ planesEquiv := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact planesEquiv.toDiffeomorph.isLocalDiffeomorph
    exact h _
  set Li := (hLd 0).localInverse with hLi
  have hL0 : L 0 = 0 := by simp [hL, squash_zero]
  have hmem : (0 : E4) ∈ Li.source := hL0 ▸ (hLd 0).localInverse_mem_source
  have hLi0 : Li 0 = 0 := by
    conv_lhs => rw [← hL0]
    exact (hLd 0).localInverse_left_inv (hLd 0).localInverse_mem_target
  have hLid : IsLocalDiffeomorphAt (𝓡 4) ((𝓡 2).prod (𝓡 2)) ∞ Li 0 :=
    hL0 ▸ (hLd 0).localInverse_isLocalDiffeomorphAt
  have hnear : ∀ᶠ x in 𝓝 (0 : E4), L (Li x) = x ∧ ‖(Li x).2‖ ^ 2 ≤ 1 := by
    have h1 : ContinuousAt (fun x => ‖(Li x).2‖ ^ 2) 0 :=
      (hLid.contMDiffAt.continuousAt.snd.norm.pow 2)
    have h2 : ‖(Li 0).2‖ ^ 2 < 1 := by simp [hLi0]
    filter_upwards [Li.open_source.mem_nhds hmem, h1.eventually_lt_const h2] with x hx hx'
    exact ⟨(hLd 0).localInverse_right_inv hx, hx'.le⟩
  have hform : ∀ q : E2 × E2, L q 0 ^ 2 + L q 1 ^ 2 = 2 * ‖q.1‖ ^ 2 / (1 + ‖q.1‖ ^ 2) ∧
      L q 2 ^ 2 + L q 3 ^ 2 = C * (‖q.2‖ ^ 2 / (1 + A * ‖q.2‖ ^ 2)) := fun q => by
    have hm : ‖m q.2‖ ^ 2 = A * ‖q.2‖ ^ 2 := by
      show ‖√A • q.2‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hA.le]
    have e1 := Manifold.CircleSurgery.norm_sq_fin_two (squash r₁ q.1)
    have e2 := Manifold.CircleSurgery.norm_sq_fin_two (squash r₂ (m q.2))
    rw [norm_squash (Real.sqrt_pos.2 two_pos), mul_pow, div_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (by positivity)] at e1
    rw [norm_squash hr₂, mul_pow, div_pow, Real.sq_sqrt (div_pos hC hA).le,
      Real.sq_sqrt (by positivity), hm] at e2
    simp only [hL, planesEquiv, LinearEquiv.coe_toContinuousLinearEquiv']
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨?_, ?_⟩
    · rw [← e1]; ring
    · rw [← e2]; field_simp
  have hthird : ∀ w : E2, ((toSphere w : EuclideanSpace ℝ (Fin 3)) 2) =
      1 - 2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := fun w => by
    have h := Manifold.CircleSurgery.toSphere_third w
    have : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
    field_simp at h ⊢
    linarith
  have hQ : ∀ σ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ →
      IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
        (fun x => S (σ (toSphere (Li x).1), (Li x).2)) 0 := fun σ hσ =>
    IsLocalDiffeomorphAt.comp (f := Li) (g := fun q => S (σ (toSphere q.1), q.2)) _ _ hLid
      (IsLocalDiffeomorphAt.comp (f := Prod.map (σ ∘ toSphere) id) (g := S) _ _
        ((IsLocalDiffeomorphAt.comp _ _ (Manifold.CircleSurgery.isLocalDiffeomorph_toSphere _)
          (hσ _)).prodMap
          ((Diffeomorph.refl (𝓡 2) E2 ∞).isLocalDiffeomorph _)) (hS _))
  have hone : ∀ v : E2, ‖v‖ ^ 2 ≤ 1 → Real.smoothTransition (2 - ‖v‖ ^ 2) = 1 := fun v hv =>
    Real.smoothTransition.one_of_one_le (by linarith)
  constructor
  · have key := hasMorseIndex_of_parametrisation (g := g) (i := 2) (by norm_num)
      (hQ id (Diffeomorph.refl (𝓡 2) _ ∞).isLocalDiffeomorph) ?_
    · simpa [hLi0] using key
    filter_upwards [hnear] with x ⟨hx, hv⟩
    obtain ⟨h1, h2⟩ := hform (Li x)
    rw [hx] at h1 h2
    simp only [hgS, sphereHeight, tubeProfile, id, hthird, hone _ hv, hLi0, Prod.fst_zero,
      Prod.snd_zero, norm_zero, Fin.sum_univ_four]
    simp [morseSign]
    linarith
  · have hneg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => -u) := by
      have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
      exact ({ toEquiv := Equiv.neg _
               contMDiff_toFun := contMDiff_neg_sphere
               contMDiff_invFun := contMDiff_neg_sphere } :
        Diffeomorph (𝓡 2) (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).isLocalDiffeomorph
    have key := hasMorseIndex_of_parametrisation (g := g) (i := 0) (by norm_num)
      (hQ _ hneg) ?_
    · simpa [hLi0] using key
    filter_upwards [hnear] with x ⟨hx, hv⟩
    obtain ⟨h1, h2⟩ := hform (Li x)
    rw [hx] at h1 h2
    simp only [hgS, sphereHeight, tubeProfile, coe_neg_sphere, PiLp.neg_apply, hthird, hone _ hv,
      hLi0, Prod.fst_zero, Prod.snd_zero, norm_zero, Fin.sum_univ_four]
    simp [morseSign, Real.smoothTransition.one_of_one_le one_le_two]
    linarith

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace E4 N] [IsManifold (𝓡 4) ∞ N] [T2Space N]

omit [IsManifold (𝓡 4) ∞ M] in
/-- A function with a circle of minima gives, on the surgery on the circle, a function with one
point of index zero and one of index two in place of the circle. -/
theorem exists_surgeryFunction {F : M → ℝ} (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F)
    {T : CircleModel → M} {S : SphereModel → N} {h : M → N}
    (hT : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡 4) ∞ T) (hTi : Injective T)
    (hS : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4) ∞ S) (hSi : Injective S)
    (hloc : ∀ z ∉ T '' {p | p.1 = 0}, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ h z)
    (hinj : InjOn h (T '' {p | p.1 = 0})ᶜ)
    (himg : h '' (T '' {p | p.1 = 0})ᶜ = (S '' {q | q.2 = 0})ᶜ)
    (hmap : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle,
      h (T (a, θ)) = S (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ))
    {b C A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hFT : ∀ y, F (T y) = b + C * (‖y.1‖ ^ 2 / (1 + A * ‖y.1‖ ^ 2))) :
    ∃ (g : N → ℝ) (n₀ n₂ : N), ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g ∧
      HasMorseIndex 4 g n₀ 0 ∧ HasMorseIndex 4 g n₂ 2 ∧ g n₀ = b - 2 ∧ g n₂ = b ∧
      n₀ ∈ S '' {q | q.2 = 0} ∧ n₂ ∈ S '' {q | q.2 = 0} ∧
      (∀ n ∈ S '' {q | q.2 = 0}, IsCriticalPoint (𝓡 4) g n → n = n₀ ∨ n = n₂) ∧
      ∀ z ∉ T '' {p | p.1 = 0},
        (IsCriticalPoint (𝓡 4) g (h z) ↔ IsCriticalPoint (𝓡 4) F z) ∧
        (IsCriticalPoint (𝓡 4) F z → g (h z) = F z ∧
          ∀ i, HasMorseIndex 4 F z i → HasMorseIndex 4 g (h z) i) := by
  classical
  have : Nonempty M := ⟨T (0, 1)⟩
  have : Nonempty SphereModel := ⟨(toSphere 0, 0)⟩
  set c := T '' {p : CircleModel | p.1 = 0}
  set d := S '' {q : SphereModel | q.2 = 0}
  have hc : IsClosed c := by
    refine (IsCompact.image ?_ hT.contMDiff.continuous).isClosed
    rw [show {p : CircleModel | p.1 = 0} =
      ({0} : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ univ by ext p; simp]
    exact isCompact_singleton.prod isCompact_univ
  set k := invFunOn h cᶜ
  have hk : ∀ z ∉ c, k (h z) = z := fun z hz => hinj.leftInvOn_invFunOn hz
  have hkd : ∀ z ∉ c, ContMDiffAt (𝓡 4) (𝓡 4) ∞ k (h z) := fun z hz => by
    have hl := hloc z hz
    refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ w in 𝓝 (h z), hl.localInverse w ∈ cᶜ := by
      refine hl.localInverse_contMDiffAt.continuousAt.eventually_mem ?_
      rw [hl.localInverse_left_inv hl.localInverse_mem_target]
      exact hc.isOpen_compl.mem_nhds hz
    filter_upwards [h1, hl.localInverse_eventuallyEq_right] with w hw hw'
    rw [show w = h (hl.localInverse w) from hw'.symm, hk _ hw]
    exact congrArg hl.localInverse hw'.symm
  set K : Set N := S '' {q | ‖q.2‖ ^ 2 ≤ 2}
  have hK : IsClosed K := by
    refine (IsCompact.image ?_ hS.contMDiff.continuous).isClosed
    refine (isCompact_univ.prod (isCompact_closedBall (0 : E2) 2)).of_isClosed_subset
      (isClosed_le (continuous_snd.norm.pow 2) continuous_const) fun q hq => ⟨mem_univ _, ?_⟩
    rw [mem_closedBall_zero_iff]
    have : ‖q.2‖ ^ 2 ≤ 2 := hq
    nlinarith [norm_nonneg q.2]
  have hdK : d ⊆ K := image_mono fun q (hq : q.2 = 0) => by simp [hq]
  -- a point of the tube off its sphere comes from the tube about the circle
  have hback : ∀ q : SphereModel, q.2 ≠ 0 →
      ∃ a θ, a ≠ 0 ∧ ‖a‖ = ‖q.2‖ ∧ T (a, θ) ∉ c ∧ h (T (a, θ)) = S q := fun q hq => by
    obtain ⟨u, v⟩ := q
    obtain ⟨θ, hθ⟩ := exists_circleVector_eq (v := ‖v‖⁻¹ • v)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)])
    set a := ‖v‖ • (u : EuclideanSpace ℝ (Fin 3))
    have ha : a ≠ 0 := smul_ne_zero (norm_ne_zero_iff.2 hq) (ne_zero_of_mem_unit_sphere u)
    have hn : ‖a‖ = ‖v‖ := by simp [a, norm_smul]
    refine ⟨a, θ, ha, hn, fun H => ha ?_, (hmap a ha θ).trans (congrArg S ?_)⟩
    · exact hTi.mem_set_image.1 H
    · refine Prod.ext ((retraction_smul (norm_pos_iff.2 hq) (ne_zero_of_mem_unit_sphere u)).trans
        (retraction_coe u)) ?_
      show ‖a‖ • circleVector θ = v
      rw [hn, hθ, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]
  set g : N → ℝ := fun y => if y ∈ range S then sphereHeight b C A (invFun S y) else F (k y)
  have hgS : ∀ q, g (S q) = sphereHeight b C A q := fun q => by
    simp only [g, if_pos (mem_range_self q), leftInverse_invFun hSi q]
  have hgK : ∀ y ∉ K, g y = F (k y) := fun y hy => by
    by_cases hyS : y ∈ range S
    · obtain ⟨q, rfl⟩ := hyS
      have hq : 2 < ‖q.2‖ ^ 2 := not_le.1 fun H => hy ⟨q, H, rfl⟩
      obtain ⟨a, θ, -, hn, hzc, hz⟩ := hback q fun H => by simp [H] at hq; linarith
      rw [hgS, ← hz, hk _ hzc, hFT, hn, sphereHeight,
        Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp [tubeProfile]
    · simp only [g, if_neg hyS]
  have hheight : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (sphereHeight b C A) := by
    have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
    have hn : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ fun q : SphereModel => ‖q.2‖ ^ 2 :=
      (contDiff_norm_sq ℝ).contMDiff.comp contMDiff_snd
    have hh : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        fun q : SphereModel => (q.1 : EuclideanSpace ℝ (Fin 3)) 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contMDiff.comp
        (contMDiff_coe_sphere.comp contMDiff_fst)
    intro q
    have hP : ContDiffAt ℝ ∞ (fun s => tubeProfile b C A s) (‖q.2‖ ^ 2) :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.div
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (by positivity)))
    exact (hP.contMDiffAt.comp q (hn q)).add
      (((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contMDiff.comp
        hn q).mul ((hh q).sub contMDiffAt_const))
  have hgs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := fun y => by
    by_cases hy : y ∈ K
    · obtain ⟨q, -, rfl⟩ := hy
      have hl := hS q
      have hev : g =ᶠ[𝓝 (S q)] sphereHeight b C A ∘ hl.localInverse := by
        filter_upwards [hl.localInverse_eventuallyEq_right] with w hw
        have hw' : S (hl.localInverse w) = w := hw
        rw [comp_apply, ← hgS, hw']
      exact ((hheight _).comp _ hl.localInverse_contMDiffAt).congr_of_eventuallyEq hev
    · obtain ⟨z, hz, rfl⟩ := himg.symm.subset fun H => hy (hdK H)
      exact ((hF _).comp _ (hkd z hz)).congr_of_eventuallyEq
        (eventually_of_mem (hK.isOpen_compl.mem_nhds hy) hgK)
  have hmd : ∀ y, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) g y := fun y =>
    (hgs y).mdifferentiableAt (by simp)
  have hcritS : ∀ q, IsCriticalPoint (𝓡 4) g (S q) ↔
      IsCriticalPoint ((𝓡 2).prod (𝓡 2)) (sphereHeight b C A) q := fun q => by
    rw [← show g ∘ S = sphereHeight b C A from funext hgS]
    exact (isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hS q) (hmd _)).symm
  obtain ⟨hi₂, hi₀⟩ := hasMorseIndex_pole hS hgS hC hA
  refine ⟨g, _, _, hgs, hi₀, hi₂, ?_, ?_, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ?_, fun z hz => ?_⟩
  · rw [hgS]
    simp [sphereHeight, tubeProfile, coe_toSphere, Real.smoothTransition.one_of_one_le one_le_two]
    ring
  · rw [hgS]
    simp [sphereHeight, tubeProfile, coe_toSphere]
  · rintro _ ⟨⟨u, v⟩, rfl : v = 0, rfl⟩ hcr
    rcases eq_pole_of_isCriticalPoint ((hcritS _).1 hcr) with rfl | rfl
    exacts [.inr rfl, .inl rfl]
  by_cases hzT : z ∈ range T
  · obtain ⟨⟨a, θ⟩, rfl⟩ := hzT
    have ha : a ≠ 0 := fun H => hz ⟨(a, θ), H, rfl⟩
    have h1 : ¬ IsCriticalPoint (𝓡 4) g (h (T (a, θ))) := by
      rw [hmap a ha θ, hcritS]
      exact not_isCriticalPoint_sphereHeight hC hA (smul_ne_zero (norm_ne_zero_iff.2 ha)
        fun H => by simpa [H] using Manifold.CircleSurgery.norm_circleVector θ)
    have h2 : ¬ IsCriticalPoint (𝓡 4) F (T (a, θ)) := by
      obtain ⟨e, he, hP⟩ := exists_deriv_tubeProfile (b := b) hC hA
        (show 0 < ‖a‖ ^ 2 by positivity)
      have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun t : ℝ => T (t • a, θ)) 1 :=
        ((hT _).mdifferentiableAt (by simp)).comp (1 : ℝ)
          ((differentiableAt_id.smul_const a).mdifferentiableAt.prodMk mdifferentiableAt_const)
      have := not_isCriticalPoint_of_curve (f := F) hγ
        (hP.congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simp [hFT, tubeProfile, norm_smul, mul_pow])) he.ne'
      simpa using this
    exact ⟨iff_of_false h1 h2, fun H => absurd H h2⟩
  have hzK : h z ∉ K := by
    rintro ⟨q, -, he⟩
    have hq : q.2 ≠ 0 := fun H => himg.subset ⟨z, hz, rfl⟩ ⟨q, H, he⟩
    obtain ⟨a, θ, -, -, hwc, hw⟩ := hback q hq
    exact hzT ⟨(a, θ), hinj hwc hz (hw.trans he)⟩
  have hev : g ∘ h =ᶠ[𝓝 z] F := by
    filter_upwards [(hloc z hz).contMDiffAt.continuousAt.preimage_mem_nhds
      (hK.isOpen_compl.mem_nhds hzK), hc.isOpen_compl.mem_nhds hz] with w hw hwc
    rw [comp_apply, hgK _ hw, hk w hwc]
  refine ⟨?_, fun _ => ⟨hev.self_of_nhds, fun i hi => hasMorseIndex_of_comp (hloc z hz) hev hi⟩⟩
  rw [← isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hloc z hz) (hmd _)]
  simp only [IsCriticalPoint, hev.mdifferentiableAt_iff, hev.mfderiv_eq]
  rfl

end HandleCalculus.Wall

end
