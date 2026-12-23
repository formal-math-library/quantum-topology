/-
Diffeomorphisms of the three-sphere carry the orbifold and the bundle of a link to those of another.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Diffeomorph
import Canon.Lemmas.FurtherProofs.SingularForms.Presents
import Canon.Lemmas.FurtherProofs.SingularForms.TransportModel

/-!
# Transport of orbifolds with bundles along diffeomorphisms of the 3-sphere

An orbifold with a bundle which belongs to a link with an arc in the 3-sphere belongs to its image
under a diffeomorphism which keeps the orientation, too.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Presents.map`.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix ComplexConjugate
open Set Metric SingularInstanton

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Ψ Θ : ℍ[ℝ] → ℍ[ℝ]} {V V' : Set ℍ[ℝ]} {G R : Gram} {A : Form} {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℍ[ℝ] → F} {x : ℍ[ℝ]}

private theorem contDiffAt_radial (hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V}) (hf : SmoothOn f V)
    (h1 : ‖x‖ = 1) (hx : x ∈ V) : ContDiffAt ℝ ∞ (fun y => f (‖y‖⁻¹ • y)) x :=
  ContDiffOn.contDiffAt hf (hV.mem_nhds (by rwa [mem_ofPred_eq, h1, inv_one, one_smul]))

namespace IsSphereEquiv

variable (h : IsSphereEquiv Ψ Θ) (hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V})
include h hV

/-- Functions on the sphere compose with maps of the sphere. -/
theorem smoothOn_comp (hf : SmoothOn f V) (hV' : ∀ x ∈ V', ‖x‖ = 1 ∧ Ψ x ∈ V) :
    SmoothOn (fun x => f (Ψ x)) V' := fun y hy => by
  obtain ⟨h1, h2⟩ := hV' _ hy
  have hy0 : y ≠ 0 := fun h0 => by simp [h0] at h1
  have h3 : ContDiffAt ℝ ∞ (fun z : ℍ[ℝ] => Ψ (‖z‖⁻¹ • z)) y :=
    h.contDiff.contDiffAt.comp y (contDiffAt_inv_norm_smul hy0)
  refine (((contDiffAt_radial hV hf (h.norm_apply h1) h2).comp y h3).congr_of_eventuallyEq
    ?_).contDiffWithinAt
  filter_upwards [isOpen_ne.mem_nhds hy0] with z hz
  simp [h.norm_apply (norm_inv_norm_smul hz)]

/-- The derivatives of the composite in the left-invariant frame. -/
theorem frameDeriv_comp (hf : SmoothOn f V) (h1 : ‖x‖ = 1) (hx : Ψ x ∈ V) (a : Fin 3) :
    frameDeriv a (fun y => f (Ψ y)) x = ∑ b, frameMatrix Ψ x a b • frameDeriv b f (Ψ x) := by
  have h2 := ((contDiffAt_radial hV hf (h.norm_apply h1) hx).differentiableAt
    (by simp)).hasFDerivAt
  have h3 := h2.comp x (h.contDiff.differentiable (by simp) x).hasFDerivAt
  rw [← frameDeriv_congr_sphere a (f := fun y => f (‖Ψ y‖⁻¹ • Ψ y))
    (fun y hy => by rw [h.norm_apply hy, inv_one, one_smul]) h1]
  refine (frameDeriv_eq_of_hasFDerivAt a h3).trans ?_
  rw [ContinuousLinearMap.comp_apply, ← h.sum_frameMatrix_smul h1, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, ← frameDeriv_radial b f (h.norm_apply h1), frameDeriv_eq_of_hasFDerivAt b h2]

end IsSphereEquiv

section

private theorem sum_smul_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (P Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → E) (i : Fin 3) :
    ∑ c, P i c • ∑ b, Q c b • v b = ∑ b, (P * Q) i b • v b := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {B : QuaternionBundle T} {p : N → ℍ[ℝ]}

/-- A manifold with a bundle over an open part of the sphere, after a map of the sphere. -/
theorem IsReading.map (hB : IsReading V G A R B p) (h : IsSphereEquiv Ψ Θ)
    (hV : ∀ y, y ∈ V' ↔ ‖y‖ = 1 ∧ Θ y ∈ V)
    (hdet : ∀ y, ‖y‖ = 1 → 0 < (frameMatrix Ψ y).det) :
    IsReading V' (fun y => frameMatrix Θ y * G (Θ y) * (frameMatrix Θ y)ᵀ) (pullForm Θ A)
      (fun y => R (Θ y) * frameMatrix Ψ (Θ y)) B (Ψ ∘ p) := by
  have hpV {y : N} (hy : Ψ (p y) ∈ V') : p y ∈ V := by
    have h1 := ((hV _).1 hy).2
    rwa [h.left_inv (hB.norm_eq_one y)] at h1
  have hinv {y : ℍ[ℝ]} (hy : y ∈ V') : frameMatrix Ψ (Θ y) * frameMatrix Θ y = 1 := by
    have h1 := h.frameMatrix_mul (h.norm_symm_apply ((hV y).1 hy).1)
    rwa [h.right_inv ((hV y).1 hy).1] at h1
  exact {
    contMDiff := h.contDiff.contMDiff.comp hB.contMDiff
    norm_eq_one y := h.norm_apply (hB.norm_eq_one y)
    isOpen := by
      refine isOpen_cone_of_forall (hB.isOpen.preimage h.contDiff_symm.continuous) fun y => ?_
      rw [hV]
      refine and_congr_right fun hy => ?_
      rw [mem_preimage, mem_ofPred_eq, h.norm_symm_apply hy, inv_one, one_smul]
    smoothOn i a := by
      have h1 (b) : SmoothOn (fun y => R (Θ y) i b) V' :=
        h.symm.smoothOn_comp hB.isOpen (hB.smoothOn i b) fun y hy => (hV y).1 hy
      have h2 (b) : SmoothOn (fun y => frameMatrix Ψ (Θ y) b a) V' := fun y hy => by
        have h3 := ((hV _).1 hy).1
        have hy0 : y ≠ 0 := fun h0 => by simp [h0] at h3
        have h4 : Ψ (Θ (‖y‖⁻¹ • y)) ≠ 0 := norm_ne_zero_iff.1 (by
          rw [h.norm_apply (h.norm_symm_apply h3)]
          exact one_ne_zero)
        exact (ContDiffAt.comp (g := fun z => frameMatrix Ψ z b a) y (contDiffAt_frameMatrix
          h.contDiff h4 b a) (h.contDiff_symm.contDiffAt.comp y
            (contDiffAt_inv_norm_smul hy0))).contDiffWithinAt
      simp only [Matrix.mul_apply]
      exact ContDiffOn.sum fun b _ => ContDiffOn.mul (h1 b) (h2 b)
    mul_mul_transpose {y} hy := calc
      _ = R (Θ y) * (frameMatrix Ψ (Θ y) * frameMatrix Θ y) * G (Θ y) *
          (frameMatrix Ψ (Θ y) * frameMatrix Θ y)ᵀ * (R (Θ y))ᵀ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
        rw [hinv hy, Matrix.transpose_one, mul_one, mul_one]
        exact hB.mul_mul_transpose ((hV y).1 hy).2
    det_pos {y} hy := by
      rw [Matrix.det_mul]
      exact mul_pos (hB.det_pos ((hV y).1 hy).2) (hdet _ (h.norm_symm_apply ((hV y).1 hy).1))
    mfderiv_frame {y} i hy := by
      have h1 := (h.contDiff.differentiable (by simp) (p y)).hasFDerivAt.hasMFDerivAt.comp y
        (hB.contMDiff.mdifferentiable (by simp) y).hasMFDerivAt
      refine (DFunLike.congr_fun h1.mfderiv _).trans
        ((congrArg (fderiv ℝ Ψ (p y)) (hB.mfderiv_frame i (hpV hy))).trans ?_)
      rw [map_sum]
      simp only [map_smul, ← h.sum_frameMatrix_smul (hB.norm_eq_one y), sum_smul_sum,
        Function.comp_apply, h.left_inv (hB.norm_eq_one y)]
    exists_gauge {y} hy := by
      obtain ⟨k, hk, h1⟩ := hB.exists_gauge (hpV hy)
      refine ⟨k, hk, fun z hz => ?_⟩
      obtain ⟨h2, h3, h4, h5⟩ := h1 z hz
      have h6 := h.left_inv (hB.norm_eq_one z)
      have h7 : Ψ (p z) ∈ V' := (hV _).2 ⟨h.norm_apply (hB.norm_eq_one z), h6.symm ▸ h2⟩
      refine ⟨h7, h3, h4, fun i => ?_⟩
      have h8 := (congrArg norm h6).trans (hB.norm_eq_one z)
      simp only [Function.comp_apply, pullForm_apply A h8, sum_smul_sum, Matrix.mul_assoc, h6,
        h.frameMatrix_mul (hB.norm_eq_one z), mul_one, h5] }

end

/-- The composite of a defining function of a link is one of the link in the preimage. -/
theorem IsArcLinkEquiv.isDefiningFunction {m n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : IsArcLinkEquiv Γ Γ' Ψ Θ)
    {ζ : ℍ[ℝ] → ℂ} (hζ : IsDefiningFunction Γ' ζ) : IsDefiningFunction Γ fun x => ζ (Ψ x) := by
  have hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ sphere (0 : ℍ[ℝ]) 1} :=
    isOpen_cone_of_forall isOpen_univ fun y => by simp
  refine ⟨h.smoothOn_comp hV hζ.1 fun x hx => ?_, fun x hx => ?_, fun i t => ?_⟩
  · exact ⟨mem_sphere_zero_iff_norm.1 hx, mem_sphere_zero_iff_norm.2
      (h.norm_apply (mem_sphere_zero_iff_norm.1 hx))⟩
  · rw [hζ.2.1 _ (h.norm_apply hx)]
    refine ⟨fun ⟨i, t, ht⟩ => ?_, ?_⟩
    · obtain ⟨j, s, hs⟩ := h.maps_symm.link i t
      exact ⟨j, s, by rw [← hs, ← ht, h.left_inv hx]⟩
    · rintro ⟨i, t, rfl⟩
      exact h.maps.link i t
  have h1 : ‖toQuaternion (Γ.link i t)‖ = 1 := ArcLink.norm_link i t
  obtain ⟨j, s, hs⟩ := h.maps.link i t
  obtain ⟨a, b, hab⟩ := hζ.2.2 j s
  have h2 := h.frameDeriv_comp hV hζ.1 h1 (mem_sphere_zero_iff_norm.2 (h.norm_apply h1))
  have h3 := h.symm.frameMatrix_mul (h.norm_apply h1)
  rw [h.left_inv h1, hs] at h3
  have h4 (c : Fin 3) : frameDeriv c ζ (toQuaternion (Γ'.link j s)) =
      ∑ b, frameMatrix Θ (toQuaternion (Γ'.link j s)) c b •
        frameDeriv b (fun x => ζ (Ψ x)) (toQuaternion (Γ.link i t)) := by
    simp only [h2, sum_smul_sum, hs, h3, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h5 (r s : ℝ) (z w : ℂ) : (r • z * conj (s • w)).im = r * s * (z * conj w).im := by
    simp
    ring
  by_contra! h6
  refine hab ?_
  rw [h4, h4, map_sum, Finset.sum_mul_sum, Complex.im_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun d _ => by rw [h5, h6, mul_zero]

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open InstantonKnot OrbifoldSpace

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {V V' : Set ℍ[ℝ]} {G R : Gram} {A : Form} {F : QuaternionBundle T} {r : X → ℍ[ℝ]}
  {Ψ Θ : ℍ[ℝ] → ℍ[ℝ]}

/-- The 3-sphere with a bundle, after a map of the sphere. -/
theorem IsSphere.map (hF : IsSphere V G A R F r) (h : IsSphereEquiv Ψ Θ)
    (hV : ∀ y, y ∈ V' ↔ ‖y‖ = 1 ∧ Θ y ∈ V) (hdet : ∀ y, ‖y‖ = 1 → 0 < (frameMatrix Ψ y).det) :
    IsSphere V' (fun y => frameMatrix Θ y * G (Θ y) * (frameMatrix Θ y)ᵀ) (pullForm Θ A)
      (fun y => R (Θ y) * frameMatrix Ψ (Θ y)) F (Ψ ∘ r) := by
  have hn (x : X) : ‖r x‖ = 1 := by
    have h1 := hF.isReading.norm_eq_one (lift x)
    rwa [Function.comp_apply, proj_lift] at h1
  exact {
    isReading := hF.isReading.map h hV hdet
    injective x y hxy := hF.injective ((h.left_inv (hn x)).symm.trans
      ((congrArg Θ hxy).trans (h.left_inv (hn y))))
    subset_range y hy := by
      obtain ⟨x, hx⟩ := hF.subset_range ((hV y).1 hy).2
      exact ⟨x, (congrArg Ψ hx).trans (h.right_inv ((hV y).1 hy).1)⟩
    isThin := by
      convert hF.isThin using 2
      ext x
      simp only [mem_preimage, Function.comp_apply, hV, h.left_inv (hn _), h.norm_apply (hn _),
        true_and]
    smoothOn := smoothOn_pullForm hF.isReading.isOpen hF.smoothOn h.contDiff_symm fun y hy =>
      ⟨((hV y).1 hy).1, h.norm_symm_apply ((hV y).1 hy).1, ((hV y).1 hy).2⟩
    re_eq_zero a {y} hy := re_pullForm (fun a _ => hF.re_eq_zero a)
      (h.norm_symm_apply ((hV y).1 hy).1) ((hV y).1 hy).2 a }

end

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T} {m n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Diffeomorphisms of the 3-sphere**: an orbifold with a bundle which belongs to a link with an
arc belongs to the image of the link and the arc, too. -/
theorem QuaternionBundle.Presents.map (h : F.Presents Γ)
    {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hl : Φ '' Γ.link.carrier = Γ'.link.carrier)
    (ha : Φ '' (Γ.arc '' Icc 0 1) = Γ'.arc '' Icc 0 1) : F.Presents Γ' := by
  obtain ⟨ζ, j, G, A, R, hζ, hs, ht, hj, hA, hF⟩ := h
  obtain ⟨Ψ, Θ, hΨ, h1, h2⟩ := exists_isArcLinkEquiv hl ha
  have hζ' := hΨ.symm.isDefiningFunction hζ
  have h3 (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      hζ'.simpleFunction.toFun (toQuaternion (Φ y)) = ζ.toFun (toQuaternion y) := by
    show ζ.toFun (Θ _) = _
    rw [h2, Φ.symm_apply_apply]
  obtain ⟨i, his, hit, hi, hi'⟩ := exists_openPartialHomeomorph_coneSphere (ζ := ζ)
    (ζ' := hζ'.simpleFunction) Φ (fun x hx => (h3 x).symm.trans hx) fun x _ =>
      ⟨1, .of_forall fun _ => contMDiffAt_const, one_ne_zero,
        .inl (.of_forall fun y => (h3 y).trans (one_mul _).symm)⟩
  have hr : (fun x => ((j.trans i) x).1) = Ψ ∘ fun x => (j x).1 := funext fun x => by
    obtain ⟨p, hp⟩ := exists_toQuaternion_eq (mem_sphere_zero_iff_norm.1 (j x).2)
    refine (hi p (j x) hp).trans ?_
    rw [← h1, hp, Function.comp_apply]
  have hV (y : ℍ[ℝ]) : y ∈ Γ'.complement ↔ ‖y‖ = 1 ∧ Θ y ∈ Γ.complement :=
    ⟨fun hy => ⟨hy.1, hΨ.symm.apply_mem_complement hy⟩, fun hy =>
      hΨ.right_inv hy.1 ▸ hΨ.apply_mem_complement hy.2⟩
  refine ⟨hζ'.simpleFunction, j.trans i, _, pullForm Θ A, _, hζ', by simp [hs, his],
    by simp [ht, hit], fun x => ?_, hΨ.symm.isSingularModel_pullForm hA,
    hr ▸ hF.map hΨ.toIsSphereEquiv hV fun y hy => ?_⟩
  · obtain ⟨e, he⟩ := hj x
    obtain ⟨e', he'⟩ := hi' (j x)
    exact ⟨_, he.trans he'⟩
  · obtain ⟨p, rfl⟩ := exists_toQuaternion_eq hy
    exact det_frameMatrix_pos hΨ.contDiff h1 (hΦ p)

end FurtherProofs.Orbifold
