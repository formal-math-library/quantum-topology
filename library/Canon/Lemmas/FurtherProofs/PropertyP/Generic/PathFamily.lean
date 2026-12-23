/-
Families of paths in coordinates of a framed four-manifold, and the transport along them.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportFamily

/-!
# Families of paths

A family of paths in a framed four-manifold consists of the translates of one path in coordinates,
which begin in a small box; they run from `x` to `g x` for one element `g` of the group of a
covering.  The coordinate fields are the combinations of the frame given by an invertible matrix.

## Main definitions

* `FurtherProofs.PropertyP.PathFamily e G`: a family of paths.
* `FurtherProofs.PropertyP.PathFamily.along γ A`: a form evaluated along the paths.

## Main results

* `FurtherProofs.PropertyP.PathFamily.hasDerivAt_comp`: the derivative of a function along a
  path.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (e : Fin 4 → (x : M) → TangentSpace I x) (G : Type*) [Group G] [MulAction G M]

/-- The translates of an immersed path in coordinates which begin in a box. -/
structure PathFamily where
  /-- The coordinate map. -/
  coord : (Fin 4 → ℝ) → M
  /-- The coordinate fields in the frame. -/
  matrix : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  /-- The set on which the matrix describes the coordinate fields. -/
  domain : Set (Fin 4 → ℝ)
  /-- The points from which the paths begin. -/
  box : Set (Fin 4 → ℝ)
  /-- The path from the origin. -/
  path : ℝ → Fin 4 → ℝ
  /-- The element of the group which carries the beginnings of the paths to their ends. -/
  element : G
  contMDiff_coord : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) I ∞ coord
  contDiff_matrix (i j : Fin 4) : ContDiff ℝ ∞ fun p => matrix p i j
  det_matrix_ne_zero (p : Fin 4 → ℝ) : (matrix p).det ≠ 0
  isOpen_domain : IsOpen domain
  mfderiv_coord {p : Fin 4 → ℝ} (hp : p ∈ domain) (i : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) I coord p (Pi.single i 1) = ∑ j, matrix p i j • e j (coord p)
  isOpen_box : IsOpen box
  isBounded_box : Bornology.IsBounded box
  contDiff_path : ContDiff ℝ ∞ path
  path_zero : path 0 = 0
  deriv_path_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : deriv path s ≠ 0
  add_path_mem {p : Fin 4 → ℝ} (hp : p ∈ closure box) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    p + path s ∈ domain
  coord_add_path {p : Fin 4 → ℝ} (hp : p ∈ box) : coord (p + path 1) = element • coord p
  injOn_coord {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : InjOn (fun p => coord (p + path s)) box

/-- A function which intertwines two paths up to an error intertwines the transports up to the
integral of the error. -/
theorem IsImaginaryPath.norm_mul_transport_sub_le {a b f f' : ℝ → ℍ[ℝ]} (ha : IsImaginaryPath a)
    (hb : IsImaginaryPath b) (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hc : ContinuousOn f' (Icc 0 1)) :
    ‖f 1 * transport b 1 - transport a 1 * f 0‖ ≤
      pathSize fun s => f' s + a s * f s - f s * b s := by
  have hf' : ContinuousOn f (Icc 0 1) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  have hG : ContinuousOn (fun s => star (transport a s) * (f' s + a s * f s - f s * b s) *
      transport b s) (Icc 0 1) :=
    ((conjugation.continuous.comp (continuous_transport ha.continuous)).continuousOn.mul
      ((hc.add (ha.continuous.continuousOn.mul hf')).sub (hf'.mul hb.continuous.continuousOn))).mul
        (continuous_transport hb.continuous).continuousOn
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s => star (transport a s) * f s * transport b s)
    (f' := fun s => star (transport a s) * (f' s + a s * f s - f s * b s) * transport b s)
    (fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      refine (((ha.hasDerivAt_star_transport s).mul (hf s hs)).mul
        (hasDerivAt_transport hb.continuous s)).congr_deriv ?_
      simp only [Pi.mul_apply]
      noncomm_ring) (hG.intervalIntegrable_of_Icc zero_le_one)
  have h2 : f 1 * transport b 1 - transport a 1 * f 0 = transport a 1 * ∫ s in (0 : ℝ)..1,
      star (transport a s) * (f' s + a s * f s - f s * b s) * transport b s := by
    rw [h1, transport_zero ha.continuous, transport_zero hb.continuous, star_one, one_mul, mul_one,
      mul_sub, ← mul_assoc, ← mul_assoc, ha.transport_mul_star, one_mul]
  rw [h2, norm_mul, ha.norm_transport, one_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [norm_mul, Quaternion.norm_star, ha.norm_transport, hb.norm_transport, one_mul, mul_one]

variable {e G} (γ : PathFamily e G)

namespace PathFamily

/-- The point at the time `s` of the path that begins at `p`. -/
def point (z : ℝ × (Fin 4 → ℝ)) : M := γ.coord (z.2 + γ.path z.1)

/-- The components in the frame of the velocity of the paths. -/
def velocity (j : Fin 4) (z : ℝ × (Fin 4 → ℝ)) : ℝ :=
  ∑ i, deriv γ.path z.1 i * γ.matrix (z.2 + γ.path z.1) i j

/-- The form with components `A` in the frame, evaluated along the paths. -/
def along (A : Fin 4 → M → ℍ[ℝ]) (z : ℝ × (Fin 4 → ℝ)) : ℍ[ℝ] :=
  ∑ j, γ.velocity j z • A j (γ.point z)

theorem contMDiff_point : ContMDiff 𝓘(ℝ, ℝ × (Fin 4 → ℝ)) I ∞ γ.point :=
  γ.contMDiff_coord.comp (contDiff_snd.add (γ.contDiff_path.comp contDiff_fst)).contMDiff

theorem contDiff_velocity (j : Fin 4) : ContDiff ℝ ∞ (γ.velocity j) := by
  have h1 : ContDiff ℝ ∞ (deriv γ.path) := γ.contDiff_path.deriv'
  exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).comp (h1.comp contDiff_fst)).mul
    ((γ.contDiff_matrix i j).comp (contDiff_snd.add (γ.contDiff_path.comp contDiff_fst)))

variable {A B : Fin 4 → M → ℍ[ℝ]}

theorem along_add : γ.along (A + B) = γ.along A + γ.along B := by
  funext z
  simp only [along, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem along_smul (c : ℝ) : γ.along (c • A) = c • γ.along A := by
  funext z
  simp only [along, Pi.smul_apply, smul_comm _ c, Finset.smul_sum]

/-- The form along the paths is a smooth family of imaginary quaternions. -/
theorem isImaginaryFamily_along (hA : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A j))
    (hre : ∀ j x, (A j x).re = 0) : IsImaginaryFamily (γ.along A) where
  contDiff := ContDiff.sum fun j _ =>
    (γ.contDiff_velocity j).smul ((hA j).comp γ.contMDiff_point).contDiff
  re z := by
    simp [along, Fin.sum_univ_four, hre]

variable {γ} in
/-- **The derivative of a function along a path.** -/
theorem hasDerivAt_comp {f : M → ℍ[ℝ]} (hf : MDifferentiable I 𝓘(ℝ, ℍ[ℝ]) f) {p : Fin 4 → ℝ}
    (hp : p ∈ γ.box) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => f (γ.point (s, p))) (γ.along (fun j => frameDeriv e j f) (s, p)) s := by
  have hc : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) I γ.coord (p + γ.path s) :=
    (γ.contMDiff_coord _).mdifferentiableAt (by simp)
  obtain ⟨D, hD, hDi⟩ : ∃ D : (Fin 4 → ℝ) →L[ℝ] ℍ[ℝ],
      HasFDerivAt (fun z => f (γ.coord z)) D (p + γ.path s) ∧ ∀ i, D (Pi.single i 1) =
        ∑ j, γ.matrix (p + γ.path s) i j • frameDeriv e j f (γ.coord (p + γ.path s)) := by
    refine ⟨_, ((hf (γ.coord (p + γ.path s))).hasMFDerivAt.comp (p + γ.path s)
      hc.hasMFDerivAt).hasFDerivAt, fun i => ?_⟩
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f (γ.coord (p + γ.path s)))
      (γ.mfderiv_coord (γ.add_path_mem (subset_closure hp) hs) i)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have h2 : HasDerivAt (fun s => p + γ.path s) (deriv γ.path s) s :=
    ((γ.contDiff_path.differentiable (by simp)) s).hasDerivAt.const_add p
  refine (hD.comp_hasDerivAt s h2).congr_deriv ?_
  conv_lhs => rw [pi_eq_sum_univ' (deriv γ.path s), map_sum]
  simp only [map_smul, hDi, along, velocity, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The transport along the path that begins at `p`, carried back by the element of the group. -/
def holonomy (q : G → ℍ[ℝ]) (A : Fin 4 → M → ℍ[ℝ]) (p : Fin 4 → ℝ) : ℍ[ℝ] :=
  star (q γ.element) * transport (fun s => γ.along A (s, p)) 1

variable {γ} {q : G → ℍ[ℝ]}

/-- **The holonomy is equivariant**: a function which intertwines two connections up to an error
intertwines the holonomies up to the integral of the error. -/
theorem norm_mul_holonomy_sub_le [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (hq : ‖q γ.element‖ = 1) (hA : IsConnection I q A) (hB : IsConnection I q B) {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hft : IsTwisted q f) {p : Fin 4 → ℝ} (hp : p ∈ γ.box) :
    ‖f (γ.coord p) * γ.holonomy q B p - γ.holonomy q A p * f (γ.coord p)‖ ≤
      pathSize fun s => γ.along (fun j x => frameDeriv e j f x + A j x * f x - f x * B j x)
        (s, p) := by
  have hA' := γ.isImaginaryFamily_along (fun j => (hA j).1) fun j => (hA j).2.1
  have hB' := γ.isImaginaryFamily_along (fun j => (hB j).1) fun j => (hB j).2.1
  have hd : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e j f) := fun j =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn j)) hf
  have hq' : star (q γ.element) * q γ.element = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq]
    simp
  have hinv : (q γ.element)⁻¹ = star (q γ.element) := inv_eq_of_mul_eq_one_left hq'
  have hpath : Continuous fun s : ℝ => γ.point (s, p) :=
    γ.contMDiff_point.continuous.comp (by fun_prop)
  have h0 : γ.point (0, p) = γ.coord p := by simp [point, γ.path_zero]
  have h1 : γ.point (1, p) = γ.element • γ.coord p := by simp [point, γ.coord_add_path hp]
  have h2 := (hA'.path p).norm_mul_transport_sub_le (hB'.path p)
    (f := fun s => f (γ.point (s, p))) (f' := fun s => γ.along (fun j => frameDeriv e j f) (s, p))
    (fun s hs => hasDerivAt_comp (hf.mdifferentiable (by simp)) hp hs)
    (continuous_finsetSum _ fun j _ => ((γ.contDiff_velocity j).continuous.comp (by fun_prop)).smul
      ((hd j).continuous.comp hpath)).continuousOn
  have h3 : f (γ.coord p) * γ.holonomy q B p - γ.holonomy q A p * f (γ.coord p) =
      star (q γ.element) * (f (γ.point (1, p)) * transport (fun s => γ.along B (s, p)) 1 -
        transport (fun s => γ.along A (s, p)) 1 * f (γ.point (0, p))) := by
    rw [h0, h1, hft, hinv, holonomy, holonomy, mul_sub]
    simp only [← mul_assoc, hq', one_mul]
  rw [h3, norm_mul, Quaternion.norm_star, hq, one_mul]
  refine h2.trans_eq (intervalIntegral.integral_congr fun s _ => ?_)
  simp only [along, smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

end PathFamily

end FurtherProofs.PropertyP
