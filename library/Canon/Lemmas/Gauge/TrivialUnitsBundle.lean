/-
The trivial principal bundle of the group of units of a complete normed algebra over a normed
space, as a smooth manifold, and the one-forms on it with values in the algebra.
-/
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The trivial principal bundle of a group of units

Let `R` be a complete normed algebra over the real numbers and `B` a normed space.  The group of
units `Rˣ` is a Lie group with Lie algebra `R`, and the product `B × Rˣ`, on which a unit `g`
acts by `(b, a) · g = (b, a g)`, is the trivial principal `Rˣ`-bundle over `B`
(`PrincipalBundle.trivial B Rˣ`).  Its total space is the product manifold, with tangent spaces
`B × R`.

* `PrincipalBundle.contMDiff_proj_trivialUnits`,
  `PrincipalBundle.exists_trivialization_trivialUnits`,
  `PrincipalBundle.contMDiff_smul_trivialUnits`: the projection, a trivialisation over the whole
  base and the action are smooth.
* `PrincipalBundle.mfderiv_smul_trivialUnits`, `PrincipalBundle.mfderiv_orbit_trivialUnits`: the
  derivative of the action of a unit `g` is `(u, w) ↦ (u, w g)`, and the derivative at `1` of the
  orbit map `a ↦ (b, c a)` is `ξ ↦ (0, c ξ)`.
* `LieGroup.adjoint_units_apply`, `LieGroup.not_adjoint_inv_eq_quaternion`: the adjoint action of
  `Rˣ` is `Ad g ξ = g ξ g⁻¹`, and for the quaternions `Ad g⁻¹` is not `Ad g`.
* `PrincipalBundle.unitsForm A`: for a map `A` from `B` to the continuous linear maps `B → R`,
  the one-form `(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` at `(b, a)`; it is equivariant and restricts to
  the Maurer–Cartan form on the fibres (`unitsForm_smul`, `unitsForm_orbit`), and it is smooth
  when `A` is (`contMDiff_unitsForm`).
* `PrincipalBundle.sectionPullback`, `PrincipalBundle.eq_unitsForm_of_smul_of_orbit`,
  `PrincipalBundle.contDiff_sectionPullback`: an equivariant one-form that restricts to the
  Maurer–Cartan form on the fibres is `unitsForm A` for its pull-back `A` along the section
  `b ↦ (b, 1)`, which is smooth when the form is.
* `PrincipalBundle.scaledForm`: the one-form `(u, w) ↦ a⁻¹ w + a u` on `ℝ × ℝˣ`, which restricts
  to the Maurer–Cartan form on the fibres and is smooth but is not equivariant.
* `PrincipalBundle.unitsForm_abs_apply`, `PrincipalBundle.contMDiff_trivialUnits_section`: the
  form `unitsForm A` for `A b = |b|` is not smooth, since its value on the constant vector field
  `(1, 0)` along the section `b ↦ (b, 1)`, which is smooth, is `|b|`.
* `PrincipalBundle.cubeBundle`: the product `ℝ × ℝˣ` with the projection `(x, a) ↦ x ^ 3`, a
  principal bundle with smooth projection and action that has no smooth local section at `0`.
-/

open Bundle MulOpposite Set Filter
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

universe u

namespace LieGroup

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The adjoint action of the group of units of a complete normed algebra on its Lie algebra,
the algebra itself, is `Ad g ξ = g ξ g⁻¹`. -/
theorem adjoint_units_apply (g : Rˣ) (ξ : R) :
    @id R (adjoint 𝓘(ℝ, R) Rˣ g ξ) = (g : R) * ξ * ((g⁻¹ : Rˣ) : R) :=
  Units.mfderiv_mul_mul_apply (𝕜 := ℝ) g g⁻¹ 1 ξ

/-- The adjoint action of the non-zero quaternions is not trivial, and `Ad g⁻¹` is not `Ad g`:
for `g = 1 + i`, conjugation by `g` takes `j` to `k` and conjugation by `g⁻¹` takes it to
`-k`. -/
theorem not_adjoint_inv_eq_quaternion :
    ¬ ∀ (g : (ℍ[ℝ])ˣ) (ξ : GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ),
      adjoint 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ g⁻¹ ξ = adjoint 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ g ξ := by
  intro h
  have hg : (⟨1, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨1 / 2, -1 / 2, 0, 0⟩ = 1 := by
    ext <;> simp <;> norm_num
  have hg' : (⟨1 / 2, -1 / 2, 0, 0⟩ : ℍ[ℝ]) * ⟨1, 1, 0, 0⟩ = 1 := by
    ext <;> simp <;> norm_num
  have h1 := h ⟨⟨1, 1, 0, 0⟩, ⟨1 / 2, -1 / 2, 0, 0⟩, hg, hg'⟩ (⟨0, 0, 1, 0⟩ : ℍ[ℝ])
  have h2 := (adjoint_units_apply _ _).symm.trans ((congrArg (@id ℍ[ℝ]) h1).trans
    (adjoint_units_apply _ _))
  have h3 : (⟨1 / 2, -1 / 2, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * ⟨1, 1, 0, 0⟩ =
      ⟨1, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩ * ⟨1 / 2, -1 / 2, 0, 0⟩ := h2
  have h4 := congrArg (fun q : ℍ[ℝ] ↦ q.imK) h3
  simp at h4
  norm_num at h4

end LieGroup

section TangentCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- On a manifold whose preferred charts are one and the same chart, defined on the whole
manifold, the map that sends a tangent vector to the pair of its foot point and its coordinates
is smooth. -/
theorem Manifold.contMDiff_tangentBundle_toProd (h1 : ∀ x y : M, chartAt H x = chartAt H y)
    (h2 : ∀ x : M, (chartAt H x).source = univ) :
    ContMDiff I.tangent (I.prod 𝓘(ℝ, E)) ∞
      (fun v : TangentBundle I M ↦ ((v.1, v.2) : M × E)) := by
  intro v₀
  have he : ∀ u : TangentBundle I M,
      trivializationAt E (TangentSpace I) v₀.1 u = (u.1, u.2) := by
    intro u
    rw [TangentBundle.trivializationAt_apply]
    have h3 : fderivWithin ℝ ((chartAt H v₀.1).extend I ∘ ((chartAt H u.1).extend I).symm)
        (range I) ((chartAt H u.1).extend I u.1) (u.2 : E) =
        tangentCoordChange I u.1 u.1 u.1 (u.2 : E) := by
      rw [tangentCoordChange_def]
      simp only [extChartAt, h1 v₀.1 u.1]
    exact Prod.ext rfl
      (h3.trans (tangentCoordChange_self (mem_extChartAt_source (I := I) u.1)))
  have hs : (trivializationAt E (TangentSpace I) v₀.1).source = univ := by
    rw [TangentBundle.trivializationAt_source, h2, preimage_univ]
  have h4 := (trivializationAt E (TangentSpace I) v₀.1).contMDiffOn (IB := I) (n := ∞)
  rw [hs, contMDiffOn_univ] at h4
  exact (h4.congr fun u ↦ (he u).symm) v₀

/-- On a manifold whose preferred charts are one and the same chart, a map into the tangent
bundle is smooth when its foot point and its coordinates are. -/
theorem Manifold.contMDiff_tangentBundle_mk {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type*} [TopologicalSpace N]
    [ChartedSpace K N] (h1 : ∀ x y : M, chartAt H x = chartAt H y) {f : N → M} {w : N → E}
    (hf : ContMDiff J I ∞ f) (hw : ContMDiff J 𝓘(ℝ, E) ∞ w) :
    ContMDiff J I.tangent ∞ (fun x : N ↦ (⟨f x, w x⟩ : TangentBundle I M)) := by
  intro x₀
  rw [contMDiffAt_totalSpace]
  refine ⟨hf x₀, ?_⟩
  have he : ∀ x : N, (trivializationAt E (TangentSpace I) (f x₀)
      (⟨f x, w x⟩ : TangentBundle I M)).2 = w x := by
    intro x
    rw [TangentBundle.trivializationAt_apply]
    have h3 : fderivWithin ℝ ((chartAt H (f x₀)).extend I ∘ ((chartAt H (f x)).extend I).symm)
        (range I) ((chartAt H (f x)).extend I (f x)) (w x) =
        tangentCoordChange I (f x) (f x) (f x) (w x) := by
      rw [tangentCoordChange_def]
      simp only [extChartAt, h1 (f x₀) (f x)]
    exact h3.trans (tangentCoordChange_self (mem_extChartAt_source (I := I) (f x)))
  exact (hw x₀).congr_of_eventuallyEq (Filter.Eventually.of_forall he)

end TangentCoordinates

namespace PrincipalBundle

variable (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B]
  (R : Type u) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The total space of the trivial principal bundle of the units of `R` over `B` is the product
manifold `B × Rˣ`. -/
instance trivialUnitsChartedSpace : ChartedSpace (ModelProd B R) (trivial B Rˣ).E :=
  inferInstanceAs (ChartedSpace (ModelProd B R) (B × Rˣ))

/-- The total space of the trivial principal bundle of the units of `R` over `B` is a smooth
manifold. -/
instance trivialUnitsIsManifold : IsManifold (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ∞ (trivial B Rˣ).E :=
  inferInstanceAs (IsManifold (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ∞ (B × Rˣ))

/-- The projection of the trivial bundle of the units is smooth. -/
theorem contMDiff_proj_trivialUnits :
    ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, B) ∞ (trivial B Rˣ).proj :=
  contMDiff_fst (M := B) (N := Rˣ)

/-- The trivial bundle of the units has a trivialisation over the whole base that carries the
action to right multiplication and is smooth, with a smooth inverse. -/
theorem exists_trivialization_trivialUnits (b : B) :
    ∃ e : Trivialization Rˣ (trivial B Rˣ).proj, b ∈ e.baseSet ∧
      (∀ p ∈ e.source, ∀ g : Rˣ, (e (op g • p)).2 = (e p).2 * g) ∧
      ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ∞ e e.source ∧
      ContMDiffOn (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ∞
        e.toOpenPartialHomeomorph.symm e.target :=
  ⟨{ toOpenPartialHomeomorph := (Homeomorph.refl (B × Rˣ)).toOpenPartialHomeomorph
     baseSet := univ
     open_baseSet := isOpen_univ
     source_eq := rfl
     target_eq := by simp
     proj_toFun := fun _ _ => rfl }, mem_univ b, fun _ _ _ => rfl,
    contMDiffOn_id (M := B × Rˣ), contMDiffOn_id (M := B × Rˣ)⟩

/-- The action of the units on the trivial bundle is smooth. -/
theorem contMDiff_smul_trivialUnits :
    ContMDiff ((𝓘(ℝ, B).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ∞
      fun x : (trivial B Rˣ).E × Rˣ ↦ op x.2 • x.1 :=
  ((contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd) :
    ContMDiff ((𝓘(ℝ, B).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) ∞
      fun x : (B × Rˣ) × Rˣ ↦ (x.1.1, x.1.2 * x.2))

variable {B R}

/-- On the product `B × Rˣ`, right multiplication of the second factor by a unit `g` has the
derivative `(u, w) ↦ (u, w g)`. -/
theorem mfderiv_prod_mul_right (g : Rˣ) (p : B × Rˣ) (v : B × R) :
    (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (fun q : B × Rˣ ↦ (q.1, q.2 * g)) p v : B × R) = (v.1, v.2 * (g : R)) := by
  have h1 : HasMFDerivAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, R) (fun q : B × Rˣ ↦ 1 * q.2 * g) p
      (((ContinuousLinearMap.mul ℝ R ((1 : Rˣ) : R)).comp
        ((ContinuousLinearMap.mul ℝ R).flip (g : R))).comp (ContinuousLinearMap.snd ℝ B R)) :=
    (Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) 1 g p.2).comp p (hasMFDerivAt_snd p)
  have h2 := (hasMFDerivAt_fst (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, R)) p).prodMk h1
  have e : (fun q : B × Rˣ ↦ (q.1, q.2 * g)) = fun q : B × Rˣ ↦ (q.1, 1 * q.2 * g) := by
    funext q
    rw [one_mul]
  rw [e, h2.mfderiv]
  exact Prod.ext rfl
    (show ((1 : Rˣ) : R) * (v.2 * (g : R)) = v.2 * (g : R) by rw [Units.val_one, one_mul])

/-- On the product `B × Rˣ`, the map `a ↦ (b, c a)` from the units has the derivative
`ξ ↦ (0, c ξ)` at `1`. -/
theorem mfderiv_prodMk_mul_left (p : B × Rˣ) (ξ : R) :
    (mfderiv 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (fun a : Rˣ ↦ (p.1, p.2 * a)) 1 ξ : B × R) =
      (0, (p.2 : R) * ξ) := by
  have h1 := Units.hasMFDerivAt_mul_mul (𝕜 := ℝ) p.2 1 1
  have h2 := (hasMFDerivAt_const (I := 𝓘(ℝ, R)) (I' := 𝓘(ℝ, B)) p.1 (1 : Rˣ)).prodMk h1
  have e : (fun a : Rˣ ↦ (p.1, p.2 * a)) = fun a : Rˣ ↦ (p.1, p.2 * a * 1) := by
    funext a
    rw [mul_one]
  rw [e, h2.mfderiv]
  exact Prod.ext rfl
    (show (p.2 : R) * (ξ * ((1 : Rˣ) : R)) = (p.2 : R) * ξ by rw [Units.val_one, mul_one])

/-- The action of a unit `g` on the trivial bundle has the derivative `(u, w) ↦ (u, w g)`. -/
theorem mfderiv_smul_trivialUnits (g : Rˣ) (p : (trivial B Rˣ).E) (v : B × R) :
    (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (fun q : (trivial B Rˣ).E ↦ op g • q) p v : B × R) = (v.1, v.2 * (g : R)) :=
  mfderiv_prod_mul_right g p v

/-- The orbit map `a ↦ (b, c a)` of a point `(b, c)` of the trivial bundle has the derivative
`ξ ↦ (0, c ξ)` at `1`. -/
theorem mfderiv_orbit_trivialUnits (p : (trivial B Rˣ).E) (ξ : R) :
    (mfderiv 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (fun a : Rˣ ↦ op a • p) 1 ξ : B × R) =
      (0, ((p : B × Rˣ).2 : R) * ξ) :=
  mfderiv_prodMk_mul_left p ξ

/-! ### One-forms on the trivial bundle -/

/-- The continuous linear map `(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` at the point `(b, a)` of the
product `B × Rˣ`, for a map `A` from `B` to the continuous linear maps from `B` to `R`. -/
def unitsFormAt (A : B → B →L[ℝ] R) (p : B × Rˣ) : B × R →L[ℝ] R :=
  (ContinuousLinearMap.mul ℝ R ((p.2⁻¹ : Rˣ) : R)).comp (ContinuousLinearMap.snd ℝ B R) +
    ((ContinuousLinearMap.mul ℝ R ((p.2⁻¹ : Rˣ) : R)).comp
      ((ContinuousLinearMap.mul ℝ R).flip (p.2 : R))).comp
        ((A p.1).comp (ContinuousLinearMap.fst ℝ B R))

omit [CompleteSpace R] in
/-- The value of `unitsFormAt A` at `(b, a)` on `(u, w)` is `a⁻¹ w + a⁻¹ (A b u) a`. -/
theorem unitsFormAt_apply (A : B → B →L[ℝ] R) (p : B × Rˣ) (v : B × R) :
    unitsFormAt A p v =
      ((p.2⁻¹ : Rˣ) : R) * v.2 + ((p.2⁻¹ : Rˣ) : R) * (A p.1 v.1 * (p.2 : R)) :=
  rfl

omit [CompleteSpace R] in
/-- Right multiplication by a unit `g` conjugates the values of `unitsFormAt A` by `g⁻¹`. -/
theorem unitsFormAt_mul_right (A : B → B →L[ℝ] R) (g : Rˣ) (p : B × Rˣ) (v : B × R) :
    unitsFormAt A (p.1, p.2 * g) (v.1, v.2 * (g : R)) =
      ((g⁻¹ : Rˣ) : R) * unitsFormAt A p v * (((g⁻¹)⁻¹ : Rˣ) : R) := by
  rw [unitsFormAt_apply, unitsFormAt_apply]
  simp only [mul_inv_rev, Units.val_mul, inv_inv]
  noncomm_ring

omit [CompleteSpace R] in
/-- The value of `unitsFormAt A` at `(b, c)` on the vector `(0, c ξ)` is `ξ`. -/
theorem unitsFormAt_orbit (A : B → B →L[ℝ] R) (p : B × Rˣ) (ξ : R) :
    unitsFormAt A p (0, (p.2 : R) * ξ) = ξ := by
  rw [unitsFormAt_apply]
  simp

/-- The one-form `(u, w) ↦ a⁻¹ w + a⁻¹ (A b u) a` on the total space of the trivial principal
bundle of the units, with values in the Lie algebra `R` of the units: the sum of the
Maurer–Cartan form of the fibre and the form `A` of the base, conjugated by the point of the
fibre. -/
def unitsForm (A : B → B →L[ℝ] R) : ∀ p : (trivial B Rˣ).E,
    TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ :=
  fun p ↦ unitsFormAt A p

/-- The form `unitsForm A` is equivariant: its pull-back by the action of a unit `g` is its
composite with `Ad g⁻¹`. -/
theorem unitsForm_smul (A : B → B →L[ℝ] R) (g : Rˣ) (p : (trivial B Rˣ).E)
    (v : TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p) :
    unitsForm A (op g • p) (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
      (fun q : (trivial B Rˣ).E ↦ op g • q) p v) =
      LieGroup.adjoint 𝓘(ℝ, R) Rˣ g⁻¹ (unitsForm A p v) :=
  (congrArg (unitsFormAt A ((p : B × Rˣ).1, (p : B × Rˣ).2 * g))
    (mfderiv_smul_trivialUnits g p v)).trans
    ((unitsFormAt_mul_right A g p v).trans
      (LieGroup.adjoint_units_apply g⁻¹ (unitsFormAt A p v)).symm)

/-- The form `unitsForm A` restricts to the Maurer–Cartan form on the fibres: it takes the
derivative at `1` of the orbit map `a ↦ p · a`, on a vector `ξ` of the Lie algebra, to `ξ`. -/
theorem unitsForm_orbit (A : B → B →L[ℝ] R) (p : (trivial B Rˣ).E)
    (ξ : GroupLieAlgebra 𝓘(ℝ, R) Rˣ) :
    unitsForm A p (mfderiv 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (fun a : Rˣ ↦ op a • p) 1 ξ) = ξ :=
  (congrArg (unitsFormAt A p) (mfderiv_orbit_trivialUnits (B := B) p ξ)).trans
    (unitsFormAt_orbit A p ξ)

/-- The value of `unitsFormAt A` is a smooth function of the point and the vector when `A` is
smooth. -/
theorem contMDiff_unitsFormAt {A : B → B →L[ℝ] R} (hA : ContDiff ℝ ∞ A) :
    ContMDiff ((𝓘(ℝ, B).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, B × R)) 𝓘(ℝ, R) ∞
      (fun x : (B × Rˣ) × (B × R) ↦ unitsFormAt A x.1 x.2) := by
  have hΦ : ContDiff ℝ ∞ (fun y : R × R × B × (B × R) ↦
      y.1 * y.2.2.2.2 + y.1 * (A y.2.2.1 y.2.2.2.1 * y.2.1)) := by
    have hA' : ContDiff ℝ ∞ (fun y : R × R × B × (B × R) ↦ A y.2.2.1 y.2.2.2.1) :=
      (hA.comp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).clm_apply
        (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
    exact (contDiff_fst.mul (contDiff_snd.comp (contDiff_snd.comp
      (contDiff_snd.comp contDiff_snd)))).add
        (contDiff_fst.mul (hA'.mul (contDiff_fst.comp contDiff_snd)))
  have hψ : ContMDiff ((𝓘(ℝ, B).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, B × R)) 𝓘(ℝ, R × R × B × (B × R)) ∞
      (fun x : (B × Rˣ) × (B × R) ↦ (((x.1.2⁻¹ : Rˣ) : R), (x.1.2 : R), x.1.1, x.2)) :=
    (Units.contMDiff_val.comp (contMDiff_snd.comp contMDiff_fst).inv).prodMk_space
      ((Units.contMDiff_val.comp (contMDiff_snd.comp contMDiff_fst)).prodMk_space
        ((contMDiff_fst.comp contMDiff_fst).prodMk_space contMDiff_snd))
  exact (contMDiff_iff_contDiff.2 hΦ).comp hψ

omit [NormedSpace ℝ B] [NormedAlgebra ℝ R] in
/-- The preferred charts of the product `B × Rˣ` are one and the same chart. -/
theorem chartAt_prod_units_eq (x y : B × Rˣ) :
    chartAt (ModelProd B R) x = chartAt (ModelProd B R) y :=
  rfl

omit [NormedSpace ℝ B] [NormedAlgebra ℝ R] in
/-- The preferred chart of the product `B × Rˣ` is defined everywhere. -/
theorem chartAt_prod_units_source (x : B × Rˣ) :
    (chartAt (ModelProd B R) x).source = univ := by
  rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, chartAt_self_eq,
    OpenPartialHomeomorph.refl_source, Units.chartAt_source, univ_prod_univ]

/-- The value of `unitsFormAt A` is a smooth function on the tangent bundle of the product
`B × Rˣ` when `A` is smooth. -/
theorem contMDiff_unitsFormAt_tangent {A : B → B →L[ℝ] R} (hA : ContDiff ℝ ∞ A) :
    ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, R)).tangent 𝓘(ℝ, R) ∞
      (fun v : TangentBundle (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (B × Rˣ) ↦ unitsFormAt A v.1 v.2) := by
  have h1 : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, R)).tangent
      ((𝓘(ℝ, B).prod 𝓘(ℝ, R)).prod 𝓘(ℝ, B × R)) ∞
      (fun v : TangentBundle (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (B × Rˣ) ↦
        ((v.1, v.2) : (B × Rˣ) × (B × R))) :=
    Manifold.contMDiff_tangentBundle_toProd (I := 𝓘(ℝ, B).prod 𝓘(ℝ, R)) (M := B × Rˣ)
      chartAt_prod_units_eq chartAt_prod_units_source
  have h2 := (contMDiff_unitsFormAt hA).comp h1
  exact h2

/-- The form `unitsForm A` is smooth, as a function on the tangent bundle of the total space of
the trivial bundle, when `A` is smooth. -/
theorem contMDiff_unitsForm {A : B → B →L[ℝ] R} (hA : ContDiff ℝ ∞ A) :
    ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, R)).tangent 𝓘(ℝ, R) ∞
      (fun v : TangentBundle (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (trivial B Rˣ).E ↦
        @id R (unitsForm A v.1 v.2)) :=
  contMDiff_unitsFormAt_tangent hA

/-- The map `b ↦ ((b, c), v)` into the tangent bundle of the total space of the trivial bundle,
for a unit `c` and a vector `v`, is smooth: a constant vector field along a constant section. -/
theorem contMDiff_trivialUnits_section (c : Rˣ) (v : B × R) :
    ContMDiff 𝓘(ℝ, B) (𝓘(ℝ, B).prod 𝓘(ℝ, R)).tangent ∞
      (fun b : B ↦ (⟨(b, c), v⟩ : TangentBundle (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (trivial B Rˣ).E)) :=
  Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, B).prod 𝓘(ℝ, R)) (M := B × Rˣ)
    chartAt_prod_units_eq (f := fun b : B ↦ ((b, c) : B × Rˣ)) (w := fun _ ↦ v)
    (contMDiff_id.prodMk contMDiff_const) contMDiff_const

/-- The value of `unitsForm A` at the point `(b, 1)` on the vector `(u, 0)` is `A b u`. -/
theorem unitsForm_one_apply (A : B → B →L[ℝ] R) (b u : B) :
    @id R (unitsForm A (b, 1) ((u, 0) : B × R)) = A b u := by
  show unitsFormAt A (b, 1) (u, 0) = A b u
  rw [unitsFormAt_apply]
  simp

/-- The absolute value is not a smooth function on the real line. -/
theorem not_contMDiff_abs : ¬ ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (abs : ℝ → ℝ) := fun h ↦
  not_differentiableAt_abs_zero ((h.contDiff.differentiable (by simp)) 0)

/-- The value of the form `unitsForm A`, for `A b = |b|`, at the point `(b, 1)` on the vector
`(1, 0)` is `|b|`. -/
theorem unitsForm_abs_apply (b : ℝ) :
    @id ℝ (unitsForm (fun b : ℝ ↦ |b| • ContinuousLinearMap.id ℝ ℝ) (b, 1) ((1, 0) : ℝ × ℝ)) =
      |b| := by
  rw [unitsForm_one_apply]
  simp

/-! ### Forms on the trivial bundle that are equivariant and restrict to the Maurer–Cartan form -/

/-- The pull-back of a one-form `Θ` on the trivial bundle along the section `b ↦ (b, 1)`: the
map that sends a point `b` of the base to the continuous linear map `u ↦ Θ (b, 1) (u, 0)`. -/
def sectionPullback (Θ : ∀ p : (trivial B Rˣ).E,
    TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (b : B) :
    B →L[ℝ] R :=
  (show B × R →L[ℝ] R from Θ (b, 1)).comp (ContinuousLinearMap.inl ℝ B R)

/-- The value of the pull-back of `Θ` along the section `b ↦ (b, 1)` at `b` on `u` is the value
of `Θ` at `(b, 1)` on `(u, 0)`. -/
theorem sectionPullback_apply (Θ : ∀ p : (trivial B Rˣ).E,
    TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ) (b u : B) :
    sectionPullback Θ b u = @id R (Θ (b, 1) ((u, 0) : B × R)) :=
  rfl

/-- The pull-back of `unitsForm A` along the section `b ↦ (b, 1)` is `A`. -/
theorem sectionPullback_unitsForm (A : B → B →L[ℝ] R) : sectionPullback (unitsForm A) = A :=
  funext fun b ↦ ContinuousLinearMap.ext fun u ↦ unitsForm_one_apply A b u

/-- A one-form on the trivial bundle of the units that is equivariant and restricts to the
Maurer–Cartan form on the fibres is `unitsForm A` for its pull-back `A` along the section
`b ↦ (b, 1)`. -/
theorem eq_unitsForm_of_smul_of_orbit
    {Θ : ∀ p : (trivial B Rˣ).E,
      TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ}
    (h1 : ∀ (g : Rˣ) (p : (trivial B Rˣ).E) (v : TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p),
      Θ (op g • p) (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B).prod 𝓘(ℝ, R))
        (fun q : (trivial B Rˣ).E ↦ op g • q) p v) = LieGroup.adjoint 𝓘(ℝ, R) Rˣ g⁻¹ (Θ p v))
    (h2 : ∀ (p : (trivial B Rˣ).E) (ξ : GroupLieAlgebra 𝓘(ℝ, R) Rˣ),
      Θ p (mfderiv 𝓘(ℝ, R) (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (fun a : Rˣ ↦ op a • p) 1 ξ) = ξ) :
    Θ = unitsForm (sectionPullback Θ) := by
  let Θ' : B × Rˣ → B × R →L[ℝ] R := fun p ↦ Θ p
  have e1 : ∀ (g : Rˣ) (p : B × Rˣ) (v : B × R),
      Θ' (p.1, p.2 * g) (v.1, v.2 * (g : R)) = ((g⁻¹ : Rˣ) : R) * Θ' p v * (g : R) := by
    intro g p v
    have h := (congrArg (Θ' (p.1, p.2 * g)) (mfderiv_smul_trivialUnits g p v)).symm.trans
      ((congrArg (@id R) (h1 g p v)).trans (LieGroup.adjoint_units_apply g⁻¹ (Θ' p v)))
    rw [inv_inv] at h
    exact h
  have e2 : ∀ (p : B × Rˣ) (ξ : R), Θ' p (0, (p.2 : R) * ξ) = ξ := fun p ξ ↦
    (congrArg (Θ' p) (mfderiv_orbit_trivialUnits (B := B) p ξ)).symm.trans (h2 p ξ)
  have key : ∀ (p : B × Rˣ) (v : B × R), Θ' p v = unitsFormAt (sectionPullback Θ) p v := by
    rintro ⟨b, a⟩ ⟨u, w⟩
    have h3 := e1 a (b, 1) (u, 0)
    have h4 := e2 (b, a) (((a⁻¹ : Rˣ) : R) * w)
    simp only [one_mul, zero_mul, Units.mul_inv_cancel_left] at h3 h4
    have h5 : ((u, w) : B × R) = (u, 0) + (0, w) := by simp
    have h6 : sectionPullback Θ b u = Θ' (b, 1) (u, 0) := rfl
    have h7 : unitsFormAt (sectionPullback Θ) (b, a) (u, w) =
        ((a⁻¹ : Rˣ) : R) * w + ((a⁻¹ : Rˣ) : R) * (Θ' (b, 1) (u, 0) * (a : R)) := by
      rw [unitsFormAt_apply, h6]
    rw [h7, h5, map_add, h3, h4, add_comm, mul_assoc]
  funext p
  exact ContinuousLinearMap.ext fun v ↦ key p v

/-- The pull-back along the section `b ↦ (b, 1)` of a smooth one-form on the trivial bundle is a
smooth map from the base to the continuous linear maps. -/
theorem contDiff_sectionPullback
    {Θ : ∀ p : (trivial B Rˣ).E,
      TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ}
    (h : ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, R)).tangent 𝓘(ℝ, R) ∞
      (fun v : TangentBundle (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (trivial B Rˣ).E ↦ @id R (Θ v.1 v.2))) :
    ContDiff ℝ ∞ (sectionPullback Θ) := by
  have hσ : ContMDiff 𝓘(ℝ, B × B) (𝓘(ℝ, B).prod 𝓘(ℝ, R)).tangent ∞
      (fun x : B × B ↦ (⟨(x.1, 1), ((x.2, 0) : B × R)⟩ :
        TangentBundle (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (B × Rˣ))) :=
    Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, B).prod 𝓘(ℝ, R)) (M := B × Rˣ)
      chartAt_prod_units_eq (f := fun x : B × B ↦ ((x.1, 1) : B × Rˣ))
      (w := fun x : B × B ↦ ((x.2, 0) : B × R))
      (contDiff_fst.contMDiff.prodMk contMDiff_const)
      (contDiff_snd.prodMk contDiff_const).contMDiff
  have hF0 := h.comp hσ
  have hF : ContDiff ℝ ∞ (fun x : B × B ↦ sectionPullback Θ x.1 x.2) :=
    contMDiff_iff_contDiff.1 hF0
  have hA : ∀ b : B, sectionPullback Θ b =
      (fderiv ℝ (fun x : B × B ↦ sectionPullback Θ x.1 x.2) (b, 0)).comp
        (ContinuousLinearMap.inr ℝ B B) := by
    intro b
    have hd := ((hF.differentiable (by simp) (b, 0)).hasFDerivAt).comp (0 : B)
      (hasFDerivAt_prodMk_right b (0 : B))
    exact (sectionPullback Θ b).hasFDerivAt.unique hd
  have hc : ContDiff ℝ ∞ (fun b : B ↦
      (fderiv ℝ (fun x : B × B ↦ sectionPullback Θ x.1 x.2) (b, 0)).comp
        (ContinuousLinearMap.inr ℝ B B)) :=
    ((hF.fderiv_right (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_comp
      contDiff_const
  exact (funext hA : sectionPullback Θ = _) ▸ hc

/-! ### A form that is not equivariant -/

/-- The continuous linear map `(u, w) ↦ a⁻¹ w + a u` at the point `(b, a)` of `ℝ × ℝˣ`. -/
def scaledFormAt (p : ℝ × ℝˣ) : ℝ × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ ((p.2⁻¹ : ℝˣ) : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ (p.2 : ℝ)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The value of `scaledFormAt` at `(b, a)` on `(u, w)` is `a⁻¹ w + a u`. -/
theorem scaledFormAt_apply (p : ℝ × ℝˣ) (v : ℝ × ℝ) :
    scaledFormAt p v = ((p.2⁻¹ : ℝˣ) : ℝ) * v.2 + (p.2 : ℝ) * v.1 :=
  rfl

/-- The value of `scaledFormAt` at `(b, c)` on the vector `(0, c ξ)` is `ξ`. -/
theorem scaledFormAt_orbit (p : ℝ × ℝˣ) (ξ : ℝ) : scaledFormAt p (0, (p.2 : ℝ) * ξ) = ξ := by
  rw [scaledFormAt_apply]
  simp

/-- The one-form `(u, w) ↦ a⁻¹ w + a u` on the total space `ℝ × ℝˣ` of the trivial principal
bundle of the non-zero real numbers over the line. -/
def scaledForm : ∀ p : (trivial ℝ ℝˣ).E,
    TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  fun p ↦ scaledFormAt p

/-- The form `scaledForm` restricts to the Maurer–Cartan form on the fibres. -/
theorem scaledForm_orbit (p : (trivial ℝ ℝˣ).E) (ξ : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    scaledForm p (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (fun a : ℝˣ ↦ op a • p) 1 ξ) = ξ :=
  (congrArg (scaledFormAt p) (mfderiv_orbit_trivialUnits (B := ℝ) p ξ)).trans
    (scaledFormAt_orbit p ξ)

/-- Right multiplication by `1` conjugates the values of `scaledFormAt` by `1`. -/
theorem scaledFormAt_mul_one (p : ℝ × ℝˣ) (v : ℝ × ℝ) :
    scaledFormAt (p.1, p.2 * 1) (v.1, v.2 * ((1 : ℝˣ) : ℝ)) =
      (((1 : ℝˣ)⁻¹ : ℝˣ) : ℝ) * scaledFormAt p v * ((((1 : ℝˣ)⁻¹)⁻¹ : ℝˣ) : ℝ) := by
  rw [scaledFormAt_apply, scaledFormAt_apply]
  simp

/-- The form `scaledForm` satisfies the law of equivariance for the unit element of the group. -/
theorem scaledForm_smul_one (p : (trivial ℝ ℝˣ).E)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p) :
    scaledForm (op (1 : ℝˣ) • p) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun q : (trivial ℝ ℝˣ).E ↦ op (1 : ℝˣ) • q) p v) =
      LieGroup.adjoint 𝓘(ℝ, ℝ) ℝˣ (1 : ℝˣ)⁻¹ (scaledForm p v) :=
  (congrArg (scaledFormAt ((p : ℝ × ℝˣ).1, (p : ℝ × ℝˣ).2 * 1))
    (mfderiv_smul_trivialUnits (1 : ℝˣ) p v)).trans
      ((scaledFormAt_mul_one p v).trans
        (LieGroup.adjoint_units_apply (1 : ℝˣ)⁻¹ (scaledFormAt p v)).symm)

/-- The form `scaledForm` is smooth, as a function on the tangent bundle. -/
theorem contMDiff_scaledForm :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).tangent 𝓘(ℝ, ℝ) ∞
      (fun v : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (trivial ℝ ℝˣ).E ↦
        @id ℝ (scaledForm v.1 v.2)) := by
  have hΦ : ContDiff ℝ ∞ (fun y : ℝ × ℝ × (ℝ × ℝ) ↦ y.1 * y.2.2.2 + y.2.1 * y.2.2.1) :=
    (contDiff_fst.mul (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).add
      ((contDiff_fst.comp contDiff_snd).mul (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  have hψ : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ × (ℝ × ℝ)) ∞
      (fun x : (ℝ × ℝˣ) × (ℝ × ℝ) ↦ (((x.1.2⁻¹ : ℝˣ) : ℝ), (x.1.2 : ℝ), x.2)) :=
    (Units.contMDiff_val.comp (contMDiff_snd.comp contMDiff_fst).inv).prodMk_space
      ((Units.contMDiff_val.comp (contMDiff_snd.comp contMDiff_fst)).prodMk_space contMDiff_snd)
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).tangent
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun v : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (ℝ × ℝˣ) ↦
        ((v.1, v.2) : (ℝ × ℝˣ) × (ℝ × ℝ))) :=
    Manifold.contMDiff_tangentBundle_toProd (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (M := ℝ × ℝˣ)
      chartAt_prod_units_eq chartAt_prod_units_source
  have h2 := (contMDiff_iff_contDiff.2 hΦ).comp hψ
  have h3 := h2.comp h1
  exact h3

/-- The form `scaledForm` is not equivariant: its value at `(0, 2)` on the image `(1, 0)` of the
vector `(1, 0)` at `(0, 1)` under the action of `2` is `2`, and its value at `(0, 1)` on `(1, 0)`
is `1`, which the adjoint action of `2⁻¹` fixes. -/
theorem not_scaledForm_smul :
    ¬ ∀ (g : ℝˣ) (p : (trivial ℝ ℝˣ).E) (v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p),
      scaledForm (op g • p) (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (fun q : (trivial ℝ ℝˣ).E ↦ op g • q) p v) =
        LieGroup.adjoint 𝓘(ℝ, ℝ) ℝˣ g⁻¹ (scaledForm p v) := by
  intro h
  have h0 := h (Units.mk0 (2 : ℝ) two_ne_zero) ((0, 1) : ℝ × ℝˣ) ((1, 0) : ℝ × ℝ)
  have h1 : scaledFormAt ((0 : ℝ), (1 : ℝˣ) * Units.mk0 (2 : ℝ) two_ne_zero)
      ((1 : ℝ), (0 : ℝ) * ((Units.mk0 (2 : ℝ) two_ne_zero : ℝˣ) : ℝ)) = 2 :=
    (scaledFormAt_apply _ _).trans (by simp)
  have h2 : ((Units.mk0 (2 : ℝ) two_ne_zero)⁻¹ : ℝˣ) * scaledFormAt (0, 1) (1, 0) *
      ((((Units.mk0 (2 : ℝ) two_ne_zero)⁻¹)⁻¹ : ℝˣ) : ℝ) = 1 := by
    rw [scaledFormAt_apply]
    simp
  have h3 := (congrArg (scaledFormAt ((0 : ℝ), (1 : ℝˣ) * Units.mk0 (2 : ℝ) two_ne_zero))
    (mfderiv_smul_trivialUnits (Units.mk0 (2 : ℝ) two_ne_zero) ((0, 1) : ℝ × ℝˣ)
      ((1, 0) : ℝ × ℝ))).trans h1
  have h4 := (LieGroup.adjoint_units_apply (Units.mk0 (2 : ℝ) two_ne_zero)⁻¹
    (scaledFormAt (0, 1) (1, 0))).trans h2
  have h5 : (2 : ℝ) = 1 := h3.symm.trans ((congrArg (@id ℝ) h0).trans h4)
  norm_num at h5

/-! ### A bundle that is not smoothly locally trivial -/

/-- The cube `x ↦ x ^ 3`, as a homeomorphism of the real line. -/
def cubeHomeomorph : ℝ ≃ₜ ℝ :=
  ((Odd.strictMono_pow (R := ℝ) (n := 3) (by decide)).orderIsoOfSurjective (fun x : ℝ ↦ x ^ 3)
    ((continuous_pow 3).surjective (tendsto_pow_atTop (by norm_num))
      (by
        have h : Tendsto (fun x : ℝ ↦ -((-x) ^ 3)) atBot atBot :=
          tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num)).comp
            tendsto_neg_atBot_atTop)
        exact h.congr fun x ↦ by ring))).toHomeomorph

/-- The principal bundle of the non-zero real numbers over the line whose total space is the
product `ℝ × ℝˣ`, the group acting by right multiplication on the second factor, and whose
projection is `(x, a) ↦ x ^ 3`. -/
def cubeBundle : PrincipalBundle.{0} ℝˣ ℝ :=
  letI := rightMulAction ℝ ℝˣ
  { E := ℝ × ℝˣ
    continuousSMul :=
      ⟨(continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).mul (continuous_unop.comp continuous_fst))⟩
    proj := fun p ↦ p.1 ^ 3
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun b =>
      ⟨{ toOpenPartialHomeomorph :=
           (cubeHomeomorph.prodCongr (Homeomorph.refl ℝˣ)).toOpenPartialHomeomorph
         baseSet := univ
         open_baseSet := isOpen_univ
         source_eq := rfl
         target_eq := by simp
         proj_toFun := fun _ _ => rfl }, mem_univ b, fun _ _ _ => rfl⟩ }

/-- The total space of `cubeBundle` is the product manifold `ℝ × ℝˣ`. -/
instance cubeBundleChartedSpace : ChartedSpace (ModelProd ℝ ℝ) cubeBundle.E :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ ℝ) (ℝ × ℝˣ))

/-- The total space of `cubeBundle` is a smooth manifold. -/
instance cubeBundleIsManifold : IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ cubeBundle.E :=
  inferInstanceAs (IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (ℝ × ℝˣ))

/-- The projection `(x, a) ↦ x ^ 3` of `cubeBundle` is smooth. -/
theorem contMDiff_proj_cubeBundle :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ cubeBundle.proj :=
  ((contDiff_id.pow 3).contMDiff.comp (contMDiff_fst (M := ℝ) (N := ℝˣ)) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝˣ ↦ p.1 ^ 3)

/-- The bundle `cubeBundle` has a trivialisation over the whole base, `(x, a) ↦ (x ^ 3, a)`, that
carries the action to right multiplication and is smooth. -/
theorem exists_trivialization_cubeBundle (b : ℝ) :
    ∃ e : Trivialization ℝˣ cubeBundle.proj, b ∈ e.baseSet ∧
      (∀ p ∈ e.source, ∀ g : ℝˣ, (e (op g • p)).2 = (e p).2 * g) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ e e.source :=
  ⟨{ toOpenPartialHomeomorph :=
       (cubeHomeomorph.prodCongr (Homeomorph.refl ℝˣ)).toOpenPartialHomeomorph
     baseSet := univ
     open_baseSet := isOpen_univ
     source_eq := rfl
     target_eq := by simp
     proj_toFun := fun _ _ => rfl }, mem_univ b, fun _ _ _ => rfl,
    ((((contDiff_id.pow 3).contMDiff.comp (contMDiff_fst (M := ℝ) (N := ℝˣ))).prodMk
      contMDiff_snd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × ℝˣ ↦ (p.1 ^ 3, p.2))).contMDiffOn⟩

/-- The action of the non-zero real numbers on `cubeBundle` is smooth. -/
theorem contMDiff_smul_cubeBundle :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun x : cubeBundle.E × ℝˣ ↦ op x.2 • x.1 :=
  ((contMDiff_fst.comp contMDiff_fst).prodMk
    ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd) :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      fun x : (ℝ × ℝˣ) × ℝˣ ↦ (x.1.1, x.1.2 * x.2))

/-- The bundle `cubeBundle` has no smooth section near `0`: the first coordinate `f` of one
would be differentiable at `0` with `f x ^ 3 = x`. -/
theorem not_exists_section_cubeBundle :
    ¬ ∃ U ∈ 𝓝 (0 : ℝ), ∃ s : ℝ → cubeBundle.E,
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ s U ∧ ∀ x ∈ U, cubeBundle.proj (s x) = x := by
  rintro ⟨U, hU, s, hs, hsec⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ ↦ ((s x : ℝ × ℝˣ)).1) U :=
    (contMDiff_fst (M := ℝ) (N := ℝˣ)).comp_contMDiffOn hs
  have h2 : DifferentiableAt ℝ (fun x : ℝ ↦ ((s x : ℝ × ℝˣ)).1) 0 :=
    ((h1.contMDiffAt hU).mdifferentiableAt (by simp)).differentiableAt
  have h3 := h2.hasDerivAt.pow 3
  have h4 : (fun x : ℝ ↦ ((s x : ℝ × ℝˣ)).1 ^ 3) =ᶠ[𝓝 0] id :=
    Filter.eventually_of_mem hU hsec
  have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id (0 : ℝ))
  have h6 : ((s 0 : ℝ × ℝˣ)).1 ^ 3 = 0 := hsec 0 (mem_of_mem_nhds hU)
  rw [pow_eq_zero_iff (by norm_num)] at h6
  rw [h6] at h5
  norm_num at h5

end PrincipalBundle
