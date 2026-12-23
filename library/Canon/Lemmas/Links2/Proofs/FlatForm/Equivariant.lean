/-
Forms with values in the Lie algebra of `SL(2, ℂ)`, in the coordinates of the upper half-space and
as forms on hyperbolic 3-space.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Links2.FlatForm.HalfSpaceChart
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.ChartMap
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HalfMeasure
import Canon.Published2.FlatForm.Equivariant

/-!
# Equivariant forms on hyperbolic 3-space

The proof of the rigidity of hyperbolic structures takes forms with values in the Lie algebra of
`SL(2, ℂ)` as functions of the coordinates `(x, y, t)`. The official forms are those on the manifold
of the points `(z, t)`. Every form of the second kind comes from one of the first kind, and the two
conditions that it is equivariant under a group of isometries are equivalent.

## Main results

* `Published2.Links.FlatForm.toForm`: the form on hyperbolic 3-space with given coordinates.
* `Published2.Links.FlatForm.isEquivariant_iff`: the two notions of an equivariant form.
-/

noncomputable section

open Canon Hyperbolic Topology
open Canon.EquivariantForm (Form Space chartMap upperHalf fibreNormSq)
open scoped Manifold

namespace Published2.Links.FlatForm

attribute [local instance] FlatForm.halfSpaceChart

/-- The coordinates `(x + i y, t) ↦ (x, y, t)`. -/
def real : (ℂ × ℝ) ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1.re, q.1.im, q.2]
      invFun := fun v => (⟨v 0, v 1⟩, v 2)
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun r q => by ext i; fin_cases i <;> simp
      left_inv := fun q => rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }

theorem real_apply (q : ℂ × ℝ) : real q = !₂[q.1.re, q.1.im, q.2] := rfl

/-- The coordinates `(a, b, c)` of a matrix `X` of the Lie algebra, rescaled to `(√2 a, b, c)`. Then
the squared norm is the trace of `X Xᴴ`, which is invariant under the unitary matrices. -/
def rescale : Sl2 ≃L[ℝ] Sl2 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X => !₂[√2 * X 0, X 1, X 2]
      invFun := fun X => !₂[(√2)⁻¹ * X 0, X 1, X 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r q => by ext i; fin_cases i <;> simp; ring
      left_inv := fun X => by ext i; fin_cases i <;> simp
      right_inv := fun X => by ext i; fin_cases i <;> simp }

/-- The norm of the proof on the Lie algebra is the one of the rescaled coordinates. -/
theorem norm_sq_rescale (X : Sl2) : ‖rescale X‖ ^ 2 = fibreNormSq X := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change ‖√2 * X 0‖ ^ 2 + _ + _ = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt zero_le_two]
  rfl

/-- The action of the isometries of hyperbolic 3-space on the Lie algebra, in the rescaled
coordinates. -/
def adjointRep : (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) →* Sl2 →L[ℝ] Sl2 where
  toFun γ := rescale ∘L Sl2.adjoint (isometryGroupEquiv γ) ∘L rescale.symm
  map_one' := by
    ext X
    simp [Sl2.adjoint_one]
  map_mul' γ δ := by
    ext X
    simp [Sl2.adjoint_mul]

theorem adjointRep_rescale (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) (X : Sl2) :
    adjointRep γ (rescale X) = rescale (Sl2.adjoint (isometryGroupEquiv γ) X) :=
  congrArg (fun Y => rescale (Sl2.adjoint (isometryGroupEquiv γ) Y)) (rescale.symm_apply_apply X)

variable {q : ℕ}

/-- A form in coordinates as a form on hyperbolic 3-space. -/
def toForm (α : Form q) (x : Hyperbolic.UpperHalfSpace) :
    TangentSpace 𝓘(ℝ, ℂ × ℝ) x [⋀^Fin q]→L[ℝ] Sl2 :=
  rescale.toContinuousLinearMap.compContinuousAlternatingMap
    ((α x.toOther.toEuclidean).compContinuousLinearMap real.toContinuousLinearMap)

/-- Every form on hyperbolic 3-space comes from one in coordinates. -/
theorem toForm_surjective : Function.Surjective (toForm (q := q)) := by
  intro η
  let η' : Hyperbolic.UpperHalfSpace → (ℂ × ℝ) [⋀^Fin q]→L[ℝ] Sl2 := η
  refine ⟨fun v => rescale.symm.toContinuousLinearMap.compContinuousAlternatingMap
    ((η' (Hyperbolic.UpperHalfSpace.toOther.symm
      (UpperHalfSpace3.euclideanChart.symm v))).compContinuousLinearMap
        real.symm.toContinuousLinearMap), funext fun x => ContinuousAlternatingMap.ext fun u => ?_⟩
  refine (rescale.apply_symm_apply _).trans ?_
  rw [UpperHalfSpace3.euclideanChart_symm_toEuclidean, IsometryEquiv.symm_apply_apply]
  exact congrArg (η' x) (funext fun i => real.symm_apply_apply (u i))

/-- The derivative of an isometry of hyperbolic 3-space in the coordinates. -/
theorem mfderiv_isometry (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (x : Hyperbolic.UpperHalfSpace) (u : TangentSpace 𝓘(ℝ, ℂ × ℝ) x) :
    real (mfderiv 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) γ x u) =
      fderiv ℝ (chartMap (isometryGroupEquiv γ)) x.toOther.toEuclidean (real u) := by
  set D := fderiv ℝ (chartMap (isometryGroupEquiv γ)) (real x.coords) with hD
  have h1 : HasFDerivAt (chartMap (isometryGroupEquiv γ)) D (real x.coords) :=
    (((Canon.EquivariantForm.contDiffOn_chartMap _).contDiffAt (isOpen_upperHalf.mem_nhds
      x.t_pos)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y => real.symm (chartMap (isometryGroupEquiv γ) (real y)))
      (real.symm.toContinuousLinearMap ∘L D ∘L real.toContinuousLinearMap) x.coords :=
    real.symm.hasFDerivAt.comp x.coords (h1.comp x.coords real.hasFDerivAt)
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) γ x
      (real.symm.toContinuousLinearMap ∘L D ∘L real.toContinuousLinearMap) := by
    refine ⟨γ.continuous.continuousAt, (h2.congr_of_eventuallyEq ?_).hasFDerivWithinAt⟩
    have hx : Set.range Hyperbolic.UpperHalfSpace.coords ∈ 𝓝 x.coords :=
      Hyperbolic.UpperHalfSpace.isOpenEmbedding_coords.isOpen_range.mem_nhds ⟨x, rfl⟩
    filter_upwards [hx]
    rintro _ ⟨y, rfl⟩
    have hy : (extChartAt 𝓘(ℝ, ℂ × ℝ) x).symm y.coords = y :=
      (extChartAt 𝓘(ℝ, ℂ × ℝ) x).left_inv (by
        rw [extChartAt_source]
        exact Set.mem_univ y)
    refine (congrArg (fun z => (γ z).coords) hy).trans (real.injective ?_)
    refine Eq.trans ?_ (real.apply_symm_apply _).symm
    refine Eq.trans ?_ (Canon.EquivariantForm.chartMap_toEuclidean _ y.toOther).symm
    rw [isometryGroupEquiv_apply]
    rfl
  rw [h3.mfderiv]
  exact real.apply_symm_apply _

/-- **Equivariant forms**: a form in coordinates is equivariant under a group of isometries in the
sense of the proof (`Canon.EquivariantForm.IsEquivariant`) if and only if the form on hyperbolic
3-space is equivariant in the official sense (`Published2.FlatForm.IsEquivariant`), for all forms
and for every group that acts by isometries. -/
theorem isEquivariant_iff {G : Type*} [Group G] [MulAction G Hyperbolic.UpperHalfSpace]
    (φ : G →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)) (hφ : ∀ g x, g • x = φ g x)
    (α : Form q) : Canon.EquivariantForm.IsEquivariant (otherGroup φ.range) α ↔
      Published2.FlatForm.IsEquivariant 𝓘(ℝ, ℂ × ℝ) (adjointRep.comp φ) (toForm α) := by
  have h1 (g : G) (x : Hyperbolic.UpperHalfSpace) (u : Fin q → TangentSpace 𝓘(ℝ, ℂ × ℝ) x) :
      DifferentialForm.pullback 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (g • ·) (toForm α) x u =
        rescale (α (chartMap (isometryGroupEquiv (φ g)) x.toOther.toEuclidean) fun j =>
          fderiv ℝ (chartMap (isometryGroupEquiv (φ g))) x.toOther.toEuclidean (real (u j))) := by
    have hg : (g • · : Hyperbolic.UpperHalfSpace → Hyperbolic.UpperHalfSpace) = φ g := funext (hφ g)
    rw [hg, Canon.EquivariantForm.chartMap_toEuclidean, isometryGroupEquiv_apply]
    exact congrArg (fun w => rescale (α _ w)) (funext fun j => mfderiv_isometry (φ g) x (u j))
  have h2 (g : G) (x : Hyperbolic.UpperHalfSpace) (u : Fin q → TangentSpace 𝓘(ℝ, ℂ × ℝ) x) :
      (adjointRep (φ g)).compContinuousAlternatingMap (toForm α x) u =
        rescale (Sl2.adjoint (isometryGroupEquiv (φ g))
          (α x.toOther.toEuclidean fun i => real (u i))) :=
    adjointRep_rescale (φ g) _
  constructor
  · intro h g x
    ext1 u
    refine (h1 g x u).trans (Eq.trans (congrArg rescale ?_) (h2 g x u).symm)
    exact h ⟨isometryGroupEquiv (φ g), φ g, ⟨g, rfl⟩, rfl⟩ _ x.t_pos _
  · rintro h ⟨_, _, ⟨g, rfl⟩, rfl⟩ v hv u
    obtain ⟨p, rfl⟩ := Canon.EquivariantForm.exists_toEuclidean_eq hv
    obtain ⟨x, rfl⟩ := Hyperbolic.UpperHalfSpace.toOther.surjective p
    have := rescale.injective ((h1 g x fun j => real.symm (u j)).symm.trans
      ((congrArg (fun A => A fun j => real.symm (u j)) (h g x)).trans (h2 g x _)))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at this
    exact this

end Published2.Links.FlatForm

end
