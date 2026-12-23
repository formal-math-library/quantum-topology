/-
Maps between the trivial principal bundles of a group of units over normed spaces that cover a
continuous linear map of the bases, and the pull-back of one-forms along them.
-/
import Canon.Lemmas.Gauge.TrivialUnitsBundle

/-!
# Maps of trivial bundles of units over a linear map of the bases

Let `R` be a complete normed algebra over the real numbers and `ℓ : B → B'` a continuous linear
map of normed spaces.  The map `(b, a) ↦ (ℓ b, a)` from `B × Rˣ` to `B' × Rˣ` is a smooth map of
the trivial principal bundles of the units, it commutes with the action of the units, and it
pulls the form `unitsForm A'` back to `unitsForm A` for `A b = A' (ℓ b) ∘ ℓ`.

* `PrincipalBundle.baseChange ℓ`: the map `(b, a) ↦ (ℓ b, a)`.
* `PrincipalBundle.contMDiff_baseChange`, `PrincipalBundle.mfderiv_baseChange`: it is smooth, with
  derivative `(u, w) ↦ (ℓ u, w)`.
* `PrincipalBundle.unitsForm_baseChange`: the pull-back of `unitsForm A'` along it.
* `PrincipalBundle.euclideanInclusion`, `PrincipalBundle.formFour`, `PrincipalBundle.formThree`:
  the inclusion of `ℝ³` into `ℝ⁴` as the hyperplane `y = 0`, the form `y dx₀ + x₁ dx₂` on `ℝ⁴`
  and its restriction `x₁ dx₂` to `ℝ³`, which is smooth and not zero.
-/

open Bundle MulOpposite Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PrincipalBundle

variable {B B' : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The map `(b, a) ↦ (ℓ b, a)` of the trivial bundles of the units over a continuous linear map
`ℓ` of the bases. -/
def baseChange (ℓ : B →L[ℝ] B') : (trivial B Rˣ).E → (trivial B' Rˣ).E :=
  fun p : B × Rˣ ↦ ((ℓ p.1, p.2) : B' × Rˣ)

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
/-- The map `baseChange ℓ` covers `ℓ`. -/
theorem proj_baseChange (ℓ : B →L[ℝ] B') (p : (trivial B Rˣ).E) :
    (trivial B' Rˣ).proj (baseChange ℓ p) = ℓ ((trivial B Rˣ).proj p) :=
  rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
/-- The map `baseChange ℓ` commutes with the action of the units. -/
theorem baseChange_smul (ℓ : B →L[ℝ] B') (g : Rˣ) (p : (trivial B Rˣ).E) :
    baseChange ℓ (op g • p) = op g • baseChange ℓ p :=
  rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
/-- The map `baseChange ℓ` over the identity of the base is the identity. -/
theorem baseChange_id : baseChange (R := R) (ContinuousLinearMap.id ℝ B) = id :=
  rfl

/-- The map `baseChange ℓ` is smooth. -/
theorem contMDiff_baseChange (ℓ : B →L[ℝ] B') :
    ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B').prod 𝓘(ℝ, R)) ∞
      (baseChange (R := R) ℓ) :=
  ((ℓ.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd :
    ContMDiff (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B').prod 𝓘(ℝ, R)) ∞
      fun p : B × Rˣ ↦ ((ℓ p.1, p.2) : B' × Rˣ))

/-- On the product `B × Rˣ`, the map `(b, a) ↦ (ℓ b, a)` has the derivative
`(u, w) ↦ (ℓ u, w)`. -/
theorem mfderiv_prodMap_units (ℓ : B →L[ℝ] B') (p : B × Rˣ) (v : B × R) :
    (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B').prod 𝓘(ℝ, R))
      (fun q : B × Rˣ ↦ ((ℓ q.1, q.2) : B' × Rˣ)) p v : B' × R) = (ℓ v.1, v.2) := by
  have h1 : HasMFDerivAt (𝓘(ℝ, B).prod 𝓘(ℝ, R)) 𝓘(ℝ, B') (fun q : B × Rˣ ↦ ℓ q.1) p
      (ℓ.comp (ContinuousLinearMap.fst ℝ B R)) :=
    (ℓ.hasFDerivAt.hasMFDerivAt).comp p (hasMFDerivAt_fst p)
  have h2 := h1.prodMk (hasMFDerivAt_snd (I := 𝓘(ℝ, B)) (I' := 𝓘(ℝ, R)) p)
  rw [h2.mfderiv]
  rfl

/-- The derivative of `baseChange ℓ` is `(u, w) ↦ (ℓ u, w)`. -/
theorem mfderiv_baseChange (ℓ : B →L[ℝ] B') (p : (trivial B Rˣ).E) (v : B × R) :
    (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B').prod 𝓘(ℝ, R)) (baseChange ℓ) p v : B' × R) =
      (ℓ v.1, v.2) :=
  mfderiv_prodMap_units ℓ p v

/-- The form `unitsForm A'` pulls back along `baseChange ℓ` to the form `unitsForm A` for
`A b = A' (ℓ b) ∘ ℓ`. -/
theorem unitsForm_baseChange (A' : B' → B' →L[ℝ] R) (ℓ : B →L[ℝ] B') (p : (trivial B Rˣ).E)
    (v : TangentSpace (𝓘(ℝ, B).prod 𝓘(ℝ, R)) p) :
    unitsForm (fun b ↦ (A' (ℓ b)).comp ℓ) p v =
      unitsForm A' (baseChange ℓ p)
        (mfderiv (𝓘(ℝ, B).prod 𝓘(ℝ, R)) (𝓘(ℝ, B').prod 𝓘(ℝ, R)) (baseChange ℓ) p v) :=
  (congrArg (unitsFormAt A' (ℓ (p : B × Rˣ).1, (p : B × Rˣ).2))
    (mfderiv_baseChange ℓ p v)).symm

/-! ### Three-space inside four-space -/

/-- The inclusion `(x₀, x₁, x₂) ↦ (x₀, x₁, x₂, 0)` of `ℝ³` into `ℝ⁴`. -/
def euclideanInclusion : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun k : Fin 4 ↦ if h : (k : ℕ) < 3 then x ⟨k, h⟩ else 0
      map_add' := fun x y ↦ by
        ext k
        by_cases h : (k : ℕ) < 3 <;> simp [h]
      map_smul' := fun c x ↦ by
        ext k
        by_cases h : (k : ℕ) < 3 <;> simp [h] }

/-- The coordinates of the image of a point under the inclusion of `ℝ³` into `ℝ⁴`. -/
theorem euclideanInclusion_apply (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 4) :
    euclideanInclusion x k = if h : (k : ℕ) < 3 then x ⟨k, h⟩ else 0 :=
  rfl

/-- The one-form `y dx₀ + x₁ dx₂` on `ℝ⁴`, with coordinates `(x₀, x₁, x₂, y)`. -/
def formFour (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  x 3 • EuclideanSpace.proj 0 + x 1 • EuclideanSpace.proj 2

/-- The one-form `x₁ dx₂` on `ℝ³`. -/
def formThree (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  x 1 • EuclideanSpace.proj 2

/-- The form `y dx₀ + x₁ dx₂` is smooth. -/
theorem contDiff_formFour : ContDiff ℝ ∞ formFour :=
  (((EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.smul
    contDiff_const).add ((EuclideanSpace.proj (1 : Fin 4) :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.smul contDiff_const) :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) ↦
      (EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) +
      (EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x •
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))

/-- The form `y dx₀ + x₁ dx₂` on `ℝ⁴` restricts to the form `x₁ dx₂` on `ℝ³`. -/
theorem formFour_comp_euclideanInclusion :
    (fun b ↦ (formFour (euclideanInclusion b)).comp euclideanInclusion) = formThree := by
  funext b
  ext u
  simp [formFour, formThree, euclideanInclusion_apply]

/-- The form `x₁ dx₂` is smooth. -/
theorem contDiff_formThree : ContDiff ℝ ∞ formThree :=
  formFour_comp_euclideanInclusion ▸
    (contDiff_formFour.comp euclideanInclusion.contDiff).clm_comp contDiff_const

/-- The form `x₁ dx₂` on `ℝ³` is not zero: its value at `(0, 1, 0)` on `(0, 0, 1)` is `1`. -/
theorem formThree_ne_zero : formThree ≠ 0 := by
  intro h
  have h1 := congrArg (fun A ↦ A (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)) h
  simp [formThree] at h1

end PrincipalBundle
