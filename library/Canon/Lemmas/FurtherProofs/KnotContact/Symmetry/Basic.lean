/-
Isometries of space that carry one knot to another, and their action on the data of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Problem

/-!
# Isometries between knots

A linear isometry of space that carries one knot to another acts on points and covectors, on almost
complex structures, on chords and on discs.  It acts on the complex frame by an automorphism of
`ℂ³` and on the frame of the boundary condition by signs.

## Main definitions

* `KnotContact.complexAction f`: a linear isometry of space on `ℂ³`.
* `KnotContact.KnotIsometry K K'`: the isometries, `KnotContact.KnotSymmetry K`: the symmetries.
* `KnotContact.KnotIsometry.carry`, `KnotContact.KnotIsometry.chord`: the action on almost complex
  structures and on chords.
* `KnotContact.KnotIsometry.coordinates`, `KnotContact.KnotIsometry.frameSigns`: the action on the
  two frames.
* `KnotContact.DiscProblem.conj`, `KnotContact.EndOperator.conj`: linear problems in other frames.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The action of a linear isometry of space on `ℂ³`. -/
def complexAction (f : Space ≃ₗᵢ[ℝ] Space) : Vec ≃L[ℂ] Vec :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let A (f : Space ≃ₗᵢ[ℝ] Space) : Matrix (Fin 3) (Fin 3) ℂ :=
    (LinearMap.toMatrix b b f.toLinearEquiv).map (algebraMap ℝ ℂ)
  have h (f : Space ≃ₗᵢ[ℝ] Space) : A f.symm * A f = 1 := by
    have h1 : (f.symm.toLinearEquiv : Space →ₗ[ℝ] Space) ∘ₗ f.toLinearEquiv = .id :=
      LinearMap.ext f.symm_apply_apply
    rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp, h1, LinearMap.toMatrix_id, Matrix.map_one] <;>
      simp
  (Matrix.toLin'OfInv (h f) (h f.symm)).toContinuousLinearEquiv

/-- An isometry by its matrix. -/
theorem isometry_apply (f : Space ≃ₗᵢ[ℝ] Space) (v : Space) (i : Fin 3) :
    f v i = ∑ j, f (EuclideanSpace.single j 1) i * v j := by
  have h : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [h]
  simp [mul_comm]

/-- The action on `ℂ³` is by the same matrix. -/
theorem complexAction_apply (f : Space ≃ₗᵢ[ℝ] Space) (v : Vec) (i : Fin 3) :
    complexAction f v i = ∑ j, (f (EuclideanSpace.single j 1) i : ℂ) * v j := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  change ∑ j, algebraMap ℝ ℂ (LinearMap.toMatrix b b f.toLinearEquiv i j) * v j = _
  simp [LinearMap.toMatrix_apply, b]

/-- The actions compose. -/
theorem complexAction_comp {f g h : Space ≃ₗᵢ[ℝ] Space} (e : ∀ v, h v = g (f v)) :
    complexAction h = (complexAction f).trans (complexAction g) := by
  ext v i
  change complexAction h v i = complexAction g (complexAction f v) i
  simp only [complexAction_apply, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [isometry_apply, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [Complex.ofReal_mul, mul_assoc]

/-- A linear isometry of space that carries the knot `K` to the knot `K'`.  The parameter changes by
`s ↦ slope * s + shift`. -/
structure KnotIsometry (K K' : SpaceKnot) where
  /-- The isometry. -/
  map : Space ≃ₗᵢ[ℝ] Space
  /-- It is `1` or `-1` as the isometry keeps or reverses the orientation of space. -/
  sign : ℝˣ
  sign_mul_self : sign * sign = 1
  map_cross : ∀ v w, cross (map v) (map w) = sign • map (cross v w)
  /-- It is `1` or `-1` as the isometry keeps or reverses the orientation of the knots. -/
  slope : ℝˣ
  slope_mul_self : slope * slope = 1
  /-- The parameter of the image of the point with parameter zero. -/
  shift : ℝ
  map_knot : ∀ s, map (K 0 s) = K' 0 (slope * s + shift)

/-- A linear isometry of space that carries a knot to itself. -/
abbrev KnotSymmetry (K : SpaceKnot) : Type :=
  KnotIsometry K K

namespace KnotIsometry

variable {K K' : SpaceKnot} (σ : KnotIsometry K K')

/-- The action on points and covectors. -/
def lift : Phase ≃L[ℝ] Phase :=
  σ.map.toContinuousLinearEquiv.prodCongr σ.map.toContinuousLinearEquiv

/-- The action on almost complex structures. -/
def carry (J : Phase → Phase →L[ℝ] Phase) (x : Phase) : Phase →L[ℝ] Phase :=
  (σ.lift : Phase →L[ℝ] Phase).comp
    ((J (σ.lift.symm x)).comp (σ.lift.symm : Phase →L[ℝ] Phase))

theorem map_deriv (s : ℝ) :
    σ.map (deriv (K 0) s) = (σ.slope : ℝ) • deriv (K' 0) (σ.slope * s + σ.shift) := by
  have h1 : deriv (fun t => σ.map (K 0 t)) s = σ.map (deriv (K 0) s) :=
    congrArg (fun L : ℝ →L[ℝ] Space => L 1) σ.map.toContinuousLinearEquiv.comp_fderiv
  have h2 := deriv_comp_mul_left (σ.slope : ℝ) (fun t => K' 0 (t + σ.shift)) s
  rw [← h1, funext σ.map_knot, h2, deriv_comp_add_const]

theorem lift_mem_unitConormal {x : Phase} (hx : x ∈ unitConormal K) :
    σ.lift x ∈ unitConormal K' := by
  obtain ⟨s, h1, h2, h3⟩ := hx
  refine ⟨σ.slope * s + σ.shift, ?_, ?_, ?_⟩
  · rw [← σ.map_knot, h1]
    rfl
  · exact (σ.map.norm_map x.2).trans h2
  · have h := σ.map.inner_map_map x.2 (deriv (K 0) s)
    rw [h3, map_deriv, real_inner_smul_right] at h
    exact (mul_eq_zero.1 h).resolve_left σ.slope.ne_zero

/-- The action on chords. -/
def chord (c : ReebChord K) : ReebChord K' where
  start := σ.lift c.start
  length := c.length
  length_pos := c.length_pos
  start_mem := σ.lift_mem_unitConormal c.start_mem
  finish_mem := by
    have h : reebFlow c.length (σ.lift c.start) = σ.lift c.finish :=
      Prod.ext (by simp [reebFlow, lift, ReebChord.finish]) rfl
    exact h ▸ σ.lift_mem_unitConormal c.finish_mem

/-- The action on the complex frame of the horizontal vectors. -/
def coordinates : Vec ≃L[ℂ] Vec :=
  complexAction σ.map

/-- The signs by which it acts on the frame of the cone over the conormal torus. -/
def frameSigns : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  .piCongrRight fun i =>
    ContinuousLinearEquiv.unitsEquivAut ℝ (![σ.slope, σ.slope * σ.sign, 1] i)

end KnotIsometry

variable (R : Vec ≃L[ℂ] Vec) (E : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ))

/-- An operator with one end in other frames. -/
def EndOperator.conj (C : EndOperator) : EndOperator :=
  ⟨fun s => ((R : Vec →L[ℂ] Vec).restrictScalars ℝ).comp
      ((C.frame s).comp (E : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)),
    fun z => ((R : Vec →L[ℂ] Vec).restrictScalars ℝ).comp
      ((C.potential z).comp ((R.symm : Vec →L[ℂ] Vec).restrictScalars ℝ)),
    C.index, fun i ξ => C.forms i fun z => R.symm (ξ z)⟩

/-- The linear problem of a disc in other frames. -/
def DiscProblem.conj (P : DiscProblem) : DiscProblem where
  arity := P.arity
  puncture := P.puncture
  frame s := ((R : Vec →L[ℂ] Vec).restrictScalars ℝ).comp
    ((P.frame s).comp (E : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ))
  potential z := ((R : Vec →L[ℂ] Vec).restrictScalars ℝ).comp
    ((P.potential z).comp ((R.symm : Vec →L[ℂ] Vec).restrictScalars ℝ))
  radial := R P.radial
  unknowns := P.unknowns
  image j z := R (P.image j z)

end KnotContact

end
