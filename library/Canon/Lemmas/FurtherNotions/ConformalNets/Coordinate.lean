/-
The scalars as a defect between the two-point net and the trivial net.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.TwistedTwoPoint
import Canon.Lemmas.VonNeumann.ConnesFusion.Construction
import Canon.Lemmas.VonNeumann.DiagonalTensor
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# The scalars as a defect from two points

The two-point net acts on the scalars by its first coordinate. This gives a defect to the trivial
net and one from it, and their fusion over the two-point net is the identity defect of the trivial
net.

## Main definitions

* `FurtherNotions.ConformalNets.Coordinate.toLine`, `FurtherNotions.ConformalNets.Coordinate.fromLine`: the
  two defects.
* `FurtherNotions.ConformalNets.Coordinate.fusion`: their fusion over the two-point net.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule ConformalNet ConformalNet.TwistedTwoPoint

open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets.Coordinate

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- An entry of a diagonal operator is bounded by its norm. -/
theorem norm_entry_le (i : Fin 2) (x : Plane.diag.toStarSubalgebra) :
    ‖Plane.entry i x‖ ≤ ‖(x : Plane.Space →L[ℂ] Plane.Space)‖ := by
  have h := (x : Plane.Space →L[ℂ] Plane.Space).le_opNorm (Plane.basisVector i)
  rw [Plane.diag_basisVector x.2, norm_smul] at h
  exact (by simpa using h : ‖Plane.mat (x : Plane.Space →L[ℂ] Plane.Space) i i‖ ≤ _)

/-- The first entry of a diagonal operator, as a scalar operator. -/
def firstEntry : NormalStarAlgHom Plane.diag scalar where
  toStarAlgHom := (StarAlgHom.ofId ℂ _).comp (Plane.entry 0)
  isNormal := isNormalMap_of_finiteDimensional (H := Plane.Space) (K := ℂ)
    (scalar.toStarSubalgebra.subtype.comp
      ((StarAlgHom.ofId ℂ _).comp (Plane.entry 0))).toAlgHom.toLinearMap fun x => by
      refine le_trans ?_ (norm_entry_le 0 x)
      show ‖algebraMap ℂ (ℂ →L[ℂ] ℂ) (Plane.entry 0 x)‖ ≤ _
      rw [Algebra.algebraMap_eq_smul_one]
      simp

/-- The action of the two-point net on the scalars by its first coordinate. -/
def entryMap : Plane.diag.toStarSubalgebra →ₗ[ℂ] scalar.toStarSubalgebra :=
  firstEntry.toStarAlgHom.toAlgHom.toLinearMap

/-- It preserves all operations. -/
theorem isOrientedHom_entryMap (p : Prop) :
    IsOrientedHom (M := ⟨Plane.Space, Plane.diag⟩) (N := scalarAlgebra) p entryMap where
  map_one := map_one firstEntry.toStarAlgHom
  map_star := map_star firstEntry.toStarAlgHom
  map_mul _ := map_mul firstEntry.toStarAlgHom
  map_mul_rev _ x y := (congrArg firstEntry (Plane.diag_mul_comm x y)).trans
    (map_mul firstEntry.toStarAlgHom y x)
  normal := firstEntry.isNormal

/-- The identity of the scalars. -/
theorem isOrientedHom_id (p : Prop) :
    IsOrientedHom (M := scalarAlgebra) (N := scalarAlgebra) p LinearMap.id :=
  ⟨rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ x y => scalarAlgebra_mul_comm x y,
    (NormalStarAlgHom.id scalar).isNormal⟩

/-- The scalars as a defect from the two-point net, which acts by its first coordinate, to the
trivial net. -/
def toLine : BicolouredNet twoPointNet Net.trivial where
  alg _ := scalarAlgebra
  map _ := LinearMap.id
  white _ := entryMap
  black _ := LinearMap.id
  map_oriented _ := isOrientedHom_id _
  white_oriented _ := isOrientedHom_entryMap _
  black_oriented _ := isOrientedHom_id _
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white _ _ _ := rfl
  map_black _ _ _ := rfl

/-- The same defect read from the trivial net to the two-point net. -/
def fromLine : BicolouredNet Net.trivial twoPointNet where
  alg _ := scalarAlgebra
  map _ := LinearMap.id
  white _ := LinearMap.id
  black _ := entryMap
  map_oriented _ := isOrientedHom_id _
  white_oriented _ := isOrientedHom_id _
  black_oriented _ := isOrientedHom_entryMap _
  map_injective _ _ _ h := h
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  white_comp _ _ _ := rfl
  black_comp _ _ _ := rfl
  map_white _ _ _ := rfl
  map_black _ _ _ := rfl

/-- The two-point net acting on the line by its first coordinate. -/
def lineAct : Plane.diag.toStarSubalgebra →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) := (act ℂ).comp firstEntry.toStarAlgHom

/-- It is normal. -/
theorem isNormalMap_lineAct : IsNormalMap fun x => lineAct x :=
  isNormalMap_comp (M := ⟨Plane.Space, Plane.diag⟩) (N := scalarAlgebra)
    (φ := fun x => firstEntry.toStarAlgHom x) (π := fun x => act ℂ x) firstEntry.isNormal
    (isNormalMap_act ℂ)

/-- Its values. -/
theorem lineAct_apply (x : Plane.diag.toStarSubalgebra) (c : ℂ) :
    lineAct x c = Plane.entry 0 x * c := by
  show algebraMap ℂ (ℂ →L[ℂ] ℂ) (Plane.entry 0 x) 1 • c = _
  rw [Algebra.algebraMap_eq_smul_one]
  simp

/-- Scalars commute. -/
theorem mul_comm_line (S T : ℂ →L[ℂ] ℂ) : S * T = T * S :=
  ContinuousLinearMap.ext_ring (by
    have h : ∀ (A : ℂ →L[ℂ] ℂ) (c : ℂ), A c = c * A 1 := fun A c => by
      simpa using A.map_smul c 1
    show S (T 1) = T (S 1)
    rw [h S, h T (S 1), mul_comm])

/-- The vacuum sector of the defect to the trivial net. -/
def toLineSector : Sector toLine toLine where
  space := ℂ
  white _ _ := lineAct
  black _ _ := act ℂ
  upper _ _ := act ℂ
  lower _ _ := act ℂ
  white_normal _ _ := isNormalMap_lineAct
  black_normal _ _ := isNormalMap_act ℂ
  upper_normal _ _ := isNormalMap_act ℂ
  lower_normal _ _ := isNormalMap_act ℂ
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ _ := rfl
  upper_black _ _ _ _ := rfl
  lower_white _ _ _ _ := rfl
  lower_black _ _ _ _ := rfl
  white_white_comm _ _ _ _ _ := mul_comm_line _ _
  black_black_comm _ _ _ _ _ := mul_comm_line _ _
  white_black_comm _ _ _ _ := mul_comm_line _ _
  white_upper_comm _ _ _ _ _ := mul_comm_line _ _
  black_upper_comm _ _ _ _ _ := mul_comm_line _ _
  white_lower_comm _ _ _ _ _ := mul_comm_line _ _
  black_lower_comm _ _ _ _ _ := mul_comm_line _ _
  upper_lower_comm _ _ _ _ _ _ := mul_comm_line _ _

/-- The vacuum sector of the defect from the trivial net. -/
def fromLineSector : Sector fromLine fromLine where
  space := ℂ
  white _ _ := act ℂ
  black _ _ := lineAct
  upper _ _ := act ℂ
  lower _ _ := act ℂ
  white_normal _ _ := isNormalMap_act ℂ
  black_normal _ _ := isNormalMap_lineAct
  upper_normal _ _ := isNormalMap_act ℂ
  lower_normal _ _ := isNormalMap_act ℂ
  white_incl _ _ _ _ _ := rfl
  black_incl _ _ _ _ _ := rfl
  upper_incl _ _ _ _ _ := rfl
  lower_incl _ _ _ _ _ := rfl
  upper_white _ _ _ _ := rfl
  upper_black _ _ _ _ := rfl
  lower_white _ _ _ _ := rfl
  lower_black _ _ _ _ := rfl
  white_white_comm _ _ _ _ _ := mul_comm_line _ _
  black_black_comm _ _ _ _ _ := mul_comm_line _ _
  white_black_comm _ _ _ _ := mul_comm_line _ _
  white_upper_comm _ _ _ _ _ := mul_comm_line _ _
  black_upper_comm _ _ _ _ _ := mul_comm_line _ _
  white_lower_comm _ _ _ _ _ := mul_comm_line _ _
  black_lower_comm _ _ _ _ _ := mul_comm_line _ _
  upper_lower_comm _ _ _ _ _ _ := mul_comm_line _ _

/-- It is a vacuum sector. -/
theorem isVacuum_toLineSector : toLineSector.IsVacuum :=
  ⟨standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- It is a vacuum sector. -/
theorem isVacuum_fromLineSector : fromLineSector.IsVacuum :=
  ⟨standard, LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The value of a scalar operator. -/
def coeff (x : scalar.toStarSubalgebra) : ℂ := (x : ℂ →L[ℂ] ℂ) 1

/-- The standard form of the two-point net on an interval. -/
def pairStandard (K : Interval) : StandardForm (twoPointNet.alg K).alg := Plane.diagStandard

/-- The first coordinate of a vector is a bounded vector for the action of the two-point net. -/
def coordinate : (pairStandard gluingInterval).boundedVectors fromLineSector.firstBimodule :=
  ⟨(EuclideanSpace.proj 0 : Plane.Space →L[ℂ] ℂ), StandardForm.mem_boundedVectors.2 fun y =>
    ContinuousLinearMap.ext fun (v : Plane.Space) =>
      (Plane.diag_apply y.2 v 0).trans (lineAct_apply y (v 0)).symm⟩

/-- Its elementary tensor with the unit does not vanish. -/
theorem tmul_coordinate_ne_zero (R : RelativeTensorProduct (pairStandard gluingInterval)
    fromLineSector.firstBimodule toLineSector.secondBimodule) :
    R.tmul coordinate (1 : ℂ) ≠ 0 := fun h0 => by
  have h := R.inner_tmul coordinate coordinate (1 : ℂ) (1 : ℂ)
  rw [h0, inner_zero_left] at h
  let n : Plane.diag.toStarSubalgebra := StandardForm.innerN coordinate coordinate
  let f : Plane.Space →L[ℂ] ℂ := EuclideanSpace.proj 0
  have hn : (n : Plane.Space →L[ℂ] Plane.Space) = ContinuousLinearMap.adjoint f ∘L f :=
    StandardForm.rep_innerN coordinate coordinate
  have h1 : (0 : ℂ) = ⟪(1 : ℂ), lineAct n 1⟫_ℂ := h
  have h2 : ⟪Plane.basisVector 0, n.1 (Plane.basisVector 0)⟫_ℂ = 1 := by
    rw [hn, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simp [f]
  rw [Plane.diag_basisVector n.2, inner_smul_right] at h2
  rw [lineAct_apply, show Plane.entry 0 n = 1 from
    (by simpa using h2 : Plane.mat (n : Plane.Space →L[ℂ] Plane.Space) 0 0 = 1)] at h1
  simp at h1

/-- **Over the two-point net** the two defects compose to the identity defect of the trivial net. -/
def fusion : BicolouredNet.Fusion fromLine toLine (BicolouredNet.identity Net.trivial) where
  left _ := NormalStarAlgHom.id _
  right _ := NormalStarAlgHom.id _
  left_natural _ _ _ _ := rfl
  right_natural _ _ _ _ := rfl
  left_white _ _ _ _ := rfl
  right_black _ _ _ _ := rfl
  generate _ := by
    refine ⟨?_, fun Q hQ z hz => hQ (Or.inl ⟨⟨z, hz⟩, rfl⟩)⟩
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) <;> exact x.2
  realised := by
    obtain ⟨R⟩ := (pairStandard gluingInterval).nonempty_relativeTensorProduct
      fromLineSector.firstBimodule toLineSector.secondBimodule
    refine ⟨fromLineSector, toLineSector, isVacuum_fromLineSector, isVacuum_toLineSector,
      ⟨pairStandard _, R⟩, act R.toBimodule.space, ?_, isNormalMap_act _, fun x ξ ξ' η h => ?_,
      fun y ξ η => ?_⟩
    · intro x y h
      have hxy : coeff x • R.tmul coordinate (1 : ℂ) = coeff y • R.tmul coordinate (1 : ℂ) :=
        congrArg (fun T : R.toBimodule.space →L[ℂ] R.toBimodule.space =>
          T (R.tmul coordinate (1 : ℂ))) h
      exact (eq_smul_one x).trans ((congrArg (fun c : ℂ => c • (1 : scalar.toStarSubalgebra))
        (smul_left_injective ℂ (tmul_coordinate_ne_zero R) hxy)).trans (eq_smul_one y).symm)
    · exact (R.smul_tmul (coeff x) ξ η).symm.trans
        (congrArg (fun ζ => R.tmul ζ η) (Subtype.ext h.symm))
    · exact (R.tmul_smul (coeff y) ξ η).symm

end FurtherNotions.ConformalNets.Coordinate
