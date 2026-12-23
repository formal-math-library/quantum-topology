/-
Homogeneous bases of the small examples of Lie superalgebras.
-/
import Canon.LieSuper.HomogeneousBasis
import Canon.Lemmas.LieSuper.SmallExamples

/-!
# Homogeneous bases of small Lie superalgebras

The standard basis of the rotation algebra `ℚ³`, a Lie algebra, is a homogeneous basis all of
whose vectors are even; the standard basis of the odd plane is one all of whose vectors are odd.
-/

namespace LieSuperalgebraB

namespace Witness

/-- The standard basis of the rotation algebra `ℚ³`, a Lie algebra: all vectors are even. -/
noncomputable def rotationBasis : rotation.HomogeneousBasis (Fin 3) where
  basis := Pi.basisFun ℚ (Fin 3)
  degree _ := 0
  mem_part _ := mem_evenPart_zero _

/-- The vectors of the homogeneous basis of the rotation algebra. -/
theorem rotationBasis_basis : rotationBasis.basis = Pi.basisFun ℚ (Fin 3) :=
  rfl

/-- The degrees of the homogeneous basis of the rotation algebra. -/
theorem rotationBasis_degree (i : Fin 3) : rotationBasis.degree i = 0 :=
  rfl

/-- The standard basis of the odd plane: both vectors are odd. -/
noncomputable def oddPlaneBasis : oddPlane.HomogeneousBasis (Fin 2) where
  basis := Module.Basis.finTwoProd ℚ
  degree _ := 1
  mem_part _ := mem_oddPlane_part_one _

/-- The vectors of the homogeneous basis of the odd plane. -/
theorem oddPlaneBasis_basis : oddPlaneBasis.basis = Module.Basis.finTwoProd ℚ :=
  rfl

end Witness

end LieSuperalgebraB
