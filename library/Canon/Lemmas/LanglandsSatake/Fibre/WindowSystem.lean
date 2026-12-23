/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSpaces
import Canon.Lemmas.LanglandsSatake.Fibre.PointProductsInstance
import Canon.Lemmas.LanglandsSatake.Fibre.WindowBottom
import Canon.Lemmas.LanglandsSatake.Fibre.WindowPsi

/-!
# The windows in the system of smooth spaces

The products out of the point of smooth spaces are invertible, the compositions of graphs are
associative multiplications of the windows along the associativity of the system, and cohomology
gives classes on the bottom windows out of the functions of its point: the system over which the
monoidal structure on cohomology is built.

## Main definitions

* `LanglandsSatake.systemPoints`, `LanglandsSatake.systemBottom`

## Main results

* `LanglandsSatake.isIso_systemPoints_iota`, `LanglandsSatake.isIso_smoothAssocV`
* `LanglandsSatake.isAssociativeMult_systemMult`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

open SmoothSpace

section Points

universe v v' u₁ u'

variable {V : Type u'} [Category.{v'} V] {M : V → Type u₁} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ} {pt : V} {T : IsTerminal pt}
  {O : M pt} {π : ∀ P, P ⟶ pt}
  {iota : ∀ P Q, (Φ.pull (π ((E.tensor.obj P).obj Q))).obj O ⟶
    ((E.ext P Q).obj ((Φ.pull (π P)).obj O)).obj ((Φ.pull (π Q)).obj O)}
  {N : AssociatorSystem E}

/-- Products written with named maps to the point are invertible when the given ones are. -/
theorem PointProducts.isIso_ofMaps_iota
    (htheta : ∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W), IotaTheta T O π iota f g)
    (hassoc : ∀ P Q R : V, IotaAssoc T O π iota N P Q R) (h : ∀ P Q, IsIso (iota P Q)) (P Q : V) :
    IsIso ((PointProducts.ofMaps T O π iota N htheta hassoc).iota P Q) := by
  obtain rfl : π = fun P => T.from P := funext fun P => T.hom_ext _ _
  exact h P Q

end Points

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The products out of the point in the system of smooth spaces. -/
abbrev systemPoints : PointProducts (smoothAssociatorSystem k) :=
  smoothPointProducts _ carriesPairing_smoothAssociatorSystem

/-- The products out of the point of the system are invertible. -/
theorem isIso_systemPoints_iota (P Q : SmoothSpace k) : IsIso ((systemPoints k).iota P Q) := by
  unfold systemPoints smoothPointProducts PointProducts.ofPairing
  generalize_proofs
  exact PointProducts.isIso_ofMaps_iota (by assumption) (by assumption)
    (fun P Q => isIso_pointIota P Q) P Q

/-- The associativity of products of smooth spaces is invertible. -/
theorem isIso_smoothAssocV (P Q R : SmoothSpace k) :
    IsIso ((smoothAssociatorSystem k).assocV P Q R) := by
  let b : P.prod (Q.prod R) ⟶ (P.prod Q).prod R :=
    ⟨(Limits.prod.associator P.toOver Q.toOver R.toOver).inv,
      SmoothSpace.smooth_left (Limits.prod.associator P.toOver Q.toOver R.toOver).symm⟩
  exact ⟨⟨b, SmoothSpace.hom_ext (Iso.hom_inv_id _), SmoothSpace.hom_ext (Iso.inv_hom_id _)⟩⟩

/-- A product of two maps in the system is their product over the field. -/
theorem smoothExternalSystem_tmap_map_eq {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    ((smoothExternalSystem k).tmap f g).map = prod.map f.map g.map := by
  change prod.map f.map (𝟙 Q.toOver) ≫ prod.map (𝟙 U.toOver) g.map = _
  rw [prod.map_map, Category.comp_id, Category.id_comp]

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- **The compositions of graphs are associative in the system.** -/
theorem isAssociativeMult_systemMult (ρ : MatrixRealisation k H) :
    PairingWindows.IsAssociativeMult (smoothAssociatorSystem k) (systemMult ρ) :=
  fun a b c e => SmoothSpace.hom_ext <| by
    refine (congrArg₂ (fun u v => u ≫ v ≫ (systemMult ρ a c e).map)
      (smoothAssociatorSystem_assocV _ _ _)
      (smoothExternalSystem_tmap_map_eq (𝟙 _) (systemMult ρ a b c))).trans ?_
    refine (graphComp_assoc ρ a b c e).symm.trans ?_
    exact congrArg (fun v => v ≫ (systemMult ρ a b e).map)
      (smoothExternalSystem_tmap_map_eq (systemMult ρ b c e) (𝟙 (windowSpace ρ a b))).symm

variable {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- The classes of cohomology on the bottom windows, out of the point of the system. -/
abbrev systemBottom [MonoidalCategory (ρ.SatakeCategory P)] :
    PairingWindows.FamilyBottom (space := windowSpace ρ) P ρ γ (systemPoints k) (windowObj ρ P) :=
  fun A b => windowBottom ρ γ hγ (fun b => toPoint (windowSpace ρ 0 b)) A b

end LanglandsSatake

end
