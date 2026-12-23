/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomBijective
import Canon.Lemmas.LanglandsSatake.Fibre.BottomInstance
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothSystemInstances
import Canon.Lemmas.LanglandsSatake.Fibre.UnitLine

/-!
# The bottom classes of the windows of convolution

Over a base `T`, to which the windows map by smooth maps, the classes of a module on a window are
those out of the inverse image of the functions of `T`. Cohomology gives such classes on the bottom
windows, naturally in the objects and bijectively from some level on, and that of the delta object
is a line whose generator gives classes which span. These are the bottom classes and the unit that
the pairing windows ask for.

## Main definitions

* `LanglandsSatake.windowKappa`, `LanglandsSatake.windowBottom`: the classes of cohomology on the
  bottom windows.

## Main results

* `LanglandsSatake.exists_windowBottom_natural`, `LanglandsSatake.exists_bijective_windowBottom`
* `LanglandsSatake.exists_windowBottom_unit`: the unit.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

/-- A bijective linear map takes a generator of a line to one which is not zero and spans. -/
theorem ne_zero_and_spans_of_bijective {k : Type*} [Field k] {M N : Type*} [AddCommGroup M]
    [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) (hf : Function.Bijective f) {x : M}
    (hx : Function.Bijective fun r : k => r • x) : f x ≠ 0 ∧ ∀ w, ∃ r : k, r • f x = w := by
  refine ⟨fun h0 => one_ne_zero (hx.1 (a₂ := (0 : k)) ?_), fun w => ?_⟩
  · simpa using hf.1 (h0.trans (map_zero f).symm)
  · obtain ⟨y, rfl⟩ := hf.2 w
    obtain ⟨r, rfl⟩ := hx.2 y
    exact ⟨r, (map_smul f r x).symm⟩

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) {T : SmoothSpace k}
  (t : ∀ b, windowSpace ρ 0 b ⟶ T)

/-! ### The bottom classes in any spelling of the window -/

section OnWindow

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {b : ℕ}
  (hY : Y = graphAmbient ρ 0 b) {A : ρ.SatakeCategory P}
  {Z M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {Z₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))} (hZ : HEq Z Z₀)
  (hM : HEq M ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b)))
  (κ : Z₀ ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))

/-- The bottom classes in a given spelling of the window. -/
def bottomClassesOn : (ρ.cohomology P γ).obj A →ₗ[k] ∀ n, Ext Z M n := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  exact bottomClasses ρ (bottomTheta ρ) κ γ hγ A

/-- They are bijective when the bottom classes are. -/
theorem bijective_bottomClassesOn
    (h : Function.Bijective (bottomClasses ρ (bottomTheta ρ) κ γ hγ A)) :
    Function.Bijective (bottomClassesOn ρ γ hγ hY hZ hM κ) := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  exact h

/-- An equation of bottom classes is one in the given spelling. -/
theorem gradedPost_bottomClassesOn {B : ρ.SatakeCategory P}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hN : HEq N ((graphLift ρ 0 b).obj (StableSystem.obj B.obj b)))
    {f : StableSystem.obj A.obj b ⟶ StableSystem.obj B.obj b} {g : M ⟶ N}
    (hg : HEq g ((graphLift ρ 0 b).map f)) {x : (ρ.cohomology P γ).obj A}
    {y : (ρ.cohomology P γ).obj B}
    (h : gradedPost (bottomClasses ρ (bottomTheta ρ) κ γ hγ A x) ((graphLift ρ 0 b).map f) =
      bottomClasses ρ (bottomTheta ρ) κ γ hγ B y) :
    gradedPost (bottomClassesOn ρ γ hγ hY hZ hM κ x) g =
      bottomClassesOn ρ γ hγ hY hZ hN κ y := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hg
  exact h

end OnWindow

/-- The functions of the base on a bottom window as those of the ambient variety. -/
def windowKappa (b : ℕ) :
    ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver) ≅
      (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)) :=
  bottomKappa ρ b (t b).map

/-- **The classes of cohomology on the bottom windows**, out of the functions of the base. -/
def windowBottom (A : ρ.SatakeCategory P) (b : ℕ) :
    (ρ.cohomology P γ).obj A →ₗ[k] ∀ n,
      Ext (((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
        (windowObj ρ P A 0 b) n :=
  bottomClassesOn ρ γ hγ (Y := (windowSpace ρ 0 b).toOver) rfl
    (Z := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (Z₀ := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (M := windowObj ρ P A 0 b) HEq.rfl HEq.rfl (windowKappa ρ t b).hom

/-- The bottom classes are natural for the chosen representatives of maps, from some level on. -/
theorem exists_windowBottom_natural {A B : ρ.SatakeCategory P} (f : A ⟶ B) :
    ∃ n, ∀ b, n ≤ b → ∀ x,
      gradedPostLinear (C := (windowSpace ρ 0 b).Modules) k _ (windowHom ρ P f 0 b)
          (windowBottom ρ γ hγ t A b x) =
        windowBottom ρ γ hγ t B b (((ρ.cohomology P γ).map f).hom x) := by
  obtain ⟨n, hn⟩ := exists_bottomClasses_natural ρ (bottomTheta ρ) γ hγ f (representative ρ P f)
    (mk_representative ρ P f)
  exact ⟨n, fun b hb x => gradedPost_bottomClassesOn ρ γ hγ (A := A) (B := B)
    (Y := (windowSpace ρ 0 b).toOver) rfl
    (Z := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (Z₀ := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (M := windowObj ρ P A 0 b) HEq.rfl HEq.rfl (windowKappa ρ t b).hom
    (N := windowObj ρ P B 0 b) HEq.rfl HEq.rfl (hn b hb (windowKappa ρ t b).hom x)⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- **The bottom classes are bijective** from some level on. -/
theorem exists_bijective_windowBottom (A : ρ.SatakeCategory P) :
    ∃ n, ∀ b, n ≤ b → Function.Bijective (windowBottom ρ γ hγ t A b) := by
  obtain ⟨a, ha⟩ := A.property
  have := finite_cohomology hG P ρ γ hγ A
  exact ⟨a + StableSystem.start A.obj, fun b hb => bijective_bottomClassesOn ρ γ hγ (A := A)
    (Y := (windowSpace ρ 0 b).toOver) rfl
    (Z := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (Z₀ := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (M := windowObj ρ P A 0 b) HEq.rfl HEq.rfl (windowKappa ρ t b).hom
    (bijective_bottomClasses ρ (bottomTheta ρ) (windowKappa ρ t b).hom γ hγ A (by omega)
      (supportedModules_of_isSatakeModule ρ (ha b (by omega))))⟩

include hG in
/-- **The unit**: the cohomology of the delta object is a line, and the bottom classes of a
generator are not zero and span, from some level on. -/
theorem exists_windowBottom_unit {A : ρ.SatakeCategory P} (hA : IsDeltaAtBasePoint ρ P A) :
    ∃ x : (ρ.cohomology P γ).obj A, (Function.Bijective fun r : k => r • x) ∧
      ∃ n, ∀ b, n ≤ b → windowBottom ρ γ hγ t A b x ≠ 0 ∧
        ∀ w, ∃ r : k, r • windowBottom ρ γ hγ t A b x = w := by
  obtain ⟨x, hx⟩ := exists_bijective_smul_cohomology_of_delta ρ P γ hγ hA
  obtain ⟨n, hn⟩ := exists_bijective_windowBottom ρ γ hγ t hG A
  exact ⟨x, hx, n, fun b hb => ne_zero_and_spans_of_bijective _ (hn b hb) hx⟩

end LanglandsSatake

end
