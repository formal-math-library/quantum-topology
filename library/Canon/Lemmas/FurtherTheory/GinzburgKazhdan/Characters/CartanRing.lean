/-
The functions on a Cartan subalgebra as an algebra over the functions on the Kostant slice.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.ChevalleyRestriction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Section
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.FunctionRing
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Wall.WeylGroup

/-!
# The functions on a torus over the functions on the slice

Let `S` be the Kostant slice of a principal triple of a connected semisimple group.  The invariant
polynomial functions on the Lie algebra are the functions on `S`, so that the functions on the Lie
algebra of a torus form an algebra over them.  If the torus has a root decomposition the functions
on `S` are those that the Weyl group fixes.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.CartanRing hehf φ`: the functions on the Lie algebra of a torus.
* `FurtherTheory.GinzburgKazhdan.sliceEquiv hehf`: the invariants are the functions on the slice.

## Main results

* `FurtherTheory.GinzburgKazhdan.CartanRing.isInvariant`: the functions on the slice are the
  invariants of the Weyl group.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra Module

namespace FurtherTheory.GinzburgKazhdan

open KostantSection

variable {G : ComplexAlgebraicGroup} {e h f : G.LieAlg}

variable (G) in
/-- The invariant polynomial functions on the Lie algebra. -/
abbrev InvariantRing : Type := (lieAdjointRepresentation ℂ G.functions).polynomialInvariantFunctions

section Torus

variable {X : Type} [AddCommGroup X]

/-- The polynomial functions on the Lie algebra of a torus.  The triple is recorded for the sake of
the algebra structure over the functions on its Kostant slice. -/
def CartanRing (_ : IsPrincipalSl2Triple e h f) (_ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X) :
    Type := FunctionRing ℂ (PointDerivation ℂ (AddMonoidAlgebra ℂ X))

namespace CartanRing

variable {hehf : IsPrincipalSl2Triple e h f} {φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X}

instance : CommRing (CartanRing hehf φ) := inferInstanceAs (CommRing (FunctionRing ℂ _))

instance : Algebra ℂ (CartanRing hehf φ) := inferInstanceAs (Algebra ℂ (FunctionRing ℂ _))

instance [Module.Free ℤ X] [Module.Finite ℤ X] : IsDomain (CartanRing hehf φ) :=
  inferInstanceAs (IsDomain (FunctionRing ℂ _))

instance [Module.Free ℤ X] [Module.Finite ℤ X] :
    MulSemiringAction (torusWeylGroup φ) (CartanRing hehf φ) :=
  inferInstanceAs (MulSemiringAction (torusWeylGroup φ) (FunctionRing ℂ _))

instance [Module.Free ℤ X] [Module.Finite ℤ X] :
    SMulCommClass (torusWeylGroup φ) ℂ (CartanRing hehf φ) :=
  inferInstanceAs (SMulCommClass (torusWeylGroup φ) ℂ (FunctionRing ℂ _))

/-- The value of a function at a point. -/
def eval (x : PointDerivation ℂ (AddMonoidAlgebra ℂ X)) : CartanRing hehf φ →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ _ x).comp (FunctionRing.toFun ℂ _)

/-- A function is determined by its values. -/
theorem ext_eval {a a' : CartanRing hehf φ} (h : ∀ x, eval x a = eval x a') : a = a' :=
  FunctionRing.ext h

/-- The values of a translate. -/
@[simp]
theorem eval_smul [Module.Free ℤ X] [Module.Finite ℤ X] (w : torusWeylGroup φ)
    (a : CartanRing hehf φ) (x) : eval x (w • a) = eval (w⁻¹ • x) a := rfl

variable (hehf φ)

/-- The linear forms as functions. -/
def linear : Dual ℂ (PointDerivation ℂ (AddMonoidAlgebra ℂ X)) →ₗ[ℂ] CartanRing hehf φ :=
  FunctionRing.linear ℂ _

/-- The values of a linear form. -/
@[simp]
theorem eval_linear (l : Dual ℂ (PointDerivation ℂ (AddMonoidAlgebra ℂ X))) (x) :
    eval x (linear hehf φ l) = l x := rfl

/-- Restriction of the invariant functions to the Lie algebra of a torus. -/
def restrict : InvariantRing G →ₐ[ℂ] CartanRing hehf φ where
  toFun P := ⟨P.1 ∘ PointDerivation.map φ,
    comp_mem_polynomialFunctions P.2.1 (PointDerivation.map φ).toLinearMap⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The values of the restriction. -/
@[simp]
theorem eval_restrict (P : InvariantRing G) (x) :
    eval x (restrict hehf φ P) = P.1 (PointDerivation.map φ x) := rfl

variable [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The restriction of an invariant function is invariant under the Weyl group. -/
@[simp]
theorem smul_restrict (w : torusWeylGroup φ) (P : InvariantRing G) :
    w • restrict hehf φ P = restrict hehf φ P :=
  ext_eval fun x ↦ polynomialInvariantFunctions_map_apply_torusWeylGroup P.2 (w⁻¹).2 x

/-- The derivation along a vector. -/
def derivative : PointDerivation ℂ (AddMonoidAlgebra ℂ X) →ₗ[ℂ]
    Derivation ℂ (CartanRing hehf φ) (CartanRing hehf φ) :=
  FunctionRing.derivative ℂ _

/-- The Weyl group moves the derivations. -/
theorem smul_derivative (w : torusWeylGroup φ) (v) (a : CartanRing hehf φ) :
    w • derivative hehf φ v a = derivative hehf φ (w • v) (w • a) :=
  FunctionRing.smul_derivative w v a

end CartanRing

end Torus

variable [IsSemisimple ℂ G.LieAlg] [ConnectedSpace (PrimeSpectrum G.functions)]
  (hehf : IsPrincipalSl2Triple e h f)

/-- Restriction of the invariant functions to the Kostant slice. -/
def restrictSlice : InvariantRing G →ₐ[ℂ] SliceRing (kostantSlice hehf) where
  toFun P := sliceRestriction _ P.2.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [ConnectedSpace (PrimeSpectrum G.functions)] in
/-- The values of the restriction to the slice. -/
@[simp]
theorem sliceEval_restrictSlice (P : InvariantRing G) (s : kostantSlice hehf) :
    sliceEval s (restrictSlice hehf P) = P.1 (killingVector s.1) := rfl

/-- **Restriction to the Kostant slice is bijective.** -/
theorem restrictSlice_bijective : Function.Bijective (restrictSlice hehf) := by
  refine ⟨fun P P' hPP' ↦ Subtype.ext ?_, fun r ↦ ?_⟩
  · have hq : (fun v ↦ P.1 (e + v)) ∈ polynomialFunctions ℂ G.LieAlg :=
      ((isPolynomialMap_const e).add (isPolynomialMap_linear LinearMap.id)).comp_mem P.2.1
    refine (existsUnique_invariant hehf.1 hehf.2 hq).unique ⟨P.2, fun _ _ ↦ rfl⟩
      ⟨P'.2, fun v hv ↦ ?_⟩
    have hs := (GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf).2 ⟨v, hv, rfl⟩
    have h := congrArg (sliceEval ⟨_, hs⟩) hPP'
    have hk : killingVector (killingForm ℂ G.LieAlg (e + v)) = e + v :=
      LinearEquiv.symm_apply_apply _ _
    rwa [sliceEval_restrictSlice, sliceEval_restrictSlice, hk, eq_comm] at h
  · have hle : sliceFunctions (kostantSlice hehf) ≤
        (AlgHom.pi fun s ↦ (sliceEval s).comp (restrictSlice hehf)).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨ξ, rfl⟩
      have hq : (fun v ↦ killingForm ℂ G.LieAlg (e + v) ξ) ∈ polynomialFunctions ℂ G.LieAlg :=
        ((isPolynomialMap_const e).add (isPolynomialMap_linear LinearMap.id))
          ((killingForm ℂ G.LieAlg).flip ξ)
      obtain ⟨P, ⟨hP, hPq⟩, -⟩ := existsUnique_invariant hehf.1 hehf.2 hq
      refine ⟨⟨P, hP⟩, funext fun s ↦ ?_⟩
      obtain ⟨v, hv, hs⟩ := exists_killingVector_eq hehf s.2
      change P (killingVector s.1) = s.1 ξ
      rw [hs, hPq v hv, ← hs, killingForm_killingVector]
    obtain ⟨P, hP⟩ := hle r.2
    exact ⟨P, Subtype.ext hP⟩

/-- The invariant functions are the functions on the Kostant slice. -/
def sliceEquiv : InvariantRing G ≃ₐ[ℂ] SliceRing (kostantSlice hehf) :=
  AlgEquiv.ofBijective _ (restrictSlice_bijective hehf)

namespace CartanRing

variable {X : Type} [AddCommGroup X] (φ : G.functions →ₐc[ℂ] AddMonoidAlgebra ℂ X)

instance : Algebra (SliceRing (kostantSlice hehf)) (CartanRing hehf φ) :=
  ((restrict hehf φ).comp (sliceEquiv hehf).symm.toAlgHom).toRingHom.toAlgebra

instance : IsScalarTower ℂ (SliceRing (kostantSlice hehf)) (CartanRing hehf φ) :=
  .of_algebraMap_eq fun c ↦ (AlgHom.commutes ((restrict hehf φ).comp
    (sliceEquiv hehf).symm.toAlgHom) c).symm

/-- The function on the slice that an invariant function gives acts as its restriction to the
torus. -/
@[simp]
theorem algebraMap_restrictSlice (P : InvariantRing G) :
    algebraMap (SliceRing (kostantSlice hehf)) (CartanRing hehf φ) (restrictSlice hehf P) =
      restrict hehf φ P :=
  congrArg (restrict hehf φ) ((sliceEquiv hehf).symm_apply_apply P)

instance [Module.Free ℤ X] [Module.Finite ℤ X] :
    SMulCommClass (torusWeylGroup φ) (SliceRing (kostantSlice hehf)) (CartanRing hehf φ) where
  smul_comm w r a := by
    obtain ⟨P, rfl⟩ := (restrictSlice_bijective hehf).2 r
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', algebraMap_restrictSlice, smul_restrict]

variable {φ} [Module.Free ℤ X] [Module.Finite ℤ X] {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include F

/-- **Chevalley's theorem**: the functions on the slice are those invariant under the Weyl group. -/
theorem isInvariant :
    Algebra.IsInvariant (SliceRing (kostantSlice hehf)) (CartanRing hehf φ) (torusWeylGroup φ) where
  isInvariant a ha := by
    have hw (w : torusWeylGroup φ) (x) : eval (w • x) a = eval x a := by
      conv_lhs => rw [← ha w, eval_smul, inv_smul_smul]
    obtain ⟨E, hE, -⟩ := F.exists_restrictionEquiv
    obtain ⟨P, hP⟩ := E.surjective ⟨_, a.2, hw⟩
    exact ⟨restrictSlice hehf P, (algebraMap_restrictSlice _ _ P).trans
      (ext_eval fun x ↦ (hE P x).symm.trans (congrArg (·.1 x) hP))⟩

/-- The functions on the slice act faithfully. -/
theorem faithfulSMul : FaithfulSMul (SliceRing (kostantSlice hehf)) (CartanRing hehf φ) := by
  obtain ⟨E, hE, -⟩ := F.exists_restrictionEquiv
  refine (faithfulSMul_iff_algebraMap_injective _ _).2 fun r r' h ↦ ?_
  obtain ⟨P, rfl⟩ := (restrictSlice_bijective hehf).2 r
  obtain ⟨P', rfl⟩ := (restrictSlice_bijective hehf).2 r'
  rw [algebraMap_restrictSlice, algebraMap_restrictSlice] at h
  refine congrArg _ (E.injective (Subtype.ext (funext fun x ↦ ?_)))
  rw [hE, hE]
  exact congrArg (eval x) h

end CartanRing

end FurtherTheory.GinzburgKazhdan
