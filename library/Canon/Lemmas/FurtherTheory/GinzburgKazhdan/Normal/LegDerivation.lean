import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Translation
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Cotangent
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.RegularSmooth
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Stage

/-!
# Derivations along the factors

The derivatives of regular functions on `G^α × S` along the right translations of one factor by an
element of the Lie algebra, which may depend on the point of `S`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.sliceInclusion α`: the functions on `S`.
* `FurtherTheory.GinzburgKazhdan.legDerivation S a`: the derivation along the factor `a` by an
  element of the Lie algebra.
* `FurtherTheory.GinzburgKazhdan.sectionDerivation a`: the derivation along the factor `a` by a
  regular function on `S` with values in the Lie algebra.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {α : Type}

variable (α) in
/-- The regular functions on `S` as functions on `G^α × S`. -/
def sliceInclusion : SliceRing S →ₐ[ℂ] regularFunctions S α :=
  AlgHom.codRestrict (AlgHom.pi fun _ ↦ (sliceFunctions S).val) _ fun r ↦ by
    suffices sliceFunctions S ≤ (regularFunctions S α).comap
        (AlgHom.pi fun _ ↦ AlgHom.id ℂ (S → ℂ)) from this r.2
    refine Algebra.adjoin_le ?_
    rintro _ ⟨ξ, rfl⟩
    exact linear_mem_regularFunctions ξ

/-- The values of a function on `S`. -/
@[simp]
theorem coe_sliceInclusion_apply (r : SliceRing S) (g : α → PointGroup G) (s : S) :
    (sliceInclusion α r).1 g s = sliceEval s r :=
  rfl

variable [DecidableEq α] [Algebra.Smooth ℂ G.functions]

/-- The derivative of a function on a factor, along this factor. -/
theorem legDerivative_leg_self (x : G.LieAlg) (a : α) (f : G.functions) (g : α → PointGroup G)
    (s : S) : legDerivative x a (fun g _ ↦ (g a).ofConv f) g s =
      (g a).ofConv (invariantDerivation ℂ G.functions x f) := by
  rw [legDerivative_eq (f := leftShift (g a).ofConv f) fun h ↦ by simp [apply_leftShift]]
  exact (apply_leftShift_linear (g a).ofConv (toConv (PointDerivation.toForm ℂ _ x)) _).trans
    (apply_formTranslate (toConv (g a).ofConv.toLinearMap) _ _).symm

/-- The derivative is linear in the element of the Lie algebra. -/
theorem exists_forall_legDerivative_eq {F : (α → PointGroup G) → S → ℂ}
    (hF : F ∈ regularFunctions S α) (a : α) (g : α → PointGroup G) (s : S) :
    ∃ l : Module.Dual ℂ G.LieAlg, ∀ x, legDerivative x a F g s = l x := by
  obtain ⟨f, hf⟩ := exists_legFunction hF a g s
  exact ⟨(PointDerivation.toForm ℂ G.functions).flip f, legDerivative_eq hf⟩

/-- The derivatives of regular functions are regular. -/
theorem legDerivative_mem_regularFunctions (x : G.LieAlg) (a : α)
    {F : (α → PointGroup G) → S → ℂ} (hF : F ∈ regularFunctions S α) :
    legDerivative x a F ∈ regularFunctions S α := by
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨⟨b, f⟩, rfl⟩ | ⟨ξ, rfl⟩ := hF
    · by_cases hb : b = a
      · subst hb
        rw [funext₂ (legDerivative_leg_self x b f)]
        exact leg_mem_regularFunctions b _
      · convert zero_mem (regularFunctions S α) using 1
        exact funext₂ fun g s ↦
          legDerivative_eq_zero (fun h ↦ by simp [Pi.mulSingle_eq_of_ne hb]) x
    · convert zero_mem (regularFunctions S α) using 1
      exact funext₂ fun g s ↦ legDerivative_eq_zero (fun h ↦ rfl) x
  | algebraMap r =>
    convert zero_mem (regularFunctions S α) using 1
    exact funext₂ fun g s ↦ legDerivative_algebraMap r x a g s
  | add F F' hF hF' h h' =>
    rw [funext₂ fun g s ↦ legDerivative_add hF hF' x a g s]
    exact add_mem h h'
  | mul F F' hF hF' h h' =>
    rw [funext₂ fun g s ↦ legDerivative_mul hF hF' x a g s]
    exact add_mem (mul_mem hF h') (mul_mem h hF')

variable (S) in
/-- The derivation of regular functions along the factor `a` by an element of the Lie algebra. -/
def legDerivation (a : α) :
    G.LieAlg →ₗ[ℂ] Derivation ℂ (regularFunctions S α) (regularFunctions S α) :=
  have hD (x : G.LieAlg) (F F' : regularFunctions S α) (g s) :
      legDerivative x a (F.1 * F'.1) g s =
        F.1 g s * legDerivative x a F'.1 g s + F'.1 g s * legDerivative x a F.1 g s := by
    rw [legDerivative_mul F.2 F'.2, mul_comm (F'.1 g s)]
  let D (x : G.LieAlg) : Derivation ℂ (regularFunctions S α) (regularFunctions S α) :=
    Derivation.mk'
      { toFun F := ⟨legDerivative x a F.1, legDerivative_mem_regularFunctions x a F.2⟩
        map_add' F F' := Subtype.ext (funext₂ (legDerivative_add F.2 F'.2 x a))
        map_smul' c F := Subtype.ext (funext₂ fun g s ↦ by
          have h := hD x (algebraMap ℂ _ c) F g s
          rw [Subalgebra.coe_algebraMap, legDerivative_algebraMap, mul_zero, add_zero,
            ← Algebra.smul_def] at h
          exact h) }
      fun F F' ↦ Subtype.ext (funext₂ (hD x F F'))
  { toFun := D
    map_add' x y := Derivation.ext fun F ↦ Subtype.ext (funext₂ fun g s ↦ by
      obtain ⟨l, hl⟩ := exists_forall_legDerivative_eq F.2 a g s
      exact ((hl _).trans (map_add l x y)).trans (congrArg₂ _ (hl x) (hl y)).symm)
    map_smul' c x := Derivation.ext fun F ↦ Subtype.ext (funext₂ fun g s ↦ by
      obtain ⟨l, hl⟩ := exists_forall_legDerivative_eq F.2 a g s
      exact ((hl _).trans (map_smul l c x)).trans (congrArg _ (hl x)).symm) }

/-- The values of the derivation along a factor. -/
@[simp]
theorem coe_legDerivation_apply (a : α) (x : G.LieAlg) (F : regularFunctions S α)
    (g : α → PointGroup G) (s : S) :
    (legDerivation S a x F).1 g s = legDerivative x a F.1 g s :=
  rfl

set_option synthInstance.maxHeartbeats 40000 in
-- the search for the two scalars on derivations is long
/-- The derivation along the factor `a` by a regular function on `S` with values in the Lie
algebra. -/
def sectionDerivation (a : α) : SliceRing S ⊗[ℂ] G.LieAlg →ₗ[ℂ]
    Derivation ℂ (regularFunctions S α) (regularFunctions S α) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun r x ↦ sliceInclusion α r • legDerivation S a x)
    (fun r r' x ↦ by rw [map_add, add_smul])
    (fun c r x ↦ by rw [map_smul, smul_assoc])
    (fun r x x' ↦ by rw [map_add, smul_add])
    (fun c r x ↦ by rw [map_smul, smul_comm]))

/-- The values of the derivation by a function with values in the Lie algebra. -/
@[simp]
theorem coe_sectionDerivation_apply (a : α) (y : SliceRing S ⊗[ℂ] G.LieAlg)
    (F : regularFunctions S α) (g : α → PointGroup G) (s : S) :
    (sectionDerivation a y F).1 g s = legDerivative (valueAt s y) a F.1 g s := by
  rw [← coe_legDerivation_apply]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y y' h h' =>
    simp only [map_add, Derivation.add_apply, Subalgebra.coe_add, Pi.add_apply] at h h' ⊢
    rw [h, h']
  | tmul r x =>
    simp [sectionDerivation]

end FurtherTheory.GinzburgKazhdan
