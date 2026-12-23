/-
The spin model as a general planar algebra.
-/
import Canon.Lemmas.FurtherTheory.SpinModel.Words
import Canon.Lemmas.PlanarAlgebra.PresentationOfHom

/-!
# The spin model as a general planar algebra

The state sums of the tangles with `k` end points on each edge form an algebra of operators.  These
algebras are a filtered algebra, which the tangles present as a general planar algebra.

## Main definitions

* `FurtherTheory.SpinModel.level t t' k`: the algebra of the state sums.
* `FurtherTheory.SpinModel.presentation`: its presentation by tangles.
-/

open PlanarAlgebraB

noncomputable section

namespace FurtherTheory.SpinModel

variable {K : Type*} [CommRing K] {I : Type*} [Fintype I] [DecidableEq I] {t t' : K}

/-- The state sum of a tangle. -/
def eval (htt : t * t' = 1) (s : Bool) (k : ℕ) :
    TangleB (Label K I) s k k →* Module.End K ((ℕ → I) → K) where
  toFun := Quot.lift (fun w => wordOp t t' s w.1) fun w _ h => wordOp_eq_of_step s htt h w.2
  map_one' := rfl
  map_mul' := by
    rintro ⟨w⟩ ⟨w'⟩
    exact wordOp_append t t' s w.1 w'.1

theorem eval_ofWord (htt : t * t' = 1) (s : Bool) {k : ℕ} (w : List (Slice (Label K I)))
    (h : Valid s k w k) : eval htt s k (TangleB.ofWord w h) = wordOp t t' s w :=
  rfl

/-- The state sum of a combination of tangles. -/
def evalAlg (htt : t * t' = 1) (k : ℕ) :
    MonoidAlgebra K (TangleB (Label K I) false k k) →ₐ[K] Module.End K ((ℕ → I) → K) :=
  MonoidAlgebra.lift K _ _ (eval htt false k)

theorem evalAlg_of (htt : t * t' = 1) {k : ℕ} (T : TangleB (Label K I) false k k) :
    evalAlg htt k (MonoidAlgebra.of K _ T) = eval htt false k T :=
  MonoidAlgebra.lift_of _ _

/-- The level `k` of the spin model: the algebra of the state sums of tangles with `k` end points on
each edge. -/
def level (I : Type*) [Fintype I] [DecidableEq I] (htt : t * t' = 1) (k : ℕ) :
    Subalgebra K (Module.End K ((ℕ → I) → K)) :=
  (evalAlg (I := I) htt k).range

theorem eval_addStrand (htt : t * t' = 1) {k : ℕ} (T : TangleB (Label K I) false k k) :
    eval htt false (k + 1) T.addStrand = eval htt false k T := by
  obtain ⟨w⟩ := T
  rfl

theorem level_mono (htt : t * t' = 1) (k : ℕ) : level I htt k ≤ level I htt (k + 1) := by
  rintro _ ⟨y, rfl⟩
  induction y using MonoidAlgebra.induction_linear with
  | zero => exact (map_zero (evalAlg (I := I) htt k)) ▸ zero_mem _
  | add f g hf hg => exact (map_add (evalAlg (I := I) htt k) f g) ▸ add_mem hf hg
  | single T c =>
    have e : evalAlg htt k (MonoidAlgebra.single T c) = c • eval htt false k T :=
      MonoidAlgebra.lift_single _ _ _
    have h : eval htt false k T ∈ level I htt (k + 1) :=
      ⟨MonoidAlgebra.of K _ T.addStrand, (evalAlg_of htt _).trans (eval_addStrand htt T)⟩
    exact e ▸ Subalgebra.smul_mem _ h c

/-- An annular tangle acts linearly on the state sums. -/
theorem exists_eval_act (htt : t * t' = 1) {j k : ℕ} (A : AnnularTangle (Label K I) j k) :
    ∃ F : Module.End K ((ℕ → I) → K) →ₗ[K] Module.End K ((ℕ → I) → K),
      ∀ T, eval htt false k (A.act T) = F (eval htt false j T) := by
  obtain ⟨u, v, p, c, -, -, hp, -, h⟩ := A.exists_act_eq_context
  refine ⟨{
    toFun := fun T => wordOp t t' false u ∘ₗ tailOp (before false p) T ∘ₗ wordOp t t' false v
    map_add' := fun T T' => LinearMap.ext fun f => ?_
    map_smul' := fun a T => LinearMap.ext fun f => ?_ }, fun T => ?_⟩
  · exact map_add (wordOp t t' false u) _ _
  · exact map_smul (wordOp t t' false u) a _
  · obtain ⟨⟨w, hw⟩⟩ := T
    obtain ⟨h', e⟩ := h w hw
    refine (congrArg (eval htt false k) e).trans ?_
    change wordOp t t' false (u ++ w.map (Slice.shift p) ++ v) = wordOp t t' false u ∘ₗ
      tailOp (before false p) (wordOp t t' false w) ∘ₗ wordOp t t' false v
    rw [wordOp_append, wordOp_append, wordOp_map_shift, hp, LinearMap.comp_assoc]

/-- The inclusion of a level in the next one. -/
def incl (I : Type*) [Fintype I] [DecidableEq I] (htt : t * t' = 1) (k : ℕ) :
    level I htt k →ₐ[K] level I htt (k + 1) :=
  Subalgebra.inclusion (level_mono htt k)

/-- **The spin model as a general planar algebra.** -/
def presentation (I : Type*) [Fintype I] [DecidableEq I] (htt : t * t' = 1) :
    Presentation K (Label K I) (fun k => level I htt k) (incl I htt) where
  toFun k := (evalAlg htt k).rangeRestrict
  surjective k := (evalAlg htt k).rangeRestrict_surjective
  incl_injective k := Subalgebra.inclusion_injective (level_mono htt k)
  map_addStrand k T := Subtype.ext <| by
    change evalAlg htt (k + 1) _ = evalAlg htt k _
    rw [evalAlg_of, evalAlg_of, eval_addStrand]
  annular j k A x hx := Subtype.ext <| by
    obtain ⟨F, hF⟩ := exists_eval_act htt A
    have key : ∀ y : MonoidAlgebra K (TangleB (Label K I) false j j),
        evalAlg htt k (MonoidAlgebra.mapDomain A.act y) = F (evalAlg htt j y) := fun y => by
      induction y using MonoidAlgebra.induction_linear with
      | zero => rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero, map_zero]
      | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, map_add, map_add, map_add, hf, hg]
      | single T c =>
        rw [MonoidAlgebra.mapDomain_single]
        refine (MonoidAlgebra.lift_single _ _ _).trans ?_
        rw [hF, ← map_smul]
        exact congrArg F (MonoidAlgebra.lift_single _ _ _).symm
    change evalAlg htt k _ = 0
    rw [key, show evalAlg htt j x = 0 from congrArg Subtype.val hx, map_zero]

end FurtherTheory.SpinModel

end
