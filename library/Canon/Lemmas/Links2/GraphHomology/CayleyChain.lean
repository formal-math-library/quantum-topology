import Canon.Lemmas.Links2.GraphHomology.Cayley
import Canon.Published2.GraphHomology.Cayley

/-!
# Chains of the Cayley graph traced by elements of a free group

The chain of a product is the sum of the chains of its factors, the second of which starts where the
first one ends.  The chain of a relation is a cycle.
-/

namespace Published2.GraphHomology

open Graph

variable {ι G : Type*} [Group G] (ν : ι → G) (g : G)

open Classical in
/-- The chain of an element of the free group is the chain of the edge path of any word for it. -/
theorem cayleyChain_mk (w : List (ι × Bool)) :
    cayleyChain ν g (.mk w) = pathChain ℤ (cayley ν) (cayleyPath ν g w) :=
  pathChain_cayleyPath_eq ν g FreeGroup.mk_toWord

@[simp]
theorem cayleyChain_one : cayleyChain ν g 1 = 0 :=
  (cayleyChain_mk ν g []).trans (pathChain_nil ..)

/-- The chain of a product: the second factor starts where the first one ends. -/
theorem cayleyChain_mul (v w : FreeGroup ι) :
    cayleyChain ν g (v * w) = cayleyChain ν g v + cayleyChain ν (g * FreeGroup.lift ν v) w := by
  induction v using Quot.inductionOn with | _ v
  induction w using Quot.inductionOn with | _ w
  change cayleyChain ν g (.mk (v ++ w)) = cayleyChain ν g (.mk v) + cayleyChain ν _ (.mk w)
  rw [cayleyChain_mk, cayleyChain_mk, cayleyChain_mk, cayleyPath_append, pathChain_append]
  rfl

/-- The chain of the inverse starts at the end and is the negative. -/
theorem cayleyChain_inv (w : FreeGroup ι) :
    cayleyChain ν (g * FreeGroup.lift ν w) w⁻¹ = -cayleyChain ν g w := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← cayleyChain_mul, mul_inv_cancel, cayleyChain_one]

/-- A generator traces a single edge. -/
theorem cayleyChain_of [DecidableEq G] [DecidableEq ι] (a : ι) (e : G × ι × Bool) :
    (cayleyChain ν g (.of a)).1 e =
      if (g, a, true) = e then 1 else if (g, a, false) = e then -1 else 0 := by
  have h : cayleyChain ν g (.of a) = pathChain ℤ (cayley ν) [(g, a, true)] :=
    cayleyChain_mk ν g [(a, true)]
  rw [h, pathChain_apply]
  obtain ⟨k, b, _ | _⟩ := e <;> simp [List.count_cons, apply_ite]

/-- Left translations of the Cayley graph carry the chain of `w` from `g` to its chain from the
image of `g`. -/
theorem cayleyChain_translate (h : G) (w : FreeGroup ι) (e : G × ι × Bool) :
    (cayleyChain ν (h * g) w).1 (h * e.1, e.2) = (cayleyChain ν g w).1 e := by
  classical
  induction w using FreeGroup.induction_on generalizing g with
  | C1 => simp
  | of b => simp [cayleyChain_of, Prod.ext_iff]
  | inv_of b ih =>
    have h1 := fun k => cayleyChain_inv ν (k * (ν b)⁻¹) (.of b)
    simp only [FreeGroup.lift_apply_of, inv_mul_cancel_right] at h1
    rw [h1, h1, mul_assoc]
    exact congrArg Neg.neg (ih _)
  | mul v w hv hw =>
    rw [cayleyChain_mul, cayleyChain_mul, mul_assoc]
    exact congrArg₂ (· + ·) (hv _) (hw _)

/-- The boundary of the chain of `w` from `g` is its end, the product of `g` and the value of `w`,
minus `g`. -/
theorem boundary_cayleyChain [DecidableEq G] (w : FreeGroup ι) :
    boundary ℤ (cayley ν) (cayleyChain ν g w) =
      Pi.single (g * FreeGroup.lift ν w) 1 - Pi.single g 1 := by
  induction w using Quot.inductionOn with | _ w
  change boundary ℤ _ (cayleyChain ν g (.mk w)) = _
  rw [cayleyChain_mk]
  exact boundary_pathChain (isEdgePath_cayleyPath ν g w)

/-- The chain of a relation is a cycle. -/
theorem cayleyChain_mem_cycles {w : FreeGroup ι} (hw : w ∈ (FreeGroup.lift ν).ker) :
    (cayleyChain ν g w : G × ι × Bool → ℤ) ∈ cycles ℤ (cayley ν) := by
  classical
  refine ⟨cayleyChain ν g w, ?_, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, boundary_cayleyChain, MonoidHom.mem_ker.1 hw, mul_one,
    sub_self]

end Published2.GraphHomology
