/-
The action of the braid groups on the homology of a cable.
-/
import Canon.Lemmas.StatementNotions.Lasagna.BraidClasses

/-!
# The braid groups act on the homology of a cable

The strands of a cable run parallel to the components of a framed link.  A geometric braid of the
strands has for every component an element of the braid group on its strands, and in a lasagna
algebra the cobordisms `S¹ × b` of the geometric braids `b` give an action of these elements on the
homology of the cable.

## Main definitions and results

* `Lasagna.directedBraids k`: the elements of the braid groups that keep the directions.
* `Lasagna.CableBraid.element b`: the element of a geometric braid.
* `Lasagna.CableBraid.surjective_element`, `Lasagna.CableBraid.element_eq_iff`,
  `Lasagna.CableBraid.exists_element_eq_mul`: geometric braids up to homotopy are these elements.
* `Lasagna.Theory.exists_braidGroup_action`: the action of the cobordisms.
-/

open scoped Manifold DirectSum
open Metric Set StatementNotions.BraidClasses
open Braid (BraidGroup)

noncomputable section

namespace Lasagna

universe v w

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

variable (k) in
/-- The families of elements of the braid groups of the strands of the single components whose
permutations keep the directions of the strands.  The strands of the component `i` are numbered
along the diameter of the disc, those directed against it first. -/
def directedBraids : Subgroup (∀ i, BraidGroup (k.2 i + k.1 i)) where
  carrier := {β | ∀ i (j : Fin (k.2 i + k.1 i)), (j : ℕ) < k.2 i →
    (BraidGroup.toPerm _ (β i) j : ℕ) < k.2 i}
  mul_mem' {β β'} h h' i j hj := by
    rw [Pi.mul_apply, map_mul]
    exact h i _ (h' i j hj)
  one_mem' i j hj := by
    rw [Pi.one_apply, map_one]
    exact hj
  inv_mem' {β} h i := by
    rw [Pi.inv_apply, map_inv]
    exact Equiv.Perm.perm_symm_mapsTo_of_mapsTo _
      (s := {j : Fin (k.2 i + k.1 i) | (j : ℕ) < k.2 i}) (h i)

namespace CableBraid

/-- The element of the braid groups of the strands of the components given by a geometric braid. -/
def element (b : CableBraid k) : directedBraids k :=
  ⟨fun i => classValue i (braidClass b), fun _ _ hj => toPerm_classValue_lt _ hj⟩

/-- Every element that keeps the directions is that of a geometric braid. -/
theorem surjective_element : Function.Surjective (element : CableBraid k → directedBraids k) := by
  intro β
  obtain ⟨σ, q, hq⟩ := exists_class β.1 β.2
  obtain ⟨γ, hγ, rfl⟩ := exists_isBraidPath_mk_eq q
  exact ⟨⟨σ, γ, hγ⟩, Subtype.ext (funext hq)⟩

/-- Two geometric braids have the same element exactly when they are homotopic. -/
theorem element_eq_iff {b b' : CableBraid k} : b.element = b'.element ↔
    ∃ H : ℝ × ℝ → Strand k → ℂ, Continuous H ∧
      (∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ a, H (0, ρ) a = b.path a ρ ∧ H (1, ρ) a = b'.path a ρ) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (∀ a, H (s, 1 / 2) a = a.point ∧ H (s, 1) a = b.path a 1) ∧
        ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, H (s, ρ) ∈ strandConfigurations k := by
  rw [← classValue_eq_iff, Subtype.ext_iff, funext_iff]
  rfl

/-- Two geometric braids can be run one after the other; this gives the product. -/
theorem exists_element_eq_mul (b b' : CableBraid k) : ∃ (c : CableBraid k) (θ : ℝ → ℝ),
    Continuous θ ∧ θ (1 / 2) = 1 / 2 ∧ θ 1 = 3 / 2 ∧
      (∀ a, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, c.path a ρ = runPath b b' θ a ρ) ∧
        c.element = b.element * b'.element := by
  obtain ⟨c, θ, hθ, h0, h1, hm, h⟩ := exists_runPath b b'
  exact ⟨c, θ, hθ, h0, h1, h, Subtype.ext (funext (classValue_of_runPath hθ h0 h1 hm h))⟩

end CableBraid

variable {R : Type w} [CommRing R] {N : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {A : Theory.{v} R N} {T : Knot.Tube L} {σ τ : CablePerm k}

/-- The map of a class of braids depends on the elements of the braid groups only. -/
theorem classMap_eq_of_classValue_eq {q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf}
    {r : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf}
    (h : ∀ l, classValue l q = classValue l r) (d : ℤ × ℤ) :
    A.classMap T q d = A.classMap T r d := by
  obtain rfl : σ = τ := placePerm_injective fun l => inv_injective
    ((toPerm_classValue l q).symm.trans ((congrArg _ (h l)).trans (toPerm_classValue l r)))
  rw [class_eq h]

/-- The constant class gives the neutral element. -/
theorem classValue_refl (l : Fin m) :
    classValue l (Path.Homotopic.Quotient.refl (1 : CablePerm k).conf) = 1 := by
  have h : planeLoop l (Path.Homotopic.Quotient.refl (1 : CablePerm k).conf) = 1 := by
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
    exact forget_componentRead_conf 1 l
  rw [classValue, h, MulOpposite.op_one, map_one]

variable (A T k)

/-- **The cobordisms `S¹ × b` give the action of the braid groups on the homology of a cable**: the
elements of the braid groups of the strands act by automorphisms, and the cobordism of a geometric
braid acts as its element. -/
theorem Theory.exists_braidGroup_action :
    ∃ act : directedBraids k →* (∀ d, Module.End R (A.space (cable T k) d))ᵐᵒᵖ,
      ∀ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)), E.IsBraid T b →
        ∀ d (v : A.space (cable T k) d),
          DirectSum.of (fun p => A.space (cable T k) p) (E.surface.degree N fun _ => d)
              (A.evaluate E (fun _ => d) fun _ => v) =
            DirectSum.of (fun p => A.space (cable T k) p) d ((act b.element).unop d v) := by
  choose σ q hq using fun β : directedBraids k => exists_class β.1 β.2
  refine ⟨{
    toFun := fun β => MulOpposite.op fun d => A.classMap T (q β) d
    map_one' := MulOpposite.unop_injective (funext fun d => ?_)
    map_mul' := fun β β' => MulOpposite.unop_injective (funext fun d => ?_) },
      fun b E hE d v => ?_⟩
  · exact (classMap_eq_of_classValue_eq (fun l => (hq 1 l).trans (classValue_refl l).symm) d).trans
      (Theory.classMap_refl d)
  · refine Eq.trans (classMap_eq_of_classValue_eq (r := stackClass (q β) (q β')) (fun l => ?_) d)
      (Theory.classMap_trans (q β) (q β') d)
    rw [hq, classValue_stackClass, hq, hq]
    rfl
  · refine (Theory.diagramValue_eq_classMap b.isBraidPath rfl hE.isBraidDiagram d v).trans ?_
    exact congrArg _ (LinearMap.congr_fun
      (classMap_eq_of_classValue_eq (fun l => (hq b.element l).symm) d) v)

end Lasagna
