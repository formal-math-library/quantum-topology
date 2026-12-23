/-
Slices of the homotopy quotient by the multiplicative group.
-/
import Canon.Lemmas.StableMappingClass.Recon.Gysin.Tower

/-!
# Slices of a homotopy quotient

The homotopy quotient of a space `P` by the multiplicative group is covered by the products of `P`
with the affine hyperplanes of sequences with the value one at a place.

## Main definitions

* `GromovWitten.sliceMap`: the product of `P` with a hyperplane, in the homotopy quotient.

## Main results

* `GromovWitten.isOpenMap_sliceMap`, `GromovWitten.injective_sliceMap`,
  `GromovWitten.exists_sliceMap`: open embeddings that cover the homotopy quotient.
* `GromovWitten.sliceMap_eq_iff`: the changes between them.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon
open scoped BoundedContinuousFunction

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- The sequences with the value zero at a place. -/
abbrev Hyperplane (k : ℕ) : Submodule ℂ (ℕ →ᵇ ℂ) :=
  LinearMap.ker (BoundedContinuousFunction.evalCLM ℂ k).toLinearMap

/-- The sequence with the value one at a place and zero elsewhere. -/
def basicSeq (k : ℕ) : ℕ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i => if i = k then 1 else 0) 1
    fun i => by split_ifs <;> simp

@[simp]
theorem basicSeq_self (k : ℕ) : basicSeq k k = 1 := by
  simp [basicSeq]

/-- The sequence with the value one at the place given by a point of the hyperplane. -/
def hyperplaneSeq {k : ℕ} (n : Hyperplane k) : NonzeroSeq :=
  ⟨n.1 + basicSeq k, fun h => by
    have h1 := congrArg (fun e : ℕ →ᵇ ℂ => e k) h
    have h2 : n.1 k = 0 := n.2
    simp [h2] at h1⟩

/-- The value at the place is one. -/
theorem hyperplaneSeq_self {k : ℕ} (n : Hyperplane k) : (hyperplaneSeq n).1 k = 1 := by
  have h : n.1 k = 0 := n.2
  simp [hyperplaneSeq, h]

variable {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P]

/-- The product of the space with a hyperplane, in the homotopy quotient. -/
def sliceMap (P : Type) [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]
    [ContinuousSMul (Unit → ℂˣ) P] (k : ℕ) : C(P × Hyperplane k, HomotopyQuotient Unit P) :=
  toHomotopyQuotient.comp ⟨fun p => (p.1, fun _ => hyperplaneSeq p.2),
    continuous_fst.prodMk (continuous_pi fun _ => Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_snd).add continuous_const) _)⟩

/-- The factor that brings a sequence to the value one at a place. -/
def normalizer {k : ℕ} (p : {p : P × (Unit → NonzeroSeq) // (p.2 ()).1 k ≠ 0}) : Unit → ℂˣ :=
  fun _ => (Units.mk0 _ p.2)⁻¹

/-- A point with a sequence that does not vanish at the place, moved to the slice. -/
def toSlice (k : ℕ) (p : {p : P × (Unit → NonzeroSeq) // (p.2 ()).1 k ≠ 0}) : P × Hyperplane k :=
  (normalizer p • p.1.1, ⟨((normalizer p • p.1.2) ()).1 - basicSeq k, by
    change ((Units.mk0 _ p.2)⁻¹ • p.1.2 ()).1 k - basicSeq k k = 0
    rw [smul_nonzeroSeq_apply, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ p.2,
      basicSeq_self, sub_self]⟩)

/-- Moving to the slice does not change the class. -/
theorem sliceMap_toSlice {k : ℕ} (p : {p : P × (Unit → NonzeroSeq) // (p.2 ()).1 k ≠ 0}) :
    sliceMap P k (toSlice k p) = toHomotopyQuotient p.1 := by
  refine toOrbitSpace_eq_iff.2 ⟨⟨normalizer p, Subgroup.mem_top _⟩,
    Prod.ext rfl (funext fun i => ?_)⟩
  exact Subtype.ext (sub_add_cancel _ _).symm

/-- Moving to the slice is continuous. -/
theorem continuous_toSlice (k : ℕ) : Continuous (toSlice (P := P) k) := by
  have h : Continuous (normalizer (P := P) (k := k)) := by
    refine continuous_pi fun _ => Continuous.inv (Units.continuous_iff.2 ⟨?_, ?_⟩)
    · exact (continuous_eval_const k).comp (continuous_subtype_val.comp ((continuous_apply ()).comp
        (continuous_snd.comp continuous_subtype_val)))
    · simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
      exact Continuous.inv₀ ((continuous_eval_const k).comp (continuous_subtype_val.comp
        ((continuous_apply ()).comp (continuous_snd.comp continuous_subtype_val)))) fun p => p.2
  refine (h.smul (continuous_fst.comp continuous_subtype_val)).prodMk (Continuous.subtype_mk ?_ _)
  exact (continuous_subtype_val.comp ((continuous_apply ()).comp
    (h.smul (continuous_snd.comp continuous_subtype_val)))).sub continuous_const

omit [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P] in
/-- The sequences that do not vanish at a place are open. -/
theorem isOpen_ne_zero (k : ℕ) : IsOpen {p : P × (Unit → NonzeroSeq) | (p.2 ()).1 k ≠ 0} :=
  isOpen_ne.preimage ((continuous_eval_const k).comp
    (continuous_subtype_val.comp ((continuous_apply ()).comp continuous_snd)))

/-- **The slices are open.** -/
theorem isOpenMap_sliceMap (k : ℕ) : IsOpenMap (sliceMap P k) := fun O hO => by
  have h : sliceMap P k '' O = toHomotopyQuotient '' (Subtype.val '' (toSlice k ⁻¹' O)) := by
    ext z
    constructor
    · rintro ⟨⟨x, n⟩, hxn, rfl⟩
      refine ⟨_, ⟨⟨(x, fun _ => hyperplaneSeq n), ?_⟩, ?_, rfl⟩, rfl⟩
      · change (hyperplaneSeq n).1 k ≠ 0
        rw [hyperplaneSeq_self]
        exact one_ne_zero
      · refine mem_preimage.2 (mem_of_eq_of_mem ?_ hxn)
        have h1 : normalizer (P := P) (k := k) ⟨(x, fun _ => hyperplaneSeq n), by
            rw [hyperplaneSeq_self]; exact one_ne_zero⟩ = 1 := funext fun _ =>
          inv_eq_one.2 (Units.ext (hyperplaneSeq_self n))
        refine Prod.ext ((congrArg (· • x) h1).trans (one_smul _ x)) (Subtype.ext ?_)
        refine (congrArg (fun t : Unit → ℂˣ => ((t • fun _ : Unit => hyperplaneSeq n) ()).1 -
          basicSeq k) h1).trans ((congrArg (fun e : Unit → NonzeroSeq => (e ()).1 - basicSeq k)
            (one_smul (Unit → ℂˣ) fun _ : Unit => hyperplaneSeq n)).trans ?_)
        exact add_sub_cancel_right _ _
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, hp, sliceMap_toSlice p⟩
  rw [h]
  exact (isOpenQuotientMap_toOrbitSpace (⊤ : Subgroup (Unit → ℂˣ))).isOpenMap _
    ((isOpen_ne_zero k).isOpenMap_subtype_val _ (hO.preimage (continuous_toSlice k)))

/-- The slices cover the homotopy quotient. -/
theorem exists_sliceMap (z : HomotopyQuotient Unit P) : ∃ k p, sliceMap P k p = z := by
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  obtain ⟨k, hk⟩ : ∃ k, (p.2 ()).1 k ≠ 0 := by
    by_contra h
    push Not at h
    exact (p.2 ()).2 (BoundedContinuousFunction.ext h)
  exact ⟨k, _, sliceMap_toSlice ⟨p, hk⟩⟩

/-- Two slices meet in multiples. -/
theorem sliceMap_eq_iff {k l : ℕ} {p : P × Hyperplane k} {q : P × Hyperplane l} :
    sliceMap P k p = sliceMap P l q ↔ ∃ t : ℂˣ, (fun _ => t : Unit → ℂˣ) • p.1 = q.1 ∧
      t • hyperplaneSeq p.2 = hyperplaneSeq q.2 := by
  refine (eq_comm.trans toOrbitSpace_eq_iff).trans ⟨fun ⟨t, ht⟩ => ⟨t.1 (), ?_, ?_⟩,
    fun ⟨t, h1, h2⟩ => ⟨⟨fun _ => t, Subgroup.mem_top _⟩, Prod.ext h1 (funext fun _ => h2)⟩⟩
  · exact congrArg Prod.fst ht
  · exact congrFun (congrArg Prod.snd ht) ()

/-- The slices are injective. -/
theorem injective_sliceMap (k : ℕ) : Function.Injective (sliceMap P k) := by
  rintro ⟨x, n⟩ ⟨x', n'⟩ h
  obtain ⟨t, h1, h2⟩ := sliceMap_eq_iff.1 h
  have ht : t = 1 := Units.ext (by
    have h3 := congrArg (fun e : NonzeroSeq => e.1 k) h2
    change (t : ℂ) * (hyperplaneSeq n).1 k = (hyperplaneSeq n').1 k at h3
    rwa [hyperplaneSeq_self, hyperplaneSeq_self, mul_one] at h3)
  subst ht
  rw [one_smul] at h2
  exact Prod.ext ((one_smul (Unit → ℂˣ) x).symm.trans h1)
    (Subtype.ext (add_right_cancel (congrArg Subtype.val h2)))

end GromovWitten
