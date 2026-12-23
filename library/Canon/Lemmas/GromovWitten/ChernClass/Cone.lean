/-
The cone of the projective completion of a vector bundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Vanishing
import Canon.FurtherNotions.ChernClass

/-!
# The cone of the projective completion

The projective completion of a vector bundle is the quotient of the pairs of a vector and a number,
not both zero, by the multiplicative group.

## Main definitions

* `GromovWitten.CompletionCone V`: the pairs, with the action.
* `GromovWitten.borelToCompletion`: the map of their homotopy quotient to the projective completion.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

/-- A multiple of a non-zero vector is not zero. -/
theorem zero_smul_smul_ne {V : Type*} [MulAction ℂ V] {x : V} (h : (0 : ℂ) • x ≠ x) {t : ℂ}
    (ht : t ≠ 0) : (0 : ℂ) • t • x ≠ t • x := fun h' => h (by
  rw [← mul_smul, zero_mul] at h'
  conv_rhs => rw [← one_smul ℂ x, ← inv_mul_cancel₀ ht, mul_smul, ← h', ← mul_smul, mul_zero])

/-- The pairs of a vector and a number, not both zero. -/
def CompletionCone (V : Type) [MulAction ℂ V] : Type :=
  {q : V × ℂ // (0 : ℂ) • q.1 ≠ q.1 ∨ q.2 ≠ 0}

namespace CompletionCone

variable {V B : Type} [MulAction ℂ V]

instance : MulAction (Unit → ℂˣ) (CompletionCone V) where
  smul t q := ⟨((t () : ℂ) • q.1.1, t () * q.1.2), q.2.imp
    (fun h => zero_smul_smul_ne h (t ()).ne_zero) (mul_ne_zero (t ()).ne_zero)⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul _ _) (one_mul _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_assoc _ _ _))

/-- The action on a pair. -/
theorem coe_smul (t : Unit → ℂˣ) (q : CompletionCone V) :
    (t • q).1 = ((t () : ℂ) • q.1.1, t () * q.1.2) :=
  rfl

variable [TopologicalSpace V] [TopologicalSpace B]

instance : TopologicalSpace (CompletionCone V) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

instance [ContinuousSMul ℂ V] : ContinuousSMul (Unit → ℂˣ) (CompletionCone V) := by
  have h : Continuous fun p : (Unit → ℂˣ) × CompletionCone V => ((p.1 () : ℂˣ) : ℂ) :=
    Units.continuous_val.comp ((continuous_apply ()).comp continuous_fst)
  have h' : Continuous fun p : (Unit → ℂˣ) × CompletionCone V => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  exact ⟨((h.smul h'.fst).prodMk (h.mul h'.snd)).subtype_mk _⟩

variable (V) in
/-- The line through a pair. -/
def toCompletion : C(CompletionCone V, ProjectiveCompletion V) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

/-- The lines are the orbits. -/
theorem toCompletion_eq_iff {q q' : CompletionCone V} :
    toCompletion V q = toCompletion V q' ↔ ∃ t : Unit → ℂˣ, t • q = q' := by
  refine (Equivalence.quot_mk_eq_iff ⟨fun p => ⟨1, one_ne_zero, one_smul _ _, one_mul _⟩, ?_, ?_⟩
    q q').trans ⟨fun ⟨a, ha, h1, h2⟩ => ⟨fun _ => Units.mk0 a ha, Subtype.ext (Prod.ext h1 h2)⟩,
      fun ⟨t, ht⟩ => ⟨t (), (t ()).ne_zero, congrArg (·.1.1) ht, congrArg (·.1.2) ht⟩⟩
  · rintro p p' ⟨a, ha, h1, h2⟩
    exact ⟨a⁻¹, inv_ne_zero ha, by rw [← h1, inv_smul_smul₀ ha],
      by rw [← h2, inv_mul_cancel_left₀ ha]⟩
  · rintro p p' p'' ⟨a, ha, h1, h2⟩ ⟨b, hb, h3, h4⟩
    exact ⟨b * a, mul_ne_zero hb ha, by rw [mul_smul, h1, h3], by rw [mul_assoc, h2, h4]⟩

variable (V) in
/-- The map of the homotopy quotient to the projective completion. -/
def borelToCompletion : C(HomotopyQuotient Unit (CompletionCone V), ProjectiveCompletion V) :=
  ⟨Quotient.lift (fun a : CompletionCone V × (Unit → NonzeroSeq) => toCompletion V a.1)
    fun _ b hab => by
      obtain ⟨t, rfl⟩ := hab
      exact (toCompletion_eq_iff.2 ⟨t.1, rfl⟩).symm,
    ((toCompletion V).continuous.comp continuous_fst).quotient_lift _⟩

/-- A line belongs to the finite part when its number is not zero. -/
theorem toCompletion_mem_finitePart_iff {q : CompletionCone V} :
    toCompletion V q ∈ ProjectiveCompletion.finitePart V ↔ q.1.2 ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := (toCompletion_eq_iff (q := ⟨(x, 1), Or.inr one_ne_zero⟩)).1 hx
    exact mul_ne_zero (t ()).ne_zero one_ne_zero
  · intro h
    exact ⟨q.1.2⁻¹ • q.1.1, toCompletion_eq_iff.2 ⟨fun _ => Units.mk0 _ h, Subtype.ext (Prod.ext
      (smul_inv_smul₀ h q.1.1) (mul_one _))⟩⟩

variable (V) in
/-- The lines have the quotient topology. -/
theorem isQuotientMap_toCompletion : IsQuotientMap (toCompletion V) :=
  isQuotientMap_quot_mk

variable (V) in
/-- The finite part is open. -/
theorem isOpen_finitePart : IsOpen (ProjectiveCompletion.finitePart V) := by
  rw [← (isQuotientMap_toCompletion V).isOpen_preimage,
    show toCompletion V ⁻¹' ProjectiveCompletion.finitePart V = {q | q.1.2 ≠ 0} from
      Set.ext fun q => toCompletion_mem_finitePart_iff]
  exact isOpen_ne_fun (continuous_snd.comp continuous_subtype_val) continuous_const

variable (V) in
/-- The finite part of the homotopy quotient. -/
def borelFinite : Set (HomotopyQuotient Unit (CompletionCone V)) :=
  borelToCompletion V ⁻¹' ProjectiveCompletion.finitePart V

/-- The finite part of the homotopy quotient consists of the pairs with a number other than zero. -/
theorem mem_borelFinite_iff {q : CompletionCone V} {e : Unit → NonzeroSeq} :
    toHomotopyQuotient (q, e) ∈ borelFinite V ↔ q.1.2 ≠ 0 :=
  toCompletion_mem_finitePart_iff

end CompletionCone

end GromovWitten
