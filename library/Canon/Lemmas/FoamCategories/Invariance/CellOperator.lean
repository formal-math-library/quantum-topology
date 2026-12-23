/-
The operator of a 2-morphism of a presented bicategory.
-/
import Canon.Bicategory.Presented
import Canon.Lemmas.Bicategory.PresentedCalc

/-!
# The operator of a 2-morphism

A 2-morphism `η : f ⟶ g` of a presented bicategory acts on the families of 2-morphisms with its
source object by composition at the word of `f` (`FoamCat.opOf`).  For the class of a span of
diagrams this is the projected operator of the span (`FoamCat.opOf_cell`), so 2-morphisms can be
compared by computing with operators (`FoamCat.opOf_injective`).

## Main results

* `FoamCat.opOf_comp`, `FoamCat.opOf_id`, `FoamCat.opOf_injective`, `FoamCat.opOf_cell`.
-/

open CategoryTheory PresentedBicategory

universe u₁ u₂ u₃ u₄

namespace FoamCat

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]
  {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)}
  {a b : PresentedBicategory k act reg dom cod R} {f g l : a ⟶ b}

open Classical in
/-- The operator of a 2-morphism `η : f ⟶ g`: the entries at the word of `f` are those at the
word of `g` composed with `η`, the others are zero. -/
noncomputable def opOf (η : f ⟶ g) : Module.End k (Fam k act reg dom cod R a.as) where
  toFun F w z := if h : w = f.1 then h ▸ Hom₂.comp η (F g.1 z) else 0
  map_add' F F' := by
    funext w z
    by_cases h : w = f.1
    · subst h
      simp [Hom₂.comp_add]
    · simp [h]
  map_smul' r F := by
    funext w z
    by_cases h : w = f.1
    · subst h
      simp [Hom₂.comp_smul]
    · simp [h]

/-- The entries of the operator at the word of the source. -/
theorem opOf_apply_self (η : f ⟶ g) (F : Fam k act reg dom cod R a.as) (z : List L) :
    opOf η F f.1 z = Hom₂.comp η (F g.1 z) := by
  classical
  exact dif_pos rfl

/-- The entries of the operator at the other words. -/
theorem opOf_apply_of_ne (η : f ⟶ g) (F : Fam k act reg dom cod R a.as) {w : List L}
    (hw : w ≠ f.1) (z : List L) : opOf η F w z = 0 := by
  classical
  exact dif_neg hw

/-- An operator with the entries of the composition with `η` is the operator of `η`. -/
theorem opOf_eq_of_apply {η : f ⟶ g} {T : Module.End k (Fam k act reg dom cod R a.as)}
    (h : ∀ F z, T F f.1 z = Hom₂.comp η (F g.1 z))
    (h0 : ∀ F w z, w ≠ f.1 → T F w z = 0) : opOf η = T := by
  refine LinearMap.ext fun F => funext fun w => funext fun z => ?_
  by_cases hw : w = f.1
  · subst hw
    rw [opOf_apply_self, h]
  · rw [opOf_apply_of_ne η F hw, h0 F w z hw]

/-- The operator of a composite is the product of the operators. -/
theorem opOf_comp (η : f ⟶ g) (θ : g ⟶ l) : opOf (η ≫ θ) = opOf η * opOf θ := by
  refine opOf_eq_of_apply (fun F z => ?_) fun F w z hw => opOf_apply_of_ne η _ hw z
  rw [Module.End.mul_apply, opOf_apply_self, opOf_apply_self]
  exact (Hom₂.comp_assoc _ _ _).symm

variable (f) in
/-- The operator of an identity is the projection onto the entries at its word. -/
theorem opOf_id : opOf (𝟙 f) = wordProj k act reg dom cod R a.as f.1 := by
  refine opOf_eq_of_apply (fun F z => ?_) fun F w z hw => ?_
  · rw [wordProj_apply_self]
    exact (Hom₂.one_comp _).symm
  · classical
    rw [wordProj_apply, if_neg hw]

/-- The operator of the class of a span of diagrams is the projected operator of the span. -/
theorem opOf_cell {m : PreCell k L G} (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
    opOf (cell f g m hm) =
      wordProj k act reg dom cod R a.as f.1 * rep k act reg dom cod R a.as m := by
  refine opOf_eq_of_apply (fun F z => ?_) fun F w z hw => ?_
  · rw [Module.End.mul_apply, wordProj_apply_self, rep_apply_of_mem_cells hm]
    rfl
  · classical
    rw [Module.End.mul_apply, wordProj_apply, if_neg hw]

/-- A 2-morphism is determined by its operator. -/
theorem opOf_injective : Function.Injective (opOf : (f ⟶ g) → _) := by
  intro η θ h
  have h1 := congrFun (congrFun (LinearMap.congr_fun h (idFam k act reg dom cod R a.as)) f.1) g.1
  rw [opOf_apply_self, opOf_apply_self, idFam_self, Hom₂.comp_one, Hom₂.comp_one] at h1
  exact h1

/-- The operator of a sum is the sum of the operators. -/
theorem opOf_add (η θ : f ⟶ g) : opOf (η + θ) = opOf η + opOf θ := by
  refine opOf_eq_of_apply (fun F z => ?_) fun F w z hw => ?_
  · show opOf η F f.1 z + opOf θ F f.1 z = _
    rw [opOf_apply_self, opOf_apply_self]
    exact (Hom₂.add_comp _ _ _).symm
  · show opOf η F w z + opOf θ F w z = 0
    rw [opOf_apply_of_ne η F hw, opOf_apply_of_ne θ F hw, add_zero]

/-- The operator of a multiple is the multiple of the operator. -/
theorem opOf_smul (r : k) (η : f ⟶ g) : opOf (r • η) = r • opOf η := by
  refine opOf_eq_of_apply (fun F z => ?_) fun F w z hw => ?_
  · show r • opOf η F f.1 z = _
    rw [opOf_apply_self]
    exact (Hom₂.smul_comp _ _ _).symm
  · show r • opOf η F w z = 0
    rw [opOf_apply_of_ne η F hw, smul_zero]

/-- The operator of zero is zero. -/
@[simp] theorem opOf_zero : opOf (0 : f ⟶ g) = 0 := by
  have h := opOf_smul (0 : k) (0 : f ⟶ g)
  rwa [zero_smul, zero_smul] at h

end FoamCat
