/-
Maps that agree up to a unit, and composites along a square grid of such maps.
-/
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Maps up to units

Agreement up to a unit is a congruence for composition.  So when the squares of a grid commute up
to units, two sequences of moves commute up to a unit.

## Main definitions

* `FoamCat.EqUpToUnit`: agreement up to a unit.
* `FoamCat.seqComp`: the composite of the first maps of a sequence.

## Main results

* `FoamCat.eqUpToUnit_seqComp_grid`: two sequences of moves commute.
-/

open CategoryTheory

namespace FoamCat

variable {C : Type*} [Category C]

/-- The composite of the first maps of a sequence. -/
def seqComp {X : ℕ → C} (f : ∀ n, X n ⟶ X (n + 1)) : ∀ n, X 0 ⟶ X n
  | 0 => 𝟙 _
  | n + 1 => seqComp f n ≫ f n

variable (k : Type) [CommRing k] [Preadditive C] [Linear k C] {X Y Z : C}

/-- The maps agree up to a unit. -/
def EqUpToUnit (f g : X ⟶ Y) : Prop :=
  ∃ c : kˣ, f = (c : k) • g

variable {k}

/-- Agreement up to a unit is reflexive. -/
@[refl] theorem EqUpToUnit.refl (f : X ⟶ Y) : EqUpToUnit k f f :=
  ⟨1, by rw [Units.val_one, one_smul]⟩

/-- Equal maps agree. -/
theorem EqUpToUnit.of_eq {f g : X ⟶ Y} (h : f = g) : EqUpToUnit k f g :=
  h ▸ .refl f

/-- Agreement up to a unit is symmetric. -/
@[symm] theorem EqUpToUnit.symm {f g : X ⟶ Y} : EqUpToUnit k f g → EqUpToUnit k g f :=
  fun ⟨c, h⟩ => ⟨c⁻¹, by rw [h, smul_smul, Units.inv_mul, one_smul]⟩

/-- Agreement up to a unit is transitive. -/
@[trans] theorem EqUpToUnit.trans {f g h : X ⟶ Y} :
    EqUpToUnit k f g → EqUpToUnit k g h → EqUpToUnit k f h :=
  fun ⟨c, e⟩ ⟨d, e'⟩ => ⟨c * d, by rw [e, e', smul_smul, Units.val_mul]⟩

/-- Agreement up to a unit respects composition. -/
theorem EqUpToUnit.comp {f f' : X ⟶ Y} {g g' : Y ⟶ Z} :
    EqUpToUnit k f f' → EqUpToUnit k g g' → EqUpToUnit k (f ≫ g) (f' ≫ g') :=
  fun ⟨c, e⟩ ⟨d, e'⟩ => ⟨c * d, by
    rw [e, e', Linear.smul_comp, Linear.comp_smul, smul_smul, Units.val_mul]⟩

/-- A common map before. -/
theorem EqUpToUnit.comp_left (f : X ⟶ Y) {g g' : Y ⟶ Z} (h : EqUpToUnit k g g') :
    EqUpToUnit k (f ≫ g) (f ≫ g') :=
  (EqUpToUnit.refl f).comp h

/-- A common map after. -/
theorem EqUpToUnit.comp_right {f f' : X ⟶ Y} (h : EqUpToUnit k f f') (g : Y ⟶ Z) :
    EqUpToUnit k (f ≫ g) (f' ≫ g) :=
  h.comp (EqUpToUnit.refl g)

/-- **A grid**: in a grid `G p q` whose squares commute up to units, all of the first moves and
then all of the second agree with the second and then the first. -/
theorem eqUpToUnit_seqComp_grid {G : ℕ → ℕ → C} (a : ∀ q p, G p q ⟶ G (p + 1) q)
    (b : ∀ p q, G p q ⟶ G p (q + 1)) : ∀ M N,
    (∀ p < M, ∀ q < N, EqUpToUnit k (a q p ≫ b (p + 1) q) (b p q ≫ a (q + 1) p)) →
      EqUpToUnit k (seqComp (a 0) M ≫ seqComp (b M) N) (seqComp (b 0) N ≫ seqComp (a N) M)
  | _, 0, _ => .of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)
  | M, N + 1, h => by
    have ih := eqUpToUnit_seqComp_grid a b M N fun p hp q hq => h p hp q (hq.trans N.lt_succ_self)
    have past : ∀ p ≤ M, EqUpToUnit k (seqComp (a N) p ≫ b p N)
        (b 0 N ≫ seqComp (a (N + 1)) p) := fun p hp => by
      induction p with
      | zero => exact .of_eq (by simp [seqComp])
      | succ p ihp =>
        simp only [seqComp, Category.assoc]
        have h₁ := (h p hp N N.lt_succ_self).comp_left (seqComp (a N) p)
        have h₂ := (ihp (Nat.le_of_succ_le hp)).comp_right (a (N + 1) p)
        simp only [Category.assoc] at h₂
        exact h₁.trans h₂
    simp only [seqComp]
    have h₁ := ih.comp_right (b M N)
    have h₂ := (past M le_rfl).comp_left (seqComp (b 0) N)
    simp only [Category.assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂

end FoamCat
