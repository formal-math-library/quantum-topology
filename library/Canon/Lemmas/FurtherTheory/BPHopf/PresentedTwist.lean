/-
Twists of presented braided monoidal categories.
-/
import Canon.CategoryTheory.Monoidal.Presented
import Canon.Lemmas.Pivotal.FullTwist
import Canon.TensorCat.Ribbon

/-!
# Twists of presented braided monoidal categories

A twist of a braided monoidal category presented on one generator is given by its value `t` on the
generator: on the tensor powers it is the balanced product of copies of `t`, the double braidings
followed by `t` on every factor.  It is natural as soon as it commutes with the operations.

## Main definitions

* `CategoryTheory.PROB.Presented.balanceApp t X`: the balanced product of copies of `t`.
* `CategoryTheory.PROB.Presented.twistOf t h`: the automorphism of the identity functor.

## Main results

* `CategoryTheory.PROB.Presented.isTwist_twistOf`: it is a twist.
-/

universe u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.PROB.Presented

variable {G : ℕ → ℕ → Type u} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}

/-- The balanced product of `n` copies of an endomorphism `t` of the generator. -/
def balance (t : (mk 1 : Presented R) ⟶ mk 1) : (n : ℕ) → ((mk n : Presented R) ⟶ mk n)
  | 0 => 𝟙 _
  | n + 1 => (Pivotal.monodromy (mk n) (mk 1) ≫ (balance t n ⊗ₘ t) :
      (mk n ⊗ mk 1 : Presented R) ⟶ mk n ⊗ mk 1)

variable (t : (mk 1 : Presented R) ⟶ mk 1)

/-- The balanced product of copies of an endomorphism `t` of the generator, on an object. -/
def balanceApp (X : Presented R) : X ⟶ X :=
  balance t X.rank

/-- The balanced product of one factor more. -/
theorem balanceApp_tensor_gen (X : Presented R) :
    balanceApp t (X ⊗ mk 1) = Pivotal.monodromy X (mk 1) ≫ (balanceApp t X ⊗ₘ t) :=
  rfl

/-- The left unitor of the generator is an identity. -/
theorem leftUnitor_conj (f : (mk 1 : Presented R) ⟶ mk 1) :
    (λ_ (mk 1 : Presented R)).hom ≫ f ≫ (λ_ (mk 1 : Presented R)).inv =
      (f : 𝟙_ (Presented R) ⊗ mk 1 ⟶ 𝟙_ (Presented R) ⊗ mk 1) := by
  rw [leftUnitor_eq]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The balanced product of one factor. -/
theorem balanceApp_gen : balanceApp t (mk 1) = t := by
  refine Eq.trans ?_ (leftUnitor_conj t)
  change Pivotal.monodromy (𝟙_ (Presented R)) (mk 1) ≫ (𝟙 (𝟙_ (Presented R)) ⊗ₘ t) = _
  simp [Pivotal.monodromy]

/-- The balanced product of a tensor product is that of the two parts. -/
theorem balanceApp_tensor (X Y : Presented R) :
    balanceApp t (X ⊗ Y) = Pivotal.monodromy X Y ≫ (balanceApp t X ⊗ₘ balanceApp t Y) := by
  obtain ⟨n⟩ := Y
  induction n with
  | zero =>
    have h : (ρ_ X).hom ≫ balanceApp t X ≫ (ρ_ X).inv = balanceApp t (X ⊗ 𝟙_ (Presented R)) := by
      rw [rightUnitor_eq]
      exact (Category.id_comp _).trans (Category.comp_id _)
    refine h.symm.trans ?_
    change _ = Pivotal.monodromy X (𝟙_ (Presented R)) ≫ (balanceApp t X ⊗ₘ 𝟙 (𝟙_ (Presented R)))
    simp [Pivotal.monodromy]
  | succ n ih =>
    have key := Pivotal.monodromy_comp_tensorHom_assoc (balanceApp t X) (balance t n) t
    have h : balanceApp t ((X ⊗ mk n) ⊗ mk 1) = Pivotal.monodromy (X ⊗ mk n) (mk 1) ≫
        ((Pivotal.monodromy X (mk n) ≫ (balanceApp t X ⊗ₘ balance t n)) ⊗ₘ t) := by
      rw [balanceApp_tensor_gen]
      exact congrArg (fun f => _ ≫ (f ⊗ₘ t)) ih
    refine (h.trans key.symm).trans ?_
    rw [associator_eq]
    refine (Category.id_comp _).trans ?_
    rw [← Category.assoc]
    exact Category.comp_id _

/-- The balanced product commutes with the braidings. -/
theorem braiding_comp_balanceApp (X Y : Presented R) :
    (β_ X Y).hom ≫ balanceApp t (Y ⊗ X) = balanceApp t (X ⊗ Y) ≫ (β_ X Y).hom := by
  rw [balanceApp_tensor, balanceApp_tensor]
  simp [Pivotal.monodromy]

/-- The balanced product commutes with every morphism if it commutes with the operations. -/
theorem homMk_comp_balanceApp (h : ∀ (a b : ℕ) (g : G a b),
      homMk (.op g) ≫ balanceApp t (mk b) = balanceApp t (mk a) ≫ homMk (.op g))
    {a b : ℕ} (w : Word G a b) :
    homMk w ≫ balanceApp t (mk b) = balanceApp t (mk a) ≫ homMk w := by
  induction w with
  | op g => exact h _ _ g
  | id a => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | comp v w hv hw => rw [homMk_comp, Category.assoc, hw, reassoc_of% hv]
  | @tensor a b c d v w hv hw =>
    have e : (homMk v ⊗ₘ homMk w) ≫ balanceApp t (mk b ⊗ mk d) =
        balanceApp t (mk a ⊗ mk c) ≫ (homMk v ⊗ₘ homMk w) := by
      rw [balanceApp_tensor, balanceApp_tensor, Category.assoc, tensorHom_comp_tensorHom, ← hv,
        ← hw, ← tensorHom_comp_tensorHom]
      rw [tensorHom_def (homMk v), Category.assoc, Category.assoc,
        reassoc_of% Pivotal.monodromy_naturality_right (mk b) (homMk w),
        reassoc_of% Pivotal.monodromy_naturality_left (homMk v) (mk c)]
    exact e
  | braid a b => exact braiding_comp_balanceApp t (mk a) (mk b)
  | braidInv a b =>
    have e : (β_ (mk a : Presented R) (mk b)).inv ≫ balanceApp t (mk a ⊗ mk b) =
        balanceApp t (mk b ⊗ mk a) ≫ (β_ (mk a : Presented R) (mk b)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, braiding_comp_balanceApp, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    exact e

instance balanceApp_isIso [IsIso t] (X : Presented R) : IsIso (balanceApp t X) := by
  obtain ⟨n⟩ := X
  induction n with
  | zero => exact inferInstanceAs (IsIso (𝟙 (𝟙_ (Presented R))))
  | succ n ih =>
    have : IsIso (Pivotal.monodromy (mk n : Presented R) (mk 1)) := by
      unfold Pivotal.monodromy
      infer_instance
    exact inferInstanceAs (IsIso (Pivotal.monodromy (mk n : Presented R) (mk 1) ≫
      (balanceApp t (mk n) ⊗ₘ t)))

/-- The automorphism of the identity functor given by an automorphism of the generator that
commutes with the operations. -/
noncomputable def twistOf [IsIso t] (h : ∀ (a b : ℕ) (g : G a b),
      homMk (.op g) ≫ balanceApp t (mk b) = balanceApp t (mk a) ≫ homMk (.op g)) :
    𝟭 (Presented R) ≅ 𝟭 (Presented R) :=
  NatIso.ofComponents (fun X => (asIso (balanceApp t X) : X ≅ X)) fun f => by
    obtain ⟨w, rfl⟩ := homMk_surjective f
    exact homMk_comp_balanceApp t h w

/-- It is a twist. -/
theorem isTwist_twistOf [IsIso t] (h : ∀ (a b : ℕ) (g : G a b),
      homMk (.op g) ≫ balanceApp t (mk b) = balanceApp t (mk a) ≫ homMk (.op g)) :
    TensorCat.IsTwist (twistOf t h) := fun X Y =>
  (balanceApp_tensor t X Y).trans (Category.assoc _ _ _)

end CategoryTheory.PROB.Presented
