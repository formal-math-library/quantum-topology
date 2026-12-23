/-
Morphisms between one-dimensional graded vector spaces.
-/
import Canon.TensorCat.VecG

/-!
# Morphisms between products of lines

In the category of graded vector spaces a morphism between products of one-dimensional objects has
one matrix entry.

* `FurtherTheory.FourthInvariant.HasEntry`: the entry, with its rules for composition and the tensor
  product.
* `FurtherTheory.FourthInvariant.lineIso_pentagon`: identifications of products of lines commute up
  to the entry of the morphism that exchanges two of them.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory groupCohomology TensorCat VecG

universe u v

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- All entries of `f` are `r`. -/
def HasEntry {X Y : VecG k ω} (f : X ⟶ Y) (r : k) : Prop := ∀ i j, mat f i j = r

section Rules

variable {X Y Z : VecG k ω}

theorem HasEntry.comp [Subsingleton Y.ι] [Nonempty Y.ι] {f : X ⟶ Y} {g : Y ⟶ Z} {r s : k}
    (hf : HasEntry f r) (hg : HasEntry g s) : HasEntry (f ≫ g) (r * s) := fun i j => by
  rw [mat_comp_apply, Fintype.sum_subsingleton _ (Classical.arbitrary Y.ι), hf, hg]

theorem HasEntry.whiskerRight [Subsingleton Z.ι] {f : X ⟶ Y} {r : k} (hf : HasEntry f r) :
    HasEntry (f ▷ Z) r := fun p q => by
  rw [mat_whiskerRight, if_pos (Subsingleton.elim _ _), hf]

theorem HasEntry.whiskerLeft [Subsingleton Z.ι] {f : X ⟶ Y} {r : k} (hf : HasEntry f r) :
    HasEntry (Z ◁ f) r := fun p q => by
  rw [mat_whiskerLeft, if_pos (Subsingleton.elim _ _), hf]

theorem HasEntry.smul {f : X ⟶ Y} {r : k} (c : k) (hf : HasEntry f r) :
    HasEntry (c • f) (c * r) := fun i j => by
  rw [mat_smul, Matrix.smul_apply, smul_eq_mul, hf]

theorem HasEntry.ext {f g : X ⟶ Y} {r s : k} (hf : HasEntry f r) (hg : HasEntry g s)
    (h : r = s) : f = g :=
  hom_ext fun i j => ((hf i j).trans h).trans (hg i j).symm

theorem hasEntry_mono [Subsingleton Y.ι] {e : X.ι ≃ Y.ι} {he : Obj.DegPreserving X Y e}
    {s : X.ι → k} {r : k} (hs : ∀ i, s i = r) : HasEntry (mono e he s) r := fun i j => by
  rw [mat_mono_apply, if_pos (Subsingleton.elim _ _), hs]

end Rules

/-- A line has one basis vector. -/
theorem subsingleton_single (a : G) : Subsingleton (single k ω a).ι :=
  inferInstanceAs (Subsingleton PUnit)

/-- A line has a basis vector. -/
theorem nonempty_single (a : G) : Nonempty (single k ω a).ι := ⟨PUnit.unit⟩

/-- A product of objects with one basis vector has one. -/
theorem subsingleton_tensor (X Y : VecG k ω) [Subsingleton X.ι] [Subsingleton Y.ι] :
    Subsingleton (X ⊗ Y).ι :=
  inferInstanceAs (Subsingleton (X.ι × Y.ι))

/-- A product of objects with basis vectors has one. -/
theorem nonempty_tensor (X Y : VecG k ω) [Nonempty X.ι] [Nonempty Y.ι] : Nonempty (X ⊗ Y).ι :=
  inferInstanceAs (Nonempty (X.ι × Y.ι))

attribute [local instance] subsingleton_single nonempty_single subsingleton_tensor nonempty_tensor

variable (k ω) in
/-- Products of lines of the same total degree are isomorphic. -/
def lineIso {a b d e : G} (h : a * b = d * e) :
    single k ω a ⊗ single k ω b ≅ single k ω d ⊗ single k ω e :=
  monoIso (Equiv.refl (PUnit × PUnit)) (fun _ => h.symm) fun _ => 1

/-- When the associators of lines are trivial, five identifications of products of lines commute up
to the entry of the morphism `t` that exchanges two of them. -/
theorem lineIso_pentagon (hω : ∀ a b c, ω.1 a b c = 1) {a b c d e f g i j l : G}
    (h₁ : a * b = d * e) (h₂ : d * c = f * g) (h₃ : b * c = i * j) (h₄ : a * i = f * l)
    (h₅ : l * j = g * e) {t : single k ω e ⊗ single k ω c ⟶ single k ω c ⊗ single k ω e} {r : k}
    (ht : HasEntry t r) :
    (α_ _ _ _).inv ≫ (lineIso k ω h₁).hom ▷ single k ω c ≫ (α_ _ _ _).hom ≫ single k ω d ◁ t ≫
        (α_ _ _ _).inv ≫ (lineIso k ω h₂).hom ▷ single k ω e ≫ (α_ _ _ _).hom =
      r • (single k ω a ◁ (lineIso k ω h₃).hom ≫ (α_ _ _ _).inv ≫
        (lineIso k ω h₄).hom ▷ single k ω j ≫ (α_ _ _ _).hom ≫
          single k ω f ◁ (lineIso k ω h₅).hom) := by
  have hψ {a b d e : G} (h : a * b = d * e) : HasEntry (lineIso k ω h).hom 1 := fun p q => by
    simp only [lineIso, monoIso]
    exact hasEntry_mono (fun _ => Units.val_one) p q
  have hα (a b c : G) : HasEntry (α_ (single k ω a) (single k ω b) (single k ω c)).hom 1 :=
    fun p q => by
      rw [associator_hom_eq]
      exact hasEntry_mono (fun _ => (congrArg Units.val (hω _ _ _)).trans Units.val_one) p q
  have hα' (a b c : G) : HasEntry (α_ (single k ω a) (single k ω b) (single k ω c)).inv 1 := by
    rw [associator_inv_eq]
    exact hasEntry_mono fun _ => (congrArg (fun x : kˣ => ((x⁻¹ : kˣ) : k)) (hω _ _ _)).trans
      ((congrArg Units.val inv_one).trans Units.val_one)
  exact HasEntry.ext ((hα' _ _ _).comp ((hψ h₁).whiskerRight.comp ((hα _ _ _).comp
      (ht.whiskerLeft.comp ((hα' _ _ _).comp ((hψ h₂).whiskerRight.comp (hα _ _ _)))))))
    (((hψ h₃).whiskerLeft.comp ((hα' _ _ _).comp ((hψ h₄).whiskerRight.comp
      ((hα _ _ _).comp (hψ h₅).whiskerLeft)))).smul _) (by simp)

end FurtherTheory.FourthInvariant

end
