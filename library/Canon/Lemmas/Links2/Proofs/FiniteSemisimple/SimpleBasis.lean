/-
Simple bases of abelian categories and the multiplicities of their members.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.SimpleBasis
import Canon.Lemmas.Links2.FiniteSemisimple.SimpleBasis
import Canon.Lemmas.TensorCat.CompositionMultiplicity

/-!
# Simple bases

The proofs on dualizable tensor categories work with a finite family of nonzero objects of a linear
category, orthogonal to each other, of which every object is a finite sum
(`FusionFieldTheory.Dualizable.SimpleBasis`).  In an abelian category this is the official notion of
a basis of simple objects, and the multiplicity of a member in an object, which the proofs define by
dimensions, is the official multiplicity in a Jordan–Hölder series.

## Main results

* `Published2.Links.FiniteSemisimple.simpleBasisEquiv`: the two notions of a basis.
* `Published2.Links.FiniteSemisimple.mult_eq`: the two multiplicities.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TensorCat
open FusionFieldTheory.Dualizable (SimpleBasis)
open Published2.FiniteSemisimple (IsSimpleBasis isSimpleBasis_iff)

universe w v u

noncomputable section

namespace Published2.Links.FiniteSemisimple

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- The members of a simple basis of the proofs are officially a basis of simple objects. -/
theorem isSimpleBasis_obj (S : SimpleBasis k C) : IsSimpleBasis k S.obj := by
  refine isSimpleBasis_iff.2 ⟨inferInstance, S.hom_finite,
    fun s h => S.id_ne_zero s (h.eq_of_src _ _), fun _ _ h f => S.eq_zero h f, fun X => ?_⟩
  obtain ⟨n, σ, i, p, hip, hne, hsum⟩ := S.exists_decomposition X
  refine ⟨n, σ, { pt := X, π := p, ι := i, ι_π := fun q r => ?_ }, ⟨isBilimitOfTotal _ hsum⟩,
    ⟨Iso.refl X⟩⟩
  split_ifs with h
  · subst h
    exact hip q
  · exact hne q r h

/-- A finite basis of simple objects, as a simple basis of the proofs. -/
def simpleBasis {ι : Type} [Fintype ι] {S : ι → C} (h : IsSimpleBasis k S) : SimpleBasis k C where
  Index := ι
  obj := S
  hom_finite := h.isFiniteSemisimple.2.1
  id_ne_zero s := have := h.simple s; id_nonzero (S s)
  eq_zero hst := (isSimpleBasis_iff.1 h).2.2.2.1 _ _ hst
  exists_decomposition X := by
    obtain ⟨n, σ, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_bicone X
    refine ⟨n, σ, fun q => b.ι q ≫ e.hom, fun q => e.inv ≫ b.π q, fun q => by simp,
      fun q r hqr => by simp [bicone_ι_π_ne b hqr], ?_⟩
    have h' := congrArg (e.inv ≫ · ≫ e.hom) (IsBilimit.total hb)
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using h'

/-- **In an abelian category the simple bases of the proofs are the finite bases of simple
objects.** -/
def simpleBasisEquiv :
    SimpleBasis k C ≃ Σ (ι : Type) (_ : Fintype ι), {S : ι → C // IsSimpleBasis k S} where
  toFun S := ⟨S.Index, S.fintype, S.obj, isSimpleBasis_obj S⟩
  invFun p := @simpleBasis _ _ _ _ _ _ p.1 p.2.1 p.2.2.1 p.2.2.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- A finite direct sum of simple objects has a Jordan–Hölder series with these objects. -/
theorem compositionValue_of_decomposition {A : Type*} [AddCommMonoid A] (φ : C → A) (n : ℕ) :
    ∀ {X : C} {Y : Fin n → C} (i : ∀ q, Y q ⟶ X) (p : ∀ q, X ⟶ Y q), (∀ q, Simple (Y q)) →
      (∀ q, i q ≫ p q = 𝟙 _) → (∀ q r, q ≠ r → i q ≫ p r = 0) → ∑ q, p q ≫ i q = 𝟙 X →
        CompositionValue φ X (∑ q, φ (Y q)) := by
  induction n with
  | zero =>
    intro X Y i p _ _ _ h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h ⊢
    exact .zero X ((IsZero.iff_id_eq_zero X).2 h.symm)
  | succ n ih =>
    intro X Y i p hY hip hne hsum
    let q := p (Fin.last n)
    have : IsSplitEpi q := ⟨⟨_, hip (Fin.last n)⟩⟩
    rw [Fin.sum_univ_castSucc] at hsum ⊢
    refine .of_kernel q (hY _) (ih
      (fun r => kernel.lift q (i r.castSucc) (hne _ _ r.castSucc_ne_last))
      (fun r => kernel.ι q ≫ p r.castSucc) (fun r => hY _) (fun r => ?_) (fun r s h => ?_) ?_)
    · rw [kernel.lift_ι_assoc, hip]
    · rw [kernel.lift_ι_assoc, hne _ _ fun h' => h (Fin.castSucc_injective n h')]
    · refine (cancel_mono (kernel.ι q)).1 ?_
      have h := congrArg (kernel.ι q ≫ ·) hsum
      simp only [Preadditive.comp_add, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
        kernel.lift_ι, Category.comp_id, Category.id_comp] at h ⊢
      rwa [kernel.condition_assoc, zero_comp, add_zero] at h

/-- **The multiplicity of a member of a simple basis in an object**, defined in the proofs by the
dimensions of spaces of morphisms, is the multiplicity of this simple object in the Jordan–Hölder
series of the object, for every simple basis of an abelian category. -/
theorem mult_eq (S : SimpleBasis k C) (s : S.Index) (X : C) :
    S.mult s X = compositionMultiplicity X (S.obj s) := by
  classical
  have hS := isSimpleBasis_obj S
  obtain ⟨n, σ, i, p, hip, hne, hsum⟩ := S.exists_decomposition X
  rw [compositionMultiplicity_eq_of_compositionValue (compositionValue_of_decomposition
    (isoIndicator (S.obj s)) n i p (fun q => hS.simple _) hip hne hsum)]
  refine Nat.eq_of_mul_eq_mul_right (S.finrank_end_pos s) ?_
  have := fun q => S.hom_finite (S.obj s) (S.obj (σ q))
  rw [S.mult_mul, FusionFieldTheory.Dualizable.finrank_hom_eq_sum i p hip hne hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← S.mult_mul s (S.obj (σ q)), isoIndicator]
  split_ifs with h
  · obtain rfl := hS.eq_of_iso h.some
    rw [S.mult_self]
  · rw [S.mult_of_ne fun e => h ⟨eqToIso (by rw [e])⟩]

end Published2.Links.FiniteSemisimple
