/-
Least projective covers and resolutions with bounds read on Ext into simple objects.
-/
import Canon.Lemmas.FloerLinks.Homology.BoundedResolution
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Simple

/-!
# Least covers

In an abelian category whose objects have a size that drops at proper subobjects and quotients, a
projective cover of least size is superfluous: no map from it to a simple object is nonzero on its
kernel. So an object has a resolution with linearly growing bounds as soon as, in each degree,
its `Ext` into the simple objects below the growing bound vanishes.

## Main results

* `FloerLinks.exists_superfluous_cover`
* `FloerLinks.exists_simple_quotient`
* `FloerLinks.isResolvable_of_subsingleton_ext`
-/

universe w v u

open CategoryTheory Limits

namespace FloerLinks

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- An object that is not zero has a simple quotient. -/
theorem exists_simple_quotient (size : A → ℕ)
    (hquot : ∀ {X Y : A} (f : X ⟶ Y) [Epi f], ¬IsIso f → size Y < size X) {X : A}
    (hX : ¬IsZero X) : ∃ (N : A) (g : X ⟶ N), Simple N ∧ Epi g := by
  classical
  have hex : ∃ n, ∃ (N : A) (g : X ⟶ N), Epi g ∧ ¬IsZero N ∧ size N = n :=
    ⟨_, X, 𝟙 X, inferInstance, hX, rfl⟩
  obtain ⟨N, g, hg, hN, hn⟩ := Nat.find_spec hex
  refine ⟨N, g, ⟨fun {Y} f _ => ⟨fun _ h0 => ?_, fun h0 => by_contra fun hf => ?_⟩⟩, hg⟩
  · subst h0
    exact hN ((IsZero.iff_id_eq_zero _).2 ((cancel_epi (0 : Y ⟶ N)).1 (by simp)))
  · by_cases he : IsZero (cokernel f)
    · have : Epi f := Abelian.epi_of_cokernel_π_eq_zero f (he.eq_of_tgt _ _)
      exact hf (isIso_of_mono_of_epi f)
    · refine Nat.find_min hex (hn ▸ hquot (cokernel.π f) fun _ => h0 ?_)
        ⟨_, g ≫ cokernel.π f, inferInstance, he, rfl⟩
      exact (cancel_mono (cokernel.π f)).1 ((cokernel.condition f).trans zero_comp.symm)

/-- **A least cover is superfluous.** An object with a projective cover in a class closed under
subobjects has one there on whose kernel every map to a simple object vanishes. -/
theorem exists_superfluous_cover (size : A → ℕ)
    (hsub : ∀ {X Y : A} (f : X ⟶ Y) [Mono f], ¬IsIso f → size X < size Y)
    (hquot : ∀ {X Y : A} (f : X ⟶ Y) [Epi f], ¬IsIso f → size Y < size X)
    {L : ObjectProperty A} (hL : ∀ {X Y : A} (f : X ⟶ Y) [Mono f], L Y → L X) {X P₀ : A}
    (π₀ : P₀ ⟶ X) [Projective P₀] [Epi π₀] (h₀ : L P₀) :
    ∃ (P : A) (π : P ⟶ X), Projective P ∧ L P ∧ Epi π ∧
      ∀ (N : A), Simple N → ∀ g : P ⟶ N, kernel.ι π ≫ g = 0 := by
  classical
  have hex : ∃ n, ∃ (P : A) (π : P ⟶ X), Projective P ∧ L P ∧ Epi π ∧ size P = n :=
    ⟨_, P₀, π₀, inferInstance, h₀, inferInstance, rfl⟩
  obtain ⟨P, π, hP, hLP, hπ, hsize⟩ := Nat.find_spec hex
  refine ⟨P, π, hP, hLP, hπ, fun N hN g => by_contra fun hne => ?_⟩
  have : Epi (kernel.ι π ≫ g) := epi_of_nonzero_to_simple hne
  have : Epi (kernel.ι g ≫ π) := by
    rw [epi_iff_surjective_up_to_refinements]
    intro T y
    obtain ⟨T₁, τ₁, _, x, hx⟩ := surjective_up_to_refinements_of_epi π y
    obtain ⟨T₂, τ₂, _, z, hz⟩ := surjective_up_to_refinements_of_epi (kernel.ι π ≫ g) (x ≫ g)
    refine ⟨T₂, τ₂ ≫ τ₁, inferInstance,
      kernel.lift g (τ₂ ≫ x - z ≫ kernel.ι π) (by simp [hz]), ?_⟩
    simp [hx]
  let f₀ : P ⟶ P := Projective.factorThru π (kernel.ι g ≫ π) ≫ kernel.ι g
  -- an endomorphism over the object that kills the map and has least image
  have hfix : ∃ n, ∃ (I : A) (p : P ⟶ I) (i : I ⟶ P), Epi p ∧ Mono i ∧
      (p ≫ i) ≫ π = π ∧ (p ≫ i) ≫ g = 0 ∧ size I = n :=
    ⟨_, _, Abelian.factorThruImage f₀, Abelian.image.ι f₀, inferInstance, inferInstance,
      by simp [f₀], by simp [f₀], rfl⟩
  obtain ⟨I, p, i, _, _, hpπ, hpg, hI⟩ := Nat.find_spec hfix
  have hip : IsIso (i ≫ p) := by
    have hle : ¬size (Abelian.image (i ≫ p)) < size I := fun hlt =>
      Nat.find_min hfix (hI ▸ hlt)
        ⟨_, p ≫ Abelian.factorThruImage (i ≫ p), Abelian.image.ι (i ≫ p) ≫ i, inferInstance,
          inferInstance, by simp [Category.assoc, ← Category.assoc p i π, hpπ], by
            simp [Category.assoc, hpg], rfl⟩
    have : IsIso (Abelian.image.ι (i ≫ p)) := by_contra fun h => hle (hsub _ h)
    have : Epi (i ≫ p) := by
      rw [← Abelian.image.fac (i ≫ p)]
      infer_instance
    exact by_contra fun h => lt_irrefl _ (hquot _ h)
  have hr : i ≫ p ≫ inv (i ≫ p) = 𝟙 I := by simp [← Category.assoc]
  have : Projective I := (Retract.mk i (p ≫ inv (i ≫ p)) hr).projective
  have : Epi (i ≫ π) := by
    have : Epi (p ≫ i ≫ π) := by
      rw [← Category.assoc, hpπ]
      exact hπ
    exact epi_of_epi p _
  have hle : ¬size I < size P := fun hlt =>
    Nat.find_min hex (hsize ▸ hlt) ⟨I, i ≫ π, inferInstance, hL i hLP, inferInstance, rfl⟩
  have : IsIso i := by_contra fun h => hle (hsub i h)
  have : IsIso p := by_contra fun h => hle (hquot p h)
  exact hne (by rw [(cancel_epi (p ≫ i)).1 (hpg.trans comp_zero.symm), comp_zero])

/-- **Resolutions from `Ext` into simple objects.** Suppose an object with no map to the simple
test objects of bound `n` has a projective cover in `Low (n - c)`. Then an object whose `p`-th
`Ext` into those of bound `b + p D` vanishes, for every `p`, is resolvable at `b - c` with slope
`D`. -/
theorem isResolvable_of_subsingleton_ext [HasExt.{w} A] (size : A → ℕ)
    (hsub : ∀ {X Y : A} (f : X ⟶ Y) [Mono f], ¬IsIso f → size X < size Y)
    (hquot : ∀ {X Y : A} (f : X ⟶ Y) [Epi f], ¬IsIso f → size Y < size X)
    {Low Test : ℤ → ObjectProperty A}
    (hlow : ∀ n {X Y : A} (f : X ⟶ Y) [Mono f], Low n Y → Low n X)
    (hsimple : ∀ n N, Test n N → Simple N) {c : ℤ}
    (hcover : ∀ n X, (∀ N, Test n N → ∀ f : X ⟶ N, f = 0) →
      ∃ (P : A) (π : P ⟶ X), Projective P ∧ Low (n - c) P ∧ Epi π)
    {D b : ℤ} {X : A}
    (hX : ∀ (p : ℕ) N, Test (b + p * D) N → Subsingleton (Abelian.Ext X N p)) :
    IsResolvable Low D (b - c) X := by
  refine ⟨fun n Y => ∀ (p : ℕ) N, Test (n + c + p * D) N → Subsingleton (Abelian.Ext Y N p),
    fun p N hN => hX p N (by rwa [sub_add_cancel] at hN), fun n Y hY => ?_⟩
  obtain ⟨P₀, π₀, _, hP₀, _⟩ := hcover (n + c) Y fun N hN f => by
    have := hY 0 N (by simpa using hN)
    exact (Abelian.Ext.mk₀_bijective Y N).1 (Subsingleton.elim _ _)
  rw [add_sub_cancel_right] at hP₀
  obtain ⟨P, π, hP, hPlow, hπ, hker⟩ :=
    exists_superfluous_cover size hsub hquot (hlow n) π₀ hP₀
  refine ⟨P, π, hP, hPlow, hπ, fun p N hN => subsingleton_of_forall_eq 0 fun x => ?_⟩
  have hS : (ShortComplex.mk (kernel.ι π) π (kernel.condition π)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
  have := hY (p + 1) N (by
    convert hN using 1
    push_cast
    ring_nf)
  obtain ⟨x₂, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS N x (add_comm 1 p)
    (Subsingleton.elim _ _)
  cases p with
  | zero =>
    obtain ⟨g, rfl⟩ := (Abelian.Ext.mk₀_bijective P N).2 x₂
    rw [Abelian.Ext.mk₀_comp_mk₀]
    show Abelian.Ext.mk₀ (kernel.ι π ≫ g) = 0
    rw [hker N (hsimple _ N hN) g, Abelian.Ext.mk₀_zero]
  | succ p =>
    rw [Abelian.Ext.eq_zero_of_projective x₂, Abelian.Ext.comp_zero]

end FloerLinks
