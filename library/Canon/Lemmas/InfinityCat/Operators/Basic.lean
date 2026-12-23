import Canon.InfinityCat.Dualisable

/-!
# Categories of operators

An ordinary category `P : E ⥤ Fin_*` of operators has a coCartesian lift of every pointed map, a
tuple of every finite family of objects over `{*, 1}`, and a morphism into a tuple is the same as a
family of morphisms into its members over the composites with the maps `ρ^i`.  Such a morphism is
then determined by its components alone, as a pointed map is determined by its composites with
the `ρ^i`, and it is coCartesian as soon as all its components are.

These are the properties of the homotopy category of a symmetric monoidal infinity-category that
make the fibre over `{*, 1}` a symmetric monoidal category.

See more: Lurie, *Higher algebra*, Remark 2.1.2.18 and Section 2.1.1.

## Main results

* `InfinityCat.IsOperatorTuple.hom_ext`: a morphism into a tuple is determined by its components.
* `InfinityCat.IsOperatorTuple.isUniversalArrow_of_components`: it is coCartesian if they all are.
-/

universe w u v

open CategoryTheory

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] (P : E ⥤ FinPtd.{w})

/-- An ordinary category of operators: coCartesian lifts and tuples exist, and morphisms into a
tuple are the families of their components. -/
structure IsOperatorCategory : Prop where
  /-- Every pointed map out of the image of an object has a coCartesian lift. -/
  exists_lift : ∀ (a : E) {d : FinPtd.{w}} (φ : P.obj a ⟶ d),
    ∃ (b : E) (f : a ⟶ b), P.IsStronglyCocartesian φ f
  /-- Every finite family of objects over `{*, 1}` has a tuple. -/
  exists_tuple : ∀ {n : ℕ} (x : Fin n → E), (∀ i, P.obj (x i) = FinPtd.of 1) →
    ∃ (a : E) (π : ∀ i, a ⟶ x i), P.obj a = FinPtd.of n ∧ IsOperatorTuple P π
  /-- Morphisms into a tuple over a pointed map are the families of components. -/
  existsUnique_components : ∀ {n : ℕ} {a : E} {x : Fin n → E} (π : ∀ i, a ⟶ x i),
    P.obj a = FinPtd.of n → IsOperatorTuple P π → ∀ (b : E) (φ : P.obj b ⟶ FinPtd.of n)
      (f : ∀ i, b ⟶ x i), (∀ i, P.IsHomLift (φ ≫ FinPtd.rho.{w} n i) (f i)) →
        ∃! h : b ⟶ a, P.IsHomLift φ h ∧ ∀ i, h ≫ π i = f i

/-- A morphism is a *universal arrow* if it is coCartesian over its image. -/
def IsUniversalArrow {a b : E} (f : a ⟶ b) : Prop :=
  ∀ (c : E) (g : a ⟶ c) (ψ : P.obj b ⟶ P.obj c), P.map f ≫ ψ = P.map g →
    ∃! χ : b ⟶ c, P.map χ = ψ ∧ f ≫ χ = g

variable {P}

/-- A coCartesian morphism over any map is a universal arrow. -/
theorem isUniversalArrow_of_isStronglyCocartesian {R S : FinPtd.{w}} {φ : R ⟶ S} {a b : E}
    {f : a ⟶ b} (hf : P.IsStronglyCocartesian φ f) : IsUniversalArrow P f := by
  intro c g ψ hψ
  have := hf.toIsHomLift
  subst_hom_lift P φ f
  have : P.IsHomLift (P.map f ≫ ψ) g := hψ ▸ inferInstance
  obtain ⟨χ, ⟨hχ, e⟩, huniq⟩ :=
    Functor.IsStronglyCocartesian.universal_property P (P.map f) f ψ _ rfl g
  exact ⟨χ, ⟨(IsHomLift.eq_of_isHomLift P ψ χ).symm, e⟩,
    fun χ' h => huniq χ' ⟨h.1 ▸ IsHomLift.map P χ', h.2⟩⟩

/-- A universal arrow is coCartesian over any map that it lifts. -/
theorem IsUniversalArrow.isStronglyCocartesian {R S : FinPtd.{w}} {φ : R ⟶ S} {a b : E}
    {f : a ⟶ b} (hf : IsUniversalArrow P f) (hφ : P.IsHomLift φ f) :
    P.IsStronglyCocartesian φ f := by
  subst_hom_lift P φ f
  refine { toIsHomLift := IsHomLift.map P f, universal_property' := fun {c} ψ g hg => ?_ }
  obtain ⟨χ, ⟨hχ, e⟩, huniq⟩ := hf c g ψ (IsHomLift.eq_of_isHomLift P (P.map f ≫ ψ) g)
  exact ⟨χ, ⟨hχ ▸ IsHomLift.map P χ, e⟩,
    fun χ' h => huniq χ' ⟨(@IsHomLift.eq_of_isHomLift _ _ _ _ P _ _ ψ χ' h.1).symm, h.2⟩⟩

/-- A composite of universal arrows is universal. -/
theorem IsUniversalArrow.comp {a b c : E} {f : a ⟶ b} {g : b ⟶ c} (hf : IsUniversalArrow P f)
    (hg : IsUniversalArrow P g) : IsUniversalArrow P (f ≫ g) :=
  have := hf.isStronglyCocartesian (IsHomLift.map P f)
  have := hg.isStronglyCocartesian (IsHomLift.map P g)
  isUniversalArrow_of_isStronglyCocartesian
    (inferInstance : P.IsStronglyCocartesian (P.map f ≫ P.map g) (f ≫ g))

/-- An isomorphism is a universal arrow. -/
theorem isUniversalArrow_of_isIso {a b : E} (f : a ⟶ b) [IsIso f] : IsUniversalArrow P f :=
  isUniversalArrow_of_isStronglyCocartesian
    (inferInstance : P.IsStronglyCocartesian (P.map f) f)

/-- A universal arrow whose image is invertible is invertible. -/
theorem IsUniversalArrow.isIso {a b : E} {f : a ⟶ b} (hf : IsUniversalArrow P f)
    [IsIso (P.map f)] : IsIso f :=
  have := hf.isStronglyCocartesian (IsHomLift.map P f)
  Functor.IsStronglyCocartesian.isIso_of_base_isIso P (P.map f) f

/-- Two arrows out of the end of a universal arrow are equal if their images and their composites
with it are. -/
theorem IsUniversalArrow.hom_ext {a b c : E} {f : a ⟶ b} (hf : IsUniversalArrow P f)
    {χ χ' : b ⟶ c} (h : P.map χ = P.map χ') (e : f ≫ χ = f ≫ χ') : χ = χ' := by
  obtain ⟨_, -, huniq⟩ := hf c (f ≫ χ') (P.map χ') (P.map_comp f χ').symm
  exact (huniq χ ⟨h, e⟩).trans (huniq χ' ⟨rfl, rfl⟩).symm

end Operators

/-- A pointed map into `{*, 1, …, n}` is determined by its composites with the maps `ρ^i`. -/
theorem FinPtd.hom_ext_rho {m : FinPtd.{w}} {n : ℕ} {φ φ' : m ⟶ FinPtd.of n}
    (h : ∀ i, φ ≫ FinPtd.rho.{w} n i = φ' ≫ FinPtd.rho.{w} n i) : φ = φ' := by
  have key : ∀ (ψ : m ⟶ FinPtd.of n) (j : Fin m.card) (i : Fin n),
      ψ j = some i ↔ (ψ ≫ FinPtd.rho.{w} n i) j = some (0 : Fin 1) := by
    intro ψ j i
    change ψ j = some i ↔ (ψ j).bind (FinPtd.rho.{w} n i) = some (0 : Fin 1)
    rcases ψ j with _ | k <;> simp [FinPtd.rho]
  exact funext fun j => Option.ext fun i => (key φ j i).trans (by rw [h i]; exact (key φ' j i).symm)

namespace IsOperatorTuple

open Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {n : ℕ} {a : E} {x : Fin n → E}
  {π : ∀ i, a ⟶ x i}

/-- The projections of a tuple are universal arrows. -/
theorem isUniversalArrow (hπ : IsOperatorTuple P π) (i : Fin n) : IsUniversalArrow P (π i) :=
  isUniversalArrow_of_isStronglyCocartesian (hπ i)

/-- The members of a tuple lie over `{*, 1}`. -/
theorem obj_member (hπ : IsOperatorTuple P π) (i : Fin n) : P.obj (x i) = FinPtd.of 1 :=
  have := (hπ i).toIsHomLift
  IsHomLift.codomain_eq P (FinPtd.rho.{w} n i) (π i)

/-- A morphism into a tuple is determined by its components. -/
theorem hom_ext (hπ : IsOperatorTuple P π) (hP : IsOperatorCategory P)
    (ha : P.obj a = FinPtd.of n) {b : E} {h h' : b ⟶ a} (e : ∀ i, h ≫ π i = h' ≫ π i) :
    h = h' := by
  have lift : ∀ k : b ⟶ a, P.IsHomLift (P.map k ≫ eqToHom ha) k := fun k => inferInstance
  have := lift h
  have := lift h'
  have hφ : P.map h ≫ eqToHom ha = P.map h' ≫ eqToHom ha := FinPtd.hom_ext_rho fun i => by
    have := (hπ i).toIsHomLift
    have : P.IsHomLift ((P.map h ≫ eqToHom ha) ≫ FinPtd.rho.{w} n i) (h ≫ π i) := inferInstance
    have : P.IsHomLift ((P.map h' ≫ eqToHom ha) ≫ FinPtd.rho.{w} n i) (h ≫ π i) := by
      rw [e i]; infer_instance
    exact (IsHomLift.fac P ((P.map h ≫ eqToHom ha) ≫ FinPtd.rho.{w} n i) (h ≫ π i)).trans
      (IsHomLift.fac P ((P.map h' ≫ eqToHom ha) ≫ FinPtd.rho.{w} n i) (h ≫ π i)).symm
  obtain ⟨k, -, huniq⟩ := hP.existsUnique_components π ha hπ b (P.map h ≫ eqToHom ha)
    (fun i => h ≫ π i) fun i => by have := (hπ i).toIsHomLift; infer_instance
  exact (huniq h ⟨lift h, fun i => rfl⟩).trans
    (huniq h' ⟨hφ ▸ lift h', fun i => (e i).symm⟩).symm

/-- A morphism into a tuple with universal components is universal. -/
theorem isUniversalArrow_of_components (hπ : IsOperatorTuple P π) (hP : IsOperatorCategory P)
    (ha : P.obj a = FinPtd.of n) {b : E} (h : b ⟶ a)
    (hh : ∀ i, IsUniversalArrow P (h ≫ π i)) : IsUniversalArrow P h := by
  obtain ⟨a', l, hl⟩ := hP.exists_lift b (P.map h ≫ eqToHom ha)
  have hlift : P.IsHomLift (P.map h ≫ eqToHom ha) l := hl.toIsHomLift
  have ha' : P.obj a' = FinPtd.of n := IsHomLift.codomain_eq P (P.map h ≫ eqToHom ha) l
  obtain ⟨χ, hχ, hlh⟩ : ∃ χ : a' ⟶ a, P.map χ = eqToHom (ha'.trans ha.symm) ∧ l ≫ χ = h :=
    (isUniversalArrow_of_isStronglyCocartesian hl a h _
      (by rw [IsHomLift.fac' P (P.map h ≫ eqToHom ha) l]; simp)).exists
  have hiso : IsIso (P.map χ) := by rw [hχ]; infer_instance
  have hχπ : ∀ i, P.IsStronglyCocartesian (FinPtd.rho.{w} n i) (χ ≫ π i) := by
    intro i
    have := (hπ i).toIsHomLift
    have : P.IsHomLift (𝟙 (FinPtd.of.{w} n)) χ := by
      apply IsHomLift.of_fac' P _ χ ha' ha
      simp [hχ]
    have hlifti : P.IsHomLift (FinPtd.rho.{w} n i) (χ ≫ π i) := inferInstance
    have hcomp : P.IsHomLift ((P.map h ≫ eqToHom ha) ≫ FinPtd.rho.{w} n i) (l ≫ χ ≫ π i) :=
      inferInstance
    have hu : IsUniversalArrow P (l ≫ χ ≫ π i) := by rw [← Category.assoc, hlh]; exact hh i
    have := hu.isStronglyCocartesian hcomp
    exact Functor.IsStronglyCocartesian.of_comp P (f := P.map h ≫ eqToHom ha) (φ := l)
  let π' : ∀ i, a' ⟶ x i := fun i => χ ≫ π i
  have hπ' : IsOperatorTuple P π' := hχπ
  obtain ⟨κ, ⟨-, hκ⟩, -⟩ := hP.existsUnique_components π' ha' hπ' a (eqToHom ha) π fun i => by
    have := (hπ i).toIsHomLift
    exact IsHomLift.of_fac' P _ _ rfl (hπ.obj_member i)
      (by rw [IsHomLift.fac' P (FinPtd.rho.{w} n i) (π i)]; simp)
  have : IsIso χ := ⟨κ, hπ'.hom_ext hP ha' fun i => by simp [π', hκ i],
    hπ.hom_ext hP ha fun i => by simpa [π'] using hκ i⟩
  exact hlh ▸ (isUniversalArrow_of_isStronglyCocartesian hl).comp (isUniversalArrow_of_isIso χ)

end IsOperatorTuple

end InfinityCat
