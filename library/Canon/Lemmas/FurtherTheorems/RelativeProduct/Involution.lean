import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.FurtherTheorems.RelativeProduct.CanonicalAlgebra
import Canon.Lemmas.TensorCat.CondensableUnique

/-!
# The gluing algebra of a symmetric category with two simple objects

When the simple objects of a symmetric fusion category are the unit object and an object `s` with
`s ⊗ s ≅ 𝟙`, its gluing algebra in a Deligne product is `𝟙 ⊕ T (ι s, κ s)`
(`FurtherTheorems.RelativeProduct.isGluingAlgebra_iff_of_involution`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v₁ v u₁ u₂ u₃ u₄

namespace FurtherTheorems.RelativeProduct

open TensorCat TensorCat.CanonicalAlgebra Published3

/-- A biproduct of two objects is their binary biproduct. -/
theorem exists_bicone_biproduct {C : Type u₁} [Category.{v₁} C] [Preadditive C] {J : Type u₂}
    [Finite J] {f : J → C} [HasBiproduct f] {a b : J} (hab : a ≠ b) (h : ∀ j, j = a ∨ j = b)
    {X Y : C} (i : f a ≅ X) (j : f b ≅ Y) :
    ∃ c : BinaryBicone X Y, Nonempty c.IsBilimit ∧ Nonempty (⨁ f ≅ c.pt) := by
  classical
  have := Fintype.ofFinite J
  let c : BinaryBicone X Y :=
    { pt := ⨁ f
      fst := biproduct.π f a ≫ i.hom
      snd := biproduct.π f b ≫ j.hom
      inl := i.inv ≫ biproduct.ι f a
      inr := j.inv ≫ biproduct.ι f b
      inl_fst := by simp
      inl_snd := by simp [biproduct.ι_π_ne_assoc f hab]
      inr_fst := by simp [biproduct.ι_π_ne_assoc f hab.symm]
      inr_snd := by simp }
  refine ⟨c, ⟨isBinaryBilimitOfTotal c ?_⟩, ⟨Iso.refl _⟩⟩
  have h1 : (Finset.univ : Finset J) = {a, b} := by
    ext k
    simpa using h k
  have h2 : ∑ k, biproduct.π f k ≫ biproduct.ι f k = 𝟙 (⨁ f) :=
    IsBilimit.total (biproduct.isBilimit f)
  rw [h1, Finset.sum_pair hab] at h2
  simpa [c] using h2

variable {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι : E ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ]
  (T : M × N ⥤ P) [T.Monoidal]

section Involution

variable {s : E} (hs : IsEmpty (s ≅ 𝟙_ E))
  (hE : ∀ X : E, Simple X → Nonempty (X ≅ 𝟙_ E) ∨ Nonempty (X ≅ s))

include hs hE

omit [MonoidalPreadditive E] [MonoidalLinear ℂ E] [Preadditive M] [Linear ℂ M] [Preadditive N]
  [Linear ℂ N] [Linear ℂ P] [MonoidalPreadditive P] [ι.Additive] [ι.Linear ℂ] [κ.Additive]
  [κ.Linear ℂ] in
/-- The canonical algebra of a category with two simple objects `𝟙` and `s` is a direct sum of `𝟙`
and `T (ι s, κ s)`. -/
theorem exists_bicone_glue [Simple s] :
    ∃ b : BinaryBicone (𝟙_ P) (T.obj (ι.obj s, κ.obj s)),
      Nonempty b.IsBilimit ∧ Nonempty (glue ι κ T ≅ b.pt) := by
  have : Simple (𝟙_ E) := IsFusion.simple_unit ℂ E
  have hne : SimpleClass.mk (𝟙_ E) ≠ SimpleClass.mk s := fun h =>
    hs.false ((SimpleClass.mk_eq_mk_iff _ _).1 h.symm).some
  obtain ⟨e₀⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ E)
  obtain ⟨e₁⟩ := SimpleClass.nonempty_out_mk_iso s
  have d₀ : ((SimpleClass.mk (𝟙_ E)).outᘁ : E) ≅ 𝟙_ E :=
    rightDualIso inferInstance (exactPairingCongrLeft e₀)
  obtain ⟨d₁⟩ : Nonempty (((SimpleClass.mk s).outᘁ : E) ≅ s) := by
    have := IsMultitensor.simple_of_exactPairing ℂ (SimpleClass.mk s).out
      ((SimpleClass.mk s).outᘁ)
    refine (hE _ this).resolve_left fun ⟨i⟩ => ?_
    have h := SimpleClass.hom_unit_dual_out_eq_zero (C := E) ℂ (a := SimpleClass.mk s) hne.symm
      ((SimpleClass.mk s).outᘁ) i.inv
    exact id_nonzero (𝟙_ E) (by rw [← i.inv_hom_id, h, zero_comp])
  let _ := CanonicalAlgebra.fintypeSimpleClass E
  exact exists_bicone_biproduct
    (f := summand (pairFunctor (RevBraided.toRev ι) κ (revRev T))
      (fun c : SimpleClass E => c.out) (fun c => (c.out)ᘁ))
    hne
    (fun c => by
      rw [← SimpleClass.mk_out c, SimpleClass.mk_eq_mk_iff, SimpleClass.mk_eq_mk_iff]
      exact hE _ inferInstance)
    (T.mapIso (Iso.prod (ι.mapIso d₀ ≪≫ (Functor.Monoidal.εIso ι).symm)
      (κ.mapIso e₀ ≪≫ (Functor.Monoidal.εIso κ).symm)) ≪≫ (Functor.Monoidal.εIso T).symm)
    (T.mapIso (Iso.prod (ι.mapIso d₁) (κ.mapIso e₁)))

omit [HasFiniteBiproducts P] [RightRigidCategory E] in
open MonObj in
/-- **The gluing algebra of a category with two simple objects** `𝟙` and `s`.  A condensable algebra
`A` is a gluing algebra when it is the algebra `𝟙 ⊕ X` for `X = T (ι s, κ s)`: its unit is the
inclusion of `𝟙`, and its multiplication on `X ⊗ X` is an isomorphism onto `𝟙`. -/
theorem isGluingAlgebra_iff_of_involution (hs' : Simple s) (ε : s ⊗ s ≅ 𝟙_ E) [BraidedCategory P]
    [MonoidalLinear ℂ P] [IsFusion ℂ M] [IsFusion ℂ N] [ι.Full] [ι.Faithful] [κ.Full] [κ.Faithful]
    (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T) {A : P} [MonObj A] (hA : IsCondensable ℂ A) :
    IsGluingAlgebra (ι.prod κ ⋙ T) A ↔
      ∃ (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj s, κ.obj s))) (e : A ≅ b.pt),
        Nonempty b.IsBilimit ∧ η[A] ≫ e.hom = b.inl ∧
        ∃ φ : T.obj (ι.obj s, κ.obj s) ⊗ T.obj (ι.obj s, κ.obj s) ≅ 𝟙_ P,
          ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A] := by
  let _ : RigidCategory E := IsMultitensor.rigidCategory ℂ E
  have : Fact (IsDeligneProduct ℂ T) := ⟨hT⟩
  have : IsFusion ℂ P := hT.isFusion
  have := IsLocallyFinite.hasFiniteBiproducts ℂ P
  obtain ⟨b, ⟨hb₁⟩, ⟨i⟩⟩ := exists_bicone_glue ι κ T hs hE
  let F := ι.prod κ ⋙ T
  let ε' : F.obj (s, s) ⊗ F.obj (s, s) ≅ 𝟙_ P :=
    Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (Iso.prod ε ε) ≪≫ (Functor.Monoidal.εIso F).symm
  constructor
  · intro h
    obtain ⟨j, -⟩ := exists_glue_iso ι κ T h
    obtain ⟨e, h1, h2⟩ :=
      exists_iso_unit_eq_inl_of_isCondensable (k := ℂ) b hb₁ (j.symm ≪≫ i) ε' hA
    exact ⟨b, e, ⟨hb₁⟩, h1, h2⟩
  · rintro ⟨b', e, ⟨hb'⟩, -⟩
    obtain ⟨j⟩ := nonempty_mon_iso_of_isCondensable b hb₁ i b' hb' e ε'
      (isCondensable_glue ι κ T hb) hA
    let e' : glue ι κ T ≅ A := (Mon.forget P).mapIso j
    have : IsMonHom e'.hom := inferInstanceAs (IsMonHom j.hom.hom)
    exact IsGluingAlgebra.of_iso (isGluingAlgebra_glue ι κ T) e'

end Involution

end FurtherTheorems.RelativeProduct
