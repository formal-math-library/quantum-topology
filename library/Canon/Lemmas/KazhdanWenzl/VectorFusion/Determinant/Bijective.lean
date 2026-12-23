/-
When every morphism between images of a functor is the sum of an image and a twisted image.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Count
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Twisted

/-!
# Morphisms as sums of untwisted and twisted morphisms

Let `F : O ⥤ C` be a monoidal functor, `D` a simple object of `O` that is not the unit object, and
`u : 𝟙_ C ⟶ F D` a nonzero morphism. The sums of images of morphisms and twisted images are
different for different summands, and by duality and counting they are all morphisms between images
of `F`.

* `TensorCat.bijective_twistedSum_unit`: the morphisms out of the unit object, by counting.
* `TensorCat.bijective_twistedSum`: the other morphisms, by duality.
* `TensorCat.exists_smul_tensorHom_eq`: if `D ⊗ D` is the unit object, a multiple of `u` squares to
  the image of the isomorphism.
-/

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TensorCat

universe w v₀ u₀ v u

/-- The morphisms out of an object with a dual, as morphisms out of the unit object. -/
theorem bijective_coevaluation_comp {C : Type u} [Category.{v} C] [MonoidalCategory C] (A A' B : C)
    [ExactPairing A A'] : Function.Bijective fun h : A ⟶ B => η_ A A' ≫ h ▷ A' := by
  have h : (fun h : A ⟶ B => η_ A A' ≫ h ▷ A') =
      tensorRightHomEquiv (𝟙_ C) A A' B ∘ (λ_ A).homFromEquiv.symm := by
    funext h
    simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, Function.comp_apply]
    simp only [Iso.homFromEquiv, Equiv.coe_fn_symm_mk, comp_whiskerRight]
    monoidal
  rw [h]
  exact (Equiv.bijective _).comp (Equiv.bijective _)

variable {k : Type w} [CommRing k] {O : Type u₀} [Category.{v₀} O] [Preadditive O] [Linear k O]
  [MonoidalCategory O] [MonoidalPreadditive O] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] (F : O ⥤ C) [F.Monoidal] [F.Additive]
  [F.Linear k] {D : O} (u : 𝟙_ C ⟶ F.obj D)

/-- When the morphisms out of the unit object are such sums in one way, so are the others. -/
theorem bijective_twistedSum {κ : 𝟙_ O ⟶ D ⊗ D}
    (hu : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ μ F D D = ε F ≫ F.map κ) (A A' B : O) [ExactPairing A A']
    (h : Function.Bijective (twistedSum k F (𝟙_ O) (B ⊗ A') u)) :
    Function.Bijective (twistedSum k F A B u) := by
  let θ (a : F.obj A ⟶ F.obj B) : F.obj (𝟙_ O) ⟶ F.obj (B ⊗ A') :=
    F.map (η_ A A') ≫ δ F A A' ≫ a ▷ F.obj A' ≫ μ F B A'
  let σ (x : (A ⟶ B) × (D ⊗ A ⟶ B)) : (𝟙_ O ⟶ B ⊗ A') × (D ⊗ 𝟙_ O ⟶ B ⊗ A') :=
    (η_ A A' ≫ x.1 ▷ A', D ◁ η_ A A' ≫ (α_ D A A').inv ≫ x.2 ▷ A')
  have hθσ : θ ∘ twistedSum k F A B u = twistedSum k F (𝟙_ O) (B ⊗ A') u ∘ σ := by
    funext x
    have h1 := twistedSum_whiskerRight (k := k) F u x A'
    have h2 := twistedSum_comp (k := k) F u hu (η_ A A', 0) (x.1 ▷ A', (α_ D A A').inv ≫ x.2 ▷ A')
    rw [← h1, twistedSum_zero] at h2
    refine h2.trans (congrArg _ (Prod.ext ?_ ?_))
    · simp [σ]
    · simp [σ]
  have hσ : Function.Bijective σ := by
    have h2 : Function.Bijective fun g : D ⊗ A ⟶ B => D ◁ η_ A A' ≫ (α_ D A A').inv ≫ g ▷ A' := by
      have h3 : (fun g : D ⊗ A ⟶ B => D ◁ η_ A A' ≫ (α_ D A A').inv ≫ g ▷ A') =
          (ρ_ D).homFromEquiv.symm ∘ tensorRightHomEquiv D A A' B := by
        funext g
        simp [tensorRightHomEquiv, Iso.homFromEquiv]
      rw [h3]
      exact (Equiv.bijective _).comp (Equiv.bijective _)
    exact (bijective_coevaluation_comp A A' B).prodMap h2
  have hθ : Function.Bijective θ := by
    let := Functor.Monoidal.mapExactPairing F A A'
    have h2 := bijective_coevaluation_comp (F.obj A) (F.obj A') (F.obj B)
    have h3 : (fun a : F.obj A ⟶ F.obj B => η_ (F.obj A) (F.obj A') ≫ a ▷ F.obj A') =
        (Functor.Monoidal.εIso F).symm.homCongr (Functor.Monoidal.μIso F B A').symm ∘ θ := by
      funext a
      change (ε F ≫ F.map (η_ A A') ≫ δ F A A') ≫ a ▷ F.obj A' = _
      simp [θ, Iso.homCongr]
    rw [h3] at h2
    exact ((Equiv.bijective _).of_comp_iff' _).1 h2
  exact (hθ.of_comp_iff' _).1 (hθσ ▸ h.comp hσ)

section Unit

variable {k : Type w} [Field k] {O : Type u₀} [Category.{v₀} O] [Preadditive O] [Linear k O]
  [MonoidalCategory O] [HasKernels O] [IsSemisimple O] [Simple (𝟙_ O)] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (F : O ⥤ C) [F.Monoidal] [F.Additive]
  [F.Linear k] {D : O} [Simple D] (u : 𝟙_ C ⟶ F.obj D)

/-- A morphism out of the unit object is a sum in at most one way. -/
theorem injective_twistedSum_unit (hD : IsEmpty (D ≅ 𝟙_ O)) (hu : u ≠ 0) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    (B : O) : Function.Injective (twistedSum k F (𝟙_ O) B u) := by
  have : Simple (D ⊗ 𝟙_ O) := Simple.of_iso (ρ_ D)
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : F.map x.1 + twisted F u x.2 = 0 := hx
  have hf : x.1 = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := TubaWenzl.exists_retraction hne
    have h2 : x.2 ≫ r = 0 := by
      by_contra h
      have := isIso_of_hom_simple h
      exact hD.false ((ρ_ D).symm ≪≫ asIso (x.2 ≫ r))
    have h3 := congrArg (· ≫ F.map r) hx'
    simp only [Preadditive.add_comp, twisted_comp_map, h2, ← F.map_comp, hr, zero_comp] at h3
    rw [twisted, F.map_zero, comp_zero, comp_zero, comp_zero, add_zero, F.map_id] at h3
    refine h1 ?_
    rw [← Functor.Monoidal.ε_η F, ← Category.id_comp (η F), h3, zero_comp, comp_zero]
  refine Prod.ext hf ?_
  by_contra hne
  obtain ⟨r, hr⟩ := TubaWenzl.exists_retraction hne
  rw [hf, F.map_zero, zero_add] at hx'
  have h3 := congrArg (· ≫ F.map r) hx'
  simp only [twisted_comp_map, hr, zero_comp] at h3
  rw [twisted, F.map_id, Category.comp_id] at h3
  refine hu ?_
  have h4 : u ▷ F.obj (𝟙_ O) = 0 := by
    have h5 := congrArg (fun a => (λ_ _).hom ≫ a ≫ δ F D (𝟙_ O)) h3
    simpa using h5
  have h5 : u ▷ 𝟙_ C ≫ F.obj D ◁ ε F = 0 := by rw [← whisker_exchange, h4, comp_zero]
  have h6 := congrArg (fun a => (ρ_ _).inv ≫ a ≫ F.obj D ◁ η F ≫ (ρ_ _).hom) h5
  simpa using h6

/-- If there are no more morphisms out of the unit object than such sums, every one is a sum. -/
theorem bijective_twistedSum_unit (hD : IsEmpty (D ≅ 𝟙_ O)) (hu : u ≠ 0) (h1 : 𝟙 (𝟙_ C) ≠ 0)
    {M : Type*} {Q : M → O} (g : RetractPres.Generates Q)
    [∀ m, Module.Finite k (𝟙_ C ⟶ F.obj (Q m))]
    (hdim : ∀ m, Module.finrank k (𝟙_ C ⟶ F.obj (Q m)) ≤
      Module.finrank k (𝟙_ O ⟶ Q m) + Module.finrank k (D ⟶ Q m)) (B : O) :
    Function.Bijective (twistedSum k F (𝟙_ O) B u) := by
  have hinj := injective_twistedSum_unit (k := k) F u hD hu h1
  refine ⟨hinj B, fun h => ?_⟩
  have hQ : ∀ m, Function.Surjective (twistedSum k F (𝟙_ O) (Q m) u) := fun m => by
    have e := Linear.homCongr k (Functor.Monoidal.εIso F) (Iso.refl (F.obj (Q m)))
    have := Module.Finite.equiv e
    have := Module.Finite.of_injective _ (hinj (Q m))
    have : Module.Finite k (𝟙_ O ⟶ Q m) := Module.Finite.of_surjective
      (LinearMap.fst k (𝟙_ O ⟶ Q m) (D ⊗ 𝟙_ O ⟶ Q m)) LinearMap.fst_surjective
    have : Module.Finite k (D ⊗ 𝟙_ O ⟶ Q m) := Module.Finite.of_surjective
      (LinearMap.snd k (𝟙_ O ⟶ Q m) (D ⊗ 𝟙_ O ⟶ Q m)) LinearMap.snd_surjective
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 (hinj (Q m))
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective (hinj (Q m))) ?_
    rw [Module.finrank_prod, ← e.finrank_eq,
      (Linear.homCongr k (ρ_ D) (Iso.refl (Q m))).finrank_eq]
    exact hdim m
  obtain ⟨n, d, ⟨p⟩⟩ := g B
  choose x hx using fun i => hQ (d i) (h ≫ F.map (p.s i))
  refine ⟨∑ i, ((x i).1 ≫ p.r i, (x i).2 ≫ p.r i), ?_⟩
  have h2 : ∀ i, twistedSum k F (𝟙_ O) B u ((x i).1 ≫ p.r i, (x i).2 ≫ p.r i) =
      h ≫ F.map (p.s i ≫ p.r i) := fun i => by
    rw [F.map_comp, ← Category.assoc, ← hx i]
    simp only [twistedSum, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.add_comp, F.map_comp,
      twisted_comp_map]
  rw [map_sum, Finset.sum_congr rfl fun i _ => h2 i, ← Preadditive.comp_sum, ← F.map_sum,
    p.sum_s_r, F.map_id, Category.comp_id]

end Unit

section Square

variable {k : Type w} [Field k] [IsAlgClosed k] {O : Type u₀} [Category.{v₀} O] [MonoidalCategory O]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasKernels C] [IsSemisimple C] [Simple (𝟙_ C)]
  (F : O ⥤ C) [F.Monoidal] {D : O} {u : 𝟙_ C ⟶ F.obj D}

/-- If `D ⊗ D` is the unit object, the square of a multiple of `u` comes from this isomorphism. -/
theorem exists_smul_tensorHom_eq (hk : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ s : k, t = s • 𝟙 _) (e : D ⊗ D ≅ 𝟙_ O)
    (hu : u ≠ 0) : ∃ t : k, t • u ≠ 0 ∧
      (λ_ (𝟙_ C)).inv ≫ (t • u ⊗ₘ t • u) ≫ μ F D D = ε F ≫ F.map e.inv := by
  obtain ⟨s, hs⟩ := hk ((λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ μ F D D ≫ F.map e.hom ≫ η F)
  obtain ⟨r, hr⟩ := TubaWenzl.exists_retraction hu
  have hs' : (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ u) ≫ μ F D D = s • (ε F ≫ F.map e.inv) := by
    have h := congrArg (· ≫ ε F ≫ F.map e.inv) hs
    simpa using h
  have hs0 : s ≠ 0 := fun h => by
    rw [h, zero_smul] at hs'
    have h2 := congrArg (fun a => (λ_ (𝟙_ C)).hom ≫ a ≫ δ F D D ≫ (r ⊗ₘ r)) hs'
    have h3 : 𝟙 (𝟙_ C ⊗ 𝟙_ C) = 0 := by simpa [hr] using h2
    have h4 := congrArg (fun a => (λ_ (𝟙_ C)).inv ≫ a ≫ (λ_ (𝟙_ C)).hom) h3
    exact id_nonzero (𝟙_ C) (by simpa using h4)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self s⁻¹
  have ht0 : t ≠ 0 := fun h => inv_ne_zero hs0 (by rw [ht, h, zero_mul])
  refine ⟨t, smul_ne_zero ht0 hu, ?_⟩
  have h2 : (t • u ⊗ₘ t • u) = (t * t) • (u ⊗ₘ u) := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul, smul_smul]
  rw [h2, Linear.smul_comp, Linear.comp_smul, hs', ← ht, inv_smul_smul₀ hs0]

end Square

end TensorCat
