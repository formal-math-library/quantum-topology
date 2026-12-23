import Canon.HigherFusion.FusionTwo.Classification.Spec
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.BaseChange
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Character
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.WittGroup.SuperVecEmbedding
import Canon.TensorCat.Dominant

/-!
# Restriction of spectra along faithful dominant functors

Let `π : E ⥤ F` be a faithful dominant braided linear functor of symmetric multifusion categories
over an algebraically closed field of characteristic zero.  Restriction along `π` is a functor
`Spec F ⥤ Spec E` of the groupoids of super fibre functors.

* `essSurj_restrict`: it is essentially surjective: every super fibre functor of `E` extends
  to `F`.  The algebra of `E` that represents the morphisms to the unit along `π` goes to a
  commutative superalgebra, which has a character.  For a functor `π` that is not faithful this
  gives the extensions of some super fibre functors, `exists_restrict_iso`.
* `faithful_restrict`: it is faithful: the values of `π` contain all simple objects of `F`.
-/

universe w v u v₁ u₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HigherFusion

open scoped MonObj Obj

namespace FurtherProofs.MultifusionClassification

section Dominant

variable (k : Type w) [Field k] {E : Type u} [Category.{v} E] {F : Type u₁} [Category.{v₁} F]
  [Preadditive F] [Linear k F] [IsLocallyFinite k F] [IsSemisimple F] {π : E ⥤ F}

include k in
/-- Every monomorphism of a semisimple locally finite category has a retraction. -/
theorem exists_retraction {X Y : F} (i : X ⟶ Y) [Mono i] : ∃ r : Y ⟶ X, i ≫ r = 𝟙 X := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := F)
  subst ha
  have := IsSemisimple.isSplitMono_of_mono i
  exact ⟨retraction i, IsSplitMono.id i⟩

include k in
/-- Every object of a semisimple category is a retract of a direct sum of values of a dominant
functor. -/
theorem generates_of_isDominant (h : IsDominant π) : RetractPres.Generates π.obj := fun Y => by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k Y
  choose T i hi using fun j => h (S j) (hS j)
  choose r hr using fun j => exists_retraction k (i j)
  refine ⟨n, T, ⟨fun j => e.hom ≫ b.π j ≫ i j, fun j => r j ≫ b.ι j ≫ e.inv, ?_⟩⟩
  have h1 : ∀ j, (e.hom ≫ b.π j ≫ i j) ≫ r j ≫ b.ι j ≫ e.inv = e.hom ≫ (b.π j ≫ b.ι j) ≫ e.inv :=
    fun j => by
      simp only [Category.assoc, reassoc_of% hr j]
  simp only [h1]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb]
  simp

end Dominant

section Restrict

/-- The self-braiding of a simple super vector space that is not the unit. -/
theorem braiding_of_simple (k : Type w) [Field k] (S : (SuperVec k).1) [Simple S] :
    Nonempty (S ≅ 𝟙_ (SuperVec k).1) ∨ (β_ S S).hom = -𝟙 (S ⊗ S) := by
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
  refine (SuperVec.iso_unit_or_fermionLine_of_simple S).imp_right fun ⟨φ⟩ => ?_
  have hψ : (β_ (SuperVec.fermionLine k) (SuperVec.fermionLine k)).hom =
    -𝟙 (SuperVec.fermionLine k ⊗ SuperVec.fermionLine k) := VecG.braiding_single_sVec k
  rw [← cancel_mono (φ.hom ⊗ₘ φ.hom), ← BraidedCategory.braiding_naturality, hψ]
  simp

variable (k : Type w) [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₁} [Category.{v₁} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F] (π : E ⥤ F) [π.Braided] [π.Additive]
  [π.Linear k]

/-- The algebra that represents the morphisms to the unit along a braided functor. -/
theorem exists_unit_algebra [IsAlgClosed k] [IsMultifusion k E] [IsMultifusion k F] :
    ∃ (A : E) (_ : MonObj A) (_ : IsCommMonObj A) (e : π.obj A ⟶ 𝟙_ F),
      (∀ X : E, Function.Bijective fun g : X ⟶ A => π.map g ≫ e) ∧
        Functor.LaxMonoidal.ε π ≫ π.map η[A] ≫ e = 𝟙 (𝟙_ F) ∧
          Functor.LaxMonoidal.μ π A A ≫ π.map μ[A] ≫ e = (e ⊗ₘ e) ≫ (λ_ (𝟙_ F)).hom := by
  have : ∀ X Y : F, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  obtain ⟨A, ψ, hψ, hnat⟩ := exists_bijective_of_isSemisimple k π (𝟙_ F)
  have he : ∀ X : E, Function.Bijective fun g : X ⟶ A => π.map g ≫ ψ A (𝟙 A) := fun X => by
    have h1 : (fun g : X ⟶ A => π.map g ≫ ψ A (𝟙 A)) = ψ X := funext fun g => by
      rw [← hnat, Category.comp_id]
    exact h1 ▸ hψ X
  obtain ⟨_, he₁, he₂⟩ := exists_monObj π _ he
  exact ⟨A, _, isCommMonObj π _ (he _).1 he₂, _, he, he₁, he₂⟩

/-- Restriction of super fibre functors along a dominant functor is faithful. -/
theorem faithful_restrict [IsLocallyFinite k F] [IsSemisimple F] (h : IsDominant π) :
    (SuperFiberFunctor.restrict (k := k) π).Faithful where
  map_injective {G G'} f g hfg := by
    have := G.linear.1
    have hπ : ∀ T : E, f.iso.hom.app (π.obj T) = g.iso.hom.app (π.obj T) := fun T =>
      congrArg (fun t : SuperFiberFunctor.Hom _ _ => t.iso.hom.app T) hfg
    refine SuperFiberFunctor.Hom.ext (Iso.ext (NatTrans.ext (funext fun Y => ?_)))
    obtain ⟨n, T, ⟨p⟩⟩ := generates_of_isDominant k h Y
    have hY : ∀ t : G.functor ⟶ G'.functor, t.app Y =
        ∑ j, G.functor.map (p.s j) ≫ t.app (π.obj (T j)) ≫ G'.functor.map (p.r j) := fun t => by
      conv_lhs => rw [← Category.id_comp (t.app Y), ← G.functor.map_id, ← p.sum_s_r,
        Functor.map_sum, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Functor.map_comp, Category.assoc, t.naturality]
    rw [hY f.iso.hom, hY g.iso.hom]
    exact Finset.sum_congr rfl fun j _ => by rw [hπ]

/-- **Super fibre functors extend along dominant functors** if they do not kill the morphisms from
the unit that have a retraction after the functor. -/
theorem exists_restrict_iso [IsAlgClosed k] (h2 : (2 : k) ≠ 0) [IsMultifusion k E]
    [IsMultifusion k F] (h : IsDominant π) (ω : SuperFiberFunctor k E)
    (hω : ∀ {X : E} (f : 𝟙_ E ⟶ X) (e : π.obj X ⟶ 𝟙_ F),
      Functor.LaxMonoidal.ε π ≫ π.map f ≫ e = 𝟙 _ → ω.functor.map f ≠ 0) :
    ∃ G : SuperFiberFunctor k F, Nonempty ((SuperFiberFunctor.restrict π).obj G ≅ ω) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := F)
  have : ∀ X Y : F, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := (SuperVec k).1)
  have := IsMultitensor.monoidalLinear (k := k) (C := (SuperVec k).1)
  have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
  have : HasFiniteBiproducts (SuperVec k).1 := IsLocallyFinite.hasFiniteBiproducts k _
  have : IsIdempotentComplete (SuperVec k).1 :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have := ω.linear.1
  have := ω.linear.2
  obtain ⟨A, _, _, e, he, he₁, he₂⟩ := exists_unit_algebra k π
  -- the character of its image
  have hR : η[ω.functor.obj A] ≠ 0 := fun h0 => hω η[A] e he₁ (by
    rw [Functor.obj.η_def] at h0
    rw [← cancel_epi (Functor.LaxMonoidal.ε ω.functor), h0, comp_zero])
  obtain ⟨χ, hχ₁, hχ₂⟩ := exists_character k h2 (braiding_of_simple k) (ω.functor.obj A) hR
  have hE : ∀ X : E, ∃ Y : E, Nonempty (ExactPairing X Y) := fun X => by
    obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := E)
    exact ⟨Xᘁ, ⟨inferInstance⟩⟩
  obtain ⟨G, _, hGa, hGl, -, i, hi, -⟩ := exists_extension_of_character (k := k) π ω.functor hE
    (generates_of_isDominant k h) e he he₁ he₂ χ
    ((Category.assoc _ _ _).symm.trans hχ₁) ((Category.assoc _ _ _).symm.trans hχ₂)
  exact ⟨{ functor := G, linear := ⟨hGa, hGl⟩ },
    ⟨(Groupoid.isoEquivHom _ _).symm { iso := i, isMonoidal := hi }⟩⟩

/-- **Super fibre functors extend along faithful dominant functors.** -/
theorem essSurj_restrict [IsAlgClosed k] (h2 : (2 : k) ≠ 0) [IsMultifusion k E] [IsMultifusion k F]
    [π.Faithful] (h : IsDominant π) : (SuperFiberFunctor.restrict (k := k) π).EssSurj where
  mem_essImage ω := by
    refine exists_restrict_iso k π h2 h ω fun {X} f e he h0 => ?_
    have hf : Mono f := ⟨fun {Y} g g' hg => π.map_injective (by
      have h1 : π.map f ≫ e = Functor.OplaxMonoidal.η π := by
        rw [← cancel_epi (Functor.LaxMonoidal.ε π), he, Functor.Monoidal.ε_η]
      rw [← cancel_mono (Functor.OplaxMonoidal.η π), ← h1, ← Functor.map_comp_assoc, hg,
        Functor.map_comp_assoc])⟩
    obtain ⟨r, hr⟩ := exists_retraction k f
    have hS : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
    have : Simple (𝟙_ (SuperVec k).1) := IsFusion.simple_unit k _
    have := ω.linear.1
    have h1 : ω.functor.map f ≫ ω.functor.map r = 𝟙 _ := by
      rw [← ω.functor.map_comp, hr, ω.functor.map_id]
    rw [h0, zero_comp] at h1
    refine id_nonzero (𝟙_ (SuperVec k).1) ?_
    rw [← Functor.Monoidal.ε_η (F := ω.functor), ← Category.id_comp (Functor.OplaxMonoidal.η _),
      ← h1, zero_comp, comp_zero]

end Restrict

end FurtherProofs.MultifusionClassification
