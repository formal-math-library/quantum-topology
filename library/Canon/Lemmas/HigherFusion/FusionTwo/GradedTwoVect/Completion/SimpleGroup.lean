/-
The simple objects of a semisimple completion of the twisted linearised group.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ScalarEnd
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits
import Canon.Lemmas.HigherFusion.FusionTwo.SemisimpleCompletion
import Canon.Lemmas.HigherFusion.FusionTwo.TwistedGroup
import Canon.Lemmas.FurtherNotions.RegularDual.SimpleGroup

/-!
# The simple objects of a semisimple completion of the twisted linearised group

Let `K` be a monoidal homomorphism from the linearised group `G`, with the pentagonator of a
normalised 4-cocycle, to a linear monoidal 2-category `D`.  If `K` is a semisimple completion, its
values represent the simple objects of `D`, and the tensor product multiplies them as in `G`.

## Main results

* `HigherFusion.IsSemisimpleCompletion.isZero_of_isEmpty`,
  `HigherFusion.IsSemisimpleCompletion.exists_iso_map`: the 1-morphisms between two values.
* `HigherFusion.IsSemisimpleCompletion.exists_not_isZero`: every nonzero object receives a nonzero
  1-morphism from a value.
* `HigherFusion.IsSemisimpleCompletion.isSimpleGroup`: the values on the twisted linearised group.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Limits Bicategory CategoryTheory.Linearisation

namespace HigherFusion.IsSemisimpleCompletion

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)] {k : Type w}
  [Field k] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

section General

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] {F : B ⥤ᵖ D} (hF : IsSemisimpleCompletion k F)

include hF

/-- There are only zero 1-morphisms between the values of two objects without 1-morphisms. -/
theorem isZero_of_isEmpty {a b : B} [IsEmpty (a ⟶ b)] (f : F.obj a ⟶ F.obj b) : IsZero f := by
  obtain ⟨n, g, s, r, h⟩ := hF.exists_retract f
  have : IsEmpty (Fin n) := ⟨fun i => isEmptyElim (g i)⟩
  rw [IsZero.iff_id_eq_zero, ← h, Finset.univ_eq_empty, Finset.sum_empty]

/-- If the values of `F` on 1-morphisms from `a` to `b` are simple, they are the only simple
1-morphisms between the values of `a` and `b`. -/
theorem exists_iso_map {a b : B} (hab : ∀ g : a ⟶ b, Simple (F.map g)) (f : F.obj a ⟶ F.obj b)
    [Simple f] : ∃ g : a ⟶ b, Nonempty (f ≅ F.map g) := by
  obtain ⟨n, g, s, r, h⟩ := hF.exists_retract f
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra! h0
    exact id_nonzero f (h.symm.trans (Finset.sum_eq_zero fun i _ => by rw [h0 i, zero_comp]))
  have := hab (g i)
  have := (hF.isFiniteSemisimpleTwoCategory.isFiniteSemisimple (F.obj a) (F.obj b)).1
  have := IsPresemisimple.isIso_of_simple hi
  exact ⟨g i, ⟨asIso (s i)⟩⟩

/-- A nonzero object receives a nonzero 1-morphism from some value. -/
theorem exists_not_isZero {x : D} (hx : ¬IsZero (𝟙 x)) :
    ∃ (a : B) (f : F.obj a ⟶ x), ¬IsZero f := by
  by_contra! h
  obtain ⟨n, a, f, g, s, r, hs⟩ := hF.exists_condensate x
  refine hx ((IsZero.iff_id_eq_zero _).2 (hs.symm.trans (Finset.sum_eq_zero fun i _ => ?_)))
  rw [(isZero_comp_right k (f i) (h _ (g i))).eq_of_tgt (s i) 0, zero_comp]

end General

/-- The values of a semisimple completion of a linearised category on 1-morphisms are simple. -/
theorem simple_map {C : Type u₁} [Category.{v₁} C] {F : Linearisation k C ⥤ᵖ D}
    (hF : IsSemisimpleCompletion k F) {a b : Linearisation k C} (f : a ⟶ b) :
    Simple (F.map f) := by
  have := (hF.isFiniteSemisimpleTwoCategory.isFiniteSemisimple (F.obj a) (F.obj b)).1
  refine IsPresemisimple.simple_of_end_scalar k (fun h => ?_) fun φ => ?_
  · exact Linearisation.not_isZero f ((IsZero.iff_id_eq_zero f).2
      ((hF.bijective_map₂ f f).1 (h.eq_of_src _ _)))
  · obtain ⟨η, rfl⟩ := (hF.bijective_map₂ f f).2 φ
    have := hF.locallyLinear
    exact ⟨scalar η, by
      rw [← F.map₂_id, ← Pseudofunctor.LocallyLinear.map₂_smul]
      exact congrArg F.map₂ (hom_ext (mul_one _).symm)⟩

variable [IsAlgClosed k] {MD : MonoidalBicategory D} {G : Type} [Group G] {ω : (Fin 4 → G) → kˣ}
  {hω : IsNormalizedCocycle ω}

/-- **The simple objects of a semisimple completion of the twisted linearised group** are its
values, up to equivalence, and the tensor product multiplies them as in the group. -/
theorem isSimpleGroup (K : MonoidalHomomorphism (twistedGroup ω hω) MD)
    (hK : IsSemisimpleCompletion k K.toPseudofunctor) :
    IsSimpleGroup k MD fun g => K.obj ⟨⟨g⟩⟩ := by
  have hs (g : G) : Simple (𝟙 (K.obj ⟨⟨g⟩⟩)) :=
    have := hK.simple_map (𝟙 (⟨⟨g⟩⟩ : Linearisation k (Discrete G)))
    Simple.of_iso (K.mapId _).symm
  have hid {g : G} (f : K.obj ⟨⟨g⟩⟩ ⟶ K.obj ⟨⟨g⟩⟩) (hf : Simple f) : Nonempty (f ≅ 𝟙 _) := by
    obtain ⟨⟨t⟩, ⟨i⟩⟩ := hK.exists_iso_map (fun t => hK.simple_map t) f
    obtain rfl : t = 𝟙 _ := Subsingleton.elim _ _
    exact ⟨i ≪≫ K.mapId _⟩
  refine FurtherNotions.isSimpleGroup_of_simples hK.isFiniteSemisimpleTwoCategory hs
    (fun {g h} hgh f => ?_) (fun x hx => ?_) hid
    (fun g h => equivalent_symm ⟨_, (isEquivalence_app K.χ (⟨⟨g⟩⟩, ⟨⟨h⟩⟩)).1⟩)
    (equivalent_symm ⟨K.ι.hom, K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩)
  · have : IsEmpty ((⟨⟨g⟩⟩ : Linearisation k (Discrete G)) ⟶ ⟨⟨h⟩⟩) :=
      ⟨fun t => hgh (Discrete.eq_of_hom t.as)⟩
    exact hK.isZero_of_isEmpty f
  · obtain ⟨⟨⟨g⟩⟩, f, hf⟩ := hK.exists_not_isZero (Simple.not_isZero (𝟙 x))
    have := hs g
    obtain ⟨u, hu, -⟩ := exists_isEquivalence_retract hK.isFiniteSemisimpleTwoCategory hid hf
    exact ⟨g, equivalent_symm ⟨u, hu⟩⟩

end HigherFusion.IsSemisimpleCompletion
