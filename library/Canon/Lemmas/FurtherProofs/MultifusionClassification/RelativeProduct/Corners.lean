import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DenseEnds
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Delooping
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.EndPairs
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.SimpleTensorHom
import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation

/-!
# The endomorphisms of the units of the factors in a relative tensor product

Let `X` and `D` be linear Gray categories over `E`, and let `E` be a full subcategory of the
endomorphisms of their units.  In every completion of the relative tensor product, the endomorphisms
of the units of the two factors are full braided subcategories of those of the unit.  They
centralise each other, generate them, and contain the same copy of `E`.

* `firstCorner Φ i`, `secondCorner Φ i`: the two subcategories, in a completion `Φ`.
* `centralize_corners`, `exists_hom_corners`, `nonempty_iso_corners`: the three properties.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj tensorUnit)
open MultifusionClassification (centralAct IsDenseEmbedding)

section

variable {B : Type*} [Bicategory B] {a b : B} (f g : a ⟶ b)

theorem bijective_whiskerRight_id : Function.Bijective fun η : f ⟶ g => η ▷ 𝟙 b := by
  have h : (fun η : f ⟶ g => η ▷ 𝟙 b) = ((ρ_ f).homCongr (ρ_ g)).symm :=
    funext fun η => Bicategory.whiskerRight_id η
  exact h ▸ Equiv.bijective _

theorem bijective_whiskerLeft_id : Function.Bijective fun η : f ⟶ g => 𝟙 a ◁ η := by
  have h : (fun η : f ⟶ g => 𝟙 a ◁ η) = ((λ_ f).homCongr (λ_ g)).symm :=
    funext fun η => Bicategory.id_whiskerLeft η
  exact h ▸ Equiv.bijective _

end

variable {k : Type w} [Field k] {ι : Type} {E : Type v} [Category.{u} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] {X D : CentralCat.{w, u} k ι E} {i : ι}

section

variable [(D.central.fn i).Full] [(D.central.fn i).Faithful] {e : E}

theorem bijective_centralAct_unit (e e' : E) :
    Function.Bijective ((centralAct D (D.toGrayCat.unit i)).map : (e ⟶ e') → _) := by
  have h : centralAct D (D.toGrayCat.unit i) = D.central.fn i :=
    congrArg (D.central.fn i ⋙ ·) (actRight_unit D.toGrayCat i)
  have : (centralAct D (D.toGrayCat.unit i)).Full := h ▸ inferInstance
  have : (centralAct D (D.toGrayCat.unit i)).Faithful := h ▸ inferInstance
  exact (Functor.FullyFaithful.ofFullyFaithful (centralAct D _)).map_bijective _ _

/-- Isomorphisms from the values of the objects of `E` are universal. -/
theorem bijective_whiskerRight_comp {g : D.toGrayCat.EndUnit i}
    (b : act D (D.toGrayCat.unit i) e ≫ 𝟙 _ ⟶ g) [IsIso b] (e' : E) : Function.Bijective
      fun s : e' ⟶ e => (centralAct D (D.toGrayCat.unit i)).map s ▷ 𝟙 (D.toGrayCat.unit i) ≫ b :=
  (asIso b).homToEquiv.bijective.comp
    ((bijective_whiskerRight_id _ _).comp (bijective_centralAct_unit e' e))

end

variable [IsAlgClosed k] [IsMultifusion k E]

theorem bijective_endPairMap_left [(D.central.fn i).Full] [(D.central.fn i).Faithful]
    (f f' : X.toGrayCat.EndUnit i) : Function.Bijective
      fun a : f ⟶ f' => endPairMap (D := D) a (𝟙 (𝟙 (D.toGrayCat.unit i))) :=
  (bijective_toHom (P := Pair.unit X D i) (Q := Pair.unit X D i) (p := endPair f (𝟙 _))
    (q := endPair f' (𝟙 _)) (bijective_whiskerRight_comp
      ((actUnit D (D.toGrayCat.unit i)).inv ▷ 𝟙 _ ≫ (λ_ _).hom ≫ 𝟙 _))).comp
        ((ρ_ f').symm ≪≫ whiskerLeftIso f' (actUnit X _)).homToEquiv.bijective

theorem bijective_endPairMap_right [(X.central.fn i).Full] [(X.central.fn i).Faithful]
    (g g' : D.toGrayCat.EndUnit i) : Function.Bijective
      fun b : g ⟶ g' => endPairMap (X := X) (𝟙 (𝟙 (X.toGrayCat.unit i))) b := by
  let s := 𝟙 (𝟙 (X.toGrayCat.unit i)) ≫ (ρ_ _).inv ≫ 𝟙 _ ◁ (actUnit X (X.toGrayCat.unit i)).hom
  let r := (actUnit D (D.toGrayCat.unit i)).inv ▷ g ≫ (λ_ _).hom
  have h : (fun b : g ⟶ g' => endPairMap (X := X) (𝟙 (𝟙 (X.toGrayCat.unit i))) b) = (s ≫ ·) ∘
      (fun η => 𝟙 (X.toGrayCat.unit i) ◁ η) ∘ (centralAct X (X.toGrayCat.unit i)).map ∘
        classify D ∘ (r ≫ ·) :=
    funext fun b => congrArg (fun t => s ≫ _ ◁ (centralAct X _).map (classify D t))
      (Category.assoc _ _ _).symm
  rw [h]
  exact (asIso s).homFromEquiv.symm.bijective.comp ((bijective_whiskerLeft_id _ _).comp
    ((bijective_centralAct_unit _ _).comp ((Equiv.bijective _).comp
      (asIso r).homFromEquiv.symm.bijective)))

/-- The exchange of the two values of an object of `E` is not zero. -/
theorem balance_ne_zero [(D.central.fn i).Full] [(D.central.fn i).Faithful] (e : E)
    (h : 𝟙 ((X.central.fn i).obj e) ≠ 0) : balance X D i e ≠ 0 := by
  let b : act D (D.toGrayCat.unit i) e ≫ 𝟙 _ ⟶ endo D e i :=
    eqToHom ((Bicategory.Strict.comp_id _).trans (act_unit D i e))
  have := isIso_classify (bijective_whiskerRight_comp b)
  let s := eqToHom ((act_unit X i e).symm.trans (Bicategory.Strict.id_comp _).symm) ≫
    𝟙 (X.toGrayCat.unit i) ◁ (centralAct X (X.toGrayCat.unit i)).map (classify D b)
  intro h₀
  have h₁ : s = 0 := h₀
  exact h ((IsIso.hom_inv_id s).symm.trans ((congrArg (· ≫ inv s) h₁).trans Limits.zero_comp))

instance [(D.central.fn i).Full] [(D.central.fn i).Faithful] :
    (fstFunctor (endPairs X D i)).Full := ⟨(bijective_endPairMap_left _ _).surjective⟩

instance [(D.central.fn i).Full] [(D.central.fn i).Faithful] :
    (fstFunctor (endPairs X D i)).Faithful := ⟨fun h => (bijective_endPairMap_left _ _).injective h⟩

instance [(X.central.fn i).Full] [(X.central.fn i).Faithful] :
    (sndFunctor (endPairs X D i)).Full := ⟨(bijective_endPairMap_right _ _).surjective⟩

instance [(X.central.fn i).Full] [(X.central.fn i).Faithful] :
    (sndFunctor (endPairs X D i)).Faithful :=
  ⟨fun h => (bijective_endPairMap_right _ _).injective h⟩

/-! ### The two subcategories -/

section

open MonoidalCategory

variable {L : LinearGrayCat.{w, u} k ι} (Φ : relativeProduct X D ⟶ L) (i : ι)

/-- The endomorphisms of a unit of the first factor, in a completion of the product. -/
noncomputable abbrev firstCorner : X.toGrayCat.EndUnit i ⥤ L.EndUnit i :=
  fstFunctor (endPairs X D i) ⋙ Φ.endMap i

/-- The endomorphisms of a unit of the second factor, in a completion of the product. -/
noncomputable abbrev secondCorner : D.toGrayCat.EndUnit i ⥤ L.EndUnit i :=
  sndFunctor (endPairs X D i) ⋙ Φ.endMap i

/-- The two subcategories centralise each other. -/
theorem centralize_corners (f : X.toGrayCat.EndUnit i) (g : D.toGrayCat.EndUnit i) :
    Centralize ((firstCorner Φ i).obj f) ((secondCorner Φ i).obj g) :=
  Centralize.map (Φ.endMap i) (isProdBraided_endPairs.centralize_map_prod
    (centralize_unit_right f) (centralize_unit_left g))

variable {Φ} (hΦ : IsDenseEmbedding Φ)

include hΦ

/-- The two subcategories generate the endomorphisms of the unit. -/
theorem exists_hom_corners [IsFusion k (X.toGrayCat.EndUnit i)]
    [IsFusion k (D.toGrayCat.EndUnit i)] [IsFusion k (L.EndUnit i)] (N : L.EndUnit i) [Simple N] :
    ∃ (f : X.toGrayCat.EndUnit i) (g : D.toGrayCat.EndUnit i)
      (p : (firstCorner Φ i).obj f ⊗ (secondCorner Φ i).obj g ⟶ N),
      Simple f ∧ Simple g ∧ p ≠ 0 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := L.EndUnit i)
  obtain ⟨z, ⟨r⟩⟩ := hΦ.exists_retract_endMap N
  obtain ⟨s⟩ : Nonempty ((firstCorner Φ i).obj (PairHom.fst z) ⊗
      (secondCorner Φ i).obj (PairHom.snd z) ≅ (Φ.endMap i).obj z) :=
    (nonempty_fstFunctor_tensor_sndFunctor_iso (T := endPairs X D i) (PairHom.fst z)
      (PairHom.snd z)).map fun t => Functor.Monoidal.μIso (Φ.endMap i) _ _ ≪≫ (Φ.endMap i).mapIso t
  refine exists_simple_hom_tensor_ne_zero k (firstCorner Φ i) (secondCorner Φ i) (s.hom ≫ r.r)
    fun h => id_nonzero N ?_
  rw [← r.retract, ← s.inv_hom_id_assoc r.r, h, Limits.comp_zero, Limits.comp_zero]

/-- The values of an object of `E` in the two subcategories are isomorphic if they are simple. -/
theorem nonempty_iso_corners [(D.central.fn i).Full] [(D.central.fn i).Faithful] (e : E)
    [Limits.HasKernels (L.EndUnit i)] [Simple ((firstCorner Φ i).obj ((X.central.fn i).obj e))]
    [Simple ((secondCorner Φ i).obj ((D.central.fn i).obj e))] :
    Nonempty ((firstCorner Φ i).obj ((X.central.fn i).obj e) ≅
      (secondCorner Φ i).obj ((D.central.fn i).obj e)) := by
  have := hΦ.faithful_endMap i
  have h₀ : 𝟙 ((X.central.fn i).obj e) ≠ 0 := fun h₀ => id_nonzero _
    (((firstCorner Φ i).map_id _).symm.trans ((congrArg _ h₀).trans (Functor.map_zero _ _ _)))
  let b : (firstCorner Φ i).obj ((X.central.fn i).obj e) ⟶
      (secondCorner Φ i).obj ((D.central.fn i).obj e) := (Φ.endMap i).map (balance X D i e)
  have : IsIso b := isIso_of_hom_simple fun h₁ => balance_ne_zero e h₀
    ((Φ.endMap i).map_injective (h₁.trans (CategoryTheory.Functor.map_zero (Φ.endMap i)
      (firstValue X D i e) (secondValue X D i e)).symm))
  exact ⟨asIso b⟩

end

end FurtherProofs.RelativeProduct
