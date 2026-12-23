/-
The class of words of free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Evaluations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Generation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.ModuleWords

/-!
# The class of words of free left modules

A modification that commutes with an action is determined by its value at one object if all objects
are ends of suitable 1-morphisms from multiples of it.  So the words of free left modules over
algebroids whose multiplications split have finite-dimensional spaces of modifications.

## Main definitions

* `Algebroid.IsSplit A`: the identities are retracts of composites with the multiplications.
* `Algebroid.words hA hG hs`: the class of identities and words.

## Main results

* `Algebroid.IsWord.finite_modifications`: the spaces of modifications are finite-dimensional.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- Whiskering with a 1-morphism is injective if the identity is a retract of a composite. -/
theorem whiskerLeft_injective_of_retract {B : Type*} [Bicategory B] {a b c : B} {t : b ⟶ a}
    {f : a ⟶ b} (e : Retract (𝟙 b) (t ≫ f)) {p q : b ⟶ c} {θ θ' : p ⟶ q} (h : f ◁ θ = f ◁ θ') :
    θ = θ' := by
  have key (θ : p ⟶ q) : 𝟙 b ◁ θ = e.i ▷ p ≫ (t ≫ f) ◁ θ ≫ e.r ▷ q := by
    rw [← whisker_exchange_assoc, ← comp_whiskerRight, e.retract, id_whiskerRight, Category.comp_id]
  have h' := key θ
  rw [comp_whiskerLeft, h, ← comp_whiskerLeft, ← key] at h'
  rwa [id_whiskerLeft, id_whiskerLeft, cancel_epi, cancel_mono] at h'

/-- The spaces of modifications are finite-dimensional if every object is the end of a 1-morphism
from a multiple of one object with which whiskering is injective. -/
theorem ActedFamily.finite_modifications {k : Type w} [Field k] {ι : Type} {S : Type u}
    [Quiver.{u} S] {M : ActedFamily.{w, u} k ι S} {i j : ι} {U V : M.Fun i j} (x₀ : M.hom j)
    (h : ∀ x : M.hom j, ∃ (s : S) (y : M.hom j) (p : y ⟶ x), M.act s x₀ = y ∧
      ∀ {q q' : U.obj x ⟶ V.obj x} {θ θ' : q ⟶ q'},
        (U.fn.map y x).obj p ◁ θ = (U.fn.map y x).obj p ◁ θ' → θ = θ') (F F' : Trans U V) :
    Module.Finite k (modifications F F') := by
  have := (LocallyLinear.homFinite (k := k) (U.obj x₀) (V.obj x₀)).finiteDimensional_hom
    (F.app x₀) (F'.app x₀)
  refine Module.Finite.of_injective ((LinearMap.proj x₀).comp (modifications F F').subtype)
    fun Γ Γ' e => Subtype.ext (funext fun x => ?_)
  obtain ⟨s, y, p, rfl, hp⟩ := h x
  have e₁ : Γ.1 (M.act s x₀) = Γ'.1 (M.act s x₀) := Cells.cell_injective (by
    rw [cell_modification_act, cell_modification_act]
    exact congrArg (fun t : F.app x₀ ⟶ F'.app x₀ => Cells.mapFun (M.fn s) (Cells.cell t)) e)
  refine hp ((cancel_epi (F.nat p).hom).1 ?_)
  rw [← Γ.2.1, ← Γ'.2.1, e₁]

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- An algebroid *splits* if its identities are retracts of composites with its multiplications. -/
def IsSplit {G : Type u} (A : Algebroid D G) : Prop :=
  ∀ g h l, ∃ t : A.obj g l ⟶ D.tensor (A.obj g h) (A.obj h l),
    Nonempty (Retract (𝟙 (A.obj g l)) (t ≫ A.mulHom g h l))

/-- The identities are retracts of composites with the actions on free left modules. -/
theorem IsSplit.exists_retract {G : Type u} {A : Algebroid D G} (hs : A.IsSplit)
    (X : G × D.hom 0 0) (g h : G) : ∃ t : A.value X g ⟶ D.tensor (A.obj g h) (A.value X h),
      Nonempty (Retract (𝟙 (A.value X g)) (t ≫ A.action X g h)) := by
  obtain ⟨t, ⟨e⟩⟩ := hs g h X.1
  refine ⟨castArr (((D.right X.2).map _ _).obj t) rfl (D.tensor_assoc _ _ _),
    nonempty_retract_of_arr (e.map ((D.right X.2).map _ _)) (congrArg arr ((D.right X.2).map_id _))
      ?_⟩
  exact (congrArg arr ((D.right X.2).map_comp _ _)).trans ((arr_comp_eq _ _).trans
    ((congrArg₂ hcomp (arr_castArr _ _ _) (arr_castArr _ _ _)).symm.trans (arr_comp_eq _ _).symm))

variable {ι : Type} {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent)
  {i j : ι}

variable {hA} in
/-- The images of a 1-morphism under words have sections up to retracts if its values have. -/
theorem IsWord.exists_retract {U : (moduleFamily hA).Fun i j} (hU : IsWord hA U)
    {X Y : (moduleFamily hA).hom j} (p : Y ⟶ X)
    (hp : ∀ l, ∃ t : (A j).value X l ⟶ (A j).value Y l,
      Nonempty (Retract (𝟙 _) (t ≫ ModuleHom.app p l))) (g : G i) :
    ∃ t : (A i).value (U.obj X) g ⟶ (A i).value (U.obj Y) g,
      Nonempty (Retract (𝟙 _) (t ≫ ModuleHom.app ((U.fn.map Y X).obj p) g)) := by
  cases hU with
  | one => exact hp g
  | word g' r h' =>
    obtain ⟨t, ⟨e⟩⟩ := hp h'
    refine ⟨((D.left ((A i).obj g g')).map _ _).obj (((D.left r).map _ _).obj t),
      nonempty_retract_of_arr (e.map ((D.left r).map _ _ ⋙ (D.left ((A i).obj g g')).map _ _))
        ?_ ?_⟩
    · exact congrArg arr ((congrArg _ ((D.left r).map_id _)).trans ((D.left _).map_id _))
    · exact congrArg arr ((congrArg _ ((D.left r).map_comp _ _)).trans ((D.left _).map_comp _ _))

variable {hA} in
/-- The spaces of modifications out of words are finite-dimensional. -/
theorem IsWord.finite_modifications {U V : (moduleFamily hA).Fun i j} (hU : IsWord hA U)
    (hG : Nonempty (G j)) (hs : (A j).IsSplit) (F F' : ActedFamily.Trans U V) :
    Module.Finite k (ActedFamily.modifications F F') := by
  obtain ⟨h⟩ := hG
  refine ActedFamily.finite_modifications (M := moduleFamily hA) (h, D.unit 0) (fun X =>
    ⟨(A j).value X h, (h, (A j).value X h), evaluation (hA j) X h,
      congrArg (Prod.mk h) (D.unit_tensor _), fun e => Subtype.ext (funext fun g => ?_)⟩) F F'
  obtain ⟨t, ⟨e'⟩⟩ := hU.exists_retract (evaluation (hA j) X h)
    (fun l => hs.exists_retract X l h) g
  exact whiskerLeft_injective_of_retract e' (congrArg (component · g) e)

/-- The class of identities and words. -/
def words (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit) :
    (moduleFamily hA).FunctorClass where
  mem := IsWord hA
  one := .one
  mul := .comp
  finite hU _ F F' := hU.finite_modifications (hG _) (hs _) F F'

end Algebroid

end FurtherProofs.MultifusionClassification
