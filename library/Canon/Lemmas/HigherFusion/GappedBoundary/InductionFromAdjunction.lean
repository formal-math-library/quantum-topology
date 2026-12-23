import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Induction from an adjoint of the evaluation at a boundary

Let `o` and `p` be objects of a bicategory, `ε : p ⟶ o` with a right adjoint `r`, and let the
morphisms `p ⟶ o` be read in a monoidal category `Φ` with `ε` at the unit, those `p ⟶ p` in
families of objects of `Φ` indexed by `ι`, so that acting with the family `a` sends `Y` to
`⊕ᵢ tᵢ ⊗ Y ⊗ aᵢ`. Then `ε ≫ r` is the family of the duals of the `tᵢ`, so composing `Y` with the
left adjoint of composition with `ε` and with `ε` again is the induction `⊕ᵢ tᵢ ⊗ Y ⊗ tᵢ'`.

* `HigherFusion.actionSum`: the action of families.
* `HigherFusion.precompAdjunction`, `HigherFusion.postcompAdjunction`: composition with adjoints.
* `HigherFusion.nonempty_induction_iso`: the induction.
* `HigherFusion.exists_universal_induction`: the input of the recognition of the centre.
-/

universe w₁ w v u v₁ u₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace HigherFusion

variable {Φ : Type u} [Category.{v} Φ] [Preadditive Φ] [MonoidalCategory Φ]
  [HasFiniteBiproducts Φ] {ι : Type w} [Fintype ι]

/-- The family `a` acts on `Y` as `⊕ᵢ tᵢ ⊗ Y ⊗ aᵢ`. -/
def actionSum (t : ι → Φ) : Φ ⥤ (ι → Φ) ⥤ Φ where
  obj Y :=
    { obj := fun a => ⨁ fun i => t i ⊗ (Y ⊗ a i)
      map := fun f => biproduct.map fun i => t i ◁ Y ◁ f i
      map_id := fun a => by ext; simp
      map_comp := fun f g => by ext; simp [whiskerLeft_comp] }
  map g := { app := fun a => biproduct.map fun i => t i ◁ g ▷ a i
             naturality := fun a b f => by
               ext
               simp [← whiskerLeft_comp, whisker_exchange] }
  map_id Y := by ext a; simp
  map_comp g g' := by ext a; simp [whiskerLeft_comp]

section Composition

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {a b : K} {l : a ⟶ b} {r : b ⟶ a}
  (adj : Bicategory.Adjunction l r)

/-- Precomposition with adjoint morphisms gives adjoint functors. -/
def precompAdjunction (c : K) : Bicategory.precomp c r ⊣ Bicategory.precomp c l :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun g h => adj.homEquiv₁.symm
      homEquiv_naturality_left_symm := fun f g => by
        change Bicategory.whiskerLeft r (f ≫ g) ≫ _ = Bicategory.whiskerLeft r f ≫ _
        exact (congrArg (· ≫ _) (Bicategory.whiskerLeft_comp r f g)).trans
          (Category.assoc _ _ _)
      homEquiv_naturality_right := fun f g => by
        change (_ ≫ _ ≫ _ ≫ Bicategory.whiskerLeft l (f ≫ g)) =
          (_ ≫ _ ≫ _ ≫ Bicategory.whiskerLeft l f) ≫ Bicategory.whiskerLeft l g
        exact (congrArg (_ ≫ _ ≫ _ ≫ ·) (Bicategory.whiskerLeft_comp l f g)).trans
          ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
            (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm) }

/-- Postcomposition with adjoint morphisms gives adjoint functors. -/
def postcompAdjunction (c : K) : Bicategory.postcomp c l ⊣ Bicategory.postcomp c r :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun g h => adj.homEquiv₂
      homEquiv_naturality_left_symm := fun f g => by
        change Bicategory.whiskerRight (f ≫ g) l ≫ _ = Bicategory.whiskerRight f l ≫ _
        exact (congrArg (· ≫ _) (Bicategory.comp_whiskerRight f g l)).trans (Category.assoc _ _ _)
      homEquiv_naturality_right := fun f g => by
        change (_ ≫ _ ≫ _ ≫ Bicategory.whiskerRight (f ≫ g) r) =
          (_ ≫ _ ≫ _ ≫ Bicategory.whiskerRight f r) ≫ Bicategory.whiskerRight g r
        exact (congrArg (_ ≫ _ ≫ _ ≫ ·) (Bicategory.comp_whiskerRight f g r)).trans
          ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
            (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _).symm) }

end Composition

variable (t t' : ι → Φ) [∀ i, ExactPairing (t' i) (t i)]

/-- Morphisms from the action on the unit to the unit are morphisms to the duals. -/
def actionSumHomEquiv (a : ι → Φ) :
    (((actionSum t).obj (𝟙_ Φ)).obj a ⟶ 𝟙_ Φ) ≃ (a ⟶ t') where
  toFun f i := tensorLeftHomEquiv (a i) (t' i) (t i) (𝟙_ Φ)
    (t i ◁ (λ_ (a i)).inv ≫ biproduct.ι (fun i => t i ⊗ (𝟙_ Φ ⊗ a i)) i ≫ f) ≫ (ρ_ (t' i)).hom
  invFun g := biproduct.desc fun i => t i ◁ (λ_ (a i)).hom ≫
    (tensorLeftHomEquiv (a i) (t' i) (t i) (𝟙_ Φ)).symm (g i ≫ (ρ_ (t' i)).inv)
  left_inv f := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    simp [← whiskerLeft_comp_assoc]
  right_inv g := by
    funext i
    simp [← whiskerLeft_comp_assoc]

/-- It is natural in the family. -/
theorem actionSumHomEquiv_naturality {a b : ι → Φ} (f : a ⟶ b)
    (g : ((actionSum t).obj (𝟙_ Φ)).obj b ⟶ 𝟙_ Φ) :
    actionSumHomEquiv t t' a (((actionSum t).obj (𝟙_ Φ)).map f ≫ g) =
      f ≫ actionSumHomEquiv t t' b g := by
  funext i
  suffices key : ∀ g : (⨁ fun i => t i ⊗ (𝟙_ Φ ⊗ b i)) ⟶ 𝟙_ Φ,
      tensorLeftHomEquiv (a i) (t' i) (t i) (𝟙_ Φ) (t i ◁ (λ_ (a i)).inv ≫
          biproduct.ι (fun i => t i ⊗ (𝟙_ Φ ⊗ a i)) i ≫
            biproduct.map (fun i => t i ◁ 𝟙_ Φ ◁ f i) ≫ g) ≫ (ρ_ (t' i)).hom =
        f i ≫ tensorLeftHomEquiv (b i) (t' i) (t i) (𝟙_ Φ) (t i ◁ (λ_ (b i)).inv ≫
          biproduct.ι (fun i => t i ⊗ (𝟙_ Φ ⊗ b i)) i ≫ g) ≫ (ρ_ (t' i)).hom from key g
  intro g
  rw [biproduct.ι_map_assoc, ← whiskerLeft_comp_assoc, ← leftUnitor_inv_naturality,
    whiskerLeft_comp_assoc]
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, ← associator_naturality_right_assoc,
    ← whisker_exchange_assoc]

variable {K : Type u₁} [Bicategory.{w₁, v₁} K] {o p : K} {ε : p ⟶ o} {r : o ⟶ p}
  (adj : Bicategory.Adjunction ε r) (Tq : (p ⟶ o) ⥤ Φ) (Te : (p ⟶ p) ⥤ (ι → Φ))
  [Te.Full] [Te.Faithful] [Tq.IsEquivalence] (hε : Tq.obj ε ≅ 𝟙_ Φ)
  (act : ∀ h : p ⟶ o,
    (Bicategory.postcomposing p p o).obj h ⋙ Tq ≅ Te ⋙ (actionSum t).obj (Tq.obj h))

variable (hTe : ∀ (i : ι) (x : Φ), ∃ a, Nonempty ((Te.obj a) i ≅ x) ∧
  ∀ j, j ≠ i → IsZero ((Te.obj a) j))

include adj hε act hTe in
/-- The family of `ε ≫ r` is that of the duals. -/
theorem nonempty_te_evaluation_iso : Nonempty (Te.obj (ε ≫ r) ≅ t') := by
  let c : Te ⋙ (actionSum t).obj (𝟙_ Φ) ≅ (Bicategory.postcomposing p p o).obj ε ⋙ Tq :=
    Functor.isoWhiskerLeft Te ((actionSum t).mapIso hε).symm ≪≫ (act ε).symm
  let e : ∀ a : p ⟶ p, (a ⟶ ε ≫ r) ≃ (Te.obj a ⟶ t') := fun a =>
    adj.homEquiv₂.symm.trans ((Functor.FullyFaithful.ofFullyFaithful Tq).homEquiv.trans
      (((c.app a).symm.homCongr hε).trans (actionSumHomEquiv t t' (Te.obj a))))
  have he : ∀ {a b : p ⟶ p} (f : a ⟶ b) (g : b ⟶ ε ≫ r), e a (f ≫ g) = Te.map f ≫ e b g := by
    intro a b f g
    change actionSumHomEquiv t t' (Te.obj a)
        (c.hom.app a ≫ Tq.map (adj.homEquiv₂.symm (f ≫ g)) ≫ hε.hom) =
      Te.map f ≫ actionSumHomEquiv t t' (Te.obj b)
        (c.hom.app b ≫ Tq.map (adj.homEquiv₂.symm g) ≫ hε.hom)
    rw [← actionSumHomEquiv_naturality]
    refine congrArg _ ?_
    have hn : ((actionSum t).obj (𝟙_ Φ)).map (Te.map f) ≫ c.hom.app b =
      c.hom.app a ≫ Tq.map (Bicategory.whiskerRight f ε) := c.hom.naturality f
    have h₂ : adj.homEquiv₂.symm (f ≫ g) =
        Bicategory.whiskerRight f ε ≫ adj.homEquiv₂.symm g := by
      simp [Bicategory.Adjunction.homEquiv₂]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) hn.symm)
    exact (congrArg (fun x => c.hom.app a ≫ Tq.map x ≫ hε.hom) h₂).trans
      ((congrArg (fun x => c.hom.app a ≫ x ≫ hε.hom) (Tq.map_comp _ _)).trans
        ((congrArg (c.hom.app a ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm))
  have hm : ∀ a : p ⟶ p,
      Function.Bijective fun g : Te.obj a ⟶ Te.obj (ε ≫ r) => g ≫ e _ (𝟙 _) := fun a => by
    have : (fun g : Te.obj a ⟶ Te.obj (ε ≫ r) => g ≫ e _ (𝟙 _)) = e a ∘ Te.preimage := by
      funext g
      simpa using (he (Te.preimage g) (𝟙 _)).symm
    rw [this]
    exact (e a).bijective.comp (Functor.FullyFaithful.ofFullyFaithful Te).homEquiv.symm.bijective
  let v : Te.obj (ε ≫ r) ⟶ t' := e _ (𝟙 _)
  have hiso : ∀ i, IsIso (v i) := fun i => by
    have key : ∀ x : Φ, Function.Bijective fun g : x ⟶ (Te.obj (ε ≫ r)) i => g ≫ v i := by
      intro x
      obtain ⟨a, ⟨j⟩, hz⟩ := hTe i x
      refine ⟨fun g g' hg => ?_, fun g => ?_⟩
      · classical
        let put (g : x ⟶ (Te.obj (ε ≫ r)) i) : Te.obj a ⟶ Te.obj (ε ≫ r) := fun l =>
          if h : l = i then eqToHom (by rw [h]) ≫ j.hom ≫ g ≫ eqToHom (by rw [h]) else 0
        have : put g = put g' := (hm a).1 (funext fun l => by
          rcases eq_or_ne l i with rfl | h
          · simp only [Pi.comp_apply, put, dite_true, eqToHom_refl, Category.comp_id,
              Category.id_comp, Category.assoc]
            exact congrArg (j.hom ≫ ·) hg
          · exact (hz l h).eq_of_src _ _)
        simpa [put] using congrFun this i
      · classical
        obtain ⟨f, hf⟩ := (hm a).2 fun l =>
          if h : l = i then eqToHom (by rw [h]) ≫ j.hom ≫ g ≫ eqToHom (by rw [h]) else 0
        refine ⟨j.inv ≫ f i, ?_⟩
        have := congrFun hf i
        simp only [Pi.comp_apply, dite_true, eqToHom_refl, Category.comp_id,
          Category.id_comp] at this
        simp [v, this]
    obtain ⟨w, hw⟩ := (key (t' i)).2 (𝟙 _)
    exact ⟨w, (key _).1 (by simp [show w ≫ v i = 𝟙 _ from hw]), hw⟩
  exact ⟨Pi.isoMk fun i => @asIso _ _ _ _ (v i) (hiso i)⟩

include adj hε act hTe in
/-- **The induction**: composing with `ε ≫ r` gives the induction of the reading. -/
theorem nonempty_induction_iso (h : p ⟶ o) :
    Nonempty (Tq.obj ((ε ≫ r) ≫ h) ≅ ⨁ fun i => t i ⊗ (Tq.obj h ⊗ t' i)) :=
  ⟨(act h).app (ε ≫ r) ≪≫
    ((actionSum t).obj (Tq.obj h)).mapIso
      (nonempty_te_evaluation_iso t t' adj Tq Te hε act hTe).some⟩

include adj hε act hTe in
/-- **The input of recognition by induction**: a functor that reads composition with `ε` has
universal morphisms, whose targets are the inductions. -/
theorem exists_universal_induction {B : Type*} [Category B] (U : B ⥤ Φ) (Bq : (o ⟶ o) ⥤ B)
    [Bq.IsEquivalence] (hU : Bq ⋙ U ≅ Bicategory.precomp o ε ⋙ Tq) :
    ∃ (L : Φ → B) (η : ∀ Y, Y ⟶ U.obj (L Y)),
      (∀ Y b, Function.Bijective fun f : L Y ⟶ b => η Y ≫ U.map f) ∧
      ∀ Y, Nonempty (U.obj (L Y) ≅ ⨁ fun i => t i ⊗ (Y ⊗ t' i)) := by
  let A := precompAdjunction adj o
  let A' := (Tq.asEquivalence.symm.toAdjunction.comp A).comp Bq.asEquivalence.toAdjunction
  let iso : Bq.asEquivalence.inverse ⋙ Bicategory.precomp o ε ⋙ Tq ≅ U :=
    Functor.isoWhiskerLeft _ hU.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight Bq.asEquivalence.counitIso U ≪≫ U.leftUnitor
  let A'' := A'.ofNatIsoRight ((Functor.associator _ _ _).symm ≪≫ Functor.associator _ _ _ ≪≫ iso)
  refine ⟨fun Y => Bq.obj (r ≫ Tq.asEquivalence.inverse.obj Y), fun Y => A''.unit.app Y,
    fun Y b => (funext fun f => (A''.homEquiv_unit Y b f : _)) ▸ (A''.homEquiv Y b).bijective,
    fun Y => ?_⟩
  let h := Tq.asEquivalence.inverse.obj Y
  obtain ⟨i⟩ := nonempty_induction_iso t t' adj Tq Te hε act hTe h
  exact ⟨hU.app (r ≫ h) ≪≫ Tq.mapIso (Bicategory.associator ε r h).symm ≪≫ i ≪≫
    biproduct.mapIso fun i => (tensorLeft (t i)).mapIso
      ((tensorRight (t' i)).mapIso (Tq.asEquivalence.counitIso.app Y))⟩

end HigherFusion
