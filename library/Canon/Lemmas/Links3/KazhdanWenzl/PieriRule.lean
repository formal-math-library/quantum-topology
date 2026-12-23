/-
The objects of a Pieri system obey the Pieri rule.
-/
import Canon.Lemmas.KazhdanWenzl.PieriSystem
import Canon.Lemmas.Young.Covers
import Canon.Published3.KazhdanWenzl.PieriRule

/-!
# Pieri systems and the Pieri rule

A Pieri system with the Young diagrams with at most `n` rows as labels gives a family of objects
that obeys the Pieri rule.

* `exists_iso_biproduct`: an object with inclusions and projections is a direct sum.
* `PieriRule.obj`: the object of a Young diagram.
* `PieriRule.isPieriFamily`: these objects obey the Pieri rule.
-/

namespace Published3

open CategoryTheory MonoidalCategory Limits KazhdanWenzl

universe v u

/-- An object with inclusions and projections of finitely many others that satisfy the relations of
a direct sum is their direct sum. -/
theorem exists_iso_biproduct {C : Type u} [Category.{v} C] [Preadditive C] {J : Type} [Fintype J]
    {F : J → C} {A : C} (incl : ∀ j, F j ⟶ A) (proj : ∀ j, A ⟶ F j)
    (h₁ : ∀ j, incl j ≫ proj j = 𝟙 (F j)) (h₂ : ∀ i j, i ≠ j → incl i ≫ proj j = 0)
    (h₃ : ∑ j, proj j ≫ incl j = 𝟙 A) : ∃ _ : HasBiproduct F, Nonempty (A ≅ ⨁ F) := by
  classical
  let b : Bicone F :=
    { pt := A
      π := proj
      ι := incl
      ι_π := fun i j => by
        by_cases h : i = j
        · subst h
          simp [h₁]
        · simp [h, h₂ i j h] }
  have hb : b.IsBilimit := isBilimitOfTotal b h₃
  have : HasBiproduct F := HasBiproduct.mk ⟨b, hb⟩
  exact ⟨this, ⟨biproduct.uniqueUpToIso F hb⟩⟩

namespace PieriRule

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C} {n : ℕ}

open Classical in
/-- The object of a Young diagram in a Pieri system, the unit object when the diagram has more than
`n` rows. -/
noncomputable def obj (P : PieriSystem k X (YDn n) (YDn.edge n)) (μ : YoungDiagram) : C :=
  if h : μ.colLen 0 ≤ n then P.T μ.card ⟨μ, rfl, h⟩ else 𝟙_ C

/-- The object of a label. -/
noncomputable def objIso (P : PieriSystem k X (YDn n) (YDn.edge n)) {m : ℕ} (μ : YoungDiagram)
    (hm : μ.card = m) (hμ : μ.colLen 0 ≤ n) : obj P μ ≅ P.T m ⟨μ, hm, hμ⟩ :=
  eqToIso <| by
    subst hm
    exact dif_pos hμ

/-- The label of a diagram with one box more. -/
def label {μ : YoungDiagram} (ν : {ν // AddsBox n μ ν}) : YDn n (μ.card + 1) :=
  ⟨ν.1, ν.2.2.2, ν.2.1⟩

theorem label_injective (μ : YoungDiagram) :
    Function.Injective (label (n := n) (μ := μ)) := fun _ _ h =>
  Subtype.ext (congrArg (fun l : YDn n (μ.card + 1) => l.1) h)

instance (μ : YoungDiagram) : Finite {ν // AddsBox n μ ν} :=
  Finite.of_injective _ (label_injective μ)

/-- The object of a diagram with one box more. -/
noncomputable def boxIso (P : PieriSystem k X (YDn n) (YDn.edge n)) {μ : YoungDiagram}
    (ν : {ν // AddsBox n μ ν}) : obj P ν.1 ≅ P.T (μ.card + 1) (label ν) :=
  objIso P ν.1 ν.2.2.2 ν.2.1

/-- The decomposition of an object into the objects of the next level. -/
theorem exists_iso (P : PieriSystem k X (YDn n) (YDn.edge n)) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) {A : C} (incl : ∀ j, P.T (μ.card + 1) j ⟶ A)
    (proj : ∀ j, A ⟶ P.T (μ.card + 1) j)
    (h₁ : ∀ j, YDn.edge n μ.card ⟨μ, rfl, hμ⟩ j → incl j ≫ proj j = 𝟙 _)
    (h₀ : ∀ j, ¬ YDn.edge n μ.card ⟨μ, rfl, hμ⟩ j → incl j = 0)
    (h₂ : ∑ j, proj j ≫ incl j = 𝟙 A) :
    ∃ _ : HasBiproduct fun ν : {ν // AddsBox n μ ν} => obj P ν,
      Nonempty (A ≅ ⨁ fun ν : {ν // AddsBox n μ ν} => obj P ν) := by
  classical
  have := Fintype.ofFinite {ν // AddsBox n μ ν}
  refine exists_iso_biproduct (fun ν => (boxIso P ν).hom ≫ incl (label ν))
    (fun ν => proj (label ν) ≫ (boxIso P ν).inv) (fun ν => ?_) (fun ν ν' h => ?_) ?_
  · rw [Category.assoc, ← Category.assoc (incl _), h₁ (label ν) ν.2.2.1, Category.id_comp,
      Iso.hom_inv_id]
  · have h' : incl (label ν) ≫ proj (label ν') = 0 :=
      (P.orth (μ.card + 1)).eq_zero (fun e => h (label_injective μ e)) _
    rw [Category.assoc, ← Category.assoc (incl _), h', zero_comp, comp_zero]
  · rw [← h₂]
    refine Fintype.sum_of_injective label (label_injective μ) _ _ (fun j hj => ?_) fun ν => ?_
    · rw [h₀ j fun hj' => hj ⟨⟨j.1, j.2.2, hj', j.2.1⟩, rfl⟩, comp_zero]
    · rw [Category.assoc, Iso.inv_hom_id_assoc]

/-- **The objects of a Pieri system obey the Pieri rule** when they are simple. -/
theorem isPieriFamily (P : PieriSystem k X (YDn n) (YDn.edge n)) (hP : ∀ m l, Simple (P.T m l)) :
    IsPieriFamily n X (obj P) where
  unit := by
    have h : (⊥ : YoungDiagram) = P.root.1 :=
      (YoungDiagram.eq_bot_of_card_eq_zero P.root.2.1).symm
    exact ⟨eqToIso (congrArg (obj P) h) ≪≫ objIso P P.root.1 P.root.2.1 P.root.2.2 ≪≫ P.unitIso⟩
  simple μ hμ := by
    have := hP μ.card ⟨μ, rfl, hμ⟩
    exact Simple.of_iso (objIso P μ rfl hμ)
  eq_of_iso μ ν hμ hν h := by
    rintro ⟨e⟩
    by_contra hne
    have hne' : (⟨μ, h, hμ⟩ : YDn n ν.card) ≠ ⟨ν, rfl, hν⟩ := fun h =>
      hne (congrArg (fun l : YDn n ν.card => l.1) h)
    let f := (objIso P μ h hμ).symm ≪≫ e ≪≫ objIso P ν rfl hν
    have h₀ : f.hom = 0 := (P.orth ν.card).eq_zero hne' _
    refine P.ne_zero ν.card ⟨μ, h, hμ⟩ ?_
    rw [← f.hom_inv_id, h₀, zero_comp]
  tensor μ hμ := by
    let l : YDn n μ.card := ⟨μ, rfl, hμ⟩
    obtain ⟨h, ⟨r⟩⟩ := exists_iso P hμ (P.inclR l) (P.projR l) (P.inclR_projR l)
      (P.inclR_eq_zero l) (P.sum_projR_inclR l)
    obtain ⟨_, ⟨s⟩⟩ := exists_iso P hμ (P.inclL l) (P.projL l) (P.inclL_projL l)
      (P.inclL_eq_zero l) (P.sum_projL_inclL l)
    exact ⟨h, ⟨whiskerRightIso (objIso P μ rfl hμ) X ≪≫ r⟩,
      ⟨whiskerLeftIso X (objIso P μ rfl hμ) ≪≫ s⟩⟩

end PieriRule

end Published3
