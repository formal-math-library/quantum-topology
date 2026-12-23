import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.RightAdjoint
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Dual
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Summand
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.UnitComponent

/-!
# The counit of a cofree central endomorphism has a linear section

A 2-morphism from a central endomorphism to the identity of a unit has a value at every object, a
2-morphism to the identity of the object.  For the cofree central endomorphism on the identity, the
natural families of 2-morphisms to identities are the values of its sections.  The idempotents that
cut out the component of the unit form such a family, and thus give a linear section of the counit.

## Main results

* `value_natural`, `value_comp`: the values of a 2-morphism to the identity of a unit.
* `exists_linear_section`: the section of the counit.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

/-- The value at `x` of a 2-morphism from a central endomorphism to an identity. -/
def value (z : D.CentralEnd) (f : z.app l ⟶ 𝟙 _) (x : D.hom j l) :
    (D.actRight x).obj (z.app j) ⟶ 𝟙 x :=
  (z.halfBraiding x).hom ≫ (D.actLeft x).map f ≫ eqToHom (actLeft_obj_id x)

/-- Values are natural in the object. -/
theorem value_natural (z : D.CentralEnd) (f : z.app l ⟶ 𝟙 _) {x x' : D.hom j l} (g : x ⟶ x') :
    value z f x ▷ g ≫ (λ_ g).hom ≫ (ρ_ g).inv =
      (D.swapRight (z.app j) g).hom ≫ g ◁ value z f x' := by
  have h := LegsComm.comp (z.natural g) (legsComm_swapLeft D f g)
  unfold LegsComm at h
  replace h := congrArg cell h
  apply eq_of_cell
  simp [value, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at h ⊢
  exact h

/-- The image of a 2-morphism to an identity is natural in the object. -/
theorem actRight_natural {p : D.EndUnit j} (f : p ⟶ 𝟙 _) {x x' : D.hom j l} (g : x ⟶ x') :
    ((D.actRight x).map f ≫ eqToHom (actRight_obj_id x)) ▷ g ≫ (λ_ g).hom ≫ (ρ_ g).inv =
      (D.swapRight p g).hom ≫ g ◁ ((D.actRight x').map f ≫ eqToHom (actRight_obj_id x')) := by
  have h := legsComm_swapRight D f g
  unfold LegsComm at h
  replace h := congrArg cell h
  apply eq_of_cell
  simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at h ⊢
  exact h

/-- The value of a composite. -/
theorem map_value {z z' : D.CentralEnd} (g : z ⟶ z') (f : z'.app l ⟶ 𝟙 _) (x : D.hom j l) :
    (D.actRight x).map (g.app j) ≫ value z' f x = value z (g.app l ≫ f) x := by
  rw [value, value, reassoc_of% (g.comm x), Functor.map_comp_assoc]

/-- The value of a product. -/
theorem value_comp (z z' : D.CentralEnd) (f : z.app l ⟶ 𝟙 _) (f' : z'.app l ⟶ 𝟙 _)
    (x : D.hom j l) : value (CentralEnd.comp z z') (f ▷ z'.app l ≫ (λ_ _).hom ≫ f') x =
      eqToHom (D.actRight_comp x _ _) ≫ value z f x ▷ _ ≫ (λ_ _).hom ≫ value z' f' x := by
  have h : (z.halfBraiding x).hom ▷ _ ≫ _ ◁ (z'.halfBraiding x).hom ≫
      ((D.actLeft x).map f ≫ eqToHom (actLeft_obj_id x)) ▷ _ ≫ (λ_ _).hom ≫ (D.actLeft x).map f' ≫
        eqToHom (actLeft_obj_id x) = value z f x ▷ _ ≫ (λ_ _).hom ≫ value z' f' x := by
    simp only [value, comp_whiskerRight, Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc, leftUnitor_naturality_assoc]
  replace h := congrArg cell h
  apply eq_of_cell
  simp [value, Strict.leftUnitor_eqToIso] at h
  simpa [value, CentralEnd.comp, CentralEnd.compBraiding, Strict.leftUnitor_eqToIso, eqToHom_map,
    actLeft_map_whiskerRight] using h

/-- 2-morphisms to a cofree central endomorphism are determined by their values. -/
theorem eq_of_value {A : D.CentralEnd} {c : A.app l ⟶ 𝟙 _}
    (hu : IsUniversal (centralFamily A c l)) {p : D.EndUnit l} {t t' : p ⟶ A.app l}
    (h : ∀ x, (D.actRight x).map t ≫ value A c x = (D.actRight x).map t' ≫ value A c x) :
    t = t' := by
  refine (hu p).1 (Subtype.ext (funext fun x => ?_))
  have h' := congrArg cell (h x)
  simp [value] at h'
  apply eq_of_cell
  simpa [precompFamilies, centralFamily] using h'

/-- Natural families of 2-morphisms to identities factor through a cofree central endomorphism. -/
theorem exists_value {A : D.CentralEnd} {c : A.app l ⟶ 𝟙 _}
    (hu : IsUniversal (centralFamily A c l)) {p : D.EndUnit l}
    (φ : ∀ x : D.hom l l, (D.actRight x).obj p ⟶ 𝟙 x)
    (hφ : ∀ {x x' : D.hom l l} (f : x ⟶ x'),
      φ x ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv = (D.swapRight p f).hom ≫ f ◁ φ x') :
    ∃ t : p ⟶ A.app l, ∀ x, (D.actRight x).map t ≫ value A c x = φ x := by
  let v (x : D.hom l l) : ((D.right x).map _ _).obj p ⟶ (D.actLeft (D.tensor (D.unit l) x)).obj
      (𝟙 (D.unit l)) := castCell (φ x) (by simp) (by simp [D.unit_tensor, D.tensor_unit])
  have hvφ (x : D.hom l l) : cell (v x) = cell (φ x) := cell_castCell _ _ _
  have hv : v ∈ families (𝟙 (D.unit l)) p := fun x x' f => by
    have h := congrArg cell (hφ f)
    apply eq_of_cell
    simp [-cell_castCell, hvφ, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at h ⊢
    exact h
  obtain ⟨t, ht⟩ := (hu p).2 ⟨v, hv⟩
  refine ⟨t, fun x => ?_⟩
  have h := (congrArg cell (congrFun (congrArg Subtype.val ht) x)).trans (hvφ x)
  simp [precompFamilies, centralFamily] at h
  apply eq_of_cell
  simpa [value] using h

section Support

variable {A : D.CentralEnd} {c : A.app l ⟶ 𝟙 (D.unit l)}
  (hu : IsUniversal (centralFamily A c l))
  (hD : IsFiniteSemisimpleTwoCategory (D.hom l l).Obj k)

/-- The value past a unit. -/
theorem value_unit (z : D.CentralEnd) (f : z.app l ⟶ 𝟙 _) :
    value z f (D.unit l) =
      (D.actRight (D.unit l)).map f ≫ eqToHom (actRight_obj_id (D.unit l)) := by
  apply eq_of_cell
  simp [value, CentralEnd.cell_halfBraiding_unit]
  exact id_vcomp rfl

include hu in
/-- The idempotents of the component of the unit, as a section of the counit. -/
theorem exists_section : ∃ s : 𝟙 (D.unit l) ⟶ A.app l, s ≫ c = 𝟙 _ ∧ ∀ x : D.hom l l,
    (D.actRight x).map s ≫ value A c x =
      eqToHom (actRight_obj_id x) ≫ (exists_component hD (D.unit l) x).choose := by
  obtain ⟨s, hs⟩ := exists_value hu (fun x => eqToHom (actRight_obj_id x) ≫
    (exists_component hD (D.unit l) x).choose) fun {x x'} f => by
      have h := congrArg cell (component_natural hD (D.unit l) f)
      apply eq_of_cell
      simp [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at h ⊢
      rw [h]
      exact (id_vcomp ((arr_dom_lwhisker rfl).trans (by simp))).symm
  refine ⟨s, ?_, hs⟩
  have h := congrArg cell (hs (D.unit l))
  have h' : (exists_component hD (D.unit l) (D.unit l)).choose = 𝟙 _ := by
    have h' := (exists_component hD (D.unit l) (D.unit l)).choose_spec.1 (𝟙 _)
    rw [id_whiskerLeft, ← Iso.eq_inv_comp, Iso.comp_inv_eq] at h'
    simpa using h'
  rw [value_unit, h'] at h
  apply eq_of_cell
  simpa [D.unit_tensor] using h

/-- Values and images agree on the component of the unit. -/
theorem whiskerLeft_value (z : D.CentralEnd) (f : z.app l ⟶ 𝟙 _) {x : D.hom l l}
    (g : D.unit l ⟶ x) :
    g ◁ (value z f x - (D.actRight x).map f ≫ eqToHom (actRight_obj_id x)) = 0 := by
  have h₁ := value_natural z f g
  have h₂ := actRight_natural f g
  rw [value_unit, h₂, cancel_epi] at h₁
  let L := AddMonoidHom.mk' (fun t : (D.actRight x).obj (z.app l) ⟶ 𝟙 x => g ◁ t)
    fun _ _ => LocallyLinear.whiskerLeft_add (k := k) _ _ _
  exact (map_sub L _ _).trans (sub_eq_zero.2 h₁.symm)

include hu hD in
/-- **The counit of a cofree central endomorphism has a linear section.** -/
theorem exists_linear_section : ∃ s : 𝟙 (D.unit l) ⟶ A.app l, s ≫ c = 𝟙 _ ∧
    ∀ m : A.app l ≫ A.app l ⟶ A.app l, (∀ x, (D.actRight x).map m ≫ value A c x =
      eqToHom (D.actRight_comp x _ _) ≫ value A c x ▷ _ ≫ (λ_ _).hom ≫ value A c x) →
        (λ_ (A.app l)).inv ≫ s ▷ A.app l ≫ m = c ≫ s := by
  obtain ⟨s, hsc, hs⟩ := exists_section hu hD
  refine ⟨s, hsc, fun m hm => eq_of_value hu fun x => ?_⟩
  obtain ⟨-, -, h₂, -⟩ := (exists_component hD (D.unit l) x).choose_spec
  have hx := hs x
  set θ := (exists_component hD (D.unit l) x).choose
  have h : θ ▷ _ ≫ (λ_ _).hom ≫ value A c x =
      (λ_ _).hom ≫ (D.actRight x).map c ≫ eqToHom (actRight_obj_id x) ≫ θ := by
    have h := h₂ _ (whiskerLeft_value A c)
    rw [id_whiskerLeft, ← Category.assoc, ← Category.assoc] at h
    replace h := Limits.zero_of_comp_mono _ h
    rw [Preadditive.comp_sub, sub_eq_zero, Category.assoc, Category.assoc] at h
    have hθ {p : x ⟶ x} (w : p ⟶ 𝟙 x) : θ ▷ p ≫ (λ_ p).hom ≫ w = (λ_ p).hom ≫ w ≫ θ := by
      rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
      simp
    rw [h, hθ, Category.assoc]
  have h₄ : (D.actRight x).map (s ▷ A.app l ≫ m) ≫ value A c x =
      eqToHom (D.actRight_comp x _ _) ≫ (eqToHom (actRight_obj_id x) ≫ θ) ▷ _ ≫ (λ_ _).hom ≫
        value A c x := by
    rw [Functor.map_comp, Category.assoc, hm, actRight_map_whiskerRight, ← hx]
    simp
  rw [Functor.map_comp, Category.assoc, h₄, Functor.map_comp, Category.assoc, hx,
    comp_whiskerRight_assoc, h]
  apply eq_of_cell
  simp [Strict.leftUnitor_eqToIso, eqToHom_map]

end Support

end FurtherProofs.MultifusionClassification
