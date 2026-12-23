import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Functors that do not see the 2-arrows

The 2-arrows between the arrows of a category `H` are recorded by a category `H₁` with two
functors to `H` and a common section.  Let every object be a retract, up to such a 2-arrow, of
one with a property `P`.  A functor on the objects with the property that does not see the
2-arrows, into a category in which idempotents split and every isomorphism is an identity,
extends to all objects, and the extension does not see the 2-arrows either.

## Main results

* `FurtherTheory.Condensation.exists_extension_modulo`
-/

universe v u v' u'

open CategoryTheory

namespace FurtherTheory.Condensation

variable {H : Type u'} [Category.{v'} H] {C : Type u} [Category.{v} C]

/-- Let every object be a retract of one with the property `P`, seen by a functor `G` on those
objects.  Then `G` extends to all objects, and the extension identifies two arrows as soon as
`G` identifies all their composites between objects with the property. -/
theorem exists_extension_of_seenRetracts [IsIdempotentComplete C] (P : ObjectProperty H)
    (G : P.FullSubcategory ⥤ C)
    (hP : ∀ z : H, ∃ (x : P.FullSubcategory) (r : x.obj ⟶ z) (s : z ⟶ x.obj),
      ∀ (a b : P.FullSubcategory) (p : a.obj ⟶ z) (q : z ⟶ b.obj),
        G.map (ObjectProperty.homMk (p ≫ s ≫ r ≫ q)) = G.map (ObjectProperty.homMk (p ≫ q))) :
    ∃ F : H ⥤ C, Nonempty (P.ι ⋙ F ≅ G) ∧ ∀ {z z' : H} (h h' : z ⟶ z'),
      (∀ (a b : P.FullSubcategory) (p : a.obj ⟶ z) (q : z' ⟶ b.obj),
        G.map (ObjectProperty.homMk (p ≫ h ≫ q)) = G.map (ObjectProperty.homMk (p ≫ h' ≫ q))) →
      F.map h = F.map h' := by
  choose x r s w using hP
  let mid {z z' : H} (h : z ⟶ z') : G.obj (x z) ⟶ G.obj (x z') :=
    G.map (ObjectProperty.homMk (r z ≫ h ≫ s z'))
  have comp_map : ∀ {a b c : P.FullSubcategory} (p : a.obj ⟶ b.obj) (q : b.obj ⟶ c.obj),
      G.map (ObjectProperty.homMk p : a ⟶ b) ≫ G.map (ObjectProperty.homMk q : b ⟶ c) =
        G.map (ObjectProperty.homMk (p ≫ q) : a ⟶ c) := fun p q => by
    rw [← G.map_comp]
    rfl
  have mid_comp {z₁ z₂ z₃ : H} (h : z₁ ⟶ z₂) (h' : z₂ ⟶ z₃) :
      mid h ≫ mid h' = mid (h ≫ h') := by
    refine (comp_map _ _).trans ?_
    have := w z₂ (x z₁) (x z₃) (r z₁ ≫ h) (h' ≫ s z₃)
    simp only [Category.assoc] at this ⊢
    refine this.trans ?_
    simp only [mid, Category.assoc]
  choose b j p hjp hpj using fun z : H =>
    IsIdempotentComplete.idempotents_split (G.obj (x z)) (mid (𝟙 z))
      (by rw [mid_comp, Category.id_comp])
  refine ⟨
    { obj := b
      map := fun {z z'} h => j z ≫ mid h ≫ p z'
      map_id := fun z => by rw [← hpj, Category.assoc, reassoc_of% (hjp z), hjp]
      map_comp := fun {z₁ z₂ z₃} h h' => by
        simp only [Category.assoc]
        rw [reassoc_of% (hpj z₂), reassoc_of% (mid_comp (𝟙 z₂) h'), 
          reassoc_of% mid_comp] },
    ⟨NatIso.ofComponents (fun z₀ =>
      { hom := j z₀.obj ≫ G.map (ObjectProperty.homMk (r z₀.obj) : x z₀.obj ⟶ z₀)
        inv := G.map (ObjectProperty.homMk (s z₀.obj) : z₀ ⟶ x z₀.obj) ≫ p z₀.obj
        hom_inv_id := ?_
        inv_hom_id := ?_ }) (fun {z₀ z₁} f => ?_)⟩, fun {z z'} h h' hh => ?_⟩
  · have e : G.map (ObjectProperty.homMk (r z₀.obj) : x z₀.obj ⟶ z₀) ≫
        G.map (ObjectProperty.homMk (s z₀.obj) : z₀ ⟶ x z₀.obj) = p z₀.obj ≫ j z₀.obj := by
      rw [hpj, comp_map]
      simp only [mid, Category.id_comp]
    change _ = 𝟙 (b z₀.obj)
    rw [Category.assoc, reassoc_of% e, hjp, Category.comp_id, hjp]
  · rw [Category.assoc, reassoc_of% (hpj z₀.obj)]
    simp only [mid, Category.id_comp]
    have h₁ := w z₀.obj z₀ z₀ (𝟙 _) (𝟙 _)
    have h₂ := w z₀.obj z₀ z₀ (s z₀.obj ≫ r z₀.obj) (𝟙 _)
    simp only [Category.id_comp, Category.comp_id, Category.assoc] at h₁ h₂
    rw [comp_map, comp_map]
    simp only [Category.assoc]
    exact (h₂.trans h₁).trans (G.map_id z₀)
  · change (j z₀.obj ≫ mid f.hom ≫ p z₁.obj) ≫ j z₁.obj ≫ _ = (j z₀.obj ≫ _) ≫ G.map f
    rw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% (hpj z₁.obj),
      reassoc_of% mid_comp]
    congr 1
    change G.map _ ≫ G.map _ = G.map _ ≫ G.map (ObjectProperty.homMk f.hom)
    rw [comp_map, comp_map]
    have := w z₁.obj (x z₀.obj) z₁ (r z₀.obj ≫ f.hom) (𝟙 _)
    simpa using this
  · change j z ≫ G.map _ ≫ p z' = j z ≫ G.map _ ≫ p z'
    rw [hh]

variable {H₁ : Type u'} [Category.{v'} H₁]

/-- An arrow of `H₁` between values of the section, seen in `H`. -/
abbrev face (S : H ⥤ H₁) (d : H₁ ⥤ H) (hd : S ⋙ d = 𝟭 H) {z z' : H}
    (η : S.obj z ⟶ S.obj z') : z ⟶ z' :=
  eqToHom (Functor.congr_obj hd z).symm ≫ d.map η ≫ eqToHom (Functor.congr_obj hd z')

/-- A face respects composition. -/
theorem face_comp (S : H ⥤ H₁) (d : H₁ ⥤ H) (hd : S ⋙ d = 𝟭 H) {z z' z'' : H}
    (η : S.obj z ⟶ S.obj z') (θ : S.obj z' ⟶ S.obj z'') :
    face S d hd (η ≫ θ) = face S d hd η ≫ face S d hd θ := by
  simp [face]

/-- The face of a section is the arrow. -/
theorem face_map (S : H ⥤ H₁) (d : H₁ ⥤ H) (hd : S ⋙ d = 𝟭 H) {z z' : H} (h : z ⟶ z') :
    face S d hd (S.map h) = h := by
  have := Functor.congr_hom hd h
  simp only [Functor.comp_map, Functor.id_map] at this
  simp [face, this]

variable (S : H ⥤ H₁) (d d' : H₁ ⥤ H) (hd : S ⋙ d = 𝟭 H) (hd' : S ⋙ d' = 𝟭 H)

/-- **Extension of a functor that does not see the 2-arrows.** -/
theorem exists_extension_modulo [IsIdempotentComplete C]
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    [S.EssSurj] (P : ObjectProperty H) (G : P.FullSubcategory ⥤ C)
    (hG : ∀ (a b : P.FullSubcategory) (η : S.obj a.obj ⟶ S.obj b.obj),
      G.map (ObjectProperty.homMk (face S d hd η)) =
        G.map (ObjectProperty.homMk (face S d' hd' η)))
    (hP : ∀ z : H, ∃ (x : P.FullSubcategory) (r : x.obj ⟶ z) (s : z ⟶ x.obj)
      (ξ : S.obj z ⟶ S.obj z), face S d hd ξ = s ≫ r ∧ face S d' hd' ξ = 𝟙 z) :
    ∃ F : H ⥤ C, P.ι ⋙ F = G ∧ d ⋙ F = d' ⋙ F := by
  have hP' : ∀ z : H, ∃ (x : P.FullSubcategory) (r : x.obj ⟶ z) (s : z ⟶ x.obj),
      ∀ (a b : P.FullSubcategory) (p : a.obj ⟶ z) (q : z ⟶ b.obj),
        G.map (ObjectProperty.homMk (p ≫ s ≫ r ≫ q)) = G.map (ObjectProperty.homMk (p ≫ q)) := by
    intro z
    obtain ⟨x, r, s, ξ, h, h'⟩ := hP z
    refine ⟨x, r, s, fun a b p q => ?_⟩
    have := hG a b (S.map p ≫ ξ ≫ S.map q)
    simp only [face_comp, face_map, h, h', Category.id_comp, Category.assoc] at this
    exact this
  obtain ⟨F, ⟨ε⟩, hF⟩ := exists_extension_of_seenRetracts P G hP'
  refine ⟨F, ?_, ?_⟩
  · choose h e using fun z => hC _ _ (ε.hom.app z) inferInstance
    refine CategoryTheory.Functor.ext h fun z z' f => ?_
    have n := ε.hom.naturality f
    rw [e z, e z'] at n
    rw [← reassoc_of% n]
    simp
  · have same : ∀ {z z' : H} (η : S.obj z ⟶ S.obj z'),
        F.map (face S d hd η) = F.map (face S d' hd' η) := fun {z z'} η =>
      hF _ _ fun a b p q => by
        have := hG a b (S.map p ≫ η ≫ S.map q)
        simp only [face_comp, face_map] at this
        exact this
    have hobj : ∀ w : H₁, F.obj (d.obj w) = F.obj (d'.obj w) := fun w => by
      have i := S.objObjPreimageIso w
      have e₁ := (hC _ _ (F.map (d.map i.hom)) inferInstance).1
      have e₂ := (hC _ _ (F.map (d'.map i.hom)) inferInstance).1
      rw [← e₁, ← e₂]
      exact congrArg F.obj ((Functor.congr_obj hd _).trans (Functor.congr_obj hd' _).symm)
    refine CategoryTheory.Functor.hext hobj fun w w' η => ?_
    have i := S.objObjPreimageIso w
    have i' := S.objObjPreimageIso w'
    obtain ⟨η₀, rfl⟩ : ∃ η₀, η = i.inv ≫ η₀ ≫ i'.hom :=
      ⟨i.hom ≫ η ≫ i'.inv, by simp⟩
    have conj : ∀ {a a' b b' : C} (u : a' ⟶ a) (f : a ⟶ b) (v : b ⟶ b'),
        IsIso u → IsIso v → HEq (u ≫ f ≫ v) f := fun u f v hu hv => by
      obtain ⟨rfl, rfl⟩ := hC _ _ u hu
      obtain ⟨rfl, rfl⟩ := hC _ _ v hv
      simp
    simp only [Functor.comp_map, Functor.map_comp]
    refine (conj _ _ _ inferInstance inferInstance).trans (HEq.trans ?_
      (conj _ _ _ inferInstance inferInstance).symm)
    refine HEq.trans (b := F.map (face S d hd η₀)) ?_ (HEq.trans (heq_of_eq (same η₀)) ?_)
    · simp only [face, Functor.map_comp, eqToHom_map]
      exact ((conj_eqToHom_iff_heq' _ _ _ _).1 rfl).symm
    · simp only [face, Functor.map_comp, eqToHom_map]
      exact (conj_eqToHom_iff_heq' _ _ _ _).1 rfl

end FurtherTheory.Condensation
