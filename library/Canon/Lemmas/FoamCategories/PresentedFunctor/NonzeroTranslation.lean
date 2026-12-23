/-
Pseudofunctors from translations of the words that do not end at a zero object.
-/
import Canon.Bicategory.Presented
import Canon.Lemmas.FurtherTheory.FoamCategories.AbsorbingObject
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Translations outside a zero object

Let the object `z` of a presented 2-category absorb every letter. A translation outside `z` sends
the letters and diagrams of this 2-category to those of a second one, but keeps objects, words and
relations only where no word ends at `z`. If `z` goes to a zero object, this is a pseudofunctor:
the 1-morphisms to `z` go to any 1-morphisms to its image, as all of these are zero.

* `FoamCat.NonzeroTranslation`: the data.
* `FoamCat.NonzeroTranslation.toPseudofunctor`: the pseudofunctor.
-/

universe u₁ u₂ u₃ v₁ v₂ v₃ w

noncomputable section

open CategoryTheory Bicategory PresentedBicategory

namespace FoamCat

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {X' : Type v₁} {L' : Type v₂} {G' : Type v₃}
  {k : Type w} [CommRing k]

/-- A translation of the letters and diagrams of a presented 2-category to those of another one that
keeps the objects, words and relations outside the object `z`. -/
structure NonzeroTranslation (act : L → X → X) (reg : G → X) (dom cod : G → List L)
    (R : X → List L → List L → Set (PreCell k L G)) (act' : L' → X' → X') (reg' : G' → X')
    (dom' cod' : G' → List L') (R' : X' → List L' → List L' → Set (PreCell k L' G')) (z : X)
    (obj : X → X') where
  /-- The translation of letters. -/
  letter : L → L'
  /-- The translation of diagrams. -/
  diag : PreCell k L G →ₐ[k] PreCell k L' G'
  /-- Words to the image of `z`. -/
  toZero : X → List L'
  /-- The object `z` absorbs every letter. -/
  act_zero : ∀ l, act l z = z
  /-- The image of `z` absorbs every letter. -/
  act_obj_zero : ∀ l, act' l (obj z) = obj z
  /-- The empty diagram over the image of `z` is a relation. -/
  one_mem : 1 ∈ R' (obj z) [] []
  /-- The ends of the words to the image of `z`. -/
  wordAct_toZero : ∀ a, wordAct act' (toZero a) (obj a) = obj z
  /-- A word that does not end at `z` goes to the image of its end. -/
  wordAct_map : ∀ {u a}, wordAct act u a ≠ z →
    wordAct act' (u.map letter) (obj a) = obj (wordAct act u a)
  /-- Words beside a diagram go to their images beside its image. -/
  diag_whisk : ∀ u v m, diag (whisk k u v m) = whisk k (u.map letter) (v.map letter) (diag m)
  /-- Diagrams go to diagrams between the images of their words. -/
  diag_mem : ∀ {a u v m}, wordAct act u a ≠ z → m ∈ cells k act reg dom cod a u v →
    diag m ∈ cells k act' reg' dom' cod' (obj a) (u.map letter) (v.map letter)
  /-- Relations go to relations. -/
  diag_ideal : ∀ {a u v m}, wordAct act u a ≠ z → m ∈ ideal k act reg dom cod R a u v →
    diag m ∈ ideal k act' reg' dom' cod' R' (obj a) (u.map letter) (v.map letter)

namespace NonzeroTranslation

variable {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {act' : L' → X' → X'} {reg' : G' → X'}
  {dom' cod' : G' → List L'} {R' : X' → List L' → List L' → Set (PreCell k L' G')} {z : X}
  {obj : X → X'} (T : NonzeroTranslation act reg dom cod R act' reg' dom' cod' R' z obj)
  {a b c d : PresentedBicategory k act reg dom cod R}

open scoped Classical in
/-- The image of a word from `a` to `b`. -/
def word (a b : X) (u : List L) : List L' := if b = z then T.toZero a else u.map T.letter

open scoped Classical in
/-- The empty diagram, or zero for 1-morphisms to the zero object. -/
def unit (_ : NonzeroTranslation act reg dom cod R act' reg' dom' cod' R' z obj) (b : X) :
    PreCell k L' G' := if b = z then 0 else 1

/-- The image of a 1-morphism. -/
def map (f : a ⟶ b) :
    (PresentedBicategory.mk (obj a.as) : PresentedBicategory k act' reg' dom' cod' R') ⟶
      PresentedBicategory.mk (obj b.as) :=
  homMk (T.word a.as b.as f.1) (by
    rw [word]
    split_ifs with h
    · rw [T.wordAct_toZero, as_mk, h]
    · rw [T.wordAct_map (f.2.trans_ne h), f.2])

include T in
/-- All 2-morphisms to the image of the zero object are equal. -/
theorem subsingleton_hom (hb : b.as = z)
    {f g : (PresentedBicategory.mk (obj a.as) : PresentedBicategory k act' reg' dom' cod' R') ⟶
      PresentedBicategory.mk (obj b.as)} : Subsingleton (f ⟶ g) :=
  ⟨(FurtherTheory.isZero_of_absorbing (hb ▸ T.act_obj_zero) (hb ▸ T.one_mem)
    (.inr rfl) f).eq_of_src⟩

/-- The image of a combination of diagrams is one between the images of the words. -/
theorem unit_mul_mem {f g : a ⟶ b} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
    T.unit b.as * T.diag m ∈ cells k act' reg' dom' cod' (obj a.as) (T.map f).1 (T.map g).1 := by
  change _ ∈ cells k act' reg' dom' cod' (obj a.as) (T.word _ _ _) (T.word _ _ _)
  unfold unit word
  split_ifs with h
  · rw [zero_mul]
    exact zero_mem _
  · rw [one_mul]
    exact T.diag_mem (f.2.trans_ne h) hm

/-- The linear map on 2-morphisms. -/
def map₂ {f g : a ⟶ b} : (f ⟶ g) →ₗ[k] (T.map f ⟶ T.map g) :=
  Submodule.mapQ _ _
    (((LinearMap.mulLeft k (T.unit b.as)).comp T.diag.toLinearMap).restrict
      fun _ h => T.unit_mul_mem h) fun m h => by
    change T.unit b.as * T.diag m.1 ∈
      ideal k act' reg' dom' cod' R' (obj a.as) (T.word _ _ _) (T.word _ _ _)
    unfold unit word
    split_ifs with hb
    · rw [zero_mul]
      exact zero_mem _
    · rw [one_mul]
      exact T.diag_ideal (f.2.trans_ne hb) h

/-- The image of the class of a diagram. -/
theorem map₂_cell {f g : a ⟶ b} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a.as f.1 g.1) :
    T.map₂ (cell f g m hm) =
      cell (T.map f) (T.map g) (T.unit b.as * T.diag m) (T.unit_mul_mem hm) :=
  rfl

/-- Away from the zero object the factor is one. -/
theorem unit_of_ne (hb : b.as ≠ z) : T.unit b.as = 1 := if_neg hb

/-- The word of the image of a 1-morphism away from the zero object. -/
theorem map_val (hb : b.as ≠ z) (f : a ⟶ b) : (T.map f).1 = f.1.map T.letter := if_neg hb

/-- An absorbing object absorbs words. -/
theorem wordAct_of_absorbing (hz : ∀ l, act l z = z) : ∀ w : List L, wordAct act w z = z
  | [] => rfl
  | l :: w => (congrArg (act l) (wordAct_of_absorbing hz w)).trans (hz l)

include T in
/-- A 1-morphism from the zero object ends there. -/
theorem ne_of_hom (f : a ⟶ b) (hb : b.as ≠ z) : a.as ≠ z := by
  exact fun h => hb (f.2.symm.trans ((congrArg _ h).trans (wordAct_of_absorbing T.act_zero f.1)))

/-- The factor is a diagram between 1-morphisms that are equal away from the zero object. -/
theorem unit_mem {x : X'} {u v : List L'} {b : X} (h : b ≠ z → u = v) :
    T.unit b ∈ cells k act' reg' dom' cod' x u v := by
  unfold unit
  split_ifs with hb
  · exact zero_mem _
  · exact one_mem_cells_of_eq _ (h hb)

/-- The factor as an isomorphism. -/
def unitIso {f g : (PresentedBicategory.mk (obj a.as) :
    PresentedBicategory k act' reg' dom' cod' R') ⟶ PresentedBicategory.mk (obj b.as)}
    (h : b.as ≠ z → f.1 = g.1) : f ≅ g where
  hom := cell f g (T.unit b.as) (T.unit_mem h)
  inv := cell g f (T.unit b.as) (T.unit_mem fun hb => (h hb).symm)
  hom_inv_id := by
    by_cases hb : b.as = z
    · exact (T.subsingleton_hom hb).elim _ _
    · exact cell_congr ((congrArg (fun x => x * x) (T.unit_of_ne hb)).trans (one_mul 1))
  inv_hom_id := by
    by_cases hb : b.as = z
    · exact (T.subsingleton_hom hb).elim _ _
    · exact cell_congr ((congrArg (fun x => x * x) (T.unit_of_ne hb)).trans (one_mul 1))

/-- The image of a composite away from the zero object. -/
theorem map_comp_val (hc : c.as ≠ z) (f : a ⟶ b) (g : b ⟶ c) :
    (T.map (f ≫ g)).1 = (T.map f ≫ T.map g).1 := by
  rw [T.map_val hc, comp_val, comp_val, T.map_val hc, T.map_val (T.ne_of_hom g hc),
    List.map_append]

/-- **The pseudofunctor** of a translation. -/
def toPseudofunctor : Pseudofunctor (PresentedBicategory k act reg dom cod R)
    (InducedBicategory (PresentedBicategory k act' reg' dom' cod' R')
      fun x : X => PresentedBicategory.mk (obj x)) where
  obj a := a.as
  map f := InducedBicategory.mkHom (T.map f)
  map₂ η := InducedBicategory.mkHom₂ (T.map₂ η)
  map₂_id {a b} f := by
    refine InducedBicategory.hom₂_ext ?_
    by_cases hb : b.as = z
    · exact (T.subsingleton_hom hb).elim _ _
    · refine cell_congr (?_ : T.unit b.as * T.diag 1 = 1)
      rw [T.unit_of_ne hb, one_mul, map_one]
  map₂_comp {a b f g h} η θ := by
    refine InducedBicategory.hom₂_ext ?_
    by_cases hb : b.as = z
    · exact (T.subsingleton_hom hb).elim _ _
    · obtain ⟨m, hm, rfl⟩ := exists_cell η
      obtain ⟨n, hn, rfl⟩ := exists_cell θ
      refine cell_congr (?_ : T.unit b.as * T.diag (m * n) =
        (T.unit b.as * T.diag m) * (T.unit b.as * T.diag n))
      rw [T.unit_of_ne hb, one_mul, one_mul, one_mul, map_mul]
  mapId a := InducedBicategory.isoMk (T.unitIso fun ha => T.map_val ha (𝟙 a))
  mapComp f g := InducedBicategory.isoMk (T.unitIso fun hc => T.map_comp_val hc f g)
  map₂_whisker_left {a b c} f {g h} η := by
    refine InducedBicategory.hom₂_ext ?_
    by_cases hc : c.as = z
    · exact (T.subsingleton_hom hc).elim _ _
    · obtain ⟨m, hm, rfl⟩ := exists_cell η
      refine cell_congr (?_ : T.unit c.as * T.diag (whisk k [] f.1 m) =
        T.unit c.as * (whisk k [] (T.map f).1 (T.unit c.as * T.diag m) * T.unit c.as))
      rw [T.unit_of_ne hc, T.map_val (T.ne_of_hom g hc), T.diag_whisk]
      simp
  map₂_whisker_right {a b c} {f g} η h := by
    refine InducedBicategory.hom₂_ext ?_
    by_cases hc : c.as = z
    · exact (T.subsingleton_hom hc).elim _ _
    · obtain ⟨m, hm, rfl⟩ := exists_cell η
      refine cell_congr (?_ : T.unit c.as * T.diag (whisk k h.1 [] m) =
        T.unit c.as * (whisk k (T.map h).1 [] (T.unit b.as * T.diag m) * T.unit c.as))
      rw [T.unit_of_ne hc, T.map_val hc, T.unit_of_ne (T.ne_of_hom h hc), T.diag_whisk]
      simp
  map₂_associator {a b c d} f g h := by
    refine InducedBicategory.hom₂_ext ?_
    by_cases hd : d.as = z
    · exact (T.subsingleton_hom hd).elim _ _
    · change T.map₂ (α_ f g h).hom = _ ≫ _ ≫ (α_ (T.map f) (T.map g) (T.map h)).hom ≫ _ ≫ _
      rw [associator_hom_eq_cell, associator_hom_eq_cell]
      refine cell_congr (?_ : T.unit d.as * T.diag 1 = T.unit d.as *
        (whisk k (T.map h).1 [] (T.unit c.as) * (1 * (whisk k [] (T.map f).1 (T.unit d.as) *
          T.unit d.as))))
      simp [T.unit_of_ne hd, T.unit_of_ne (T.ne_of_hom h hd)]
  map₂_left_unitor {a b} f := by
    refine InducedBicategory.hom₂_ext ?_
    by_cases hb : b.as = z
    · exact (T.subsingleton_hom hb).elim _ _
    · change T.map₂ (λ_ f).hom = _ ≫ _ ≫ (λ_ (T.map f)).hom
      rw [leftUnitor_hom_eq_cell, leftUnitor_hom_eq_cell]
      refine cell_congr (?_ : T.unit b.as * T.diag 1 =
        T.unit b.as * (whisk k (T.map f).1 [] (T.unit a.as) * 1))
      simp [T.unit_of_ne hb, T.unit_of_ne (T.ne_of_hom f hb)]
  map₂_right_unitor {a b} f := by
    refine InducedBicategory.hom₂_ext ?_
    by_cases hb : b.as = z
    · exact (T.subsingleton_hom hb).elim _ _
    · change T.map₂ (ρ_ f).hom = _ ≫ _ ≫ (ρ_ (T.map f)).hom
      rw [rightUnitor_hom_eq_cell, rightUnitor_hom_eq_cell]
      refine cell_congr (?_ : T.unit b.as * T.diag 1 =
        T.unit b.as * (whisk k [] (T.map f).1 (T.unit b.as) * 1))
      simp [T.unit_of_ne hb]

end NonzeroTranslation

end FoamCat
