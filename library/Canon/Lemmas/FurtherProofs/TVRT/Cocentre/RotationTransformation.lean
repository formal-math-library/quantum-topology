/-
Isomorphisms and transformations of balanced functors in terms of rotations.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Cocentre.BalancedRotation

/-!
# Transformations of rotations

Let `D` be a functor of two variables on a monoidal category `C` with a balancing over
`C × Cᴹᵒᵖ`, and let `G` and `G'` be functors on its target. A transformation
`G (D (𝟙, c)) ⟶ G' (D (𝟙, c))` that commutes with the rotations extends to the objects `D (m, n)`,
and commutes with the balancing.

* `FurtherProofs.TVRT.rotation_iso`: isomorphisms of balanced functors commute with rotations.
* `FurtherProofs.TVRT.exists_iso_of_postcomp_iso`: factorisations through a balanced functor.
* `FurtherProofs.TVRT.spread`, `FurtherProofs.TVRT.spread_turn`: the extended transformation.
-/

namespace FurtherProofs.TVRT

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe v u v' u'

attribute [local instance] twoSidedLeftAction turnedRightAction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type u'} [Category.{v'} L]
  {D D' : BalancedData (C × Cᴹᵒᵖ) C C L}

/-- An isomorphism of balanced functors of two variables commutes with their balancings. -/
@[reassoc]
theorem slide_iso (e : D.Iso D') {a b m n c d : C} (s : a ⟶ (d ⊗ m) ⊗ c)
    (t : (c ⊗ n) ⊗ d ⟶ b) :
    slide D s t ≫ (e.iso m b).hom = (e.iso a n).hom ≫ slide D' s t := by
  have h : (turn D m c d n).hom ≫ (e.iso m ((c ⊗ n) ⊗ d)).hom =
      (e.iso ((d ⊗ m) ⊗ c) n).hom ≫ (turn D' m c d n).hom := e.comm m (c, mop d) n
  simp only [slide, Category.assoc]
  rw [e.naturality_right, reassoc_of% h, ← reassoc_of% (e.naturality_left s n)]

/-- An isomorphism of balanced functors of two variables commutes with their rotations. -/
theorem rotation_iso (e : D.Iso D') (u y : C) :
    ((rotation D).iso u y).hom ≫ (e.iso (𝟙_ C) (y ⊗ u)).hom =
      (e.iso (𝟙_ C) (u ⊗ y)).hom ≫ ((rotation D').iso u y).hom := by
  have h₁ : (headIso D u y).hom ≫ (e.iso (𝟙_ C) (u ⊗ y)).hom =
      (e.iso u y).hom ≫ (headIso D' u y).hom := slide_iso e _ _
  have h₂ : (tailIso D u y).hom ≫ (e.iso (𝟙_ C) (y ⊗ u)).hom =
      (e.iso u y).hom ≫ (tailIso D' u y).hom := slide_iso e _ _
  simp only [rotation, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [h₂, Iso.inv_comp_eq, reassoc_of% h₁, Iso.hom_inv_id_assoc]

/-- The rotation of a balanced functor followed by a functor. -/
theorem rotation_postcomp_hom (D : BalancedData (C × Cᴹᵒᵖ) C C L) {L' : Type u'} [Category.{v'} L']
    (G : L ⥤ L') (u y : C) :
    ((rotation (D.postcomp G)).iso u y).hom = G.map ((rotation D).iso u y).hom := by
  have h₁ : headIso (D.postcomp G) u y = G.mapIso (headIso D u y) := by
    ext
    change G.map _ ≫ G.map _ ≫ G.map _ = G.map (_ ≫ _ ≫ _)
    rw [G.map_comp, G.map_comp]
    rfl
  have h₂ : tailIso (D.postcomp G) u y = G.mapIso (tailIso D u y) := by
    ext
    change G.map _ ≫ G.map _ ≫ G.map _ = G.map (_ ≫ _ ≫ _)
    rw [G.map_comp, G.map_comp]
    rfl
  simp only [rotation, Iso.trans_hom, Iso.symm_hom, h₁, h₂, G.map_comp]
  rfl

/-- The factorisation of a rotation through the one of a balanced functor. -/
theorem exists_iso_of_postcomp_iso {D : BalancedData (C × Cᴹᵒᵖ) C C L} {L' : Type u'}
    [Category.{v'} L'] {G : L ⥤ L'} {D' : BalancedData (C × Cᴹᵒᵖ) C C L'} {H : C ⥤ L'}
    {r : Rotation H} (e₁ : (D.postcomp G).Iso D') (e₂ : D'.Iso r.balancedData) :
    ∃ e : D.functor.obj (𝟙_ C) ⋙ G ≅ H, ∀ u y : C,
      G.map ((rotation D).iso u y).hom ≫ e.hom.app (y ⊗ u) =
        e.hom.app (u ⊗ y) ≫ (r.iso u y).hom := by
  let A : ∀ c : C, G.obj ((D.functor.obj (𝟙_ C)).obj c) ≅ (D'.functor.obj (𝟙_ C)).obj c :=
    fun c => e₁.iso (𝟙_ C) c
  let B : ∀ c : C, (D'.functor.obj (𝟙_ C)).obj c ≅ H.obj (𝟙_ C ⊗ c) := fun c => e₂.iso (𝟙_ C) c
  have hA : ∀ {c c' : C} (f : c ⟶ c'), G.map ((D.functor.obj (𝟙_ C)).map f) ≫ (A c').hom =
      (A c).hom ≫ (D'.functor.obj (𝟙_ C)).map f := fun f => e₁.naturality_right (𝟙_ C) f
  have hB : ∀ {c c' : C} (f : c ⟶ c'), (D'.functor.obj (𝟙_ C)).map f ≫ (B c').hom =
      (B c).hom ≫ H.map (𝟙_ C ◁ f) := fun f => e₂.naturality_right (𝟙_ C) f
  refine ⟨NatIso.ofComponents (fun c => A c ≪≫ B c ≪≫ H.mapIso (λ_ c)) fun {c c'} f => ?_,
    fun u y => ?_⟩
  · simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% hA, reassoc_of% hB, ← H.map_comp, leftUnitor_naturality, H.map_comp]
  · have h₁ : G.map ((rotation D).iso u y).hom ≫ (A (y ⊗ u)).hom =
        (A (u ⊗ y)).hom ≫ ((rotation D').iso u y).hom := by
      rw [← rotation_postcomp_hom]
      exact rotation_iso e₁ u y
    have h₂ : ((rotation D').iso u y).hom ≫ (B (y ⊗ u)).hom ≫ H.map (λ_ (y ⊗ u)).hom =
        (B (u ⊗ y)).hom ≫ H.map (λ_ (u ⊗ y)).hom ≫ (r.iso u y).hom := by
      rw [← r.balancedData_rotation]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ H.map (λ_ (y ⊗ u)).hom)
        (rotation_iso e₂ u y)).trans (Category.assoc _ _ _))
    simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% h₁, h₂]

/-- The isomorphism `D (𝟙, n) ≅ D (𝟙, 𝟙 ⊗ n)` is the unitor. -/
theorem headIso_unit (D : BalancedData (C × Cᴹᵒᵖ) C C L) (n : C) :
    (headIso D (𝟙_ C) n).hom = (D.functor.obj (𝟙_ C)).map (λ_ n).inv := by
  have h : (turn D (𝟙_ C) (𝟙_ C) (𝟙_ C) n).hom ≫
      (D.functor.obj (𝟙_ C)).map ((ρ_ (𝟙_ C ⊗ n)).hom ≫ (λ_ n).hom) =
        (D.functor.map ((ρ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom)).app n := D.triangle (𝟙_ C) n
  have e : (ρ_ (𝟙_ C ⊗ n)).hom = ((ρ_ (𝟙_ C ⊗ n)).hom ≫ (λ_ n).hom) ≫ (λ_ n).inv := by simp
  have e' : ((λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C ⊗ 𝟙_ C)).hom ≫
      (λ_ (𝟙_ C)).hom = 𝟙 _ := by monoidal
  rw [headIso_hom, slide, e, Functor.map_comp _ _ (λ_ n).inv, reassoc_of% h,
    ← NatTrans.comp_app_assoc, ← D.functor.map_comp, e', D.functor.map_id, NatTrans.id_app,
    Category.id_comp]

section Transformation

variable (D : BalancedData (C × Cᴹᵒᵖ) C C L) {L' : Type u'} [Category.{v'} L'] {G G' : L ⥤ L'}
  (t : D.functor.obj (𝟙_ C) ⋙ G ⟶ D.functor.obj (𝟙_ C) ⋙ G')

/-- The morphism `G (D (m, n)) ⟶ G' (D (m, n))` given by a transformation at `m ⊗ n`. -/
def spread (m n : C) : G.obj ((D.functor.obj m).obj n) ⟶ G'.obj ((D.functor.obj m).obj n) :=
  G.map (headIso D m n).hom ≫ t.app (m ⊗ n) ≫ G'.map (headIso D m n).inv

/-- The transformation is recovered from the morphisms that it gives. -/
theorem spread_unit (n : C) : spread D t (𝟙_ C) n = t.app n := by
  have h : G.map (headIso D (𝟙_ C) n).hom ≫ t.app (𝟙_ C ⊗ n) =
      t.app n ≫ G'.map (headIso D (𝟙_ C) n).hom := by
    rw [headIso_unit]
    exact t.naturality (λ_ n).inv
  rw [spread, reassoc_of% h, ← G'.map_comp, Iso.hom_inv_id, G'.map_id]
  exact Category.comp_id _

/-- The morphisms given by a transformation are natural. -/
theorem spread_natural {m m' n n' : C} (f : m ⟶ m') (g : n ⟶ n') :
    G.map ((D.functor.map f).app n ≫ (D.functor.obj m').map g) ≫ spread D t m' n' =
      spread D t m n ≫ G'.map ((D.functor.map f).app n ≫ (D.functor.obj m').map g) := by
  have h := headIso_natural D f g
  rw [← Category.assoc] at h
  have h' : (headIso D m n).inv ≫ (D.functor.map f).app n ≫ (D.functor.obj m').map g =
      (D.functor.obj (𝟙_ C)).map (f ⊗ₘ g) ≫ (headIso D m' n').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]
  have ht : G.map ((D.functor.obj (𝟙_ C)).map (f ⊗ₘ g)) ≫ t.app (m' ⊗ n') =
      t.app (m ⊗ n) ≫ G'.map ((D.functor.obj (𝟙_ C)).map (f ⊗ₘ g)) := t.naturality (f ⊗ₘ g)
  rw [spread, spread, ← G.map_comp_assoc, h, G.map_comp_assoc, reassoc_of% ht, ← G'.map_comp,
    ← h', Category.assoc, Category.assoc, ← G'.map_comp]

/-- The morphisms given by a transformation are natural in the first variable. -/
theorem spread_natural_left {m m' : C} (f : m ⟶ m') (n : C) :
    G.map ((D.functor.map f).app n) ≫ spread D t m' n =
      spread D t m n ≫ G'.map ((D.functor.map f).app n) := by
  have h := spread_natural D t f (𝟙 n)
  rwa [CategoryTheory.Functor.map_id, Category.comp_id] at h

/-- The morphisms given by a transformation are natural in the second variable. -/
theorem spread_natural_right (m : C) {n n' : C} (g : n ⟶ n') :
    G.map ((D.functor.obj m).map g) ≫ spread D t m n' =
      spread D t m n ≫ G'.map ((D.functor.obj m).map g) := by
  have h := spread_natural D t (𝟙 m) g
  rwa [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h

/-- The morphisms given by a transformation that commutes with the rotation commute with the
balancing. -/
theorem spread_turn (ht : ∀ u y : C, G.map ((rotation D).iso u y).hom ≫ t.app (y ⊗ u) =
      t.app (u ⊗ y) ≫ G'.map ((rotation D).iso u y).hom) (m c d n : C) :
    G.map (turn D m c d n).hom ≫ spread D t m ((c ⊗ n) ⊗ d) =
      spread D t ((d ⊗ m) ⊗ c) n ≫ G'.map (turn D m c d n).hom := by
  have h := turn_headIso D m c d n
  have h' : (headIso D ((d ⊗ m) ⊗ c) n).inv ≫ (turn D m c d n).hom =
      ((rotation D).balancing m c d n).hom ≫ (headIso D m ((c ⊗ n) ⊗ d)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]
  have hn : ∀ {a b : C} (f : a ⟶ b), G.map ((D.functor.obj (𝟙_ C)).map f) ≫ t.app b =
      t.app a ≫ G'.map ((D.functor.obj (𝟙_ C)).map f) := fun f => t.naturality f
  have hb : G.map ((rotation D).balancing m c d n).hom ≫ t.app (m ⊗ ((c ⊗ n) ⊗ d)) =
      t.app (((d ⊗ m) ⊗ c) ⊗ n) ≫ G'.map ((rotation D).balancing m c d n).hom := by
    rw [Rotation.balancing_hom]
    simp only [G.map_comp ((D.functor.obj (𝟙_ C)).map _), G.map_comp ((rotation D).iso _ _).hom,
      G'.map_comp ((D.functor.obj (𝟙_ C)).map _), G'.map_comp ((rotation D).iso _ _).hom,
      Category.assoc]
    rw [hn, reassoc_of% ht, reassoc_of% hn]
  rw [spread, spread, ← G.map_comp_assoc, h, G.map_comp_assoc, reassoc_of% hb, ← G'.map_comp,
    ← h', Category.assoc, Category.assoc, ← G'.map_comp]

end Transformation

end FurtherProofs.TVRT
