import Canon.Lemmas.HigherFusion.Ribbon.AlongPush
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.TruncationRigid
import Canon.Lemmas.HigherFusion.Ribbon.StackAssociator

/-!
# The braided structure induced on a truncation is unique

Let a triple Segal space be connected in the two delooping directions.  Any functor from its
truncation, with the braided structure of comparisons with the two products, to a braided
category that has such comparisons along it is braided monoidal.  In particular two braided
structures with comparisons are equivalent by a monoidal structure on the identity functor.

The comparisons of the first product give the tensorator, as every pair of objects is a pair of
edges of a triangle.  The interchange at squares with two units then shows that the second
product gives the same tensorator and that it respects the braidings.

## Main results

* `HigherFusion.map_braiding_of_interchange`: the Eckmann–Hilton argument for a monoidal functor.
* `HigherFusion.AlongComparisons.nonempty_braided`: functors with comparisons are braided.
* `HigherFusion.BraidedTruncationComparisons.exists_braided_id`: uniqueness.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

section EckmannHilton

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The exchange fixes a square with units in the corners of the second diagonal. -/
theorem tensorμ_units_middle (a d : C) :
    tensorμ a (𝟙_ C) (𝟙_ C) d ≫ ((ρ_ a).hom ⊗ₘ (λ_ d).hom) =
      (ρ_ a).hom ⊗ₘ (λ_ d).hom := by
  rw [tensorμ, braiding_tensorUnit_left]
  monoidal

/-- The exchange at a square with units in the other two corners is the braiding. -/
theorem tensorμ_units_outer (b c : C) :
    tensorμ (𝟙_ C) b c (𝟙_ C) ≫ ((λ_ c).hom ⊗ₘ (ρ_ b).hom) =
      ((λ_ b).hom ⊗ₘ (ρ_ c).hom) ≫ (β_ b c).hom := by
  simp only [tensorμ, tensorHom_def, Category.assoc]
  monoidal

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]

/-- **Eckmann–Hilton**: if a second tensorator of a monoidal functor has the unit laws and the
interchange with the first, the functor respects the braidings. -/
theorem map_braiding_of_interchange (G : D ⥤ C) [G.Monoidal]
    (ν : ∀ a b, G.obj a ⊗ G.obj b ⟶ G.obj (a ⊗ b))
    (hn : ∀ {a a' b b' : D} (f : a ⟶ a') (g : b ⟶ b'),
      (G.map f ⊗ₘ G.map g) ≫ ν a' b' = ν a b ≫ G.map (f ⊗ₘ g))
    (hl : ∀ x, (λ_ (G.obj x)).hom = ε G ▷ G.obj x ≫ ν (𝟙_ D) x ≫ G.map (λ_ x).hom)
    (hr : ∀ x, (ρ_ (G.obj x)).hom = G.obj x ◁ ε G ≫ ν x (𝟙_ D) ≫ G.map (ρ_ x).hom)
    (hi : ∀ a b c d, (μ G a b ⊗ₘ μ G c d) ≫ ν (a ⊗ b) (c ⊗ d) ≫ G.map (tensorμ a b c d) =
      tensorμ (G.obj a) (G.obj b) (G.obj c) (G.obj d) ≫ (ν a c ⊗ₘ ν b d) ≫ μ G (a ⊗ c) (b ⊗ d))
    (X Y : D) : μ G X Y ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X := by
  -- the two sides of the interchange with units, contracted by the unit laws
  have same : ∀ a d, ν a d = μ G a d := by
    intro a d
    have h := congrArg (fun z => ((G.obj a ◁ ε G) ⊗ₘ (ε G ▷ G.obj d)) ≫ z ≫
      G.map ((ρ_ a).hom ⊗ₘ (λ_ d).hom)) (hi a (𝟙_ D) (𝟙_ D) d)
    simp only [Category.assoc, ← G.map_comp, tensorμ_units_middle] at h
    rw [← hn (ρ_ a).hom (λ_ d).hom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, ← right_unitality,
      ← left_unitality] at h
    have e := tensorμ_natural (𝟙 (G.obj a)) (ε G) (ε G) (𝟙 (G.obj d))
    simp only [id_tensorHom, tensorHom_id] at e
    rw [reassoc_of% e, ← μ_natural, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, ← hr, ← hl,
      reassoc_of% tensorμ_units_middle, cancel_epi] at h
    exact h
  have h := congrArg (fun z => ((ε G ▷ G.obj X) ⊗ₘ (G.obj Y ◁ ε G)) ≫ z ≫
    G.map ((λ_ Y).hom ⊗ₘ (ρ_ X).hom)) (hi (𝟙_ D) X Y (𝟙_ D))
  simp only [Category.assoc, ← G.map_comp, tensorμ_units_outer] at h
  rw [G.map_comp, ← reassoc_of% (hn (λ_ X).hom (ρ_ Y).hom), tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, ← left_unitality,
    ← right_unitality, same] at h
  have e := tensorμ_natural (ε G) (𝟙 (G.obj X)) (𝟙 (G.obj Y)) (ε G)
  simp only [id_tensorHom, tensorHom_id] at e
  rw [reassoc_of% e, ← μ_natural, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, ← hl, ← hr,
    reassoc_of% tensorμ_units_outer, cancel_epi] at h
  exact h

end EckmannHilton

section Images

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] (G : D ⥤ C) {m : ∀ x y, G.obj x ⊗ G.obj y ≅ G.obj (x ⊗ y)}
  (hn : ∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y'),
    (G.map f ⊗ₘ G.map g) ≫ (m x' y').hom = (m x y).hom ≫ G.map (f ⊗ₘ g))

include hn

/-- A left unit law and its image give left unitality of a tensorator. -/
theorem left_unitality_of_images {d w : D} {η : 𝟙_ D ⟶ d} {t : d ⊗ w ⟶ w} {η' : 𝟙_ C ⟶ G.obj d}
    {t' : G.obj d ⊗ G.obj w ⟶ G.obj w} {e : 𝟙_ C ⟶ G.obj (𝟙_ D)} (he : e ≫ G.map η = η')
    (ht : (m d w).hom ≫ G.map t = t') (h : (λ_ w).hom = (η ⊗ₘ 𝟙 w) ≫ t)
    (h' : (λ_ (G.obj w)).hom = (η' ⊗ₘ 𝟙 (G.obj w)) ≫ t') :
    (λ_ (G.obj w)).hom = e ▷ G.obj w ≫ (m _ w).hom ≫ G.map (λ_ w).hom := by
  subst he ht
  rw [h', h, G.map_comp, ← reassoc_of% (hn η (𝟙 w)), G.map_id, tensorHom_id, tensorHom_id,
    ← comp_whiskerRight_assoc]

/-- A right unit law and its image give right unitality of a tensorator. -/
theorem right_unitality_of_images {d w : D} {η : 𝟙_ D ⟶ d} {t : w ⊗ d ⟶ w} {η' : 𝟙_ C ⟶ G.obj d}
    {t' : G.obj w ⊗ G.obj d ⟶ G.obj w} {e : 𝟙_ C ⟶ G.obj (𝟙_ D)} (he : e ≫ G.map η = η')
    (ht : (m w d).hom ≫ G.map t = t') (h : (ρ_ w).hom = (𝟙 w ⊗ₘ η) ≫ t)
    (h' : (ρ_ (G.obj w)).hom = (𝟙 (G.obj w) ⊗ₘ η') ≫ t') :
    (ρ_ (G.obj w)).hom = G.obj w ◁ e ≫ (m w _).hom ≫ G.map (ρ_ w).hom := by
  subst he ht
  rw [h', h, G.map_comp, ← reassoc_of% (hn (𝟙 w) η), G.map_id, id_tensorHom, id_tensorHom,
    ← whiskerLeft_comp_assoc]

/-- An associativity and its image give associativity of a tensorator. -/
theorem associativity_of_images {a b c ab bc x : D} (u : b ⊗ c ≅ bc) (z : a ⊗ bc ≅ x)
    (v : a ⊗ b ≅ ab) (y : ab ⊗ c ≅ x) {u' : G.obj b ⊗ G.obj c ⟶ G.obj bc}
    {z' : G.obj a ⊗ G.obj bc ⟶ G.obj x} {v' : G.obj a ⊗ G.obj b ⟶ G.obj ab}
    {y' : G.obj ab ⊗ G.obj c ⟶ G.obj x} (hu : (m b c).hom ≫ G.map u.hom = u')
    (hz : (m a bc).hom ≫ G.map z.hom = z') (hv : (m a b).hom ≫ G.map v.hom = v')
    (hy : (m ab c).hom ≫ G.map y.hom = y')
    (h : (α_ a b c).hom ≫ (a ◁ u.hom) ≫ z.hom = (v.hom ▷ c) ≫ y.hom)
    (h' : (α_ (G.obj a) (G.obj b) (G.obj c)).hom ≫ (G.obj a ◁ u') ≫ z' = (v' ▷ G.obj c) ≫ y') :
    (m a b).hom ▷ G.obj c ≫ (m (a ⊗ b) c).hom ≫ G.map (α_ a b c).hom =
      (α_ (G.obj a) (G.obj b) (G.obj c)).hom ≫ G.obj a ◁ (m b c).hom ≫ (m a (b ⊗ c)).hom := by
  subst hu hz hv hy
  rw [← cancel_mono (G.map (a ◁ u.hom ≫ z.hom))]
  simp only [Category.assoc]
  conv_rhs => rw [G.map_comp, ← id_tensorHom a, ← reassoc_of% (hn (𝟙 a) u.hom), G.map_id,
    id_tensorHom, ← whiskerLeft_comp_assoc, h']
  rw [← G.map_comp, h, G.map_comp, ← tensorHom_id v.hom, ← reassoc_of% (hn v.hom (𝟙 c)),
    G.map_id, tensorHom_id, comp_whiskerRight_assoc]

/-- Associativity of a tensorator is invariant under isomorphisms of the objects. -/
theorem associativity_of_iso {a b c x y z : D} (f : a ≅ x) (g : b ≅ y) (h : c ≅ z)
    (main : (m a b).hom ▷ G.obj c ≫ (m (a ⊗ b) c).hom ≫ G.map (α_ a b c).hom =
      (α_ (G.obj a) (G.obj b) (G.obj c)).hom ≫ G.obj a ◁ (m b c).hom ≫ (m a (b ⊗ c)).hom) :
    (m x y).hom ▷ G.obj z ≫ (m (x ⊗ y) z).hom ≫ G.map (α_ x y z).hom =
      (α_ (G.obj x) (G.obj y) (G.obj z)).hom ≫ G.obj x ◁ (m y z).hom ≫ (m x (y ⊗ z)).hom := by
  rw [← cancel_epi ((G.mapIso f ⊗ᵢ G.mapIso g) ⊗ᵢ G.mapIso h).hom]
  simp only [MonoidalCategory.tensorIso_hom, Functor.mapIso_hom]
  have r₁ : ((G.map f.hom ⊗ₘ G.map g.hom) ⊗ₘ G.map h.hom) ≫ (m x y).hom ▷ G.obj z =
      (m a b).hom ▷ G.obj c ≫ (G.map (f.hom ⊗ₘ g.hom) ⊗ₘ G.map h.hom) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hn, ← tensorHom_id,
      tensorHom_comp_tensorHom, Category.id_comp]
  have r₂ : (G.map f.hom ⊗ₘ (G.map g.hom ⊗ₘ G.map h.hom)) ≫ G.obj x ◁ (m y z).hom =
      G.obj a ◁ (m b c).hom ≫ (G.map f.hom ⊗ₘ G.map (g.hom ⊗ₘ h.hom)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hn, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]
  rw [reassoc_of% r₁, reassoc_of% (hn (f.hom ⊗ₘ g.hom) h.hom), ← G.map_comp,
    associator_naturality, G.map_comp, reassoc_of% main, associator_naturality_assoc,
    reassoc_of% r₂, hn]

variable {n : ∀ x y, G.obj x ⊗ G.obj y ≅ G.obj (x ⊗ y)}
  (hn' : ∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y'),
    (G.map f ⊗ₘ G.map g) ≫ (n x' y').hom = (n x y).hom ≫ G.map (f ⊗ₘ g))
  [BraidedCategory C] [BraidedCategory D]

include hn'

/-- An interchange and its image give the interchange of two tensorators. -/
theorem interchange_of_images {a b c d ab cd ac bd x : D} (t₁ : a ⊗ b ⟶ ab) (t₂ : c ⊗ d ⟶ cd)
    (u : ab ⊗ cd ⟶ x) (u₁ : a ⊗ c ≅ ac) (u₂ : b ⊗ d ≅ bd) (t : ac ⊗ bd ≅ x)
    {t₁' : G.obj a ⊗ G.obj b ⟶ G.obj ab} {t₂' : G.obj c ⊗ G.obj d ⟶ G.obj cd}
    {u' : G.obj ab ⊗ G.obj cd ⟶ G.obj x} {u₁' : G.obj a ⊗ G.obj c ⟶ G.obj ac}
    {u₂' : G.obj b ⊗ G.obj d ⟶ G.obj bd} {t' : G.obj ac ⊗ G.obj bd ⟶ G.obj x}
    (e₁ : (m a b).hom ≫ G.map t₁ = t₁') (e₂ : (m c d).hom ≫ G.map t₂ = t₂')
    (e : (n ab cd).hom ≫ G.map u = u') (f₁ : (n a c).hom ≫ G.map u₁.hom = u₁')
    (f₂ : (n b d).hom ≫ G.map u₂.hom = u₂') (f : (m ac bd).hom ≫ G.map t.hom = t')
    (h : (t₁ ⊗ₘ t₂) ≫ u = tensorμ a b c d ≫ (u₁.hom ⊗ₘ u₂.hom) ≫ t.hom)
    (h' : (t₁' ⊗ₘ t₂') ≫ u' = tensorμ (G.obj a) (G.obj b) (G.obj c) (G.obj d) ≫
      (u₁' ⊗ₘ u₂') ≫ t') :
    ((m a b).hom ⊗ₘ (m c d).hom) ≫ (n _ _).hom ≫ G.map (tensorμ a b c d) =
      tensorμ (G.obj a) (G.obj b) (G.obj c) (G.obj d) ≫
        ((n a c).hom ⊗ₘ (n b d).hom) ≫ (m _ _).hom := by
  subst e₁ e₂ e f₁ f₂ f
  simp only [← tensorHom_comp_tensorHom, Category.assoc, reassoc_of% (@hn),
    reassoc_of% (@hn'), ← G.map_comp] at h'
  rw [h] at h'
  rw [← cancel_mono (G.map ((u₁.hom ⊗ₘ u₂.hom) ≫ t.hom))]
  simpa only [Category.assoc, ← G.map_comp] using h'

/-- The interchange of two tensorators is invariant under isomorphisms of the objects. -/
theorem interchange_of_iso {a b c d a' b' c' d' : D} (i : a ≅ a') (j : b ≅ b') (k : c ≅ c')
    (l : d ≅ d')
    (main : ((m a b).hom ⊗ₘ (m c d).hom) ≫ (n _ _).hom ≫ G.map (tensorμ a b c d) =
      tensorμ (G.obj a) (G.obj b) (G.obj c) (G.obj d) ≫
        ((n a c).hom ⊗ₘ (n b d).hom) ≫ (m _ _).hom) :
    ((m a' b').hom ⊗ₘ (m c' d').hom) ≫ (n _ _).hom ≫ G.map (tensorμ a' b' c' d') =
      tensorμ (G.obj a') (G.obj b') (G.obj c') (G.obj d') ≫
        ((n a' c').hom ⊗ₘ (n b' d').hom) ≫ (m _ _).hom := by
  rw [← cancel_epi ((G.mapIso i ⊗ᵢ G.mapIso j) ⊗ᵢ (G.mapIso k ⊗ᵢ G.mapIso l)).hom]
  simp only [MonoidalCategory.tensorIso_hom, Functor.mapIso_hom]
  rw [tensorHom_comp_tensorHom_assoc, hn, hn, ← tensorHom_comp_tensorHom_assoc,
    reassoc_of% (@hn'), ← G.map_comp, tensorμ_natural, G.map_comp, reassoc_of% main,
    tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, hn', hn',
    ← tensorHom_comp_tensorHom_assoc, hn]

end Images

section OneDirection

variable {E : Type w} [Category.{v} E] [MonoidalCategory E]
  {X : SimplicialObject (NUpleSimplicialSpace.{u} (0 + 1))} (hX : IsSegalObject X)
  [MonoidalCategory (hoCat (X _⦋1⦌))] {G : hoCat (X _⦋1⦌) ⥤ E}

include hX

/-- Two comparisons of the product give a natural tensorator between them. -/
theorem IsSegalObject.exists_tensorator (τ : EdgeProduct X) (τ' : ProductAlong G) :
    ∃ m : ∀ x y, G.obj x ⊗ G.obj y ≅ G.obj (x ⊗ y),
      (∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y'),
        (G.map f ⊗ₘ G.map g) ≫ (m x' y').hom = (m x y).hom ≫ G.map (f ⊗ₘ g)) ∧
      ∀ (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)} (ha : a = (hoCat.map (X.δ 2)).obj t)
        (hb : b = (hoCat.map (X.δ 0)).obj t) (hc : (hoCat.map (X.δ 1)).obj t = c),
        (m a b).hom ≫ G.map (τ.at t ha hb hc).hom = τ'.at t ha hb hc := by
  let P := (hoCat.map (X.δ (2 : Fin 3))).prod' (hoCat.map (X.δ (0 : Fin 3)))
  have : P.IsEquivalence := hX.isEquivalence_split_of_eq (m := 1) (n := 1) rfl
    (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
    (by decide) (by decide)
  let W := (Functor.whiskeringLeft _ _ E).obj P
  let α : P ⋙ (G.prod G ⋙ tensor E) ≅ P ⋙ (tensor (hoCat (X _⦋1⦌)) ⋙ G) :=
    τ' ≪≫ Functor.isoWhiskerRight τ.symm G
  let n := W.preimageIso α
  have hn : ∀ t, n.hom.app (P.obj t) = τ'.hom.app t ≫ G.map (τ.inv.app t) := fun t =>
    congrArg (fun z => z.app t) (W.map_preimage α.hom)
  refine ⟨fun x y => n.app (x, y), fun {x x' y y'} f g =>
    n.hom.naturality (Prod.mkHom f g : (x, y) ⟶ (x', y')), ?_⟩
  intro t a b c ha hb hc
  subst ha hb hc
  have h := hn t
  simp only [EdgeProduct.at, ProductAlong.at, eqToIso_refl, Iso.trans_hom,
    MonoidalCategory.tensorIso_hom, Iso.refl_hom, id_tensorHom_id, Category.id_comp,
    Category.comp_id, eqToHom_refl, CategoryTheory.Functor.map_id, Iso.app_hom]
  refine (congrArg (· ≫ G.map (τ.hom.app t)) h).trans ?_
  rw [Category.assoc, ← G.map_comp, Iso.inv_hom_id_app, G.map_id]

/-- Two comparisons of the unit give a unit comparison between them. -/
theorem IsSegalObject.exists_unit (η : EdgeUnit X) (η' : UnitAlong G) :
    ∃ e : 𝟙_ E ≅ G.obj (𝟙_ (hoCat (X _⦋1⦌))),
      ∀ v, e.hom ≫ G.map (η.hom.app v) = η'.hom.app v := by
  obtain ⟨v₀⟩ := hX.nonempty_zero
  refine ⟨η'.app v₀ ≪≫ G.mapIso (η.app v₀).symm, fun v => ?_⟩
  obtain ⟨u⟩ := hX.nonempty_unique_hom_zero v₀ v
  have h := η.hom.naturality u.default
  have h' := η'.hom.naturality u.default
  rw [Functor.const_obj_map] at h h'
  erw [Category.id_comp] at h h'
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Category.assoc, ← G.map_comp]
  rw [h, h', Iso.inv_hom_id_app_assoc]
  rfl

variable {τ : EdgeProduct X} {τ' : ProductAlong G}
  {m : ∀ x y, G.obj x ⊗ G.obj y ≅ G.obj (x ⊗ y)}
  (hn : ∀ {x x' y y'} (f : x ⟶ x') (g : y ⟶ y'),
    (G.map f ⊗ₘ G.map g) ≫ (m x' y').hom = (m x y).hom ≫ G.map (f ⊗ₘ g))
  (hm : ∀ (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)} (ha : a = (hoCat.map (X.δ 2)).obj t)
    (hb : b = (hoCat.map (X.δ 0)).obj t) (hc : (hoCat.map (X.δ 1)).obj t = c),
    (m a b).hom ≫ G.map (τ.at t ha hb hc).hom = τ'.at t ha hb hc)

include hn hm

omit hX in
/-- The left unit laws of two comparisons make the tensorator left unital. -/
theorem left_unitality_of_comparisons {η : EdgeUnit X} {η' : UnitAlong G}
    {e : 𝟙_ E ≅ G.obj (𝟙_ (hoCat (X _⦋1⦌)))}
    (he : ∀ v, e.hom ≫ G.map (η.hom.app v) = η'.hom.app v)
    (h : τ.IsLeftUnitor η) (h' : τ'.IsLeftUnitor η') (x : hoCat (X _⦋1⦌)) :
    (λ_ (G.obj x)).hom = e.hom ▷ G.obj x ≫ (m _ x).hom ≫ G.map (λ_ x).hom :=
  left_unitality_of_images G hn (he _) (hm _ _ _ _) (h x) (h' x)

omit hX in
/-- The right unit laws of two comparisons make the tensorator right unital. -/
theorem right_unitality_of_comparisons {η : EdgeUnit X} {η' : UnitAlong G}
    {e : 𝟙_ E ≅ G.obj (𝟙_ (hoCat (X _⦋1⦌)))}
    (he : ∀ v, e.hom ≫ G.map (η.hom.app v) = η'.hom.app v)
    (h : τ.IsRightUnitor η) (h' : τ'.IsRightUnitor η') (x : hoCat (X _⦋1⦌)) :
    (ρ_ (G.obj x)).hom = G.obj x ◁ e.hom ≫ (m x _).hom ≫ G.map (ρ_ x).hom :=
  right_unitality_of_images G hn (he _) (hm _ _ _ _) (h x) (h' x)

/-- Associative comparisons make the tensorator associative. -/
theorem IsSegalObject.associativity_of_comparisons (h : τ.IsAssociator) (h' : τ'.IsAssociator)
    (x y z : hoCat (X _⦋1⦌)) :
    (m x y).hom ▷ G.obj z ≫ (m (x ⊗ y) z).hom ≫ G.map (α_ x y z).hom =
      (α_ (G.obj x) (G.obj y) (G.obj z)).hom ≫ G.obj x ◁ (m y z).hom ≫ (m x (y ⊗ z)).hom := by
  obtain ⟨s, ⟨i⟩⟩ := hX.isEquivalence_triple.essSurj.mem_essImage (x, y, z)
  let face : Fin 4 → hoCat (X _⦋2⦌) := fun k => (hoCat.map (X.δ k)).obj s
  let a := (hoCat.map (X.δ 2)).obj (face 3)
  let b := (hoCat.map (X.δ 0)).obj (face 3)
  let c := (hoCat.map (X.δ 0)).obj (face 1)
  have ea : a = (chainOperator X
      (SimplexCategory.subinterval (n := 3) 0 1 (by omega))).obj s :=
    (hoCatObj_map_map (f' := SimplexCategory.subinterval (n := 3) 0 1 (by omega))
      (g' := 𝟙 _) (by decide) s).trans (hoCatObj_map_identity _)
  have eb : b = (chainOperator X
      (SimplexCategory.subinterval (n := 3) 1 1 (by omega))).obj s :=
    (hoCatObj_map_map (f' := SimplexCategory.subinterval (n := 3) 1 1 (by omega))
      (g' := 𝟙 _) (by decide) s).trans (hoCatObj_map_identity _)
  have ec : c = (chainOperator X
      (SimplexCategory.subinterval (n := 3) 2 1 (by omega))).obj s :=
    (hoCatObj_map_map (f' := SimplexCategory.subinterval (n := 3) 2 1 (by omega))
      (g' := 𝟙 _) (by decide) s).trans (hoCatObj_map_identity _)
  let ix : a ≅ x := eqToIso ea ≪≫ (CategoryTheory.Prod.fst _ _).mapIso i
  let iy : b ≅ y := eqToIso eb ≪≫
    (CategoryTheory.Prod.fst _ _).mapIso ((CategoryTheory.Prod.snd _ _).mapIso i)
  let iz : c ≅ z := eqToIso ec ≪≫
    (CategoryTheory.Prod.snd _ _).mapIso ((CategoryTheory.Prod.snd _ _).mapIso i)
  have main : (m a b).hom ▷ G.obj c ≫ (m (a ⊗ b) c).hom ≫ G.map (α_ a b c).hom =
      (α_ (G.obj a) (G.obj b) (G.obj c)).hom ≫ G.obj a ◁ (m b c).hom ≫ (m a (b ⊗ c)).hom :=
    associativity_of_images G hn _ _ _ _ (hm _ _ _ _) (hm _ _ _ _) (hm _ _ _ _) (hm _ _ _ _)
      (h s) (h' s)
  exact associativity_of_iso G hn ix iy iz main

end OneDirection

variable {E : Type w} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  {Y : NUpleSimplicialSpace.{u} (2 + 1)} [inst : MonoidalCategory (BraidedTruncation Y)]
  [BraidedCategory (BraidedTruncation Y)]

/-- **Comparisons along a functor make it braided monoidal**, for a triple Segal space connected
in the two delooping directions. -/
theorem AlongComparisons.nonempty_braided (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)
    (B : BraidedTruncationComparisons Y) {G : BraidedTruncation Y ⥤ E} (A : AlongComparisons G)
    (hr : A.tensorIso.IsRightUnitor A.unitIso)
    (hu : ∀ v : hoCat ((firstDirection Y ⦋0⦌).obj (op ⦋0⦌)),
      A.unitIso.hom.app ((hoCat.map ((secondDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) =
        A.stackUnitIso.hom.app ((hoCat.map ((firstDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) ≫
          G.map (eqToHom (hoCatObj_map_comm Y _ _ v))) :
    Nonempty G.Braided := by
  let h₁ := isSegalObject_firstDirection hY hc ⦋1⦌
  let h₂ := isSegalObject_secondDirection hY hc
  let : MonoidalCategory (hoCat ((secondDirection Y ⦋1⦌) _⦋1⦌)) := inst
  let G' : hoCat ((secondDirection Y ⦋1⦌) _⦋1⦌) ⥤ E := G
  let υ : EdgeProduct (secondDirection Y ⦋1⦌) := B.stackIso
  let υ' : ProductAlong G' := A.stackIso
  obtain ⟨m, hmn, hm⟩ := h₁.exists_tensorator B.tensorIso A.tensorIso
  obtain ⟨e, he⟩ := h₁.exists_unit B.unitIso A.unitIso
  obtain ⟨n, hnn, hn⟩ := h₂.exists_tensorator υ υ'
  obtain ⟨e', he'⟩ := h₂.exists_unit (B.stackUnitIso : EdgeUnit (secondDirection Y ⦋1⦌))
    (A.stackUnitIso : UnitAlong G')
  have hee : e'.hom = e.hom := by
    obtain ⟨v⟩ := (isSegalObject_firstDirection hY hc ⦋0⦌).nonempty_zero
    let v₁ := (hoCat.map ((secondDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v
    let v₂ := (hoCat.map ((firstDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v
    have p : e.hom ≫ G.map (B.unitIso.hom.app v₁) = (e'.hom ≫ G.map (B.stackUnitIso.hom.app v₂)) ≫
        G.map (eqToHom (hoCatObj_map_comm Y _ _ v)) :=
      ((he v₁).trans (hu v)).trans (congrArg (· ≫ _) (he' v₂).symm)
    have q : G.map (B.unitIso.hom.app v₁) = G.map (B.stackUnitIso.hom.app v₂) ≫
        G.map (eqToHom (hoCatObj_map_comm Y _ _ v)) :=
      (congrArg G.map (B.unit_eq v)).trans (G.map_comp _ _)
    have : IsIso (G.map (B.unitIso.hom.app v₁)) := (G.mapIso (B.unitIso.app v₁)).isIso_hom
    exact ((cancel_mono (G.map (B.unitIso.hom.app v₁))).1
      ((p.trans (Category.assoc _ _ _)).trans (congrArg (e'.hom ≫ ·) q.symm))).symm
  let core : G.CoreMonoidal := {
    εIso := e
    μIso := m
    μIso_hom_natural_left := fun {a b} f c => by
      simpa only [tensorHom_id, G.map_id] using hmn f (𝟙 c)
    μIso_hom_natural_right := fun {a b} c f => by
      simpa only [id_tensorHom, G.map_id] using hmn (𝟙 c) f
    associativity := h₁.associativity_of_comparisons hmn hm B.associator_eq A.associator_eq
    left_unitality := left_unitality_of_comparisons hmn hm he B.leftUnitor_eq A.leftUnitor_eq
    right_unitality := right_unitality_of_comparisons hmn hm he B.rightUnitor_eq hr }
  let := core.toMonoidal
  suffices hb : ∀ x y, μ G x y ≫ G.map (β_ x y).hom =
      (β_ (G.obj x) (G.obj y)).hom ≫ μ G y x from ⟨{ braided := hb }⟩
  refine map_braiding_of_interchange G (fun a b => (n a b).hom) hnn (fun x => ?_) (fun x => ?_) ?_
  · have p := left_unitality_of_comparisons hnn hn he' B.stackLeftUnitor_eq
      A.stackLeftUnitor_eq x
    rw [hee] at p
    exact p
  · have p := right_unitality_of_comparisons hnn hn he' B.stackRightUnitor_eq
      A.stackRightUnitor_eq x
    rw [hee] at p
    exact p
  intro a b c d
  -- four objects are the corners of a square
  let S := (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ (2 : Fin 3)).op)).prod'
    (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ (0 : Fin 3)).op))
  have : S.IsEquivalence := (isSegalObject_firstDirection hY hc ⦋2⦌).isEquivalence_split_of_eq
    (m := 1) (n := 1) rfl (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
    (by decide) (by decide)
  let P := (hoCat.map ((secondDirection Y ⦋1⦌).δ (2 : Fin 3))).prod'
    (hoCat.map ((secondDirection Y ⦋1⦌).δ (0 : Fin 3)))
  have : P.IsEquivalence := h₂.isEquivalence_split_of_eq (m := 1) (n := 1) rfl
    (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
    (by decide) (by decide)
  let K := P.objPreimage (a, c)
  let L := P.objPreimage (b, d)
  let t := S.objPreimage (K, L)
  let edge : Fin 3 → Fin 3 → BraidedTruncation Y := fun i j =>
    (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj
      ((hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ j).op)).obj t)
  let eK := (CategoryTheory.Prod.fst _ _).mapIso (S.objObjPreimageIso (K, L))
  let eL := (CategoryTheory.Prod.snd _ _).mapIso (S.objObjPreimageIso (K, L))
  let ia : edge 2 2 ≅ a := eqToIso (hoCatObj_map_comm Y _ _ t).symm ≪≫
    (hoCat.map ((secondDirection Y ⦋1⦌).δ 2)).mapIso eK ≪≫
      (CategoryTheory.Prod.fst _ _).mapIso (P.objObjPreimageIso (a, c))
  let ib : edge 0 2 ≅ b := eqToIso (hoCatObj_map_comm Y _ _ t).symm ≪≫
    (hoCat.map ((secondDirection Y ⦋1⦌).δ 2)).mapIso eL ≪≫
      (CategoryTheory.Prod.fst _ _).mapIso (P.objObjPreimageIso (b, d))
  let ic : edge 2 0 ≅ c := eqToIso (hoCatObj_map_comm Y _ _ t).symm ≪≫
    (hoCat.map ((secondDirection Y ⦋1⦌).δ 0)).mapIso eK ≪≫
      (CategoryTheory.Prod.snd _ _).mapIso (P.objObjPreimageIso (a, c))
  let id' : edge 0 0 ≅ d := eqToIso (hoCatObj_map_comm Y _ _ t).symm ≪≫
    (hoCat.map ((secondDirection Y ⦋1⦌).δ 0)).mapIso eL ≪≫
      (CategoryTheory.Prod.snd _ _).mapIso (P.objObjPreimageIso (b, d))
  -- the interchange there
  exact interchange_of_iso G hmn hnn ia ib ic id'
    (interchange_of_images G hmn hnn _ _ _ _ _ _ (hm _ _ _ _) (hm _ _ _ _) (hn _ _ _ _)
      (hn _ _ _ _) (hn _ _ _ _) (hm _ _ _ _) (B.interchange_eq t) (A.interchange_eq t))

/-- **Uniqueness of the induced structure**: two braided monoidal structures on the truncation of
a connected triple Segal space with comparisons with its two products are equivalent as braided
monoidal categories by the identity functor. -/
theorem BraidedTruncationComparisons.exists_braided_id {Y : NUpleSimplicialSpace.{0} (2 + 1)}
    (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)
    {m₁ m₂ : MonoidalCategory (BraidedTruncation Y)}
    {b₁ : @BraidedCategory (BraidedTruncation Y) _ m₁}
    {b₂ : @BraidedCategory (BraidedTruncation Y) _ m₂}
    (B₁ : @BraidedTruncationComparisons Y m₁ b₁) (B₂ : @BraidedTruncationComparisons Y m₂ b₂) :
    Nonempty (@Functor.Braided (BraidedTruncation Y) _ m₁ b₁ (BraidedTruncation Y) _ m₂ b₂
      (𝟭 (BraidedTruncation Y))) :=
  @AlongComparisons.nonempty_braided (BraidedTruncation Y) _ m₂ b₂ Y m₁ b₁ hY hc B₁ _
    (@BraidedTruncationComparisons.along Y m₂ b₂ B₂) B₂.rightUnitor_eq B₂.unit_eq

end HigherFusion

end
