import Canon.Lemmas.LambdaLattice.Associated.SelfSide

/-!
# Module endomorphisms of alternating products for a category acting on itself

For a monoidal category `C` acting on itself, the alternating product `altTail C X conj i n` of
the factors in positions `i + 1, …, i + n`, formed with an object `X` and the functor
`conj = selfConj C Y`, is tensoring on the right with `selfTail X Y i n`, up to the isomorphisms
`TensorCat.altTailSplit X Y i n y`, under which its module structure becomes the associator.
A natural endomorphism of such a functor that commutes with the module structure is tensoring
with an endomorphism of `selfTail X Y i n` (`TensorCat.exists_moduleEnd_app_eq_iff`). Hence the
set `altTailEnd C X conj i n` of `Canon.LambdaLattice.Associated` is carried by the
identification `toSelfEnd` onto the endomorphisms `selfObj X Y i ◁ g`, read along
`selfSplit X Y i n`: this is `TensorCat.toSelfEnd_image_altTailEnd`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

section ModuleEnd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Let `T` be an endofunctor of a monoidal category with natural isomorphisms
`τ y : T y ≅ y ⊗ A` under which a family `δ c y : T (c ⊗ y) ⟶ c ⊗ T y` becomes the associator.
The natural endomorphisms of `T` that commute with `δ` are the `y ◁ a`, for `a` an
endomorphism of `A`: their values at an object `y₀` are the `τ y₀ ≫ y₀ ◁ a ≫ (τ y₀)⁻¹`. -/
theorem exists_moduleEnd_app_eq_iff (T : C ⥤ C) (A : C) (τ : ∀ y, T.obj y ≅ y ⊗ A)
    (hτ : ∀ {y y' : C} (f : y ⟶ y'), T.map f ≫ (τ y').hom = (τ y).hom ≫ f ▷ A)
    (δ : ∀ c y, T.obj (c ⊗ y) ⟶ c ⊗ T.obj y)
    (hδ : ∀ c y, δ c y ≫ c ◁ (τ y).hom = (τ (c ⊗ y)).hom ≫ (α_ c y A).hom) (y₀ : C)
    (g : T.obj y₀ ⟶ T.obj y₀) :
    (∃ η : T ⟶ T, (∀ c y, δ c y ≫ c ◁ η.app y = η.app (c ⊗ y) ≫ δ c y) ∧ g = η.app y₀) ↔
      ∃ a : A ⟶ A, g = (τ y₀).hom ≫ y₀ ◁ a ≫ (τ y₀).inv := by
  have hτ' : ∀ {y y' : C} (f : y ⟶ y'), f ▷ A ≫ (τ y').inv = (τ y).inv ≫ T.map f := by
    intro y y' f
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hτ]
  have hδ' : ∀ c y, δ c y = (τ (c ⊗ y)).hom ≫ (α_ c y A).hom ≫ c ◁ (τ y).inv := by
    intro c y
    rw [← Category.assoc, ← hδ, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
      whiskerLeft_id, Category.comp_id]
  constructor
  · rintro ⟨η, hη, rfl⟩
    have nat : ∀ {y y' : C} (f : y ⟶ y'), f ▷ A ≫ (τ y').inv ≫ η.app y' ≫ (τ y').hom =
        ((τ y).inv ≫ η.app y ≫ (τ y).hom) ≫ f ▷ A := by
      intro y y' f
      rw [reassoc_of% hτ' f, η.naturality_assoc, hτ f]
      simp
    have mod : ∀ c y, (α_ c y A).hom ≫ c ◁ ((τ y).inv ≫ η.app y ≫ (τ y).hom) =
        ((τ (c ⊗ y)).inv ≫ η.app (c ⊗ y) ≫ (τ (c ⊗ y)).hom) ≫ (α_ c y A).hom := by
      intro c y
      have h1 := hη c y
      rw [hδ'] at h1
      simp only [Category.assoc, whiskerLeft_comp] at h1 ⊢
      rw [Iso.eq_inv_comp, reassoc_of% h1]
      simp
    refine ⟨(λ_ A).inv ≫ ((τ (𝟙_ C)).inv ≫ η.app (𝟙_ C) ≫ (τ (𝟙_ C)).hom) ≫ (λ_ A).hom, ?_⟩
    have h1 := nat (ρ_ y₀).hom
    have h2 := mod y₀ (𝟙_ C)
    have h3 : (τ y₀).inv ≫ η.app y₀ ≫ (τ y₀).hom =
        y₀ ◁ ((λ_ A).inv ≫ ((τ (𝟙_ C)).inv ≫ η.app (𝟙_ C) ≫ (τ (𝟙_ C)).hom) ≫ (λ_ A).hom) := by
      rw [← cancel_epi ((ρ_ y₀).hom ▷ A), h1, (Iso.eq_comp_inv _).2 h2.symm, ← triangle]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp,
        whiskerLeft_hom_inv_assoc]
    rw [← h3]
    simp
  · rintro ⟨a, rfl⟩
    refine ⟨{ app := fun y => (τ y).hom ≫ y ◁ a ≫ (τ y).inv, naturality := ?_ }, ?_, rfl⟩
    · intro y y' f
      rw [reassoc_of% hτ f, ← whisker_exchange_assoc, hτ' f]
      simp
    · intro c y
      rw [hδ']
      simp

/-- The form of `exists_moduleEnd_app_eq_iff` for a functor `T` between two sides of a category
acting on itself, read in `C` through the identity functors `sideId`. -/
theorem exists_sideModuleEnd_app_eq_iff (b b' : Bool) (T : Side C C b ⥤ Side C C b') (A : C)
    (τ : ∀ y, (sideId C b').obj (T.obj y) ≅ (sideId C b).obj y ⊗ A)
    (hτ : ∀ {y y' : Side C C b} (f : y ⟶ y'),
      (sideId C b').map (T.map f) ≫ (τ y').hom = (τ y).hom ≫ (sideId C b).map f ▷ A)
    (δ : ∀ (c : C) (y : Side C C b), T.obj (c ⊙ₗ y) ⟶ c ⊙ₗ T.obj y)
    (hδ : ∀ c y, (sideId C b').map (δ c y) ≫ (sideAct b' c (T.obj y)).hom ≫ c ◁ (τ y).hom =
      (τ (c ⊙ₗ y)).hom ≫ (sideAct b c y).hom ▷ A ≫ (α_ c ((sideId C b).obj y) A).hom)
    (y₀ : Side C C b) (g : (sideId C b').obj (T.obj y₀) ⟶ (sideId C b').obj (T.obj y₀)) :
    (∃ η : T ⟶ T, (∀ c y, δ c y ≫ c ⊴ₗ η.app y = η.app (c ⊙ₗ y) ≫ δ c y) ∧
        g = (sideId C b').map (η.app y₀)) ↔
      ∃ a : A ⟶ A, g = (τ y₀).hom ≫ (sideId C b).obj y₀ ◁ a ≫ (τ y₀).inv := by
  cases b <;> cases b' <;>
    exact exists_moduleEnd_app_eq_iff T A τ hτ δ
      (fun c y => by simpa [sideAct, sideId] using hδ c y) y₀ g

end ModuleEnd

section Tail

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C)

/-- The alternating product of the factors in positions `i + 1, …, i + n`, as a functor of a
category acting on itself, sends `y` to `y ⊗ selfTail X Y i n`, up to associators. -/
noncomputable def altTailSplit (i : ℕ) : ∀ (n : ℕ) (y : Side C C (altSide i)),
    ((sideId C (altSide (i + n))).obj ((altTail C X (selfConj C Y) i n).obj y) ≅
      (sideId C (altSide i)).obj y ⊗ selfTail X Y i n)
  | 0, _ => (ρ_ _).symm
  | n + 1, y => eqToIso (sideId_obj_altFactor X Y (i + n) _) ≪≫
      whiskerRightIso (altTailSplit i n y) (selfFactor X Y (i + n)) ≪≫ α_ _ _ _

/-- For one more factor `Z`, `altTailSplit` is the former one whiskered with `Z`, followed by
the associator. -/
theorem altTailSplit_succ_hom (i n : ℕ) (y : Side C C (altSide i)) :
    (altTailSplit X Y i (n + 1) y).hom =
      eqToHom (sideId_obj_altFactor X Y (i + n) ((altTail C X (selfConj C Y) i n).obj y)) ≫
        (altTailSplit X Y i n y).hom ▷ selfFactor X Y (i + n) ≫ (α_ _ _ _).hom :=
  rfl

/-- The isomorphisms `altTailSplit X Y i n y` are natural in `y`. -/
theorem altTailSplit_naturality (i : ℕ) : ∀ (n : ℕ) {y y' : Side C C (altSide i)} (f : y ⟶ y'),
    (sideId C (altSide (i + n))).map ((altTail C X (selfConj C Y) i n).map f) ≫
        (altTailSplit X Y i n y').hom =
      (altTailSplit X Y i n y).hom ≫ (sideId C (altSide i)).map f ▷ selfTail X Y i n
  | 0, y, y', f => by
    change (sideId C (altSide i)).map f ≫ (ρ_ _).inv =
      (ρ_ _).inv ≫ (sideId C (altSide i)).map f ▷ 𝟙_ C
    simp
  | n + 1, y, y', f => by
    rw [altTailSplit_succ_hom, altTailSplit_succ_hom]
    change (sideId C (altSide (i + n + 1))).map ((altFactor C X (selfConj C Y) (i + n)).map
        ((altTail C X (selfConj C Y) i n).map f)) ≫ _ =
      _ ≫ (sideId C (altSide i)).map f ▷ (selfTail X Y i n ⊗ selfFactor X Y (i + n))
    rw [sideId_map_altFactor]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← comp_whiskerRight_assoc, altTailSplit_naturality i n f, comp_whiskerRight_assoc,
      associator_naturality_left]

/-- The step of `altTailSplit_delta`: if an identification `k` of a functor with tensoring by
`Z` and an identification `t` of a functor with tensoring by `A` carry the module structures to
associators, so does their composite, with `A ⊗ Z`. -/
theorem altTailSplit_delta_aux {a b e e' p Fa Fb cF G : C} (c A Z : C) (d : Fa ⟶ Fb)
    (dF : Fb ⟶ cF) (s'' : cF ⟶ c ⊗ G) (k₁ : G ⟶ p ⊗ Z) (k₂ : Fb ⟶ b ⊗ Z) (k₃ : Fa ⟶ a ⊗ Z)
    (t : p ⟶ e ⊗ A) (t' : a ⟶ e' ⊗ A) (s' : b ⟶ c ⊗ p) (s : e' ⟶ c ⊗ e) (dn : a ⟶ b)
    (h₁ : d ≫ k₂ = k₃ ≫ dn ▷ Z)
    (h₂ : dF ≫ s'' ≫ c ◁ k₁ = k₂ ≫ s' ▷ Z ≫ (α_ c p Z).hom)
    (h₃ : dn ≫ s' ≫ c ◁ t = t' ≫ s ▷ A ≫ (α_ c e A).hom) :
    (d ≫ dF) ≫ s'' ≫ c ◁ (k₁ ≫ t ▷ Z ≫ (α_ e A Z).hom) =
      (k₃ ≫ t' ▷ Z ≫ (α_ e' A Z).hom) ≫ s ▷ (A ⊗ Z) ≫ (α_ c e (A ⊗ Z)).hom := by
  calc (d ≫ dF) ≫ s'' ≫ c ◁ (k₁ ≫ t ▷ Z ≫ (α_ e A Z).hom)
      = d ≫ (dF ≫ s'' ≫ c ◁ k₁) ≫ c ◁ t ▷ Z ≫ c ◁ (α_ e A Z).hom := by
        simp only [Category.assoc, whiskerLeft_comp]
    _ = (d ≫ k₂) ≫ s' ▷ Z ≫ (c ◁ t) ▷ Z ≫ (α_ c (e ⊗ A) Z).hom ≫ c ◁ (α_ e A Z).hom := by
        rw [h₂, associator_naturality_middle_assoc]
        simp only [Category.assoc]
    _ = k₃ ≫ (dn ≫ s' ≫ c ◁ t) ▷ Z ≫ (α_ c (e ⊗ A) Z).hom ≫ c ◁ (α_ e A Z).hom := by
        rw [h₁]
        simp only [Category.assoc, comp_whiskerRight]
    _ = (k₃ ≫ t' ▷ Z ≫ (α_ e' A Z).hom) ≫ s ▷ (A ⊗ Z) ≫ (α_ c e (A ⊗ Z)).hom := by
        rw [h₃]
        simp only [Category.assoc, comp_whiskerRight, pentagon,
          associator_naturality_left_assoc]

/-- Under the isomorphisms `altTailSplit`, the module structure of the alternating product of
the factors in positions `i + 1, …, i + n` is the associator. -/
theorem altTailSplit_delta (i : ℕ) : ∀ (n : ℕ) (c : C) (y : Side C C (altSide i)),
    (sideId C (altSide (i + n))).map (altTailDelta C X (selfConj C Y) i n c y) ≫
        (sideAct (altSide (i + n)) c ((altTail C X (selfConj C Y) i n).obj y)).hom ≫
          c ◁ (altTailSplit X Y i n y).hom =
      (altTailSplit X Y i n (c ⊙ₗ y)).hom ≫ (sideAct (altSide i) c y).hom ▷ selfTail X Y i n ≫
        (α_ c ((sideId C (altSide i)).obj y) (selfTail X Y i n)).hom
  | 0, c, y => by
    change (sideId C (altSide i)).map (𝟙 _) ≫ (sideAct (altSide i) c y).hom ≫
        c ◁ (ρ_ ((sideId C (altSide i)).obj y)).inv =
      (ρ_ ((sideId C (altSide i)).obj (c ⊙ₗ y))).inv ≫ (sideAct (altSide i) c y).hom ▷ 𝟙_ C ≫
        (α_ c ((sideId C (altSide i)).obj y) (𝟙_ C)).hom
    simp
  | n + 1, c, y => by
    rw [altTailSplit_succ_hom, altTailSplit_succ_hom]
    change (sideId C (altSide (i + n + 1))).map
        ((altFactor C X (selfConj C Y) (i + n)).map (altTailDelta C X (selfConj C Y) i n c y) ≫
          altFactorDelta C X (selfConj C Y) (i + n) c ((altTail C X (selfConj C Y) i n).obj y)) ≫
        _ = _
    rw [Functor.map_comp]
    exact altTailSplit_delta_aux c (selfTail X Y i n) (selfFactor X Y (i + n)) _ _ _ _ _ _ _ _
      _ _ _ (by rw [sideId_map_altFactor]; simp) (sideId_map_altFactorDelta X Y (i + n) c _)
      (altTailSplit_delta i n c y)

/-- The step of `eqToHom_comp_altTailIso_inv_comp_altTailSplit`: whiskering a decomposition
`s ≅ e ⊗ A` with one more factor `Z`. -/
theorem altTailIso_split_aux {s s' t' e e₀ x w : C} (A Z : C) (h : s' = s) (hi : e = e₀)
    (m : s' ⟶ t') (τ : t' ⟶ e ⊗ A) (sp : s ⟶ e₀ ⊗ A) (p₁ : s ⊗ Z = x) (p₂ : x = s' ⊗ Z)
    (p₃ : t' ⊗ Z = w) (p₄ : w = t' ⊗ Z)
    (ih : eqToHom h.symm ≫ m ≫ τ = sp ≫ eqToHom hi.symm ▷ A) :
    eqToHom p₁ ≫ (eqToHom p₂ ≫ m ▷ Z ≫ eqToHom p₃) ≫ eqToHom p₄ ≫ τ ▷ Z ≫ (α_ e A Z).hom =
      (sp ▷ Z ≫ (α_ e₀ A Z).hom) ≫ eqToHom hi.symm ▷ (A ⊗ Z) := by
  subst h hi p₁ p₃
  simp only [eqToHom_refl, Category.id_comp, id_whiskerRight, Category.comp_id] at ih ⊢
  rw [← ih]
  simp

/-- The decomposition `selfSplit X Y i n` of the alternating product of `i + n` factors is the
decomposition `altTailIso` of `altObj`, read through `altTailSplit`. -/
theorem eqToHom_comp_altTailIso_inv_comp_altTailSplit (i : ℕ) : ∀ n : ℕ,
    eqToHom (sideId_obj_altObj X Y (i + n)).symm ≫
        (sideId C (altSide (i + n))).map (altTailIso C X (selfConj C Y) i n).inv ≫
          (altTailSplit X Y i n (altObj C X (selfConj C Y) i)).hom =
      (selfSplit X Y i n).hom ≫ eqToHom (sideId_obj_altObj X Y i).symm ▷ selfTail X Y i n
  | 0 => by
    change eqToHom (sideId_obj_altObj X Y i).symm ≫ (sideId C (altSide i)).map (𝟙 _) ≫
        (ρ_ _).inv = (ρ_ _).inv ≫ eqToHom (sideId_obj_altObj X Y i).symm ▷ 𝟙_ C
    simp
  | n + 1 => by
    rw [altTailSplit_succ_hom]
    change eqToHom _ ≫ (sideId C (altSide (i + n + 1))).map
        ((altFactor C X (selfConj C Y) (i + n)).map (altTailIso C X (selfConj C Y) i n).inv) ≫
        _ = ((selfSplit X Y i n).hom ▷ selfFactor X Y (i + n) ≫ (α_ _ _ _).hom) ≫ _
    rw [sideId_map_altFactor]
    exact altTailIso_split_aux (selfTail X Y i n) (selfFactor X Y (i + n))
      (sideId_obj_altObj X Y (i + n)) (sideId_obj_altObj X Y i) _ _ _ _ _ _ _
      (eqToHom_comp_altTailIso_inv_comp_altTailSplit i n)

/-- The inverse form of `eqToHom_comp_altTailIso_inv_comp_altTailSplit`. -/
theorem altTailSplit_inv_comp_altTailIso_hom_comp_eqToHom (i n : ℕ) :
    (altTailSplit X Y i n (altObj C X (selfConj C Y) i)).inv ≫
        (sideId C (altSide (i + n))).map (altTailIso C X (selfConj C Y) i n).hom ≫
          eqToHom (sideId_obj_altObj X Y (i + n)) =
      eqToHom (sideId_obj_altObj X Y i) ▷ selfTail X Y i n ≫ (selfSplit X Y i n).inv := by
  have h := congrArg Iso.inv (Iso.ext (eqToHom_comp_altTailIso_inv_comp_altTailSplit X Y i n) :
    eqToIso (sideId_obj_altObj X Y (i + n)).symm ≪≫
        (sideId C (altSide (i + n))).mapIso (altTailIso C X (selfConj C Y) i n).symm ≪≫
          altTailSplit X Y i n (altObj C X (selfConj C Y) i) =
      selfSplit X Y i n ≪≫
        whiskerRightIso (eqToIso (sideId_obj_altObj X Y i).symm) (selfTail X Y i n))
  simpa using h

/-- Whiskering an endomorphism `a` on the left with an object does not depend on the way the
object is written. -/
theorem eqToHom_whiskerRight_comp_whiskerLeft {A p q : C} (h : p = q) (a : A ⟶ A) :
    eqToHom h.symm ▷ A ≫ p ◁ a ≫ eqToHom h ▷ A = q ◁ a := by
  subst h
  simp

end Tail

section Image

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  (X Y : C)

/-- For a category acting on itself, the identification `toSelfEnd` carries the endomorphisms
`1 ⊗ f` of the alternating product of `i + n` factors, for `f` a module endomorphism of the
product of the last `n` factors, onto the `selfObj X Y i ◁ g`, for `g` an endomorphism of
`selfTail X Y i n`, carried along `selfSplit X Y i n`. -/
theorem toSelfEnd_image_altTailEnd (i n : ℕ) :
    toSelfEnd X Y (i + n) '' altTailEnd C X (selfConj C Y) i n =
      {h | ∃ g : End (selfTail X Y i n),
        h = (selfSplit X Y i n).hom ≫ selfObj X Y i ◁ g ≫ (selfSplit X Y i n).inv} := by
  have key : ∀ (k : (altTail C X (selfConj C Y) i n).obj (altObj C X (selfConj C Y) i) ⟶
      (altTail C X (selfConj C Y) i n).obj (altObj C X (selfConj C Y) i))
      (a : selfTail X Y i n ⟶ selfTail X Y i n),
      (sideId C (altSide (i + n))).map k =
        (altTailSplit X Y i n (altObj C X (selfConj C Y) i)).hom ≫
          (sideId C (altSide i)).obj (altObj C X (selfConj C Y) i) ◁ a ≫
            (altTailSplit X Y i n (altObj C X (selfConj C Y) i)).inv →
      toSelfEnd X Y (i + n) ((altTailIso C X (selfConj C Y) i n).inv ≫ k ≫
        (altTailIso C X (selfConj C Y) i n).hom) =
        (selfSplit X Y i n).hom ≫ selfObj X Y i ◁ a ≫ (selfSplit X Y i n).inv := by
    intro k a hk
    rw [toSelfEnd_apply, Functor.map_comp, Functor.map_comp, hk]
    simp only [Category.assoc]
    rw [reassoc_of% eqToHom_comp_altTailIso_inv_comp_altTailSplit X Y i n,
      altTailSplit_inv_comp_altTailIso_hom_comp_eqToHom X Y i n,
      reassoc_of% eqToHom_whiskerRight_comp_whiskerLeft (sideId_obj_altObj X Y i) a]
  have iff := exists_sideModuleEnd_app_eq_iff (altSide i) (altSide (i + n))
    (altTail C X (selfConj C Y) i n) (selfTail X Y i n) (altTailSplit X Y i n)
    (altTailSplit_naturality X Y i n) (altTailDelta C X (selfConj C Y) i n)
    (altTailSplit_delta X Y i n) (altObj C X (selfConj C Y) i)
  ext h
  constructor
  · rintro ⟨_, ⟨η, hη, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := (iff _).1 ⟨η, hη, rfl⟩
    exact ⟨a, key _ a ha⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨η, hη, hg⟩ := (iff _).2 ⟨a, rfl⟩
    exact ⟨_, ⟨η, hη, rfl⟩, key _ a hg.symm⟩

end Image

end TensorCat
