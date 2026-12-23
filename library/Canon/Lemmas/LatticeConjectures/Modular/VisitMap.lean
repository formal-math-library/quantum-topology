/-
One visit of a curve at a splitting vertex as a natural family.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.SplittingWalk
import Canon.Lemmas.LatticeConjectures.Modular.PlanarStep
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VertexFamily

/-!
# A visit of a string at a splitting vertex as a natural family

A string enters a splitting vertex across one leg, makes a walk round the vertex and leaves across
a leg.  On the edge of the leg by which it enters it stands as a string or as the dual one, as it
runs along the branching or against it, and so on the edge of the exit.  At the root the string is
led into the word of the legs, at a leg it is created together with the dual string of the edge;
the walk then moves it between the gaps, and it is joined to the bundle of the exit edge, the one
of the entry being inside.  All this is natural in the objects of the legs.

## Main definitions

* `LatticeConjectures.Modular.entryObj`, `LatticeConjectures.Modular.exitObj`: the bundles.
* `LatticeConjectures.Modular.visitFamily`: the family of a visit.
-/

open CategoryTheory MonoidalCategory BraidSlide FusionTheory FusionTheory.SplittingVertex

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable (T) in
/-- The bundle on the edge of the leg `l` of a string that enters across the leg `i`. -/
noncomputable def entryObj (s : M) : Leg → Leg → T.Obj
  | .root, .root => simpleObj T s
  | .fst, .fst => simpleObj T (T.dual s)
  | .snd, .snd => simpleObj T (T.dual s)
  | _, _ => 𝟙_ T.Obj

variable (T) in
/-- The bundle on the edge of the leg `l` of a string that leaves across the leg `o`. -/
noncomputable def exitObj (s : M) : Leg → Leg → T.Obj
  | .root, .root => simpleObj T (T.dual s)
  | .fst, .fst => simpleObj T s
  | .snd, .snd => simpleObj T s
  | _, _ => 𝟙_ T.Obj

/-- Morphisms of the two letters, beside an end in a gap of the word. -/
noncomputable def insMap (S : T.Obj) {A A' B B' : T.Obj} (f : A ⟶ A') (g : B ⟶ B') :
    ∀ n, insWord S [A, B] n ⟶ insWord S [A', B'] n
  | 0 => S ◁ (f ⊗ₘ (g ▷ 𝟙_ T.Obj))
  | 1 => f ⊗ₘ (S ◁ g ▷ 𝟙_ T.Obj)
  | _ + 2 => f ⊗ₘ (g ▷ (S ⊗ 𝟙_ T.Obj))

/-- Putting an end in a gap is natural in the letters. -/
theorem place_naturality (B : T.Braiding) (o : Bool) (S : T.Obj) {A A' X X' : T.Obj}
    (f : A ⟶ A') (g : X ⟶ X') (n : ℕ) :
    letI := B.braidedCategory
    S ◁ (f ⊗ₘ (g ▷ 𝟙_ T.Obj)) ≫ (place o S [A', X'] n).hom =
      (place o S [A, X] n).hom ≫ insMap S f g n := by
  let _ := B.braidedCategory
  match n with
  | 0 => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | 1 =>
    change S ◁ (f ⊗ₘ (g ▷ 𝟙_ T.Obj)) ≫
        ((pass o S A' (X' ⊗ 𝟙_ T.Obj)).hom ≫ A' ◁ 𝟙 (S ⊗ (X' ⊗ 𝟙_ T.Obj))) =
      ((pass o S A (X ⊗ 𝟙_ T.Obj)).hom ≫ A ◁ 𝟙 (S ⊗ (X ⊗ 𝟙_ T.Obj))) ≫
        (f ⊗ₘ (S ◁ g ▷ 𝟙_ T.Obj))
    simp only [whiskerLeft_id, Category.comp_id, tensorHom_def, whiskerLeft_comp, Category.assoc]
    rw [pass_naturality, pass_naturality_passed_assoc]
  | n + 2 =>
    change S ◁ (f ⊗ₘ (g ▷ 𝟙_ T.Obj)) ≫
        ((pass o S A' (X' ⊗ 𝟙_ T.Obj)).hom ≫
          A' ◁ ((pass o S X' (𝟙_ T.Obj)).hom ≫ X' ◁ 𝟙 (S ⊗ 𝟙_ T.Obj))) =
      ((pass o S A (X ⊗ 𝟙_ T.Obj)).hom ≫
          A ◁ ((pass o S X (𝟙_ T.Obj)).hom ≫ X ◁ 𝟙 (S ⊗ 𝟙_ T.Obj))) ≫
        (f ⊗ₘ (g ▷ (S ⊗ 𝟙_ T.Obj)))
    simp only [whiskerLeft_id, Category.comp_id, tensorHom_def, whiskerLeft_comp, Category.assoc]
    rw [pass_naturality_assoc, pass_naturality_passed_assoc, ← whiskerLeft_comp,
      pass_naturality_passed, whiskerLeft_comp, whisker_exchange_assoc]

/-- The moves of a walk, between any two objects on the legs. -/
noncomputable def walkHom (B : T.Braiding) (S A X : T.Obj) :
    ∀ {P Q : Pos}, Walk P Q → (insWord S [A, X] (gap P) ≅ insWord S [A, X] (gap Q))
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons st w =>
    letI := B.braidedCategory
    ((place st.sheet S [A, X] (gap st.src)).symm ≪≫ place st.sheet S [A, X] (gap st.tgt)) ≪≫
      walkHom B S A X w

/-- On simple legs these are the moves of the walk. -/
theorem walkHom_simpleObj (B : T.Braiding) (S : T.Obj) (a c : M) :
    ∀ {P Q : Pos} (w : Walk P Q),
      walkHom B S (simpleObj T a) (simpleObj T c) w = w.hom B S a c
  | _, _, .nil _ => rfl
  | _, _, .cons st w => by rw [walkHom, walkHom_simpleObj B S a c w]; rfl

/-- The moves of a walk are natural in the objects on the legs. -/
@[reassoc]
theorem walkHom_naturality (B : T.Braiding) (S : T.Obj) {A A' X X' : T.Obj} (f : A ⟶ A')
    (g : X ⟶ X') : ∀ {P Q : Pos} (w : Walk P Q),
      insMap S f g (gap P) ≫ (walkHom B S A' X' w).hom =
        (walkHom B S A X w).hom ≫ insMap S f g (gap Q)
  | _, _, .nil _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | _, _, .cons st w => by
    let _ := B.braidedCategory
    have h : insMap S f g (gap st.src) ≫ (place st.sheet S [A', X'] (gap st.src)).inv =
        (place st.sheet S [A, X] (gap st.src)).inv ≫ S ◁ (f ⊗ₘ (g ▷ 𝟙_ T.Obj)) := by
      rw [Iso.comp_inv_eq, Category.assoc, place_naturality B, Iso.inv_hom_id_assoc]
    simp only [walkHom, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% h, reassoc_of% (place_naturality B st.sheet S f g (gap st.tgt)),
      walkHom_naturality B S f g w]

/-- The string `s` and its dual created at the left of an object. -/
noncomputable def createPair (s : M) (A : T.Obj) :
    A ⟶ simpleObj T s ⊗ (simpleObj T (T.dual s) ⊗ A) :=
  cupInsert (s, true) A

/-- The creation of a pair is natural in the object beside it. -/
@[reassoc]
theorem createPair_naturality (s : M) {A A' : T.Obj} (f : A ⟶ A') :
    f ≫ createPair s A' = createPair s A ≫ simpleObj T s ◁ (simpleObj T (T.dual s) ◁ f) :=
  cupInsert_naturality (s, true) f

/-- A string brought into the word of the legs from the leg `i`. -/
noncomputable def enter (s : M) : ∀ (i : Leg) (A X : T.Obj),
    entryObj T s i .root ⊗ (A ⊗ X) ⟶
      insWord (simpleObj T s) [entryObj T s i .fst ⊗ A, entryObj T s i .snd ⊗ X] (gap (i, true))
  | .root, A, X => simpleObj T s ◁ ((λ_ A).inv ⊗ₘ ((λ_ X).inv ≫ (ρ_ _).inv))
  | .fst, A, X => (λ_ _).hom ≫ createPair s A ▷ X ≫ (α_ _ _ _).hom ≫
      simpleObj T s ◁ (_ ◁ ((λ_ X).inv ≫ (ρ_ _).inv))
  | .snd, A, X => (λ_ _).hom ≫
      ((λ_ A).inv ⊗ₘ (createPair s X ≫ simpleObj T s ◁ (ρ_ _).inv))

/-- A string in the word of the legs joined to the bundle of the leg `o`. -/
noncomputable def leave (s : M) : ∀ (o : Leg) (A X : T.Obj),
    exitObj T s o .root ⊗ insWord (simpleObj T s) [A, X] (gap (o, true)) ⟶
      (exitObj T s o .fst ⊗ A) ⊗ (exitObj T s o .snd ⊗ X)
  | .root, A, X => (α_ _ _ _).inv ≫ labelEvaluation s ▷ _ ≫ (λ_ _).hom ≫
      ((λ_ A).inv ⊗ₘ ((ρ_ X).hom ≫ (λ_ X).inv))
  | .fst, _, X => (λ_ _).hom ≫ (α_ _ _ _).inv ≫ _ ◁ ((ρ_ X).hom ≫ (λ_ X).inv)
  | .snd, A, X => (λ_ _).hom ≫ ((λ_ A).inv ⊗ₘ simpleObj T s ◁ (ρ_ X).hom)

/-- Bringing the string in is natural in the objects on the legs. -/
theorem enter_naturality (s : M) : ∀ (i : Leg) {A A' X X' : T.Obj} (f : A ⟶ A') (g : X ⟶ X'),
    entryObj T s i .root ◁ (f ⊗ₘ g) ≫ enter s i A' X' =
      enter s i A X ≫ insMap (simpleObj T s) (entryObj T s i .fst ◁ f)
        (entryObj T s i .snd ◁ g) (gap (i, true))
  | .root, A, A', X, X', f, g => by
    simp only [enter, insMap, gap, entryObj]
    erw [← whiskerLeft_comp, ← whiskerLeft_comp]
    congr 1
    monoidal
  | .fst, A, A', X, X', f, g => by
    simp only [enter, insMap, gap, entryObj]
    rw [leftUnitor_naturality_assoc, tensorHom_def f g, Category.assoc, whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, createPair_naturality]
    simp only [tensorHom_def]
    monoidal
  | .snd, A, A', X, X', f, g => by
    simp only [enter, insMap, gap, entryObj]
    rw [leftUnitor_naturality_assoc, tensorHom_comp_tensorHom, createPair_naturality_assoc,
      leftUnitor_inv_naturality, Category.assoc, tensorHom_comp_tensorHom, id_whiskerLeft]
    congr 2
    monoidal

/-- Joining the string to the bundle is natural in the objects on the legs. -/
theorem leave_naturality (s : M) : ∀ (o : Leg) {A A' X X' : T.Obj} (f : A ⟶ A') (g : X ⟶ X'),
    exitObj T s o .root ◁ insMap (simpleObj T s) f g (gap (o, true)) ≫ leave s o A' X' =
      leave s o A X ≫ ((exitObj T s o .fst ◁ f) ⊗ₘ (exitObj T s o .snd ◁ g))
  | .root, A, A', X, X', f, g => by
    simp only [leave, insMap, gap, exitObj]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    monoidal
  | .fst, A, A', X, X', f, g => by
    simp only [leave, insMap, gap, exitObj, tensorHom_def]
    monoidal
  | .snd, A, A', X, X', f, g => by
    simp only [leave, insMap, gap, exitObj, tensorHom_def]
    monoidal

/-- The family of one visit: the string enters across the leg `i`, makes the walk and leaves
across the leg `o`. -/
noncomputable def visitFamily (B : T.Braiding) (s : M) {i o : Leg}
    (w : Walk (i, true) (o, true)) :
    SplitFamily (exitObj T s o .root ⊗ entryObj T s i .root)
      (exitObj T s o .fst ⊗ entryObj T s i .fst) (exitObj T s o .snd ⊗ entryObj T s i .snd) where
  app A X := (α_ _ _ _).hom ≫
    exitObj T s o .root ◁ (enter s i A X ≫ (walkHom B (simpleObj T s) _ _ w).hom) ≫
      leave s o _ _ ≫ ((α_ _ _ A).inv ⊗ₘ (α_ _ _ X).inv)
  naturality {A A' X X'} f g := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
        ← Category.assoc (_ ◁ (f ⊗ₘ g)),
      enter_naturality, Category.assoc, walkHom_naturality]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% leave_naturality]
    simp only [tensorHom_comp_tensorHom, associator_inv_naturality_right]

end LatticeConjectures.Modular
