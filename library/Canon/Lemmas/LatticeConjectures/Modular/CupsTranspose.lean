import Canon.Lemmas.LatticeConjectures.Modular.PlanarBend
import Canon.Lemmas.LatticeConjectures.Modular.PointCorner

/-!
# Cups seen from across nested pairs

Nested pairs lead the points of a word to their partners in the reversed order. They turn the
adjoint of the cups of a matching of the word into the cups of the same matching seen from across,
on the mirrored word.

## Main results

* `LatticeConjectures.Modular.IsCups.transpose_nestedPairs`
-/

open CategoryTheory MonoidalCategory FusionTheory

universe w v u

namespace LatticeConjectures.Modular

section Generic

variable {α : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C] {obj : α → C}
  {j : α → α} {e : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (j a)}

variable (obj) in
/-- The object of a word with a point after it. -/
def snocIso (A : List α) (u : α) : wordObj obj (A ++ [u]) ≅ wordObj obj A ⊗ obj u :=
  appendIso obj A [u] ≪≫ whiskerLeftIso _ (ρ_ (obj u))

/-- A first point stays in front of a point after the word. -/
theorem snocIso_cons_inv (y : α) (A : List α) (u : α) :
    (snocIso obj (y :: A) u).inv = (α_ _ _ _).hom ≫ obj y ◁ (snocIso obj A u).inv := by
  change ((obj y ⊗ wordObj obj A) ◁ (ρ_ (obj u)).inv) ≫ (α_ _ _ _).hom ≫
    obj y ◁ (appendIso obj A [u]).inv = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp]
  rfl

/-- The nested pairs between a mirrored word and the word. -/
def nestedPairs (hj : Function.Involutive j) (e : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (j a)) :
    ∀ l : List α, 𝟙_ C ⟶ wordObj obj (mirrorWord j l) ⊗ wordObj obj l
  | [] => (λ_ (𝟙_ C)).inv
  | x :: m => nestedPairs hj e m ≫ wordObj obj (mirrorWord j m) ◁ ((λ_ _).inv ≫
      (e (j x) ≫ obj (j x) ◁ eqToHom (congrArg obj (hj x))) ▷ wordObj obj m ≫ (α_ _ _ _).hom) ≫
        (α_ _ _ _).inv ≫ (snocIso obj (mirrorWord j m) (j x)).inv ▷ wordObj obj (x :: m)

/-- A pair inserted between two words. -/
theorem insertion_between {u v : α} (hv : j u = v) (m : List α) : ∀ A : List α,
    Insertion j e u (A ++ m) ((A ++ [u]) ++ v :: m)
      ((appendIso obj A m).hom ≫ wordObj obj A ◁ ((λ_ _).inv ≫
        (e u ≫ obj u ◁ eqToHom (congrArg obj hv)) ▷ wordObj obj m ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫ (snocIso obj A u).inv ▷ wordObj obj (v :: m) ≫
            (appendIso obj (A ++ [u]) (v :: m)).inv)
  | [] => by
    subst hv
    have h : (appendIso obj [] m).hom ≫ wordObj obj [] ◁ ((λ_ _).inv ≫
        (e u ≫ obj u ◁ eqToHom (congrArg obj (rfl : j u = j u))) ▷ wordObj obj m ≫
          (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫ (snocIso obj [] u).inv ▷ wordObj obj (j u :: m) ≫
            (appendIso obj ([] ++ [u]) (j u :: m)).inv = insertPair j e u m := by
      simp only [snocIso, appendIso, insertPair, List.nil_append, eqToHom_refl, whiskerLeft_id,
        Category.comp_id, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, whiskerLeftIso_inv, wordObj]
      monoidal
    rw [h]
    exact .here m
  | y :: A => by
    have h : (appendIso obj (y :: A) m).hom ≫ wordObj obj (y :: A) ◁ ((λ_ _).inv ≫
        (e u ≫ obj u ◁ eqToHom (congrArg obj hv)) ▷ wordObj obj m ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫ (snocIso obj (y :: A) u).inv ▷ wordObj obj (v :: m) ≫
            (appendIso obj (y :: (A ++ [u])) (v :: m)).inv =
        obj y ◁ ((appendIso obj A m).hom ≫ wordObj obj A ◁ ((λ_ _).inv ≫
          (e u ≫ obj u ◁ eqToHom (congrArg obj hv)) ▷ wordObj obj m ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv ≫ (snocIso obj A u).inv ▷ wordObj obj (v :: m) ≫
              (appendIso obj (A ++ [u]) (v :: m)).inv) := by
      rw [snocIso_cons_inv, appendIso_cons_hom, appendIso_cons_inv]
      dsimp only [wordObj, List.cons_append]
      monoidal
    exact h.symm ▸ (insertion_between hv m A).cons y

/-- A pair inserted at the end of a word. -/
theorem insertion_after {u v : α} (hv : j u = v) : ∀ A : List α,
    Insertion j e u A ((A ++ [u]) ++ [v])
      ((ρ_ _).inv ≫ wordObj obj A ◁ (e u ≫ obj u ◁ eqToHom (congrArg obj hv)) ≫ (α_ _ _ _).inv ≫
        (snocIso obj A u).inv ▷ obj v ≫ (snocIso obj (A ++ [u]) v).inv)
  | [] => by
    subst hv
    have h : (ρ_ _).inv ≫
      wordObj obj [] ◁ (e u ≫ obj u ◁ eqToHom (congrArg obj (rfl : j u = j u))) ≫
        (α_ _ _ _).inv ≫ (snocIso obj [] u).inv ▷ obj (j u) ≫
          (snocIso obj ([] ++ [u]) (j u)).inv = insertPair j e u [] := by
      simp only [snocIso, appendIso, insertPair, List.nil_append, eqToHom_refl, whiskerLeft_id,
        Category.comp_id, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, wordObj]
      monoidal
    rw [h]
    exact .here []
  | y :: A => by
    have h : (ρ_ _).inv ≫ wordObj obj (y :: A) ◁ (e u ≫ obj u ◁ eqToHom (congrArg obj hv)) ≫
        (α_ _ _ _).inv ≫ (snocIso obj (y :: A) u).inv ▷ obj v ≫
          (snocIso obj (y :: (A ++ [u])) v).inv =
        obj y ◁ ((ρ_ _).inv ≫ wordObj obj A ◁ (e u ≫ obj u ◁ eqToHom (congrArg obj hv)) ≫
          (α_ _ _ _).inv ≫ (snocIso obj A u).inv ▷ obj v ≫
            (snocIso obj (A ++ [u]) v).inv) := by
      rw [snocIso_cons_inv, snocIso_cons_inv]
      dsimp only [wordObj, List.cons_append]
      monoidal
    exact h.symm ▸ (insertion_after hv A).cons y

/-- The nested pairs are the cups of a word after its mirror. -/
theorem isCups_nestedPairs (hj : Function.Involutive j) : ∀ l : List α,
    IsCups j e (mirrorWord j l ++ l)
      (nestedPairs hj e l ≫ (appendIso obj (mirrorWord j l) l).inv)
  | [] => by
    have h : nestedPairs hj e [] ≫ (appendIso obj (mirrorWord j []) []).inv = 𝟙 (𝟙_ C) :=
      (λ_ (𝟙_ C)).inv_hom_id
    rw [h]
    exact .nil
  | x :: m => by
    have h := (isCups_nestedPairs hj m).insert
      (insertion_between (e := e) (hj x) m (mirrorWord j m))
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h
    simpa only [nestedPairs, mirrorWord, Category.assoc] using h

/-- A step of nested pairs commutes with what has been bent so far. -/
theorem bend_step {M₀ M N₀ N A B W W₀ : C} (p : 𝟙_ C ⟶ A ⊗ B) (G : 𝟙_ C ⟶ M ⊗ W)
    (G₀ : 𝟙_ C ⟶ M₀ ⊗ W₀) (h : M₀ ⟶ M) (k : W ⟶ W₀) (hG : G ≫ M ◁ k = G₀ ≫ h ▷ W₀)
    (i : N ≅ M ⊗ A) (i₀ : N₀ ≅ M₀ ⊗ A) :
    (G ≫ M ◁ ((λ_ W).inv ≫ p ▷ W ≫ (α_ A B W).hom) ≫ (α_ M A _).inv ≫ i.inv ▷ (B ⊗ W)) ≫
        N ◁ (B ◁ k) =
      (G₀ ≫ M₀ ◁ ((λ_ W₀).inv ≫ p ▷ W₀ ≫ (α_ A B W₀).hom) ≫ (α_ M₀ A _).inv ≫
        i₀.inv ▷ (B ⊗ W₀)) ≫ (i₀.hom ≫ h ▷ A ≫ i.inv) ▷ (B ⊗ W₀) := by
  calc _ = (G ≫ M ◁ k) ≫ M ◁ ((λ_ W₀).inv ≫ p ▷ W₀ ≫ (α_ A B W₀).hom) ≫ (α_ M A _).inv ≫
        i.inv ▷ (B ⊗ W₀) := by
        simp only [Category.assoc, ← whisker_exchange, ← associator_inv_naturality_right_assoc,
          ← whiskerLeft_comp_assoc, insert_naturality]
    _ = _ := by
        rw [hG]
        simp only [Category.assoc, comp_whiskerRight, inv_hom_whiskerRight_assoc,
          ← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

/-- Two nested pairs closed by a cap make a pair. -/
theorem bend_pairs {M M₁ M₂ A B A' B' W : C} (p₁ : 𝟙_ C ⟶ A ⊗ B) (p₂ : 𝟙_ C ⟶ A' ⊗ B')
    (d : B' ⊗ B ⟶ 𝟙_ C) (s : 𝟙_ C ⟶ M ⊗ W) (i₁ : M ⊗ A ⟶ M₁) (i₂ : M₁ ⊗ A' ⟶ M₂) :
    ((s ≫ M ◁ ((λ_ W).inv ≫ p₁ ▷ W ≫ (α_ A B W).hom) ≫ (α_ M A _).inv ≫ i₁ ▷ (B ⊗ W)) ≫
        M₁ ◁ ((λ_ _).inv ≫ p₂ ▷ (B ⊗ W) ≫ (α_ A' B' _).hom) ≫ (α_ M₁ A' _).inv ≫
          i₂ ▷ (B' ⊗ B ⊗ W)) ≫ M₂ ◁ ((α_ B' B W).inv ≫ d ▷ W ≫ (λ_ W).hom) =
      s ≫ ((ρ_ M).inv ≫ M ◁ (p₁ ≫ A ◁ ((λ_ B).inv ≫ p₂ ▷ B ≫ (α_ A' B' B).hom ≫ A' ◁ d ≫
        (ρ_ A').hom)) ≫ (α_ M A A').inv ≫ i₁ ▷ A' ≫ i₂) ▷ W := by
  simp only [Category.assoc, ← whisker_exchange, ← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc]
  monoidal

/-- A zigzag straightens after a morphism. -/
theorem comp_zigzag {A B B' : C} (c : 𝟙_ C ⟶ A ⊗ B) (η : 𝟙_ C ⟶ B ⊗ B') (d : B' ⊗ B ⟶ 𝟙_ C)
    (h : η ▷ B ≫ (α_ _ _ _).hom ≫ B ◁ d = (λ_ B).hom ≫ (ρ_ B).inv) :
    c ≫ A ◁ ((λ_ B).inv ≫ η ▷ B ≫ (α_ B B' B).hom ≫ B ◁ d ≫ (ρ_ B).hom) = c := by
  rw [reassoc_of% h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]

end Generic

section Fusion

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type w}
  {pt : α → M × Bool}

/-- Two nested pairs and the adjoint of a pair make the pair seen from across. -/
theorem cup_cup_adjointHom_cup (p q q' p' : M × Bool) (hq : q = opposite p)
    (hq' : q' = opposite p) (hp' : p' = p) (e₁ : opposite p = q) (e₂ : opposite p' = q)
    (e₃ : opposite q' = p) (e₄ : opposite p' = q') :
    (cup p' ≫ pointObj T p' ◁ eqToHom (congrArg (pointObj T) e₂)) ≫
        pointObj T p' ◁ ((λ_ (pointObj T q)).inv ≫
          (cup q' ≫ pointObj T q' ◁ eqToHom (congrArg (pointObj T) e₃)) ▷ pointObj T q ≫
            (α_ _ _ _).hom ≫ pointObj T q' ◁
              adjointHom (cup p ≫ pointObj T p ◁ eqToHom (congrArg (pointObj T) e₁)) ≫
                (ρ_ _).hom) =
      cup p' ≫ pointObj T p' ◁ eqToHom (congrArg (pointObj T) e₄) := by
  subst q q' p'
  obtain ⟨s, _ | _⟩ := p
  all_goals
    simp only [eqToHom_refl, whiskerLeft_id, Category.comp_id]
  · rw [show adjointHom (cup (T := T) (s, false)) = endCap T (opposite (s, false)) from
      adjointHom_adjointHom _]
    exact comp_zigzag _ _ _ (cup_endCap_zigzag (T := T) (opposite (s, false)))
  · exact comp_zigzag _ _ _ (cup_endCap_zigzag (T := T) (opposite (s, true)))

variable {j τ : α → α} (hj : ∀ a, pt (j a) = opposite (pt a))
  (hτ : ∀ a, pt (τ a) = opposite (pt a))

include hj hτ in
omit [Fintype M] [DecidableEq M] in
/-- The points of the matching seen from across are partners. -/
theorem pt_transpose (a : α) : pt (j (τ (j a))) = opposite (pt a) := by
  rw [hj, hτ, hj]
  rcases pt a with ⟨s, _ | _⟩ <;> rfl

variable (hj' : Function.Involutive j) (hτ' : Function.Involutive τ)

include hτ' in
/-- An inserted pair, bent, is a pair inserted in the mirrored word. -/
theorem Insertion.exists_transpose {a : α} {l₀ l : List α}
    {h : pointsObj T pt l₀ ⟶ pointsObj T pt l}
    (hi : Insertion (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) a l₀ l h) :
    ∃ b h', Insertion (obj := fun a => pointObj T (pt a)) (fun a => j (τ (j a)))
        (cupAt (pt_transpose hj hτ)) b (mirrorWord j l₀) (mirrorWord j l) h' ∧
      nestedPairs hj' (cupAt hj) l ≫ pointsObj T pt (mirrorWord j l) ◁ adjointHom h =
        nestedPairs hj' (cupAt hj) l₀ ≫ h' ▷ pointsObj T pt l₀ := by
  induction hi with
  | here l₀ =>
    have hv : j (τ (j (j (τ a)))) = j a := by rw [hj', hτ']
    refine ⟨j (τ a), _, insertion_after (e := cupAt (pt_transpose hj hτ))
      (j := fun a => j (τ (j a))) hv (mirrorWord j l₀), ?_⟩
    have hc : adjointHom (insertPair (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) a l₀) =
        (α_ _ _ _).inv ≫ adjointHom (cupAt (T := T) hτ a) ▷ pointsObj T pt l₀ ≫ (λ_ _).hom := by
      rw [insertPair, adjointHom_comp, adjointHom_comp, adjointHom_whiskerRight,
        adjointHom_leftUnitor_inv, adjointHom_associator_hom, Category.assoc]
    rw [hc]
    refine (bend_pairs (cupAt hj (j (τ a)) ≫ _ ◁ eqToHom (congrArg (fun a => pointObj T (pt a))
      (hj' (τ a)))) (cupAt hj (j a) ≫ _ ◁ eqToHom (congrArg (fun a => pointObj T (pt a)) (hj' a)))
      (adjointHom (cupAt hτ a)) (nestedPairs hj' (cupAt hj) l₀)
      (snocIso (fun a => pointObj T (pt a)) (mirrorWord j l₀) (j (τ a))).inv
      (snocIso (fun a => pointObj T (pt a)) (mirrorWord j l₀ ++ [j (τ a)]) (j a)).inv).trans ?_
    have key := cup_cup_adjointHom_cup (T := T) (pt a) (pt (τ a)) (pt (j a)) (pt (j (τ a)))
      (hτ a) (hj a) (by rw [hj, hτ]; rcases pt a with ⟨s, _ | _⟩ <;> rfl) (hτ a).symm
      ((hj (j (τ a))).symm.trans (congrArg pt (hj' (τ a))))
      ((hj (j a)).symm.trans (congrArg pt (hj' a)))
      ((pt_transpose hj hτ (j (τ a))).symm.trans (congrArg pt hv))
    simp only [cupAt, Category.assoc, ← whiskerLeft_comp, eqToHom_trans] at key ⊢
    rw [key]
    rfl
  | @cons x l₀ l k _ ih =>
    obtain ⟨b, k', hk', heq⟩ := ih
    refine ⟨b, (snocIso (fun a => pointObj T (pt a)) (mirrorWord j l₀) (j x)).hom ≫
      k' ▷ pointObj T (pt (j x)) ≫
        (snocIso (fun a => pointObj T (pt a)) (mirrorWord j l) (j x)).inv, ?_, ?_⟩
    · have e : Modular.onPrefix k' [j x] =
          (snocIso (fun a => pointObj T (pt a)) (mirrorWord j l₀) (j x)).hom ≫
            k' ▷ pointObj T (pt (j x)) ≫
              (snocIso (fun a => pointObj T (pt a)) (mirrorWord j l) (j x)).inv := by
        simp only [Modular.onPrefix, snocIso, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
          whiskerLeftIso_inv, Category.assoc, wordObj]
        rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc]
        simp
      have h2 := hk'.onPrefix [j x]
      rw [e] at h2
      exact h2
    · rw [adjointHom_whiskerLeft]
      exact bend_step _ _ _ k' (adjointHom k) heq
        (snocIso (fun a => pointObj T (pt a)) (mirrorWord j l) (j x))
        (snocIso (fun a => pointObj T (pt a)) (mirrorWord j l₀) (j x))

include hj' hτ' in
/-- **The transpose of cups.** The adjoint of the cups of a matching, bent round by the nested
pairs of its word, is the cups of the matching seen from across; the word may repeat points. -/
theorem IsCups.transpose_nestedPairs {l : List α} {f : 𝟙_ T.Obj ⟶ pointsObj T pt l}
    (hf : IsCups (obj := fun a => pointObj T (pt a)) τ (cupAt hτ) l f) :
    IsCups (obj := fun a => pointObj T (pt a)) (fun a => j (τ (j a)))
      (cupAt (pt_transpose hj hτ)) (mirrorWord j l)
      (nestedPairs hj' (cupAt hj) l ≫
        pointsObj T pt (mirrorWord j l) ◁ adjointHom f ≫ (ρ_ _).hom) := by
  refine IsCups.induction_insertion (P := fun l f => IsCups (obj := fun a => pointObj T (pt a))
    (fun a => j (τ (j a))) (cupAt (pt_transpose hj hτ)) (mirrorWord j l)
    (nestedPairs hj' (cupAt hj) l ≫
      pointsObj T pt (mirrorWord j l) ◁ adjointHom f ≫ (ρ_ _).hom)) ?_
    (fun {a l₀ l f h} _ hi ih => ?_) hf
  · have h : nestedPairs hj' (cupAt (T := T) hj) [] ≫
        pointsObj T pt (mirrorWord j []) ◁ adjointHom (𝟙 (𝟙_ T.Obj)) ≫
          (ρ_ (pointsObj T pt (mirrorWord j []))).hom = 𝟙 (𝟙_ T.Obj) := by
      change (λ_ (𝟙_ T.Obj)).inv ≫ 𝟙_ T.Obj ◁ adjointHom (𝟙 (𝟙_ T.Obj)) ≫
        (ρ_ (𝟙_ T.Obj)).hom = _
      rw [adjointHom_id, whiskerLeft_id, Category.id_comp, ← unitors_equal, Iso.inv_hom_id]
    rw [h]
    exact .nil
  · obtain ⟨b, h', hi', heq⟩ := hi.exists_transpose hj hτ hj' hτ'
    rw [adjointHom_comp, whiskerLeft_comp, Category.assoc, ← Category.assoc, heq,
      Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    simpa only [Category.assoc] using ih.insert hi'

end Fusion

end LatticeConjectures.Modular
