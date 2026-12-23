import Canon.HigherFusion.Condensation.Condenses
import Canon.Lemmas.HigherCat.EvaluationInvertible

/-!
# Condensations where the higher arrows are identities

In an n-uple simplicial space all of whose maps between levels are invertible a condensation
stays in one path component.  So in a category seen as an `(n + 1)`-category with identity higher
arrows a condensation is a retraction.

## Main results

* `HigherFusion.π₀_mk_objMap_eq_of_condensation`: the components of the two images of a
  condensation in such a space agree.
* `HigherFusion.retract_of_condenses_constantNerve`: a condensation in a category seen as an
  `(n + 1)`-category gives a retraction.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion

/-- A map to an n-uple space with invertible maps between levels sends the two ends of a
condensation to one path component. -/
theorem π₀_mk_objMap_eq_of_condensation : ∀ {n : ℕ} {W Z : NUpleSimplicialSpace.{u} n}
    (Φ : W ⟶ Z), (∀ {a b} (f : a ⟶ b), IsIso (Z.map f)) → ∀ {a b : W.Obj},
      Condensation W a b → SSet.π₀.mk (objMap Φ a) = SSet.π₀.mk (objMap Φ b)
  | 0, _, _, Φ, _, _, _, e => SSet.π₀.sound (SSet.Edge.map e (Φ.app _))
  | m + 1, W, Z, Φ, hZ, a, b, ⟨t, _⟩ => by
    let g := objMap (W.compFirst b a b) t
    let k : Fin (m + 1) → SimplexCategory := (consFunctor m).obj (⦋0⦌, zeroIndex m)
    let l : Fin (m + 1) → SimplexCategory := (consFunctor m).obj (⦋1⦌, zeroIndex m)
    let v (i : Fin 2) : k ⟶ l :=
      (consFunctor m).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 _) :
        ((⦋0⦌, zeroIndex m) : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex m))
    let d : l ⟶ k := (consFunctor m).map ((SimplexCategory.σ 0, 𝟙 _) :
        ((⦋1⦌, zeroIndex m) : SimplexCategory × (Fin m → SimplexCategory)) ⟶ (⦋0⦌, zeroIndex m))
    have hv : ∀ i, v i ≫ d = 𝟙 k := fun i => by
      refine ((consFunctor m).map_comp _ _).symm.trans ?_
      refine Eq.trans (congrArg _ ?_) ((consFunctor m).map_id _)
      exact Prod.ext (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ _)
        (Category.comp_id _)
    have hd := hZ d.op
    have e : Z.map (v 0).op = Z.map (v 1).op := by
      rw [← cancel_epi (Z.map d.op), ← Z.map_comp, ← Z.map_comp, ← op_comp, ← op_comp, hv, hv]
    have nat : ∀ {p q : Fin (m + 1) → SimplexCategory} (f : p ⟶ q) (z : (W.obj (op q)) _⦋0⦌),
        (Φ.app (op p)).app (op ⦋0⦌) ((W.map f.op).app (op ⦋0⦌) z) =
          (Z.map f.op).app (op ⦋0⦌) ((Φ.app (op q)).app (op ⦋0⦌) z) :=
      fun {_ _} f z => congrArg (fun φ => φ.app (op ⦋0⦌) z) (Φ.naturality f.op)
    have hs := congrArg (SSet.mapπ₀ (Φ.app (op k))) (W.π₀_mk_source_homSpaceFst b a _ g)
    have ht := congrArg (SSet.mapπ₀ (Φ.app (op k))) (W.π₀_mk_target_homSpaceFst b a _ g)
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, nat, nat] at hs ht
    have h := hs.symm.trans ((congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌)
      ((Φ.app (op l)).app (op ⦋0⦌) ((W.homSpaceFst b a _).app (op ⦋0⦌) g)))) e).trans ht)
    let g₀ : zeroIndex (m + 1) ⟶ k := fun i => SimplexCategory.const _ _ 0
    have back : ∀ p : Z.Obj,
        (Z.map g₀.op).app (op ⦋0⦌) ((Z.map (toZero k).op).app (op ⦋0⦌) p) = p := fun p => by
      refine (congrArg (fun φ => φ.app (op ⦋0⦌) p)
        (Z.map_comp (toZero k).op g₀.op).symm).trans ?_
      rw [← op_comp, hom_zeroIndex_ext (g₀ ≫ toZero k) (𝟙 _), op_id, Z.map_id]
      rfl
    have h' := congrArg (SSet.mapπ₀ (Z.map g₀.op)) h
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, back, back] at h'
    exact h'.symm

variable {C : Type u} [Category.{u} C]

/-- In a category seen as an `(n + 1)`-category a condensation is a retraction. -/
theorem retract_of_condenses_constantNerve {n : ℕ} {x y : C}
    (h : Condenses (((Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ nerve C) ⋙
        HigherCat.discrete)
      (show ComposableArrows C 0 from ComposableArrows.mk₀ x)
      (show ComposableArrows C 0 from ComposableArrows.mk₀ y)) :
    ∃ (f : x ⟶ y) (g : y ⟶ x), g ≫ f = 𝟙 y := by
  obtain ⟨⟨t, c⟩⟩ := h
  have heq : ∀ {S : Type u} {a b : (HigherCat.discrete.obj S) _⦋0⦌},
      SSet.π₀.mk a = SSet.π₀.mk b → a = b := fun e => congrArg (π₀DiscreteEquiv _) e
  let X : NUpleSimplicialSpace.{u} (n + 1) :=
    ((Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ nerve C) ⋙ HigherCat.discrete
  let x' : X.Obj := show ComposableArrows C 0 from ComposableArrows.mk₀ x
  let y' : X.Obj := show ComposableArrows C 0 from ComposableArrows.mk₀ y
  let Φ : X.homSpace y' y' ⟶ X.curry.obj (op ⦋1⦌) :=
    { app := fun k => X.homSpaceFst y' y' k.unop
      naturality := fun k k' g => X.map_comp_homSpaceFst y' y' g.unop }
  have hc := π₀_mk_objMap_eq_of_condensation Φ (fun {a b} f => by
      change IsIso (HigherCat.discrete.map ((nerve C).map (𝟙 (⦋1⦌ : SimplexCategory)).op))
      infer_instance) c
  let u : ComposableArrows C 2 := (X.compSpaceFst y' x' y' (zeroIndex n)).app (op ⦋0⦌) t
  have hh := (heq hc)
  have e₁ := congrArg (fun φ => φ.app (op ⦋0⦌) t)
    (X.compFirst_comp_homSpaceFst y' x' y' (zeroIndex n))
  have e₂ := congrArg (fun φ => φ.app (op ⦋0⦌) t)
    (X.compSecond_comp_homSpaceFst y' x' y' (zeroIndex n))
  have s₁ := heq
    (X.π₀_mk_source_homSpaceFst y' x' _ (objMap (X.compFirst y' x' y') t))
  have t₁ := heq
    (X.π₀_mk_target_homSpaceFst y' x' _ (objMap (X.compFirst y' x' y') t))
  have t₂ := heq
    (X.π₀_mk_target_homSpaceFst x' y' _ (objMap (X.compSecond y' x' y') t))
  erw [e₁] at s₁ t₁
  erw [e₂] at t₂
  have h₀ : u.obj 0 = y := congrArg (fun s : ComposableArrows C 0 => s.obj 0) s₁
  have h₁ : u.obj 1 = x := congrArg (fun s : ComposableArrows C 0 => s.obj 0) t₁
  have h₂ : u.obj 2 = y := congrArg (fun s : ComposableArrows C 0 => s.obj 0) t₂
  have hδ := ((congrArg (fun φ => φ.app (op ⦋0⦌) t)
    (X.compComposite_comp_homSpaceFst y' x' y' (zeroIndex n))).symm.trans
      (hh.trans (X.homSpaceFst_idHom y')))
  have hq := Functor.congr_hom hδ (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have h' : u.map' 0 2 = eqToHom (h₀.trans h₂.symm) := by
    refine hq.trans ?_
    change eqToHom _ ≫ 𝟙 y ≫ eqToHom _ = _
    rw [Category.id_comp]
    exact eqToHom_trans _ _
  refine ⟨eqToHom h₁.symm ≫ u.map' 1 2 ≫ eqToHom h₂, eqToHom h₀.symm ≫ u.map' 0 1 ≫ eqToHom h₁,
    ?_⟩
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (u.map' 0 1), ← u.map'_comp 0 1 2, h', eqToHom_trans, eqToHom_trans,
    eqToHom_refl]

end HigherFusion
