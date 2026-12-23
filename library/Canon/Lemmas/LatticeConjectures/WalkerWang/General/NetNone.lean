import Canon.Lemmas.LatticeConjectures.Modular.GroundTrace
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetProduct

/-!
# The net of no curves

Without selected curves the bundle on each edge is empty and the open vertex of each root is that
of empty strings, so the operator of the net is the projection onto the admissible configurations.

## Main results

* `LatticeConjectures.Modular.openVertex_tensorUnit`: the open vertex of six empty sides.
* `LatticeConjectures.Modular.netOperator_none`.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

section Sheeted

universe v w

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- An open vertex whose six sides are empty creates nothing. -/
theorem openVertex_tensorUnit (a b : C) :
    openVertex (R := 𝟙_ (C × C)) (K₀ := 𝟙_ (C × C)) (A := 𝟙_ (C × C)) (K₁ := 𝟙_ (C × C))
      (B := 𝟙_ (C × C)) (K₂ := 𝟙_ (C × C))
      ((λ_ (𝟙_ (C × C))).inv ≫ _ ◁ ((λ_ (𝟙_ (C × C))).inv ≫ _ ◁ ((λ_ (𝟙_ (C × C))).inv ≫ _ ◁
        ((λ_ (𝟙_ (C × C))).inv ≫ _ ◁ (λ_ (𝟙_ (C × C))).inv))))
      (η (tensor C)) (η (tensor C)) (η (tensor C)) a b =
    (λ_ (a ⊗ b)).inv ≫ ε (tensor C) ▷ _ ≫ (tensor C).obj (𝟙_ (C × C)) ◁
      (((λ_ a).inv ≫ ε (tensor C) ▷ a) ⊗ₘ ((λ_ b).inv ≫ ε (tensor C) ▷ b)) := by
  have hinv : ∀ X : C × C, (λ_ X).inv = ((λ_ X.1).inv, (λ_ X.2).inv) := fun _ => rfl
  simp only [openVertex, create, split, vertexBody, capFirst, capLast, passFirst, half,
    tensor_obj, tensor_map, tensor_ε, tensor_η, tensor_δ, tensorδ, prodMonoidal_tensorUnit,
    prodMonoidal_tensorObj, hinv,
    prodMonoidal_whiskerLeft, prod_comp, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
    whiskerRightIso_hom, braiding_tensorUnit_left,
    braiding_inv_tensorUnit_right,
    BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_inv]
  monoidal
end Sheeted

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

section Word
variable {α : Type*} {pt : α → M × Bool} {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- The cups of the empty word. -/
theorem wordCups_nil : wordCups hσ ([] : List α) = 𝟙 (𝟙_ T.Obj) :=
  IsCups.unique (obj := fun a => pointObj T (pt a)) (σ := σ) (cup := cupAt hσ) List.nodup_nil
      IsCups.nil (isCups_wordCups hσ ⟨_, IsCups.nil⟩)

end Word

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
variable {P : Type*} (L : PlaquetteCurves Γ P) (lab : P → M) (B : T.Braiding)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- No curve selects no point. -/
theorem selectPoints_none (l : List (Γ.SidePoint L.mid L.corner)) :
    selectPoints L (fun _ => false) l = [] :=
  List.filter_eq_nil_iff.2 fun _ _ => Bool.false_ne_true

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Without curves the bundles are empty. -/
theorem netBundle_none (dir : E → D) (e : E) :
    netBundle L (fun _ => false) dir T lab e = 𝟙_ T.Obj ⊗ 𝟙_ T.Obj := by
  simp only [netBundle, sheetPair, bundleWord, selectPoints_none]
  rfl

/-- The change from the empty strings to the bundle of no curves. -/
noncomputable def noneBundleMap (dir : E → D) (e : E) :
    𝟙_ T.Obj ⟶ netBundle L (fun _ => false) dir T lab e :=
  (λ_ _).inv ≫ eqToHom (netBundle_none L lab dir e).symm

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Without curves the family of a root is that of empty strings. -/
theorem netFamily_none_app (dir : E → D) (r : D) (out : Bool) (A A' : T.Obj) :
    noneBundleMap L lab dir (Γ.edge r) ▷ (A ⊗ A') ≫
        (netFamily L (fun _ => false) dir lab B r out).app A A' =
      unitFamily.app A A' ≫ ((noneBundleMap L lab dir (Γ.edge (Γ.firstLeg dir r)) ▷ A) ⊗ₘ
        (noneBundleMap L lab dir (Γ.edge (Γ.secondLeg dir r)) ▷ A')) := by
  let := B.braidedCategory
  let sh : (Fin 3 → List (Γ.SidePoint L.mid L.corner)) → Fin 3 → Bool →
      List (Γ.SidePoint L.mid L.corner) := fun k i top => bif top then (k i).map joinPoint else k i
  have key : ∀ (wR wA wB : Bool → List (Γ.SidePoint L.mid L.corner))
      (k : Fin 3 → List (Γ.SidePoint L.mid L.corner)),
      wR = (fun _ => []) → wA = (fun _ => []) → wB = (fun _ => []) → k = (fun _ => []) →
      ∀ (eR : 𝟙_ T.Obj ⊗ 𝟙_ T.Obj = (tensor T.Obj).obj (sheetPair L T lab wR))
        (eA : 𝟙_ T.Obj ⊗ 𝟙_ T.Obj = (tensor T.Obj).obj (sheetPair L T lab wA))
        (eB : 𝟙_ T.Obj ⊗ 𝟙_ T.Obj = (tensor T.Obj).obj (sheetPair L T lab wB)),
      ((λ_ _).inv ≫ eqToHom eR) ▷ (A ⊗ A') ≫
        (openFamily B ((tensor T.Obj).obj (sheetPair L T lab wR))
          (bundleCap (pointLabel_joinPoint (L := L) lab) B wR)
          (R := sheetPair L T lab fun top => ((wR top).map joinPoint).reverse)
          (K₀ := sheetPair L T lab (sh k 0)) (A := sheetPair L T lab wA)
          (K₁ := sheetPair L T lab (sh k 1)) (B' := sheetPair L T lab wB)
          (K₂ := sheetPair L T lab (sh k 2))
          (wordCups (pointLabel_vertexChord lab out) (((wR false).map joinPoint).reverse ++
              (sh k 0 false ++ (wA false ++ (sh k 1 false ++ (wB false ++ sh k 2 false))))) ≫
              sixSplit _ _ _ _ _ _ _,
            wordCups (pointLabel_vertexChord lab out) (((wR true).map joinPoint).reverse ++
              (sh k 0 true ++ (wA true ++ (sh k 1 true ++ (wB true ++ sh k 2 true))))) ≫
              sixSplit _ _ _ _ _ _ _)
          (rimCap (pointLabel_joinPoint (L := L) lab) B (k 0))
          (rimCap (pointLabel_joinPoint (L := L) lab) B (k 1))
          (rimCap (pointLabel_joinPoint (L := L) lab) B (k 2))).app A A' =
      unitFamily.app A A' ≫ ((((λ_ _).inv ≫ eqToHom eA) ▷ A) ⊗ₘ
          (((λ_ _).inv ≫ eqToHom eB) ▷ A')) := by
    rintro _ _ _ _ rfl rfl rfl rfl eR eA eB
    have hn : (wordCups (T := T) (pointLabel_vertexChord (L := L) lab out) [] ≫
          sixSplit (fun x => pointObj T (pointLabel L lab x)) [] [] [] [] [] [],
        wordCups (T := T) (pointLabel_vertexChord (L := L) lab out) [] ≫
          sixSplit (fun x => pointObj T (pointLabel L lab x)) [] [] [] [] [] []) =
        ((λ_ (𝟙_ (T.Obj × T.Obj))).inv ≫ _ ◁ ((λ_ (𝟙_ (T.Obj × T.Obj))).inv ≫ _ ◁
          ((λ_ (𝟙_ (T.Obj × T.Obj))).inv ≫ _ ◁ ((λ_ (𝟙_ (T.Obj × T.Obj))).inv ≫ _ ◁
            (λ_ (𝟙_ (T.Obj × T.Obj))).inv)))) := by
      rw [wordCups_nil]
      refine Prod.ext ?_ ?_ <;> exact Category.id_comp _
    have h := openVertex_tensorUnit (C := T.Obj) A A'
    rw [← hn] at h
    simp only [openFamily, unitFamily]
    refine (congrArg (fun f => _ ≫ _ ◁ f ≫ _) h).trans ?_
    simp only [bundleCap, nestedCap, eqToHom_refl, tensor_obj, tensor_map, tensor_ε, tensor_η,
        tensor_μ,
      tensorμ, prodMonoidal_tensorUnit, braiding_tensorUnit_left, sheetPair, pointsObj, wordObj]
    monoidal
  exact key (bundleWord L (fun _ => false) dir (Γ.edge r))
    (bundleWord L (fun _ => false) dir (Γ.edge (Γ.firstLeg dir r)))
    (bundleWord L (fun _ => false) dir (Γ.edge (Γ.secondLeg dir r)))
    (cornerWord L (fun _ => false) r out) (funext fun _ => selectPoints_none L _)
        (funext fun _ => selectPoints_none L _)
    (funext fun _ => selectPoints_none L _) (funext fun _ => selectPoints_none L _) _ _ _

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The change to the bundle of no curves is unitary. -/
theorem noneBundleMap_comp_adjointHom (dir : E → D) (e : E) :
    noneBundleMap (T := T) L lab dir e ≫ adjointHom (noneBundleMap L lab dir e) = 𝟙 _ ∧
      adjointHom (noneBundleMap (T := T) L lab dir e) ≫ noneBundleMap L lab dir e = 𝟙 _ := by
  have h : ∀ {X : T.Obj} (h : 𝟙_ T.Obj ⊗ 𝟙_ T.Obj = X),
      ((λ_ (𝟙_ T.Obj)).inv ≫ eqToHom h) ≫ adjointHom ((λ_ (𝟙_ T.Obj)).inv ≫ eqToHom h) = 𝟙 _ ∧
      adjointHom ((λ_ (𝟙_ T.Obj)).inv ≫ eqToHom h) ≫ (λ_ (𝟙_ T.Obj)).inv ≫ eqToHom h = 𝟙 _ := by
    rintro _ rfl
    simp only [eqToHom_refl, Category.comp_id, adjointHom_leftUnitor_inv, Iso.inv_hom_id,
      Iso.hom_inv_id, and_self]
  exact h _

/-- **No curves.** The net of no curves is the projection onto the admissible configurations. -/
theorem netOperator_none (hΓ : Γ.IsTrivalent) (b : {dir : E → D // Γ.IsBranching dir}) :
    (netOperator L (fun _ => false) lab B b).toLinearMap = admissibleProjection T b := by
  refine Eq.trans (congrArg ContinuousLinearMap.toLinearMap (Eq.symm ?_))
    (networkOperator_unit (b := b) hΓ
      (K := fun r => if b.1 (Γ.edge r) = r then unitFamily.mirror.kernel else unitFamily.kernel)
      fun _ _ => rfl)
  exact networkOperator_eq_of_intertwines hΓ (fun _ => unitFamily)
    (fun r => netFamily L _ b.1 lab B r (decide (b.1 (Γ.edge r) = r)))
    (noneBundleMap L lab b.1) (fun e => (noneBundleMap_comp_adjointHom L lab b.1 e).1)
    (fun e => (noneBundleMap_comp_adjointHom L lab b.1 e).2) (fun _ _ => rfl)
    (fun r _ => netKernels_eq_ite L _ lab B r) fun r _ => netFamily_none_app L lab B b.1 r _

end LatticeConjectures.Modular
