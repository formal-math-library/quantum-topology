import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.CommutativeModules.Values
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.TrivialAlgebraMap

/-!
# The unit of a commutative algebra in modules

Let `B` be a commutative algebra.  A module over `B` has values at the semi-inert maps out of a
pointed set.  At the map from the pointed set without other points an algebra in modules over `B`
has the value `B`, and this map leads to all others.  So `B` maps to every algebra in its modules.
For every map from `B` to an algebra the values form a square with this unit, in which the two other
sides are constant.

## Main definitions and results

* `InfinityCat.commutativeModules.unitSquare`: the square, with its four sides.
* `InfinityCat.commutativeModules.exists_map_regularAlgebra`: `B` maps to every algebra in its
  modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace InfinityCat.commutativeModules

/-- A semi-inert map with its source replaced by the pointed set without other points. -/
def emptySource : FinPtd.SemiInertArrow.{u} ⥤ FinPtd.SemiInertArrow.{u} where
  obj s := FinPtd.SemiInertArrow.mk (isInitialZero.to s.obj.right) fun (i : Fin 0) => i.elim0
  map r := ObjectProperty.homMk (Arrow.homMk (𝟙 _) r.hom.right (isInitialZero.hom_ext _ _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- It leads to the semi-inert map. -/
def toArrows : emptySource.{u} ⟶ 𝟭 _ where
  app _ := ObjectProperty.homMk (Arrow.homMk (isInitialZero.to _) (𝟙 _) (isInitialZero.hom_ext _ _))
  naturality _ _ _ := ObjectProperty.hom_ext _ (CommaMorphism.ext (isInitialZero.hom_ext _ _)
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The contraction of the sources of semi-inert maps. -/
def contractSources : semiInertArrows.{u} ⊗ Δ[1] ⟶ semiInertArrows.{u} :=
  nerveHomotopy toArrows

/-- It keeps the targets. -/
theorem contractSources_target :
    contractSources ≫ semiInertArrows.target = fst _ _ ≫ semiInertArrows.target.{u} :=
  (nerveHomotopy_comp_nerveMap_eq_whiskerRight toArrows _).trans (nerveHomotopy_id _)

/-- It contracts the sources. -/
theorem contractSources_source : contractSources ≫ semiInertArrows.source =
    semiInertArrows.source.{u} ▷ Δ[1] ≫ initialContraction isInitialZero :=
  (nerveHomotopy_comp_nerveMap_eq_whiskerRight toArrows _).trans
    (nerveMap_whiskerRight_nerveHomotopy (ObjectProperty.ι
      (fun f : Arrow FinPtd.{u} => FinPtd.IsSemiInert f.hom) ⋙ Arrow.leftFunc)
        ({ app := isInitialZero.to, naturality := fun _ _ _ => isInitialZero.hom_ext _ _ } :
          (Functor.const FinPtd.{u}).obj (FinPtd.of 0) ⟶ 𝟭 _)).symm

/-- It ends at the semi-inert maps. -/
theorem ι₁_contractSources : ι₁ ≫ contractSources = 𝟙 semiInertArrows.{u} :=
  (ι₁_nerveHomotopy _).trans (by ext; rfl)

/-- It starts at null maps. -/
theorem ι₀_contractSources_mem {Δ : SimplexCategoryᵒᵖ} (s : semiInertArrows.{u}.obj Δ) :
    (ι₀ ≫ contractSources).app Δ s ∈ semiInertArrows.null.obj Δ := by
  have h : ι₀ ≫ contractSources = nerveMap emptySource := ι₀_nerveHomotopy _
  rw [h]
  exact fun _ (i : Fin 0) => i.elim0

/-- It keeps the null maps. -/
theorem contractSources_mem {Δ : SimplexCategoryᵒᵖ} {s : semiInertArrows.{u}.obj Δ}
    (hs : s ∈ semiInertArrows.null.obj Δ) (t : (Δ[1] : SSet.{u}).obj Δ) :
    contractSources.app Δ (s, t) ∈ semiInertArrows.null.obj Δ := by
  have h (b : Fin 2) (r : FinPtd.SemiInertArrow.{u}) (hr : FinPtd.IsNull r.obj.hom) :
      FinPtd.IsNull ((transformationFunctor toArrows).obj (b, r)).obj.hom := by
    fin_cases b
    · exact fun (i : Fin 0) => i.elim0
    · exact hr
  exact fun i => h _ _ (hs i)

/-- The maps from the pointed set without other points to the pointed sets, and the identities. -/
def unitArrows : NFin.{u} ⊗ Δ[1] ⟶ semiInertArrows.{u} :=
  semiInertArrows.diagonal ▷ Δ[1] ≫ contractSources

/-- The sources are contracted. -/
theorem unitArrows_source :
    unitArrows ≫ semiInertArrows.source = initialContraction isInitialZero.{u} :=
  congrArg (semiInertArrows.diagonal ▷ Δ[1] ≫ ·) contractSources_source

/-- The targets are the pointed sets. -/
theorem unitArrows_target : unitArrows ≫ semiInertArrows.target = fst NFin.{u} _ := by
  rw [unitArrows, Category.assoc, contractSources_target, whiskerRight_fst_assoc]
  rfl

/-- They end at the identities. -/
theorem ι₁_unitArrows : ι₁ ≫ unitArrows = semiInertArrows.diagonal.{u} := by
  rw [unitArrows, reassoc_of% ι₁_comp semiInertArrows.diagonal.{u}, ι₁_contractSources,
    Category.comp_id]

/-- They start at null maps. -/
theorem ι₀_unitArrows_mem {Δ : SimplexCategoryᵒᵖ} (s : NFin.{u}.obj Δ) :
    (ι₀ ≫ unitArrows).app Δ s ∈ semiInertArrows.null.obj Δ := by
  rw [unitArrows, reassoc_of% ι₀_comp semiInertArrows.diagonal.{u}]
  exact ι₀_contractSources_mem _

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The values at null maps are those of `B`. -/
theorem value_eq_algebraSection {m : SimplexCategoryᵒᵖ}
    (x : (commutativeModulesOver q B : SSet.{u}).obj m) (s : semiInertArrows.{u}.obj m)
    (hs : s ∈ semiInertArrows.null.obj m) (h) : value x.1 s h =
      (algebraSection q B).app m (semiInertArrows.target.app m s) := by
  refine (value_of_mem_null x.1 s hs h).trans ?_
  have e : (toAlgebras q).app m x.1 =
      (SSet.const B : (commutativeModulesOver q B : SSet.{u}) ⟶ _).app m x :=
    congrArg (fun φ : (commutativeModulesOver q B : SSet.{u}) ⟶ _ => φ.app m x) (fibre_ι_comp _ _)
  rw [e]
  rfl

/-- Families of modules over `B` are equal if their pointed sets and values are. -/
theorem hom_ext_of_value {K : SSet.{u}} {φ ψ : K ⟶ (commutativeModulesOver q B : SSet.{u})}
    (h : φ ≫ commutativeModulesOver.proj q B = ψ ≫ commutativeModulesOver.proj q B)
    (h' : ∀ m (x : K.obj m) s hx hy, value (φ.app m x).1 s hx = value (ψ.app m x).1 s hy) :
    φ = ψ := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
  refine eq_of_value_eq (congrArg (fun φ : K ⟶ NFin.{u} => φ.app m x) h) ?_ fun k α s hx hy => ?_
  · have e (y : (commutativeModulesOver q B : SSet.{u}).obj m) :=
      congrArg (fun φ : (commutativeModulesOver q B : SSet.{u}) ⟶ _ => φ.app m y)
        (fibre_ι_comp (toAlgebras q) B)
    exact (e (φ.app m x)).trans (e (ψ.app m x)).symm
  · have e₁ : (commutativeModules q).map α (φ.app m x).1 = (φ.app k (K.map α x)).1 :=
      (NatTrans.naturality_apply (φ ≫ (commutativeModulesOver q B).ι) α x).symm
    have e₂ : (commutativeModules q).map α (ψ.app m x).1 = (ψ.app k (K.map α x)).1 :=
      (NatTrans.naturality_apply (ψ ≫ (commutativeModulesOver q B).ι) α x).symm
    exact (value_congr e₁ rfl _).trans ((h' k _ s _ (e₂ ▸ hy)).trans (value_congr e₂ rfl _).symm)

section Square

variable {G : NFin.{u} ⊗ Δ[1] ⟶ (commutativeModulesOver q B : SSet.{u})}
  (hG : G ≫ commutativeModulesOver.proj q B = fst _ _)

include hG in
/-- The unit arrows start at the pointed sets of the modules. -/
theorem unitSquare_comp : (initialContraction isInitialZero ▷ Δ[1] ≫ G ≫
    (commutativeModulesOver q B).ι) ≫ toFinPointed q =
      (fst _ _ ≫ unitArrows) ≫ semiInertArrows.source :=
  (congrArg (initialContraction isInitialZero ▷ Δ[1] ≫ ·) hG).trans
    ((whiskerRight_fst _ _).trans (congrArg (fst _ _ ≫ ·) unitArrows_source.symm))

/-- **The square of a map of algebras**: the values at the unit arrows of the modules of `G`. -/
def unitSquare : (NFin.{u} ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
  valueMap q _ _ (unitSquare_comp hG)

/-- If `G` starts at `B`, then the first side is `B`. -/
theorem ι₀_unitSquare (h : ι₀ ≫ G = regularAlgebra q B) :
    ι₀ ≫ unitSquare hG = fst _ _ ≫ algebraSection q B := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h₁ : G.app m (ι₀.app m ((initialContraction isInitialZero).app m x)) =
      (regularAlgebra q B).app m ((initialContraction isInitialZero).app m x) :=
    congrArg (fun φ : NFin.{u} ⟶ _ => φ.app m _) h
  exact (value_congr (congrArg Subtype.val h₁) rfl _).trans (congrArg (fun φ : NFin.{u} ⊗ Δ[1] ⟶
    NFin.{u} => (algebraSection q B).app m (φ.app m x)) unitArrows_target)

/-- The second side is `B`, as the unit arrows start at null maps. -/
theorem ι₀_whiskerRight_unitSquare :
    ι₀ ▷ Δ[1] ≫ unitSquare hG = fst _ _ ≫ algebraSection q B := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (value_eq_algebraSection _ _ (ι₀_unitArrows_mem x.1) _).trans ?_
  exact congrArg (fun φ : NFin.{u} ⊗ Δ[1] ⟶ NFin.{u} => (algebraSection q B).app m
    (φ.app m (ι₀.app m x.1))) unitArrows_target

/-- The third side is `G`. -/
theorem ι₁_whiskerRight_unitSquare :
    ι₁ ▷ Δ[1] ≫ unitSquare hG = G ≫ (commutativeModulesOver q B).ι ≫ forget q := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h₁ : (initialContraction isInitialZero).app m (ι₁.app m x.1) = x.1 :=
    congrArg (fun φ : NFin.{u} ⟶ _ => φ.app m x.1) (ι₁_initialContraction isInitialZero)
  have h₂ : unitArrows.app m (ι₁.app m x.1) =
      semiInertArrows.diagonal.app m ((toFinPointed q).app m (G.app m x).1) :=
    (congrArg (fun φ : NFin.{u} ⟶ _ => φ.app m x.1) ι₁_unitArrows).trans
      (congrArg (semiInertArrows.diagonal.app m)
        (congrArg (fun φ : NFin.{u} ⊗ Δ[1] ⟶ _ => φ.app m x) hG).symm)
  exact value_congr (congrArg (fun y => (G.app m (y, x.2)).1) h₁) h₂ _

/-- The last side depends on the end of `G` only. -/
theorem ι₁_unitSquare {G' : NFin.{u} ⊗ Δ[1] ⟶ (commutativeModulesOver q B : SSet.{u})}
    (hG' : G' ≫ commutativeModulesOver.proj q B = fst _ _) (h : ι₁ ≫ G = ι₁ ≫ G') :
    ι₁ ≫ unitSquare hG = ι₁ ≫ unitSquare hG' :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => value_congr
    (congrArg (fun φ : NFin.{u} ⟶ (commutativeModulesOver q B : SSet.{u}) =>
      (φ.app m ((initialContraction isInitialZero).app m x)).1) h) rfl _

end Square

section Path

variable {H : NFin.{u} ⟶ (commutativeModulesOver q B : SSet.{u})}
  (hH : H ≫ commutativeModulesOver.proj q B = 𝟙 _)

include hH in
/-- The semi-inert maps start at the pointed sets of the modules at their sources. -/
theorem allValues_comp : (semiInertArrows.source ≫ H ≫ (commutativeModulesOver q B).ι) ≫
    toFinPointed q = 𝟙 _ ≫ semiInertArrows.source :=
  congrArg (semiInertArrows.source ≫ ·) hH

/-- The values of an algebra in modules at all semi-inert maps. -/
def allValues : semiInertArrows.{u} ⟶ C :=
  valueMap q _ _ (allValues_comp hH)

/-- The values of the modules between `B` and the algebra. -/
def pathValues : (matchedPairs (fst NFin.{u} Δ[1]) semiInertArrows.source : SSet.{u}) ⟶ C :=
  (matchedPairs _ _).ι ≫ lift (snd _ _) (fst _ _ ≫ snd _ _) ≫ contractSources ≫ allValues hH

/-- They lie over the targets. -/
theorem pathValues_proj : pathValues hH ≫ q =
    (matchedPairs (fst NFin.{u} Δ[1]) semiInertArrows.source).ι ≫ snd _ _ ≫
      semiInertArrows.target := by
  have h : allValues hH ≫ q = semiInertArrows.target :=
    (valueMap_comp _ _ _).trans (Category.id_comp _)
  rw [pathValues, Category.assoc, Category.assoc, Category.assoc, h, contractSources_target,
    lift_fst_assoc]

/-- At null maps they are those of `B`. -/
theorem pathValues_null (Δ) (p : (matchedPairs (fst NFin.{u} Δ[1]) semiInertArrows.source :
    SSet.{u}).obj Δ) (hp : p.1.2 ∈ semiInertArrows.null.obj Δ) : (pathValues hH).app Δ p =
      (algebraSection q B).app Δ (semiInertArrows.target.app Δ p.1.2) :=
  (value_eq_algebraSection _ _ (contractSources_mem hp p.1.1.2) _).trans (congrArg (fun φ :
    semiInertArrows.{u} ⊗ Δ[1] ⟶ NFin.{u} => (algebraSection q B).app Δ
      (φ.app Δ (p.1.2, p.1.1.2))) contractSources_target)

/-- At each module they carry inert maps of the targets to coCartesian edges. -/
theorem pathValues_inert (x : (NFin.{u} ⊗ Δ[1] : SSet.{u}) _⦋0⦌)
    (p : (matchedPairs (fst NFin.{u} Δ[1]) semiInertArrows.source : SSet.{u}) _⦋1⦌)
    (hx : p.1.1 = (NFin.{u} ⊗ Δ[1]).σ 0 x)
    (hp : NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2)) :
    IsCoCartesianEdge q ((pathValues hH).app _ p) := by
  let y : NFin.{u} _⦋0⦌ := (initialContraction isInitialZero).app _ x
  let s := contractSources.app _ (p.1.2, p.1.1.2)
  have hs : semiInertArrows.source.app _ s = NFin.{u}.σ 0 y :=
    (congrArg (fun φ : semiInertArrows.{u} ⊗ Δ[1] ⟶ NFin.{u} => φ.app _ (p.1.2, p.1.1.2))
      contractSources_source).trans ((congrArg (fun n => (initialContraction isInitialZero).app _
        (n, p.1.1.2)) p.2.symm).trans ((congrArg ((initialContraction isInitialZero).app _)
          hx).trans (σ_naturality_apply (initialContraction isInitialZero) 0 x)))
  have h : H.app _ (semiInertArrows.source.app _ s) =
      (commutativeModulesOver q B : SSet.{u}).σ 0 (H.app _ y) := by
    rw [hs, σ_naturality_apply]
  have hv := isCoCartesianEdge_value (H.app _ y).1 s ((congrArg (fun φ : semiInertArrows.{u} ⊗
    Δ[1] ⟶ NFin.{u} => NFin.IsInertEdge (φ.app _ (p.1.2, p.1.1.2))) contractSources_target).mpr hp)
      ((σ_naturality_apply (toFinPointed q) 0 _).trans ((congrArg (fun φ : NFin.{u} ⟶ NFin.{u} =>
        NFin.{u}.σ 0 (φ.app _ y)) hH).trans hs.symm))
  exact (congrArg (IsCoCartesianEdge q) (value_congr (congrArg Subtype.val h) rfl _)).mpr hv

include hH in
/-- **The algebra `B` maps to every algebra in its modules.** -/
theorem exists_map_regularAlgebra :
    ∃ G : NFin.{u} ⊗ Δ[1] ⟶ (commutativeModulesOver q B : SSet.{u}),
      G ≫ commutativeModulesOver.proj q B = fst _ _ ∧ ι₀ ≫ G = regularAlgebra q B ∧ ι₁ ≫ G = H := by
  obtain ⟨s, hs, rfl⟩ : ∃ (s : _) (hs : IsOperadMap (𝟙 NFin.{u}) q s), B = algebraOfOperadMap hs :=
    ⟨_, isOperadMap_algebraSection q B, Subtype.ext ((homVertexEquiv _ _).apply_symm_apply _).symm⟩
  have hnull := pathValues_null hH
  rw [algebraSection_algebraOfOperadMap] at hnull
  refine ⟨ofValues hs (pathValues hH) (pathValues_proj hH) hnull (pathValues_inert hH),
    ofValues_proj _ _ _ _ _, hom_ext_of_value ?_ fun m x t _ hy => ?_,
      hom_ext_of_value ?_ fun m x t _ hy => ?_⟩
  · rw [Category.assoc, ofValues_proj, ι₀_fst]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ =>
      (SSet.yonedaEquiv.apply_symm_apply σ).symm
  · refine (value_ofValues _ _ _ _ _ (ι₀.app m x) t
      ((SSet.yonedaEquiv.apply_symm_apply x).symm.trans hy) _).trans ?_
    exact (value_eq_algebraSection _ _ (ι₀_contractSources_mem t) _).trans (congrArg (fun φ :
      semiInertArrows.{u} ⊗ Δ[1] ⟶ NFin.{u} => (algebraSection q _).app m (φ.app m (ι₀.app m t)))
        contractSources_target)
  · rw [Category.assoc, ofValues_proj, ι₁_fst, hH]
  · have h₀ : x = semiInertArrows.source.app m t :=
      (congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => φ.app m x) hH).symm.trans hy
    refine (value_ofValues _ _ _ _ _ (ι₁.app m x) t h₀ _).trans ?_
    have h₁ : contractSources.app m (ι₁.app m t) = t :=
      congrArg (fun φ : semiInertArrows.{u} ⟶ _ => φ.app m t) ι₁_contractSources
    exact value_congr (congrArg (fun n => (H.app m n).1)
      ((congrArg (semiInertArrows.source.app m) h₁).trans h₀.symm)) h₁ _

end Path

end InfinityCat.commutativeModules

end
