import Canon.Lemmas.HigherFusion.Ribbon.Delooping.AlongLaws
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Chain
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.LevelOperators
import Canon.Lemmas.HigherFusion.Ribbon.StackAssociator

/-!
# The chains read from comparisons of a product

Along a functor with comparisons of a product that are associative and unital, every point over a
simplex gives a chain in the target: the images of its edges with the comparisons at its vertices
and triangles.  A morphism between two faces of the point gives a morphism between the
restrictions of the chain.

## Main definitions

* `HigherFusion.faceImage`: the image on a face of a morphism between two faces.
* `HigherFusion.readChain`: the chain of a point.
* `HigherFusion.readChainMap`: the morphism of chains of a morphism between two faces.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} (0 + 1))}

section Faces

variable {n k m : SimplexCategory}

/-- A face of a face is a face. -/
theorem chainOperator_obj_obj (g : m ⟶ k) (θ : k ⟶ n) {c : m ⟶ n} (hc : g ≫ θ = c)
    (W : hoCat (X.obj (op n))) :
    (chainOperator X g).obj ((chainOperator X θ).obj W) = (chainOperator X c).obj W :=
  (Functor.congr_obj (chainOperator_comp θ g) W).symm.trans
    (congrArg (fun c => (chainOperator X c).obj W) hc)

/-- The image on a face of a morphism between two faces. -/
def faceImage {W : hoCat (X.obj (op n))} (g : m ⟶ k) {θ θ' : k ⟶ n} {c c' : m ⟶ n}
    (hc : g ≫ θ = c) (hc' : g ≫ θ' = c')
    (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W) :
    (chainOperator X c).obj W ⟶ (chainOperator X c').obj W :=
  eqToHom (chainOperator_obj_obj g θ hc W).symm ≫ (chainOperator X g).map f ≫
    eqToHom (chainOperator_obj_obj g θ' hc' W)

variable {W : hoCat (X.obj (op n))} {θ θ' θ'' : k ⟶ n}

/-- The image is the image up to the names of its ends. -/
theorem faceImage_heq (g : m ⟶ k) {c c' : m ⟶ n} (hc : g ≫ θ = c) (hc' : g ≫ θ' = c')
    (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W) :
    HEq (faceImage g hc hc' f) ((chainOperator X g).map f) :=
  (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Composites go to composites. -/
theorem faceImage_comp (g : m ⟶ k) {c c' c'' : m ⟶ n} (hc : g ≫ θ = c) (hc' : g ≫ θ' = c')
    (hc'' : g ≫ θ'' = c'') (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W)
    (f' : (chainOperator X θ').obj W ⟶ (chainOperator X θ'').obj W) :
    faceImage g hc hc'' (f ≫ f') = faceImage g hc hc' f ≫ faceImage g hc' hc'' f' := by
  simp [faceImage]

/-- Identities go to identities. -/
theorem faceImage_id (g : m ⟶ k) {c : m ⟶ n} (hc : g ≫ θ = c) :
    faceImage g hc hc (𝟙 ((chainOperator X θ).obj W)) = 𝟙 _ := by
  simp [faceImage]

/-- The image on a face of a face is the image on the composite. -/
theorem faceImage_faceImage_heq {l : SimplexCategory} (g' : l ⟶ m) (g : m ⟶ k) {h : l ⟶ k}
    (hh : g' ≫ g = h) {c c' : m ⟶ n} {d d' : l ⟶ n} (hc : g ≫ θ = c) (hc' : g ≫ θ' = c')
    (hd : h ≫ θ = d) (hd' : h ≫ θ' = d')
    (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W) :
    HEq (faceImage h hd hd' f) ((chainOperator X g').map (faceImage g hc hc' f)) := by
  subst hh
  refine (faceImage_heq _ hd hd' f).trans ?_
  have e := Functor.congr_hom (chainOperator_comp (X := X) g g') f
  rw [e]
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  rw [faceImage, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm

end Faces

variable {M : Type w} [Category.{v} M] [MonoidalCategory M] {G : hoCat (X _⦋1⦌) ⥤ M}
  (τ : ProductAlong G)

/-- Morphisms that agree up to the names of their ends commute with the identifications. -/
theorem comm_of_heq {C : Type*} [Category C] {p q p' q' : C} {g : p ⟶ p'} {g' : q ⟶ q'}
    (e : HEq g g') (h : p = q) (h' : p' = q') : g ≫ eqToHom h' = eqToHom h ≫ g' := by
  subst h h'
  obtain rfl := eq_of_heq e
  simp

variable (ε : UnitAlong G)

/-- The comparison of units is natural between objects named by equalities. -/
theorem UnitAlong.at_naturality {p p' : hoCat (X _⦋0⦌)} (f : p ⟶ p') {d d' : hoCat (X _⦋1⦌)}
    (hd : (hoCat.map (X.σ (0 : Fin 1))).obj p = d) (hd' : (hoCat.map (X.σ (0 : Fin 1))).obj p' = d')
    {F : d ⟶ d'} (e : HEq F ((hoCat.map (X.σ (0 : Fin 1))).map f)) :
    (ε.hom.app p ≫ G.map (eqToHom hd)) ≫ G.map F = ε.hom.app p' ≫ G.map (eqToHom hd') := by
  subst hd hd'
  obtain rfl := eq_of_heq e
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
  refine ((congrArg (· ≫ _) (Category.comp_id _)).trans ?_).trans (Category.comp_id _).symm
  exact (ε.hom.naturality f).symm.trans (Category.id_comp _)

variable (hA : τ.IsAssociator) (hL : τ.IsLeftUnitor ε) (hR : τ.IsRightUnitor ε)
  {n : SimplexCategory}

/-- **The chain of a point over a simplex.** -/
def readChain (W : hoCat (X.obj (op n))) : Chain M n where
  obj h := G.obj ((chainOperator X (intervalOp h)).obj W)
  unit i := ε.atIso ((chainOperator X (pointOp i)).obj W)
    (chainOperator_obj_obj _ _ (σ_pointOp i) W)
  mul h h' := τ.atIso ((chainOperator X (tripleOp h h')).obj W)
    (chainOperator_obj_obj _ _ (δ_two_tripleOp h h') W).symm
    (chainOperator_obj_obj _ _ (δ_zero_tripleOp h h') W).symm
    (chainOperator_obj_obj _ _ (δ_one_tripleOp h h') W)
  assoc {i j k l} h h' h'' := hA.eq_at ((chainOperator X (quadOp h h' h'')).obj W)
    (chainOperator_obj_obj _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
      fin_cases x <;> rfl))) W)
    (chainOperator_obj_obj _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
      fin_cases x <;> rfl))) W)
    (chainOperator_obj_obj _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
      fin_cases x <;> rfl))) W)
    (chainOperator_obj_obj _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
      fin_cases x <;> rfl))) W)
    ((chainOperator_obj_obj _ _ (δ_two_tripleOp h h') W).symm)
    ((chainOperator_obj_obj _ _ (δ_zero_tripleOp h h') W).symm)
    (chainOperator_obj_obj _ _ (δ_one_tripleOp h h') W)
    ((chainOperator_obj_obj _ _ (δ_two_tripleOp (h.trans h') h'') W).symm)
    ((chainOperator_obj_obj _ _ (δ_zero_tripleOp (h.trans h') h'') W).symm)
    (chainOperator_obj_obj _ _ (δ_one_tripleOp (h.trans h') h'') W)
    ((chainOperator_obj_obj _ _ (δ_two_tripleOp h' h'') W).symm)
    ((chainOperator_obj_obj _ _ (δ_zero_tripleOp h' h'') W).symm)
    (chainOperator_obj_obj _ _ (δ_one_tripleOp h' h'') W)
    ((chainOperator_obj_obj _ _ (δ_two_tripleOp h (h'.trans h'')) W).symm)
    ((chainOperator_obj_obj _ _ (δ_zero_tripleOp h (h'.trans h'')) W).symm)
    (chainOperator_obj_obj _ _ (δ_one_tripleOp h (h'.trans h'')) W)
  left_unit {i j} h := hL.eq_at
    (chainOperator_obj_obj _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
      fin_cases x; rfl))) W)
    (chainOperator_obj_obj _ _ (σ_zero_intervalOp h) W)
    (chainOperator_obj_obj _ _ (σ_pointOp i) W)
    ((chainOperator_obj_obj _ _ (δ_two_tripleOp (le_refl i) h) W).symm)
    ((chainOperator_obj_obj _ _ (δ_zero_tripleOp (le_refl i) h) W).symm)
    (chainOperator_obj_obj _ _ (δ_one_tripleOp (le_refl i) h) W)
  right_unit {i j} h := hR.eq_at
    (chainOperator_obj_obj _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
      fin_cases x; rfl))) W)
    (chainOperator_obj_obj _ _ (σ_one_intervalOp h) W)
    (chainOperator_obj_obj _ _ (σ_pointOp j) W)
    ((chainOperator_obj_obj _ _ (δ_two_tripleOp h (le_refl j)) W).symm)
    ((chainOperator_obj_obj _ _ (δ_zero_tripleOp h (le_refl j)) W).symm)
    (chainOperator_obj_obj _ _ (δ_one_tripleOp h (le_refl j)) W)

variable {k : SimplexCategory} {W : hoCat (X.obj (op n))} {θ θ' θ'' : k ⟶ n}

/-- **A morphism between two faces of a point gives one between restrictions of its chain.** -/
def readChainMap (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W) :
    (Chain.restrict θ).obj (readChain τ ε hA hL hR W) ⟶
      (Chain.restrict θ').obj (readChain τ ε hA hL hR W) where
  app h := G.map (faceImage (intervalOp h) (intervalOp_comp h θ) (intervalOp_comp h θ') f)
  unit_app i := ε.at_naturality
    (faceImage (pointOp i) (pointOp_comp θ i) (pointOp_comp θ' i)
      f)
    (chainOperator_obj_obj _ _
      (σ_pointOp (θ.toOrderHom i)) W)
    (chainOperator_obj_obj _ _
      (σ_pointOp (θ'.toOrderHom i)) W)
    (faceImage_faceImage_heq _ _ (σ_pointOp i) _ _ _ _ f)
  mul_app h h' := (τ.at_naturality
    (faceImage (tripleOp h h') (tripleOp_comp h h' θ)
      (tripleOp_comp h h' θ') f) _ _ _
    (ha := (chainOperator_obj_obj _ _
      (δ_two_tripleOp (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone h')) W).symm)
    (hb := (chainOperator_obj_obj _ _
      (δ_zero_tripleOp (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone h')) W).symm)
    (hc := chainOperator_obj_obj _ _
      (δ_one_tripleOp (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone h')) W)
    (ha' := (chainOperator_obj_obj _ _
      (δ_two_tripleOp (θ'.toOrderHom.monotone h) (θ'.toOrderHom.monotone h')) W).symm)
    (hb' := (chainOperator_obj_obj _ _
      (δ_zero_tripleOp (θ'.toOrderHom.monotone h) (θ'.toOrderHom.monotone h')) W).symm)
    (hc' := chainOperator_obj_obj _ _
      (δ_one_tripleOp (θ'.toOrderHom.monotone h) (θ'.toOrderHom.monotone h')) W)
    (comm_of_heq (faceImage_faceImage_heq _ _ (δ_two_tripleOp h h') _ _ _ _ f) _ _)
    (comm_of_heq (faceImage_faceImage_heq _ _ (δ_zero_tripleOp h h') _ _ _ _ f) _ _)
    (comm_of_heq (faceImage_faceImage_heq _ _ (δ_one_tripleOp h h') _ _ _ _ f).symm _ _
      ).symm).symm

/-- Composites of morphisms of faces give composites of morphisms of chains. -/
theorem readChainMap_comp (f : (chainOperator X θ).obj W ⟶ (chainOperator X θ').obj W)
    (f' : (chainOperator X θ').obj W ⟶ (chainOperator X θ'').obj W) :
    readChainMap τ ε hA hL hR (f ≫ f') =
      readChainMap τ ε hA hL hR f ≫ readChainMap τ ε hA hL hR f' :=
  Chain.hom_ext fun h => (congrArg (fun g => G.map g) (faceImage_comp (intervalOp h)
    (intervalOp_comp h θ) (intervalOp_comp h θ') (intervalOp_comp h θ'') f f')).trans
      (G.map_comp _ _)

/-- An isomorphism of faces gives an isomorphism of restrictions of the chain. -/
def readChainIso (f : (chainOperator X θ).obj W ≅ (chainOperator X θ').obj W) :
    (Chain.restrict θ).obj (readChain τ ε hA hL hR W) ≅
      (Chain.restrict θ').obj (readChain τ ε hA hL hR W) where
  hom := readChainMap τ ε hA hL hR f.hom
  inv := readChainMap τ ε hA hL hR f.inv
  hom_inv_id := (readChainMap_comp τ ε hA hL hR f.hom f.inv).symm.trans (Chain.hom_ext fun h => by
    rw [f.hom_inv_id]
    exact (congrArg G.map (faceImage_id _ _)).trans (G.map_id _))
  inv_hom_id := (readChainMap_comp τ ε hA hL hR f.inv f.hom).symm.trans (Chain.hom_ext fun h => by
    rw [f.inv_hom_id]
    exact (congrArg G.map (faceImage_id _ _)).trans (G.map_id _))

end HigherFusion

end
