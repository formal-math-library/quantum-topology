/-
Composition along an object as a map of readings.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainSegal
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainFunctors
import Canon.Lemmas.HigherFusion.GappedBoundary.GridComparisons
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.CompositeAt
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingPairs

/-!
# Composition along an object as a map of readings

For a category of double loops the tensor product, as a monoidal functor through the interchange
of the middle factors, carries the readings at the two arrows of a chain of two loops to the
reading at their composite along the object: this is what the interchange law says.

* `HigherFusion.edgeReading`: the reading at an edge.
* `HigherFusion.isReadingMap_horizontal`: the tensor product is a map of readings.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

section Generic

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- The tensor product at an equality of pairs. -/
theorem tensor_map_eqToHom {P Q : B × B} (e : P = Q) :
    (tensor B).map (eqToHom e) =
      eqToHom (congrArg Prod.fst e) ⊗ₘ eqToHom (congrArg Prod.snd e) := by
  subst e; simp

/-- Transported comparisons with equal cores. -/
theorem transport_congr {a b c a' b' c' : B} {A : a' ⊗ b' ⟶ c'} {K C : a ⊗ b ⟶ c} {ea : a' = a}
    {eb : b' = b} {ec : c = c'} (e : A = (eqToHom ea ⊗ₘ eqToHom eb) ≫ K ≫ eqToHom ec)
    (h : K = C) : A = (eqToHom ea ⊗ₘ eqToHom eb) ≫ C ≫ eqToHom ec :=
  h ▸ e

/-- A natural comparison stays natural after transport along equalities. -/
theorem natural_transport {a b c a' b' c' p q r p' q' r' : B} {l₂ : a ⟶ a'} {l₀ : b ⟶ b'}
    {l₁ : c ⟶ c'} {m₂ : p ⟶ p'} {m₀ : q ⟶ q'} {m₁ : r ⟶ r'} {ea : a = p} {ea' : p' = a'}
    {eb : b = q} {eb' : q' = b'} {ec : c = r} {ec' : r' = c'}
    (h₂ : l₂ = eqToHom ea ≫ m₂ ≫ eqToHom ea') (h₀ : l₀ = eqToHom eb ≫ m₀ ≫ eqToHom eb')
    (h₁ : l₁ = eqToHom ec ≫ m₁ ≫ eqToHom ec') {η : a ⊗ b ⟶ c} {η' : a' ⊗ b' ⟶ c'}
    (n : (l₂ ⊗ₘ l₀) ≫ η' = η ≫ l₁) (pa : p' = a') (pb : q' = b') (pc : c' = r') (qa : p = a)
    (qb : q = b) (qc : c = r) :
    (m₂ ⊗ₘ m₀) ≫ (eqToHom pa ⊗ₘ eqToHom pb) ≫ η' ≫ eqToHom pc =
      ((eqToHom qa ⊗ₘ eqToHom qb) ≫ η ≫ eqToHom qc) ≫ m₁ := by
  subst ea ea' eb eb' ec ec' h₂ h₀ h₁
  simpa using n

/-- A comparison at an object, transported to an equal object. -/
theorem app_transport {P : Type*} {F₂ F₀ F₁ : P → B} (η : ∀ T, F₂ T ⊗ F₀ T ⟶ F₁ T) {T₁ T₂ : P}
    (hT : T₁ = T₂) {a b c a₁ b₁ c₁ a' b' c' : B} {ap : a ⊗ b ⟶ c} {aq : a₁ ⊗ b₁ ⟶ c₁}
    {ea : a = a₁} {eb : b = b₁} {ec : c = c₁}
    (h : (eqToHom ea ⊗ₘ eqToHom eb) ≫ aq = ap ≫ eqToHom ec) {qa : a₁ = F₂ T₁} {qb : b₁ = F₀ T₁}
    {qc : F₁ T₁ = c₁} (hq : aq = (eqToHom qa ⊗ₘ eqToHom qb) ≫ η T₁ ≫ eqToHom qc) (ra : a = a')
    (rb : b = b') (ra' : a' = F₂ T₂) (rb' : b' = F₀ T₂) (rc : F₁ T₂ = c') (rc' : c' = c) :
    ap = (eqToHom ra ⊗ₘ eqToHom rb) ≫ ((eqToHom ra' ⊗ₘ eqToHom rb') ≫ η T₂ ≫ eqToHom rc) ≫
      eqToHom rc' := by
  subst hT ea eb ec qa qb qc hq ra rb rc'
  simpa using h.symm

variable [BraidedCategory B]

/-- The interchange law, transported along equalities, in the form of a map of readings into the
tensor product. -/
theorem interchange_transport {a b c d ab cd ac bd t a' b' c' d' ab' cd' ac' bd' t' : B}
    {hp : a ⊗ b ⟶ ab} {hq : c ⊗ d ⟶ cd} {hr : ac ⊗ bd ⟶ t} {C₁ : ab ⊗ cd ⟶ t}
    {C₂ : a ⊗ c ⟶ ac} {C₀ : b ⊗ d ⟶ bd}
    (h : (hp ⊗ₘ hq) ≫ C₁ = tensorμ a b c d ≫ (C₂ ⊗ₘ C₀) ≫ hr)
    {A₂ : a' ⊗ c' ⟶ ac'} {A₀ : b' ⊗ d' ⟶ bd'} {A₁ : ab' ⊗ cd' ⟶ t'} {p : a' ⊗ b' ⟶ ab'}
    {q : c' ⊗ d' ⟶ cd'} {r : ac' ⊗ bd' ⟶ t'} {ea : a' = a} {eb : b' = b} {ec : c' = c}
    {ed : d' = d} {eac : ac = ac'} {ebd : bd = bd'} {fab : ab' = ab} {fcd : cd' = cd}
    {ft : t = t'} {qa : a' = a} {qb : b' = b} {qc : c' = c} {qd : d' = d} {qab : ab = ab'}
    {qcd : cd = cd'} {qac : ac' = ac} {qbd : bd' = bd} {qt : t = t'}
    (e₂ : A₂ = (eqToHom ea ⊗ₘ eqToHom ec) ≫ C₂ ≫ eqToHom eac)
    (e₀ : A₀ = (eqToHom eb ⊗ₘ eqToHom ed) ≫ C₀ ≫ eqToHom ebd)
    (e₁ : A₁ = (eqToHom fab ⊗ₘ eqToHom fcd) ≫ C₁ ≫ eqToHom ft)
    (ep : p = (eqToHom qa ⊗ₘ eqToHom qb) ≫ hp ≫ eqToHom qab)
    (eq : q = (eqToHom qc ⊗ₘ eqToHom qd) ≫ hq ≫ eqToHom qcd)
    (er : r = (eqToHom qac ⊗ₘ eqToHom qbd) ≫ hr ≫ eqToHom qt) :
    μ (tensor B) (a', b') (c', d') ≫ (tensor B).map (Prod.mkHom A₂ A₀) ≫ r = (p ⊗ₘ q) ≫ A₁ := by
  subst ea eb ec ed eac ebd fab fcd ft e₂ e₀ e₁ ep eq er
  simpa using h.symm

end Generic

/-- Pushing chains along a map that is the identity. -/
theorem pushChain_of_eq_id {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
    (g : Y ⟶ Y) (h : objMap g y = y) (e : g = 𝟙 Y) (a : SimplexCategory) :
    pushChain g h a = 𝟭 _ := by
  subst e
  exact pushChain_id h a

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  (LC : GridComparisons X x B)

/-- The reading at an edge of the chains of loops. -/
abbrev edgeReading {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) :
    EndReading (endChainSpace X x a) (idChain X x a) B :=
  LC.toEndComparisons.toReading.pull (chainEdge x f) (objMap_chainEdge_idChain x f)

/-- The value at a single edge of a chain of loops is the value at the cell. -/
theorem edgeReading_obj_single {a : SimplexCategory} (f : ⦋1⦌ ⟶ a)
    (T : hoCat (gridSpace X x a ⦋1⦌)) :
    (edgeReading LC f).realize.obj ((edgeArrow _ _ (𝟙 ⦋1⦌)).obj T) =
      (cellFunctor X x LC.realize f (𝟙 ⦋1⦌)).obj T :=
  (congrArg LC.realize.obj (edgeArrow_obj_push (chainEdge x f) (objMap_chainEdge_idChain x f)
    (𝟙 ⦋1⦌) T)).symm

/-- The comparison of composition along `x` at a chain of one. -/
def horizontalApp (T : hoCat (gridSpace X x ⦋1 + 1⦌ ⦋1⦌)) :
    (edgeReading LC (SimplexCategory.δ (2 : Fin 3))).realize.obj ((edgeArrow _ _ (𝟙 ⦋1⦌)).obj T) ⊗
        (edgeReading LC (SimplexCategory.δ (0 : Fin 3))).realize.obj
          ((edgeArrow _ _ (𝟙 ⦋1⦌)).obj T) ≅
      (edgeReading LC (SimplexCategory.δ (1 : Fin 3))).realize.obj
        ((edgeArrow _ _ (𝟙 ⦋1⦌)).obj T) :=
  (eqToIso (edgeReading_obj_single LC _ T) ⊗ᵢ eqToIso (edgeReading_obj_single LC _ T)) ≪≫
    LC.horizontalIso.app T ≪≫ eqToIso (edgeReading_obj_single LC _ T).symm

/-- The comparison of composition along `x`, on chains of one. -/
def horizontalChainIso :
    edgeArrow (endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌) (𝟙 ⦋1⦌) ⋙
        (((edgeReading LC (SimplexCategory.δ (2 : Fin 3))).prod
          (edgeReading LC (SimplexCategory.δ (0 : Fin 3)))).realize ⋙ tensor B) ≅
      edgeArrow (endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌) (𝟙 ⦋1⦌) ⋙
        (edgeReading LC (SimplexCategory.δ (1 : Fin 3))).realize :=
  NatIso.ofComponents (horizontalApp LC) fun {T T'} φ => by
    have e := fun (i : Fin 3) => Functor.congr_hom
      (congrArg (· ⋙ LC.realize) (pushChain_comp_edgeArrow (chainEdge x (SimplexCategory.δ i))
        (objMap_chainEdge_idChain x (SimplexCategory.δ i)) (𝟙 ⦋1⦌))) φ
    simp only [horizontalApp, Iso.trans_hom, MonoidalCategory.tensorIso_hom, eqToIso.hom]
    exact natural_transport (e 2) (e 0) (e 1) (LC.horizontalIso.hom.naturality φ) _ _ _ _ _ _

/-- The comparison of composition along `x` as a comparison of readings. -/
def horizontalReadingIso :
    ((edgeReading LC (SimplexCategory.δ (2 : Fin 3))).prod
        (edgeReading LC (SimplexCategory.δ (0 : Fin 3)))).realize ⋙ tensor B ≅
      (edgeReading LC (SimplexCategory.δ (1 : Fin 3))).realize :=
  haveI := isEquivalence_edgeSingle (Y := endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌)
  ((Functor.whiskeringLeft _ _ B).obj
    (edgeArrow (endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌) (𝟙 ⦋1⦌))).preimageIso
      (horizontalChainIso LC)

/-- The comparison at a chain of one. -/
theorem readingApp_horizontal_single (T : hoCat (gridSpace X x ⦋1 + 1⦌ ⦋1⦌)) :
    (readingApp _ _ (horizontalReadingIso LC) ((edgeArrow _ _ (𝟙 ⦋1⦌)).obj T)).hom =
      (horizontalApp LC T).hom := by
  have := isEquivalence_edgeSingle (Y := endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌)
  exact congrArg (fun t => NatTrans.app t T) (((Functor.whiskeringLeft _ _ B).obj
    (edgeArrow (endChainSpace X x ⦋1 + 1⦌) (idChain X x ⦋1 + 1⦌) (𝟙 ⦋1⦌))).map_preimage
      (horizontalChainIso LC).hom)

/-- The values at an edge of a chain of loops are the values at the cells. -/
theorem edgeReading_obj_edge {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b)
    (T : hoCat (gridSpace X x a b)) :
    (edgeReading LC f).realize.obj ((edgeArrow _ _ g).obj T) =
      (cellFunctor X x LC.realize f g).obj T :=
  (congrArg LC.realize.obj (edgeArrow_obj_push (chainEdge x f) (objMap_chainEdge_idChain x f)
    g T)).symm

/-- A map of grids along the loops only is a map of chains. -/
theorem gridMap_id_obj {b b' : SimplexCategory} (g : b' ⟶ b) (T : hoCat (gridSpace X x ⦋1 + 1⦌ b)) :
    (hoCat.map (gridMap X x (𝟙 ⦋2⦌) g)).obj T =
      (hoCat.map (endChainsMap (idChain X x ⦋1 + 1⦌) g)).obj T := by
  refine (Functor.congr_obj (hoCat.map_comp _ _) T).trans ?_
  exact congrArg (hoCat.map (endChainsMap (idChain X x ⦋1 + 1⦌) g)).obj
    (Functor.congr_obj (pushChain_of_eq_id (endChainsMap x (𝟙 ⦋2⦌))
      (objMap_endChainsMap_idChain x _) ((endChains X x).map_id (op ⦋2⦌)) b) T)

/-- The comparison at an edge, from composition along `x` in that row. -/
theorem readingApp_horizontal {b : SimplexCategory} (g : ⦋1⦌ ⟶ b)
    (T : hoCat (gridSpace X x ⦋1 + 1⦌ b)) :
    (readingApp _ _ (horizontalReadingIso LC) ((edgeArrow _ _ g).obj T)).hom =
      (eqToHom (edgeReading_obj_edge LC (SimplexCategory.δ (2 : Fin 3)) g T) ⊗ₘ
          eqToHom (edgeReading_obj_edge LC (SimplexCategory.δ (0 : Fin 3)) g T)) ≫
        (horizontalIsoAt X x LC.realize LC.horizontalIso (𝟙 ⦋2⦌) g (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id _) T).hom ≫
          eqToHom (edgeReading_obj_edge LC (SimplexCategory.δ (1 : Fin 3)) g T).symm := by
  let T₁ : hoCat (gridSpace X x ⦋1 + 1⦌ ⦋1⦌) :=
    (hoCat.map (endChainsMap (idChain X x ⦋1 + 1⦌) g)).obj T
  have e := edgeArrow_obj_map (Y := endChainSpace X x ⦋1 + 1⦌) (y := idChain X x ⦋1 + 1⦌) g
    (f := 𝟙 ⦋1⦌) (c := g) (Category.id_comp g) T
  have h := readingApp_eqToHom (horizontalReadingIso LC) e
  rw [tensor_map_eqToHom] at h
  have hq := readingApp_horizontal_single LC T₁
  simp only [horizontalApp, Iso.trans_hom, MonoidalCategory.tensorIso_hom, eqToIso.hom] at hq
  simp only [horizontalIsoAt, cellCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv]
  exact app_transport (fun T => (LC.horizontalIso.app T).hom) (gridMap_id_obj g T).symm h hq
    _ _ _ _ _ _

/-- Chains under the identity map of simplices. -/
theorem endChainsMap_id_obj {m : ℕ} {Y : NUpleSimplicialSpace.{u} (m + 2)} (y : Y.Obj)
    {a : SimplexCategory} (T : hoCat (endChainSpace Y y a)) :
    (hoCat.map (endChainsMap y (𝟙 a))).obj T = T := by
  rw [show endChainsMap y (𝟙 a) = 𝟙 _ from (endChains Y y).map_id (op a), hoCat.map_id]
  rfl

/-- A comparison of composites is the comparison at the identity triangle. -/
theorem tensorCell_eq_compositeIsoAt {m : ℕ} {Y : NUpleSimplicialSpace.{u} (m + 2)} {y : Y.Obj}
    {C : Type w} [Category.{v} C] [MonoidalCategory C] (R : EndReading Y y C)
    (T : hoCat (endChainSpace Y y ⦋2⦌)) :
    (R.tensorCell T).hom =
      (compositeIsoAt Y y R.realize R.tensorIso (𝟙 ⦋2⦌)
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom := by
  change _ = (R.cellAt (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom
  rw [R.cellAt_hom, R.tensorCell_congr (endChainsMap_id_obj y T)]
  simp [eqToHom_map, tensorHom_comp_tensorHom_assoc]

/-- **Composition along `x` is a map of readings.** -/
theorem isReadingMap_horizontal :
    IsReadingMap ((edgeReading LC (SimplexCategory.δ (2 : Fin 3))).prod
        (edgeReading LC (SimplexCategory.δ (0 : Fin 3))))
      (edgeReading LC (SimplexCategory.δ (1 : Fin 3))) (tensor B) (horizontalReadingIso LC) := by
  refine IsReadingMap.of_tensor fun T => ?_
  rw [prod_tensorCell_hom]
  have hI := LC.interchange_eq T
  simp only [← compositeIsoAt_id] at hI
  exact interchange_transport hI
    (transport_congr (pull_tensorCell _ _ _ T) (tensorCell_eq_compositeIsoAt _ _))
    (transport_congr (pull_tensorCell _ _ _ T) (tensorCell_eq_compositeIsoAt _ _))
    (transport_congr (pull_tensorCell _ _ _ T) (tensorCell_eq_compositeIsoAt _ _))
    (readingApp_horizontal LC _ T) (readingApp_horizontal LC _ T) (readingApp_horizontal LC _ T)

end HigherFusion

end
