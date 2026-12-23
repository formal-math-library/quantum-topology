import Canon.Lemmas.HigherFusion.GappedBoundary.ChainCategory
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Maps of chain diagrams give monoidal functors

A natural transformation between chain diagrams gives, at chains of length one, a monoidal
functor, whose tensorators are the compositions of the target at images of chosen chains.

## Main results

* `HigherFusion.ChainDiagram.functor`, `functorMonoidal`
* `HigherFusion.ChainDiagram.functor_map_compIso`: the tensorator at any triangle.
* `HigherFusion.ChainDiagram.functorTensor_comp`: composites.
-/

open CategoryTheory Opposite MonoidalCategory Simplicial

universe v u

namespace HigherFusion.ChainDiagram

variable {P Q R : ChainDiagram.{v, u}} (Φ : P.diagram ⟶ Q.diagram) {m k : SimplexCategory}

/-- The functor on chains of a given length. -/
abbrev levelMap (m : SimplexCategory) : P.Level m ⥤ Q.Level m := (Φ.app (op m)).toFunctor

/-- The functor on chains of length one. -/
abbrev functor : P.Underlying ⥤ Q.Underlying := (Φ.app (op ⦋1⦌)).toFunctor

/-- A product of equalities is an equality. -/
theorem tensorMap_eqToHom {x x' y y' : P.Underlying} (hx : x = x') (hy : y = y') :
    tensorMap (eqToHom hx) (eqToHom hy) = eqToHom (congrArg₂ tensor hx hy) := by
  subst hx hy
  exact tensorMap_id _ _

/-- Transports of one morphism along equalities of the same objects agree. -/
theorem transport_eq {a a₁ a₂ a₃ c d d₁ d₂ x y : P.Underlying} (f : c ⟶ d) (h₁ : a = a₁)
    (h₂ : a₁ = a₂) (h₃ : a₂ = a₃) (h₄ : a₃ = c) (h₅ : d = d₁) (h₆ : d₁ = d₂) (h₇ : d₂ = x)
    (k₁ : a = c) (k₂ : d = y) (k₃ : y = x) :
    eqToHom h₁ ≫ eqToHom h₂ ≫ (eqToHom h₃ ≫ (eqToHom h₄ ≫ f ≫ eqToHom h₅) ≫ eqToHom h₆) ≫
        eqToHom h₇ =
      eqToHom k₁ ≫ (f ≫ eqToHom k₂) ≫ eqToHom k₃ := by
  subst h₁ h₂ h₃ h₄ h₇ h₆ h₅ k₂
  simp

/-- Composites of one morphism with transports agree. -/
theorem move_eq {o a b c d e : P.Underlying} (f : o ⟶ a) (h₁ : a = b) (h₂ : b = c) (h₃ : a = d)
    (h₄ : d = e) (h₅ : e = c) :
    (f ≫ eqToHom h₁) ≫ eqToHom h₂ = ((f ≫ eqToHom h₃) ≫ eqToHom h₄) ≫ eqToHom h₅ := by
  subst h₁ h₂ h₄ h₃
  simp

/-- A transported composition, transported twice, agrees with that transported once. -/
theorem comp_move (F : Q.Underlying ⥤ P.Underlying) {u₁ v₁ w : P.Underlying}
    {A A' B B' C C' : Q.Underlying} (f : tensor u₁ v₁ ⟶ w) (a₁ : F.obj A = u₁) (b₁ : F.obj B = v₁)
    (c₁ : w = F.obj C') (a₂ : A = A') (b₂ : B = B') (c₃ : C = C')
    (a₃ : F.obj A' = u₁) (b₃ : F.obj B' = v₁) (c₂ : w = F.obj C) :
    tensorMap (eqToHom a₁) (eqToHom b₁) ≫ f ≫ eqToHom c₁ =
      tensorMap (F.map (eqToHom a₂)) (F.map (eqToHom b₂)) ≫
        tensorMap (eqToHom a₃) (eqToHom b₃) ≫ (f ≫ eqToHom c₂) ≫ F.map (eqToHom c₃) := by
  subst a₁ b₁ a₂ b₂ c₃ c₁
  simp [tensorMap_id]

/-- An associativity law moved along identifications of the edges. -/
theorem assoc_conjugate {a b c ab bc abc a' b' c' ab' bc' abc' : P.Underlying} (na : a ≅ a')
    (nb : b ≅ b') (nc : c ≅ c') (nab : ab ≅ ab') (nbc : bc ≅ bc') (nabc : abc ≅ abc')
    (x : tensor b c ⟶ bc) (z : tensor a bc ⟶ abc) (u : tensor a b ⟶ ab) (w : tensor ab c ⟶ abc)
    (h : (assocIso a b c).hom ≫ tensorMap (𝟙 a) x ≫ z = tensorMap u (𝟙 c) ≫ w) :
    (assocIso a' b' c').hom ≫ tensorMap (𝟙 a') (tensorMap nb.inv nc.inv ≫ x ≫ nbc.hom) ≫
        tensorMap na.inv nbc.inv ≫ z ≫ nabc.hom =
      tensorMap (tensorMap na.inv nb.inv ≫ u ≫ nab.hom) (𝟙 c') ≫
        tensorMap nab.inv nc.inv ≫ w ≫ nabc.hom := by
  have hl : tensorMap (𝟙 a') (tensorMap nb.inv nc.inv ≫ x ≫ nbc.hom) ≫ tensorMap na.inv nbc.inv =
      tensorMap na.inv (tensorMap nb.inv nc.inv) ≫ tensorMap (𝟙 a) x := by
    simp [tensorMap_comp]
  have hr : tensorMap (tensorMap na.inv nb.inv ≫ u ≫ nab.hom) (𝟙 c') ≫ tensorMap nab.inv nc.inv =
      tensorMap (tensorMap na.inv nb.inv) nc.inv ≫ tensorMap u (𝟙 c) := by
    simp [tensorMap_comp]
  have hn := assocIso_naturality na.inv nb.inv nc.inv
  rw [reassoc_of% hl, reassoc_of% hr, ← reassoc_of% hn, reassoc_of% h]

/-- A map of diagrams commutes with the maps of chains. -/
theorem levelMap_comp_levelFunctor (h : k ⟶ m) :
    levelMap Φ m ⋙ Q.levelFunctor h = P.levelFunctor h ⋙ levelMap Φ k :=
  congrArg Cat.Hom.toFunctor (Φ.naturality h.op).symm

/-- An edge of the image of a chain is the image of the edge. -/
def edgeIso (a : ⦋1⦌ ⟶ m) : levelMap Φ m ⋙ Q.pr a ≅ P.pr a ⋙ functor Φ :=
  eqToIso (levelMap_comp_levelFunctor Φ a)

/-- The comparison of an edge of an image is an identity of objects. -/
theorem edgeIso_hom_app (a : ⦋1⦌ ⟶ m) (W : P.Level m) :
    (edgeIso Φ a).hom.app W =
      eqToHom (Functor.congr_obj (levelMap_comp_levelFunctor Φ a) W) :=
  eqToHom_app (levelMap_comp_levelFunctor Φ a) W

/-- The inverse comparison of an edge of an image is an identity of objects. -/
theorem edgeIso_inv_app (a : ⦋1⦌ ⟶ m) (W : P.Level m) :
    (edgeIso Φ a).inv.app W =
      eqToHom (Functor.congr_obj (levelMap_comp_levelFunctor Φ a) W).symm :=
  eqToHom_app (levelMap_comp_levelFunctor Φ a).symm W

/-- The composition at a triangle in the image of a chain, with values in images of edges. -/
noncomputable def imageCompIso (φ : ⦋2⦌ ⟶ m) {p q r : ⦋1⦌ ⟶ m}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (W : P.Level m) :
    tensor ((functor Φ).obj ((P.pr p).obj W)) ((functor Φ).obj ((P.pr q).obj W)) ≅
      (functor Φ).obj ((P.pr r).obj W) :=
  tensorIso' ((edgeIso Φ p).app W).symm ((edgeIso Φ q).app W).symm ≪≫
    compIso φ hp hq hr ((levelMap Φ m).obj W) ≪≫ (edgeIso Φ r).app W

/-- The compositions in images are natural. -/
theorem imageCompIso_naturality (φ : ⦋2⦌ ⟶ m) {p q r : ⦋1⦌ ⟶ m}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) {W W' : P.Level m} (f : W ⟶ W') :
    tensorMap ((functor Φ).map ((P.pr p).map f)) ((functor Φ).map ((P.pr q).map f)) ≫
        (imageCompIso Φ φ hp hq hr W').hom =
      (imageCompIso Φ φ hp hq hr W).hom ≫ (functor Φ).map ((P.pr r).map f) := by
  have h := compIso_naturality φ hp hq hr ((levelMap Φ m).map f)
  have hi : ∀ a : ⦋1⦌ ⟶ m, (functor Φ).map ((P.pr a).map f) ≫ (edgeIso Φ a).inv.app W' =
      (edgeIso Φ a).inv.app W ≫ (Q.pr a).map ((levelMap Φ m).map f) := fun a =>
    (edgeIso Φ a).inv.naturality f
  simp only [imageCompIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc]
  rw [← Category.assoc (tensorMap _ _) (tensorMap _ _), tensorMap_comp, hi, hi, ← tensorMap_comp,
    Category.assoc, ← Category.assoc (tensorMap ((Q.pr p).map _) _), h, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((edgeIso Φ r).hom.naturality f))

/-- The compositions in images commute with maps of chains. -/
theorem imageCompIso_levelFunctor (φ : ⦋2⦌ ⟶ m) {p q r : ⦋1⦌ ⟶ m}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (h : m ⟶ k) {p' q' r' : ⦋1⦌ ⟶ k}
    (φ' : ⦋2⦌ ⟶ k) (hφ : φ ≫ h = φ')
    (hp' : SimplexCategory.δ (0 : Fin 3) ≫ φ' = p') (hq' : SimplexCategory.δ (2 : Fin 3) ≫ φ' = q')
    (hr' : SimplexCategory.δ (1 : Fin 3) ≫ φ' = r') (ep : p ≫ h = p') (eq : q ≫ h = q')
    (er : r ≫ h = r') (W : P.Level k) :
    tensorMap ((functor Φ).map ((cmp h p ep).hom.app W))
          ((functor Φ).map ((cmp h q eq).hom.app W)) ≫
        (imageCompIso Φ φ' hp' hq' hr' W).hom =
      (imageCompIso Φ φ hp hq hr ((P.levelFunctor h).obj W)).hom ≫
        (functor Φ).map ((cmp h r er).hom.app W) := by
  have e : (levelMap Φ m).obj ((P.levelFunctor h).obj W) =
      (Q.levelFunctor h).obj ((levelMap Φ k).obj W) :=
    (Functor.congr_obj (levelMap_comp_levelFunctor Φ h) W).symm
  have hc := compIso_levelFunctor φ hp hq hr h φ' hφ hp' hq' hr' ep eq er ((levelMap Φ k).obj W)
  have hn := compIso_naturality φ hp hq hr (eqToHom e)
  simp only [imageCompIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc, edgeIso_hom_app, edgeIso_inv_app, cmp_hom_app, eqToHom_map] at hc hn ⊢
  simp only [tensorMap_eqToHom, eqToHom_comp_iff] at hc hn
  rw [hc, hn]
  erw [tensorMap_eqToHom, tensorMap_eqToHom, tensorMap_eqToHom]
  exact transport_eq _ _ _ _ _ _ _ _ _ _ _

/-- The tensorator. -/
noncomputable def functorTensor (x y : P.Underlying) :
    tensor ((functor Φ).obj x) ((functor Φ).obj y) ≅ (functor Φ).obj (tensor x y) :=
  tensorIso' ((functor Φ).mapIso (fstIso x y)).symm ((functor Φ).mapIso (sndIso x y)).symm ≪≫
    imageCompIso Φ (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _) (lift₂ x y)

/-- The tensorator, written out. -/
theorem functorTensor_hom (x y : P.Underlying) :
    (functorTensor Φ x y).hom =
      tensorMap ((functor Φ).map (fstIso x y).inv) ((functor Φ).map (sndIso x y).inv) ≫
        (imageCompIso Φ (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
          (lift₂ x y)).hom := rfl

/-- The tensorator is natural. -/
theorem functorTensor_naturality {x x' y y' : P.Underlying} (f : x ⟶ x') (g : y ⟶ y') :
    tensorMap ((functor Φ).map f) ((functor Φ).map g) ≫ (functorTensor Φ x' y').hom =
      (functorTensor Φ x y).hom ≫ (functor Φ).map (tensorMap f g) := by
  have h := imageCompIso_naturality Φ (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) (pairMap f g)
  rw [functorTensor_hom, functorTensor_hom]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm))
  rw [tensorMap_comp, tensorMap_comp]
  simp [pairMap, ← Functor.map_comp]

/-- **The tensorator at a triangle.** -/
theorem functor_map_compIso (φ : ⦋2⦌ ⟶ m) {p q r : ⦋1⦌ ⟶ m}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (W : P.Level m) :
    (functorTensor Φ ((P.pr p).obj W) ((P.pr q).obj W)).hom ≫
        (functor Φ).map (compIso φ hp hq hr W).hom =
      (imageCompIso Φ φ hp hq hr W).hom := by
  have h := imageCompIso_naturality Φ (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) (triangleIso φ hp hq W).hom
  have h' := imageCompIso_levelFunctor Φ (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) φ φ (Category.id_comp φ) hp hq hr hp hq hr W
  rw [functorTensor_hom]
  refine (congrArg (_ ≫ ·) ((functor Φ).map_comp _ _)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) h'.symm)))))).trans ?_
  rw [← Category.assoc, ← Category.assoc, tensorMap_comp, tensorMap_comp]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  refine (congrArg₂ tensorMap ?_ ?_).trans (tensorMap_id _ _)
  · rw [← Functor.map_comp, ← Functor.map_comp, triangleIso, pr_liftHom₂_fst]
    simp
  · rw [← Functor.map_comp, ← Functor.map_comp, triangleIso, pr_liftHom₂_snd]
    simp

/-- An associativity law carried along the tensorator. -/
theorem assoc_transport {a b c ab bc abc : P.Underlying} (x : tensor b c ⟶ bc)
    (z : tensor a bc ⟶ abc) (u : tensor a b ⟶ ab) (w : tensor ab c ⟶ abc)
    (X : tensor ((functor Φ).obj b) ((functor Φ).obj c) ⟶ (functor Φ).obj bc)
    (Z : tensor ((functor Φ).obj a) ((functor Φ).obj bc) ⟶ (functor Φ).obj abc)
    (U : tensor ((functor Φ).obj a) ((functor Φ).obj b) ⟶ (functor Φ).obj ab)
    (W : tensor ((functor Φ).obj ab) ((functor Φ).obj c) ⟶ (functor Φ).obj abc)
    (hs : (assocIso a b c).hom ≫ tensorMap (𝟙 a) x ≫ z = tensorMap u (𝟙 c) ≫ w)
    (h₁ : (functorTensor Φ a b).hom ≫ (functor Φ).map u = U)
    (h₂ : (functorTensor Φ b c).hom ≫ (functor Φ).map x = X)
    (h₃ : (functorTensor Φ ab c).hom ≫ (functor Φ).map w = W)
    (h₄ : (functorTensor Φ a bc).hom ≫ (functor Φ).map z = Z)
    (hi : (assocIso ((functor Φ).obj a) ((functor Φ).obj b) ((functor Φ).obj c)).hom ≫
      tensorMap (𝟙 _) X ≫ Z = tensorMap U (𝟙 _) ≫ W) :
    (tensorMap (functorTensor Φ a b).hom (𝟙 ((functor Φ).obj c)) ≫
        (functorTensor Φ (tensor a b) c).hom ≫ (functor Φ).map (assocIso a b c).hom) ≫
        (functor Φ).map (tensorMap (𝟙 a) x ≫ z) =
      ((assocIso ((functor Φ).obj a) ((functor Φ).obj b) ((functor Φ).obj c)).hom ≫
        tensorMap (𝟙 ((functor Φ).obj a)) (functorTensor Φ b c).hom ≫
          (functorTensor Φ a (tensor b c)).hom) ≫ (functor Φ).map (tensorMap (𝟙 a) x ≫ z) := by
  subst h₁ h₂ h₃ h₄
  have n₁ := functorTensor_naturality Φ u (𝟙 c)
  have n₂ := functorTensor_naturality Φ (𝟙 a) x
  simp only [CategoryTheory.Functor.map_id] at n₁ n₂
  simp only [Category.assoc, ← Functor.map_comp, hs]
  simp only [Functor.map_comp]
  rw [← reassoc_of% n₁, ← reassoc_of% n₂, ← Category.assoc (tensorMap _ _) (tensorMap _ _),
    tensorMap_comp, ← Category.assoc (tensorMap _ _) (tensorMap _ _), tensorMap_comp]
  simp only [Category.id_comp]
  exact hi.symm

/-- The compositions in the image of a chain of three are associative. -/
theorem imageCompIso_assoc (W : P.Level ⦋3⦌) :
    (assocIso ((functor Φ).obj ((P.pr e₀).obj W)) ((functor Φ).obj ((P.pr e₁).obj W))
          ((functor Φ).obj ((P.pr e₂).obj W))).hom ≫
        tensorMap (𝟙 _) (imageCompIso Φ (SimplexCategory.δ (3 : Fin 4)) edges_three.2.2.1 rfl
          rfl W).hom ≫
        (imageCompIso Φ (SimplexCategory.δ (1 : Fin 4)) edges_three.2.2.2.1 edges_three.2.2.2.2.1
          edges_three.2.2.2.2.2 W).hom =
      tensorMap (imageCompIso Φ (SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl W).hom (𝟙 _) ≫
        (imageCompIso Φ (SimplexCategory.δ (2 : Fin 4)) edges_three.2.1 edges_three.1 rfl
            W).hom := by
  exact assoc_conjugate ((edgeIso Φ e₀).app W) ((edgeIso Φ e₁).app W) ((edgeIso Φ e₂).app W)
    ((edgeIso Φ e₀₁).app W) ((edgeIso Φ e₁₂).app W) ((edgeIso Φ e₀₁₂).app W) _ _ _ _
    (assocIso_eq (P := Q) (𝟙 ⦋3⦌)
      (Category.comp_id e₀) (Category.comp_id e₁) (Category.comp_id e₂) (Category.comp_id e₀₁)
      (Category.comp_id e₁₂) (Category.comp_id e₀₁₂) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _) rfl rfl rfl edges_three.2.2.1 rfl rfl
      edges_three.2.1 edges_three.1 rfl edges_three.2.2.2.1 edges_three.2.2.2.2.1
      edges_three.2.2.2.2.2 ((levelMap Φ ⦋3⦌).obj W))

/-- The degenerate edge at a vertex of the image of a chain, with values in images of edges. -/
noncomputable def imageBaseIso (i : ⦋0⦌ ⟶ m) {c : ⦋1⦌ ⟶ m}
    (hc : SimplexCategory.σ (0 : Fin 1) ≫ i = c) (W : P.Level m) :
    Q.unitObj ≅ (functor Φ).obj ((P.pr c).obj W) :=
  baseIso i hc ((levelMap Φ m).obj W) ≪≫ (edgeIso Φ c).app W

/-- The degenerate edges in images are natural. -/
theorem imageBaseIso_naturality (i : ⦋0⦌ ⟶ m) {c : ⦋1⦌ ⟶ m}
    (hc : SimplexCategory.σ (0 : Fin 1) ≫ i = c) {W W' : P.Level m} (f : W ⟶ W') :
    (imageBaseIso Φ i hc W).hom ≫ (functor Φ).map ((P.pr c).map f) =
      (imageBaseIso Φ i hc W').hom :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((edgeIso Φ c).hom.naturality f).symm).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (baseIso_naturality i hc ((levelMap Φ m).map f)))))

/-- The comparison of the units. -/
noncomputable def functorUnit : Q.unitObj ≅ (functor Φ).obj P.unitObj :=
  imageBaseIso Φ (𝟙 ⦋0⦌) (Category.comp_id _) P.zeroObj

/-- **The comparison of units at a vertex.** -/
theorem functor_map_baseIso (i : ⦋0⦌ ⟶ m) {c : ⦋1⦌ ⟶ m}
    (hc : SimplexCategory.σ (0 : Fin 1) ≫ i = c) (W : P.Level m) :
    (functorUnit Φ).hom ≫ (functor Φ).map (baseIso i hc W).hom =
      (imageBaseIso Φ i hc W).hom := by
  have e : (levelMap Φ ⦋0⦌).obj ((P.levelFunctor i).obj W) =
      (Q.levelFunctor i).obj ((levelMap Φ m).obj W) :=
    (Functor.congr_obj (levelMap_comp_levelFunctor Φ i) W).symm
  have hq := baseIso_naturality (P := Q) (𝟙 ⦋0⦌) (Category.comp_id _) (eqToHom e)
  have hl := baseIso_levelFunctor (P := Q) (𝟙 ⦋0⦌) (Category.comp_id _) i i hc
    (Category.id_comp i) hc ((levelMap Φ m).obj W)
  have hn := imageBaseIso_naturality Φ (𝟙 ⦋0⦌) (Category.comp_id _)
    (zeroIso P.zeroObj ((P.levelFunctor i).obj W)).hom
  refine (congrArg (_ ≫ ·) ((functor Φ).map_comp _ _)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hn)).trans ?_)
  simp only [imageBaseIso, Iso.trans_hom, Iso.app_hom, edgeIso_hom_app, cmp_hom_app,
    eqToHom_map] at hq hl ⊢
  rw [← hl, ← hq]
  exact move_eq _ _ _ _ _ _

/-- The associativity of the tensorator. -/
theorem functorTensor_assoc (x y z : P.Underlying) :
    tensorMap (functorTensor Φ x y).hom (𝟙 ((functor Φ).obj z)) ≫
        (functorTensor Φ (tensor x y) z).hom ≫ (functor Φ).map (assocIso x y z).hom =
      (assocIso ((functor Φ).obj x) ((functor Φ).obj y) ((functor Φ).obj z)).hom ≫
        tensorMap (𝟙 ((functor Φ).obj x)) (functorTensor Φ y z).hom ≫
          (functorTensor Φ x (tensor y z)).hom := by
  let W := lift₃ x y z
  suffices h : ∀ {a b c : P.Underlying} (A : (P.pr e₀).obj W ≅ a) (B : (P.pr e₁).obj W ≅ b)
      (C : (P.pr e₂).obj W ≅ c),
      tensorMap (functorTensor Φ a b).hom (𝟙 ((functor Φ).obj c)) ≫
          (functorTensor Φ (tensor a b) c).hom ≫ (functor Φ).map (assocIso a b c).hom =
        (assocIso ((functor Φ).obj a) ((functor Φ).obj b) ((functor Φ).obj c)).hom ≫
          tensorMap (𝟙 ((functor Φ).obj a)) (functorTensor Φ b c).hom ≫
            (functorTensor Φ a (tensor b c)).hom from
    h (lift₃Iso₀ x y z) (lift₃Iso₁ x y z) (lift₃Iso₂ x y z)
  intro a b c A B C
  rw [← cancel_epi (tensorIso' (tensorIso' ((functor Φ).mapIso A) ((functor Φ).mapIso B))
    ((functor Φ).mapIso C)).hom, tensorIso'_hom, tensorIso'_hom]
  simp only [Functor.mapIso_hom]
  conv_lhs =>
    rw [← Category.assoc, tensorMap_comp, functorTensor_naturality, Category.comp_id,
      ← Category.id_comp ((functor Φ).map C.hom), ← tensorMap_comp, Category.assoc,
      ← Category.assoc (tensorMap ((functor Φ).map (tensorMap A.hom B.hom)) _),
      functorTensor_naturality, Category.assoc, ← Functor.map_comp, assocIso_naturality,
      Functor.map_comp]
  conv_rhs =>
    rw [← Category.assoc, assocIso_naturality, Category.assoc, ← Category.assoc (tensorMap _ _),
      tensorMap_comp, functorTensor_naturality, Category.comp_id,
      ← Category.id_comp ((functor Φ).map A.hom), ← tensorMap_comp, Category.assoc,
      functorTensor_naturality]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [Category.assoc]
  rw [← cancel_mono ((functor Φ).mapIso (tensorIso' (Iso.refl _)
    (compIso (SimplexCategory.δ (3 : Fin 4)) edges_three.2.2.1 rfl rfl W) ≪≫
      compIso (SimplexCategory.δ (1 : Fin 4)) edges_three.2.2.2.1 edges_three.2.2.2.2.1
        edges_three.2.2.2.2.2 W)).hom]
  have h₁ := functor_map_compIso Φ (SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl W
  have h₂ := functor_map_compIso Φ (SimplexCategory.δ (3 : Fin 4)) edges_three.2.2.1 rfl rfl W
  have h₃ := functor_map_compIso Φ (SimplexCategory.δ (2 : Fin 4)) edges_three.2.1 edges_three.1
    rfl W
  have h₄ := functor_map_compIso Φ (SimplexCategory.δ (1 : Fin 4)) edges_three.2.2.2.1
    edges_three.2.2.2.2.1 edges_three.2.2.2.2.2 W
  have hs := assocIso_eq (P := P) (𝟙 ⦋3⦌) (Category.comp_id e₀) (Category.comp_id e₁)
    (Category.comp_id e₂) (Category.comp_id e₀₁) (Category.comp_id e₁₂) (Category.comp_id e₀₁₂)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) rfl rfl
    rfl edges_three.2.2.1 rfl rfl edges_three.2.1 edges_three.1 rfl edges_three.2.2.2.1
    edges_three.2.2.2.2.1 edges_three.2.2.2.2.2 W
  exact assoc_transport Φ _ _ _ _ _ _ _ _ hs h₁ h₂ h₃ h₄ (imageCompIso_assoc Φ W)

/-- A left unit law carried along the tensorator. -/
theorem left_transport {a d z : P.Underlying} (A : a ≅ z) (β : P.unitObj ⟶ d)
    (t : tensor d a ⟶ a) {a' d' : Q.Underlying} (β' : Q.unitObj ⟶ d') (t' : tensor d' a' ⟶ a')
    (na : a' ≅ (functor Φ).obj a) (nd : d' ≅ (functor Φ).obj d)
    (key : (leftIso a).hom = tensorMap β (𝟙 a) ≫ t)
    (keyQ : (leftIso a').hom = tensorMap β' (𝟙 a') ≫ t')
    (hb : (functorUnit Φ).hom ≫ (functor Φ).map β = β' ≫ nd.hom)
    (hc : (functorTensor Φ d a).hom ≫ (functor Φ).map t =
      tensorMap nd.inv na.inv ≫ t' ≫ na.hom) :
    (leftIso ((functor Φ).obj z)).hom =
      tensorMap (functorUnit Φ).hom (𝟙 _) ≫ (functorTensor Φ P.unitObj z).hom ≫
        (functor Φ).map (leftIso z).hom := by
  have hA := leftIso_naturality ((functor Φ).mapIso A).hom
  have hA' := leftIso_naturality A.hom
  have hn := leftIso_naturality na.hom
  have n₁ := functorTensor_naturality Φ β (𝟙 a)
  have n₂ := functorTensor_naturality Φ (𝟙 P.unitObj) A.hom
  simp only [CategoryTheory.Functor.map_id] at n₁ n₂
  rw [← cancel_epi (tensorIso' (Iso.refl _) (na ≪≫ (functor Φ).mapIso A)).hom]
  simp only [tensorIso'_hom, Iso.refl_hom, Iso.trans_hom, Functor.mapIso_hom] at hA ⊢
  conv_lhs => rw [← Category.id_comp (𝟙 Q.unitObj), ← tensorMap_comp, Category.assoc, hA,
    reassoc_of% hn, keyQ]
  conv_rhs => rw [← Category.assoc, tensorMap_comp, Category.id_comp, Category.comp_id,
    ← Category.comp_id (functorUnit Φ).hom, ← tensorMap_comp, Category.assoc]
  rw [reassoc_of% n₂, ← Functor.map_comp, hA', key, Category.assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% n₁, reassoc_of% hc, ← Category.assoc (tensorMap _ _) (tensorMap _ _),
    tensorMap_comp, ← Category.assoc (tensorMap _ _) (tensorMap _ _), tensorMap_comp, hb]
  simp

/-- A right unit law carried along the tensorator. -/
theorem right_transport {a d z : P.Underlying} (A : a ≅ z) (β : P.unitObj ⟶ d)
    (t : tensor a d ⟶ a) {a' d' : Q.Underlying} (β' : Q.unitObj ⟶ d') (t' : tensor a' d' ⟶ a')
    (na : a' ≅ (functor Φ).obj a) (nd : d' ≅ (functor Φ).obj d)
    (key : (rightIso a).hom = tensorMap (𝟙 a) β ≫ t)
    (keyQ : (rightIso a').hom = tensorMap (𝟙 a') β' ≫ t')
    (hb : (functorUnit Φ).hom ≫ (functor Φ).map β = β' ≫ nd.hom)
    (hc : (functorTensor Φ a d).hom ≫ (functor Φ).map t =
      tensorMap na.inv nd.inv ≫ t' ≫ na.hom) :
    (rightIso ((functor Φ).obj z)).hom =
      tensorMap (𝟙 _) (functorUnit Φ).hom ≫ (functorTensor Φ z P.unitObj).hom ≫
        (functor Φ).map (rightIso z).hom := by
  have hA := rightIso_naturality ((functor Φ).mapIso A).hom
  have hA' := rightIso_naturality A.hom
  have hn := rightIso_naturality na.hom
  have n₁ := functorTensor_naturality Φ (𝟙 a) β
  have n₂ := functorTensor_naturality Φ A.hom (𝟙 P.unitObj)
  simp only [CategoryTheory.Functor.map_id] at n₁ n₂
  rw [← cancel_epi (tensorIso' (na ≪≫ (functor Φ).mapIso A) (Iso.refl _)).hom]
  simp only [tensorIso'_hom, Iso.refl_hom, Iso.trans_hom, Functor.mapIso_hom] at hA ⊢
  conv_lhs => rw [← Category.id_comp (𝟙 Q.unitObj), ← tensorMap_comp, Category.assoc, hA,
    reassoc_of% hn, keyQ]
  conv_rhs => rw [← Category.assoc, tensorMap_comp, Category.id_comp, Category.comp_id,
    ← Category.comp_id (functorUnit Φ).hom, ← tensorMap_comp, Category.assoc]
  rw [reassoc_of% n₂, ← Functor.map_comp, hA', key, Category.assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% n₁, reassoc_of% hc, ← Category.assoc (tensorMap _ _) (tensorMap _ _),
    tensorMap_comp, ← Category.assoc (tensorMap _ _) (tensorMap _ _), tensorMap_comp, hb]
  simp

/-- The left unit law of the tensorator. -/
theorem functorTensor_leftIso (x : P.Underlying) :
    (leftIso ((functor Φ).obj x)).hom =
      tensorMap (functorUnit Φ).hom (𝟙 _) ≫ (functorTensor Φ P.unitObj x).hom ≫
        (functor Φ).map (leftIso x).hom := by
  suffices h : ∀ {z : P.Underlying} (A : (P.pr (𝟙 ⦋1⦌)).obj x ≅ z),
      (leftIso ((functor Φ).obj z)).hom =
        tensorMap (functorUnit Φ).hom (𝟙 _) ≫ (functorTensor Φ P.unitObj z).hom ≫
          (functor Φ).map (leftIso z).hom from h (P.idIso.app x)
  intro z A
  have key := leftIso_eq (P := P) (φ := SimplexCategory.σ (1 : Fin 2))
    (i := SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌) (Category.comp_id _) (Category.comp_id _)
    edges_degenerate.1 edges_degenerate.2.1 edges_degenerate.2.2.1 x
  have keyQ := leftIso_eq (P := Q) (φ := SimplexCategory.σ (1 : Fin 2))
    (i := SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌) (Category.comp_id _) (Category.comp_id _)
    edges_degenerate.1 edges_degenerate.2.1 edges_degenerate.2.2.1 ((levelMap Φ ⦋1⦌).obj x)
  have hb := functor_map_baseIso Φ (SimplexCategory.δ (0 : Fin 2))
    (c := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)) rfl x
  have hc := functor_map_compIso Φ (SimplexCategory.σ (1 : Fin 2)) edges_degenerate.1
    edges_degenerate.2.1 edges_degenerate.2.2.1 x
  exact left_transport Φ A _ _ _ _ ((edgeIso Φ (𝟙 ⦋1⦌)).app x)
    ((edgeIso Φ (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))).app x) key keyQ
    hb hc

/-- The right unit law of the tensorator. -/
theorem functorTensor_rightIso (x : P.Underlying) :
    (rightIso ((functor Φ).obj x)).hom =
      tensorMap (𝟙 _) (functorUnit Φ).hom ≫ (functorTensor Φ x P.unitObj).hom ≫
        (functor Φ).map (rightIso x).hom := by
  suffices h : ∀ {z : P.Underlying} (A : (P.pr (𝟙 ⦋1⦌)).obj x ≅ z),
      (rightIso ((functor Φ).obj z)).hom =
        tensorMap (𝟙 _) (functorUnit Φ).hom ≫ (functorTensor Φ z P.unitObj).hom ≫
          (functor Φ).map (rightIso z).hom from h (P.idIso.app x)
  intro z A
  have key := rightIso_eq (P := P) (φ := SimplexCategory.σ (0 : Fin 2))
    (i := SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) (Category.comp_id _) (Category.comp_id _)
    edges_degenerate.2.2.2.1 edges_degenerate.2.2.2.2.1 edges_degenerate.2.2.2.2.2 x
  have keyQ := rightIso_eq (P := Q) (φ := SimplexCategory.σ (0 : Fin 2))
    (i := SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) (Category.comp_id _) (Category.comp_id _)
    edges_degenerate.2.2.2.1 edges_degenerate.2.2.2.2.1 edges_degenerate.2.2.2.2.2
    ((levelMap Φ ⦋1⦌).obj x)
  have hb := functor_map_baseIso Φ (SimplexCategory.δ (1 : Fin 2))
    (c := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) rfl x
  have hc := functor_map_compIso Φ (SimplexCategory.σ (0 : Fin 2)) edges_degenerate.2.2.2.1
    edges_degenerate.2.2.2.2.1 edges_degenerate.2.2.2.2.2 x
  exact right_transport Φ A _ _ _ _ ((edgeIso Φ (𝟙 ⦋1⦌)).app x)
    ((edgeIso Φ (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2))).app x) key keyQ
    hb hc

/-- The functor of a map of diagrams is monoidal for composition. -/
@[implicit_reducible]
noncomputable def functorMonoidal :
    letI := P.monoidalCategory
    letI := Q.monoidalCategory
    (functor Φ).Monoidal :=
  letI := P.monoidalCategory
  letI := Q.monoidalCategory
  Functor.CoreMonoidal.toMonoidal
    { εIso := functorUnit Φ
      μIso := functorTensor Φ
      μIso_hom_natural_left := fun {x y} f z => by
        have h := functorTensor_naturality Φ f (𝟙 z)
        rw [CategoryTheory.Functor.map_id] at h
        exact h
      μIso_hom_natural_right := fun {x y} z f => by
        have h := functorTensor_naturality Φ (𝟙 z) f
        rw [CategoryTheory.Functor.map_id] at h
        exact h
      associativity := functorTensor_assoc Φ
      left_unitality := functorTensor_leftIso Φ
      right_unitality := functorTensor_rightIso Φ }

variable (Ψ : Q.diagram ⟶ R.diagram)

/-- The tensorator at a composite, step by step. -/
theorem comp_transport {x' x₁ x₂ y' y₁ y₂ z₁ z₂ : Q.Underlying} (f : x' ⟶ x₁) (g : y' ⟶ y₁)
    (f' : x₁ ⟶ x₂) (g' : y₁ ⟶ y₂) (c : tensor x₂ y₂ ⟶ z₁) (k : z₁ ⟶ z₂)
    (I₀ : tensor ((functor Ψ).obj x₁) ((functor Ψ).obj y₁) ⟶ (functor Ψ).obj z₂)
    (J : tensor ((functor Ψ).obj x₂) ((functor Ψ).obj y₂) ⟶ (functor Ψ).obj z₁)
    (h : I₀ = tensorMap ((functor Ψ).map f') ((functor Ψ).map g') ≫ J ≫ (functor Ψ).map k)
    (hk : (functorTensor Ψ x₂ y₂).hom ≫ (functor Ψ).map c = J)
    (hn₁ : tensorMap ((functor Ψ).map f') ((functor Ψ).map g') ≫ (functorTensor Ψ x₂ y₂).hom =
      (functorTensor Ψ x₁ y₁).hom ≫ (functor Ψ).map (tensorMap f' g'))
    (hn₂ : tensorMap ((functor Ψ).map f) ((functor Ψ).map g) ≫ (functorTensor Ψ x₁ y₁).hom =
      (functorTensor Ψ x' y').hom ≫ (functor Ψ).map (tensorMap f g)) :
    tensorMap ((functor Ψ).map f) ((functor Ψ).map g) ≫ I₀ =
      (functorTensor Ψ x' y').hom ≫
        (functor Ψ).map (tensorMap f g ≫ tensorMap f' g' ≫ c ≫ k) := by
  subst h hk
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% hn₁, reassoc_of% hn₂]

/-- The compositions in images of images are those of the composite map. -/
theorem imageCompIso_comp (φ : ⦋2⦌ ⟶ m) {p q r : ⦋1⦌ ⟶ m}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (W : P.Level m) :
    (imageCompIso (Φ ≫ Ψ) φ hp hq hr W).hom =
      tensorMap ((functor Ψ).map ((edgeIso Φ p).inv.app W))
          ((functor Ψ).map ((edgeIso Φ q).inv.app W)) ≫
        (imageCompIso Ψ φ hp hq hr ((levelMap Φ m).obj W)).hom ≫
          (functor Ψ).map ((edgeIso Φ r).hom.app W) := by
  simp only [imageCompIso, Iso.trans_hom, tensorIso'_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    edgeIso_hom_app, edgeIso_inv_app, Category.assoc]
  exact comp_move (functor Ψ)
    (compIso φ hp hq hr ((levelMap (Φ ≫ Ψ) m).obj W)).hom
    (Functor.congr_obj (levelMap_comp_levelFunctor (Φ ≫ Ψ) p) W).symm
    (Functor.congr_obj (levelMap_comp_levelFunctor (Φ ≫ Ψ) q) W).symm
    (Functor.congr_obj (levelMap_comp_levelFunctor (Φ ≫ Ψ) r) W)
    (Functor.congr_obj (levelMap_comp_levelFunctor Φ p) W).symm
    (Functor.congr_obj (levelMap_comp_levelFunctor Φ q) W).symm
    (Functor.congr_obj (levelMap_comp_levelFunctor Φ r) W)
    (Functor.congr_obj (levelMap_comp_levelFunctor Ψ p) ((levelMap Φ m).obj W)).symm
    (Functor.congr_obj (levelMap_comp_levelFunctor Ψ q) ((levelMap Φ m).obj W)).symm
    (Functor.congr_obj (levelMap_comp_levelFunctor Ψ r) ((levelMap Φ m).obj W))

/-- The tensorator of a composite map. -/
theorem functorTensor_comp (x y : P.Underlying) :
    (functorTensor (Φ ≫ Ψ) x y).hom =
      (functorTensor Ψ ((functor Φ).obj x) ((functor Φ).obj y)).hom ≫
        (functor Ψ).map (functorTensor Φ x y).hom := by
  have h := imageCompIso_comp Φ Ψ (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) (lift₂ x y)
  have hk := functor_map_compIso Ψ (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) ((levelMap Φ ⦋2⦌).obj (lift₂ x y))
  have hn₁ := functorTensor_naturality Ψ
    ((edgeIso Φ (SimplexCategory.δ (0 : Fin 3))).inv.app (lift₂ x y))
    ((edgeIso Φ (SimplexCategory.δ (2 : Fin 3))).inv.app (lift₂ x y))
  have hn₂ := functorTensor_naturality Ψ ((functor Φ).map (fstIso x y).inv)
    ((functor Φ).map (sndIso x y).inv)
  exact (functorTensor_hom (Φ ≫ Ψ) x y).trans ((comp_transport Ψ _ _ _ _ _ _ _ _ h hk hn₁ hn₂).trans
    (congrArg (fun t => _ ≫ (functor Ψ).map t) (functorTensor_hom Φ x y).symm))

end HigherFusion.ChainDiagram
