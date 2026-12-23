import Canon.Lemmas.HigherFusion.GappedBoundary.ChainFunctorCompare
import Canon.Lemmas.HigherFusion.GappedBoundary.MonoidalSquare
import Canon.Lemmas.HigherFusion.Ribbon.DirectionLevels
import Canon.Lemmas.HigherFusion.Ribbon.SegalComparisons
import Canon.Lemmas.HigherFusion.Ribbon.StackAssociator

/-!
# The truncation of a connected triple Segal space is braided monoidal

A triple Segal space that is connected in its first two directions gives a braided monoidal
structure on its truncation, with the comparisons that exhibit it as the one of the two products:
the first product gives the tensor product, the operators of the second direction give monoidal
functors, and the Eckmann–Hilton argument gives the second comparison and the braiding.

## Main results

* `HigherFusion.exists_braidedTruncationComparisons`
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

namespace ChainDiagram

variable {P Q Q' : ChainDiagram.{v, u}}

/-- The tensorator of the identity map is an identity. -/
theorem functorTensor_id (x y : P.Underlying) :
    (functorTensor (𝟙 P.diagram) x y).hom = 𝟙 _ := by
  let T := functorTensor (𝟙 P.diagram) x y
  have h := functorTensor_congr (Category.comp_id (𝟙 P.diagram)) x y
  rw [functorTensor_comp] at h
  have h' : T.hom ≫ T.hom = T.hom :=
    (Category.comp_id _).symm.trans (h.trans ((congrArg (· ≫ T.hom) (tensorMap_id _ _)).trans
      (Category.id_comp _)))
  exact (cancel_epi T.hom).1 (h'.trans (Category.comp_id _).symm)

/-- Maps with composite the identity give monoidal functors composing to the identity. -/
theorem exists_functor_iso_id (Φ : P.diagram ⟶ Q.diagram) (Ψ : Q.diagram ⟶ P.diagram)
    (h : Φ ≫ Ψ = 𝟙 _) :
    letI := P.monoidalCategory
    letI := Q.monoidalCategory
    letI := functorMonoidal Φ
    letI := functorMonoidal Ψ
    ∃ e : functor Φ ⋙ functor Ψ ≅ 𝟭 P.Underlying,
      (∀ x, ∃ p : (functor Φ ⋙ functor Ψ).obj x = x, e.hom.app x = eqToHom p) ∧
      ∀ x y, μ (functor Φ ⋙ functor Ψ) x y ≫ e.hom.app (x ⊗ y) =
        (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ (𝟭 P.Underlying) x y := by
  let := P.monoidalCategory
  let := Q.monoidalCategory
  let := functorMonoidal Φ
  let := functorMonoidal Ψ
  let := functorMonoidal (𝟙 P.diagram)
  obtain ⟨e, he, hμ⟩ := exists_functor_iso_comp Φ Ψ h
  refine ⟨NatIso.ofComponents (fun x => e.app x) (fun f => e.hom.naturality f),
    fun x => ⟨_, he x⟩, fun x y => (hμ x y).trans (congrArg (_ ≫ ·) ?_)⟩
  exact functorTensor_id x y

/-- Maps with one composite give composites of monoidal functors that agree. -/
theorem exists_functor_iso_eq {R : ChainDiagram.{v, u}} (Φ : P.diagram ⟶ Q.diagram)
    (Ψ : Q.diagram ⟶ R.diagram) (Φ' : P.diagram ⟶ Q'.diagram) (Ψ' : Q'.diagram ⟶ R.diagram)
    (h : Φ ≫ Ψ = Φ' ≫ Ψ') :
    letI := P.monoidalCategory
    letI := Q.monoidalCategory
    letI := Q'.monoidalCategory
    letI := R.monoidalCategory
    letI := functorMonoidal Φ
    letI := functorMonoidal Ψ
    letI := functorMonoidal Φ'
    letI := functorMonoidal Ψ'
    ∃ e : functor Φ ⋙ functor Ψ ≅ functor Φ' ⋙ functor Ψ',
      (∀ x, ∃ p : (functor Φ ⋙ functor Ψ).obj x = (functor Φ' ⋙ functor Ψ').obj x,
        e.hom.app x = eqToHom p) ∧
      ∀ x y, μ (functor Φ ⋙ functor Ψ) x y ≫ e.hom.app (x ⊗ y) =
        (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ (functor Φ' ⋙ functor Ψ') x y := by
  let := P.monoidalCategory
  let := Q.monoidalCategory
  let := Q'.monoidalCategory
  let := R.monoidalCategory
  let := functorMonoidal Φ
  let := functorMonoidal Ψ
  let := functorMonoidal Φ'
  let := functorMonoidal Ψ'
  let := functorMonoidal (Φ' ≫ Ψ')
  obtain ⟨e, he, hμ⟩ := exists_functor_iso_comp Φ Ψ h
  have hc : ∀ x y, μ (functor (Φ' ≫ Ψ')) x y = μ (functor Φ' ⋙ functor Ψ') x y := fun x y =>
    functorTensor_comp Φ' Ψ' x y
  exact ⟨NatIso.ofComponents (fun x => e.app x) (fun f => e.hom.naturality f),
    fun x => ⟨_, he x⟩, fun x y => (hμ x y).trans (congrArg (_ ≫ ·) (hc x y))⟩

end ChainDiagram

section Coherence

variable {P C : Type*} [Category P] [Category C] [MonoidalCategory P] [MonoidalCategory C]

/-- A monoidal comparison with the constant functor, carried back along a monoidal functor. -/
theorem exists_iso_const {Q : Type*} [Category Q] [MonoidalCategory Q] (F : Q ⥤ C) [F.Monoidal]
    (Φ : Q ⥤ P) [Φ.Monoidal] (Ψ : P ⥤ C) [Ψ.Monoidal] (e : F ≅ Φ ⋙ Ψ)
    (b : Ψ ≅ (Functor.const P).obj (𝟙_ C))
    (he : ∀ x y, μ F x y ≫ e.hom.app (x ⊗ y) = (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ (Φ ⋙ Ψ) x y)
    (hb : ∀ W W', μ Ψ W W' ≫ b.hom.app (W ⊗ W') =
      (b.hom.app W ⊗ₘ b.hom.app W') ≫ (λ_ (𝟙_ C)).hom) :
    ∃ c : F ≅ (Functor.const Q).obj (𝟙_ C),
      (∀ x, c.hom.app x = e.hom.app x ≫ b.hom.app (Φ.obj x)) ∧
      ∀ x y, μ F x y ≫ c.hom.app (x ⊗ y) =
        (c.hom.app x ⊗ₘ c.hom.app y) ≫ (λ_ (𝟙_ C)).hom := by
  have hn : ∀ {W W' : P} (f : W ⟶ W'), Ψ.map f ≫ b.hom.app W' = b.hom.app W := fun f =>
    (b.hom.naturality f).trans (Category.comp_id _)
  refine ⟨NatIso.ofComponents (fun x => e.app x ≪≫ b.app (Φ.obj x)) (fun {x y} f => ?_),
    fun x => rfl, fun x y => ?_⟩
  · simp only [Iso.trans_hom, Iso.app_hom]
    rw [reassoc_of% (e.hom.naturality f)]
    simp [hn]
  · simp only [NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom]
    rw [reassoc_of% he x y, comp_μ, Category.assoc, hn, hb, tensorHom_comp_tensorHom_assoc]

/-- A right unitor read off a comparison of products with units on the right. -/
theorem right_unit_of_section {x y u a l : C} (η : x ⊗ y ⟶ l) (ε : 𝟙_ C ≅ u) {p : x = a}
    {q : y = u} {r : l = a}
    (h : η ≫ eqToHom r = (eqToHom p ⊗ₘ (eqToHom q ≫ ε.inv)) ≫ (ρ_ a).hom)
    (p' : a = x) (q' : u = y) (r' : l = a) :
    (ρ_ a).hom = (𝟙 a ⊗ₘ ε.hom) ≫ (eqToHom p' ⊗ₘ eqToHom q') ≫ η ≫ eqToHom r' := by
  subst p q r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  simp [h]

/-- A left unitor read off a comparison of products with units on the left. -/
theorem left_unit_of_section {x y u a l : C} (η : x ⊗ y ⟶ l) (ε : 𝟙_ C ≅ u) {p : y = a}
    {q : x = u} {r : l = a}
    (h : η ≫ eqToHom r = ((eqToHom q ≫ ε.inv) ⊗ₘ eqToHom p) ≫ (λ_ a).hom)
    (p' : a = y) (q' : u = x) (r' : l = a) :
    (λ_ a).hom = (ε.hom ⊗ₘ 𝟙 a) ≫ (eqToHom q' ⊗ₘ eqToHom p') ≫ η ≫ eqToHom r' := by
  subst p q r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  simp [h]

/-- An interchange moved along identities of the objects, with the braiding reversed. -/
theorem interchange_move [BraidedCategory C] {u₁ u₂ v₁ v₂ w₁ w₂ lu lv lw : C}
    (m₁ : u₁ ⊗ v₁ ⟶ w₁) (m₂ : u₂ ⊗ v₂ ⟶ w₂) (mL : lu ⊗ lv ⟶ lw) (ηU : u₁ ⊗ u₂ ⟶ lu)
    (ηV : v₁ ⊗ v₂ ⟶ lv) (ηW : w₁ ⊗ w₂ ⟶ lw)
    (h : (ηU ⊗ₘ ηV) ≫ mL = tensorμ u₁ u₂ v₁ v₂ ≫ (m₁ ⊗ₘ m₂) ≫ ηW)
    {e₂₂ e₀₂ e₂₀ e₀₀ e₁₂ e₁₀ e₂₁ e₀₁ e₁₁ : C} (τ₂ : e₂₂ ⊗ e₀₂ ⟶ e₁₂) (τ₀ : e₂₀ ⊗ e₀₀ ⟶ e₁₀)
    (τ₁ : e₂₁ ⊗ e₀₁ ⟶ e₁₁) {a₁ : e₂₂ = u₁} {a₂ : e₀₂ = v₁} {a₃ : e₂₀ = u₂} {a₄ : e₀₀ = v₂}
    {a₅ : w₁ = e₁₂} {a₆ : w₂ = e₁₀} {a₇ : e₂₁ = lu} {a₈ : e₀₁ = lv} {a₉ : lw = e₁₁}
    (h₂ : τ₂ = (eqToHom a₁ ⊗ₘ eqToHom a₂) ≫ m₁ ≫ eqToHom a₅)
    (h₀ : τ₀ = (eqToHom a₃ ⊗ₘ eqToHom a₄) ≫ m₂ ≫ eqToHom a₆)
    (h₁ : τ₁ = (eqToHom a₇ ⊗ₘ eqToHom a₈) ≫ mL ≫ eqToHom a₉)
    {υ₁ : e₁₂ ⊗ e₁₀ ⟶ e₁₁} {υ₂ : e₂₂ ⊗ e₂₀ ⟶ e₂₁} {υ₀ : e₀₂ ⊗ e₀₀ ⟶ e₀₁}
    {b₁ : e₁₂ = w₁} {b₂ : e₁₀ = w₂} {b₃ : lw = e₁₁} {b₄ : e₂₂ = u₁} {b₅ : e₂₀ = u₂}
    {b₆ : lu = e₂₁} {b₇ : e₀₂ = v₁} {b₈ : e₀₀ = v₂} {b₉ : lv = e₀₁}
    (g₁ : υ₁ = (eqToHom b₁ ⊗ₘ eqToHom b₂) ≫ ηW ≫ eqToHom b₃)
    (g₂ : υ₂ = (eqToHom b₄ ⊗ₘ eqToHom b₅) ≫ ηU ≫ eqToHom b₆)
    (g₀ : υ₀ = (eqToHom b₇ ⊗ₘ eqToHom b₈) ≫ ηV ≫ eqToHom b₉) :
    letI := reverseBraiding C
    (τ₂ ⊗ₘ τ₀) ≫ υ₁ = tensorμ e₂₂ e₀₂ e₂₀ e₀₀ ≫ (υ₂ ⊗ₘ υ₀) ≫ τ₁ := by
  subst a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ h₂ h₀ h₁ g₁ g₂ g₀
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_tensorHom_id]
  have hδ : @tensorμ C _ _ (reverseBraiding C) e₂₂ e₀₂ e₂₀ e₀₀ = tensorδ e₂₂ e₂₀ e₀₂ e₀₀ := rfl
  rw [hδ, h, ← Category.assoc (tensorδ _ _ _ _), tensorδ_tensorμ, Category.id_comp]

omit [MonoidalCategory P] in
/-- Composites of identities with one morphism out of a product agree. -/
theorem collect_move {a b c a₀ b₀ c₀ a₁ b₁ c₁ : C} (f : a₁ ⊗ b₁ ⟶ c₁) (ka : a = a₀) (kb : b = b₀)
    (pa : a₀ = a₁) (pb : b₀ = b₁) (pc : c₁ = c₀) (kc : c₀ = c) (la : a = a₁) (lb : b = b₁)
    (lc : c₁ = c) :
    (eqToHom ka ⊗ₘ eqToHom kb) ≫ ((eqToHom pa ⊗ₘ eqToHom pb) ≫ f ≫ eqToHom pc) ≫ eqToHom kc =
      (eqToHom la ⊗ₘ eqToHom lb) ≫ f ≫ eqToHom lc := by
  subst ka kb pa pb pc kc
  simp

end Coherence

variable {Y : NUpleSimplicialSpace.{u} (2 + 1)} (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)

/-- The chains of the first product at a value of the second index. -/
abbrev firstChains (b : SimplexCategory) : ChainDiagram.{u, u} :=
  (isSegalObject_firstDirection hY hc b).chains

/-- An operator of the second index is a map of the chains of the first product. -/
def operatorMap {b b' : SimplexCategory} (g : b' ⟶ b) :
    (firstChains hY hc b).diagram ⟶ (firstChains hY hc b').diagram where
  app a := (hoCat.map ((secondDirection Y (SimplexCategory.rev.obj a.unop)).map g.op)).toCatHom
  naturality {a a'} φ := Cat.Hom.ext (by
    change hoCat.map ((firstDirection Y b).map (SimplexCategory.rev.map φ.unop).op) ⋙
        hoCat.map ((secondDirection Y (SimplexCategory.rev.obj a'.unop)).map g.op) =
      hoCat.map ((secondDirection Y (SimplexCategory.rev.obj a.unop)).map g.op) ⋙
        hoCat.map ((firstDirection Y b').map (SimplexCategory.rev.map φ.unop).op)
    exact (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
      (firstDirection_map_comm Y (SimplexCategory.rev.map φ.unop) g)).trans (hoCat.map_comp _ _)))

/-- Operators compose as maps of chains. -/
theorem operatorMap_comp {a b c : SimplexCategory} (f : b ⟶ a) (g : c ⟶ b) :
    operatorMap hY hc f ≫ operatorMap hY hc g = operatorMap hY hc (g ≫ f) := by
  ext k : 2
  change hoCat.map ((secondDirection Y _).map f.op) ⋙
      hoCat.map ((secondDirection Y _).map g.op) = hoCat.map ((secondDirection Y _).map (g ≫ f).op)
  rw [← hoCat.map_comp, op_comp, ← Functor.map_comp]

/-- The identity operator is the identity map of chains. -/
theorem operatorMap_id (a : SimplexCategory) : operatorMap hY hc (𝟙 a) = 𝟙 _ := by
  ext k : 2
  change hoCat.map ((secondDirection Y _).map (𝟙 a).op) = 𝟭 _
  rw [op_id, CategoryTheory.Functor.map_id, hoCat.map_id]

/-- The product in a row is the image of the composition of chains. -/
theorem edgeProduct_at_operatorMap {b b' : SimplexCategory} (g : b' ⟶ b)
    (W : (firstChains hY hc b).Level ⦋2⦌)
    {t : hoCat ((firstDirection Y b').obj (op ⦋2⦌))}
    (ht : t = (ChainDiagram.levelMap (operatorMap hY hc g) ⦋2⦌).obj W)
    {x y z : hoCat ((firstDirection Y b').obj (op ⦋1⦌))}
    {hx : x = (hoCat.map ((firstDirection Y b').δ 2)).obj t}
    {hy : y = (hoCat.map ((firstDirection Y b').δ 0)).obj t}
    {hz : (hoCat.map ((firstDirection Y b').δ 1)).obj t = z}
    (kx : x = (ChainDiagram.functor (operatorMap hY hc g)).obj
      (((firstChains hY hc b).pr (SimplexCategory.δ (0 : Fin 3))).obj W))
    (ky : y = (ChainDiagram.functor (operatorMap hY hc g)).obj
      (((firstChains hY hc b).pr (SimplexCategory.δ (2 : Fin 3))).obj W))
    (kz : (ChainDiagram.functor (operatorMap hY hc g)).obj
      (((firstChains hY hc b).pr (SimplexCategory.δ (1 : Fin 3))).obj W) = z) :
    letI := (isSegalObject_firstDirection hY hc b').monoidal
    ((isSegalObject_firstDirection hY hc b').edgeProduct.at t hx hy hz).hom =
      (eqToHom kx ⊗ₘ eqToHom ky) ≫
        (ChainDiagram.imageCompIso (operatorMap hY hc g) (𝟙 ⦋2⦌) (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) W).hom ≫
          eqToHom kz := by
  let := (isSegalObject_firstDirection hY hc b').monoidal
  subst ht
  have hp : ∀ a : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌,
      ((firstChains hY hc b').pr a).obj ((ChainDiagram.levelMap (operatorMap hY hc g) ⦋2⦌).obj W) =
        (ChainDiagram.functor (operatorMap hY hc g)).obj
          (((firstChains hY hc b).pr a).obj W) := fun a =>
    Functor.congr_obj (ChainDiagram.levelMap_comp_levelFunctor (operatorMap hY hc g) a) W
  erw [(isSegalObject_firstDirection hY hc b').edgeProduct_at (𝟙 ⦋2⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id (SimplexCategory.δ (1 : Fin 3)))
    ((ChainDiagram.levelMap (operatorMap hY hc g) ⦋2⦌).obj W)
    (Functor.congr_obj (congrArg Cat.Hom.toFunctor
      ((firstChains hY hc b').diagram.map_id (op ⦋2⦌))) _).symm
    (kx.trans (hp _).symm) (ky.trans (hp _).symm) ((hp _).trans kz)]
  simp only [ChainDiagram.imageCompIso, Iso.trans_hom, ChainDiagram.tensorIso'_hom, Iso.symm_hom,
    Iso.app_hom, Iso.app_inv, ChainDiagram.edgeIso_hom_app, ChainDiagram.edgeIso_inv_app]
  exact (collect_move (C := hoCat ((firstDirection Y b').obj (op ⦋1⦌))) _ kx ky _ _ _ kz _ _ _).symm

omit hY hc in
/-- A comparison of edges at an object named otherwise. -/
theorem edgeProduct_at_eq {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)}
    [MonoidalCategory (hoCat (X.obj (op ⦋1⦌)))] (υ : EdgeProduct X)
    (t t' : hoCat (X.obj (op ⦋2⦌))) (e : t = t') {a b c : hoCat (X.obj (op ⦋1⦌))}
    {ha : a = (hoCat.map (X.δ 2)).obj t} {hb : b = (hoCat.map (X.δ 0)).obj t}
    {hc : (hoCat.map (X.δ 1)).obj t = c} :
    (υ.at t ha hb hc).hom =
      (eqToHom (ha.trans (congrArg _ e)) ⊗ₘ eqToHom (hb.trans (congrArg _ e))) ≫
        υ.hom.app t' ≫ eqToHom ((congrArg _ e).symm.trans hc) := by
  subst e
  rfl

/-- The product in a row, by the tensorator of the operator. -/
theorem edgeProduct_at_tensorator {b b' : SimplexCategory} (g : b' ⟶ b)
    (W : (firstChains hY hc b).Level ⦋2⦌)
    {x y z : hoCat ((firstDirection Y b').obj (op ⦋1⦌))}
    {hx : x = (hoCat.map ((firstDirection Y b').δ 2)).obj
      ((ChainDiagram.levelMap (operatorMap hY hc g) ⦋2⦌).obj W)}
    {hy : y = (hoCat.map ((firstDirection Y b').δ 0)).obj
      ((ChainDiagram.levelMap (operatorMap hY hc g) ⦋2⦌).obj W)}
    {hz : (hoCat.map ((firstDirection Y b').δ 1)).obj
      ((ChainDiagram.levelMap (operatorMap hY hc g) ⦋2⦌).obj W) = z}
    (kx : x = (ChainDiagram.functor (operatorMap hY hc g)).obj
      (((firstChains hY hc b).pr (SimplexCategory.δ (0 : Fin 3))).obj W))
    (ky : y = (ChainDiagram.functor (operatorMap hY hc g)).obj
      (((firstChains hY hc b).pr (SimplexCategory.δ (2 : Fin 3))).obj W))
    (kz : (ChainDiagram.functor (operatorMap hY hc g)).obj
      (((firstChains hY hc b).pr (SimplexCategory.δ (1 : Fin 3))).obj W) = z) :
    letI := (firstChains hY hc b).monoidalCategory
    letI := (firstChains hY hc b').monoidalCategory
    letI : MonoidalCategory (hoCat ((firstDirection Y b').obj (op ⦋1⦌))) :=
      (isSegalObject_firstDirection hY hc b').monoidal
    letI := ChainDiagram.functorMonoidal (operatorMap hY hc g)
    ((isSegalObject_firstDirection hY hc b').edgeProduct.at _ hx hy hz).hom =
      (eqToHom kx ⊗ₘ eqToHom ky) ≫
        (μ (ChainDiagram.functor (operatorMap hY hc g)) _ _ ≫
          (ChainDiagram.functor (operatorMap hY hc g)).map
            (ChainDiagram.compIso (P := firstChains hY hc b) (𝟙 ⦋2⦌) (Category.comp_id _)
              (Category.comp_id _) (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) W).hom) ≫
          eqToHom kz := by
  have h := edgeProduct_at_operatorMap hY hc g W rfl (hx := hx) (hy := hy) (hz := hz) kx ky kz
  rw [← ChainDiagram.functor_map_compIso] at h
  exact h

/-- **The interchange of the two products**, from the comparison of the second product as a
monoidal transformation, for the reversed braiding. -/
theorem isInterchange_of_monoidal :
    letI := (firstChains hY hc ⦋1⦌).monoidalCategory
    letI := (firstChains hY hc ⦋2⦌).monoidalCategory
    letI := ChainDiagram.functorMonoidal (operatorMap hY hc (SimplexCategory.δ (0 : Fin 3)))
    letI := ChainDiagram.functorMonoidal (operatorMap hY hc (SimplexCategory.δ (1 : Fin 3)))
    letI := ChainDiagram.functorMonoidal (operatorMap hY hc (SimplexCategory.δ (2 : Fin 3)))
    letI S₁ := ChainDiagram.functor (operatorMap hY hc (SimplexCategory.δ (2 : Fin 3)))
    letI S₂ := ChainDiagram.functor (operatorMap hY hc (SimplexCategory.δ (0 : Fin 3)))
    letI L := ChainDiagram.functor (operatorMap hY hc (SimplexCategory.δ (1 : Fin 3)))
    ∀ (br : BraidedCategory (firstChains hY hc ⦋1⦌).Underlying)
      (η : S₁.prod' S₂ ⋙ tensor (firstChains hY hc ⦋1⦌).Underlying ≅ L),
      (∀ U V, letI := br; (η.hom.app U ⊗ₘ η.hom.app V) ≫ μ L U V =
        tensorμ (S₁.obj U) (S₂.obj U) (S₁.obj V) (S₂.obj V) ≫
          (μ S₁ U V ⊗ₘ μ S₂ U V) ≫ η.hom.app (U ⊗ V)) →
      @IsInterchange Y (isSegalObject_firstDirection hY hc ⦋1⦌).monoidal
        (@reverseBraiding (firstChains hY hc ⦋1⦌).Underlying _ _ br)
        (isSegalObject_firstDirection hY hc ⦋1⦌).edgeProduct η := by
  intro br η hint t
  let h₁ := isSegalObject_firstDirection hY hc ⦋1⦌
  let P₁ := firstChains hY hc ⦋1⦌
  let P₂ := firstChains hY hc ⦋2⦌
  let := P₁.monoidalCategory
  let := P₂.monoidalCategory
  let d₀ := operatorMap hY hc (SimplexCategory.δ (0 : Fin 3))
  let d₁ := operatorMap hY hc (SimplexCategory.δ (1 : Fin 3))
  let d₂ := operatorMap hY hc (SimplexCategory.δ (2 : Fin 3))
  let := ChainDiagram.functorMonoidal d₀
  let := ChainDiagram.functorMonoidal d₁
  let := ChainDiagram.functorMonoidal d₂
  have col : ∀ j : Fin 3, (hoCat.map ((firstDirection Y ⦋2⦌).map
      (SimplexCategory.δ j).op)).obj t =
        (P₂.pr (SimplexCategory.δ j.rev)).obj t := fun j => by
    rw [← (isSegalObject_firstDirection hY hc ⦋2⦌).pr_eq (SimplexCategory.δ j.rev)
      (f' := SimplexCategory.δ j) (by rw [SimplexCategory.rev_map_δ, Fin.rev_rev])]
  let c := ChainDiagram.compIso (P := P₂) (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) t
  let U := (P₂.pr (SimplexCategory.δ (0 : Fin 3))).obj t
  let V := (P₂.pr (SimplexCategory.δ (2 : Fin 3))).obj t
  let W := (P₂.pr (SimplexCategory.δ (1 : Fin 3))).obj t
  have hn := η.hom.naturality c.hom
  have h : (η.hom.app U ⊗ₘ η.hom.app V) ≫ μ (ChainDiagram.functor d₁) U V ≫
      (ChainDiagram.functor d₁).map c.hom =
      tensorμ ((ChainDiagram.functor d₂).obj U) ((ChainDiagram.functor d₀).obj U)
          ((ChainDiagram.functor d₂).obj V) ((ChainDiagram.functor d₀).obj V) ≫
        ((μ (ChainDiagram.functor d₂) U V ≫
          (ChainDiagram.functor d₂).map c.hom) ⊗ₘ
        (μ (ChainDiagram.functor d₀) U V ≫ (ChainDiagram.functor d₀).map c.hom)) ≫
      η.hom.app W := by
    rw [← tensorHom_comp_tensorHom, Category.assoc]
    refine (reassoc_of% (hint U V)) _ |>.trans ?_
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hn.symm)
  have edge : ∀ (i j : Fin 3) (i' : Fin 3), i.rev = i' →
      (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj
        ((hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ j).op)).obj t) =
      (ChainDiagram.functor (operatorMap hY hc (SimplexCategory.δ (n := 1) j))).obj
        ((P₂.pr (SimplexCategory.δ i')).obj t) := fun i j i' h => by
    subst h
    exact (hoCatObj_map_comm Y _ _ t).symm.trans (congrArg _ (col i))
  have ec : ∀ i i' : Fin 3, i.rev = i' → (hoCat.map ((firstDirection Y ⦋2⦌).map
      (SimplexCategory.δ i).op)).obj t = (P₂.pr (SimplexCategory.δ i')).obj t := fun i i' h =>
    h ▸ col i
  dsimp only
  exact interchange_move (C := P₁.Underlying)
    (u₁ := (ChainDiagram.functor d₂).obj U) (u₂ := (ChainDiagram.functor d₀).obj U)
    (v₁ := (ChainDiagram.functor d₂).obj V) (v₂ := (ChainDiagram.functor d₀).obj V)
    (w₁ := (ChainDiagram.functor d₂).obj W) (w₂ := (ChainDiagram.functor d₀).obj W)
    (lu := (ChainDiagram.functor d₁).obj U) (lv := (ChainDiagram.functor d₁).obj V)
    (lw := (ChainDiagram.functor d₁).obj W) _ _ _ _ _ _ h _ _ _
    (edgeProduct_at_tensorator hY hc (SimplexCategory.δ (2 : Fin 3)) t
      (edge 2 2 0 rfl) (edge 0 2 2 rfl) (edge 1 2 1 rfl).symm)
    (edgeProduct_at_tensorator hY hc (SimplexCategory.δ (0 : Fin 3)) t
      (edge 2 0 0 rfl) (edge 0 0 2 rfl) (edge 1 0 1 rfl).symm)
    (edgeProduct_at_tensorator hY hc (SimplexCategory.δ (1 : Fin 3)) t
      (edge 2 1 0 rfl) (edge 0 1 2 rfl)
      (congrArg (ChainDiagram.functor d₁).obj (ec 1 1 rfl).symm))
    (@edgeProduct_at_eq (secondDirection Y ⦋1⦌) h₁.monoidal η _ _ (ec 1 1 rfl) _ _ _ _ _ _)
    (@edgeProduct_at_eq (secondDirection Y ⦋1⦌) h₁.monoidal η _ _ (ec 2 0 rfl) _ _ _ _ _ _)
    (@edgeProduct_at_eq (secondDirection Y ⦋1⦌) h₁.monoidal η _ _ (ec 0 2 rfl) _ _ _ _ _ _)

include hY hc in
/-- **The truncation is braided monoidal by the two products.** -/
theorem exists_braidedTruncationComparisons :
    ∃ (m : MonoidalCategory (BraidedTruncation Y))
      (br : @BraidedCategory (BraidedTruncation Y) _ m),
      Nonempty (@BraidedTruncationComparisons Y m br) := by
  let h₁ := isSegalObject_firstDirection hY hc ⦋1⦌
  let h₂ := isSegalObject_secondDirection hY hc
  let P₁ := firstChains hY hc ⦋1⦌
  let P₂ := firstChains hY hc ⦋2⦌
  let P₀ := firstChains hY hc ⦋0⦌
  let : MonoidalCategory P₁.Underlying := P₁.monoidalCategory
  let : MonoidalCategory P₂.Underlying := P₂.monoidalCategory
  let : MonoidalCategory P₀.Underlying := P₀.monoidalCategory
  let d₀ := operatorMap hY hc (SimplexCategory.δ (0 : Fin 3))
  let d₁ := operatorMap hY hc (SimplexCategory.δ (1 : Fin 3))
  let d₂ := operatorMap hY hc (SimplexCategory.δ (2 : Fin 3))
  let s₀ := operatorMap hY hc (SimplexCategory.σ (0 : Fin 2))
  let s₁ := operatorMap hY hc (SimplexCategory.σ (1 : Fin 2))
  let v₀ := operatorMap hY hc (SimplexCategory.δ (1 : Fin 2))
  let v₁ := operatorMap hY hc (SimplexCategory.δ (0 : Fin 2))
  let z := operatorMap hY hc (SimplexCategory.σ (0 : Fin 1))
  let := ChainDiagram.functorMonoidal d₀
  let := ChainDiagram.functorMonoidal d₁
  let := ChainDiagram.functorMonoidal d₂
  let := ChainDiagram.functorMonoidal s₀
  let := ChainDiagram.functorMonoidal s₁
  let := ChainDiagram.functorMonoidal v₀
  let := ChainDiagram.functorMonoidal v₁
  let := ChainDiagram.functorMonoidal z
  have hid : ∀ {j : Fin 3} {i : Fin 2}, SimplexCategory.δ j ≫ SimplexCategory.σ i = 𝟙 _ →
      operatorMap hY hc (SimplexCategory.σ i) ≫ operatorMap hY hc (SimplexCategory.δ j) = 𝟙 _ :=
    fun h => by rw [operatorMap_comp, h, operatorMap_id]
  have heq : ∀ {j : Fin 3} {i i' : Fin 2},
      SimplexCategory.δ j ≫ SimplexCategory.σ i =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ i' →
      operatorMap hY hc (SimplexCategory.σ i) ≫ operatorMap hY hc (SimplexCategory.δ j) =
        operatorMap hY hc (SimplexCategory.δ i') ≫
          operatorMap hY hc (SimplexCategory.σ (0 : Fin 1)) :=
    fun h => by rw [operatorMap_comp, operatorMap_comp, h]
  obtain ⟨a, haEq, ha⟩ := ChainDiagram.exists_functor_iso_id s₁ d₂ (hid (by decide))
  obtain ⟨k, hkEq, hk⟩ := ChainDiagram.exists_functor_iso_id s₁ d₁ (hid (by decide))
  obtain ⟨a', haEq', ha'⟩ := ChainDiagram.exists_functor_iso_id s₀ d₀ (hid (by decide))
  obtain ⟨k', hkEq', hk'⟩ := ChainDiagram.exists_functor_iso_id s₀ d₁ (hid (by decide))
  obtain ⟨e, heEq, he⟩ := ChainDiagram.exists_functor_iso_eq s₁ d₀ v₁ z (heq (by decide))
  obtain ⟨e', heEq', he'⟩ := ChainDiagram.exists_functor_iso_eq s₀ d₂ v₀ z (heq (by decide))
  obtain ⟨t₀, ht₀, hμ₀⟩ := ChainDiagram.exists_trivialisation z
    fun W W' => h₂.nonempty_unique_hom_zero W W'
  obtain ⟨b₀, -, hb₀⟩ :=
    ChainDiagram.exists_functor_iso_unit (𝟙 P₀.diagram) z (Category.id_comp _) t₀ ht₀ hμ₀
  obtain ⟨b, hbEq, hb⟩ := exists_iso_const _ _ _ e b₀ he hb₀
  obtain ⟨b', hbEq', hb'⟩ := exists_iso_const _ _ _ e' b₀ he' hb₀
  have : ((ChainDiagram.functor d₂).prod' (ChainDiagram.functor d₀)).IsEquivalence :=
    h₂.isEquivalence_split_of_eq (m := 1) (n := 1) rfl
      (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
      (by decide) (by decide)
  obtain ⟨br, η, hint, hs, hs'⟩ := exists_braided_of_sections (ChainDiagram.functor d₂)
    (ChainDiagram.functor d₀) (ChainDiagram.functor d₁) (𝟭 P₁.Underlying)
    (ChainDiagram.functor s₁) (ChainDiagram.functor s₀) a b k a' b' k' ha hb hk ha' hb' hk'
  refine ⟨h₁.monoidal, @reverseBraiding P₁.Underlying _ _ br, ?_⟩
  let := br
  let : MonoidalCategory (BraidedTruncation Y) := h₁.monoidal
  let : BraidedCategory (BraidedTruncation Y) := reverseBraiding P₁.Underlying
  let η' : @EdgeProduct (secondDirection Y ⦋1⦌) h₁.monoidal := η
  have hsl : @EdgeProduct.IsLeftUnitor (secondDirection Y ⦋1⦌) h₁.monoidal η' b₀.symm :=
    fun w => by
      have h := hs' w
      obtain ⟨p, hp⟩ := haEq' w
      obtain ⟨r, hr⟩ := hkEq' w
      obtain ⟨q, hq⟩ := heEq' w
      rw [hr, hbEq' w, hq, hp] at h
      exact left_unit_of_section (C := P₁.Underlying) _ (b₀.symm.app _) h p.symm q.symm r
  have hsr : @EdgeProduct.IsRightUnitor (secondDirection Y ⦋1⦌) h₁.monoidal η' b₀.symm :=
    fun w => by
      have h := hs w
      obtain ⟨p, hp⟩ := haEq w
      obtain ⟨r, hr⟩ := hkEq w
      obtain ⟨q, hq⟩ := heEq w
      rw [hr, hbEq w, hq, hp] at h
      exact right_unit_of_section (C := P₁.Underlying) _ (b₀.symm.app _) h p.symm q.symm r
  have hi := isInterchange_of_monoidal hY hc br η hint
  let A : AlongComparisons (E := BraidedTruncation Y) (𝟭 (BraidedTruncation Y)) :=
    { tensorIso := NatIso.ofComponents (fun t => h₁.edgeProduct.app t)
        fun f => h₁.edgeProduct.hom.naturality f
      unitIso := NatIso.ofComponents (fun t => h₁.edgeUnit.app t)
        fun f => h₁.edgeUnit.hom.naturality f
      stackIso := NatIso.ofComponents (fun t => η'.app t) fun f => η'.hom.naturality f
      stackUnitIso := NatIso.ofComponents (fun t => b₀.symm.app t)
        fun f => b₀.symm.hom.naturality f
      associator_eq := h₁.isAssociator
      leftUnitor_eq := h₁.isLeftUnitor
      stackLeftUnitor_eq := hsl
      stackRightUnitor_eq := hsr
      interchange_eq := hi }
  exact A.nonempty_comparisons (A.isAssociator_stackIso hY hc)

end HigherFusion

end
