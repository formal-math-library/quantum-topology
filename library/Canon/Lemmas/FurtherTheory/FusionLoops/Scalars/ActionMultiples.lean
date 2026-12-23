import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.LoopAction
import Canon.Lemmas.FurtherTheory.FusionLoops.Fus.PathScalars
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.Horizontal

/-!
# The action of loops and scalars

* `map_eq_smul_of_isUnitMultiple`: the action of loops is linear.
* `isLinearFor_centre`: the functor to the centre is linear.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite MonoidalCategory _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Lifts

variable {K A L A' B Φ : Type*} [Category K] [Category A] [Category L] [Category A'] [Category B]
  [Category Φ] [Preadditive Φ] [Linear ℂ Φ]

/-- Let a functor `N` of two variables be read through lifts of pairs. If lifts with equal first
and related second projections have composites that are read as `z`-multiples, then `N` carries
related morphisms in the second variable to `z`-multiples. -/
theorem map_eq_smul_of_lifts (F₁ : K ⥤ A) (F₂ : K ⥤ L) (G : K ⥤ A') [(F₁.prod' F₂).Full]
    [(F₁.prod' F₂).EssSurj] {Ψ : Type*} [Category Ψ] (RA : A ⥤ Ψ) [RA.EssSurj] {RA' : A' ⥤ Φ}
    (RL : L ⥤ B) (N : Ψ × B ⥤ Φ) (α : (F₁.prod' F₂ ⋙ RA.prod RL) ⋙ N ≅ G ⋙ RA')
    (rel : ∀ {p q : L}, (p ⟶ q) → (p ⟶ q) → Prop)
    (hrel : ∀ {p q p' q' : L} {η θ : p ⟶ q}, rel η θ → ∀ (l : p' ⟶ p) (r : q ⟶ q'),
      rel (l ≫ η ≫ r) (l ≫ θ ≫ r))
    {z : ℂ} (hlift : ∀ {P Q : K} (w w' : P ⟶ Q), F₁.map w = F₁.map w' →
      rel (F₂.map w) (F₂.map w') → RA'.map (G.map w') = z • RA'.map (G.map w))
    {p q : L} {η θ : p ⟶ q} (H : rel η θ) {b b' : Ψ} (v : b ⟶ b') :
    N.map (Prod.mkHom v (RL.map θ)) = z • N.map (Prod.mkHom v (RL.map η)) := by
  let F := F₁.prod' F₂
  let g := RA.objPreimage b
  let e := RA.objObjPreimageIso b
  let i := F.objObjPreimageIso (g, p)
  let j := F.objObjPreimageIso (g, q)
  let w := fun μ : p ⟶ q => F.preimage (i.hom ≫ Prod.mkHom (𝟙 g) μ ≫ j.inv)
  have hw : ∀ μ, F.map (w μ) = i.hom ≫ Prod.mkHom (𝟙 g) μ ≫ j.inv := fun μ => F.map_preimage _
  have h₁ : F₁.map (w η) = F₁.map (w θ) :=
    (congrArg Prod.fst (hw η)).trans (congrArg Prod.fst (hw θ)).symm
  have h₂ : rel (F₂.map (w η)) (F₂.map (w θ)) := by
    have e₁ : F₂.map (w η) = i.hom.2 ≫ η ≫ j.inv.2 := congrArg Prod.snd (hw η)
    have e₂ : F₂.map (w θ) = i.hom.2 ≫ θ ≫ j.inv.2 := congrArg Prod.snd (hw θ)
    rw [e₁, e₂]
    exact hrel H _ _
  have hμ : ∀ μ, Prod.mkHom v (RL.map μ) =
      ((Prod.mkHom e.inv (𝟙 _) : (b, RL.obj p) ⟶ (RA.prod RL).obj (g, p)) ≫
          (RA.prod RL).map i.inv) ≫ (RA.prod RL).map (F.map (w μ)) ≫
        (RA.prod RL).map j.hom ≫ Prod.mkHom (e.hom ≫ v) (𝟙 _) := fun μ => by
    rw [hw, Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    refine Prod.ext ?_ ?_ <;> simp [Prod.mkHom]
  have hα : ∀ μ, N.map ((RA.prod RL).map (F.map (w μ))) =
      α.hom.app _ ≫ RA'.map (G.map (w μ)) ≫ α.inv.app _ := fun μ =>
    (NatIso.naturality_2 α (w μ)).symm
  simp only [hμ, N.map_comp, hα, hlift _ _ h₁ h₂, Linear.comp_smul, Linear.smul_comp,
    Category.assoc]

end Lifts

universe v w v' w'

section Action

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X) {u x : X.Obj}
  {f : (X.homSpace u x).Obj} {Φ : Type w'} [Category.{v'} Φ] [MonoidalCategory Φ] [Preadditive Φ]
  [Linear ℂ Φ] (E : EndComparisons (X.homSpace u x) f Φ)
  {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  (LC : GridComparisons X x B) (h : (ArrowOver u x).Obj) (hh : objMap (arrowOverFst u x) h = f)

include hX

/-- **The action of loops is linear.** Let `N` be a functor through which composition with the
loops is read, as the action `loopAction` is, and `rel` a relation on loops stable under
composition. If composites of witnesses with equal first and related second sides are read as
`z`-multiples, then `N` carries related loops to `z`-multiples. -/
theorem map_eq_smul_of_realize_iso (N : Φ × B ⥤ Φ)
    (α : (sourceReading E LC h hh).realize ⋙ N ≅ (compositeReading E h hh).realize)
    (rel : ∀ {p q : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x))},
      (p ⟶ q) → (p ⟶ q) → Prop)
    (hrel : ∀ {p q p' q'} {η θ : p ⟶ q}, rel η θ → ∀ (l : p' ⟶ p) (r : q ⟶ q'),
      rel (l ≫ η ≫ r) (l ≫ θ ≫ r))
    {z : ℂ} (hcomp : ∀ {P Q} (w w' : P ⟶ Q),
      (pushArrow (witnessFirst u x) (objMap_witnessFirst_base h hh)).map w =
          (pushArrow (witnessFirst u x) (objMap_witnessFirst_base h hh)).map w' →
        rel ((pushArrow (witnessSecond u x) (objMap_witnessSecond_base h)).map w)
            ((pushArrow (witnessSecond u x) (objMap_witnessSecond_base h)).map w') →
          E.realize.map ((pushArrow (witnessComposite u x)
              (objMap_witnessComposite_base h hh)).map w') =
            z • E.realize.map ((pushArrow (witnessComposite u x)
              (objMap_witnessComposite_base h hh)).map w))
    {p q} {η θ : p ⟶ q} (H : rel η θ) {b b' : Φ} (v : b ⟶ b') :
    N.map (Prod.mkHom v (LC.realize.map θ)) = z • N.map (Prod.mkHom v (LC.realize.map η)) := by
  have := isEquivalence_pushArrows (isPairSpan_witness u x hX)
    (objMap (overWitness u x) h) (objMap_witnessFirst_base h hh) (objMap_witnessSecond_base h)
  have : E.realize.IsEquivalence := E.isEquivalence
  exact map_eq_smul_of_lifts
    (pushArrow (witnessFirst u x) (objMap_witnessFirst_base h hh))
    (pushArrow (witnessSecond u x) (objMap_witnessSecond_base h))
    (pushArrow (witnessComposite u x) (objMap_witnessComposite_base h hh)) E.realize LC.realize
    N α rel hrel hcomp H v

/-- The composites may be compared along any space over the composable pairs that has a path from
the second side to a chosen arrow: the witnesses are one. -/
theorem map_eq_smul_of_paths (N : Φ × B ⥤ Φ)
    (α : (sourceReading E LC h hh).realize ⋙ N ≅ (compositeReading E h hh).realize)
    (rel : ∀ {p q : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x))},
      (p ⟶ q) → (p ⟶ q) → Prop)
    (hrel : ∀ {p q p' q'} {η θ : p ⟶ q}, rel η θ → ∀ (l : p' ⟶ p) (r : q ⟶ q'),
      rel (l ≫ η ≫ r) (l ≫ θ ≫ r))
    {z : ℂ} (hpath : ∀ {Z : NUpleSimplicialSpace.{0} (n + 1 + 1)}
        (r : Z ⟶ NUpleSimplicialSpace.compSpace (n := n + 1 + 1) X u x x)
      (H : Z ⟶ pathUple (NUpleSimplicialSpace.homSpace (n := n + 1 + 1) X x x))
          {d₂ d₁ : Z ⟶ NUpleSimplicialSpace.homSpace (n := n + 1 + 1) X u x}
      {d₀ : Z ⟶ NUpleSimplicialSpace.homSpace (n := n + 1 + 1) X x x}, r ≫
          NUpleSimplicialSpace.compFirst (n := n + 1 + 1) X u x x = d₂ → r ≫
          NUpleSimplicialSpace.compComposite (n := n + 1 + 1) X u x x = d₁ →
      H ≫ pathUple.ev _ 0 = r ≫ NUpleSimplicialSpace.compSecond (n := n + 1 + 1) X u x x → H ≫
          pathUple.ev _ 1 = d₀ →
      ∀ {s : Z.Obj} (hf : objMap d₂ s = f) (hg : objMap d₀ s = X.idHom x) (hk : objMap d₁ s = f)
        {G₂ G₀ G₁}, G₂ = pushArrow d₂ hf → G₀ = pushArrow d₀ hg → G₁ = pushArrow d₁ hk →
        ∀ {P Q : hoCat (Z.homSpace s s)} (w w' : P ⟶ Q), G₂.map w = G₂.map w' →
        rel (G₀.map w) (G₀.map w') → E.realize.map (G₁.map w') = z • E.realize.map (G₁.map w))
    {p q} {η θ : p ⟶ q} (H : rel η θ) {b b' : Φ} (v : b ⟶ b') :
    N.map (Prod.mkHom v (LC.realize.map θ)) = z • N.map (Prod.mkHom v (LC.realize.map η)) :=
  map_eq_smul_of_realize_iso hX E LC h hh N α rel hrel
    (fun w w' h₁ h₂ => hpath (Z := WitnessSpace u x) (d₂ := witnessFirst u x)
        (d₁ := witnessComposite u x)
      (d₀ := witnessSecond u x) (hoPullbackFunctor.fst _ _) (pullbackPath _ _) rfl rfl
      (pullbackPath_ev_zero _ _) ((pullbackPath_ev_one _ _).trans (Category.comp_id _))
      (objMap_witnessFirst_base h hh) (objMap_witnessSecond_base h)
      (objMap_witnessComposite_base h hh) rfl rfl rfl w w' h₁ h₂) H v

end Action

/-- Products along a functor that factors. -/
theorem isUnitMultiple_map_iff_of_eq_comp {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {x y : (C.obj (1 : ℕ)).Obj} {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {K M : Type*}
    [Category K] [Category M] {H : K ⥤ hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}
    {F : K ⥤ M} {G : M ⥤ hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} (e : H = F ⋙ G)
    {p q : K} (w w' : p ⟶ q) {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
    (φ : a ⟶ a) :
    IsUnitMultiple φ (H.map w) (H.map w') ↔
      IsUnitMultiple φ (G.map (F.map w)) (G.map (F.map w')) := by
  subst e
  exact Iff.rfl

/-- Morphisms identified by a functor that factors. -/
theorem map_map_eq_of_eq_comp {K M L : Type*} [Category K] [Category M] [Category L] {H : K ⥤ L}
    {F : K ⥤ M} {G : M ⥤ L} (e : H = F ⋙ G) {p q : K} {w w' : p ⟶ q} (h : H.map w = H.map w') :
    G.map (F.map w) = G.map (F.map w') := by
  subst e
  exact h

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {u x : (C.obj (1 : ℕ)).Obj}

include hC

/-- Composition along an object of cells of a space mapping to the witnesses: where the first
sides agree, products of the second sides give products of the composites. -/
theorem isUnitMultiple_horizontal_map {x y z : (C.obj (1 : ℕ)).Obj}
    {Z : NUpleSimplicialSpace.{0} 2} (r : Z ⟶ (C.obj (1 : ℕ)).compSpace x y z)
    {d₂ : Z ⟶ (C.obj (1 : ℕ)).homSpace x y} {d₀ : Z ⟶ (C.obj (1 : ℕ)).homSpace y z}
    {d₁ : Z ⟶ (C.obj (1 : ℕ)).homSpace x z}
    (e₂ : r ≫ (C.obj (1 : ℕ)).compFirst x y z = d₂)
    (e₀ : r ≫ (C.obj (1 : ℕ)).compSecond x y z = d₀)
    (e₁ : r ≫ (C.obj (1 : ℕ)).compComposite x y z = d₁) {s s' : Z.Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {g g' : ((C.obj (1 : ℕ)).homSpace y z).Obj}
    {k k' : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    (hf : objMap d₂ s = f) (hf' : objMap d₂ s' = f') (hg : objMap d₀ s = g)
    (hg' : objMap d₀ s' = g') (hk : objMap d₁ s = k) (hk' : objMap d₁ s' = k')
    {p q : hoCat (Z.homSpace s s')} (w w' : p ⟶ q)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (h₁ : (hoCat.map (homSpaceMapOfEq d₂ hf hf')).map w =
      (hoCat.map (homSpaceMapOfEq d₂ hf hf')).map w')
    (h₀ : IsUnitMultiple φ ((hoCat.map (homSpaceMapOfEq d₀ hg hg')).map w)
      ((hoCat.map (homSpaceMapOfEq d₀ hg hg')).map w')) :
    IsUnitMultiple φ ((hoCat.map (homSpaceMapOfEq d₁ hk hk')).map w)
      ((hoCat.map (homSpaceMapOfEq d₁ hk hk')).map w') := by
  have g₂ : objMap ((C.obj (1 : ℕ)).compFirst x y z) (objMap r s) = f :=
    (congrArg (fun t => objMap t s) e₂).trans hf
  have g₂' : objMap ((C.obj (1 : ℕ)).compFirst x y z) (objMap r s') = f' :=
    (congrArg (fun t => objMap t s') e₂).trans hf'
  have g₀ : objMap ((C.obj (1 : ℕ)).compSecond x y z) (objMap r s) = g :=
    (congrArg (fun t => objMap t s) e₀).trans hg
  have g₀' : objMap ((C.obj (1 : ℕ)).compSecond x y z) (objMap r s') = g' :=
    (congrArg (fun t => objMap t s') e₀).trans hg'
  have g₁ : objMap ((C.obj (1 : ℕ)).compComposite x y z) (objMap r s) = k :=
    (congrArg (fun t => objMap t s) e₁).trans hk
  have g₁' : objMap ((C.obj (1 : ℕ)).compComposite x y z) (objMap r s') = k' :=
    (congrArg (fun t => objMap t s') e₁).trans hk'
  have key := (isUnitMultiple_horizontal hC g₂ g₂' g₀ g₀' g₁ g₁'
    ((hoCat.map (homSpaceMap r s s')).map w) ((hoCat.map (homSpaceMap r s s')).map w') φ).2
  dsimp only [Nat.reduceAdd] at key
  have f₁ := map_homSpaceMapOfEq_factor r _ e₁ hk hk' g₁ g₁'
  have f₂ := map_homSpaceMapOfEq_factor r _ e₂ hf hf' g₂ g₂'
  have f₀ := map_homSpaceMapOfEq_factor r _ e₀ hg hg' g₀ g₀'
  dsimp only [Nat.reduceAdd] at f₁ f₂ f₀
  exact (isUnitMultiple_map_iff_of_eq_comp f₁ w w' φ).2 (key (map_map_eq_of_eq_comp f₂ h₁)
    ((isUnitMultiple_map_iff_of_eq_comp f₀ w w' φ).1 h₀))

/-- Composition over a path at the second side: where the first sides agree, products at the end
of the path give products of the composites. -/
theorem isUnitMultiple_composite_of_path {x y z : (C.obj (1 : ℕ)).Obj}
    {Z : NUpleSimplicialSpace.{0} 2} (r : Z ⟶ (C.obj (1 : ℕ)).compSpace x y z)
    (H : Z ⟶ pathUple ((C.obj (1 : ℕ)).homSpace y z))
    {d₂ : Z ⟶ (C.obj (1 : ℕ)).homSpace x y} {d₀ : Z ⟶ (C.obj (1 : ℕ)).homSpace y z}
    {d₁ : Z ⟶ (C.obj (1 : ℕ)).homSpace x z}
    (e₂ : r ≫ (C.obj (1 : ℕ)).compFirst x y z = d₂)
    (e₁ : r ≫ (C.obj (1 : ℕ)).compComposite x y z = d₁)
    (h₀ : H ≫ pathUple.ev _ 0 = r ≫ (C.obj (1 : ℕ)).compSecond x y z)
    (h₁ : H ≫ pathUple.ev _ 1 = d₀) {s s' : Z.Obj}
    {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj} {g g' : ((C.obj (1 : ℕ)).homSpace y z).Obj}
    {k k' : ((C.obj (1 : ℕ)).homSpace x z).Obj}
    (hf : objMap d₂ s = f) (hf' : objMap d₂ s' = f') (hg : objMap d₀ s = g)
    (hg' : objMap d₀ s' = g') (hk : objMap d₁ s = k) (hk' : objMap d₁ s' = k')
    {G₂ : hoCat (Z.homSpace s s') ⥤ hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')}
    {G₀ : hoCat (Z.homSpace s s') ⥤ hoCat (((C.obj (1 : ℕ)).homSpace y z).homSpace g g')}
    {G₁ : hoCat (Z.homSpace s s') ⥤ hoCat (((C.obj (1 : ℕ)).homSpace x z).homSpace k k')}
    (j₂ : G₂ = hoCat.map (homSpaceMapOfEq d₂ hf hf'))
    (j₀ : G₀ = hoCat.map (homSpaceMapOfEq d₀ hg hg'))
    (j₁ : G₁ = hoCat.map (homSpaceMapOfEq d₁ hk hk'))
    {p q : hoCat (Z.homSpace s s')} (w w' : p ⟶ q)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    (hfirst : G₂.map w = G₂.map w') (hsecond : IsUnitMultiple φ (G₀.map w) (G₀.map w')) :
    IsUnitMultiple φ (G₁.map w) (G₁.map w') := by
  subst j₂ j₀ j₁
  exact isUnitMultiple_horizontal_map hC r e₂ rfl e₁ hf hf' rfl rfl hk hk' w w' hfirst
    (isUnitMultiple_pathEnd hC H h₀ h₁ rfl rfl hg hg' hsecond)

variable {f : (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x).Obj}
  {Φ : Type*} [Category Φ] [MonoidalCategory Φ] [Preadditive Φ] [Linear ℂ Φ]
  (E : EndComparisons (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x) f Φ)
  {B : Type*} [Category B] [MonoidalCategory B] [BraidedCategory B]
  (LC : GridComparisons (n := 0) (C.obj (1 : ℕ)) x B) (h : (ArrowOver (n := 0 + 1) u x).Obj)
  (hh : objMap (arrowOverFst (n := 0 + 1) u x) h = f)
  {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a} {z : ℂ}

-- Comparing the levels of the spaces of arrows at `0 + 1` and `1` takes long.
set_option maxHeartbeats 400000 in
/-- **The action of loops is linear.** If the comparison of the endomorphisms of `f` turns
products with `φ` into `z`-multiples, so does any functor through which composition with the
loops is read, in the loop. -/
theorem map_eq_smul_of_isUnitMultiple (N : Φ × B ⥤ Φ)
    (α : (sourceReading E LC h hh).realize ⋙ N ≅ (compositeReading E h hh).realize)
    (hE : ∀ {g g' : hoCat (((C.obj (1 : ℕ)).homSpace u x).homSpace f f)} {η θ : g ⟶ g'},
      IsUnitMultiple φ η θ → E.realize.map θ = z • E.realize.map η)
    {p q} {η θ : p ⟶ q} (H : IsUnitMultiple φ η θ) {b b' : Φ} (v : b ⟶ b') :
    N.map (Prod.mkHom v (LC.realize.map θ)) = z • N.map (Prod.mkHom v (LC.realize.map η)) :=
  map_eq_smul_of_paths (hC.2 (1 : ℕ)) E LC h hh N α (fun η θ => IsUnitMultiple φ η θ)
    (fun m l r => m.comp hC l r)
    (fun {_} r H {_ _ _} e₂ e₁ h₀ h₁ {_} hf hg hk {_ _ _} j₂ j₀ j₁ {_ _} w w' hfirst hsecond => hE
      (isUnitMultiple_composite_of_path hC r H e₂ e₁ h₀ h₁ hf hf hg hg hk hk j₂ j₀ j₁ w w' hfirst
        hsecond))
    H v

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite MonoidalCategory _root_.HigherCat HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {u x : (C.obj (1 : ℕ)).Obj}
  {f : (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x).Obj}
  {Φ : Type*} [Category Φ] [MonoidalCategory Φ] [Preadditive Φ] [Linear ℂ Φ]
  [MonoidalPreadditive Φ] [MonoidalLinear ℂ Φ]
  (E : EndComparisons (NUpleSimplicialSpace.homSpace (n := 0 + 1 + 1) (C.obj (1 : ℕ)) u x) f Φ)
  {B : Type*} [Category B] [MonoidalCategory B] [BraidedCategory B]
  (LC : GridComparisons (n := 0) (C.obj (1 : ℕ)) x B) (h : (ArrowOver (n := 0 + 1) u x).Obj)
  (hh : objMap (arrowOverFst (n := 0 + 1) u x) h = f)
  (S : ℂ → ∀ {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}, (a ⟶ a) → Prop)

include hC in
/-- **The functor to the centre is linear.** Let `N` be a monoidal functor through which
composition with the loops is read, associative as an action. If the comparison of the
endomorphisms of `f` turns the products with endomorphisms of the unit of class `S z` into
`z`-multiples, so does the functor from the loops to the centre of these endomorphisms that `N`
gives. -/
theorem isLinearFor_centre (N : Φ × B ⥤ Φ) [N.Monoidal]
    (α : (sourceReading E LC h hh).realize ⋙ N ≅ (compositeReading E h hh).realize)
    (T : ActionAssociator N)
    (hE : ∀ {z : ℂ} {a} {φ : a ⟶ a}, S z φ →
      ∀ {g g' : hoCat (((C.obj (1 : ℕ)).homSpace u x).homSpace f f)} {η θ : g ⟶ g'},
        IsUnitMultiple φ η θ → E.realize.map θ = z • E.realize.map η) :
    IsLinearFor (fun z {_ _} η θ => IsMultipleBy (S z) η θ) (LC.realize ⋙ T.centre) := by
  intro z p q η θ hm
  obtain ⟨a, φ, hφ, H⟩ := hm
  refine TensorCat.DrinfeldCenter.hom_ext ?_
  exact map_eq_smul_of_isUnitMultiple hC E LC h hh N α (hE hφ) H (𝟙 (𝟙_ Φ))

end HigherFusion

end

end FurtherTheory.FusionLoops
