/-
The pentagon of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.MuCell

/-!
# The pentagon on equivariant objects

The pentagon cells commute with the squares over the given 1-morphisms: a face of the action and
the associativity equation of a module 2-functor.

* `HigherFusion.Reduction.ModuleMerge.isCompat_pentagonator`: compatibility.
-/

universe w₁ v₁ u₁ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- An equation between pasted cells, read between two pasted squares and two 2-cells. -/
theorem legsComm_pentagon_step {P₀ P₁ P₂ P₃ Q₀ R₀ R₁ R₂ R₃ R₄ V₂ V₃ U W : B}
    {a₁ : P₀ ⟶ P₁} {a₂ : P₁ ⟶ P₂} {a₃ : P₂ ⟶ P₃} {a₄ : P₀ ⟶ Q₀} {a₅ : Q₀ ⟶ P₃} {a₆ : W ⟶ U}
    {χ₀ : P₀ ⟶ R₀} {χ₁ : P₁ ⟶ R₁} {χ₂ : V₂ ⟶ R₂} {χ₃ : V₃ ⟶ R₃} {χ₄ : W ⟶ R₄}
    {F₁ : R₀ ⟶ R₁} {F₂ : R₁ ⟶ R₂} {F₃ : R₂ ⟶ R₃} {F₄ : R₀ ⟶ R₄} {F₅ : R₄ ⟶ R₃}
    {p : P₂ ⟶ V₂} {q : V₂ ⟶ V₃} {xy : P₃ ⟶ V₃} {x : P₃ ⟶ U} {y : U ⟶ V₃} {z : Q₀ ⟶ W}
    (C₁ : a₁ ≫ χ₁ ≅ χ₀ ≫ F₁) (ω₂ : χ₁ ≫ F₂ ≅ a₂ ≫ p ≫ χ₂) (K : p ≫ q ≅ a₃ ≫ xy)
    (mxy : xy ≅ x ≫ y) (χN : q ≫ χ₃ ≅ χ₂ ≫ F₃) (ω₄ : χ₀ ≫ F₄ ≅ a₄ ≫ z ≫ χ₄)
    (N : z ≫ a₆ ≅ a₅ ≫ x) (ω₅ : χ₄ ≫ F₅ ≅ a₆ ≫ y ≫ χ₃) {s : a₁ ≫ a₂ ≫ a₃ ⟶ a₄ ≫ a₅}
    {t : F₁ ≫ F₂ ≫ F₃ ⟶ F₄ ≫ F₅}
    (h : (𝟙 (χ₀ ≫ F₁ ≫ F₂ ≫ F₃) ⊗≫ C₁.inv ▷ (F₂ ≫ F₃) ⊗≫ a₁ ◁ ω₂.hom ▷ F₃ ⊗≫
        (a₁ ≫ a₂ ≫ p) ◁ χN.inv ⊗≫ (a₁ ≫ a₂) ◁ (K ≪≫ whiskerLeftIso a₃ mxy).hom ▷ χ₃ ⊗≫
        s ▷ (x ≫ y ≫ χ₃) ⊗≫ 𝟙 (a₄ ≫ a₅ ≫ x ≫ y ≫ χ₃)) =
      𝟙 _ ⊗≫ χ₀ ◁ t ⊗≫ ω₄.hom ▷ F₅ ⊗≫ (a₄ ≫ z) ◁ ω₅.hom ⊗≫ a₄ ◁ N.hom ▷ (y ≫ χ₃) ⊗≫ 𝟙 _) :
    LegsComm
      (sqVPaste C₁ (sqVPaste ω₂.symm
        (conjSquare (pasteNat K.symm χN) (Iso.refl _) (whiskerRightIso mxy χ₃ ≪≫ α_ x y χ₃))))
      (sqVPaste ω₄.symm (pasteNat N.symm ω₅.symm)) s t := by
  have hinv : (sqVPaste C₁ (sqVPaste ω₂.symm (conjSquare (pasteNat K.symm χN) (Iso.refl _)
          (whiskerRightIso mxy χ₃ ≪≫ α_ x y χ₃)))).inv ≫ s ▷ (x ≫ y ≫ χ₃) =
      χ₀ ◁ t ≫ (sqVPaste ω₄.symm (pasteNat N.symm ω₅.symm)).inv := by
    simp only [sqVPaste, conjSquare, pasteNat, Iso.trans_inv, Iso.symm_inv, Iso.refl_inv,
      Iso.trans_hom, whiskerRightIso_inv, whiskerLeftIso_inv, whiskerRightIso_hom,
      whiskerLeftIso_hom, Category.assoc] at h ⊢
    calc
      _ = 𝟙 _ ⊗≫ (𝟙 (χ₀ ≫ F₁ ≫ F₂ ≫ F₃) ⊗≫ C₁.inv ▷ (F₂ ≫ F₃) ⊗≫ a₁ ◁ ω₂.hom ▷ F₃ ⊗≫
          (a₁ ≫ a₂ ≫ p) ◁ χN.inv ⊗≫ (a₁ ≫ a₂) ◁ (K.hom ≫ a₃ ◁ mxy.hom) ▷ χ₃ ⊗≫
          s ▷ (x ≫ y ≫ χ₃) ⊗≫ 𝟙 (a₄ ≫ a₅ ≫ x ≫ y ≫ χ₃)) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [h]; bicategory
  unfold LegsComm
  have := congrArg (fun k => (sqVPaste C₁ (sqVPaste ω₂.symm (conjSquare (pasteNat K.symm χN)
      (Iso.refl _) (whiskerRightIso mxy χ₃ ≪≫ α_ x y χ₃)))).hom ≫ k ≫
      (sqVPaste ω₄.symm (pasteNat N.symm ω₅.symm)).hom) hinv
  simpa using this

/-- The squares of a composite of two 1-morphisms with the comparison moved onto the legs. -/
theorem legsComm_comparison {a a' b b' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {u : a ⟶ a'}
    {v v' : b ⟶ b'} (n : u ≫ x' ≅ x ≫ v) (c : v' ≅ v) :
    LegsComm (n ≪≫ whiskerLeftIso x c.symm) n (𝟙 u) c.hom := by
  simp [LegsComm]

/-- Identity 2-cells between legs paste with commuting ones along a common end. -/
theorem legsComm_id_sqVPaste {a a' b b' c c' : B} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    {u : a ⟶ b} {u' : a' ⟶ b'} {v v₂ : b ⟶ c} {w w₂ : b' ⟶ c'} {n n₂ : u ≫ y ≅ x ≫ u'}
    {m : v ≫ z ≅ y ≫ w} {m₂ : v₂ ≫ z ≅ y ≫ w₂} {s : v ⟶ v₂} {t : w ⟶ w₂}
    (h : LegsComm n n₂ (𝟙 u) (𝟙 u')) (h' : LegsComm m m₂ s t) :
    LegsComm (sqVPaste n m) (sqVPaste n₂ m₂) (u ◁ s) (u' ◁ t) := by
  simpa using h.sqVPaste h'

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}

/-- The composition comparisons around a triple, as those of acting with an object. -/
theorem actComp_triple (c : C) {P Q R S V : M} {p : P ⟶ Q} {q : Q ⟶ R} {v : P ⟶ V} {x : V ⟶ S}
    {y : S ⟶ R} (e : p ≫ q ≅ v ≫ x ≫ y) :
    (A.actComp (𝟙 c) (𝟙 c) p q ≪≫ A.actHomIso (whiskerLeftIso (𝟙 c) (λ_ (𝟙 c)).symm) e ≪≫
        (A.actComp (𝟙 c) (𝟙 c ≫ 𝟙 c) v (x ≫ y)).symm ≪≫
        whiskerLeftIso _ (A.actComp (𝟙 c) (𝟙 c) x y).symm).hom =
      ((actLeft A c).mapSquare e ≪≫
        whiskerLeftIso ((actLeft A c).map v) ((actLeft A c).mapComp x y)).hom := by
  let σ : (𝟙 c ×ₘ (x ≫ y) : (c, V) ⟶ (c, R)) ⟶ (𝟙 c ≫ 𝟙 c) ×ₘ (x ≫ y) :=
    (λ_ (𝟙 c)).inv ×ₘ 𝟙 (x ≫ y)
  have hw := A.act.map₂_whisker_left (𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) σ
  have hm : ((actLeft A c).mapSquare e).hom =
      (A.actComp (𝟙 c) (𝟙 c) p q).hom ≫
        A.act.map₂ (f := (𝟙 c ≫ 𝟙 c) ×ₘ (p ≫ q)) (g := (𝟙 c ≫ 𝟙 c) ×ₘ (v ≫ x ≫ y))
          ((idNat (𝟙 c)).hom ×ₘ e.hom) ≫
        (A.act.mapComp (𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) (𝟙 c ×ₘ (x ≫ y))).hom :=
    congrArg Iso.hom (mapSquare_actLeft c e)
  have hc : ((actLeft A c).mapComp x y).hom =
      A.act.map₂ σ ≫ (A.act.mapComp (𝟙 c ×ₘ x : (c, V) ⟶ (c, S)) (𝟙 c ×ₘ y)).hom :=
    actLeft_mapComp_hom A c x y
  change (A.actComp (𝟙 c) (𝟙 c) p q).hom ≫
      A.act.map₂ (f := (𝟙 c ≫ 𝟙 c) ×ₘ (p ≫ q)) (g := (𝟙 c ≫ 𝟙 c ≫ 𝟙 c) ×ₘ (v ≫ x ≫ y))
        (𝟙 c ◁ (λ_ (𝟙 c)).inv ×ₘ e.hom) ≫
      (A.act.mapComp (𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) ((𝟙 c ≫ 𝟙 c) ×ₘ (x ≫ y))).hom ≫
      A.act.map (𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) ◁
        (A.act.mapComp (𝟙 c ×ₘ x : (c, V) ⟶ (c, S)) (𝟙 c ×ₘ y)).hom =
    ((actLeft A c).mapSquare e).hom ≫ (actLeft A c).map v ◁ ((actLeft A c).mapComp x y).hom
  rw [hm, hc]
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)).symm
  change (_ ≫ (A.act.mapComp (𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) (𝟙 c ×ₘ (x ≫ y))).hom) ≫
    A.act.map (𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) ◁ (A.act.map₂ σ ≫ _) = _
  erw [Bicategory.whiskerLeft_comp, Category.assoc]
  have hw' : (A.act.mapComp (𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) (𝟙 c ×ₘ (x ≫ y))).hom ≫
      A.act.map (𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) ◁ A.act.map₂ σ =
      A.act.map₂ ((𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) ◁ σ) ≫
        (A.act.mapComp (𝟙 c ×ₘ v : (c, P) ⟶ (c, V)) ((𝟙 c ≫ 𝟙 c) ×ₘ (x ≫ y))).hom := by
    rw [hw]; simp
  erw [reassoc_of% hw', ← A.act.map₂_comp_assoc]
  congr 2
  exact Prod.ext (by simp [σ, idNat]) (by simp [σ])

/-- Splitting twice, in the two orders. -/
theorem splitTwice {B : Type u} [Bicategory.{w, v} B] (T : M ⥤ᵖ B) {X Y Z V : M} {o : B}
    {p : X ⟶ Y} {q : Y ⟶ Z} {pq : X ⟶ Z} (m : pq ≅ p ≫ q) (r : Z ⟶ V) (χ : T.obj V ⟶ o) :
    ((whiskerRightIso (T.map₂Iso (whiskerRightIso m r ≪≫ α_ p q r) ≪≫ T.mapComp p (q ≫ r)) χ ≪≫
        α_ _ _ _) ≪≫ whiskerLeftIso (T.map p) (whiskerRightIso (T.mapComp q r) χ ≪≫ α_ _ _ _)).hom =
      (whiskerRightIso (T.mapComp pq r) χ ≪≫ α_ _ _ _).hom ≫
        (T.map₂ m.hom ≫ (T.mapComp p q).hom) ▷ (T.map r ≫ χ) ≫ (α_ _ _ _).hom := by
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom]
  simp [T.map₂_whisker_right, T.map₂_associator]

/-- An image between the comparisons of a triple and of a pair. -/
theorem map₂_of_mapComp₃ {B : Type u} [Bicategory.{w, v} B] (T : M ⥤ᵖ B) {X Y Z V U : M}
    {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V} {k : X ⟶ U} {l : U ⟶ V} (e : f ≫ g ≫ h ≅ k ≫ l) :
    (((T.mapComp f (g ≫ h)).hom ≫ T.map f ◁ (T.mapComp g h).hom) ≫
        ((T.mapComp₃ f g h).symm ≪≫ T.map₂Iso e ≪≫ T.mapComp k l).hom) ≫
      (T.mapComp k l).inv = T.map₂ e.hom := by
  simp [Pseudofunctor.mapComp₃]

namespace ModuleMerge

variable {K : Type} [Mul K] (W : ModuleMerge A K)

/-- The square of a module 2-functor after the images of two associativities. -/
def pentagonStep (a b c : C) (m : M) (i : K) :
    (actLeft A a).map (A.assocApp b c ((W.F i).obj m)) ≫
        ((actLeft A a).map ((actLeft A b).map ((W.F i).χApp c m)) ≫
          (actLeft A a).map ((W.F i).χApp b (A.actObj c m)) ≫
            (W.F i).χApp a (A.actObj b (A.actObj c m))) ≅
      ((actLeft A a).map ((W.F i).χApp (MC.tensorObj b c) m) ≫
          (W.F i).χApp a (A.actObj (MC.tensorObj b c) m)) ≫
        (W.F i).map (A.actHom (𝟙 a) (A.assocApp b c m)) :=
  Bicategory.conjSquare
    (pasteNat ((actLeft A a).mapSquare ((W.F i).ω b c m)).symm
      ((W.F i).χNat (𝟙 a) (A.assocApp b c m)))
    (Iso.refl _)
    (whiskerRightIso ((actLeft A a).mapComp ((actLeft A b).map ((W.F i).χApp c m))
        ((W.F i).χApp b (A.actObj c m))) ((W.F i).χApp a (A.actObj b (A.actObj c m))) ≪≫
      α_ _ _ _)

/-- The associativity equation of a module 2-functor between the squares of the pentagon. -/
theorem legsComm_pentagon_cell (a b c : C) (m : M) (i : K) :
    LegsComm
      (sqVPaste (W.idStep (MC.assocApp a b c) m i)
        (sqVPaste ((W.F i).ω a (MC.tensorObj b c) m).symm (W.pentagonStep a b c m i)))
      (sqVPaste ((W.F i).ω (MC.tensorObj a b) c m).symm
        (pasteNat (A.assocIdNat a b ((W.F i).χApp c m)).symm
          ((W.F i).ω a b (A.actObj c m)).symm))
      (A.pentagonator a b c ((W.F i).obj m)).hom
      (((W.F i).toPseudofunctor.mapComp₃ _ _ _).symm ≪≫
        (W.F i).toPseudofunctor.map₂Iso (A.pentagonator a b c m) ≪≫ (W.F i).mapComp _ _).hom := by
  have h := (W.F i).assoc_axiom a b c m
  rw [actComp_triple] at h
  exact legsComm_pentagon_step _ _ _ _ _ _ _ _ h

/-- The squares of a composite of pointed 1-morphisms, with the comparison moved onto the legs. -/
theorem compSq_legsComm {a b d : Pointed W.mergeData.T} (f : a ⟶ b) (g : b ⟶ d) (i : K) :
    LegsComm ((f ≫ g).sq i) (sqVPaste (f.sq i) (g.sq i)) (𝟙 (f.hom ≫ g.hom))
      ((W.F i).mapComp f.hom g.hom).hom :=
  legsComm_comparison (sqVPaste (f.sq i) (g.sq i)) ((W.F i).mapComp f.hom g.hom)

/-- The pentagon cells are compatible. -/
theorem isCompat_pentagonator (a b c : C) (x : Pointed W.mergeData.T) :
    Pointed.IsCompat
      (W.actPointed (MC.assocApp a b c) (𝟙 x) ≫ W.assocPointed a (MC.tensorObj b c) x ≫
        W.actPointed (𝟙 a) (W.assocPointed b c x))
      (W.assocPointed (MC.tensorObj a b) c x ≫ W.assocPointed a b ((W.endo c).pointedObj x))
      (A.pentagonator a b c x.obj).hom := fun i => by
  let B₁ := A.actNat (idNat (MC.assocApp a b c)) (idNat (x.pt i)).symm
  let B₂ := (A.assocIdNat a (MC.tensorObj b c) (x.pt i)).symm
  let B₃ := A.actNat (idNat (𝟙 a)) (A.assocIdNat b c (x.pt i)).symm
  let B₄ := (A.assocIdNat (MC.tensorObj a b) c (x.pt i)).symm
  let B₅ := (A.assocIdNat a b (A.actHom (𝟙 c) (x.pt i))).symm
  have h₁ : LegsComm (sqVPaste B₁ (sqVPaste B₂ B₃)) (sqVPaste B₄ B₅)
      (A.pentagonator a b c x.obj).hom (A.pentagonator a b c ((W.F i).obj x.obj)).hom := by
    have h := LegsComm.of_squareComm (A.face_pentagonator a b c (x.pt i))
    have e₁ : (sqVPaste B₁ (sqVPaste B₂ B₃)).symm =
        pasteNat (A.actNat (idNat (MC.assocApp a b c)).symm (idNat (x.pt i)))
          (pasteNat (A.assocIdNat a (MC.tensorObj b c) (x.pt i))
            (A.actNat (idNat (𝟙 a)).symm (A.assocIdNat b c (x.pt i)))) := by
      rw [sqVPaste_symm, sqVPaste_symm, ← actNat_symm, ← actNat_symm]
      rfl
    have e₂ : (sqVPaste B₄ B₅).symm = pasteNat (A.assocIdNat (MC.tensorObj a b) c (x.pt i))
        (A.assocIdNat a b (A.actHom (𝟙 c) (x.pt i))) := by
      rw [sqVPaste_symm]
      rfl
    rw [← e₁, ← e₂] at h
    exact h
  let C₃ := W.pentagonStep a b c x.obj i
  let C₅ := pasteNat (A.assocIdNat a b ((W.F i).χApp c x.obj)).symm
    ((W.F i).ω a b (A.actObj c x.obj)).symm
  have h := sqPaste2_legs h₁ (W.legsComm_pentagon_cell a b c x.obj i)
  replace h := Eq.mp (congrArg₂ (fun n m => LegsComm n m _ _)
    ((pasteNat_sqVPaste _ _ _ _).trans
      (congrArg (sqVPaste _) (pasteNat_sqVPaste _ _ _ _)))
    (pasteNat_sqVPaste _ _ _ _)) h
  let eP : (actLeft A a).map ((actLeft A b).map ((W.F i).χApp c x.obj) ≫
        (W.F i).χApp b (A.actObj c x.obj)) ≫ (W.F i).χApp a (A.actObj b (A.actObj c x.obj)) ≅
      (actLeft A a).map ((actLeft A b).map ((W.F i).χApp c x.obj)) ≫
        (actLeft A a).map ((W.F i).χApp b (A.actObj c x.obj)) ≫
          (W.F i).χApp a (A.actObj b (A.actObj c x.obj)) :=
    whiskerRightIso ((actLeft A a).mapComp ((actLeft A b).map ((W.F i).χApp c x.obj))
      ((W.F i).χApp b (A.actObj c x.obj))) _ ≪≫ α_ _ _ _
  let E := splitLeg a ((W.F i).χApp a (A.actObj b (A.actObj c x.obj))) (W.splitEnd b c x i) ≪≫
    whiskerLeftIso ((actLeft A a).map ((actLeft A b).map ((actLeft A c).map (x.pt i)))) eP
  have hS₃ : SquareComm (W.actSq (𝟙 a) (W.assocPointed b c x) i) (pasteNat B₃ C₃)
      (W.splitEnd a (MC.tensorObj b c) x i).hom E.hom := by
    have h₀ := (W.actSq_of_split (𝟙 a) (W.assocPointed b c x) i
      (Iso.refl ((actLeft A (MC.tensorObj b c)).map (x.pt i) ≫
        (W.F i).χApp (MC.tensorObj b c) x.obj))
      (W.splitEnd b c x i) (W.assocSq_split b c x i)).comp
      ((conjSquare_squareComm
        (pasteNat (A.actNat (idNat (𝟙 a)) ((W.F i).ω b c x.obj).symm)
          ((W.F i).χNat (𝟙 a) (A.assocApp b c x.obj))) (Iso.refl _) eP).whiskerLeft B₃)
    have e₀ : pasteNat B₃ (Bicategory.conjSquare
        (pasteNat (A.actNat (idNat (𝟙 a)) ((W.F i).ω b c x.obj).symm)
          ((W.F i).χNat (𝟙 a) (A.assocApp b c x.obj))) (Iso.refl _) eP) = pasteNat B₃ C₃ := by
      rw [← mapSquare_actLeft, Pseudofunctor.mapSquare_symm]
      rfl
    have e₁ : (W.splitEnd a (MC.tensorObj b c) x i).hom =
        (splitLeg a ((W.F i).χApp a (A.actObj (MC.tensorObj b c) x.obj))
          (Iso.refl ((actLeft A (MC.tensorObj b c)).map (x.pt i) ≫
            (W.F i).χApp (MC.tensorObj b c) x.obj))).hom ≫
        (actLeft A a).map ((actLeft A (MC.tensorObj b c)).map (x.pt i)) ◁ (Iso.refl _).hom :=
      ((congrArg (_ ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans ((Category.comp_id _).trans
        (congrArg (fun t => t ▷ _ ≫ (α_ _ _ _).hom)
          ((congrArg (· ≫ _) ((actLeft A a).map₂_id _)).trans (Category.id_comp _))))).symm
    exact (congrArg₂ (fun n s => SquareComm _ n s _) e₀ e₁.symm).mp h₀
  have hS : SquareComm
      (sqVPaste (pasteNat B₁ (W.idStep (MC.assocApp a b c) x.obj i))
        (sqVPaste (W.assocSq a (MC.tensorObj b c) x i) (W.actSq (𝟙 a) (W.assocPointed b c x) i)))
      (sqVPaste (pasteNat B₁ (W.idStep (MC.assocApp a b c) x.obj i))
        (sqVPaste (pasteNat B₂ ((W.F i).ω a (MC.tensorObj b c) x.obj).symm) (pasteNat B₃ C₃)))
      (Iso.refl _).hom E.hom :=
    (SquareComm.refl _).sqVPaste ((W.assocSq_split a (MC.tensorObj b c) x i).sqVPaste hS₃)
  have hT : SquareComm
      (sqVPaste (W.assocSq (MC.tensorObj a b) c x i)
        (W.assocSq a b ((W.endo c).pointedObj x) i))
      (sqVPaste (pasteNat B₄ ((W.F i).ω (MC.tensorObj a b) c x.obj).symm) (pasteNat B₅ C₅))
      (Iso.refl _).hom E.hom := by
    have hN := SquareComm.inv ((actLeft A (MC.tensorObj a b)).mapComp _ _).symm
      (A.mergeRight₂ a b _ _)
      (assocIdNat_symm_mapComp (c := a) (d := b) (A.actHom (𝟙 c) (x.pt i))
        ((W.F i).χApp c x.obj))
    have h₀ := (W.assocSq_split a b ((W.endo c).pointedObj x) i).comp
      ((hN.whiskerRight ((W.F i).ω a b (A.actObj c x.obj)).symm).comp
        (SquareComm.associator_hom _ _ _))
    have e₂ : (A.mergeRight₂ a b (A.actHom (𝟙 c) (x.pt i)) ((W.F i).χApp c x.obj)).inv =
        (actLeft A a).map₂ ((actLeft A b).mapComp _ _).hom ≫ ((actLeft A a).mapComp _ _).hom := by
      rw [actLeft_mapComp_hom, actLeft_mapComp_hom]
      rfl
    have e₃ : E.hom = (W.splitEnd a b ((W.endo c).pointedObj x) i).hom ≫
        (A.mergeRight₂ a b (A.actHom (𝟙 c) (x.pt i)) ((W.F i).χApp c x.obj)).inv ▷ _ ≫
          (α_ _ _ _).hom := by
      rw [e₂]
      exact splitTwice (actLeft A a) ((actLeft A b).mapComp _ _) _ _
    have e₄ : (W.splitEnd (MC.tensorObj a b) c x i).hom =
        𝟙 _ ≫ (whiskerRightIso ((actLeft A (MC.tensorObj a b)).mapComp _ _) _ ≪≫
          α_ _ _ _).hom := (Category.id_comp _).symm
    refine (W.assocSq_split (MC.tensorObj a b) c x i).sqVPaste ?_
    exact (congrArg₂ (fun s t => SquareComm _ _ s t) e₄.symm e₃.symm).mp h₀
  have hfin := LegsComm.congr_ends (Iso.refl _).symm E.symm
    (SquareComm.inv (Iso.refl _) E hS) (SquareComm.inv (Iso.refl _) E hT) h
  have hid := (legsComm_id_sqVPaste (W.actSq_id (MC.assocApp a b c) x i)
    (LegsComm.refl (sqVPaste (W.assocSq a (MC.tensorObj b c) x i)
      (W.actSq (𝟙 a) (W.assocPointed b c x) i)))).comp hfin
  have hc₁ := (W.compSq_legsComm (W.actPointed (MC.assocApp a b c) (𝟙 x))
    (W.assocPointed a (MC.tensorObj b c) x ≫ W.actPointed (𝟙 a) (W.assocPointed b c x)) i).comp
    (legsComm_id_sqVPaste (LegsComm.refl _)
      (W.compSq_legsComm (W.assocPointed a (MC.tensorObj b c) x)
        (W.actPointed (𝟙 a) (W.assocPointed b c x)) i))
  have hall := hc₁.comp hid
  erw [Bicategory.whiskerLeft_id, Bicategory.whiskerLeft_id,
    Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp] at hall
  refine LegsComm.trans_right ((W.F i).mapComp _ _).symm ?_ hall
  exact map₂_of_mapComp₃ (W.F i).toPseudofunctor _

end ModuleMerge

end HigherFusion.Reduction
