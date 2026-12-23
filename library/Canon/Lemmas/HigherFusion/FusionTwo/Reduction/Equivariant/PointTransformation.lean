/-
The 1-morphisms into the images of equivariant objects as module transformations.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.LiftTransformation
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Semisimple

/-!
# The tautological transformations of equivariant objects

For a module 2-functor into equivariant objects the 1-morphisms into the images form module
transformations from its underlying module 2-functor to the composites with those of the action:
their laws are the compatibility of its cells with the squares.

* `CategoryTheory.Bicategory.legsComm_composite_step_converse`: the equation at two objects, read
  back from the squares.
* `HigherFusion.Reduction.ModuleMerge.pointTransformation`: the transformations.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A change of the second legs of two squares can be undone. -/
theorem legsComm_congr_right_cancel {a b a' b' : B} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v v' v₂ v₂' : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ⟶ u₂}
    {t : v ⟶ v₂} (c : v ≅ v') (d : v₂ ≅ v₂') {t' : v' ⟶ v₂'}
    (ht : c.hom ≫ t' = t ≫ d.hom)
    (h : LegsComm (n ≪≫ whiskerLeftIso x c) (m ≪≫ whiskerLeftIso x d) s t') :
    LegsComm n m s t := by
  unfold LegsComm at *
  rw [← cancel_mono (x ◁ d.hom)]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc] at h ⊢
  rw [h, ← whiskerLeft_comp, ← whiskerLeft_comp, ht]

/-- The naturality, read back from the squares. -/
theorem legsComm_composite_natural_converse {a b a₁ b₁ R R' R₁ R₁' V V' : B} {g : a ⟶ b}
    {χ : a ⟶ R} {χ' : b ⟶ R'} {fx : R ⟶ R'} {P : R ⟶ R₁} {P' : R' ⟶ R₁'} {fR : R₁ ⟶ R₁'}
    {pa : a ⟶ a₁} {pb : b ⟶ b₁} {g₁ : a₁ ⟶ b₁} {χ₀ : a₁ ⟶ V} {χ₀' : b₁ ⟶ V'} {fg : V ⟶ V'}
    {fχ : V ⟶ R₁} {fχ' : V' ⟶ R₁'} (Nχ : g ≫ χ' ≅ χ ≫ fx) (Np : fx ≫ P' ≅ P ≫ fR)
    (A : g ≫ pb ≅ pa ≫ g₁) (M₀ : g₁ ≫ χ₀' ≅ χ₀ ≫ fg) (Mχ : fg ≫ fχ' ≅ fχ ≫ fR)
    (c : (pa ≫ χ₀) ≫ fχ ≅ χ ≫ P) (c' : (pb ≫ χ₀') ≫ fχ' ≅ χ' ≫ P')
    (h : LegsComm (sqVPaste (pasteNat A M₀) c'.symm) (sqVPaste c.symm Np) Nχ.hom Mχ.hom) :
    g ◁ (c'.symm ≪≫ α_ pb χ₀' fχ').hom ≫ (pasteNat A (pasteNat M₀ Mχ)).hom =
      (pasteNat Nχ Np).hom ≫ (c.symm ≪≫ α_ pa χ₀ fχ).hom ▷ fR := by
  simp only [LegsComm, sqVPaste, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (((α_ g χ' P').inv ≫ 𝟙 _) ≫ (((α_ g χ' P').hom ≫ g ◁ c'.inv ≫
          (α_ g (pb ≫ χ₀') fχ').inv ≫ ((α_ g pb χ₀').inv ≫ A.hom ▷ χ₀' ≫ (α_ pa g₁ χ₀').hom ≫
            pa ◁ M₀.hom ≫ (α_ pa χ₀ fg).inv) ▷ fχ' ≫ (α_ (pa ≫ χ₀) fg fχ').hom) ≫
          (pa ≫ χ₀) ◁ Mχ.hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

/-- The equation at one object, read back from the squares. -/
theorem legsComm_composite_unit_converse {O O' R₀ R₀' R₃ R₃' V₀ : B} {χI : O ⟶ R₀}
    {Sη : R₀ ⟶ R₃} {η : O ⟶ R₃} {P₀ : R₀ ⟶ R₀'} {P₃ : R₃ ⟶ R₃'} {fη : R₀' ⟶ R₃'} {px : O ⟶ O'}
    {η' : O' ⟶ R₃'} {χ₀ : O' ⟶ V₀} {fχ : V₀ ⟶ R₀'} {fη₀ : V₀ ⟶ R₃'} (γS : η ≅ χI ≫ Sη)
    (nη : Sη ≫ P₃ ≅ P₀ ≫ fη) (cI : (px ≫ χ₀) ≫ fχ ≅ χI ≫ P₀) (N : px ≫ η' ≅ η ≫ P₃)
    (γF : η' ≅ χ₀ ≫ fη₀) (t : fη₀ ≅ fχ ≫ fη)
    (h : LegsComm (N.symm ≪≫ whiskerLeftIso px γF ≪≫ (α_ px χ₀ fη₀).symm)
      (sqVPaste cI.symm nη) γS.hom t.hom) :
    γS.hom ▷ P₃ ⊗≫ χI ◁ nη.hom ⊗≫ (cI.symm ≪≫ α_ px χ₀ fχ).hom ▷ fη =
      N.inv ⊗≫ px ◁ (γF ≪≫ whiskerLeftIso χ₀ t ≪≫ (α_ χ₀ fχ fη).symm).hom ⊗≫ 𝟙 _ := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ (γS.hom ▷ P₃ ≫ (α_ χI Sη P₃).hom ≫ χI ◁ nη.hom ≫ (α_ χI P₀ fη).inv ≫
          cI.inv ▷ fη ≫ (α_ (px ≫ χ₀) fχ fη).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [h]; bicategory

/-- **The equation at two objects, read back from the squares**, when the last 1-morphism into an
image is an equivalence: the equation has exactly one solution. -/
theorem legsComm_composite_step_converse {O O' R₀ R₀' R₃ R₃' Q Q' Q₁ Q₁' W V₀ V₁ V₂ : B}
    {χab : O ⟶ R₀}
    {Sα : R₀ ⟶ R₃} {P₀ : R₀ ⟶ R₀'} {P₃ : R₃ ⟶ R₃'} {fα : R₀' ⟶ R₃'} {px : O ⟶ O'}
    {χ₀ : O' ⟶ V₀} {fχ : V₀ ⟶ R₀'} {α : O ⟶ Q} {s₁ : Q ⟶ Q₁} {χa : Q₁ ⟶ R₃} {P₁ : Q₁ ⟶ Q₁'}
    {χ₁ : Q₁' ⟶ V₁} {fa : V₁ ⟶ R₃'} {x : Q ⟶ Q'} {y : Q' ⟶ W} {w : W ⟶ Q₁'} {z : Q' ⟶ Q₁'}
    {xy : Q ⟶ W} {χ₂ : W ⟶ V₂} {f₁ : V₂ ⟶ V₁} {α' : O' ⟶ Q'} {fαS : V₀ ⟶ V₂}
    (hP₃ : IsEquivalence P₃)
    (nα : Sα ≫ P₃ ≅ P₀ ≫ fα) (cab : χab ≫ P₀ ≅ px ≫ χ₀ ≫ fχ)
    (ca : χa ≫ P₃ ≅ P₁ ≫ χ₁ ≫ fa) (K : s₁ ≫ P₁ ≅ x ≫ z) (mq : y ≫ w ≅ z) (mpy : xy ≅ x ≫ y)
    (K₀ : s₁ ≫ P₁ ≅ xy ≫ w) (hK : K.hom = K₀.hom ≫ mpy.hom ▷ w ≫ (α_ x y w).hom ≫ x ◁ mq.hom)
    (χN : w ≫ χ₁ ≅ χ₂ ≫ f₁) (N : α ≫ x ≅ px ≫ α') (ωF : χ₀ ≫ fαS ≅ α' ≫ y ≫ χ₂)
    (ωS : χab ≫ Sα ≅ α ≫ s₁ ≫ χa) (t : fχ ≫ fα ≅ fαS ≫ f₁ ≫ fa)
    (h : LegsComm (sqVPaste (cab ≪≫ (α_ px χ₀ fχ).symm) nα)
      (sqVPaste (pasteNat N ωF.symm)
        (sqVPaste
          (conjSquare (pasteNat K₀ χN) (whiskerRightIso mpy χ₂ ≪≫ α_ x y χ₂) (Iso.refl _))
          (ca ≪≫ (α_ P₁ χ₁ fa).symm)))
      ωS.hom t.hom) :
    χab ◁ nα.inv ⊗≫ ωS.hom ▷ P₃ ⊗≫ (α ≫ s₁) ◁ ca.hom ⊗≫ α ◁ K.hom ▷ (χ₁ ≫ fa) =
      𝟙 _ ⊗≫ cab.hom ▷ fα ⊗≫ px ◁ (α_ χ₀ fχ fα ≪≫ whiskerLeftIso χ₀ t ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ωF (f₁ ≫ fa) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso α' (α_ _ _ _ ≪≫ whiskerLeftIso y ((α_ _ _ _).symm ≪≫
          whiskerRightIso χN.symm fa ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso mq (χ₁ ≫ fa))).hom ⊗≫ N.inv ▷ (z ≫ χ₁ ≫ fa) ⊗≫ 𝟙 _ := by
  let pre : χab ≫ P₀ ≫ fα ≅ (χab ≫ Sα) ≫ P₃ :=
    whiskerLeftIso χab nα.symm ≪≫ (α_ _ _ _).symm
  let post : (α ≫ s₁ ≫ χa) ≫ P₃ ≅ α ≫ (x ≫ z) ≫ χ₁ ≫ fa :=
    α_ _ _ _ ≪≫ whiskerLeftIso α (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerLeftIso (α ≫ s₁) ca ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso α ((α_ _ _ _).symm ≪≫ whiskerRightIso K _)
  let rhs : χab ≫ P₀ ≫ fα ≅ α ≫ (x ≫ z) ≫ χ₁ ≫ fa :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso cab fα ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso px (α_ χ₀ fχ fα ≪≫ whiskerLeftIso χ₀ t ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ωF (f₁ ≫ fa) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso α' (α_ _ _ _ ≪≫ whiskerLeftIso y ((α_ _ _ _).symm ≪≫
          whiskerRightIso χN.symm fa ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso mq (χ₁ ≫ fa))) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso N.symm _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso α (α_ _ _ _).symm
  have := HigherFusion.Reduction.isEquivalence_postcomp hP₃ O
  let ω₀ : χab ≫ Sα ≅ α ≫ s₁ ≫ χa :=
    ((postcomposing O R₃ R₃').obj P₃).preimageIso (pre.symm ≪≫ rhs ≪≫ post.symm)
  have e : ω₀.hom ▷ P₃ = pre.inv ≫ rhs.hom ≫ post.inv :=
    ((postcomposing O R₃ R₃').obj P₃).map_preimage _
  have h₀ : χab ◁ nα.inv ⊗≫ ω₀.hom ▷ P₃ ⊗≫ (α ≫ s₁) ◁ ca.hom ⊗≫ α ◁ K.hom ▷ (χ₁ ≫ fa) =
      𝟙 _ ⊗≫ cab.hom ▷ fα ⊗≫ px ◁ (α_ χ₀ fχ fα ≪≫ whiskerLeftIso χ₀ t ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ωF (f₁ ≫ fa) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso α' (α_ _ _ _ ≪≫ whiskerLeftIso y ((α_ _ _ _).symm ≪≫
          whiskerRightIso χN.symm fa ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso mq (χ₁ ≫ fa))).hom ⊗≫ N.inv ▷ (z ≫ χ₁ ≫ fa) ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (pre.hom ≫ ω₀.hom ▷ P₃ ≫ post.hom) ⊗≫ 𝟙 _ := by
        simp only [pre, post, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
          whiskerRightIso_hom]
        bicategory
      _ = 𝟙 _ ⊗≫ rhs.hom ⊗≫ 𝟙 _ := by rw [e]; simp
      _ = _ := by
        simp only [rhs, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
        bicategory
  have hu : ω₀.hom = ωS.hom := HigherFusion.Reduction.legsComm_unique hP₃
    (legsComm_composite_step nα cab ca K mq mpy K₀ hK χN N ωF ω₀ t h₀) h
  rwa [hu] at h₀

end CategoryTheory.Bicategory

namespace HigherFusion.Reduction.ModuleMerge

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u} [Bicategory.{w, v} M] {A : ModuleTwoCategory MC M}
  {K : Type} [Mul K] {N : Type u₂} [Bicategory.{w₂, v₂} N] {B : ModuleTwoCategory MC N}
  {W : ModuleMerge A K}

/-- The 1-morphisms into the images of the values as a pseudonatural transformation. -/
def pointTrans (G : ModuleTwoFunctor B W.equivariantModule) (g : K) :
    (underlying G).toPseudofunctor ⟶ ((underlying G).comp (W.F g)).toPseudofunctor where
  app X := (G.obj X).pt g
  naturality f := (G.map f).1.sq g
  naturality_naturality η := (G.map₂ η).2 g
  naturality_id X := by
    have h := (G.mapId X).hom.2 g
    change ((G.map (𝟙 X)).1.sq g).hom ≫ (G.obj X).pt g ◁ ((W.F g).map₂ (G.mapId X).hom.1 ≫
      ((W.F g).mapId (G.obj X).obj).hom) = (G.mapId X).hom.1 ▷ (G.obj X).pt g ≫
        (λ_ _).hom ≫ (ρ_ _).inv
    change (G.mapId X).hom.1 ▷ (G.obj X).pt g ≫
      (Pointed.idSq (G.obj X).toPointed g).hom = _ at h
    rw [Bicategory.whiskerLeft_comp, ← reassoc_of% h]
    simp [Pointed.idSq]
  naturality_comp {X Y Z} f f' := by
    have h := (G.mapComp f f').hom.2 g
    change ((G.map (f ≫ f')).1.sq g).hom ≫ (G.obj X).pt g ◁ ((W.F g).map₂ (G.mapComp f f').hom.1 ≫
      ((W.F g).mapComp (G.map f).1.hom (G.map f').1.hom).hom) =
      (G.mapComp f f').hom.1 ▷ (G.obj Z).pt g ≫ (α_ _ _ _).hom ≫
        (G.map f).1.hom ◁ ((G.map f').1.sq g).hom ≫ (α_ _ _ _).inv ≫
          ((G.map f).1.sq g).hom ▷ _ ≫ (α_ _ _ _).hom
    change (G.mapComp f f').hom.1 ▷ (G.obj Z).pt g ≫
      (Pointed.compSq (G.map f).1 (G.map f').1 g).hom = _ at h
    rw [Bicategory.whiskerLeft_comp, ← reassoc_of% h]
    simp [Pointed.compSq, sqVPaste]

/-- **The tautological transformations**: the 1-morphisms into the images of the values. -/
def pointTransformation (G : ModuleTwoFunctor B W.equivariantModule) (g : K) :
    underlying G ⟶ (underlying G).comp (W.F g) where
  trans := pointTrans G g
  comparison c X := (G.χApp c X).1.sq g ≪≫ α_ _ _ _
  comparison_naturality {c c' X Y} f x := by
    refine legsComm_composite_natural_converse ((underlying G).χNat f x)
      ((G.map (B.actHom f x)).1.sq g) (A.actNat (idNat f) ((G.map x).1.sq g))
      ((W.F g).χNat f (G.map x).1.hom)
      ((W.F g).toPseudofunctor.mapSquare ((underlying G).χNat f x))
      ((G.χApp c X).1.sq g).symm ((G.χApp c' Y).1.sq g).symm ?_
    exact legsComm_congr_right_cancel ((W.F g).mapComp _ _).symm ((W.F g).mapComp _ _).symm
      (mapSquare_hom_comp_inv (W.F g).toPseudofunctor _).symm ((G.χNat f x).hom.2 g)
  assoc_axiom a b X := by
    rw [actComp_refl]
    refine legsComm_composite_step_converse ((G.obj (B.actObj a (B.actObj b X))).pt_isEquivalence g)
      ((G.map (B.assocApp a b X)).1.sq g)
      ((G.χApp (MC.tensorObj a b) X).1.sq g ≪≫ α_ _ _ _)
      ((G.χApp a (B.actObj b X)).1.sq g ≪≫ α_ _ _ _)
      (A.actNat (idNat (𝟙 a)) ((G.χApp b X).1.sq g ≪≫ α_ _ _ _))
      (A.mergeRight a ((W.F g).χApp b (G.obj X).obj) ((W.F g).map (G.χApp b X).1.hom))
      ((actLeft A a).mapComp ((actLeft A b).map ((G.obj X).pt g))
        ((W.F g).χApp b (G.obj X).obj))
      (A.actNat (idNat (𝟙 a)) ((G.χApp b X).1.sq g))
      ?_
      ((W.F g).χNat (𝟙 a) (G.χApp b X).1.hom) (A.assocIdNat a b ((G.obj X).pt g)).symm
      ((W.F g).ω a b (G.obj X).obj) ((underlying G).ω a b X)
      (((W.F g).mapComp _ _).symm ≪≫ (W.F g).toPseudofunctor.map₂Iso ((underlying G).ω a b X) ≪≫
        (W.F g).toPseudofunctor.mapComp₃ _ _ _) ?_
    · refine (congrArg Iso.hom (mapSquare_actLeft a _)).symm.trans
        ((mapSquare_assoc_end (actLeft A a) _).trans ?_)
      erw [← mapSquare_actLeft, actLeft_mapComp_inv]
      have e : ((G.χApp b X).1.sq g ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm = (G.χApp b X).1.sq g :=
        Iso.ext ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)))
      rw [e]
      rfl
    · have hc := (G.ω a b X).hom.2 g
      let v := W.assocPointed a b (G.obj X).toPointed
      let u := W.actPointed (𝟙 a) (G.χApp b X).1
      let z := (G.χApp a (B.actObj b X)).1
      have hl := W.compSq_legsComm (G.χApp (MC.tensorObj a b) X).1 (G.map (B.assocApp a b X)).1 g
      have hl' := LegsComm.inv (Iso.refl _) ((W.F g).mapComp _ _) hl
      have hr := (W.compSq_legsComm v (u ≫ z) g).comp
        (legsComm_id_sqVPaste (LegsComm.refl _) (W.compSq_legsComm u z g))
      have h := (hl'.comp hc).comp hr
      erw [Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at h
      have hm : SquareComm
          (sqVPaste (W.assocSq a b (G.obj X).toPointed g)
            (sqVPaste (W.actSq (𝟙 a) (G.χApp b X).1 g) (z.sq g)))
          (sqVPaste (pasteNat (A.assocIdNat a b ((G.obj X).pt g)).symm
              ((W.F g).ω a b (G.obj X).obj).symm)
            (sqVPaste (Bicategory.conjSquare (W.actSq (𝟙 a) (G.χApp b X).1 g)
                (W.splitEnd a b (G.obj X).toPointed g) (Iso.refl _))
              (z.sq g)))
          (Iso.refl _).hom (Iso.refl _).hom :=
        (W.assocSq_split a b (G.obj X).toPointed g).sqVPaste
          ((conjSquare_squareComm _ _ _).sqVPaste (SquareComm.refl _))
      replace h := LegsComm.congr_ends (Iso.refl _) (Iso.refl _) (SquareComm.refl _) hm h
      have e₁ : ((G.χApp (MC.tensorObj a b) X).1.sq g ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm =
          (G.χApp (MC.tensorObj a b) X).1.sq g := Iso.ext ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)))
      have e₂ : (z.sq g ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm = z.sq g := Iso.ext
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _)))
      rw [e₁, e₂]
      have hs : (G.ω a b X).hom.1 ≫ 𝟙 (v.hom ≫ (u ≫ z).hom) = (G.ω a b X).hom.1 :=
        Category.comp_id _
      refine (congr (congrArg (LegsComm _ _) hs) ?_).mp h
      exact (Category.assoc _ _ _).trans rfl
  unit_axiom X := by
    refine legsComm_composite_unit_converse ((underlying G).γ X) ((G.map (B.unitApp X)).1.sq g)
      ((G.χApp MC.tensorUnit.unit X).1.sq g).symm (A.unitNat ((G.obj X).pt g))
      ((W.F g).γ (G.obj X).obj)
      ((W.F g).toPseudofunctor.map₂Iso ((underlying G).γ X) ≪≫ (W.F g).mapComp _ _) ?_
    have h := ((G.γ X).hom.2 g).comp
      (W.compSq_legsComm (G.χApp MC.tensorUnit.unit X).1 (G.map (B.unitApp X)).1 g)
    erw [Category.comp_id] at h
    exact h

/-- The tautological transformation of the forgetful module 2-functor. -/
def ptTransformation (W : ModuleMerge A K) (g : K) :
    W.forgetModule ⟶ W.forgetModule.comp (W.F g) :=
  pointTransformation (ModuleTwoFunctor.id W.equivariantModule) g

end HigherFusion.Reduction.ModuleMerge
