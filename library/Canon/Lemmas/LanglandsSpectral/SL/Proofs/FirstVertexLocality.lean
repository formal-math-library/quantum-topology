import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.GammaDiagonal
import Canon.Lemmas.InfinityCat.UniqueLiftsHomotopy
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.BaseChangeLocality

/-!
# Locality along the total space of a diagram of discrete left fibrations

Let `F : D ⥤ SSet` come with a cocone `a` to `Y` whose legs have unique lifts from the first
vertex, and suppose that for each vertex `y` of `Y` the category of the points over `y` has an
initial object.  Then left fibrations are local along the map to `Y` from the covariant mapping
simplex of `F`: `Y` is the homotopy colimit of `F`.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.

## Main definitions and results

* `LanglandsSpectral.totalDesc a`: the map from the mapping simplex.
* `LanglandsSpectral.fibrePoints a y`: the points over a vertex.
* `LanglandsSpectral.isLocalAlong_totalDesc`: the locality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {D : Type u} [SmallCategory D] {F : D ⥤ SSet.{u}} {Y R : SSet.{u}}
  (a : F ⟶ (Functor.const D).obj Y)

/-- The map from the covariant mapping simplex given by a cocone. -/
def totalDesc : firstVertexSimplex F ⟶ Y where
  app d := ↾fun x => (a.app (x.1.obj 0)).app d x.2
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨c, x⟩ => ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (a.naturality (c.map (homOfLE (Fin.zero_le _)))) d') _).trans
        (NatTrans.naturality_apply (a.app (c.obj 0)) θ x)

/-- The vertices over `y` of the values of the diagram. -/
def fibrePoints (y : Y _⦋0⦌) : D ⥤ Type u where
  obj J := {x : (F.obj J) _⦋0⦌ // (a.app J).app _ x = y}
  map f := ↾fun x => ⟨(F.map f).app _ x.1,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (a.naturality f) _) x.1).trans x.2⟩
  map_id J := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id J) _) x.1)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f g) _) x.1)

/-- A homotopy in a discrete left fibration is determined by its start and its image. -/
theorem homotopy_ext {K X S : SSet.{u}} {p : X ⟶ S} (hp : IsDiscreteLeftFibration p)
    {G G' : K ⊗ Δ[1] ⟶ X} (h₀ : SSet.ι₀ ≫ G = SSet.ι₀ ≫ G') (h : G ≫ p = G' ≫ p) : G = G' := by
  refine hp.hom_ext h fun v => ?_
  have hE : (homotopyEdge G v.1).edge = (homotopyEdge G' v.1).edge := hp.simplex_ext
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _) (by
      rw [vertexOf_zero_one, vertexOf_zero_one, (homotopyEdge G v.1).src_eq,
        (homotopyEdge G' v.1).src_eq, h₀])
  have h₁ := congrArg (X.δ 0) hE
  rw [(homotopyEdge G v.1).tgt_eq, (homotopyEdge G' v.1).tgt_eq] at h₁
  obtain hv | hv := prod_stdSimplex_one_vertex v
  · rw [hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) v.1
  · rw [hv]
    exact h₁

/-- An operator followed by the map of a simplex is the map of the restricted simplex. -/
theorem map_yonedaEquiv_symm_comp {X S : SSet.{u}} {n m : SimplexCategory} (θ : m ⟶ n)
    (x : X.obj (op n)) (f : X ⟶ S) :
    SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm x ≫ f =
      SSet.yonedaEquiv.symm (f.app _ (X.map θ.op x)) := by
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  rfl

/-- Every vertex of a constant simplex is the given one. -/
theorem vertexOf_map_const {X : SSet.{u}} (n : SimplexCategory) (x : X _⦋0⦌)
    (i : Fin (n.len + 1)) : vertexOf (X.map (n.const ⦋0⦌ 0).op x) i = x :=
  (Functor.map_comp_apply X _ _ x).symm.trans
    ((congrArg (fun g => X.map g x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
      (Functor.map_id_apply X _ x))

/-- A cylinder identifies the homotopy classes of its ends. -/
theorem mk_eq_of_cylinder {K X : SSet.{u}} {f g : K ⟶ X} (H : K ⊗ Δ[1] ⟶ X)
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g) :
    HigherCat.HomotopyClass.mk f = HigherCat.HomotopyClass.mk g :=
  HigherCat.HomotopyClass.mk_eq_of_homotopy (SSet.RelativeMorphism.Homotopy.mk H h₀ h₁
    (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim))

/-- A simplicial set whose identity has the class of a constant map is weakly contractible. -/
theorem isWeakEquivalence_toPoint_of_mk_eq {X : SSet.{u}} (x : X _⦋0⦌)
    (h : HigherCat.HomotopyClass.mk (SSet.const x : X ⟶ X) = HigherCat.HomotopyClass.mk (𝟙 X)) :
    HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from X) :=
  HigherCat.isWeakEquivalence_of_homotopyInverse _ (SSet.const x) (by rw [SSet.comp_const, h])
    (congrArg _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

section

variable (hd : ∀ J, IsDiscreteLeftFibration (a.app J))
  (hI : ∀ y : Y _⦋0⦌, ∃ i : (fibrePoints a y).Elements, Nonempty (IsInitial i))
  (ω : R ⟶ Y) (H : R ⊗ Δ[1] ⟶ R) (r₀ : R _⦋0⦌) (hH₀ : SSet.ι₀ ≫ H = 𝟙 R)
  (hH₁ : SSet.ι₁ ≫ H = SSet.const r₀)

include hd hI hH₀ hH₁ in
/-- The base change of the mapping simplex along a contracted simplicial set is contractible. -/
theorem isWeakEquivalence_toPoint_baseChange_totalDesc :
    HigherCat.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from
      (SSet.baseChange.complex ω (totalDesc a) : SSet.{u})) := by
  let W : SSet.{u} := (SSet.baseChange.complex ω (totalDesc a) : SSet.{u})
  -- the lifts of the paths of the contraction
  have hlift : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d),
      ∃ L : (SSet.stdSimplex.obj d.unop : SSet.{u}) ⊗ Δ[1] ⟶ F.obj (w.1.1.1.obj 0),
        SSet.ι₀ ≫ L = SSet.yonedaEquiv.symm w.1.1.2 ∧
        L ≫ a.app _ = SSet.yonedaEquiv.symm w.1.2 ▷ Δ[1] ≫ H ≫ ω := fun {d} w => by
    have h0 : SSet.ι₀ ≫ SSet.yonedaEquiv.symm w.1.2 ▷ Δ[1] ≫ H ≫ ω =
        SSet.yonedaEquiv.symm w.1.1.2 ≫ a.app (w.1.1.1.obj 0) := by
      rw [SSet.ι₀_comp_assoc, reassoc_of% hH₀]
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact w.2.symm
    obtain ⟨L, hL, -, hL₀⟩ := (hd (w.1.1.1.obj 0)).leftFibrations.exists_homotopy_lift
      (⊥ : (SSet.stdSimplex.obj d.unop : SSet.{u}).Subcomplex).ι _
      (fst _ _ ≫ (⊥ : (SSet.stdSimplex.obj d.unop : SSet.{u}).Subcomplex).ι ≫
        SSet.yonedaEquiv.symm w.1.1.2) _
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) h0.symm
      (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
    exact ⟨L, hL₀, hL⟩
  choose L hL₀ hLa using @hlift
  let z : ∀ d : SimplexCategoryᵒᵖ, (SSet.stdSimplex.obj d.unop : SSet.{u}).obj d := fun d =>
    SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let zp : ∀ (d : SimplexCategoryᵒᵖ), (Δ[1] : SSet.{u}).obj d →
      ((SSet.stdSimplex.obj d.unop : SSet.{u}) ⊗ Δ[1]).obj d := fun d φ => ⟨z d, φ⟩
  have hnat : ∀ {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (w : W.obj d),
      L (W.map θ w) = SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ L w ≫
        F.map (w.1.1.1.map (homOfLE (Fin.zero_le _))) := by
    intro d d' θ w
    refine homotopy_ext (hd _) ?_ ?_
    · exact (hL₀ _).trans (((SSet.ι₀_comp_assoc _ _).trans ((congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hL₀ w)))).trans
          (map_yonedaEquiv_symm_comp θ.unop w.1.1.2 _))).symm)
    · have hr : SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm w.1.2 =
          SSet.yonedaEquiv.symm (R.map θ w.1.2) :=
        (congrArg (_ ≫ ·) (Category.comp_id _).symm).trans
          (map_yonedaEquiv_symm_comp θ.unop w.1.2 (𝟙 R))
      refine (hLa _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (SSet.stdSimplex.map θ.unop ▷ Δ[1] ≫ ·)
        ((Category.assoc _ _ _).trans
          ((congrArg (L w ≫ ·) ((a.naturality (w.1.1.1.map
            (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0))))).trans (Category.comp_id _))).trans
              (hLa w)))).trans
          ?_)
      exact (comp_whiskerRight_assoc _ _ _ _).symm.trans
        (congrArg (fun q => q ▷ Δ[1] ≫ H ≫ ω) hr)
  -- the homotopy
  let M : W ⊗ Δ[1] ⟶ W :=
    { app := fun d => ↾fun p => ⟨(⟨p.1.1.1.1, (L p.1).app d (zp d p.2)⟩,
          H.app d (p.1.1.2, p.2)), by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hLa p.1) d) (zp d p.2)).trans ?_
        exact congrArg (fun r => ω.app d (H.app d (r, p.2)))
          (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _ |>.trans (R.map_id_apply _ _))⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
        · refine Sigma.ext rfl (heq_of_eq ?_)
          change (L (W.map θ p.1)).app d' (zp d' _) = _
          rw [hnat θ p.1]
          change (F.map _).app d' ((L p.1).app d' _) = (F.map _).app d' ((F.obj _).map θ _)
          refine congrArg ((F.map (p.1.1.1.1.map (homOfLE (Fin.zero_le _)))).app d') ?_
          refine Eq.trans ?_ (NatTrans.naturality_apply (L p.1) θ (zp d p.2))
          refine congrArg ((L p.1).app d') (Prod.ext ?_ rfl)
          exact SSet.stdSimplex.objEquiv.injective
            (show 𝟙 d'.unop ≫ θ.unop = θ.unop ≫ 𝟙 d.unop by simp)
        · exact NatTrans.naturality_apply H θ (⟨p.1.1.2, p.2⟩ : (R ⊗ Δ[1] : SSet.{u}).obj d) }
  have hM₀ : SSet.ι₀ ≫ M = 𝟙 W := by
    ext d w
    refine Subtype.ext (Prod.ext (Sigma.ext rfl (heq_of_eq ?_)) ?_)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hL₀ w) d) (z d)).trans ?_
      exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ _).trans (Functor.map_id_apply _ _ _)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hH₀ d) w.1.2
  -- its end lies over one vertex and factors through the points over it
  let y₀ := ω.app _ r₀
  let P := fibrePoints a y₀
  let e : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d), (F.obj (w.1.1.1.obj 0)).obj d :=
    fun {d} w => (SSet.ι₁ ≫ L w).app d (z d)
  have hea : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d),
      (a.app _).app d (e w) = Y.map (d.unop.const ⦋0⦌ 0).op y₀ := fun {d} w => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hLa w) d) _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply ω (d.unop.const ⦋0⦌ 0).op r₀)
    exact congrArg (ω.app d) ((ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) _).trans rfl)
  let v : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d), P.obj (w.1.1.1.obj 0) := fun {d} w =>
    ⟨vertexOf (e w) 0, by
      rw [← vertexOf_app, hea]
      exact vertexOf_map_const d.unop y₀ 0⟩
  have hev : ∀ {d : SimplexCategoryᵒᵖ} (w : W.obj d),
      e w = (F.obj _).map (d.unop.const ⦋0⦌ 0).op (v w).1 := fun {d} w => by
    refine (hd _).simplex_ext ?_ ?_
    · rw [NatTrans.naturality_apply, (v w).2, hea]
      rfl
    · exact (vertexOf_map_const d.unop (v w).1 0).symm
  let ψ : nerve P.Elements ⟶ W :=
    { app := fun d => ↾fun c => ⟨((⟨c ⋙ CategoryOfElements.π P,
          (F.obj _).map (d.unop.const ⦋0⦌ 0).op (c.obj 0).2.1⟩ : FirstVertexCell F d),
          R.map (d.unop.const ⦋0⦌ 0).op r₀), by
        refine (NatTrans.naturality_apply (a.app _) _ _).trans ?_
        exact (congrArg (Y.map (d.unop.const ⦋0⦌ 0).op) (c.obj 0).2.2).trans
          (NatTrans.naturality_apply ω _ r₀).symm⟩
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun c => Subtype.ext (Prod.ext ?_ ?_)
        · refine Sigma.ext rfl (heq_of_eq ?_)
          change (F.obj _).map _ (c.obj (θ.unop.toOrderHom 0)).2.1 =
            (F.map ((c.map (homOfLE (Fin.zero_le _))).1)).app d'
              ((F.obj _).map θ ((F.obj _).map _ (c.obj 0).2.1))
          rw [← Functor.map_comp_apply, NatTrans.naturality_apply]
          exact congrArg₂ (fun g x => (F.obj _).map g x) (Quiver.Hom.unop_inj rfl)
            (congrArg Subtype.val (c.map (homOfLE (Fin.zero_le _))).2).symm
        · change R.map _ r₀ = R.map θ (R.map _ r₀)
          rw [← Functor.map_comp_apply]
          rfl }
  let ρ : W ⟶ nerve P.Elements :=
    { app := fun d => ↾fun w => liftElements P w.1.1.1 (v w)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        refine elements_simplex_ext P _ _ ?_ ?_
        · rfl
        refine (liftElements_obj_zero P (W.map θ w).1.1.1 (v (W.map θ w))).trans ?_
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        have hz : (SSet.stdSimplex.map θ.unop).app d' (z d') =
            (SSet.stdSimplex.obj d.unop : SSet.{u}).map θ (z d) :=
          SSet.stdSimplex.objEquiv.injective
            (show 𝟙 d'.unop ≫ θ.unop = θ.unop ≫ 𝟙 d.unop by simp)
        have hA : e (W.map θ w) = (F.map (w.1.1.1.map (homOfLE (Fin.zero_le _)))).app d'
            ((F.obj _).map θ (e w)) := by
          refine (congrArg (fun G => (SSet.ι₁ ≫ G).app d' (z d')) (hnat θ w)).trans ?_
          refine congrArg ((F.map (w.1.1.1.map (homOfLE (Fin.zero_le _)))).app d') ?_
          exact (congrArg (fun t => (SSet.ι₁ ≫ L w).app d' t) hz).trans
            (NatTrans.naturality_apply (SSet.ι₁ ≫ L w) θ (z d))
        change vertexOf (e (W.map θ w)) 0 = (F.map _).app _ (v w).1
        refine (congrArg (vertexOf · 0) hA).trans ((vertexOf_app _ _ _).trans ?_)
        refine congrArg ((F.map (w.1.1.1.map (homOfLE (Fin.zero_le _)))).app (op ⦋0⦌)) ?_
        refine (congrArg (fun t => vertexOf ((F.obj _).map θ t) 0) (hev w)).trans ?_
        refine Eq.trans (congrArg (vertexOf · 0) ((Functor.map_comp_apply _ _ _ _).symm.trans ?_))
          (vertexOf_map_const d'.unop (v w).1 0)
        exact congrArg (fun g => (F.obj _).map g (v w).1)
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)) }
  have hM₁ : SSet.ι₁ ≫ M = ρ ≫ ψ := by
    ext d w
    refine Subtype.ext (Prod.ext (Sigma.ext rfl (heq_of_eq ?_)) ?_)
    · refine (hev w).trans ?_
      exact congrArg (fun t : P.obj (w.1.1.1.obj 0) => (F.obj _).map (d.unop.const ⦋0⦌ 0).op t.1)
        (eq_of_heq (Sigma.mk.inj (liftElements_obj_zero P w.1.1.1 (v w))).2).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH₁ d) w.1.2).trans rfl
  obtain ⟨i, ⟨hi⟩⟩ := hI y₀
  let α : (Functor.const P.Elements).obj i ⟶ 𝟭 _ :=
    { app := fun j => hi.to j
      naturality := fun _ _ _ => hi.hom_ext _ _ }
  refine isWeakEquivalence_toPoint_of_mk_eq (ψ.app _ (nerveEquiv.symm i)) ?_
  have hN : HigherCat.HomotopyClass.mk (SSet.const (ψ.app _ (nerveEquiv.symm i)) : W ⟶ W) =
      HigherCat.HomotopyClass.mk (ρ ≫ ψ) := by
    refine mk_eq_of_cylinder (ρ ▷ Δ[1] ≫ HigherCat.nerveHomotopyMap α ≫ ψ) ?_ ?_
    · rw [SSet.ι₀_comp_assoc, ← Category.assoc SSet.ι₀, HigherCat.nerveHomotopyMap_ι₀]
      have : nerveMap ((Functor.const P.Elements).obj i) =
          SSet.const (nerveEquiv.symm i : (nerve P.Elements) _⦋0⦌) := by
        ext d c
        rfl
      refine (congrArg (fun m => ρ ≫ m ≫ ψ) this).trans ?_
      exact (congrArg (ρ ≫ ·) (SSet.const_comp _ _)).trans (SSet.comp_const _ _)
    · rw [SSet.ι₁_comp_assoc, ← Category.assoc SSet.ι₁, HigherCat.nerveHomotopyMap_ι₁]
      rfl
  exact hN.trans (mk_eq_of_cylinder M hM₀ hM₁).symm

end

/-- **Left fibrations are local along the mapping simplex of a diagram of discrete left
fibrations** whose points over each vertex have an initial object. -/
theorem isLocalAlong_totalDesc [SSet.Quasicategory Y] (hd : ∀ J, IsDiscreteLeftFibration (a.app J))
    (hI : ∀ y : Y _⦋0⦌, ∃ i : (fibrePoints a y).Elements, Nonempty (IsInitial i))
    {B : SSet.{u}} (w : Y ⟶ B) {W : Over B} (hW : SSet.leftFibrations W.hom) :
    SSet.IsLocalAlong (Over.homMk (totalDesc a) rfl :
      Over.mk (totalDesc a ≫ w) ⟶ Over.mk w) W := by
  refine isLocalAlong_of_isWeakEquivalence_baseChange _ (q := 𝟙 Y)
    (show SSet.leftFibrations (𝟙 Y) from MorphismProperty.rlp_of_isIso _ (𝟙 Y)) (fun y => ?_) hW
  let ω := SSet.overVertex.forget y
  let H := SSet.overVertex.collapse y
  have h₀ : SSet.ι₀ ≫ H = 𝟙 _ := altSliceOver.ι₀_collapse y
  have h₁ : SSet.ι₁ ≫ H = SSet.const (SSet.overVertex.idVertex y) := altSliceOver.ι₁_collapse y
  have hsrc := isWeakEquivalence_toPoint_baseChange_totalDesc a hd hI ω H _ h₀ h₁
  let V : SSet.{u} := (SSet.baseChange.complex ω (𝟙 Y) : SSet.{u})
  let M : V ⊗ Δ[1] ⟶ V := SSet.Subcomplex.lift
    (lift ((SSet.baseChange.complex ω (𝟙 Y)).ι ▷ Δ[1] ≫ (snd Y _) ▷ Δ[1] ≫ H ≫ ω)
      ((SSet.baseChange.complex ω (𝟙 Y)).ι ▷ Δ[1] ≫ (snd Y _) ▷ Δ[1] ≫ H))
    (by rintro d _ ⟨x, rfl⟩; rfl)
  have hM₀ : SSet.ι₀ ≫ M = 𝟙 V := by
    ext d x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (ω.app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) x.1.2)).trans x.2.symm
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) x.1.2
  let v₀ : V _⦋0⦌ := ⟨(ω.app _ (SSet.overVertex.idVertex y), SSet.overVertex.idVertex y), rfl⟩
  have hM₁ : SSet.ι₁ ≫ M = SSet.const v₀ := by
    ext d x
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (ω.app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x.1.2)).trans
          (NatTrans.naturality_apply ω _ _)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x.1.2
  have htgt := isWeakEquivalence_toPoint_of_mk_eq v₀ (mk_eq_of_cylinder M hM₀ hM₁).symm
  refine htgt.of_comp_right ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ SSet.stdSimplex.isTerminalObj₀.from _)
    (SSet.stdSimplex.isTerminalObj₀.from _)]
  exact hsrc

end LanglandsSpectral

end
