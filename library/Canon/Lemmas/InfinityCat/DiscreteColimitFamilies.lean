import Canon.Lemmas.InfinityCat.ConstantFamilyCoproducts
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Coproducts detected by families of arrows

A cocone is a colimit cocone if it is a universal arrow from its diagram to the constant maps.
For a discrete diagram this says that families of arrows out of the vertex are, by composition
with the legs, the tuples of families out of the values of the diagram.

See more: Lurie, *Higher topos theory*, Lemma 4.2.4.3.

## Main results

* `InfinityCat.isColimitCocone_of_isUniversalArrow_constFunctor`
* `InfinityCat.DiscreteDiagram.isColimitCocone_of_existsUnique_family`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet Opposite Limits

noncomputable section

namespace InfinityCat

variable {E : SSet.{u}} [Quasicategory E]

/-- A constant family of maps is constant at the vertex of the map. -/
theorem curry_fst_eq_const_mapVertex {K Z X : SSet.{u}} (p : K ⟶ X) :
    MonoidalClosed.curry (fst K Z ≫ p) = SSet.const (MapEdge.mapVertex p) := by
  refine Eq.trans (b := (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[0]) ≫
    MonoidalClosed.curry (fst K Δ[0] ≫ p)) ?_ ?_
  · rw [← MonoidalClosed.curry_natural_left, whiskerLeft_fst_assoc]
  · have h : MonoidalClosed.curry (fst K Δ[0] ≫ p) =
        SSet.yonedaEquiv.symm (MapEdge.mapVertex p) :=
      MonoidalClosed.uncurry_injective
        ((MonoidalClosed.uncurry_curry _).trans (uncurry_yonedaEquiv_symm_funSimplex _).symm)
    rw [h, SSet.yonedaEquiv_symm_zero]
    exact comp_const _ _

/-- A cocone that is a universal arrow from its diagram to the constant maps is a colimit
cocone. -/
theorem isColimitCocone_of_isUniversalArrow_constFunctor {K : SSet.{u}} {c : K ⊗ Δ[1] ⟶ E}
    {x : E _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x)
    {e : SSet.Edge (MapEdge.mapVertex (ι₀ ≫ c)) ((constFunctor K E).app _ x)}
    (he : SSet.yonedaEquiv.symm e.edge = MonoidalClosed.curry c)
    (hu : IsUniversalArrow (constFunctor K E) e) : IsColimitCocone c x := by
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  have hG₀ : ((K ◁ SSet.yonedaEquiv.symm (boundaryVertex n 0)) ▷ Δ[1]) ≫ G =
      (fst K Δ[0] ▷ Δ[1]) ≫ c :=
    congrArg (fun s : (altSlice (ι₀ ≫ c)) _⦋0⦌ => s.1.1) hσ
  have hv₀ : SSet.yonedaEquiv.symm (boundaryVertex n 0) ≫ v = SSet.const x :=
    congrArg (fun s : (altSlice (ι₀ ≫ c)) _⦋0⦌ => s.1.2) hσ
  let H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj E :=
    MonoidalClosed.curry ((α_ K (∂Δ[n + 1] : SSet.{u}) Δ[1]).inv ≫ G)
  have hι : ∀ (Z : SSet.{u}) (F : (K ⊗ Z) ⊗ Δ[1] ⟶ E),
      ι₀ ≫ MonoidalClosed.curry ((α_ K Z Δ[1]).inv ≫ F) = MonoidalClosed.curry (ι₀ ≫ F) ∧
        ι₁ ≫ MonoidalClosed.curry ((α_ K Z Δ[1]).inv ≫ F) = MonoidalClosed.curry (ι₁ ≫ F) := by
    intro Z F
    constructor <;> rw [← MonoidalClosed.curry_natural_left] <;>
      refine congrArg MonoidalClosed.curry ?_ <;> ext d ⟨k, z⟩ <;> rfl
  have hH₀ : ι₀ ≫ H = SSet.const (MapEdge.mapVertex (ι₀ ≫ c)) := by
    rw [(hι _ G).1, h₀, curry_fst_eq_const_mapVertex]
  have hH₁ : ι₁ ≫ H = v ≫ constFunctor K E := by
    rw [(hι _ G).2, h₁, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd]
  have hσ' : (underObjects.mk v H hH₀ hH₁).app _ (boundaryVertex n 0) =
      underObjects.ofEdge e := by
    refine SSet.yonedaEquiv.symm.injective ?_
    rw [← SSet.yonedaEquiv_symm_comp]
    refine Eq.trans ?_ (SSet.yonedaEquiv.symm_apply_apply _).symm
    refine underObjects.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (underObjects.mk_base _ _ _ _)).trans
        (hv₀.trans (underObjects.mk_base _ _ _ _).symm))
    · refine (underObjects.homotopy_comp _ _).trans ((congrArg (_ ≫ ·)
        (underObjects.homotopy_mk _ _ _ _)).trans
          (Eq.trans ?_ (underObjects.homotopy_mk _ _ _ _).symm))
      rw [he]
      refine MonoidalClosed.uncurry_injective ?_
      refine (MonoidalClosed.uncurry_natural_left _ _).trans
        ((congrArg (_ ≫ ·) (MonoidalClosed.uncurry_curry _)).trans ?_)
      refine Eq.trans ?_ (MonoidalClosed.uncurry_natural_left _ (MonoidalClosed.curry c)).symm
      refine Eq.trans ?_ (congrArg ((K ◁ snd (Δ[0] : SSet.{u}) Δ[1]) ≫ ·)
        (MonoidalClosed.uncurry_curry c)).symm
      have := congrArg ((α_ K (Δ[0] : SSet.{u}) Δ[1]).inv ≫ ·) hG₀
      refine Eq.trans ?_ (this.trans ?_) <;> ext d ⟨k, z⟩ <;> rfl
  obtain ⟨τ, hτ⟩ := underObjects.isStronglyInitial_of_isUniversalArrow hu n _ hσ'
  let G' : (K ⊗ Δ[n + 1]) ⊗ Δ[1] ⟶ E :=
    (α_ K (Δ[n + 1] : SSet.{u}) Δ[1]).hom ≫ MonoidalClosed.uncurry (underObjects.homotopy τ)
  have hG' : MonoidalClosed.curry ((α_ K (Δ[n + 1] : SSet.{u}) Δ[1]).inv ≫ G') =
      underObjects.homotopy τ := by
    rw [Iso.inv_hom_id_assoc, MonoidalClosed.curry_uncurry]
  have h₀' : ι₀ ≫ G' = fst K Δ[n + 1] ≫ ι₀ ≫ c := by
    refine MonoidalClosed.curry_injective ?_
    exact (hι _ G').1.symm.trans ((congrArg (ι₀ ≫ ·) hG').trans
      ((underObjects.homotopy_ends τ).1.trans (curry_fst_eq_const_mapVertex _).symm))
  have h₁' : ι₁ ≫ G' = snd K Δ[n + 1] ≫ τ ≫ underObjects.base _ _ := by
    refine MonoidalClosed.curry_injective ?_
    rw [← (hι _ G').2, hG', (underObjects.homotopy_ends τ).2, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd]
  refine ⟨altSlice.lift G' (τ ≫ underObjects.base _ _) h₀' h₁', ?_⟩
  rw [altSlice.comp_lift]
  congr 1
  · refine (cancel_epi (α_ K (∂Δ[n + 1] : SSet.{u}) Δ[1]).inv).1
      (MonoidalClosed.curry_injective ?_)
    have e := congrArg underObjects.homotopy hτ
    have e' : (∂Δ[n + 1].ι ▷ Δ[1]) ≫ underObjects.homotopy τ = H :=
      (underObjects.homotopy_comp _ _).symm.trans (e.trans (underObjects.homotopy_mk _ _ _ _))
    refine Eq.trans ?_ e'
    rw [← hG', ← MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.curry ?_
    ext d ⟨k, z⟩
    rfl
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hτ).trans (underObjects.mk_base _ _ _ _))

namespace DiscreteDiagram

variable {I : Type u}

omit [Quasicategory E] in
/-- A family of maps, one at each point, is one map into the maps on the discrete simplicial
set. -/
theorem exists_comp_evalAt_eq {T : SSet.{u}} (f : (sset I) _⦋0⦌ → (T ⟶ E)) :
    ∃ g : T ⟶ (ihom (sset I)).obj E, ∀ s, g ≫ SSet.evalAt E s = f s := by
  let φ : sset I ⊗ T ⟶ E :=
    { app := fun d => ↾fun q => (f q.1).app d q.2
      naturality := fun d d' θ => by
        ext q
        exact NatTrans.naturality_apply (f q.1) θ q.2 }
  refine ⟨MonoidalClosed.curry φ, fun s => ?_⟩
  rw [comp_evalAt, MonoidalClosed.uncurry_curry]
  ext d t
  rfl

omit [Quasicategory E] in
/-- Maps into the maps on a discrete simplicial set are determined at the points. -/
theorem hom_ext_evalAt {T : SSet.{u}} {g g' : T ⟶ (ihom (sset I)).obj E}
    (h : ∀ s, g ≫ SSet.evalAt E s = g' ≫ SSet.evalAt E s) : g = g' := by
  refine MonoidalClosed.uncurry_injective ?_
  ext d ⟨s, t⟩
  have := congrArg (fun φ : T ⟶ E => φ.app d t) (h s)
  rw [comp_evalAt, comp_evalAt] at this
  exact this

/-- A family of arrows between maps on a discrete simplicial set is determined up to homotopy by
its values at the points. -/
theorem cls_eq_of_forall_evalAt {M : SSet.{u}} {f g : M ⟶ (ihom (sset I)).obj E}
    {a b : M ⊗ Δ[1] ⟶ (ihom (sset I)).obj E} (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g)
    (b₀ : ι₀ ≫ b = f) (b₁ : ι₁ ≫ b = g)
    (h : ∀ s : (sset I) _⦋0⦌, MapEdge.cls (f := f ≫ SSet.evalAt E s) (g := g ≫ SSet.evalAt E s)
        (a ≫ SSet.evalAt E s) (by rw [reassoc_of% a₀]) (by rw [reassoc_of% a₁]) =
      MapEdge.cls (b ≫ SSet.evalAt E s) (by rw [reassoc_of% b₀]) (by rw [reassoc_of% b₁])) :
    MapEdge.cls a a₀ a₁ = MapEdge.cls b b₀ b₁ := by
  have hid : ∀ {X : SSet.{u}} [Quasicategory X] (q : M ⟶ X),
      (ι₀ ≫ fst M Δ[1] ≫ q = q) ∧ ι₁ ≫ fst M Δ[1] ≫ q = q := fun q =>
    ⟨by rw [ι₀_fst_assoc], by rw [ι₁_fst_assoc]⟩
  refine Eq.trans ((Category.comp_id _).symm.trans ?_) rfl
  rw [← MapEdge.cls_fst g (hid g).1 (hid g).2]
  have hs : ∀ s, ∃ σ : M ⊗ Δ[2] ⟶ E, (M ◁ stdSimplex.δ 2) ≫ σ = a ≫ SSet.evalAt E s ∧
      (M ◁ stdSimplex.δ 0) ≫ σ = fst M Δ[1] ≫ g ≫ SSet.evalAt E s ∧
        (M ◁ stdSimplex.δ 1) ≫ σ = b ≫ SSet.evalAt E s := fun s => by
    refine (MapEdge.cls_comp_cls_iff (f := f ≫ SSet.evalAt E s) (g := g ≫ SSet.evalAt E s)
      (k := g ≫ SSet.evalAt E s) _ _ _ (by rw [reassoc_of% a₀]) (by rw [reassoc_of% a₁])
      (hid _).1 (hid _).2 (by rw [reassoc_of% b₀]) (by rw [reassoc_of% b₁])).1 ?_
    rw [MapEdge.cls_fst (g ≫ SSet.evalAt E s) (hid _).1 (hid _).2, Category.comp_id]
    exact h s
  choose σ h₂ h₀ h₁ using hs
  obtain ⟨τ, hτ⟩ := exists_comp_evalAt_eq σ
  refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨τ, hom_ext_evalAt fun s => ?_,
    hom_ext_evalAt fun s => ?_, hom_ext_evalAt fun s => ?_⟩
  · rw [Category.assoc, hτ, h₂]
  · rw [Category.assoc, hτ, h₀, Category.assoc]
  · rw [Category.assoc, hτ, h₁]

/-- A cocone on a discrete diagram is a colimit cocone if, by composition with its legs, families
of arrows out of its vertex are tuples of families out of the values of the diagram. -/
theorem isColimitCocone_of_existsUnique_family {k : sset I ⊗ Δ[1] ⟶ E} {y : E _⦋0⦌}
    (hy : ι₁ ≫ k = SSet.const y) {x : I → E _⦋0⦌} (e : ∀ s, SSet.Edge (x s) y)
    (hx : ∀ s : (sset I) _⦋0⦌, (ι₀ ≫ k).app _ s = x s)
    (he : ∀ s : (sset I) _⦋0⦌, (MapEdge.component k rfl rfl s).edge = (e s).edge)
    (h : ∀ (M : SSet.{u}) (z : E _⦋0⦌) (v : ∀ s, M ⟶ SSet.mapSpace E (x s) z),
      ∃ v₀ : M ⟶ SSet.mapSpace E y z,
        (∀ s, constCls M (e s) ≫ MapSpace.cls v₀ = MapSpace.cls (v s)) ∧
        ∀ w : M ⟶ SSet.mapSpace E y z,
          (∀ s, constCls M (e s) ≫ MapSpace.cls w = MapSpace.cls (v s)) →
            MapSpace.cls w = MapSpace.cls v₀) :
    IsColimitCocone k y := by
  have hy' : (constFunctor (sset I) E).app _ y = MapEdge.mapVertex (SSet.const y) := by
    have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app _ (stdSimplex.obj₀Equiv.symm 0))
      (const_comp_constFunctor (K := Δ[0]) (L := sset I) y)
    exact ((congrArg ((constFunctor (sset I) E).app _) (SSet.const_app_vertex y _)).symm.trans
      h).trans
      (SSet.const_app_vertex _ _)
  let η : SSet.Edge (MapEdge.mapVertex (ι₀ ≫ k)) ((constFunctor (sset I) E).app _ y) :=
    SSet.Edge.mk (MapEdge.mapEdge k rfl hy).edge (MapEdge.mapEdge k rfl hy).src_eq
      ((MapEdge.mapEdge k rfl hy).tgt_eq.trans hy'.symm)
  have hη : SSet.yonedaEquiv.symm η.edge = MonoidalClosed.curry k :=
    MonoidalClosed.uncurry_injective
      ((uncurry_yonedaEquiv_symm_funSimplex k).trans (MonoidalClosed.uncurry_curry k).symm)
  refine isColimitCocone_of_isUniversalArrow_constFunctor hy hη fun z => ?_
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap η z
  refine ⟨φ, hφ, ?_⟩
  let T := SSet.mapSpace ((ihom (sset I)).obj E) (MapEdge.mapVertex (ι₀ ≫ k))
    ((constFunctor (sset I) E).app _ z)
  have hc : ∀ s, constFunctor (sset I) E ≫ SSet.evalAt E s = 𝟙 E := fun s => by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
  have hcy : ∀ (z : E _⦋0⦌) s,
      (SSet.evalAt E s).app _ ((constFunctor (sset I) E).app _ z) = z := fun z s =>
    congrArg (fun g : E ⟶ E => g.app _ z) (hc s)
  -- the evaluation at `s` of a family out of the diagram
  have hev : ∀ {M : SSet.{u}} (w : M ⟶ T) (s : (sset I) _⦋0⦌),
      ∃ v : M ⟶ SSet.mapSpace E (x s) z,
        MapSpace.family v = MapSpace.family w ≫ SSet.evalAt E s := fun {M} w s =>
    MapSpace.exists_family_eq _
      (by
        refine (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (MapSpace.ι₀_family w)).trans ((const_comp _ _).trans ?_))
        exact congrArg SSet.const ((evalAt_mapVertex (ι₀ ≫ k) s).trans (hx s)))
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (MapSpace.ι₁_family w)).trans
          ((const_comp _ _).trans (congrArg SSet.const (hcy z s)))))
  -- the value at `s` of a composite with the cocone
  have hηs : ∀ (M : SSet.{u}) s,
      (snd M Δ[1] ≫ SSet.yonedaEquiv.symm η.edge) ≫ SSet.evalAt E s = constEdge M (e s) := by
    intro M s
    refine (Category.assoc _ _ _).trans (congrArg (snd M Δ[1] ≫ ·) ?_)
    rw [← he s]
    refine (congrArg (· ≫ SSet.evalAt E s) hη).trans ?_
    refine ((comp_evalAt _ s).trans ?_).trans (SSet.yonedaEquiv.symm_apply_apply _).symm
    exact congrArg (lift (SSet.const s) (𝟙 Δ[1]) ≫ ·) (MonoidalClosed.uncurry_curry k)
  have key : ∀ {M : SSet.{u}} (w : M ⟶ T) (ψ : M ⟶ SSet.mapSpace E y z),
      (∀ s (v : M ⟶ SSet.mapSpace E (x s) z),
        MapSpace.family v = MapSpace.family w ≫ SSet.evalAt E s →
          constCls M (e s) ≫ MapSpace.cls ψ = MapSpace.cls v) ↔
        edgeCls η M ≫ imageCls (constFunctor (sset I) E) ψ = MapSpace.cls w := by
    intro M w ψ
    constructor
    · intro hψ
      obtain ⟨d, d₀, d₁, hd⟩ := MapEdge.exists_cls_eq
        (edgeCls η M ≫ imageCls (constFunctor (sset I) E) ψ)
      refine hd.symm.trans ?_
      refine cls_eq_of_forall_evalAt _ _ _ _ fun s => ?_
      obtain ⟨v, hv⟩ := hev w s
      have h₁ : constCls M (e s) ≫ MapSpace.cls ψ = MapEdge.cls (d ≫ SSet.evalAt E s)
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) d₀).trans ((const_comp _ _).trans
            (congrArg SSet.const ((evalAt_mapVertex (ι₀ ≫ k) s).trans (hx s))))))
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) d₁).trans ((const_comp _ _).trans
            (congrArg SSet.const (hcy z s))))) :=
        MapEdge.cls_comp_cls_map hd.symm (SSet.evalAt E s) (hηs M s)
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (hc s)).trans (Category.comp_id _))) rfl _ _ _ _ _ _
      exact MapEdge.cls_eq_cls_of_eq
        ((congrArg SSet.const ((evalAt_mapVertex (ι₀ ≫ k) s).trans (hx s))).symm.trans
          (const_comp _ _).symm)
        ((congrArg SSet.const (hcy z s)).symm.trans (const_comp _ _).symm)
        ((h₁.symm.trans ((hψ s v hv).trans (MapEdge.cls_congr hv))) :
          MapEdge.cls (d ≫ SSet.evalAt E s) _ _ = MapEdge.cls (MapSpace.family w ≫ SSet.evalAt E s)
            (by rw [← hv]; exact MapSpace.ι₀_family v) (by rw [← hv]; exact MapSpace.ι₁_family v))
    · intro hψ s v hv
      exact MapEdge.cls_comp_cls_map hψ (SSet.evalAt E s) (hηs M s)
        ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (hc s)).trans (Category.comp_id _))) hv.symm _ _ _ _ _ _
  choose v hv using hev (𝟙 T)
  obtain ⟨g, hg, -⟩ := h T z v
  refine (MapSpace.isHomotopyEquivalence_iff φ).2 ⟨g, ?_, ?_⟩
  · have hφ' := (isComparisonMap_iff φ).1 hφ
    have hv' : ∀ s, MapSpace.family (φ ≫ v s) = MapSpace.family φ ≫ SSet.evalAt E s := fun s => by
      refine (MapSpace.family_comp _ _).trans ((congrArg (_ ≫ ·) (hv s)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((MapSpace.family_comp φ (𝟙 T)).symm.trans (congrArg MapSpace.family (Category.comp_id φ))))
    obtain ⟨u, hu, huu⟩ := h _ z fun s => φ ≫ v s
    refine (huu _ fun s => ?_).trans (huu _ fun s => ?_).symm
    · exact MapEdge.cls_comp_cls_restrict (hg s) φ
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (whiskerRight_snd _ _)))
        (MapSpace.family_comp φ g).symm
        (MapSpace.family_comp φ (v s)).symm _ _ _ _ _ _
    · exact (key φ _).2 hφ' s _ (hv' s)
  · have hφg : edgeCls η T ≫ imageCls (constFunctor (sset I) E) g = MapSpace.cls (g ≫ φ) :=
      MapEdge.cls_comp_cls_restrict ((isComparisonMap_iff φ).1 hφ) g
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (whiskerRight_snd _ _)))
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          ((MapSpace.family_comp g (𝟙 _)).symm.trans
            (congrArg MapSpace.family (Category.comp_id g)))))
        (MapSpace.family_comp g φ).symm _ _ _ _ _ _
    refine hφg.symm.trans ((key (𝟙 T) g).1 fun s v' hv'' => (hg s).trans ?_)
    exact MapEdge.cls_congr ((hv s).trans hv''.symm)

end DiscreteDiagram

end InfinityCat

end
