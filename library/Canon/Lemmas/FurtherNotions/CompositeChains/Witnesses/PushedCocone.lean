import Canon.InfinityCat.Models.TypeProductsCoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.TypeFamiliesConstant

/-!
# Pushing cocones of families of types into a fibre

A cocone under a diagram of finite families of types with the morphisms of the cartesian
product factors through the pushforward of the diagram along the index maps of the legs, whose
members are the products over the fibres of the index maps.

## Main definitions and results

* `FurtherNotions.CompositeChains.pushDiagram`: the pushed diagram, in the tuples of types.
* `FurtherNotions.CompositeChains.toPushDiagram`: the morphisms to it.
* `FurtherNotions.CompositeChains.pushCocone`: the pushed cocone.
* `FurtherNotions.CompositeChains.exists_prism_of_isColimit`,
  `FurtherNotions.CompositeChains.nonempty_isColimit_pushCocone`: in a pullback of the families of
  types, a cocone factors through coCartesian edges and a colimit cocone in a fibre exactly when
  the pushed cocone is a colimit.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.TypeProd

namespace FurtherNotions.CompositeChains

section Push

variable {J : Type 1} [Category.{0} J] {F : J ⥤ TypeProd} (c : Cocone F)

/-- The index map of a leg is the composite of the index map of a morphism of the diagram with
the index map of another leg. -/
theorem bind_index_leg {j j' : J} (f : j ⟶ j') (i : Fin (F.obj j).card) :
    ((F.map f).index i).bind (c.ι.app j').index = (c.ι.app j).index i :=
  congrFun (congrArg Hom.index (c.w f)) i

/-- A member over a member in the fibre of a leg is in the fibre of a leg. -/
theorem index_leg {j j' : J} (f : j ⟶ j') {i : Fin (F.obj j).card} {i' : Fin (F.obj j').card}
    {k : Fin c.pt.card} (h : (F.map f).index i = some i')
    (h' : (c.ι.app j').index i' = some k) : (c.ι.app j).index i = some k := by
  rw [← bind_index_leg c f, h]
  exact h'

/-- The pushforward of a diagram of families of types along the index maps of the legs of a
cocone: the products over the fibres of these index maps. -/
def pushDiagram : J ⥤ (Fin c.pt.card → Type) where
  obj j k := ∀ i, (c.ι.app j).index i = some k → (F.obj j).mem i
  map f k := ↾fun x i' hi' => (F.map f).map i' fun i hi => x i (index_leg c f hi hi')
  map_id j := by
    funext k
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => funext fun hi => ?_
    exact map_eq_of_eq (F.map_id j) i _
  map_comp f g := by
    funext k
    refine ConcreteCategory.hom_ext _ _ fun x => funext fun i => funext fun hi => ?_
    exact map_eq_of_eq (F.map_comp f g) i _

/-- The morphisms from a diagram of families of types to its pushforward: their maps are the
identities of the products over the fibres. -/
def toPushDiagram : F ⟶ pushDiagram c ⋙ fam c.pt.card where
  app j := ⟨(c.ι.app j).index, fun _ x => x⟩
  naturality _ _ f :=
    hom_ext (funext fun i => (bind_index_leg c f i).trans (Option.bind_fun_some _).symm)
      fun _ _ => rfl

/-- The cocone under the pushforward of a diagram of families of types given by the maps of the
legs. -/
def pushCocone : Cocone (pushDiagram c) where
  pt := c.pt.mem
  ι :=
    { app := fun j k => ↾fun x => (c.ι.app j).map k x
      naturality := fun j j' f => by
        funext k
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact (map_eq_of_eq (c.w f).symm k x).symm }

/-- A cocone of families of types is the composite of the morphisms to the pushforward of the
diagram with the pushed cocone. -/
theorem toPushDiagram_comp :
    toPushDiagram c ≫ ((fam c.pt.card).mapCocone (pushCocone c)).ι = c.ι := by
  ext j
  exact hom_ext (funext fun i => Option.bind_fun_some _) fun k x => rfl

end Push

section Prism

variable {B : Type 1} [Category.{0} B] {Φ : B ⥤ FinPtd.{1}} {C : SSet.{1}}
  {t : C ⟶ nerve TypeProd} {p : C ⟶ nerve B} (sq : IsPullback t p proj (nerveMap Φ))
  {J : Type 1} [Category.{0} J] {F : J ⥤ TypeProd} (c : Cocone F)

include sq in
/-- If the pushed cocone is a colimit, a cocone of families of types over a cocone of the base
factors, in a pullback of the families of types, through coCartesian edges and a colimit cocone
in a fibre. -/
theorem exists_prism_of_isColimit {V : J ⥤ B} (b : Cocone V)
    (hpt : (nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm b.pt) = NFin.pt c.pt.card)
    (hidx : prismFunctor (toPushDiagram c) ((fam c.pt.card).mapCocone (pushCocone c)).ι ⋙ index =
      prismFunctor b.ι (𝟙 ((Functor.const J).obj b.pt)) ⋙ Φ)
    (hc : IsColimit (pushCocone c)) :
    ∃ (G : nerve J ⊗ Δ[2] ⟶ C)
      (h : nerve J ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm b.pt) : SSet.{1}))
      (x : (fibre p (nerveEquiv.symm b.pt) : SSet.{1}) _⦋0⦌),
      (nerve J ◁ stdSimplex.δ 1) ≫ G ≫ t = nerveCocone c ∧
      (nerve J ◁ stdSimplex.δ 1) ≫ G ≫ p = nerveCocone b ∧
      (∀ j, IsCoCartesianEdge p (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          (nerve J ◁ stdSimplex.δ 2) ≫ G)) ∧
        p.app _ (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
          (nerve J ◁ stdSimplex.δ 2) ≫ G)) = ComposableArrows.mk₁ (b.ι.app j)) ∧
      (nerve J ◁ stdSimplex.δ 0) ≫ G = h ≫ (fibre p (nerveEquiv.symm b.pt)).ι ∧
      IsColimitCocone h x := by
  let G : nerve J ⊗ Δ[2] ⟶ C := sq.lift
    (nervePrism (toPushDiagram c) ((fam c.pt.card).mapCocone (pushCocone c)).ι)
    (nervePrism b.ι (𝟙 ((Functor.const J).obj b.pt)))
    (congrArg (fun X => prismMap J 2 ≫ nerveMap X) hidx)
  have hGt : G ≫ t =
      nervePrism (toPushDiagram c) ((fam c.pt.card).mapCocone (pushCocone c)).ι :=
    sq.lift_fst _ _ _
  have hGp : G ≫ p = nervePrism b.ι (𝟙 ((Functor.const J).obj b.pt)) := sq.lift_snd _ _ _
  have h0p : ((nerve J ◁ stdSimplex.δ 0) ≫ G) ≫ p = const (nerveEquiv.symm b.pt) := by
    rw [Category.assoc, hGp, δ_zero_nervePrism]
    exact TypeFam.nerveHomotopy_id_const b.pt
  have h0t : ((nerve J ◁ stdSimplex.δ 0) ≫ G) ≫ t =
      nerveCocone ((fam c.pt.card).mapCocone (pushCocone c)) := by
    rw [Category.assoc, hGt, δ_zero_nervePrism]
    rfl
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq hpt
  let h : nerve J ⊗ Δ[1] ⟶ (fibre p (nerveEquiv.symm b.pt) : SSet.{1}) :=
    Subcomplex.lift ((nerve J ◁ stdSimplex.δ 0) ≫ G) (range_le_fibre p _ _ h0p)
  have hh : h ≫ (fibre p (nerveEquiv.symm b.pt)).ι = (nerve J ◁ stdSimplex.δ 0) ≫ G :=
    Subcomplex.lift_ι _ _
  have hhe : h ≫ e.hom = nerveCocone (pushCocone c) ≫ (fibreIso c.pt.card).hom := by
    rw [← cancel_mono (fibre proj (NFin.pt c.pt.card)).ι, Category.assoc, he,
      ← Category.assoc, hh, h0t, Category.assoc, fibreIso_hom_ι, nerveCocone_comp_nerveMap]
  have hcol := ((isColimitCocone_nerveCocone_iff (pushCocone c)).2 ⟨hc⟩).comp_iso
    (fibreIso c.pt.card)
  rw [← hhe] at hcol
  have hcol' := hcol.comp_iso e.symm
  have e1 : (h ≫ e.hom) ≫ e.symm.hom = h := by simp
  rw [e1] at hcol'
  refine ⟨G, h, _, ?_, ?_, fun j => ⟨?_, ?_⟩, hh.symm, hcol'⟩
  · rw [hGt, δ_one_nervePrism, toPushDiagram_comp]
    rfl
  · rw [hGp, δ_one_nervePrism, Category.comp_id]
    rfl
  · apply IsCoCartesianEdge.of_isPullback sq
    have h2t : (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ t = nerveHomotopy (toPushDiagram c) := by
      rw [hGt, δ_two_nervePrism]
    have ht : t.app (op ⦋1⦌) (SSet.yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
        (nerve J ◁ stdSimplex.δ 2) ≫ G)) = ComposableArrows.mk₁ ((toPushDiagram c).app j) := by
      rw [← component_nerveHomotopy (toPushDiagram c) j, ← h2t]
      rfl
    rw [ht]
    exact isCoCartesianEdge_of_bijective _ fun _ => Function.bijective_id
  · have h2p : (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ p = nerveHomotopy b.ι := by
      rw [hGp, δ_two_nervePrism]
    rw [← component_nerveHomotopy b.ι j, ← h2p]
    rfl

/-- For a natural transformation `a` from a diagram of families of types to a diagram of tuples
of types whose maps are bijections, and a colimit cocone `c'` of the latter, the pushed cocone of
the composite is a colimit. -/
theorem nonempty_isColimit_of_comp {m : ℕ} {D : J ⥤ (Fin m → Type)} {c' : Cocone D}
    (hc' : IsColimit c') (a : F ⟶ D ⋙ fam m) (ha : ∀ j k, Function.Bijective ((a.app j).map k)) :
    Nonempty (IsColimit (pushCocone (⟨_, a ≫ ((fam m).mapCocone c').ι⟩ : Cocone F))) := by
  let c₀ : Cocone F := ⟨_, a ≫ ((fam m).mapCocone c').ι⟩
  have hi : ∀ j, (c₀.ι.app j).index = (a.app j).index := fun j =>
    funext fun i => Option.bind_fun_some _
  have hf : ∀ {j j' : J} (f : j ⟶ j') (i : Fin (F.obj j).card),
      (F.map f ≫ a.app j').index i = (c₀.ι.app j).index i := fun {j j'} f i =>
    (congrArg ((F.map f).index i).bind (hi j').symm).trans (bind_index_leg c₀ f i)
  let α : pushDiagram c₀ ⟶ D :=
    { app := fun j k => ↾fun x => (a.app j).map k fun i h => x i ((congrFun (hi j) i).trans h)
      naturality := fun j j' f => by
        funext k
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact map_eq_of_eq (a.naturality f) k fun i h => x i ((hf f i).symm.trans h) }
  have hα : ∀ j k, Function.Bijective (α.app j k) := fun j k => by
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · have h' := (ha j k).1 h
      funext i hi'
      exact congrFun (congrFun h' i) ((congrFun (hi j) i).symm.trans hi')
    · obtain ⟨x, hx⟩ := (ha j k).2 z
      exact ⟨fun i hi' => x i ((congrFun (hi j) i).symm.trans hi'), hx⟩
  have : ∀ j, IsIso (α.app j) := fun j =>
    (isIso_pi_iff _).2 fun k => (isIso_iff_bijective _).2 (hα j k)
  have : IsIso α := NatIso.isIso_of_isIso_app α
  exact ⟨(IsColimit.precomposeHomEquiv (asIso α) c').symm hc'⟩

include sq in
/-- If a cocone of families of types factors, in a pullback of the families of types, through
coCartesian edges and a colimit cocone in a fibre, the pushed cocone is a colimit. -/
theorem nonempty_isColimit_pushCocone [Nonempty J] {v : (nerve B) _⦋0⦌}
    (hv : (nerveMap Φ).app (op ⦋0⦌) v = NFin.pt c.pt.card) {G : nerve J ⊗ Δ[2] ⟶ C}
    {h : nerve J ⊗ Δ[1] ⟶ (fibre p v : SSet.{1})} {x : (fibre p v : SSet.{1}) _⦋0⦌}
    (hG₁ : (nerve J ◁ stdSimplex.δ 1) ≫ G ≫ t = nerveCocone c)
    (hG₂ : ∀ j, IsCoCartesianEdge p (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
      (nerve J ◁ stdSimplex.δ 2) ≫ G)))
    (hG₀ : (nerve J ◁ stdSimplex.δ 0) ≫ G = h ≫ (fibre p v).ι) (hcol : IsColimitCocone h x) :
    Nonempty (IsColimit (pushCocone c)) := by
  obtain ⟨⟨m, T⟩, γ⟩ := c
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq hv
  have hcol' := (hcol.comp_iso e).comp_iso (fibreIso m).symm
  obtain ⟨hx', -⟩ := id hcol'
  have hfam : ((h ≫ e.hom) ≫ (fibreIso m).symm.hom) ≫ nerveMap (fam m) =
      (nerve J ◁ stdSimplex.δ 0) ≫ G ≫ t := by
    have e1 : ((h ≫ e.hom) ≫ (fibreIso m).symm.hom) ≫ (fibreIso m).hom ≫
        (fibre proj (NFin.pt m)).ι = h ≫ e.hom ≫ (fibre proj (NFin.pt m)).ι := by
      simp
    exact e1.trans ((congrArg (h ≫ ·) he).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ t) hG₀.symm).trans (Category.assoc _ _ _))))
  generalize (h ≫ e.hom) ≫ (fibreIso m).symm.hom = h' at hcol' hx' hfam
  generalize (fibreIso m).symm.hom.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x' at hcol' hx'
  have hD : nerveMap (functorOfNerveMap (ι₀ ≫ h')) = ι₀ ≫ h' := nerveMap_functorOfNerveMap _
  generalize functorOfNerveMap (ι₀ ≫ h') = D at hD
  obtain ⟨c', rfl, rfl⟩ := exists_nerveCocone_eq h' x' hD.symm hx'
  obtain ⟨hc'⟩ := (isColimitCocone_nerveCocone_iff c').1 hcol'
  have h0 : (nerve J ◁ stdSimplex.δ 0) ≫ G ≫ t = nerveHomotopy ((fam m).mapCocone c').ι :=
    hfam.symm.trans (nerveCocone_comp_nerveMap c' (fam m))
  obtain rfl : T = c'.pt := by
    have e1 : ι₁ ≫ nerveHomotopy γ = ι₁ ≫ nerveHomotopy ((fam m).mapCocone c').ι :=
      (congrArg (ι₁ ≫ ·) hG₁).symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ G ≫ t) (ι₁_whiskerLeft_δ_zero _).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) h0))))
    rw [ι₁_nerveHomotopy, ι₁_nerveHomotopy] at e1
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact fam_obj_injective m (congrArg (fun φ : nerve J ⟶ nerve TypeProd =>
      nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm j₀))) e1)
  have ha₀ : ι₀ ≫ (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ t = nerveMap F :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G ≫ t) (ι₀_whiskerLeft_δ_two _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) hG₁).trans (ι₀_nerveHomotopy γ))))
  have ha₁ : ι₁ ≫ (nerve J ◁ stdSimplex.δ 2) ≫ G ≫ t = nerveMap (D ⋙ fam m) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G ≫ t) (ι₀_whiskerLeft_δ_zero _).symm).trans
        ((Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) h0).trans
          (ι₀_nerveHomotopy ((fam m).mapCocone c').ι))))
  have h2 := eq_nerveHomotopy _ ha₀ ha₁
  generalize homotopyTransformation _ ha₀ ha₁ = a at h2
  obtain rfl : a ≫ ((fam m).mapCocone c').ι = γ := comp_eq_of_prism (G ≫ t) h2 h0 hG₁
  refine nonempty_isColimit_of_comp hc' a fun j => ?_
  apply (isCoCartesianEdge_mk₁_iff _).1
  rw [← component_nerveHomotopy a j, ← h2]
  exact isCoCartesianEdge_app_of_isPullback index sq isCoCartesianFibration_proj (hG₂ j)

end Prism

end FurtherNotions.CompositeChains
