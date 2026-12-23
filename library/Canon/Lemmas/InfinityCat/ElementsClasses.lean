import Canon.Lemmas.InfinityCat.ElementsPullback
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBaseChange
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.InfinityCat.NerveEdges

/-!
# Classes of the vertices of left fibrations

A map from a simplicial set over `S` to the nerve of a category of elements, over a map
`r : S ⟶ nerve C`, gives every vertex a class, and every edge carries the class of its source to
that of its target along the morphism of its image.  Where the classes classify, a pullback of
the left fibration to a nerve is the nerve of a category of elements: vertices with equal classes
are then joined by vertical edges, and functors to elements lift to maps.

## Main results

* `InfinityCat.homEquiv_map_val`: the morphisms of classes lie over the images of the edges.
* `InfinityCat.isEquivalenceOver_elements_of_isInitial`: recognition by an initial element.
* `InfinityCat.exists_edge_over_degenerate_of_eq`: vertices with equal classes.
* `InfinityCat.exists_lift_of_functor_to_elements`: lifts of functors to elements.
-/

universe u

open CategoryTheory Simplicial Opposite Limits SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

section

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {Q : C ⥤ Type (u + 1)}

/-- Morphisms of edges with the same image agree. -/
theorem homEquiv_map_eq_of_eq {X : SSet.{u + 1}} {f g : X ⟶ nerve C} (h : f = g) {x y : X _⦋0⦌}
    (e : Edge x y) : nerve.homEquiv (e.map f) =
      eqToHom (by rw [h]) ≫ nerve.homEquiv (e.map g) ≫ eqToHom (by rw [h]) := by
  subst h
  simp

/-- Elements receiving morphisms over one map from one element agree. -/
theorem elements_eq_of_hom_of_val {a₀ a a' : Q.Elements} (m : a₀ ⟶ a) (m' : a₀ ⟶ a') (h : a.1 = a'.1)
    (hm : m.val ≫ eqToHom h = m'.val) : a = a' := by
  obtain ⟨x, c⟩ := a
  obtain ⟨x', c'⟩ := a'
  dsimp only at h
  subst h
  have hv : m.val = m'.val := by simpa using hm
  exact congrArg (Sigma.mk _) (m.2.symm.trans ((congrArg (fun φ => Q.map φ a₀.2) hv).trans m'.2))

variable {X S : SSet.{u + 1}} {κ : X ⟶ nerve Q.Elements} {p : X ⟶ S} {r : S ⟶ nerve C}

/-- The object under a vertex is the image of its vertex of the base. -/
theorem classObj_fst (hκ : κ ≫ nerveMap (CategoryOfElements.π Q) = p ≫ r) {y : X _⦋0⦌}
    {b : S _⦋0⦌} (hy : p.app _ y = b) :
    (nerveEquiv (κ.app _ y)).1 = nerveEquiv (r.app _ b) := by
  subst hy
  exact congrArg (fun φ : X ⟶ nerve C => nerveEquiv (φ.app _ y)) hκ

/-- The morphism of classes of an edge lies over the image of the edge. -/
theorem homEquiv_map_val (hκ : κ ≫ nerveMap (CategoryOfElements.π Q) = p ≫ r) {y y' : X _⦋0⦌}
    {b b' : S _⦋0⦌} (e : Edge y y') (E : Edge b b') (hy : p.app _ y = b) (hy' : p.app _ y' = b')
    (he : p.app _ e.edge = E.edge) :
    (nerve.homEquiv (e.map κ)).val = eqToHom (classObj_fst hκ hy) ≫ nerve.homEquiv (E.map r) ≫
      eqToHom (classObj_fst hκ hy').symm := by
  subst hy hy'
  obtain rfl : E = e.map p := Edge.ext he.symm
  have h := homEquiv_map_nerveMap (CategoryOfElements.π Q) (e.map κ)
  refine h.symm.trans (Eq.trans ?_ (homEquiv_map_eq_of_eq hκ e))
  rfl

end

section

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {Q : C ⥤ Type (u + 1)}
  {Φ : D ⥤ C} {X S P : SSet.{u + 1}} {κ : X ⟶ nerve Q.Elements} {p : X ⟶ S} {r : S ⟶ nerve C}
  {a : nerve D ⟶ S} {t : P ⟶ X} {bP : P ⟶ nerve D}

/-- The classes of the vertices of a pullback to a nerve, as elements of the composite functor. -/
theorem exists_pullbackClasses (hκ : κ ≫ nerveMap (CategoryOfElements.π Q) = p ≫ r)
    (ha : a ≫ r = nerveMap Φ) (sq : IsPullback t bP p a) :
    ∃ κ' : P ⟶ nerve (Φ ⋙ Q).Elements, κ' ≫ nerveMap (CategoryOfElements.π (Φ ⋙ Q)) = bP ∧
      κ' ≫ nerveMap (Functor.Elements.precomp Φ Q) = t ≫ κ :=
  have sqE := isPullback_nerveMap_elements_precomp Φ Q
  ⟨sqE.lift (t ≫ κ) bP (by rw [Category.assoc, hκ, ← ha, sq.w_assoc]), sqE.lift_snd _ _ _,
    sqE.lift_fst _ _ _⟩

/-- A strongly initial vertex with an initial class identifies a pullback to a nerve with the
nerve of the elements, over it. -/
theorem isEquivalenceOver_elements_of_isInitial (hp : leftFibrations p)
    (sq : IsPullback t bP p a) {κ' : P ⟶ nerve (Φ ⋙ Q).Elements}
    (h : κ' ≫ nerveMap (CategoryOfElements.π (Φ ⋙ Q)) = bP) {z : P _⦋0⦌}
    (hz : IsStronglyInitial z) (hi : IsInitial (nerveEquiv (κ'.app _ z))) :
    IsEquivalenceOver bP (nerveMap (CategoryOfElements.π (Φ ⋙ Q))) κ' := by
  have hb : leftFibrations bP := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hp
  have hE := leftFibrations_nerveMap_π (Φ ⋙ Q)
  have he : IsEquivalence κ' := hb.isEquivalence_of_isStronglyInitial hE κ' h hz (by
    exact fun n σ hσ => nerve_boundary_extension_of_isInitial hi n σ
      (hσ.trans (nerveEquiv.symm_apply_apply _).symm))
  exact he.isEquivalenceOver hb.isCoCartesianFibration hE.isCoCartesianFibration h

/-- Where the classes classify, vertices over one vertex with equal classes are joined by an
edge over its degenerate edge. -/
theorem exists_edge_over_degenerate_of_eq (hp : leftFibrations p) (sq : IsPullback t bP p a)
    {κ' : P ⟶ nerve (Φ ⋙ Q).Elements}
    (h : κ' ≫ nerveMap (Functor.Elements.precomp Φ Q) = t ≫ κ)
    (hκ' : IsEquivalenceOver bP (nerveMap (CategoryOfElements.π (Φ ⋙ Q))) κ')
    {y y' : X _⦋0⦌} (b : (nerve D) _⦋0⦌) (hy : p.app _ y = a.app _ b)
    (hy' : p.app _ y' = a.app _ b) (hc : κ.app _ y = κ.app _ y') :
    ∃ e : Edge y y', p.app _ e.edge = S.σ 0 (a.app _ b) := by
  have hb : leftFibrations bP := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hp
  have := hb.innerFibration
  obtain ⟨-, -, hex⟩ :=
    (Types.isPullback_iff _ _ _ _).1 (sq.map ((evaluation _ _).obj (op ⦋0⦌)))
  obtain ⟨z, rfl, hzb⟩ := hex y b hy
  obtain ⟨z', rfl, hzb'⟩ := hex y' b hy'
  change bP.app _ z = b at hzb
  change bP.app _ z' = b at hzb'
  -- the classes of the two vertices agree already as elements of the composite
  obtain ⟨-, hinj, -⟩ := (Types.isPullback_iff _ _ _ _).1
    ((isPullback_nerveMap_elements_precomp Φ Q).map ((evaluation _ _).obj (op ⦋0⦌)))
  have hκz : κ'.app _ z = κ'.app _ z' := hinj _ _
    ⟨((congrArg (fun φ : P ⟶ nerve Q.Elements => φ.app _ z) h).trans hc).trans
      (congrArg (fun φ : P ⟶ nerve Q.Elements => φ.app _ z') h).symm,
    ((congrArg (fun φ : P ⟶ nerve D => φ.app _ z) hκ'.1).trans (hzb.trans hzb'.symm)).trans
      (congrArg (fun φ : P ⟶ nerve D => φ.app _ z') hκ'.1).symm⟩
  obtain ⟨g, -, hPP, -⟩ := hκ'.2
  obtain ⟨H, h₀, h₁, hH, hinv⟩ := hPP.exists_invertibleTransformation
  let c := MapEdge.component H h₀ h₁ z
  let c' := MapEdge.component H h₀ h₁ z'
  have hc₁ : bP.app _ c.edge = (nerve D).σ 0 b :=
    (app_component_eq hH z).trans (congrArg ((nerve D).σ 0) hzb)
  have hc₁' : bP.app _ c'.edge = (nerve D).σ 0 b :=
    (app_component_eq hH z').trans (congrArg ((nerve D).σ 0) hzb')
  have htgt : (κ' ≫ g).app _ z = (κ' ≫ g).app _ z' := congrArg (g.app _) hκz
  obtain ⟨i, -, σi, -, hi, -⟩ := exists_inverses_over bP
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := c') rfl (hinv z')) hc₁'
  let i' : Edge ((κ' ≫ g).app _ z) z' := i.ofEq htgt.symm rfl
  have hi' : bP.app _ i'.edge = (nerve D).σ 0 b := by
    refine (congrArg (bP.app _) ?_).trans ((δ_naturality_apply bP 0 _).trans
      ((congrArg ((nerve D).δ 0) hi).trans (δ_comp_σ_self_apply (i := 0) _)))
    exact σi.d₀.symm
  -- the composite of the two vertical edges
  let ε : Edge (bP.app _ z) (bP.app _ z') :=
    Edge.mk ((nerve D).σ 0 b) ((δ_comp_σ_succ_apply (i := 0) b).trans hzb.symm)
      ((δ_comp_σ_self_apply (i := 0) b).trans hzb'.symm)
  let s : Edge.CompStruct (c.map bP) (i'.map bP) ε :=
    Edge.CompStruct.mk ((nerve D).σ 0 ((nerve D).σ 0 b))
      ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
        ((congrArg ((nerve D).σ 0) (δ_comp_σ_succ_apply (i := 0) b)).trans hc₁.symm))
      ((δ_comp_σ_self_apply (i := 0) _).trans hi'.symm)
      (δ_comp_σ_succ_apply (i := 0) _)
  obtain ⟨k, hk, -⟩ := exists_compStruct_over c i' s
  refine ⟨k.map t, ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) k.edge).trans ?_
  exact (congrArg (a.app _) hk).trans (σ_naturality_apply a 0 b)

variable {D' E : Type (u + 1)} [Category.{u} D'] [Category.{u} E] {G : D' ⥤ D}

/-- Where the classes classify, an equivalence to the category of elements over a further nerve
lifts to an equivalence to the pullback to that nerve, with the given classes. -/
theorem exists_lift_of_functor_to_elements (hp : leftFibrations p)
    (sq : IsPullback t bP p a) {κ' : P ⟶ nerve (Φ ⋙ Q).Elements}
    (h : κ' ≫ nerveMap (Functor.Elements.precomp Φ Q) = t ≫ κ)
    (hκ' : IsEquivalenceOver bP (nerveMap (CategoryOfElements.π (Φ ⋙ Q))) κ')
    {R : SSet.{u + 1}} {tR : R ⟶ X} {bR : R ⟶ nerve D'}
    (sqR : IsPullback tR bR p (nerveMap G ≫ a))
    (Ψ : E ⥤ (G ⋙ Φ ⋙ Q).Elements) [Ψ.IsEquivalence] :
    ∃ θ : nerve E ⟶ R, IsEquivalence θ ∧
      θ ≫ bR = nerveMap (Ψ ⋙ CategoryOfElements.π _) ∧
      ∀ z : E, nerveEquiv ((θ ≫ tR ≫ κ).app (op ⦋0⦌) (ComposableArrows.mk₀ z)) =
        (⟨Φ.obj (G.obj (Ψ.obj z).1), (Ψ.obj z).2⟩ : Q.Elements) := by
  have hb : leftFibrations bP := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hp
  have hbR : leftFibrations bR :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sqR hp
  have hπ := leftFibrations_nerveMap_π (G ⋙ Φ ⋙ Q)
  have := hb.innerFibration
  have := (leftFibrations_nerveMap_π (Φ ⋙ Q)).innerFibration
  let sqE := isPullback_nerveMap_elements_precomp G (Φ ⋙ Q)
  let l : R ⟶ P := sq.lift tR (bR ≫ nerveMap G) (by rw [sqR.w, Category.assoc])
  have hl₁ : l ≫ t = tR := sq.lift_fst _ _ _
  have hl₂ : l ≫ bP = bR ≫ nerveMap G := sq.lift_snd _ _ _
  have sqL : IsPullback l bR bP (nerveMap G) :=
    IsPullback.of_right (by rw [hl₁]; exact sqR) hl₂ sq
  let κR : R ⟶ nerve (G ⋙ Φ ⋙ Q).Elements :=
    sqE.lift (l ≫ κ') bR (by rw [Category.assoc, hκ'.1, hl₂])
  have hR₁ : κR ≫ nerveMap (Functor.Elements.precomp G (Φ ⋙ Q)) = l ≫ κ' := sqE.lift_fst _ _ _
  have hR₂ : κR ≫ nerveMap (CategoryOfElements.π (G ⋙ Φ ⋙ Q)) = bR := sqE.lift_snd _ _ _
  have hκR : IsEquivalence κR := hκ'.isEquivalence_baseChange sqL sqE hR₁ hR₂
  obtain ⟨-, g, hg, hκg, hgκ⟩ :=
    hκR.isEquivalenceOver hbR.isCoCartesianFibration hπ.isCoCartesianFibration hR₂
  have hgE : IsEquivalence g := by
    obtain ⟨hR, hE, -⟩ := hκR
    obtain ⟨H, a₀, a₁, -, hH⟩ := hgκ.exists_invertibleTransformation
    obtain ⟨K, b₀, b₁, -, hK⟩ := hκg.exists_invertibleTransformation
    exact ⟨hE, hR, κR, AreNaturallyEquivalent.symm ⟨H, a₀, a₁, hH⟩,
      AreNaturallyEquivalent.symm ⟨K, b₀, b₁, hK⟩⟩
  refine ⟨nerveMap Ψ ≫ g, (isEquivalence_nerveMap_of_isEquivalence Ψ).comp hgE,
    by rw [Category.assoc, hg]; rfl, fun z => ?_⟩
  -- a vertical edge in a category of elements joins equal elements
  obtain ⟨H, h₀, h₁, hH, -⟩ := hgκ.exists_invertibleTransformation
  let v : (nerve (G ⋙ Φ ⋙ Q).Elements) _⦋0⦌ := (nerveMap Ψ).app _ (ComposableArrows.mk₀ z)
  let e := MapEdge.component H h₀ h₁ v
  have hev := app_component_eq hH v
  have hgv : (nerveMap (CategoryOfElements.π (G ⋙ Φ ⋙ Q))).app _ ((g ≫ κR).app _ v) =
      (nerveMap (CategoryOfElements.π (G ⋙ Φ ⋙ Q))).app _ v :=
    congrArg (fun φ : nerve (G ⋙ Φ ⋙ Q).Elements ⟶ nerve D' => φ.app _ v)
      ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hR₂).trans hg))
  have hval := homEquiv_map_val (κ := 𝟙 (nerve (G ⋙ Φ ⋙ Q).Elements)) (r := 𝟙 _)
    (p := nerveMap (CategoryOfElements.π (G ⋙ Φ ⋙ Q))) (by simp) e (Edge.id _) hgv rfl
    (hev.trans (congrArg ((nerve D').σ 0) hgv))
  have heq : nerveEquiv ((g ≫ κR).app _ v) = nerveEquiv v := by
    refine elements_eq_of_hom_of_val (𝟙 _) (nerve.homEquiv (e.map (𝟙 _))) (congrArg nerveEquiv hgv)
      (Eq.trans ?_ hval.symm)
    erw [Edge.map_id, nerve.homEquiv_id]
    simp only [Category.id_comp, eqToHom_trans]
    exact Category.id_comp _
  have hκtR : tR ≫ κ = κR ≫ nerveMap (Functor.Elements.precomp G (Φ ⋙ Q)) ≫
      nerveMap (Functor.Elements.precomp Φ Q) := by
    rw [reassoc_of% hR₁, h, reassoc_of% hl₁]
  refine (congrArg (fun φ : R ⟶ nerve Q.Elements =>
    nerveEquiv (((nerveMap Ψ ≫ g) ≫ φ).app (op ⦋0⦌) (ComposableArrows.mk₀ z)))
    hκtR).trans ?_
  exact congrArg (fun x => (Functor.Elements.precomp Φ Q).obj
    ((Functor.Elements.precomp G (Φ ⋙ Q)).obj x)) heq

end

end InfinityCat

end
