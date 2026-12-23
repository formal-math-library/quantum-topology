import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.PresentableTensor.Universal

/-!
# Tensor products of presented quasicategories

A map `i : J ⟶ C` is presented by a free map `y : J ⟶ P` and a class `S` of edges of `P` when
for cocomplete targets every map out of `J` extends along `y`, uniquely, to a colimit preserving
map, and the maps that extend along `i` are those whose extensions invert `S`; think of
presheaves and a localisation of them.  For two presentations and a free map on `J ⊗ J'` the
localisation at the images of the two classes, one variable being fixed, presents the universal
target of maps preserving colimits in each variable.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.17; *Higher topos theory*, Theorem 5.1.5.6
and Proposition 5.5.4.20.

## Main definitions

* `InfinityCat.IsPresentedBy i y S`: presentations.

## Main results

* `InfinityCat.mem_extendableMaps_tensor_iff`: extendability in two variables is separate.
* `InfinityCat.extendableMaps_eq_of_presented`: the classes agree.
* `InfinityCat.exists_universal_of_presented`: the universal map of two variables.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation
open InfinityCat.LocalizationExistence (InvertsEdges invertsEdges_of_iso isInvertibleEdge_app)

noncomputable section

namespace InfinityCat

variable {C D E J J' P P' Q T : SSet.{u}}

/-- The map `i : J ⟶ C` is presented by `y : J ⟶ P` and the class `S` of edges of `P`: for every
cocomplete target, maps out of `J` extend along `y` uniquely to colimit preserving maps and
those that extend along `i` are the ones whose extensions invert `S`. -/
structure IsPresentedBy (i : J ⟶ C) (y : J ⟶ P) (S : P _⦋1⦌ → Prop) : Prop where
  /-- The colimit preserving maps out of `C` are determined on `J`. -/
  generating : IsGenerating.{w} i
  /-- The colimit preserving maps out of `P` are determined on `J`. -/
  free : IsGenerating.{w} y
  /-- Every map out of `J` extends to `P`. -/
  extends_ : ∀ (E : SSet.{u}) [Quasicategory E],
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
      ∀ f : J ⟶ E, ∃ F : P ⟶ E, PreservesSmallColimits.{w} F ∧ NatEquiv (y ≫ F) f
  /-- The maps extendable along `i` are those whose extensions invert `S`. -/
  mem_iff : ∀ (E : SSet.{u}) [Quasicategory E],
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
      ∀ f : J ⟶ E, diagramVertex f ∈ extendableMaps i (cocontinuousMaps.{w} C E) ↔
        ∀ F : P ⟶ E, PreservesSmallColimits.{w} F → NatEquiv (y ≫ F) f → InvertsEdges S F

/-- Naturally equivalent maps invert the same edges. -/
theorem invertsEdges_of_natEquiv [Quasicategory E] {S : P _⦋1⦌ → Prop} {F G : P ⟶ E}
    (h : NatEquiv F G) (hF : InvertsEdges S F) : InvertsEdges S G := by
  have := invertsEdges_of_iso (S := S) (G := diagramVertex F) (G' := diagramVertex G) h.some
    (by rwa [SSet.homOfVertex_diagramVertex_eq])
  rwa [SSet.homOfVertex_diagramVertex_eq] at this

/-- Colimit preserving maps agreeing on a generating part are naturally equivalent. -/
theorem IsGenerating.natEquiv_of_comp [Quasicategory E] {y : J ⟶ P} (hy : IsGenerating.{w} y)
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    {F G : P ⟶ E} (hF : PreservesSmallColimits.{w} F) (hG : PreservesSmallColimits.{w} G)
    (h : NatEquiv (y ≫ F) (y ≫ G)) : NatEquiv F G := by
  let v : ∀ H : P ⟶ E, PreservesSmallColimits.{w} H →
      (fullSubcomplex _ (cocontinuousMaps.{w} P E) : SSet.{u}) _⦋0⦌ := fun H hH =>
    ⟨diagramVertex H, (vertex_mem_fullSubcomplex_iff _).2
      (show PreservesSmallColimits.{w} (homOfVertex (diagramVertex H)) by
        rwa [SSet.homOfVertex_diagramVertex_eq])⟩
  have hv : ∀ H hH, (restrictionOn y (cocontinuousMaps.{w} P E)).app _ (v H hH) =
      diagramVertex (y ≫ H) := fun H _ => pre_app_diagramVertex y H
  have e : ((ihom J).obj E).VertexIso (diagramVertex (y ≫ F)) (diagramVertex (y ≫ G)) := h
  rw [← hv F hF, ← hv G hG] at e
  exact nonempty_hoIso_map (fullSubcomplex _ (cocontinuousMaps.{w} P E)).ι
    (IsFullEmbedding.vertexIso_of_app (hy E hE) e)

variable [Quasicategory C] [Quasicategory D]

/-- **Extendability in two variables is separate extendability in each.** -/
theorem mem_extendableMaps_tensor_iff [Quasicategory P] [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    {i : J ⟶ C} {y : J ⟶ P} {S : P _⦋1⦌ → Prop} (h : IsPresentedBy.{w} i y S)
    {i' : J' ⟶ D} (hi' : IsGenerating.{w} i') (f : J ⊗ J' ⟶ E) :
    diagramVertex f ∈ extendableMaps (i ⊗ₘ i') (separatelyCocontinuousMaps.{w} C D E) ↔
      (∀ d : J' _⦋0⦌, diagramVertex (lift (𝟙 J) (SSet.const d) ≫ f) ∈
        extendableMaps i (cocontinuousMaps.{w} C E)) ∧
      ∀ c : J _⦋0⦌, diagramVertex (lift (SSet.const c) (𝟙 J') ≫ f) ∈
        extendableMaps i' (cocontinuousMaps.{w} D E) := by
  constructor
  · intro hf
    obtain ⟨x, hx, hxf⟩ := mem_extendableMaps_iff.1 hf
    rw [SSet.homOfVertex_diagramVertex_eq] at hxf
    refine ⟨fun d => mem_extendableMaps_iff.2
        ⟨diagramVertex (lift (𝟙 C) (SSet.const (i'.app _ d)) ≫ homOfVertex x), ?_, ?_⟩,
      fun c => mem_extendableMaps_iff.2
        ⟨diagramVertex (lift (SSet.const (i.app _ c)) (𝟙 D) ≫ homOfVertex x), ?_, ?_⟩⟩
    · simp only [cocontinuousMaps, Set.mem_ofPred_eq, SSet.homOfVertex_diagramVertex_eq]
      exact hx.1 _
    · rw [SSet.homOfVertex_diagramVertex_eq, SSet.homOfVertex_diagramVertex_eq]
      have e : i ≫ lift (𝟙 C) (SSet.const (i'.app _ d)) =
          lift (𝟙 J) (SSet.const d) ≫ (i ⊗ₘ i') := by
        rw [comp_lift, lift_map, Category.comp_id, Category.id_comp, SSet.comp_const,
          SSet.const_comp]
      rw [reassoc_of% e]
      exact natEquiv_comp_left _ hxf
    · simp only [cocontinuousMaps, Set.mem_ofPred_eq, SSet.homOfVertex_diagramVertex_eq]
      exact hx.2 _
    · rw [SSet.homOfVertex_diagramVertex_eq, SSet.homOfVertex_diagramVertex_eq]
      have e : i' ≫ lift (SSet.const (i.app _ c)) (𝟙 D) =
          lift (SSet.const c) (𝟙 J') ≫ (i ⊗ₘ i') := by
        rw [comp_lift, lift_map, Category.comp_id, Category.id_comp, SSet.comp_const,
          SSet.const_comp]
      rw [reassoc_of% e]
      exact natEquiv_comp_left _ hxf
  · rintro ⟨hl, hr⟩
    let Yset := cocontinuousMaps.{w} D E
    let Y : SSet.{u} := (fullSubcomplex _ Yset : SSet.{u})
    have hY : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Y :=
      fun K hK => hasColimitsOfShape_fullSubcomplex (hasColimitsOfShape_functors (hE K hK))
        (cocontinuousMaps_closed hE K hK)
    have hfun : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
        HasColimitsOfShape K ((ihom D).obj E) := fun K hK => hasColimitsOfShape_functors (hE K hK)
    let res : Y ⟶ (ihom J').obj E := restrictionOn i' Yset
    have hres : IsFullEmbedding res := hi' E hE
    let g : J ⟶ (ihom J').obj E :=
      homOfVertex ((curryFunctors J J' E).app _ (diagramVertex f))
    have hg : ∀ c, g.app _ c ∈ imageClosure res := fun c => by
      have e := evalAt_curry_eq (diagramVertex f) c
      rw [SSet.homOfVertex_diagramVertex_eq] at e
      have := hr c
      rw [← e, SSet.diagramVertex_homOfVertex_eq] at this
      exact this
    obtain ⟨g', hg'⟩ := hres.exists_lift hg
    have hmem : diagramVertex g' ∈ extendableMaps i (cocontinuousMaps.{w} C Y) := by
      refine (h.mem_iff Y hY g').2 fun F hF hFg s hs => ?_
      refine hres.isInvertibleEdge_of_app (InfinityCat.isInvertibleEdge_of_components
        (Edge.mk' (res.app _ (F.app _ s))) fun d => ?_)
      have hcoc : PreservesSmallColimits.{w}
          (F ≫ (fullSubcomplex _ Yset).ι ≫ SSet.evalAt E (i'.app _ d)) := by
        rw [← Category.assoc]
        exact (preservesSmallColimits_into_functors_iff hE _).1
          ((preservesSmallColimits_fullSubcomplex_lift_iff hfun _
            (cocontinuousMaps_closed hE) F).1 hF) _
      have hev : res ≫ SSet.evalAt E d =
          (fullSubcomplex _ Yset).ι ≫ SSet.evalAt E (i'.app _ d) := by
        simp only [res, restrictionOn, Category.assoc]
        exact congrArg (_ ≫ ·) (SSet.pre_app_comp_evalAt i' E d)
      have hagree : NatEquiv (y ≫ F ≫ (fullSubcomplex _ Yset).ι ≫ SSet.evalAt E (i'.app _ d))
          (lift (𝟙 J) (SSet.const d) ≫ f) := by
        have e := curry_comp_evalAt_eq (diagramVertex f) d
        rw [SSet.homOfVertex_diagramVertex_eq] at e
        rw [← hev, ← e]
        have h₁ := natEquiv_comp_right hFg (res ≫ SSet.evalAt E d)
        have h₂ := natEquiv_comp_right hg' (SSet.evalAt E d)
        rw [Category.assoc] at h₁ h₂
        exact natEquiv_trans h₁ h₂
      have := (h.mem_iff E hE _).1 (hl d) _ hcoc hagree s hs
      rw [← hev] at this
      exact this
    obtain ⟨X, hX, hXg⟩ := mem_extendableMaps_iff.1 hmem
    rw [SSet.homOfVertex_diagramVertex_eq] at hXg
    obtain ⟨e, he⟩ := exists_restrictionOn_tensor_eq (D := D) hE i i'
    let vX : (fullSubcomplex _ (cocontinuousMaps.{w} C Y) : SSet.{u}) _⦋0⦌ :=
      ⟨X, (vertex_mem_fullSubcomplex_iff _).2 hX⟩
    refine ⟨e.inv.app _ vX, ?_⟩
    have hv := congrArg (fun φ => φ.app (op ⦋0⦌) (e.inv.app _ vX)) he
    have hinv : e.hom.app _ (e.inv.app _ vX) = vX :=
      congrArg (fun φ => φ.app (op ⦋0⦌) vX) e.inv_hom_id
    rw [← hv]
    change ((ihom (J ⊗ J')).obj E).VertexIso ((uncurryFunctors J J' E).app _
      (((ihom J).map res).app _ ((restrictionOn i (cocontinuousMaps.{w} C Y)).app _
        (e.hom.app _ (e.inv.app _ vX))))) _
    rw [hinv]
    have h₁ : ((ihom J).obj Y).VertexIso
        ((restrictionOn i (cocontinuousMaps.{w} C Y)).app _
          ⟨X, (vertex_mem_fullSubcomplex_iff _).2 hX⟩) (diagramVertex g') := by
      have : ((pre i).app Y).app _ X = diagramVertex (i ≫ homOfVertex X) := by
        conv_lhs => rw [← SSet.diagramVertex_homOfVertex_eq X]
        exact pre_app_diagramVertex i _
      change ((ihom J).obj Y).VertexIso (((pre i).app Y).app _ X) _
      rw [this]
      exact hXg
    have h₂ := nonempty_hoIso_map (uncurryFunctors J J' E)
      (nonempty_hoIso_map ((ihom J).map res) h₁)
    have h₃ : ((ihom (J ⊗ J')).obj E).VertexIso
        ((uncurryFunctors J J' E).app _ (((ihom J).map res).app _ (diagramVertex g')))
        (diagramVertex f) := by
      rw [ihom_map_app_diagramVertex]
      have h' := nonempty_hoIso_map (uncurryFunctors J J' E)
        (a := diagramVertex (g' ≫ res)) (b := diagramVertex g) hg'
      refine ⟨h'.some ≪≫ eqToIso (congrArg (hoFunctor.obj.equiv _).symm ?_)⟩
      change (uncurryFunctors J J' E).app _ (diagramVertex g) = diagramVertex f
      rw [show diagramVertex g = (curryFunctors J J' E).app _ (diagramVertex f) from
        SSet.diagramVertex_homOfVertex_eq _, ← NatTrans.comp_app_apply]
      exact congrArg (fun φ : (ihom (J ⊗ J')).obj E ⟶ (ihom (J ⊗ J')).obj E =>
        φ.app _ (diagramVertex f)) (curryFunctorsIso J J' E).hom_inv_id
    exact ⟨h₂.some ≪≫ h₃.some⟩

/-- The maps extendable to the localisation at the images of the two classes are those
extendable in each variable. -/
theorem extendableMaps_eq_of_presented [Quasicategory P] [Quasicategory T] [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    {i : J ⟶ C} {y : J ⟶ P} {S : P _⦋1⦌ → Prop} (h : IsPresentedBy.{w} i y S)
    {i' : J' ⟶ D} {y' : J' ⟶ P'} {S' : P' _⦋1⦌ → Prop} (h' : IsPresentedBy.{w} i' y' S')
    {k : J ⊗ J' ⟶ T} {y₂ : J ⊗ J' ⟶ Q} {W : Q _⦋1⦌ → Prop} (hk : IsPresentedBy.{w} k y₂ W)
    (Φ : J' _⦋0⦌ → (P ⟶ Q)) (hΦ : ∀ d, PreservesSmallColimits.{w} (Φ d) ∧
      NatEquiv (y ≫ Φ d) (lift (𝟙 J) (SSet.const d) ≫ y₂))
    (Ψ : J _⦋0⦌ → (P' ⟶ Q)) (hΨ : ∀ c, PreservesSmallColimits.{w} (Ψ c) ∧
      NatEquiv (y' ≫ Ψ c) (lift (SSet.const c) (𝟙 J') ≫ y₂))
    (hW : ∀ e, W e ↔ (∃ d s, S s ∧ (Φ d).app _ s = e) ∨ ∃ c s, S' s ∧ (Ψ c).app _ s = e) :
    extendableMaps k (cocontinuousMaps.{w} T E) =
      extendableMaps (i ⊗ₘ i') (separatelyCocontinuousMaps.{w} C D E) := by
  ext v
  obtain ⟨f, rfl⟩ : ∃ f, diagramVertex f = v :=
    ⟨homOfVertex v, SSet.diagramVertex_homOfVertex_eq v⟩
  rw [hk.mem_iff E hE, mem_extendableMaps_tensor_iff hE h h'.generating]
  constructor
  · intro hf
    obtain ⟨F, hF, hFf⟩ := hk.extends_ E hE f
    have hinv := hf F hF hFf
    constructor
    · intro d
      refine (h.mem_iff E hE _).2 fun G hG hGf => ?_
      refine invertsEdges_of_natEquiv (F := Φ d ≫ F) (h.free.natEquiv_of_comp hE
        (PresentableObj.preservesSmallColimits_comp (hΦ d).1 hF) hG ?_) fun s hs => ?_
      · have h₁ := natEquiv_comp_right (hΦ d).2 F
        rw [Category.assoc, Category.assoc] at h₁
        exact natEquiv_trans h₁ (natEquiv_trans (natEquiv_comp_left _ hFf) (natEquiv_symm hGf))
      · exact hinv _ ((hW _).2 (Or.inl ⟨d, s, hs, rfl⟩))
    · intro c
      refine (h'.mem_iff E hE _).2 fun G hG hGf => ?_
      refine invertsEdges_of_natEquiv (F := Ψ c ≫ F) (h'.free.natEquiv_of_comp hE
        (PresentableObj.preservesSmallColimits_comp (hΨ c).1 hF) hG ?_) fun s hs => ?_
      · have h₁ := natEquiv_comp_right (hΨ c).2 F
        rw [Category.assoc, Category.assoc] at h₁
        exact natEquiv_trans h₁ (natEquiv_trans (natEquiv_comp_left _ hFf) (natEquiv_symm hGf))
      · exact hinv _ ((hW _).2 (Or.inr ⟨c, s, hs, rfl⟩))
  · rintro ⟨hl, hr⟩ F hF hFf e he
    rcases (hW e).1 he with ⟨d, s, hs, rfl⟩ | ⟨c, s, hs, rfl⟩
    · refine (h.mem_iff E hE _).1 (hl d) (Φ d ≫ F)
        (PresentableObj.preservesSmallColimits_comp (hΦ d).1 hF) ?_ s hs
      have h₁ := natEquiv_comp_right (hΦ d).2 F
      rw [Category.assoc, Category.assoc] at h₁
      exact natEquiv_trans h₁ (natEquiv_comp_left _ hFf)
    · refine (h'.mem_iff E hE _).1 (hr c) (Ψ c ≫ F)
        (PresentableObj.preservesSmallColimits_comp (hΨ c).1 hF) ?_ s hs
      have h₁ := natEquiv_comp_right (hΨ c).2 F
      rw [Category.assoc, Category.assoc] at h₁
      exact natEquiv_trans h₁ (natEquiv_comp_left _ hFf)

/-- **The tensor product of presented quasicategories.**  The localisation of the free cocomplete
quasicategory on `J ⊗ J'` at the images of the two classes receives a universal map that
preserves colimits in each variable. -/
theorem exists_universal_of_presented [Quasicategory P] [Quasicategory T]
    (hT : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K T)
    {i : J ⟶ C} {y : J ⟶ P} {S : P _⦋1⦌ → Prop} (h : IsPresentedBy.{w} i y S)
    {i' : J' ⟶ D} {y' : J' ⟶ P'} {S' : P' _⦋1⦌ → Prop} (h' : IsPresentedBy.{w} i' y' S')
    {k : J ⊗ J' ⟶ T} {y₂ : J ⊗ J' ⟶ Q} {W : Q _⦋1⦌ → Prop} (hk : IsPresentedBy.{w} k y₂ W)
    (Φ : J' _⦋0⦌ → (P ⟶ Q)) (hΦ : ∀ d, PreservesSmallColimits.{w} (Φ d) ∧
      NatEquiv (y ≫ Φ d) (lift (𝟙 J) (SSet.const d) ≫ y₂))
    (Ψ : J _⦋0⦌ → (P' ⟶ Q)) (hΨ : ∀ c, PreservesSmallColimits.{w} (Ψ c) ∧
      NatEquiv (y' ≫ Ψ c) (lift (SSet.const c) (𝟙 J') ≫ y₂))
    (hW : ∀ e, W e ↔ (∃ d s, S s ∧ (Φ d).app _ s = e) ∨ ∃ c s, S' s ∧ (Ψ c).app _ s = e) :
    ∃ b : C ⊗ D ⟶ T, diagramVertex b ∈ separatelyCocontinuousMaps.{w} C D T ∧
      NatEquiv k ((i ⊗ₘ i') ≫ b) ∧
      ∀ (E : SSet.{u}) [Quasicategory E],
        (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        ∃ r : (fullSubcomplex _ (cocontinuousMaps.{w} T E) : SSet.{u}) ⟶
            (fullSubcomplex _ (separatelyCocontinuousMaps.{w} C D E) : SSet.{u}),
          r ≫ (fullSubcomplex _ _).ι = (fullSubcomplex _ _).ι ≫ (pre b).app E ∧
            IsEquivalence r :=
  exists_universal_separatelyCocontinuous h.generating h'.generating hk.generating hT
    fun _ _ hE => extendableMaps_eq_of_presented hE h h' hk Φ hΦ Ψ hΨ hW

end InfinityCat
