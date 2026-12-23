import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionOfSquare
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.Operators.Postcomposition

/-!
# The projection transformation

For a symmetric monoidal functor from `C` to `D` with right adjoint `G` on underlying
infinity-categories, an object `M` of `D` and a map `i` from `K` to `C`, the projection maps
`G M ⊗ i ⟶ G (M ⊗ F i)` form a natural transformation: it is the adjunct of a morphism of the
monoidal homotopy category of functors out of `K`.  Its component at a vertex is invertible
exactly when a projection map at the value of `i` there is one.

See more: Lurie, *Higher algebra*, Remark 2.1.3.4; Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `InfinityCat.Operators.exists_projectionTransformation`: the transformation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  Functor.LaxMonoidal Functor.OplaxMonoidal

namespace InfinityCat

open SymmetricMonoidalInfinityCategory

namespace Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {G : underlyingQCat D ⟶ underlyingQCat C}
  (adj : Adjunction (underlyingFunctor hf) G)

/-- The adjunct of a morphism, followed by the counit, is the morphism. -/
theorem map_adjunct_colourCounit {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {M : (underlyingQCat D).obj _⦋0⦌}
    (g : (HoCat.functor (underlyingFunctor hf)).obj
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlyingQCat C).obj) x) ⟶
      Truncated.HomotopyCategory.mk M) :
    ∃ h, (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
        (ofSymMon hf)).map ((underlyingToColours C).map
          ((Adjunction.homotopyCategoryAdjunction adj).homEquiv _ _ g)) ≫ colourCounit hf adj M =
      eqToHom h ≫ (underlyingToColours D).map g := by
  refine ⟨rfl, ?_⟩
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    ((underlyingToColoursIso hf).hom.naturality
      ((Adjunction.homotopyCategoryAdjunction adj).homEquiv _ _ g))).trans
        (Category.assoc _ _ _))).trans ?_
  refine congrArg (_ ≫ ·) (((underlyingToColours D).map_comp _ _).symm.trans
    (congrArg (underlyingToColours D).map ?_))
  exact (CategoryTheory.Adjunction.homEquiv_counit _ _ _ _).symm.trans
    (((Adjunction.homotopyCategoryAdjunction adj).homEquiv _ _).symm_apply_apply g)

/-- The adjunct of an edge. -/
noncomputable abbrev adjunctOf {x : (underlying C.proj : SSet.{u}) _⦋0⦌}
    {M : (underlyingQCat D).obj _⦋0⦌} (e : Edge ((underlyingFunctor hf).hom.app _ x) M) :
    Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlying C.proj : SSet.{u})) x ⟶
      Truncated.HomotopyCategory.mk (G.hom.app _ M) :=
  (Adjunction.homotopyCategoryAdjunction adj).homEquiv
    (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlyingQCat C).obj) x)
    (Truncated.HomotopyCategory.mk M) (Truncated.HomotopyCategory.homMk e.toTruncated)

/-- The composite of the unit with the image of a homotopy is the adjunct, at every vertex. -/
theorem homMk_component_adjunct {K : SSet.{u}} {p : K ⟶ (underlying C.proj : SSet.{u})}
    {q : K ⟶ (underlying D.proj : SSet.{u})} {hc : K ⊗ Δ[1] ⟶ (underlying D.proj : SSet.{u})}
    (hc₀ : ι₀ ≫ hc = p ≫ (underlyingFunctor hf).hom) (hc₁ : ι₁ ≫ hc = q)
    {τ η : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})} (hη : η = (p ▷ Δ[1]) ≫ adj.unit)
    {m : K ⟶ (underlying C.proj : SSet.{u})} (hη₀ : ι₀ ≫ η = p) (hη₁ : ι₁ ≫ η = m)
    (hg₀ : ι₀ ≫ hc ≫ G.hom = m) (hg₁ : ι₁ ≫ hc ≫ G.hom = q ≫ G.hom)
    (h₀ : ι₀ ≫ τ = p) (h₁ : ι₁ ≫ τ = q ≫ G.hom)
    (hτ : diagramHom τ h₀ h₁ = diagramHom η hη₀ hη₁ ≫ diagramHom (hc ≫ G.hom) hg₀ hg₁)
    (z : K _⦋0⦌) :
    Truncated.HomotopyCategory.homMk (MapEdge.component τ h₀ h₁ z).toTruncated =
      adjunctOf hf adj (x := p.app _ z) (M := q.app _ z) (MapEdge.component hc hc₀ hc₁ z) := by
  obtain rfl : m = p ≫ (underlyingFunctor hf).hom ≫ G.hom := by
    rw [← hg₀, ← Category.assoc, hc₀, Category.assoc]
  subst hη
  refine (underlyingToColours C).map_injective ?_
  have e₁ := map_eval_diagramHom τ h₀ h₁ z
  rw [hτ, Functor.map_comp, map_eval_diagramHom _ hη₀ hη₁ z,
    map_eval_diagramHom (hc ≫ G.hom) hg₀ hg₁ z] at e₁
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    cancel_epi] at e₁
  replace e₁ := (cancel_mono _).1 ((Category.assoc _ _ _).trans e₁)
  refine e₁.symm.trans (((underlyingToColours C).map_comp _ _).symm.trans
    (congrArg (underlyingToColours C).map ?_))
  refine Eq.trans ?_ (CategoryTheory.Adjunction.homEquiv_unit
    (adj := Adjunction.homotopyCategoryAdjunction adj)
    (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (underlyingQCat C).obj) (p.app _ z))
    (Y := Truncated.HomotopyCategory.mk (q.app _ z)) (f := _)).symm
  refine congrArg₂ (· ≫ ·) ?_ ?_
  · exact congrArg Truncated.HomotopyCategory.homMk
      (Truncated.Edge.ext (HoCat.component_whiskerRight adj.unit p z))
  · exact congrArg Truncated.HomotopyCategory.homMk
      (Truncated.Edge.ext (HoCat.component_comp_map hc G.hom z))

/-- After the comparison of the square, the value of a morphism of maps is the class of the
component. -/
theorem evalPostIso_comp_map {K : SSet.{u}} {p : K ⟶ (underlying C.proj : SSet.{u})}
    {q : K ⟶ (underlying D.proj : SSet.{u})} {hc : K ⊗ Δ[1] ⟶ (underlying D.proj : SSet.{u})}
    (hc₀ : ι₀ ≫ hc = p ≫ (underlyingFunctor hf).hom) (hc₁ : ι₁ ≫ hc = q) (z : K _⦋0⦌) :
    ∃ h h', (evalPostIso hf K z).hom.app (diagramColour p) ≫
      (colourFunctor (isOperatorCategory_homotopyIndex (pointwise D K))
        (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)).map
          (eqToHom (colour_post hf p) ≫ diagramHom hc hc₀ hc₁) =
      eqToHom h ≫ (underlyingToColours D).map
        (Truncated.HomotopyCategory.homMk (MapEdge.component hc hc₀ hc₁ z).toTruncated) ≫
        eqToHom h' := by
  obtain ⟨hα, hα'⟩ := evalPostIso_app hf K z (diagramColour p)
  refine ⟨hα.trans ((congrArg (colourFunctor (isOperatorCategory_homotopyIndex (pointwise D K))
    (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)).obj (colour_post hf p)).trans
    (colour_eval _ z)), (colour_eval q z).symm, ?_⟩
  rw [hα', Functor.map_comp, eqToHom_map, map_eval_diagramHom]
  exact (eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _)

/-- The value at a vertex of the map `F (G M) ⟶ M` of constant diagrams given by the counit is
the counit. -/
theorem exists_eval_counit {K : SSet.{u}} (M : (underlyingQCat D).obj _⦋0⦌) (z : K _⦋0⦌)
    (hε₀ : ι₀ ≫ constEdge K (TwoCells.componentEdge (f := G ≫ underlyingFunctor hf) (g := 𝟙 _)
      adj.counit adj.ι₀_counit adj.ι₁_counit M) =
        SSet.const (G.hom.app _ M) ≫ (underlyingFunctor hf).hom)
    : ∃ (hX : (colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
        (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z)).obj
          (diagramColour (SSet.const (G.hom.app _ M))) = colourAt C (G.hom.app _ M))
      (hY : (colourFunctor (isOperatorCategory_homotopyIndex (pointwise D K))
        (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)).obj
          (diagramColour (SSet.const M)) = colourAt D M),
      (evalPostIso hf K z).hom.app (diagramColour (SSet.const (G.hom.app _ M))) ≫
        (colourFunctor (isOperatorCategory_homotopyIndex (pointwise D K))
          (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)).map
            (eqToHom (colour_post hf _) ≫ diagramHom _ hε₀ (ι₁_constEdge _)) =
      eqToHom (congrArg (colourFunctor (isOperatorCategory_homotopyIndex C)
        (isOperatorCategory_homotopyIndex D) (ofSymMon hf)).obj hX) ≫ colourCounit hf adj M ≫
          eqToHom hY.symm := by
  obtain ⟨h, h', e⟩ := evalPostIso_comp_map hf hε₀ (ι₁_constEdge _) z
  have hX : (colourFunctor (isOperatorCategory_homotopyIndex (pointwise C K))
      (isOperatorCategory_homotopyIndex C) (pointwiseEval C K z)).obj
        (diagramColour (SSet.const (G.hom.app _ M))) = colourAt C (G.hom.app _ M) :=
    (colour_eval _ z).trans (congrArg (colourAt C) (const_app_zero _ z))
  have hY : (colourFunctor (isOperatorCategory_homotopyIndex (pointwise D K))
      (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)).obj
        (diagramColour (SSet.const M)) = colourAt D M :=
    (colour_eval _ z).trans (congrArg (colourAt D) (const_app_zero _ z))
  refine ⟨hX, hY, e.trans ?_⟩
  have hedge : (MapEdge.component (constEdge K (TwoCells.componentEdge (f := G ≫ underlyingFunctor hf)
      (g := 𝟙 _) adj.counit adj.ι₀_counit adj.ι₁_counit M)) hε₀ (ι₁_constEdge _) z).edge =
      (TwoCells.componentEdge (f := G ≫ underlyingFunctor hf)
        (g := 𝟙 _) adj.counit adj.ι₀_counit adj.ι₁_counit M).edge := by
    show SSet.yonedaEquiv _ = _
    rw [constEdge, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  have hcl := (TwoCells.eqToHom_homMk_eqToHom (E := (underlying D.proj : SSet.{u}))
    (TwoCells.componentEdge (f := G ≫ underlyingFunctor hf)
        (g := 𝟙 _) adj.counit adj.ι₀_counit adj.ι₁_counit M).toTruncated
    (MapEdge.component (constEdge K (TwoCells.componentEdge (f := G ≫ underlyingFunctor hf)
      (g := 𝟙 _) adj.counit adj.ι₀_counit adj.ι₁_counit M)) hε₀ (ι₁_constEdge _) z).toTruncated
    hedge.symm (congrArg Truncated.HomotopyCategory.mk (congrArg ((underlyingFunctor hf).hom.app _)
      (const_app_zero (G.hom.app _ M) z)))
    (congrArg Truncated.HomotopyCategory.mk (const_app_zero M z).symm)).symm
  refine (congrArg (fun t => eqToHom h ≫ (underlyingToColours D).map t ≫ eqToHom h') hcl).trans ?_
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  exact congrArg (eqToHom _ ≫ ·) (Category.id_comp _).symm

/-- The adjunct of a component has as adjunct the value of the morphism of maps. -/
theorem map_adjunctOf_eval {K : SSet.{u}} {p : K ⟶ (underlying C.proj : SSet.{u})}
    {q : K ⟶ (underlying D.proj : SSet.{u})} {hc : K ⊗ Δ[1] ⟶ (underlying D.proj : SSet.{u})}
    (hc₀ : ι₀ ≫ hc = p ≫ (underlyingFunctor hf).hom) (hc₁ : ι₁ ≫ hc = q) (z : K _⦋0⦌) :
    (colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf)).map (eqToHom (colour_eval p z) ≫ (underlyingToColours C).map
        (adjunctOf hf adj (MapEdge.component hc hc₀ hc₁ z))) ≫
      colourCounit hf adj (q.app _ z) ≫ eqToHom (colour_eval q z).symm =
    (evalPostIso hf K z).hom.app (diagramColour p) ≫
      (colourFunctor (isOperatorCategory_homotopyIndex (pointwise D K))
        (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)).map
          (eqToHom (colour_post hf p) ≫ diagramHom hc hc₀ hc₁) := by
  obtain ⟨h, h', e⟩ := evalPostIso_comp_map hf hc₀ hc₁ z
  obtain ⟨hadj, hadj'⟩ := map_adjunct_colourCounit hf adj
    (x := p.app _ z) (M := q.app _ z)
    (Truncated.HomotopyCategory.homMk (MapEdge.component hc hc₀ hc₁ z).toTruncated)
  refine Eq.trans ?_ e.symm
  refine ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans (Category.assoc _ _ _)).trans ?_
  refine ((congrArg₂ (· ≫ ·) (eqToHom_map _ _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom _) hadj'))).trans ?_)
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact eqToHom_trans_assoc _ _ _

/-- In a square of functors, equations of adjuncts are carried along morphisms. -/
theorem map_eq_of_square {E E' A B : Type*} [Category E] [Category E'] [Category A] [Category B]
    {S : E ⥤ A} {S' : E' ⥤ B} {Φ' : E ⥤ E'} {Φ : A ⥤ B} (α : S ⋙ Φ ≅ Φ' ⋙ S') {X Xp : E}
    (j : X ⟶ Xp) {T : A} {u : S.obj Xp ⟶ T} {Q : B} {cT : Φ.obj T ⟶ Q} {Y Y₀ : E'}
    {w : Q ⟶ S'.obj Y₀} {c' : Φ'.obj Xp ⟶ Y₀} {l : Y₀ ⟶ Y} {c : Φ'.obj X ⟶ Y}
    (h : Φ.map u ≫ cT ≫ w = α.hom.app Xp ≫ S'.map c') (hc : Φ'.map j ≫ c' ≫ l = c) :
    Φ.map (S.map j ≫ u) ≫ cT ≫ w ≫ S'.map l = α.hom.app X ≫ S'.map c := by
  subst hc
  rw [Functor.map_comp, Category.assoc, reassoc_of% h, ← S'.map_comp]
  refine (α.hom.naturality_assoc j _).trans ?_
  simp

include adj in
/-- The projection maps at the values of `i` form a transformation: its component at a vertex
is invertible exactly when a projection map there is. -/
theorem exists_projectionTransformation {K : SSet.{u}}
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    {T' : (underlying D.proj : SSet.{u}) ⊗ (underlying D.proj : SSet.{u}) ⟶
      (underlying D.proj : SSet.{u})} (hT' : D.IsTensorProduct T')
    (M : (underlyingQCat D).obj _⦋0⦌) (i : K ⟶ (underlying C.proj : SSet.{u})) :
    ∃ (τ : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})),
      ι₀ ≫ τ = lift (SSet.const (G.hom.app _ M)) i ≫ T ∧
      ι₁ ≫ τ = lift (SSet.const M) (i ≫ (underlyingFunctor hf).hom) ≫ T' ≫ G.hom ∧
      ∀ (z : K _⦋0⦌) (P : (underlyingQCat C).obj _⦋0⦌) (Q : (underlyingQCat D).obj _⦋0⦌)
        (d : Edge P (G.hom.app _ Q)), IsProjectionMap hf adj M (i.app _ z) d →
          (IsInvertibleEdge d ↔
            IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
              (lift (SSet.const z) (𝟙 Δ[1]) ≫ τ)))) := by
  let F := (underlyingFunctor hf).hom
  let p : K ⟶ (underlying C.proj : SSet.{u}) := lift (SSet.const (G.hom.app _ M)) i ≫ T
  let q : K ⟶ (underlying D.proj : SSet.{u}) := lift (SSet.const M) (i ≫ F) ≫ T'
  let hE := isOperatorCategory_homotopyIndex (pointwise C K)
  let hE' := isOperatorCategory_homotopyIndex (pointwise D K)
  let Φ' := colourFunctor hE hE' (pointwisePost hf K)
  let rC : Colours hE := diagramColour (SSet.const (G.hom.app _ M))
  let bC : Colours hE := diagramColour i
  let mD : Colours hE' := diagramColour (SSet.const M)
  obtain ⟨j⟩ := nonempty_diagramColour_tensor_iso hT (SSet.const (G.hom.app _ M)) i
  obtain ⟨j'⟩ := nonempty_diagramColour_tensor_iso hT' (SSet.const M) (i ≫ F)
  let εM := TwoCells.componentEdge (f := G ≫ underlyingFunctor hf) (g := 𝟙 _) adj.counit
    adj.ι₀_counit adj.ι₁_counit M
  have hε₀ : ι₀ ≫ constEdge K εM = SSet.const (G.hom.app _ M) ≫ F :=
    (ι₀_constEdge εM).trans (by rw [const_comp]; rfl)
  let e : Φ'.obj rC ⟶ mD :=
    eqToHom (colour_post hf _) ≫ diagramHom (constEdge K εM) hε₀ (ι₁_constEdge εM)
  let l : diagramColour q ≅ mD ⊗ Φ'.obj bC :=
    j'.symm ≪≫ whiskerLeftIso mD (eqToIso (colour_post hf i).symm)
  let c : diagramColour (p ≫ F) ⟶ diagramColour q :=
    eqToHom (colour_post hf p).symm ≫ Φ'.map j.inv ≫ (δ Φ' rC bC ≫ e ▷ Φ'.obj bC) ≫ l.inv
  obtain ⟨hc, hc₀, hc₁, hhc⟩ := exists_diagramHom c
  have hη₀ : ι₀ ≫ (p ▷ Δ[1]) ≫ adj.unit = p := by
    rw [ι₀_comp_assoc, adj.ι₀_unit]
    exact Category.comp_id p
  have hη₁ : ι₁ ≫ (p ▷ Δ[1]) ≫ adj.unit = p ≫ F ≫ G.hom := by
    rw [ι₁_comp_assoc, adj.ι₁_unit]
  have hg₀ : ι₀ ≫ hc ≫ G.hom = p ≫ F ≫ G.hom := by
    rw [← Category.assoc, hc₀, Category.assoc]
  have hg₁ : ι₁ ≫ hc ≫ G.hom = q ≫ G.hom := by rw [← Category.assoc, hc₁]
  obtain ⟨τ, h₀, h₁, hτ⟩ :=
    exists_diagramHom (diagramHom _ hη₀ hη₁ ≫ diagramHom (hc ≫ G.hom) hg₀ hg₁)
  refine ⟨τ, h₀, h₁.trans (Category.assoc _ _ _), fun z P Q d hd => ?_⟩
  refine Iff.trans ?_ (⟨isInvertibleEdge_of_edge_eq (f := MapEdge.component τ h₀ h₁ z)
    (f' := Edge.mk' _) rfl, isInvertibleEdge_of_edge_eq (f' := MapEdge.component τ h₀ h₁ z) rfl⟩ :
      IsInvertibleEdge (MapEdge.component τ h₀ h₁ z) ↔ _)
  rw [isInvertibleEdge_iff_isIso_class (MapEdge.component τ h₀ h₁ z),
    homMk_component_adjunct hf adj hc₀ hc₁ rfl hη₀ hη₁ hg₀ hg₁ h₀ h₁ hτ z]
  obtain ⟨x, c', hc', hx, hiff⟩ := exists_projection_of_isProjectionMap hf adj hd
  let hP := isOperatorCategory_homotopyIndex C
  let S := colourFunctor hE hP (pointwiseEval C K z)
  let S' := colourFunctor hE' (isOperatorCategory_homotopyIndex D) (pointwiseEval D K z)
  let Φ := colourFunctor hP (isOperatorCategory_homotopyIndex D) (ofSymMon hf)
  let iq : colourAt D (q.app _ z) ≅ S'.obj (mD ⊗ Φ'.obj bC) :=
    eqToIso (colour_eval q z).symm ≪≫ S'.mapIso l
  let v : S.obj (diagramColour p) ⟶ colourAt C (G.hom.app _ (q.app _ z)) :=
    eqToHom (colour_eval p z) ≫ (underlyingToColours C).map
      (adjunctOf hf adj (MapEdge.component hc hc₀ hc₁ z))
  have hT : ∀ V, Function.Bijective fun y : V ⟶ colourAt C (G.hom.app _ (q.app _ z)) =>
      Φ.map y ≫ colourCounit hf adj (q.app _ z) ≫ iq.hom := fun V => by
    suffices h : (fun y : V ⟶ colourAt C (G.hom.app _ (q.app _ z)) =>
        Φ.map y ≫ colourCounit hf adj (q.app _ z) ≫ iq.hom) =
        ⇑iq.homToEquiv ∘ fun y => Φ.map y ≫ colourCounit hf adj (q.app _ z) from
      h ▸ iq.homToEquiv.bijective.comp (bijective_colourCounit hf adj (q.app _ z) V)
    exact funext fun y => (Category.assoc _ _ _).symm
  obtain ⟨d₁, c₁, hc₁', hd₁, hiff₁⟩ := exists_projection_of_square (evalPostIso hf K z) (M := mD)
    (R := rC) (B := bC) e (colourCounit hf adj (q.app _ z) ≫ iq.hom) hT (S.map j.hom ≫ v)
    (map_eq_of_square (evalPostIso hf K z) j.hom (map_adjunctOf_eval hf adj hc₀ hc₁ z)
      (by
        rw [hhc]
        simp only [c, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        refine (congrArg (Φ'.map j.hom ≫ ·) (eqToHom_trans_assoc _ _ _)).trans ?_
        refine (congrArg (Φ'.map j.hom ≫ ·) (Category.id_comp _)).trans ?_
        exact (Φ'.map_comp_assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          ((congrArg Φ'.map j.hom_inv_id).trans (Φ'.map_id _))).trans (Category.id_comp _))))
  obtain ⟨hX, hY, hcε⟩ := exists_eval_counit hf adj M z hε₀
  obtain ⟨x₁, c₂, hc₂', hx₁, hiff₂⟩ := exists_projection_of_eqToHom hX (colour_eval i z) hY hcε
    hc₁' hd₁
  rw [← hiff, isIso_iff_of_universal c' c₂ hc' hc₂' x x₁ (hx.trans hx₁.symm), hiff₂, hiff₁]
  have : IsIso (S.map j.hom) := (S.mapIso j).isIso_hom
  have hl : IsIso (S.map j.hom ≫ v) ↔ IsIso v := isIso_comp_left_iff _ _
  have hl' : IsIso v ↔ IsIso ((underlyingToColours C).map
      (adjunctOf hf adj (MapEdge.component hc hc₀ hc₁ z))) := isIso_comp_left_iff _ _
  exact hl.trans (hl'.trans
    ⟨fun h => @isIso_of_reflects_iso _ _ _ _ _ _ _ (underlyingToColours C) h _,
      fun h => @Functor.map_isIso _ _ _ _ _ _ (underlyingToColours C) _ h⟩)

end Operators

end InfinityCat
