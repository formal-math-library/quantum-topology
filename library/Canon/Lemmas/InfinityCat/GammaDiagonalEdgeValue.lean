import Canon.Lemmas.InfinityCat.ClassifyingEdgeValue
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.FibreOverEmptySet
import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.SSet.Anodyne

/-!
# Values at closed morphisms of maps out of the diagonal of a `Γ`-object

For a symmetric monoidal infinity-category the coCartesian sections over the pointed maps out of
`⟨0⟩` form a space in which any two objects are equivalent: the unit is unique.  So a natural
transformation given by a map out of the diagonal has a value at every closed morphism and every
choice of unit: the value of the map at the cell of the morphism, conjugated by equivalences that
carry the value at the empty morphism between the same ends to the identity.

## Main results

* `InfinityCat.isInvertibleEdge_gammaSections_zero`: maps of units are invertible.
* `InfinityCat.exists_isInvertibleEdge_gammaSections_zero`: units are equivalent.
* `InfinityCat.gammaDiagonal.exists_isEdgeValue`: the value at a closed morphism.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.NUpleSimplicialSpace
open InfinityCat.classifyingSegalSpace (evalAt_app_injective)
open SSet.Truncated.HomotopyCategory (homMk)

namespace InfinityCat

variable {C : SSet.{w}} {q : C ⟶ NFin.{w}}

/-- All morphisms of coCartesian sections over the pointed maps out of `⟨0⟩` are invertible. -/
theorem isInvertibleEdge_gammaSections_zero (hq : IsSymmetricMonoidal q)
    {x y : (coCartesianSections q (gammaUnderTarget ((0 : ℕ) : SegalGamma)) : SSet.{w}) _⦋0⦌}
    (e : SSet.Edge x y) :
    (coCartesianSections q (gammaUnderTarget ((0 : ℕ) : SegalGamma)) : SSet.{w}).IsInvertibleEdge
      e.edge := by
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory (𝟙_ SSet.{w}) := ⟨fun _ _ _ _ _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  let v₀ : (gammaUnder.{w}.obj (op ((0 : ℕ) : SegalGamma))) _⦋0⦌ :=
    nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{w}.obj ((0 : ℕ) : SegalGamma))))
  have hev : coCartesianSectionsEval q (gammaUnderTarget ((0 : ℕ) : SegalGamma)) v₀ ≫ q =
      SSet.const (NFin.pt.{w} 0) := by
    rw [coCartesianSectionsEval_comp, gammaUnderTarget, ← Category.assoc, lift_fst, SSet.const_comp]
    rfl
  refine isInvertibleEdge_coCartesianFamilies_of_eval (x₀ := v₀)
    (fun z => ⟨(nerve.edgeMk (Under.mkIdInitial.to (nerveEquiv z))).ofEq rfl
      (Equiv.symm_apply_apply _ z)⟩)
    e (z := PUnit.unit) rfl ?_
  exact LocalizationExistence.isInvertibleEdge_app (fibre q (NFin.pt.{w} 0)).ι
    ((isInvertibleEdge_iff_edge _).1 (hq.isInvertibleEdge_fibre_zero
      (e.map (Subcomplex.lift _ (range_le_fibre q _ _ hev)))))

/-- Any two coCartesian sections over the pointed maps out of `⟨0⟩` are joined by an invertible
edge. -/
theorem exists_isInvertibleEdge_gammaSections_zero (hq : IsSymmetricMonoidal q)
    (x y : (coCartesianSections q (gammaUnderTarget ((0 : ℕ) : SegalGamma)) : SSet.{w}) _⦋0⦌) :
    ∃ e : SSet.Edge x y,
      (coCartesianSections q (gammaUnderTarget ((0 : ℕ) : SegalGamma)) :
        SSet.{w}).IsInvertibleEdge e.edge := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory (𝟙_ SSet.{w}) := ⟨fun _ _ _ _ _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  let a := FinPtd.ofGamma.{w}.obj ((0 : ℕ) : SegalGamma)
  let v₀ : (gammaUnder.{w}.obj (op ((0 : ℕ) : SegalGamma))) _⦋0⦌ :=
    nerveEquiv.symm (Under.mk (𝟙 a))
  let g₀ := lift (SSet.const v₀) (𝟙 (𝟙_ SSet.{w})) ≫ gammaUnderTarget ((0 : ℕ) : SegalGamma)
  have hg₀ : g₀ = SSet.const (NFin.pt.{w} 0) := by
    change lift _ _ ≫ fst _ _ ≫ _ = _
    rw [← Category.assoc, lift_fst, SSet.const_comp]
    rfl
  obtain ⟨E, hE₁, hE₂, hE⟩ := hc.exists_evaluation_trivialFibration
    (P := Under a) (g := gammaUnderTarget ((0 : ℕ) : SegalGamma)) Under.mkIdInitial
    (t := pullback.fst q g₀) (π := pullback.snd q g₀) (IsPullback.of_hasPullback q g₀)
  have hmem : Subcomplex.range (E ≫ pullback.fst q g₀) ≤ fibre q (NFin.pt.{w} 0) := by
    refine range_le_fibre q _ _ ?_
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg ((E ≫ pullback.snd q g₀) ≫ ·) hg₀).trans (SSet.comp_const _ _)
  let E' := Subcomplex.lift (E ≫ pullback.fst q g₀) hmem
  have pt : (Δ[0] : SSet.{w}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  obtain ⟨e₀, -⟩ := AreNaturallyEquivalent.exists_edge (hq.areNaturallyEquivalent_of_rho (n := 0)
    (W := SSet.const (X := Δ[0]) (E'.app _ x)) (W' := SSet.const (X := Δ[0]) (E'.app _ y))
    (G := fun i : Fin 0 => i.elim0) (fun i => i.elim0) fun i => i.elim0) pt
  have hw : SSet.yonedaEquiv.symm (e₀.map (fibre q (NFin.pt.{w} 0)).ι).edge ≫ q =
      toUnit _ ≫ g₀ := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, fibre_ι_comp, SSet.comp_const,
      hg₀, SSet.comp_const]
  have hb : ∀ (i : Fin 2) (z), (fibre q (NFin.pt.{w} 0) : SSet.{w}).δ i e₀.edge = E'.app _ z →
      (pullback q g₀).δ i (SSet.yonedaEquiv (pullback.lift _ _ hw)) = E.app _ z := fun i z hz => by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.symm_apply_apply]
    refine pullback.hom_ext ?_ (toUnit_unique _ _)
    rw [Category.assoc, pullback.lift_fst, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_comp, Edge.map_edge, ← δ_naturality_apply, hz]
    rfl
  obtain ⟨e⟩ := SSet.KanHomotopy.nonempty_edge_of_rlp E hE
    (SSet.Edge.mk (SSet.yonedaEquiv (pullback.lift _ _ hw))
      (hb 1 x (e₀.src_eq.trans (const_app_zero _ _)))
      (hb 0 y (e₀.tgt_eq.trans (const_app_zero _ _))))
  exact ⟨e, isInvertibleEdge_gammaSections_zero hq e⟩

/-- An invertible edge between two vertices of a quasicategory is the edge of a path between the
objects that they are of its classifying diagram. -/
theorem classifyingSegalSpace.exists_edge_zeroSlice {T : SSet.{w}} [Quasicategory T]
    (a b : ((classifyingSegalSpace.obj T).zeroSlice _⦋0⦌) _⦋0⦌)
    (ε : SSet.Edge ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ a.1)
      ((SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ b.1))
    (hε : T.IsInvertibleEdge ε.edge) :
    ∃ γ : SSet.Edge a b, (classifyingSegalSpace.pathEdge γ).edge = ε.edge := by
  let w := SSet.yonedaEquiv (MonoidalClosed.curry
    (snd (Δ[0] : SSet.{w}) Δ[1] ≫ SSet.yonedaEquiv.symm ε.edge))
  have hw : (SSet.evalAt T (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _ w = ε.edge := by
    rw [← SSet.yonedaEquiv_comp]
    unfold SSet.evalAt
    rw [comp_lift_const_assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  have hmem : w ∈ (core ((ihom (Δ[0] : SSet.{w})).obj T)).obj (op ⦋1⦌) := by
    intro e
    have h := isInvertibleEdge_curry_of_components
      (_ ◁ SSet.stdSimplex.{w}.map e ≫ snd (Δ[0] : SSet.{w}) Δ[1] ≫
        SSet.yonedaEquiv.symm ε.edge) fun k => by
        rw [lift_whiskerLeft_assoc, lift_snd_assoc, Category.id_comp]
        rcases classifyingSegalSpace.eq_id_or_const e with rfl | ⟨j, rfl⟩
        · erw [CategoryTheory.Functor.map_id, Category.id_comp, Equiv.apply_symm_apply]
          exact hε
        · rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
          exact ⟨(Edge.InvStruct.invStructId
            (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op ε.edge)).ofEq
              ((Functor.map_comp_apply T _ _ _).symm.trans
                (congrArg (fun θ : ⦋1⦌ ⟶ ⦋1⦌ => T.map θ.op ε.edge) rfl))⟩
    rw [MonoidalClosed.curry_natural_left, ← SSet.yonedaEquiv_naturality] at h
    obtain ⟨I⟩ := h
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  refine ⟨SSet.Edge.mk ⟨w, hmem⟩ (Subtype.ext (evalAt_app_injective ?_))
    (Subtype.ext (evalAt_app_injective ?_)), hw⟩
  · exact (δ_naturality_apply _ 1 w).trans ((congrArg (T.δ 1) hw).trans ε.src_eq)
  · exact (δ_naturality_apply _ 0 w).trans ((congrArg (T.δ 0) hw).trans ε.tgt_eq)

namespace gammaDiagonal

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{w} (0 + 1)} {H : gammaDiagonal F ⟶ C}

/-- The value at a closed morphism at any unit: the value of the map at the cell of the morphism,
conjugated by equivalences that carry the value at the empty morphism between the same ends to
the identity. -/
theorem exists_isEdgeValue [InnerFibration q] (hH : H ≫ q = base F)
    (hcc : SendsPushesToCoCartesian F q H) (hinv : SendsPathsToInvertible F H)
    (hq : IsSymmetricMonoidal q)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 1 F (zeroIndex 0) p)
    (o : ((gammaClassifyingDiagram q).obj (0 : ℕ)).Obj) :
    ∃ (m : (underlying q : SSet.{w}) _⦋0⦌) (e : SSet.Edge m m)
      (x y : (underlying q : SSet.{w}) _⦋0⦌) (a a₀ : SSet.Edge x y) (l : SSet.Edge x m)
      (r : SSet.Edge y m),
      classifyingSegalSpace.IsEdgeValue (gammaClassifyingDiagram.toUnderlying q)
        (symmMonoidalFun.ofNatTrans (toGammaClassifying hH hcc hinv)) p o e ∧
      a.edge.1 = H.app (op ⦋1⦌) ((ofUnderlying F).app _ (diagonalOfVertex p)) ∧
      a₀.edge.1 = H.app (op ⦋1⦌) ((ofUnderlying F).app _ (diagonalOfVertex
        (((F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
          (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p)))) ∧
      (underlying q : SSet.{w}).IsInvertibleEdge l.edge ∧
      (underlying q : SSet.{w}).IsInvertibleEdge r.edge ∧
      homMk a.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated ≫ homMk e.toTruncated ∧
      homMk a₀.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated := by
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have : Quasicategory (𝟙_ SSet.{w}) := ⟨fun _ _ _ _ _ => ⟨toUnit _, toUnit_unique _ _⟩⟩
  have : ∀ m, Quasicategory ((gammaSections q).obj m) :=
    fun m => quasicategory_coCartesianSections_of_innerFibration q (gammaUnderTarget m)
  have : Quasicategory (underlying q : SSet.{w}) := quasicategory_fibre q _
  let η := toGammaClassifying hH hcc hinv
  let S₀ := (gammaSections q).obj ((0 : ℕ) : SegalGamma)
  let v := gammaClassifyingDiagram q
  let u := ((η.app (0 : ℕ)).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
    (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p)
  obtain ⟨εt, hεt⟩ : ∃ e : SSet.Edge (X := S₀)
      ((SSet.evalAt S₀ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
        (edgeTarget (v.obj (0 : ℕ)).zeroSlice u).1)
      ((SSet.evalAt S₀ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
        ((v.obj (0 : ℕ)).objZero o).1), S₀.IsInvertibleEdge e.edge :=
    exists_isInvertibleEdge_gammaSections_zero hq
    ((SSet.evalAt S₀ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
      (edgeTarget (v.obj (0 : ℕ)).zeroSlice u).1)
    ((SSet.evalAt S₀ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
      ((v.obj (0 : ℕ)).objZero o).1)
  let top : SSet.Edge (X := S₀)
      ((SSet.evalAt S₀ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
        (edgeSource (v.obj (0 : ℕ)).zeroSlice u).1)
      ((SSet.evalAt S₀ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1))).app _
        (edgeTarget (v.obj (0 : ℕ)).zeroSlice u).1) :=
    classifyingSegalSpace.arrowEdge (T := S₀) u
  obtain ⟨εs, hεs⟩ := TwoCells.exists_homMk_eq
    (homMk (V := (truncation 2).obj S₀) top.toTruncated ≫
      homMk (V := (truncation 2).obj S₀) εt.toTruncated)
  obtain ⟨γt, hγt⟩ := classifyingSegalSpace.exists_edge_zeroSlice (T := S₀)
    (edgeTarget (v.obj (0 : ℕ)).zeroSlice u) ((v.obj (0 : ℕ)).objZero o) εt hεt
  obtain ⟨γs, hγs⟩ := classifyingSegalSpace.exists_edge_zeroSlice (T := S₀)
    (edgeSource (v.obj (0 : ℕ)).zeroSlice u) ((v.obj (0 : ℕ)).objZero o) εs
    (isInvertibleEdge_gammaSections_zero hq εs)
  obtain ⟨m, e, x, y, a, l, r, he, ha, hl, hr, heq⟩ :=
    classifyingSegalSpace.exists_isEdgeValue_ofNatTrans
      (S := gammaSections q) (gammaSections.toUnderlying q) η p hp o γs γt
  let κ := (gammaSections q).map (SegalGamma.unitHom (1 : ℕ)) ≫ gammaSections.toUnderlying q
  have hl' : l.edge = (εs.map κ).edge := hl.trans (congrArg (κ.app _) hγs)
  have hr' : r.edge = (εt.map κ).edge := hr.trans (congrArg (κ.app _) hγt)
  have hx := l.src_eq.symm.trans ((congrArg ((underlying q : SSet.{w}).δ 1) hl').trans (εs.map κ).src_eq)
  have hy := r.src_eq.symm.trans ((congrArg ((underlying q : SSet.{w}).δ 1) hr').trans (εt.map κ).src_eq)
  have hm := r.tgt_eq.symm.trans ((congrArg ((underlying q : SSet.{w}).δ 0) hr').trans (εt.map κ).tgt_eq)
  subst hx hy hm
  obtain rfl : l = εs.map κ := SSet.Edge.ext hl'
  obtain rfl : r = εt.map κ := SSet.Edge.ext hr'
  refine ⟨_, e, _, _, a, top.map κ, εs.map κ, εt.map κ, he, ?_, ?_,
    LocalizationExistence.isInvertibleEdge_app κ (isInvertibleEdge_gammaSections_zero hq εs),
    LocalizationExistence.isInvertibleEdge_app κ hεt, heq, ?_⟩
  · exact (congrArg Subtype.val (ha.trans
      (yonedaEquiv_homVertexEquiv_symm_map (gammaSections.toUnderlying q) _).symm)).trans
        (toUnderlying_value hH hcc hinv (K := op (loopIndex 1 (zeroIndex 0))) p)
  · refine Eq.trans (congrArg Subtype.val ?_)
      (toUnderlying_value hH hcc hinv (K := op (loopIndex 1 (zeroIndex 0)))
        (((F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex 1 (zeroIndex 0)))).app (op ⦋0⦌)
          (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p)))
    refine (congrArg ((gammaSections.toUnderlying q).app _) ?_).trans
      (yonedaEquiv_homVertexEquiv_symm_map (gammaSections.toUnderlying q) _).symm
    refine (yonedaEquiv_homVertexEquiv_symm_map _ u.1).symm.trans ?_
    exact congrArg (fun g => SSet.yonedaEquiv ((homVertexEquiv _ _).symm g))
      (congrArg Subtype.val (congrArg (fun t => (t.app (op (loopIndex 1 (zeroIndex 0)))).app
        (op ⦋0⦌) (closedCells.unitCell F (loopIndex 1 (zeroIndex 0)) p))
          (η.naturality (SegalGamma.unitHom (1 : ℕ)))).symm)
  · exact (Functor.map_comp _ _ _).symm.trans
      (congrArg (SSet.Truncated.mapHomotopyCategory ((truncation 2).map κ)).map hεs.symm)

end gammaDiagonal

end InfinityCat
