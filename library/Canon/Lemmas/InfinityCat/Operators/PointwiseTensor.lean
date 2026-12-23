import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.Operators.Diagrams

/-!
# The tensor product of functors is computed pointwise

For maps `p` and `q` from `K` to the underlying infinity-category of a symmetric monoidal
infinity-category `C` with tensor product `T`, the map `(p, q) ≫ T` is the tensor product of `p`
and `q` in the pointwise structure on functors out of `K`.

## Main results

* `InfinityCat.Operators.exists_arrow_of_associated`: an associated functor gives universal
  arrows of the pointwise structure.
* `InfinityCat.Operators.nonempty_diagramColour_tensor_iso`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)

namespace Operators

/-- An edge of a product with invertible projections is invertible. -/
theorem isInvertibleEdge_of_fst_snd {X Y : SSet.{u}} {x y : (X ⊗ Y : SSet.{u}) _⦋0⦌}
    (e : Edge x y) (h₁ : IsInvertibleEdge (e.map (fst X Y)))
    (h₂ : IsInvertibleEdge (e.map (snd X Y))) : IsInvertibleEdge e := by
  obtain ⟨g₁, l₁, ⟨a₁⟩, ⟨b₁⟩⟩ := h₁
  obtain ⟨g₂, l₂, ⟨a₂⟩, ⟨b₂⟩⟩ := h₂
  refine ⟨Edge.mk (g₁.edge, g₂.edge) (Prod.ext g₁.src_eq g₂.src_eq)
      (Prod.ext g₁.tgt_eq g₂.tgt_eq),
    Edge.mk (l₁.edge, l₂.edge) (Prod.ext l₁.src_eq l₂.src_eq) (Prod.ext l₁.tgt_eq l₂.tgt_eq),
    ⟨Edge.CompStruct.mk (a₁.simplex, a₂.simplex) (Prod.ext a₁.d₂ a₂.d₂) (Prod.ext a₁.d₀ a₂.d₀)
      (Prod.ext a₁.d₁ a₂.d₁)⟩,
    ⟨Edge.CompStruct.mk (b₁.simplex, b₂.simplex) (Prod.ext b₁.d₂ b₂.d₂) (Prod.ext b₁.d₀ b₂.d₀)
      (Prod.ext b₁.d₁ b₂.d₁)⟩⟩

/-- Pairs of naturally equivalent maps are naturally equivalent. -/
theorem areNaturallyEquivalent_lift {K X Y : SSet.{u}} {f f' : K ⟶ X} {g g' : K ⟶ Y}
    (hf : AreNaturallyEquivalent f f') (hg : AreNaturallyEquivalent g g') :
    AreNaturallyEquivalent (lift f g) (lift f' g') := by
  obtain ⟨a, a₀, a₁, ha⟩ := hf
  obtain ⟨b, b₀, b₁, hb⟩ := hg
  exact ⟨lift a b, by rw [comp_lift, a₀, b₀], by rw [comp_lift, a₁, b₁],
    fun k => isInvertibleEdge_of_fst_snd _ (ha k) (hb k)⟩

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}} {n : ℕ}

/-- Every object over `{*, 1, …, n}` of the pointwise structure is a map to the fibre. -/
theorem exists_diagram_eq (a : ((truncation 2).obj (pointwise C K).total).HomotopyCategory)
    (ha : (homotopyIndex (pointwise C K).proj).obj a = FinPtd.of n) :
    ∃ s : K ⟶ (fibre C.proj (NFin.pt n) : SSet.{u}),
      Truncated.HomotopyCategory.mk (diagram s) = a := by
  obtain ⟨v, rfl⟩ : ∃ v : (pointwise C K).total _⦋0⦌,
      Truncated.HomotopyCategory.mk (V := (truncation 2).obj (pointwise C K).total) v = a :=
    Truncated.HomotopyCategory.mk_surjective a
  have hv := (vertex_mem_fibre_iff _ _ _).1 ((mem_fibre_iff (pointwise C K) v).2 ha)
  obtain ⟨g, hg⟩ := exists_diagramMap (C := C) (K := K) (n := n) (SSet.yonedaEquiv.symm v) (by
    rw [yonedaEquiv_symm_comp, hv]
    exact SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (const_app_vertex (X := Δ[0]) _ (stdSimplex.objEquiv.symm (𝟙 _))).symm))
  refine ⟨lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ g,
    congrArg Truncated.HomotopyCategory.mk ?_⟩
  rw [diagram, show fst K Δ[0] ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ g = g by
    rw [← Category.assoc, show fst K Δ[0] ≫ lift (𝟙 K)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp)
          (stdSimplex.isTerminalObj₀.hom_ext _ _), Category.id_comp], hg, Equiv.apply_symm_apply]

/-- An associated functor gives universal arrows out of the maps to a fibre. -/
theorem exists_arrow_of_associated {f : Edge (NFin.pt.{u} n) (NFin.pt 1)}
    {G : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ (underlying C.proj : SSet.{u})}
    (hG : IsAssociatedFunctor C.proj f G) (s : K ⟶ (fibre C.proj (NFin.pt n) : SSet.{u}))
    (hs : (homotopyIndex (pointwise C K).proj).obj (Truncated.HomotopyCategory.mk (diagram s)) =
      FinPtd.of n) :
    ∃ π : Truncated.HomotopyCategory.mk (diagram s) ⟶ (diagramColour (s ≫ G)).1,
      IsUniversalArrow (homotopyIndex (pointwise C K).proj) π ∧
        selection π = eqToHom hs ≫
          (show FinPtd.of.{u} n ⟶ FinPtd.of 1 from nerve.homEquiv f) := by
  obtain ⟨h, ⟨hp, hco⟩, h₀, h₁⟩ := hG
  let e : Δ[1] ⟶ (pointwise C K).total :=
    pullback.lift (curry ((s ▷ Δ[1]) ≫ h)) (SSet.yonedaEquiv.symm f.edge) (by
      rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
        whiskerLeft_snd, Category.assoc, hp, whiskerRight_snd_assoc])
  have he_fst : e ≫ pointwiseFun C K = curry ((s ▷ Δ[1]) ≫ h) := pullback.lift_fst _ _ _
  have he_snd : e ≫ (pointwise C K).proj = SSet.yonedaEquiv.symm f.edge := pullback.lift_snd _ _ _
  have δsnd : ∀ (i : Fin 2) (j : NFin.{u} _⦋0⦌), NFin.{u}.δ i f.edge = j →
      stdSimplex.δ i ≫ SSet.yonedaEquiv.symm f.edge = SSet.const j := by
    intro i j hj
    refine SSet.yonedaEquiv.injective ((stdSimplex.yonedaEquiv_δ_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply, hj]
    exact (const_app_vertex (X := Δ[0]) _ (stdSimplex.objEquiv.symm (𝟙 _))).symm
  have hsrc : stdSimplex.δ 1 ≫ e = diagramMap (fst K Δ[0] ≫ s) := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he_fst).trans ?_)
      refine Eq.trans ?_ (diagramMap_fst _).symm
      rw [← MonoidalClosed.curry_natural_left, SSet.KanHomotopy.whiskerLeft_δ_one,
        Category.assoc, ι₀_comp_assoc, h₀, Category.assoc]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he_snd).trans ?_)
      exact (δsnd 1 _ f.src_eq).trans (diagramMap_proj _).symm
  have htgt : stdSimplex.δ 0 ≫ e = diagramMap (fst K Δ[0] ≫ s ≫ G) := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he_fst).trans ?_)
      refine Eq.trans ?_ (diagramMap_fst _).symm
      rw [← MonoidalClosed.curry_natural_left, SSet.KanHomotopy.whiskerLeft_δ_zero,
        Category.assoc, ι₁_comp_assoc, h₁]
      simp only [Category.assoc]
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he_snd).trans ?_)
      exact (δsnd 0 _ f.tgt_eq).trans (diagramMap_proj _).symm
  let E : Edge (diagram s) (diagram (s ≫ G)) := Edge.mk (SSet.yonedaEquiv e)
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv hsrc))
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv htgt))
  have hE : IsCoCartesianEdge (pointwise C K).proj E.edge := by
    refine isCoCartesianEdge_pointwise C K _ fun z => ?_
    refine cast (congrArg (IsCoCartesianEdge C.proj) ?_) (hco (s.app _ z))
    rw [← HoCat.component_whiskerRight]
    refine Eq.trans ?_ (congrArg (fun w => ((ihom.ev K).app C.total).app _ (K.σ 0 z, w))
      ((congrArg SSet.yonedaEquiv he_fst).symm.trans (SSet.yonedaEquiv_comp e _)))
    rw [← ev_app_component, ← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  refine ⟨edgeClass _ E, isUniversalArrow_edgeClass _ hE, ?_⟩
  refine (congrArg (· ≫ eqToHom (diagramColour (s ≫ G)).2)
    ((homotopyIndex_map_edgeClass _ E).trans (homEquiv_eq_of_edge _ f ?_))).trans ?_
  · exact (SSet.yonedaEquiv_comp e (pointwise C K).proj).symm.trans
      ((congrArg SSet.yonedaEquiv he_snd).trans (Equiv.apply_symm_apply _ _))
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))))

/-- The tensor product of the pointwise structure is computed by a tensor product of `C`. -/
theorem nonempty_diagramColour_tensor_iso
    {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})} (hT : C.IsTensorProduct T)
    (p q : K ⟶ (underlying C.proj : SSet.{u})) :
    Nonempty (tensorColour (isOperatorCategory_homotopyIndex (pointwise C K)) (diagramColour p)
      (diagramColour q) ≅ diagramColour (lift p q ≫ T)) := by
  obtain ⟨F, G, hF, hG, hFT⟩ := hT
  let hP := isOperatorCategory_homotopyIndex (pointwise C K)
  obtain ⟨ha, hπ⟩ := pairObj_spec hP (diagramColour p) (diagramColour q)
  obtain ⟨s, hs⟩ := exists_diagram_eq _ ha
  have hs' := (congrArg (homotopyIndex (pointwise C K).proj).obj hs).trans ha
  obtain ⟨π₀, hu₀, hsel₀⟩ := exists_arrow_of_associated (hG 0) s hs'
  obtain ⟨π₁, hu₁, hsel₁⟩ := exists_arrow_of_associated (hG 1) s hs'
  obtain ⟨μ', hu, hsel⟩ := exists_arrow_of_associated hF s hs'
  have hsel' : ∀ {x : Colour (homotopyIndex (pointwise C K).proj)}
      (π : Truncated.HomotopyCategory.mk (diagram s) ⟶ x.1) (φ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1),
      selection π = eqToHom hs' ≫ φ → selection (eqToHom hs.symm ≫ π) = eqToHom ha ≫ φ := by
    intro x π φ h
    rw [selection_comp, h, eqToHom_map, eqToHom_trans_assoc]
  have huni : ∀ {x : Colour (homotopyIndex (pointwise C K).proj)}
      {π : Truncated.HomotopyCategory.mk (diagram s) ⟶ x.1},
      IsUniversalArrow (homotopyIndex (pointwise C K).proj) π →
      IsUniversalArrow (homotopyIndex (pointwise C K).proj) (eqToHom hs.symm ≫ π) :=
    fun h => (isUniversalArrow_of_isIso _).comp h
  have i₀ : diagramColour p ≅ diagramColour (s ≫ G 0) :=
    descIso (hπ.isUniversalArrow 0) (huni hu₀) ((selection_proj (x := ![_, _]) hπ ha 0).trans
      ((hsel' π₀ _ hsel₀).trans (congrArg (_ ≫ ·)
        (nerve.homEquiv_edgeMk (FinPtd.rho.{u} 2 0)))).symm)
  have i₁ : diagramColour q ≅ diagramColour (s ≫ G 1) :=
    descIso (hπ.isUniversalArrow 1) (huni hu₁) ((selection_proj (x := ![_, _]) hπ ha 1).trans
      ((hsel' π₁ _ hsel₁).trans (congrArg (_ ≫ ·)
        (nerve.homEquiv_edgeMk (FinPtd.rho.{u} 2 1)))).symm)
  have i : tensorColour hP (diagramColour p) (diagramColour q) ≅ diagramColour (s ≫ F) :=
    descIso (isUniversalArrow_mul hP _ _) (huni hu) ((selection_liftOp hP _ _).trans
      ((hsel' μ' _ hsel).trans (congrArg (_ ≫ ·)
        (nerve.homEquiv_edgeMk (FinPtd.fold.{u} 2)))).symm)
  have hmove : AreNaturallyEquivalent (s ≫ F) (lift p q ≫ T) := by
    have h₁ := hFT.comp_left s
    rw [← Category.assoc, comp_lift] at h₁
    exact h₁.trans ((areNaturallyEquivalent_lift (nonempty_diagramColour_iso_iff.1 ⟨i₀.symm⟩)
      (nonempty_diagramColour_iso_iff.1 ⟨i₁.symm⟩)).comp_right T)
  exact ⟨i ≪≫ (nonempty_diagramColour_iso_iff.2 hmove).some⟩

end Operators

end InfinityCat
