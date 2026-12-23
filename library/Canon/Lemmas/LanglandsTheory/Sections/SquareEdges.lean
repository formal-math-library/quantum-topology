import Canon.Lemmas.LanglandsTheory.Sections.SideCounits
import Canon.Lemmas.LanglandsTheory.Sections.SquareValues

/-!
# CoCartesian sources of squares of counits

In a square from a pulled-back edge to a coCartesian one, with sides of constant level that are
counits of pullback of sections over their tuples, the pulled-back edge is coCartesian along the
step to an output, if sections descend at the output and at one input, pullback is an equivalence
at the other inputs and has a right adjoint on colours with invertible projection maps.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.UnderFamily.isCoCartesianEdge_advancePoints_of_square`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Sections.UnderFamily

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' K : SSet.{w}}
  [Quasicategory B] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} [IsIso (lift ω' β')]
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {ρ₀ : Operation π}

variable (P : UnderFamily ω β a ρ₀) (hq : IsCoCartesianFamily p) (g : W ⟶ W')
  (hgω : g ≫ ω' = ω) (hgβ : g ≫ β' = β)

include hq in
/-- **The pulled-back side of a square of counits is coCartesian at an output.** -/
theorem isCoCartesianEdge_advancePoints_of_square
    {Γ : Colours (isOperatorCategory_sectionsIndex hq a) ⥤
      Colours (isOperatorCategory_sectionsIndex hq (𝟙 B))}
    (adj : colourFunctor (isOperatorCategory_sectionsIndex hq (𝟙 B))
      (isOperatorCategory_sectionsIndex hq a)
      (sectionsOperatorMap hq a (Category.comp_id a)) ⊣ Γ)
    (hproj : ∀ Z A, IsIso (adj.projectionMap Z A))
    {c : ComposableArrows O 1} (r : Fin (π.obj (c.obj 1)).card)
    {n : ℕ} (hn : (inputPart c r).leaves.card = n + 1) (i₀ : Fin (n + 1))
    {sA : partPoints ω (idChain c) ⟶ E} (hsA : IsCorrespondenceSection ω β p (idChain c) sA)
    {sB : partPoints ω (preChain c) ⟶ E} (hsB : IsCorrespondenceSection ω β p (preChain c) sB)
    {sε : partPoints ω' ((idChain c).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) ⟶ E}
    (hsε : IsCorrespondenceSection ω' β' p _ sε)
    (hA : partPoints.restrict ω (idChain c) (SimplexCategory.δ (2 : Fin 3)).toOrderHom ≫ sA =
      partPoints.map g hgω _ ≫ sε)
    (hd : (⟨_, _, hsA.restrict ω β p (SimplexCategory.δ (1 : Fin 3)).toOrderHom⟩ :
        (correspondenceFamily ω β p).obj (op ⦋1⦌)) =
      ⟨_, _, hsB.restrict ω β p (SimplexCategory.δ (1 : Fin 3)).toOrderHom⟩)
    (hB : ∀ e, IsCoCartesianEdge p
      ((partPoints.restrict ω (preChain c) (SimplexCategory.δ (0 : Fin 3)).toOrderHom ≫ sB).app
        (op ⦋1⦌) e))
    (uA : ρ₀ ⟶ (SubOperation.toOperation (idChain c)).obj ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩)
    (uB : ρ₀ ⟶ (SubOperation.toOperation (preChain c)).obj ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩)
    (hpre : HEq uA.pre uB.pre) (hpost : HEq uA.post uB.post)
    -- the counit at the source
    {s₀ : partPoints ω (constantChain (ComposableArrows.mk₀ (c.obj 0)) 1) ⟶ E}
    (hs₀ : IsCorrespondenceSection ω β p _ s₀)
    {t₀ : partPoints ω' (constantChain (ComposableArrows.mk₀ (c.obj 0)) 0) ⟶ E}
    (ht₀ : IsCorrespondenceSection ω' β' p _ t₀)
    (hside₀ : (⟨_, _, hsB.restrict ω β p (SimplexCategory.δ (2 : Fin 3)).toOrderHom⟩ :
        (correspondenceFamily ω β p).obj (op ⦋1⦌)) = ⟨_, s₀, hs₀⟩)
    (hvertex₀ : (⟨_, _, hsε.restrict ω' β' p (SimplexCategory.δ (1 : Fin 2)).toOrderHom⟩ :
        (correspondenceFamily ω' β' p).obj (op ⦋0⦌)) = ⟨_, t₀, ht₀⟩)
    (hm₀ : (mapHomotopyCategory ((truncation 2).map (pullbackSections p _ g hgω hgβ))).obj
        ((LanglandsSpectral.valueFunctor ht₀).obj (mkTriple 0 0 0)) =
      (LanglandsSpectral.valueFunctor hs₀).obj (mkTriple 0 0 0))
    (hf₀ : have := quasicategory_tensor_NFin B; have := hq.1.1;
      ∀ v, Function.Bijective fun t : v ⟶ (LanglandsSpectral.valueFunctor ht₀).obj (mkTriple 0 0 0) =>
      (mapHomotopyCategory ((truncation 2).map (pullbackSections p _ g hgω hgβ))).map t ≫
        eqToHom hm₀ ≫ stepClass hs₀)
    -- the counit at the target
    {s₁ : partPoints ω (constantChain (ComposableArrows.mk₀ (c.obj 1)) 1) ⟶ E}
    (hs₁ : IsCorrespondenceSection ω β p _ s₁)
    {t₁ : partPoints ω' (constantChain (ComposableArrows.mk₀ (c.obj 1)) 0) ⟶ E}
    (ht₁ : IsCorrespondenceSection ω' β' p _ t₁)
    (hside₁ : (⟨_, _, hsA.restrict ω β p (SimplexCategory.δ (0 : Fin 3)).toOrderHom⟩ :
        (correspondenceFamily ω β p).obj (op ⦋1⦌)) = ⟨_, s₁, hs₁⟩)
    (hvertex₁ : (⟨_, _, hsε.restrict ω' β' p (SimplexCategory.δ (0 : Fin 2)).toOrderHom⟩ :
        (correspondenceFamily ω' β' p).obj (op ⦋0⦌)) = ⟨_, t₁, ht₁⟩)
    (hm₁ : (mapHomotopyCategory ((truncation 2).map (pullbackSections p _ g hgω hgβ))).obj
        ((LanglandsSpectral.valueFunctor ht₁).obj (mkTriple 0 0 0)) =
      (LanglandsSpectral.valueFunctor hs₁).obj (mkTriple 0 0 0))
    (hf₁ : have := quasicategory_tensor_NFin B; have := hq.1.1;
      ∀ v, Function.Bijective fun t : v ⟶ (LanglandsSpectral.valueFunctor ht₁).obj (mkTriple 0 0 0) =>
      (mapHomotopyCategory ((truncation 2).map (pullbackSections p _ g hgω hgβ))).map t ≫
        eqToHom hm₁ ≫ stepClass hs₁)
    -- descent
    {b₀ : Fin (π.obj ((ComposableArrows.mk₀ (c.obj 0)).obj 0)).card}
    (hb₀ : (inputPart c r).leaves.orderEmbOfFin hn i₀ = b₀)
    (hdin : ∀ u : ρ₀ ⟶ positionOperation (ComposableArrows.mk₀ (c.obj 0)) b₀,
      MarkedPair.Descends p (positionBase ω β (ComposableArrows.mk₀ (c.obj 0)) b₀)
        (positionLift (P.pointsAt u) (P.pointsAt_toOperation u)))
    {r₁ : Fin (π.obj ((ComposableArrows.mk₀ (c.obj 1)).obj 0)).card} (hr₁ : r = r₁)
    (hdout : ∀ u : ρ₀ ⟶ positionOperation (ComposableArrows.mk₀ (c.obj 1)) r₁,
      MarkedPair.Descends p (positionBase ω β (ComposableArrows.mk₀ (c.obj 1)) r₁)
        (positionLift (P.pointsAt u) (P.pointsAt_toOperation u)))
    (hiso : ∀ i, i ≠ i₀ → MarkedPair.Descends p
      (positionBase ω' β' (ComposableArrows.mk₀ (c.obj 0)) ((inputPart c r).leaves.orderEmbOfFin hn i))
      (mapPosition (ComposableArrows.mk₀ (c.obj 0)) g hgω
        ((inputPart c r).leaves.orderEmbOfFin hn i)))
    (v : (partSpace ω' (inputPart ((idChain c).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) r)) _⦋0⦌) :
    IsCoCartesianEdge p (sε.app _ ((advancePoints ω' ((idChain c).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) r).app _
      ((partSpace ω' (inputPart ((idChain c).whiskerLeft
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) r)).σ 0 v,
        SSet.yonedaEquiv (𝟙 Δ[1])))) := by
  have := quasicategory_tensor_NFin B
  have := hq.1.1
  let cε := (idChain c).whiskerLeft (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor
  let ε1 : SubOperation π cε := inputPart cε r
  let F := pairFamily ω' β' ((SubOperation.toOperation cε).obj ε1)
  have hbase : F.values hsε (𝟙 _) = baseValues hsε (Under.forget ε1) := pairFamily_values hsε _
  let f : ε1 ⟶ (⟨1, 1, 1, le_rfl, le_rfl, r⟩ : SubOperation π cε) :=
    ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self r⟩
  have hsq := P.isUniversalArrow_baseValues_of_square hq g hgω hgβ adj hproj r hn i₀ hsA hsB hsε
    hA hd hB uA uB hpre hpost ?_ ?_ f
  · -- the universal arrow reads the edge
    rw [← hbase] at hsq
    let f' : outputPart cε r ⟶ (⟨1, 1, 1, le_rfl, le_rfl, r⟩ : SubOperation π cε) :=
      ⟨Fin.zero_le _, le_rfl, le_rfl, positionMap_map_self r⟩
    have : IsIso (F.valueStep hsε (𝟙 _) (advanceHom cε r) f f') :=
      F.isIso_valueStep hsε _ hq _ _ f' rfl (isIso_toFinPtd_map f' fun b' hb' => by
        rw [SubOperation.mem_leaves] at hb' ⊢
        exact hb')
    have e := (IsIso.eq_comp_inv _).2 (F.valueHom_comp_valueStep hsε (𝟙 _) (advanceHom cε r) f f')
    refine F.isCoCartesianEdge_advancePoints_of_isUniversalArrow hq hsε r (𝟙 _)
      (e ▸ hsq.comp (isUniversalArrow_of_isIso _)) v (β'.app _ ((pullback.snd _ ω').app _ v)) ?_
    refine (mono_iff_injective ((lift ω' β').app (op ⦋0⦌))).1 inferInstance ?_
    have hc : ω'.app _ ((pullback.snd _ ω').app _ v) =
        nerveEquiv.symm ((SubOperation.toOperation cε).obj ε1) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := (SSet.const
        (nerveEquiv.symm ((SubOperation.toOperation cε).obj ε1)) : Δ[0] ⟶ _)) (g := ω'))
        (op ⦋0⦌)) v).symm.trans (congrArg nerveEquiv.symm rfl)
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ hc.symm
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app F.path_toOperation (op ⦋0⦌)) _).trans ?_
      exact ComposableArrows.ext₀ rfl
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app F.path_base (op ⦋0⦌)) _
  · -- the counit at the source
    intro i q₁ q₀ q k₀' k' φ hφ
    let b := (inputPart c r).leaves.orderEmbOfFin hn i
    let k₀ : (⟨0, 0, 1, le_rfl, Fin.zero_le _, b⟩ : SubOperation π ((preChain c).whiskerLeft
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor)) ⟶
        ⟨0, 0, 0, le_rfl, le_rfl, b⟩ :=
      ⟨le_rfl, le_rfl, Fin.zero_le _, positionMap_map_self (σ := c) (l := 0) b⟩
    let k : (⟨0, 0, 1, le_rfl, Fin.zero_le _, b⟩ : SubOperation π ((preChain c).whiskerLeft
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor)) ⟶
        ⟨1, 1, 1, le_rfl, le_rfl, b⟩ :=
      ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self (σ := c) (l := 0) b⟩
    refine ⟨fun hi => P.isIso_of_side g hgω hgβ hsB hs₀ _ hside₀ uB rfl rfl q₁ q₀ q k₀ k φ hφ hm₀
      hf₀ (hiso i hi), ?_⟩
    rintro rfl kk z hz h
    subst hb₀
    obtain ⟨u', hu'⟩ := F.exists_obj_eq_reading_of_vertex hsε ht₀
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom hvertex₀ (𝟙 _) (b := b) rfl kk
    exact P.isCounitAt_of_side g hgω hgβ hsB hs₀ _ hside₀ uB rfl rfl q₁ q₀ q k₀ k φ hφ hm₀ hq hf₀
      hdin u' z ((hz.trans (congrArg (fun G => G.obj (Under.mk kk)) hbase).symm).trans hu') h
  · -- the counit at the target
    intro q₁ q₀ q f₀ f₁ φ hφ kk z hz h
    subst hr₁
    obtain ⟨u', hu'⟩ := F.exists_obj_eq_reading_of_vertex hsε ht₁
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom hvertex₁ (𝟙 _) (b := r) rfl kk
    let t : (⟨0, 1, 2, Fin.zero_le _, by decide, r⟩ : SubOperation π (idChain c)) ⟶
        ⟨1, 1, 2, le_rfl, by decide, r⟩ :=
      ⟨Fin.zero_le _, le_rfl, le_rfl, positionMap_map_self r⟩
    have h12 : positionMap π ((idChain c).map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) r = some r :=
      positionMap_map_self (σ := c) (l := 1) r
    let k₀ : (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π ((idChain c).whiskerLeft
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor)) ⟶
        ⟨0, 0, 0, le_rfl, le_rfl, r⟩ :=
      ⟨le_rfl, le_rfl, Fin.zero_le _, h12⟩
    let k : (⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩ : SubOperation π ((idChain c).whiskerLeft
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor)) ⟶
        ⟨1, 1, 1, le_rfl, le_rfl, r⟩ :=
      ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self r⟩
    have : IsIso (P.valueStep hsA uA q₁ (q₁ ≫ t) t) :=
      P.isIso_valueStep hsA uA hq _ _ t rfl (isIso_toFinPtd_map t fun b' hb' => by
        rw [SubOperation.mem_leaves] at hb' ⊢
        exact hb')
    let R₀ := SubOperation.restrict (π := π) (idChain c) (SimplexCategory.δ (0 : Fin 3)).toOrderHom
    have hφ' : P.valueStep hsA uA (q₁ ≫ t) q₀ (R₀.map k₀) ≫ φ =
        P.valueStep hsA uA (q₁ ≫ t) q (R₀.map k) := by
      rw [← cancel_epi (P.valueStep hsA uA q₁ (q₁ ≫ t) t), ← Category.assoc,
        P.valueStep_comp_valueStep hsA uA q₁ (q₁ ≫ t) q₀ t (R₀.map k₀) f₀,
        P.valueStep_comp_valueStep hsA uA q₁ (q₁ ≫ t) q t (R₀.map k) f₁]
      exact hφ
    exact P.isCounitAt_of_side g hgω hgβ hsA hs₁ _ hside₁ uA rfl rfl (q₁ ≫ t) q₀ q k₀ k φ hφ' hm₁
      hq hf₁ hdout u' z ((hz.trans (congrArg (fun G => G.obj (Under.mk kk)) hbase).symm).trans hu') h

end LanglandsTheory.Sections.UnderFamily

end
