import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.Proofs.TerminalColimit
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.CompositeTails
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GraphGoodness
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.MappingBaseChangeGoodness
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SmallLocalPart

/-!
# Mapping objects over discrete left fibrations keep filtered colimits

Let `τ : T ⟶ A` and `n : N ⟶ T` be discrete left fibrations over a presentable `A`, small and
taking filtered colimits to colimits, and `Z` a left fibration over `A` doing so for some regular
cardinal.  Every point of `T` receives an arrow from one over a generator, and the arrows out of
that one, with the points of `N` over their ends, have a small local part.  So the mapping object
of `N` into the pullback of `Z` takes the colimits filtered beyond these parts to colimits.

See more: Lurie, *Higher topos theory*, Proposition 5.4.7.7.

## Main results

* `LanglandsSpectral.exists_filteredGenerators_of_isPresentable`
* `LanglandsSpectral.exists_keepsFilteredColimits_mappingFibration`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.ArrowRetraction SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {A T : SSet.{u}}

/-- A map out of a point is constant at its value. -/
theorem eq_const_of_point (f : (Δ[0] : SSet.{u}) ⟶ A) :
    f = SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) :=
  SSet.yonedaEquiv.injective (by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
    exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))

/-- The shape of pushouts is small. -/
theorem small_obj_pushoutInterval (d : SimplexCategoryᵒᵖ) :
    Small.{w} ((pushout intervalZero.{u} intervalZero.{u}).obj d) := by
  have : (pushout intervalZero.{u} intervalZero.{u}).Finite :=
    finite_of_isColimit (colimit.isColimit (span intervalZero.{u} intervalZero.{u})) <| by
      rintro (_ | _ | _) <;> dsimp <;> infer_instance
  obtain ⟨⟨d⟩⟩ := d
  exact Countable.toSmall _

/-- A presentable quasicategory has a small set of generators for every large regular cardinal. -/
theorem exists_filteredGenerators_of_isPresentable [Quasicategory A]
    (hA : InfinityCat.IsPresentable.{w} A) :
    ∃ κ₀ : Cardinal.{w}, κ₀.IsRegular ∧ ∀ κ : Cardinal.{w}, κ.IsRegular → κ₀ ≤ κ →
      ∃ P : Set (A _⦋0⦌), Small.{w} P ∧ (∀ a ∈ P, SSet.IsCardinalCompact.{w} κ a) ∧
        ∀ x : A _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ A),
          SSet.IsCardinalFiltered.{w} κ K ∧ InfinityCat.IsColimitCocone h x ∧
            ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ P := by
  obtain ⟨h₁, h₂, κg, G, hκg, hG, hGc, hgen⟩ := hA
  have hA' : SSet.IsPresentable.{w} A := ⟨inferInstance, h₁, h₂, κg, G, hκg, hG, hGc, fun a =>
    let ⟨K, hK, p, c, _, h⟩ := hgen a
    ⟨K, hK, p, c, h⟩⟩
  obtain ⟨κ₀, G₀, hκ₀, hG₀, hG₀c, hdet⟩ := IsPresentable.exists_detecting hA'
  refine ⟨κ₀, hκ₀, fun κ hκ hle => ?_⟩
  obtain ⟨P, hP, -, hPc, -, hPgen⟩ := exists_filteredGenerators hA'.2.1 hA'.2.2.1 hκ G₀
    (fun g hg => isCardinalCompact_of_le hle (hG₀c g hg)) hdet
  exact ⟨P, hP, hPc, hPgen⟩

/-- **Every point receives an arrow from one over a generator.** -/
theorem exists_arrow_of_generators [Quasicategory A] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    {τ : T ⟶ A} (hτ : leftFibrations τ) (hTg : KeepsFilteredColimits κ τ) {P : Set (A _⦋0⦌)}
    (hgen : ∀ x : A _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ A),
      SSet.IsCardinalFiltered.{w} κ K ∧ InfinityCat.IsColimitCocone h x ∧
        ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ P) (t : T _⦋0⦌) :
    ∃ (t₀ : T _⦋0⦌) (g : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ T),
      τ.app _ t₀ ∈ P ∧ ι₀ ≫ g = SSet.const t₀ ∧ ι₁ ≫ g = SSet.const t := by
  obtain ⟨K, _, h, hK, hh, hP⟩ := hgen (τ.app _ t)
  have : Quasicategory K := hK.1
  obtain ⟨k⟩ := hK.nonempty_vertex hκ.aleph0_le
  have hev := eventuallyTrivial_conePointsBase hτ
    (fun B _ s => hK.exists_homotopy_const hκ.aleph0_le B s) (hTg hK hh) t hh.1
  have hempty : ∀ m, IsEmpty ((∂Δ[0] : SSet.{u}).obj m) := fun m => ⟨fun z => by
    obtain ⟨z, hz⟩ := z
    rw [boundary_zero] at hz
    exact hz⟩
  let u₀ : (∂Δ[0] : SSet.{u}) ⟶ conePoints τ h t :=
    { app := fun m => ↾fun z => (hempty m).elim z
      naturality := fun m _ _ => ConcreteCategory.hom_ext _ _ fun z => (hempty m).elim z }
  obtain ⟨k', e, H, U, -, -, -, -, z, -, -⟩ := hev 0 k u₀ (SSet.const k) boundary.hom_ext₀
    (Category.comp_id _)
  let c := z.app _ (stdSimplex.obj₀Equiv.symm 0)
  let g : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ T :=
    conePointsEval (SSet.const c : Δ[0] ⟶ conePoints τ h t)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨(ι₀ ≫ g).app _ pt, g, ?_, ?_, ι₁_conePointsEval _⟩
  · have e₀ : (ι₀ ≫ g) ≫ τ = SSet.const ((conePointsBase τ h t).app _ c) ≫ ι₀ ≫ h := by
      rw [Category.assoc, conePointsEval_comp, const_comp, ι₀_comp_assoc]
    rw [← NatTrans.comp_app_apply, e₀, NatTrans.comp_app_apply, SSet.const_app_vertex]
    exact hP _
  · exact eq_const_of_point _

/-- **A cocone lifts to the arrows out of a point with an arrow to its first vertex.** -/
theorem exists_lift_outArrows [Quasicategory T] {F : SSet.{u}} {f₀ : F _⦋0⦌}
    (hf₀ : IsStronglyInitial f₀) {h : F ⊗ Δ[1] ⟶ T} {t : T _⦋0⦌} (hh : ι₁ ≫ h = SSet.const t)
    {t₀ : T _⦋0⦌} {g : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ T} (hg₀ : ι₀ ≫ g = SSet.const t₀)
    (hg₁ : ι₁ ≫ g = SSet.const (h.app _ (f₀, stdSimplex.obj₀Equiv.symm 0))) :
    ∃ (L : F ⊗ Δ[1] ⟶ (outArrows (SSet.const t₀ : Δ[0] ⟶ T)).left)
      (q : (outArrows (SSet.const t₀ : Δ[0] ⟶ T)).left _⦋0⦌),
      L ≫ (outArrows (SSet.const t₀ : Δ[0] ⟶ T)).hom = h ∧ ι₁ ≫ L = SSet.const q := by
  let O := outArrows (SSet.const t₀ : (Δ[0] : SSet.{u}) ⟶ T)
  have hO : leftFibrations O.hom := MarkedPair.leftFibrations_outArrows t₀
  let z : (Δ[0] : SSet.{u}) ⟶ F := SSet.yonedaEquiv.symm f₀
  let start : (Δ[0] : SSet.{u}) ⟶ O.left := pullback.lift (𝟙 _) (toArrows g)
    (by rw [Category.id_comp, comp_source, toHomotopy_toArrows, hg₀])
  have hs : start ≫ O.hom = ι₀ ≫ z ▷ Δ[1] ≫ h := by
    change start ≫ pullback.snd _ _ ≫ target T = _
    rw [pullback.lift_snd_assoc, comp_target, toHomotopy_toArrows, hg₁, ι₀_comp_assoc,
      show z = SSet.const f₀ from SSet.yonedaEquiv_symm_zero _, SSet.const_comp,
      NatTrans.comp_app_apply]
    exact congrArg (fun v => (SSet.const (h.app _ v) : (Δ[0] : SSet.{u}) ⟶ T))
      (Prod.ext rfl (SSet.const_app_vertex _ _).symm)
  obtain ⟨U, hU, -⟩ := hO.exists_homotopy_lift₀ (z ▷ Δ[1] ≫ h) start hs
  let q := (ι₁ ≫ U).app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 1))
  have hq : ι₁ ≫ U = SSet.const q := eq_const_of_point _
  let one : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have : Mono one := stdSimplex.isTerminalObj₀.mono_from _
  have hι : ∀ X : SSet.{u},
      lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫ X ◁ one = ι₁ := fun X => by
    rw [lift_whiskerLeft, comp_const]
    rfl
  have hend : lift (𝟙 F) (stdSimplex.isTerminalObj₀.from F) ≫ fst F Δ[0] = 𝟙 _ := lift_fst _ _
  have hcan : fst (Δ[0] : SSet.{u}) Δ[0] ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hcanF : fst F (Δ[0] : SSet.{u}) ≫ lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hone : F ◁ one ≫ h = SSet.const t := by
    rw [← Category.id_comp (F ◁ one ≫ h), ← hcanF, Category.assoc, reassoc_of% hι F, hh,
      comp_const]
  have hone' : (Δ[0] : SSet.{u}) ◁ one ≫ U = SSet.const q := by
    rw [← Category.id_comp ((Δ[0] : SSet.{u}) ◁ one ≫ U), ← hcan, Category.assoc,
      reassoc_of% hι (Δ[0] : SSet.{u}), hq, comp_const]
  have hqt : O.hom.app _ q = t := by
    have e := congrArg (fun m => m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      (show (ι₁ ≫ U) ≫ O.hom = SSet.const t by
        rw [Category.assoc, hU, ι₁_comp_assoc, hh, comp_const])
    simpa only [hq, SSet.const_comp, SSet.const_app_vertex] using e
  obtain ⟨L, hL, -, hLv⟩ := hO.exists_lift_pushoutProduct z one
    (leftAnodyne_pushoutObjObjι' _ hf₀.leftAnodyne) h U (SSet.const q) hU
    (by rw [SSet.const_comp, hqt, hone]) (by rw [comp_const, hone'])
  exact ⟨L, q, hL, by rw [← hι F, Category.assoc, hLv, comp_const]⟩

/-- **Mapping objects keep filtered colimits.**  Over discrete small left fibrations keeping
filtered colimits, the mapping object into a left fibration keeping some filtered colimits keeps
the colimits filtered for a larger regular cardinal. -/
theorem exists_keepsFilteredColimits_mappingFibration [Quasicategory A] [Quasicategory T]
    (hA : InfinityCat.IsPresentable.{w} A) (hAs : HasSmallSimplices.{w} A)
    (hcol : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K A) {τ : T ⟶ A}
    (hτ : leftFibrations τ) (hτd : IsDiscreteLeftFibration τ)
    (hTs : ∀ a : A _⦋0⦌, Small.{w} {t : T _⦋0⦌ // τ.app _ t = a})
    (hTg : KeepsFilteredColimits Cardinal.aleph0.{w} τ) {N : Over T}
    (hN : leftFibrations N.hom) (hNd : IsDiscreteLeftFibration (N.hom ≫ τ))
    (hNs : ∀ a : A _⦋0⦌, Small.{w} {z : N.left _⦋0⦌ // (N.hom ≫ τ).app _ z = a})
    (hNg : KeepsFilteredColimits Cardinal.aleph0.{w} (N.hom ≫ τ)) {Z : Over A}
    (hZ : leftFibrations Z.hom) {κ₀ : Cardinal.{w}} (hκ₀ : κ₀.IsRegular)
    (hZg : KeepsFilteredColimits κ₀ Z.hom) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧ ∀ κ', κ ≤ κ' → κ'.IsRegular →
      KeepsFilteredColimits κ' ((mappingFibration N ((Over.pullback τ).obj Z)).hom ≫ τ) := by
  obtain ⟨κg, hκg, hgen⟩ := exists_filteredGenerators_of_isPresentable hA
  obtain ⟨κ₁, hκ₁, hle₁, hle₀⟩ : ∃ κ₁ : Cardinal.{w}, κ₁.IsRegular ∧ κg ≤ κ₁ ∧ κ₀ ≤ κ₁ := by
    rcases le_total κg κ₀ with h | h
    · exact ⟨κ₀, hκ₀, h, le_rfl⟩
    · exact ⟨κg, hκg, le_rfl, h⟩
  obtain ⟨P, hP, hPc, hPgen⟩ := hgen κ₁ hκ₁ hle₁
  let ι := {t : T _⦋0⦌ // τ.app _ t ∈ P}
  have : Small.{w} ι := by
    have : ∀ a : P, Small.{w} {t : T _⦋0⦌ // τ.app _ t = a.1} := fun a => hTs a.1
    exact small_of_injective (β := Σ a : P, {t : T _⦋0⦌ // τ.app _ t = a.1})
      (f := fun t => ⟨⟨_, t.2⟩, t.1, rfl⟩) fun t t' h => Subtype.ext
        (congrArg (fun z : Σ a : P, {t : T _⦋0⦌ // τ.app _ t = a.1} => z.2.1) h)
  let O := fun t : ι => outArrows (SSet.const t.1 : (Δ[0] : SSet.{u}) ⟶ T)
  let N' := fun t : ι => (Over.pullback (O t).hom).obj N
  let p := fun t : ι => (N' t).hom ≫ (O t).hom ≫ τ
  let J := fun t : ι => pullback (InfinityCat.fullSubcomplex A P).ι (p t)
  have hsq : ∀ t : ι, IsPullback (N' t).hom (pullback.fst N.hom (O t).hom) (O t).hom N.hom :=
    fun t => (IsPullback.of_hasPullback _ _).flip
  have hpN : ∀ t : ι, pullback.fst N.hom (O t).hom ≫ N.hom ≫ τ = p t := fun t =>
    pullback.condition_assoc _
  have : ∀ (t : ι) (d : SimplexCategoryᵒᵖ), Small.{w} ((J t).obj d) := fun t =>
    small_obj_pullback_fullSubcomplex hAs hτd hNd P (fun a _ => hNs a) t.1 (hsq t) (hpN t)
  obtain ⟨κ₂, hκ₂, hcells⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w}
    fun t : ι => Σ n, (J t).nonDegenerate n
  obtain ⟨κ, hκ, hκ₁le, hκ₂le⟩ : ∃ κ : Cardinal.{w}, κ.IsRegular ∧ κ₁ ≤ κ ∧ κ₂ ≤ κ := by
    rcases le_total κ₁ κ₂ with h | h
    · exact ⟨κ₂, hκ₂, h, le_rfl⟩
    · exact ⟨κ₁, hκ₁, le_rfl, h⟩
  refine ⟨κ, hκ, fun κ' hκle hκ' {K} _ hK {h} {x} hh => ?_⟩
  have : Quasicategory K := hK.1
  let W := (Over.pullback τ).obj Z
  have hW : leftFibrations W.hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hZ
  refine isWeakEquivalence_start_comp_of_lifts hκ' hK
    (mappingFibration.leftFibrations_hom hW) hτ hh.1
    ((hTg.of_le hκ'.aleph0_le) hK hh) fun k h' t hh' ht => ?_
  -- the cocone lifts to the arrows out of a point over a generator
  let F := underVertex k
  have hφ := underVertex.leftFibrations_forget k
  have hF := isCardinalFiltered_of_contraction hφ (underVertex.collapse k)
    (underVertex.ι₀_collapse k) (underVertex.ι₁_collapse k) hκ' hK
  have : Quasicategory F := hF.1
  have : ∀ d, Small.{w} (F.obj d) := fun d => small_of_injective
    (β := K.obj (op ⦋d.unop.len + 1⦌)) (f := Subtype.val) Subtype.val_injective
  have hf₀ := underVertex.isStronglyInitial_idVertex k
  have hhτ : InfinityCat.IsColimitCocone (h' ≫ τ) x := by
    rw [hh']
    exact (InfinityCat.IsCofinal.isColimitCocone_precomp_iff ((Export.isCofinal_iff_o _).2
      (isCofinal_of_contraction hφ (underVertex.collapse k) (underVertex.ι₀_collapse k)
        (underVertex.ι₁_collapse k) hκ'.aleph0_le hK)) hh.1).2 hh
  obtain ⟨t₀, g, ht₀, hg₀, hg₁⟩ := exists_arrow_of_generators hκ₁ hτ
    (hTg.of_le hκ₁.aleph0_le) hPgen
    (h'.app _ (underVertex.idVertex k, stdSimplex.obj₀Equiv.symm 0))
  let i₀ : ι := ⟨t₀, ht₀⟩
  obtain ⟨L, q, hL, hq⟩ := exists_lift_outArrows hf₀ ht hg₀ hg₁
  have hOl : leftFibrations (O i₀).hom := MarkedPair.leftFibrations_outArrows t₀
  have := hOl.innerFibration
  have : Quasicategory (O i₀).left := quasicategory_of_innerFibration (O i₀).hom
  let π := (O i₀).hom ≫ τ
  have hπ : leftFibrations π := hOl.comp hτ
  have hN' : leftFibrations (N' i₀).hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hN
  have := hN'.innerFibration
  have : Quasicategory (N' i₀).left := quasicategory_of_innerFibration (N' i₀).hom
  have hLh : InfinityCat.IsColimitCocone (L ≫ π) (π.app _ q) := by
    have e : L ≫ π = h' ≫ τ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ τ) hL)
    have hx : π.app _ q = x := by
      have e₁ := congrArg (fun m => m.app (op ⦋0⦌) (underVertex.idVertex k))
        (show (ι₁ ≫ L) ≫ π = SSet.const x by rw [Category.assoc, e, hhτ.1])
      simpa only [hq, SSet.const_comp, SSet.const_app_vertex] using e₁
    rw [e, hx]
    exact hhτ
  have hLc : InfinityCat.IsColimitCocone L q := isColimitCocone_of_comp_leftFibration
    (isCoCartesianFibration_of_leftFibrations hπ)
    (fun e => CatTransfer.isCoCartesianEdge_of_leftFibrations hπ e) hf₀ hq hLh
  -- colimits in the arrows out of that point
  let v := (constPair (SSet.const t₀ : (Δ[0] : SSet.{u}) ⟶ T)).app _ (stdSimplex.obj₀Equiv.symm 0)
  have hinit : IsStronglyInitial v := by
    have : Quasicategory (arrowPairs (SSet.const t₀ : (Δ[0] : SSet.{u}) ⟶ T)) :=
      inferInstanceAs (Quasicategory (O i₀).left)
    refine isStronglyInitial_of_leftAnodyne ?_
    convert leftAnodyne_constPair (SSet.const t₀ : (Δ[0] : SSet.{u}) ⟶ T) using 1
    exact SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply]
      exact congrArg _ (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))
  have hloc : ∀ (b : (O i₀).left _⦋0⦌) (V : Over ((N' i₀).left ⊗ (O i₀).left)),
      leftFibrations V.hom → IsLocalAlong (diagramAt (𝟙 ((N' i₀).left ⊗ (O i₀).left))
        (pullback.snd (InfinityCat.fullSubcomplex A P).ι (p i₀)) b) V := fun b V hV =>
    isLocalAlong_of_generators hκ₁ (hN'.comp hπ) hPc (fun a => by
      obtain ⟨K', hK's, h₁, hK', hh₁, hv⟩ := hPgen a
      refine ⟨K', hK's, h₁, hK', hh₁, hv, ?_⟩
      have hg : KeepsFilteredColimits κ₁ (pullback.fst N.hom (O i₀).hom ≫ N.hom ≫ τ) :=
        keepsFilteredColimits_of_isPullback_outArrows hκ₁ hτ hN
          (hTg.of_le hκ₁.aleph0_le) (hNg.of_le hκ₁.aleph0_le) (hPc _ ht₀) (hsq i₀)
      rw [hpN i₀] at hg
      exact hg hK' hh₁)
      _ hV
  rw [← hL]
  refine isWeakEquivalence_start_mappingFibration_comp hOl hN hW L ?_
  have hW' : leftFibrations ((Over.pullback (O i₀).hom).obj W).hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hW
  refine isWeakEquivalence_start_mappingFibration_of_local (hcol _ small_obj_pushoutInterval)
    hπ hinit (hN'.comp hπ) hW' hκ'
    ((hcells i₀).of_le (hκ₂le.trans hκle)) hloc hF hf₀ (hcol F inferInstance)
    (fun l y hl => ?_) hLc
  refine (isWeakEquivalence_start_comp_iff (IsPullback.of_hasPullback _ (O i₀).hom) _).2 ?_
  refine (isWeakEquivalence_start_comp_iff (IsPullback.of_hasPullback Z.hom τ) _).2 ?_
  have hl' : InfinityCat.IsColimitCocone (((l ≫ (N' i₀).hom) ≫ (O i₀).hom) ≫ τ)
      (((N' i₀).hom ≫ π).app _ y) := by
    simpa only [π, Category.assoc] using hl
  exact KeepsFilteredColimits.of_le hZg (hle₀.trans (hκ₁le.trans hκle)) (K := F) hF hl'

end LanglandsSpectral

end
