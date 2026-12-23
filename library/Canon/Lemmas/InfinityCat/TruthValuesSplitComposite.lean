import Canon.Lemmas.InfinityCat.TruthValuesChains
import Canon.Lemmas.InfinityCat.TruthValuesFibreColimit
import Canon.Lemmas.InfinityCat.TruthValuesRestriction
import Canon.Lemmas.InfinityCat.TruthValuesSplitComponents

/-!
# Composite algebras in a split pullback of the truth values

In a pullback of the truth values along a functor split into `k` copies of the cut functor, an
algebra is composite exactly when all its components are: colimits in the fibres are computed
member by member.

## Main results

* `InfinityCat.PropFam.Split.exists_eq_splitAlg`
* `InfinityCat.PropFam.Split.isComposite_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.PropFam.Split

variable {n k : ℕ} {Φ : (DeltaN.{u} n)ᵒᵖ ⥤ FinPtd.{u}} (S : Split Φ (DeltaN.cut.{u} n) k)
  {C C₁ : SSet.{u}} {t : C ⟶ nerve PropFam.{u}} {p : C ⟶ NDelta.{u} n}
  (sq : IsPullback t p proj.{u} (baseMap Φ))
  {t₁ : C₁ ⟶ nerve PropFam.{u}} {p₁ : C₁ ⟶ NDelta.{u} n}
  (sq₁ : IsPullback t₁ p₁ proj.{u} (NDelta.cut.{u} n))

/-- The map of the component `β` between fibres. -/
noncomputable def componentFibre (b : (DeltaN.{u} n)ᵒᵖ) (β : Fin k) :
    (fibre p (nerveVertex b) : SSet.{u}) ⟶ fibre p₁ (nerveVertex b) :=
  Subcomplex.lift ((fibre p (nerveVertex b)).ι ≫ S.component sq sq₁ β)
    (range_le_fibre p₁ _ _ ((Category.assoc _ _ _).trans
      ((congrArg ((fibre p (nerveVertex b)).ι ≫ ·) (S.component_comp sq sq₁ β)).trans
        (fibre_ι_comp p (nerveVertex b)))))

/-- The members of a component of a vertex of a fibre are the members of the component. -/
theorem fibreMem_componentFibre (b : (DeltaN.{u} n)ᵒᵖ) (β : Fin k)
    (z : (fibre p (nerveVertex b) : SSet.{u}) _⦋0⦌) :
    fibreMem (Φ := DeltaN.cut n) sq₁ b ((S.componentFibre sq sq₁ b β).app _ z) =
      S.restr (fibreMem sq b z) β := by
  obtain ⟨q, rfl⟩ := exists_eq_fibreVertex sq b z
  have h : (S.componentFibre sq sq₁ b β).app _ (fibreVertex sq b q) =
      fibreVertex (Φ := DeltaN.cut n) sq₁ b (S.restr q β) :=
    Subtype.ext (S.component_app_pullVertex sq sq₁ β b q)
  rw [h]
  exact (fibreMem_fibreVertex (Φ := DeltaN.cut n) sq₁ b _).trans
    (congrArg (fun q => S.restr q β) (fibreMem_fibreVertex sq b q)).symm

section Alg

variable {I : Fin n → SimplexCategory}
  (P : Fin k → (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop)
  (hmono : ∀ β ξ ξ', DeltaN.BoxLE ξ ξ' → P β ξ → P β ξ')

/-- The functor to the pairs given by a family of monotone predicates on boxes. -/
def boxPair : (Over (DeltaN.of.{u} I))ᵒᵖ ⥤ Pair Φ :=
  Pair.lift (Over.forget (DeltaN.of.{u} I)).op (fun x => S.join fun β => boxFam I (P β) x)
    fun f => (S.forall_imp_join_iff _ _ _).2 fun β c c' h => boxFam_mono (hmono β) f c c' h

/-- The map of a family of monotone predicates on boxes. -/
noncomputable def splitAlg : NDelta.over.{u} I ⟶ C :=
  nerveMap (S.boxPair P hmono) ≫ pairMap sq

/-- The map of a family of predicates lies over the projection. -/
theorem splitAlg_comp : S.splitAlg sq P hmono ≫ p = NDelta.overProj I :=
  (Category.assoc _ _ _).trans (congrArg (nerveMap (S.boxPair P hmono) ≫ ·) (pairMap_comp_snd sq))

/-- The components of the map of a family of predicates are the algebras of the predicates. -/
theorem splitAlg_comp_component (β : Fin k) :
    S.splitAlg sq P hmono ≫ S.component sq sq₁ β = boxAlg sq₁ I (P β) (hmono β) := by
  let G := (Over.forget (DeltaN.of.{u} I)).op
  let fam := fun x => S.join (b := G.obj x) fun β => boxFam I (P β) x
  have hfam : ∀ {j j' : (Over (DeltaN.of.{u} I))ᵒᵖ} (f : j ⟶ j') (a a'),
      Φ.map (G.map f) a = some a' → fam j a → fam j' a' := fun f =>
    (S.forall_imp_join_iff _ _ _).2 fun β c c' h => boxFam_mono (hmono β) f c c' h
  refine ((congrArg (· ≫ S.component sq sq₁ β) (nerveMap_lift_comp_pairMap sq G fam hfam)).trans
    (S.pullMap_comp_component sq sq₁ G fam hfam β)).trans ?_
  refine pull_hom_ext (Φ := DeltaN.cut n) sq₁ ((pullMap_comp_snd _ _ _ _).trans
    (pullMap_comp_snd _ _ _ _).symm) fun z => ?_
  obtain ⟨j, rfl⟩ := ComposableArrows.mk₀_surjective z
  exact (pullMap_app_mk₀ _ _ _ _ j).trans ((congrArg (pullVertex _ _)
    (congrFun (S.restr_join (b := G.obj j) fun β => boxFam I (P β) j) β)).trans
      (pullMap_app_mk₀ (Φ := DeltaN.cut n) sq₁ G (boxFam I (P β))
        (fun f a a' h => boxFam_mono (hmono β) f a a' h) j).symm)

end Alg

include sq₁ in
/-- An algebra in a split pullback is exactly a map over the base whose components are
algebras. -/
theorem isDeltaAlg_iff {I : Fin n → SimplexCategory} (M : NDelta.over.{u} I ⟶ C) :
    IsDeltaAlg (NDelta.overProj I) p M ↔ M ≫ p = NDelta.overProj I ∧
      ∀ β, IsDeltaAlg (NDelta.overProj I) p₁ (M ≫ S.component sq sq₁ β) := by
  refine ⟨fun h => ⟨h.1, fun β => ⟨?_, fun e he hin =>
    (S.isCoCartesianEdge_iff sq sq₁ _).1 (h.2 e he hin) β⟩⟩,
    fun h => ⟨h.1, fun e he hin => (S.isCoCartesianEdge_iff sq sq₁ _).2 fun β =>
      (h.2 β).2 e he hin⟩⟩
  exact (Category.assoc _ _ _).trans ((congrArg (M ≫ ·) (S.component_comp sq sq₁ β)).trans h.1)

include sq₁ in
/-- Every map over the base whose components are algebras is the map of a family of monotone
predicates on boxes. -/
theorem exists_eq_splitAlg {I : Fin n → SimplexCategory} (M : NDelta.over.{u} I ⟶ C)
    (hM : M ≫ p = NDelta.overProj I)
    (hc : ∀ β, IsDeltaAlg (NDelta.overProj I) p₁ (M ≫ S.component sq sq₁ β)) :
    ∃ P hmono, M = S.splitAlg sq P hmono := by
  choose P hmono hP using fun β => exists_eq_boxAlg sq₁ _ (hc β)
  exact ⟨P, hmono, S.hom_ext sq (Ψ := DeltaN.cut n) sq₁ (hM.trans (S.splitAlg_comp sq P hmono).symm)
    fun β => (hP β).trans (S.splitAlg_comp_component sq sq₁ P hmono β).symm⟩

section Composite

variable {I : Fin n → SimplexCategory}

include sq sq₁ in
/-- The components of a composite algebra are composite. -/
theorem isComposite_comp_component {M : NDelta.over.{u} I ⟶ C}
    (hM : DeltaAlg.IsComposite p I M) (β : Fin k) :
    DeltaAlg.IsComposite p₁ I (M ≫ S.component sq sq₁ β) := by
  refine ⟨isDeltaMonoidal_of_isPullback (Φ := DeltaN.cut n) sq₁ (DeltaN.numCells_corolla.{u} n)
      fun I => ⟨DeltaN.cellEquiv I, fun c a => DeltaN.cut_map_cellHom_isSome_iff I c a⟩,
    fun i D r hr => hr.2.elim fun _ sq' =>
      hasGoodRelativeTensorProducts_of_isPullback_incl sq₁ sq',
    ((S.isDeltaAlg_iff sq sq₁ M).1 hM.2.2.1).2 β, fun ξ => ?_⟩
  obtain ⟨G, h, x, h1, h2, h0, hcol⟩ := hM.2.2.2 ξ
  let φ := S.componentFibre sq sq₁ (op (DeltaN.corolla.{u} n)) β
  refine ⟨G ≫ S.component sq sq₁ β, h ≫ φ, φ.app _ x, ?_, fun z => ?_, ?_, ?_⟩
  · rw [← Category.assoc, h1, Category.assoc]
  · obtain ⟨hco, hact⟩ := h2 z
    let e := yonedaEquiv (CartesianMonoidalCategory.lift (const z) (𝟙 Δ[1]) ≫ (_ ◁ stdSimplex.δ 2) ≫ G)
    have he : yonedaEquiv (CartesianMonoidalCategory.lift (const z) (𝟙 Δ[1]) ≫
        (_ ◁ stdSimplex.δ 2) ≫ G ≫ S.component sq sq₁ β) =
        (S.component sq sq₁ β).app _ e := by
      rw [← yonedaEquiv_comp]
      simp only [Category.assoc]
    refine ⟨he ▸ (S.isCoCartesianEdge_iff sq sq₁ e).1 hco β, he ▸ ?_⟩
    exact (congrArg NDelta.IsActiveEdge (congrArg (fun φ : C ⟶ NDelta.{u} n => φ.app _ e)
      (S.component_comp sq sq₁ β))).mpr hact
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ S.component sq sq₁ β) h0).trans
      ((Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (Subcomplex.lift_ι _ _).symm).trans
        (Category.assoc _ _ _).symm)))
  · obtain ⟨hx, hsup⟩ := (isColimitCocone_fibre_iff sq _ h x).1 hcol
    refine (isColimitCocone_fibre_iff (Φ := DeltaN.cut n) sq₁ _ _ _).2
      ⟨ι₁_comp_comp_eq_const φ hx, fun c hc => ?_⟩
    obtain ⟨z, hz⟩ := hsup _ ((congrFun (S.fibreMem_componentFibre sq sq₁ _ β x) c).mp hc)
    refine ⟨z, ?_⟩
    change fibreMem (Φ := DeltaN.cut n) sq₁ _ (φ.app _ ((ι₀ ≫ h).app _ z)) c
    exact (congrFun (S.fibreMem_componentFibre sq sq₁ _ β _) c).mpr hz

variable {P : Fin k → (DeltaN.corolla.{u} n ⟶ DeltaN.of I) → Prop}
  (hmono : ∀ β ξ ξ', DeltaN.BoxLE ξ ξ' → P β ξ → P β ξ')
  (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I)

/-- The disjunctions of the values at the cells of the factorisations of `ξ`, component by
component. -/
def pushPair : (DeltaN.ActCell ξ)ᵒᵖ ⥤ Pair Φ :=
  Pair.lift ((Functor.const _).obj (op (DeltaN.corolla.{u} n)))
    (fun a => S.join fun β => ((PropFam.pushPair (hmono β) ξ).obj a).fam)
    fun f => (S.forall_imp_join_iff _ _ _).2 fun β => ((PropFam.pushPair (hmono β) ξ).map f).2

/-- The values at the factorisations map to their disjunctions along the active parts. -/
def pushPairIn : (DeltaN.ActCell.toOver ξ).op ⋙ S.boxPair P hmono ⟶ S.pushPair hmono ξ where
  app a := ⟨a.unop.act.op, (S.forall_imp_join_iff _ _ _).2 fun β =>
    ((PropFam.pushPairIn (hmono β) ξ).app a).2⟩
  naturality _ _ f :=
    Subtype.ext ((congrArg Quiver.Hom.op f.unop.2.1).trans (Category.comp_id _).symm)

/-- The disjunctions map to the values at `ξ`. -/
def pushPairOut : S.pushPair hmono ξ ⟶
    (Functor.const _).obj ((S.boxPair P hmono).obj (DeltaN.ActCell.cocone ξ).pt) where
  app a := ⟨𝟙 _, (S.forall_imp_join_iff (b := op (DeltaN.corolla.{u} n))
    (b' := op (DeltaN.corolla.{u} n)) (𝟙 _) (fun β => ((PropFam.pushPair (hmono β) ξ).obj a).fam)
    fun β => boxFam I (P β) (op (Over.mk ξ))).2 fun β =>
      ((PropFam.pushPairOut (hmono β) ξ).app a).2⟩
  naturality _ _ _ := Subtype.ext rfl

include sq sq₁ in
/-- A map over the base with composite components is composite. -/
theorem isComposite_of_forall (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (i : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p i r → HasGoodRelativeTensorProducts r)
    (hc : ∀ β ζ, P β ζ → ∃ (a : DeltaN.ActCell ζ) (c : DeltaN.Cell a.mid.shape),
      P β (DeltaN.cellHom.{u} a.mid.shape c ≫ a.cell)) :
    DeltaAlg.IsComposite p I (S.splitAlg sq P hmono) := by
  refine ⟨hp, hgood, (S.isDeltaAlg_iff sq sq₁ _).2 ⟨S.splitAlg_comp sq P hmono, fun β =>
    (S.splitAlg_comp_component sq sq₁ P hmono β).symm ▸ isDeltaAlg_boxAlg sq₁ (hmono β)⟩,
    fun ξ => ?_⟩
  let θ₀ := S.pushPairIn hmono ξ
  let θ₁ := S.pushPairOut hmono ξ
  have hθ : θ₀ ≫ θ₁ = ((S.boxPair P hmono).mapCocone (DeltaN.ActCell.cocone ξ)).ι := by
    ext a
    exact Subtype.ext (Category.comp_id _)
  have hT : transformationFunctor θ₁ ⋙ Pair.forget Φ =
      (Functor.const _).obj (op (DeltaN.corolla.{u} n)) := by
    refine CategoryTheory.Functor.hext ?_ ?_
    · rintro ⟨i, j⟩
      fin_cases i <;> rfl
    · rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨f, g⟩
      fin_cases i <;> fin_cases i'
      · exact heq_of_eq (Category.comp_id _)
      · exact heq_of_eq (Category.comp_id _)
      · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
      · exact heq_of_eq (Category.comp_id _)
  have hβ : (nerveHomotopy θ₁ ≫ pairMap sq) ≫ p = const (NDelta.corolla n) :=
    (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy θ₁ ≫ ·) (pairMap_comp_snd sq)).trans
      (nerveHomotopy_comp_nerveMap_eq_const _ _ _ hT))
  let b : (DeltaN.{u} n)ᵒᵖ := op (DeltaN.corolla.{u} n)
  let h := Subcomplex.lift (nerveHomotopy θ₁ ≫ pairMap sq) (range_le_fibre p _ _ hβ)
  let x := fibreVertex sq b (S.join fun β => boxFam I (P β) (op (Over.mk ξ)))
  refine ⟨nervePrism θ₀ θ₁ ≫ pairMap sq, h, x, ?_, fun z => ?_, ?_, ?_⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pairMap sq)
      ((δ_one_nervePrism θ₀ θ₁).trans ((congrArg nerveHomotopy hθ).trans
        (nerveCocone_comp_nerveMap (DeltaN.ActCell.cocone ξ) (S.boxPair P hmono)).symm))).trans
      (Category.assoc _ _ _))
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective z
    have hG2 : (_ ◁ stdSimplex.δ 2) ≫ nervePrism θ₀ θ₁ ≫ pairMap sq =
        nerveHomotopy θ₀ ≫ pairMap sq :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ pairMap sq) (δ_two_nervePrism θ₀ θ₁))
    rw [hG2, component_nerveHomotopy_pairMap sq θ₀ a]
    refine ⟨(isCoCartesianEdge_pullEdge_iff sq _ _ _ _).2
      ((S.forall_push_join_iff (b := op a.unop.mid) (b' := op (DeltaN.corolla.{u} n)) a.unop.act.op
        (fun β => boxFam I (P β) (op (Over.mk a.unop.cell)))
        fun β => ((PropFam.pushPair (hmono β) ξ).obj a).fam).2 fun β y => ?_),
      (congrArg NDelta.IsActiveEdge (snd_pullEdge sq _ _ _ _)).mpr a.unop.2.1⟩
    refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨c, _, hc⟩ => ⟨c, hc⟩⟩
    obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1
      (DeltaN.cut_map_ne_none_of_isActive a.unop.2.1 c)
    exact ⟨c, hy'.trans (congrArg some (DeltaN.eq_of_numCells_corolla.{u} y' y)), hc⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pairMap sq)
      (δ_zero_nervePrism θ₀ θ₁)).trans (Subcomplex.lift_ι _ _).symm)
  · have e : (ι₀ ≫ h) ≫ (fibre p (NDelta.corolla n)).ι =
        nerveMap (S.pushPair hmono ξ) ≫ pairMap sq :=
      (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (Subcomplex.lift_ι _ _)).trans
        (ι₀_nerveHomotopy_assoc θ₁ (pairMap sq)))
    have e₀ (a : (DeltaN.ActCell ξ)ᵒᵖ) : (ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm a) =
        fibreVertex sq b ((S.pushPair hmono ξ).obj a).fam :=
      Subtype.ext ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm a)) e).trans
        ((congrArg ((pairMap sq).app _) (nerveMap_app_mk₀ _ a)).trans (pairMap_app_mk₀ sq _)))
    refine (isColimitCocone_fibre_iff sq b h x).2 ⟨?_, fun c hcx => ?_⟩
    · exact (cancel_mono (fibre p _).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (ι₁ ≫ ·) (Subcomplex.lift_ι _ _)).trans
          ((ι₁_nerveHomotopy_assoc θ₁ (pairMap sq)).trans
            ((congrArg (· ≫ pairMap sq) (nerveMap_const _)).trans
              ((const_comp _ _).trans ((congrArg (fun v => const v) (pairMap_app_mk₀ sq _)).trans
                (const_comp x (fibre p _).ι).symm))))))
    · replace hcx := (congrFun (fibreMem_fibreVertex sq b
        (S.join fun β => boxFam I (P β) (op (Over.mk ξ)))) c).mp hcx
      obtain ⟨⟨β, y⟩, rfl⟩ := (S.equiv b).surjective c
      replace hcx := (congrFun (congrFun (S.restr_join (b := b)
        fun β => boxFam I (P β) (op (Over.mk ξ))) β) y).mp hcx
      obtain ⟨a, c, hac⟩ := hc β ξ ((boxFam_mk_iff ξ y).1 hcx)
      refine ⟨nerveEquiv.symm (op a), ?_⟩
      refine (congrFun ((congrArg (fibreMem sq b) (e₀ (op a))).trans
        (fibreMem_fibreVertex sq b _)) _).mpr ?_
      refine (congrFun (congrFun (S.restr_join (b := b)
        fun β => ((PropFam.pushPair (hmono β) ξ).obj (op a)).fam) β) y).mpr ?_
      exact ⟨DeltaN.cellEquiv _ c,
        (congrArg (fun c' => P β (DeltaN.cellHom.{u} a.mid.shape c' ≫ a.cell))
          ((DeltaN.cellEquiv _).symm_apply_apply c)).mpr hac⟩

omit hmono ξ in
include sq sq₁ in
/-- A map over the base is a composite algebra exactly when all its components are. -/
theorem isComposite_iff (hp : IsDeltaMonoidal n p)
    (hgood : ∀ (i : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p i r → HasGoodRelativeTensorProducts r)
    (M : NDelta.over.{u} I ⟶ C) :
    DeltaAlg.IsComposite p I M ↔ M ≫ p = NDelta.overProj I ∧
      ∀ β, DeltaAlg.IsComposite p₁ I (M ≫ S.component sq sq₁ β) := by
  refine ⟨fun h => ⟨h.2.2.1.1, S.isComposite_comp_component sq sq₁ h⟩, fun ⟨hM, hc⟩ => ?_⟩
  obtain ⟨Q, hQ, rfl⟩ := S.exists_eq_splitAlg sq sq₁ M hM fun β => (hc β).2.2.1
  exact S.isComposite_of_forall sq sq₁ hQ hp hgood fun β => (isComposite_boxAlg_iff sq₁ (hQ β)).1
    (S.splitAlg_comp_component sq sq₁ Q hQ β ▸ hc β)

end Composite

end InfinityCat.PropFam.Split
