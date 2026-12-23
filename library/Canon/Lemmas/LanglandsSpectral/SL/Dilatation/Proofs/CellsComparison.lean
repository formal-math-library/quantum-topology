import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.LiftedMaps

/-!
# The universal property of the dilatation on lifted mapping objects

Maps out of the cells over `v : B ⟶ S` are the maps out of `E` over `ι ≫ v` with the prescribed
composite to the quotient `S'`.

## Main results

* `LanglandsSpectral.Dilatation.isIso_cellsComparison`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory
  DerivedGeometry DerivedGeometry.CellExtension CommDGAlgCat CoherentNerve InfinityCat
  InfinityCat.KanExtensions
open LanglandsSpectral.SliceNerve

noncomputable section

namespace LanglandsSpectral.Dilatation

/-- Simplices of a fibre are known in the total space. -/
theorem app_ext_pullback_point {Y Z : SSet.{u}} {f : Y ⟶ Z} {b : (Δ[0] : SSet.{u}) ⟶ Z}
    {d : SimplexCategoryᵒᵖ} {z z' : (pullback f b).obj d}
    (h : (pullback.fst f b).app d z = (pullback.fst f b).app d z') : z = z' :=
  ((Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback f b).map
    ((CategoryTheory.evaluation _ _).obj d))).2.1 z z'
    ⟨h, SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- A simplex over the point is one of the fibre. -/
theorem exists_app_pullback_point {Y Z : SSet.{u}} (f : Y ⟶ Z) (b : (Δ[0] : SSet.{u}) ⟶ Z)
    {d : SimplexCategoryᵒᵖ} (y : Y.obj d)
    (p : (Δ[0] : SSet.{u}).obj d) (h : f.app d y = b.app d p) :
    ∃ z : (pullback f b).obj d, (pullback.fst f b).app d z = y :=
  (((Types.isPullback_iff _ _ _ _).1 ((IsPullback.of_hasPullback f b).map
    ((CategoryTheory.evaluation _ _).obj d))).2.2 y p h).imp fun _ hz => hz.1

variable {k : Type u} [CommRing k]

/-- A simplex of a fibre restricts to the given map. -/
theorem comp_equiv_fst {X Y Z : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1) (φ : X.1 ⟶ Z.1)
    (d : SimplexCategoryᵒᵖ) (z : (homFibre (homOfMap f) (homOfMap (X := X) (Y := Z) φ)).obj d) :
    f ≫ mapsUnderFormsEquiv Y.1 Z.1 d
        ((pullback.fst _ _ : homFibre (homOfMap f) (homOfMap (X := X) (Y := Z) φ) ⟶ _).app d
          z).down =
      φ ≫ constants Z.1 d := by
  let F := (pullback.fst _ _ : homFibre (homOfMap f) (homOfMap (X := X) (Y := Z) φ) ⟶ _)
  have h : F ≫ preHom (homOfMap f) Z = SSet.const (mapVertex (homOfMap (X := X) (Y := Z) φ)) :=
    pullback.condition.trans (SSet.comp_const _ _)
  have h' : ((preHom (homOfMap f) Z).app d (F.app d z)).down =
      constSimplex (homOfMap (X := X) (Y := Z) φ) d := by
    rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, h, const_mapVertex_app]
  rw [← mapsUnderFormsEquiv_constSimplex, ← h']
  exact (equiv_preHom f Z d (F.app d z)).symm

variable {R B P T S S' : (semifreeAlgebras k).Obj}

/-- Maps out of `P` over `v` are the compatible maps out of `T` if they are so on all simplices. -/
theorem isIso_lift_homFibre_of_existsUnique {a : B.1 ⟶ P.1} {i : R.1 ⟶ T.1} (fc : T.1 ⟶ P.1)
    {v : B.1 ⟶ S.1} {u : R.1 ⟶ S.1} {qS : S.1 ⟶ S'.1} (γ : T.1 ⟶ S'.1) {u' : R ⟶ S'}
    (hu' : homOfMap (X := R) (Y := S) u ≫ homOfMap qS = u')
    (hfc : ∀ d (G : P.1 ⟶ (tensorForms S.1).obj d), a ≫ G = v ≫ constants S.1 d →
      i ≫ fc ≫ G = u ≫ constants S.1 d ∧
        fc ≫ G ≫ (tensorFormsHom qS).app d = γ ≫ constants S'.1 d)
    (huniv : ∀ d (ψ : T.1 ⟶ (tensorForms S.1).obj d), i ≫ ψ = u ≫ constants S.1 d →
      ψ ≫ (tensorFormsHom qS).app d = γ ≫ constants S'.1 d →
        ∃! G : P.1 ⟶ (tensorForms S.1).obj d, a ≫ G = v ≫ constants S.1 d ∧ fc ≫ G = ψ)
    (p : homFibre (homOfMap a) (homOfMap (X := B) (Y := S) v) ⟶
      homFibre (homOfMap i) (homOfMap (X := R) (Y := S) u))
    (hp : p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ preHom (homOfMap fc) S)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ homFibre (homOfMap i) u')
    (hb : b ≫ pullback.fst _ _ = SSet.const (mapVertex (homOfMap γ))) :
    ∃ e : p ≫ homFibrePost _ (homOfMap qS) hu' = SSet.stdSimplex.isTerminalObj₀.from _ ≫ b,
      IsIso (pullback.lift p (SSet.stdSimplex.isTerminalObj₀.from _) e) := by
  let fP := (pullback.fst _ _ : homFibre (homOfMap a) (homOfMap (X := B) (Y := S) v) ⟶ _)
  let fT := (pullback.fst _ _ : homFibre (homOfMap i) (homOfMap (X := R) (Y := S) u) ⟶ _)
  let fT' := (pullback.fst _ _ : homFibre (homOfMap i) u' ⟶ _)
  have hval : ∀ d z, mapsUnderFormsEquiv T.1 S.1 d (fT.app d (p.app d z)).down =
      fc ≫ mapsUnderFormsEquiv P.1 S.1 d (fP.app d z).down := fun d z => by
    rw [← CategoryTheory.comp_apply, ← NatTrans.comp_app, hp, NatTrans.comp_app,
      CategoryTheory.comp_apply]
    exact equiv_preHom fc S d _
  have hG : ∀ d z, a ≫ mapsUnderFormsEquiv P.1 S.1 d (fP.app d z).down = v ≫ constants S.1 d :=
    comp_equiv_fst a v
  have e : p ≫ homFibrePost _ (homOfMap qS) hu' =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ b := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, homFibrePost_fst, hb, SSet.comp_const]
    ext d z
    refine ULift.ext _ _ ((mapsUnderFormsEquiv _ _ d).injective ?_)
    refine (equiv_postHom T qS d (fT.app d (p.app d z))).trans ?_
    refine Eq.trans ?_ ((congrArg (mapsUnderFormsEquiv T.1 S'.1 d)
      (const_mapVertex_app (homOfMap γ) z)).trans (mapsUnderFormsEquiv_constSimplex γ d)).symm
    rw [hval, Category.assoc]
    exact (hfc d _ (hG d z)).2
  refine ⟨e, ?_⟩
  let Φ := pullback.lift p (SSet.stdSimplex.isTerminalObj₀.from _) e
  have hΦ : ∀ d z, (pullback.fst _ b).app d (Φ.app d z) = p.app d z := fun d z =>
    congrArg (fun f => f.app d z) (pullback.lift_fst _ _ e)
  have : ∀ d, IsIso (Φ.app d) := fun d => by
    rw [isIso_iff_bijective]
    refine ⟨fun z z' hz => app_ext_pullback_point (ULift.ext _ _
      ((mapsUnderFormsEquiv _ _ d).injective ?_)), fun y => ?_⟩
    · have h₂ : fc ≫ mapsUnderFormsEquiv P.1 S.1 d (fP.app d z).down =
          fc ≫ mapsUnderFormsEquiv P.1 S.1 d (fP.app d z').down := by
        rw [← hval, ← hval, ← hΦ d z, ← hΦ d z', hz]
      have h₀ := hfc d _ (hG d z)
      obtain ⟨G, -, hu⟩ := huniv d _ h₀.1 ((Category.assoc _ _ _).trans h₀.2)
      exact (hu _ ⟨hG d z, rfl⟩).trans (hu _ ⟨hG d z', h₂.symm⟩).symm
    · let y₁ := (pullback.fst _ b).app d y
      let ψ := mapsUnderFormsEquiv T.1 S.1 d (fT.app d y₁).down
      have h₁ : ψ ≫ (tensorFormsHom qS).app d = γ ≫ constants S'.1 d := by
        refine (equiv_postHom T qS d _).symm.trans (Eq.trans ?_
          (mapsUnderFormsEquiv_constSimplex γ d))
        have hy : pullback.fst (homFibrePost _ (homOfMap qS) hu') b ≫ fT ≫
            postHom _ (homOfMap qS) = SSet.const (mapVertex (homOfMap γ)) := by
          rw [← homFibrePost_fst _ (homOfMap qS) hu', pullback.condition_assoc, hb,
            SSet.comp_const]
        exact congrArg (fun f => mapsUnderFormsEquiv T.1 S'.1 d (f.app d y).down) hy
      obtain ⟨G, ⟨hG₀, hG₁⟩, -⟩ := huniv d ψ (comp_equiv_fst i u d y₁) h₁
      obtain ⟨z, hz⟩ := exists_app_pullback_point (preHom (homOfMap a) S)
        (SSet.const (mapVertex (homOfMap (X := B) (Y := S) v)))
        (ULift.up ((mapsUnderFormsEquiv P.1 S.1 d).symm G))
        (SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _))
        (ULift.ext _ _ ((mapsUnderFormsEquiv B.1 S.1 d).injective
          (((equiv_preHom a S d _).trans ((congrArg (a ≫ ·) (Equiv.apply_symm_apply _ _)).trans
            hG₀)).trans (mapsUnderFormsEquiv_constSimplex v d).symm)))
      refine ⟨z, app_ext_pullback_point ((hΦ d z).trans (app_ext_pullback_point
        (ULift.ext _ _ ((mapsUnderFormsEquiv _ _ d).injective ((hval d z).trans ?_)))))⟩
      rw [show fP.app d z = _ from hz, Equiv.apply_symm_apply]
      exact hG₁
  exact NatIso.isIso_of_isIso_app Φ

variable [Algebra ℚ k] {C : CommDGAlgCat.{u} k} {q : B.1 ⟶ C} {h : zeroCycles B.1}
  {s : C.obj.carrier →ₗ[k] B.1.obj.carrier} {D : B.1.obj.carrier →ₗ[k] B.1.obj.carrier}
  {H : IsSplitQuotient q h s D} {E : CellExtension R.1} {ι : R.1 ⟶ B.1} {β : E.total ⟶ C}
  {hβ : E.incl ≫ β = ι ≫ q}

/-- **The universal property.** -/
theorem isIso_cellsComparison {qS : S.1 ⟶ S'.1} {hS : zeroCycles S.1}
    {sS : S'.1.obj.carrier →ₗ[k] S.1.obj.carrier} {DS : S.1.obj.carrier →ₗ[k] S.1.obj.carrier}
    (HS : IsSplitQuotient qS hS sS DS) {v : B.1 ⟶ S.1} (hv : v.hom.toAlgHom h.1 = hS.1)
    {w : C ⟶ S'.1} (hvw : v ≫ qS = q ≫ w) {u : R.1 ⟶ S.1} (hu : ι ≫ v = u)
    {u' : R ⟶ S'} (hu' : homOfMap (X := R) (Y := S) u ≫ homOfMap qS = u')
    (p : homFibre (homOfMap (X := B) (Y := semifreeTotal (cells H E hβ)) (cells H E hβ).incl)
        (homOfMap (X := B) (Y := S) v) ⟶
      homFibre (homOfMap (X := R) (Y := semifreeTotal E) E.incl) (homOfMap (X := R) (Y := S) u))
    (hp : p ≫ pullback.fst _ _ = pullback.fst _ _ ≫ preHom (homOfMap (X := semifreeTotal E)
      (Y := semifreeTotal (cells H E hβ)) (fromCells H E hβ)) S)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ homFibre (homOfMap (X := R) (Y := semifreeTotal E) E.incl) u')
    (hb : b ≫ pullback.fst _ _ = SSet.const (mapVertex (homOfMap (X := semifreeTotal E) (Y := S')
      (β ≫ w)))) :
    ∃ e : p ≫ homFibrePost _ (homOfMap qS) hu' = SSet.stdSimplex.isTerminalObj₀.from _ ≫ b,
      IsIso (pullback.lift p (SSet.stdSimplex.isTerminalObj₀.from _) e) :=
  isIso_lift_homFibre_of_existsUnique (P := semifreeTotal (cells H E hβ)) (T := semifreeTotal E)
    (fromCells H E hβ) (β ≫ w) hu'
    (fun d G hG => ⟨by rw [← Category.assoc, incl_fromCells, Category.assoc, hG,
        ← Category.assoc, hu],
      (fromCells_comp_quotient_forms H E hβ HS hv hvw d G hG).trans (Category.assoc _ _ _).symm⟩)
    (fun d ψ h₀ h₁ => existsUnique_lift_forms H E hβ HS hv hvw d ψ
      (h₀.trans (by rw [← Category.assoc, hu])) (h₁.trans (Category.assoc _ _ _)))
    p hp b hb

end LanglandsSpectral.Dilatation
