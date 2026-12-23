import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.FrameFamilies
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Sheaves as families of single modules over the dg points

A quasi-coherent sheaf on a prestack is a map from its dg points to the families of single modules
over the algebras.  Such maps form a Kan complex mapping to the sheaves, so maps naturally
equivalent over the algebras give sheaves of one class, and pullback is composition.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 3, 1.1.

## Main definitions and results

* `LanglandsSpectral.LineBundleMaps.sectionSheaf`: the sheaf of a map.
* `LanglandsSpectral.LineBundleMaps.exists_sectionSheaf_eq`: every sheaf is one.
* `LanglandsSpectral.LineBundleMaps.sheafClass_sectionSheaf_eq`: equivalent maps.
* `LanglandsSpectral.LineBundleMaps.areNaturallyEquivalentOver_of_sheafClass_eq`: the converse.
* `LanglandsSpectral.LineBundleMaps.sectionSheaf_freeFamilies`: the structure sheaf.
* `LanglandsSpectral.LineBundleMaps.underlyingPullback_sectionSheaf`: pullback.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat DerivedGeometry DerivedGeometry.Frame DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral.LineBundleMaps

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y Y' : Prestack k}

/-- The projection of the families of single modules to the algebras. -/
abbrev familiesProj (k : Type u) [CommRing k] : singleModuleFamilies k ⟶ DGAlgebra k :=
  markedFamiliesProj (moduleFamilyProj k) (singlePosition k) Δ[0]

/-- A family of maps over the algebras is a map to the sheaves. -/
theorem exists_toSheaves {L : SSet.{u + 1}}
    (l : (dgPoints Y : SSet.{u + 1}) ⊗ L ⟶ singleModuleFamilies k)
    (hl : l ≫ familiesProj k = fst _ _ ≫ dgPoints.algebra Y) :
    ∃ m : L ⟶ (QCoh Y : SSet.{u + 1}),
      (dgPoints Y : SSet.{u + 1}) ◁ m ≫ qcohFamily Y = l ≫ moduleValue k := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (l ≫ moduleValue k)
    (SSet.const (NFin.pt.{u + 1} 1)) (by
      rw [Category.assoc, comp_moduleValue_proj, hl]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp)
    fun e y => isCoCartesianEdge_moduleValue _
  refine ⟨Subcomplex.lift h (range_le_fibre _ _ _ h₂), ?_⟩
  refine (MonoidalClosed.uncurry_natural_left _ _).symm.trans ?_
  refine Eq.trans ?_ h₁
  rfl

variable (Y)

/-- The maps over the algebras from the dg points to the families. -/
abbrev familyMaps : SSet.{u + 1} :=
  mapOver (dgPoints.algebra Y) (familiesProj k)

/-- Their map to the sheaves. -/
def toSheaves : familyMaps Y ⟶ (QCoh Y : SSet.{u + 1}) :=
  (exists_toSheaves (mapOver.ev (dgPoints.algebra Y) (familiesProj k))
    (mapOver.ev_comp _ _)).choose

/-- It has the modules of the evaluation. -/
theorem whiskerLeft_toSheaves : (dgPoints Y : SSet.{u + 1}) ◁ toSheaves Y ≫ qcohFamily Y =
    mapOver.ev (dgPoints.algebra Y) (familiesProj k) ≫ moduleValue k :=
  (exists_toSheaves (mapOver.ev (dgPoints.algebra Y) (familiesProj k))
    (mapOver.ev_comp _ _)).choose_spec

variable {Y}

/-- A map over the algebras, as a point of them. -/
def familyPoint (h : (dgPoints Y : SSet.{u + 1}) ⟶ singleModuleFamilies k)
    (hh : h ≫ familiesProj k = dgPoints.algebra Y) : Δ[0] ⟶ familyMaps Y :=
  mapOver.curry (dgPoints.algebra Y) (familiesProj k) (fst _ _ ≫ h) (by rw [Category.assoc, hh])

/-- **The sheaf of a map over the algebras.** -/
def sectionSheaf (h : (dgPoints Y : SSet.{u + 1}) ⟶ singleModuleFamilies k)
    (hh : h ≫ familiesProj k = dgPoints.algebra Y) : (QCoh Y : SSet.{u + 1}) _⦋0⦌ :=
  SSet.yonedaEquiv (familyPoint h hh ≫ toSheaves Y)

/-- Its modules. -/
theorem whiskerLeft_sectionSheaf (h : (dgPoints Y : SSet.{u + 1}) ⟶ singleModuleFamilies k)
    (hh : h ≫ familiesProj k = dgPoints.algebra Y) :
    (dgPoints Y : SSet.{u + 1}) ◁ (SSet.yonedaEquiv.symm (sectionSheaf h hh)) ≫ qcohFamily Y =
      fst _ _ ≫ h ≫ moduleValue k := by
  rw [sectionSheaf, Equiv.symm_apply_apply, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_toSheaves, familyPoint, ← Category.assoc, mapOver.whiskerLeft_curry_ev,
    Category.assoc]

/-- **Every sheaf is the sheaf of a map over the algebras.** -/
theorem exists_sectionSheaf_eq (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ h hh, sectionSheaf h hh = x := by
  let P : SSet.{u + 1} := (dgPoints Y : SSet.{u + 1})
  let i : P ⟶ P ⊗ (Δ[0] : SSet.{u + 1}) := lift (𝟙 P) (stdSimplex.isTerminalObj₀.from P)
  let m : (Δ[0] : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1}) := SSet.yonedaEquiv.symm x
  let s := i ≫ P ◁ m ≫ qcohFamily Y
  have hs : s ≫ moduleFamilyProj k =
      lift (dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)) := by
    simp only [s, Category.assoc, qcohFamily_comp_proj]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl
  obtain ⟨h, hh⟩ := exists_comp_moduleValue_eq s
    (by
      have e := hs =≫ snd _ _
      simp only [moduleFamilyProj, Category.assoc, lift_snd] at e
      exact e)
    fun e => by
      have := isCoCartesianEdge_uncurry_coCartesianSections (q := moduleFamilyProj k)
        (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (m ≫ (QCoh Y).ι) e
        (stdSimplex.obj₀Equiv.symm 0)
      have hu := (congrArg MonoidalClosed.uncurry (Category.assoc m (QCoh Y).ι
        ((QCohTensor Y).ι ≫ fst _ _))).trans (MonoidalClosed.uncurry_natural_left _ _)
      refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ((ConcreteCategory.congr_hom
        (NatTrans.congr_app hu _) _).trans ?_)).mp this
      refine congrArg ((P ◁ m ≫ qcohFamily Y).app _) (Prod.ext rfl ?_)
      exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hp : h ≫ familiesProj k = dgPoints.algebra Y := by
    have e := (comp_moduleValue_proj h) =≫ fst _ _
    simp only [Category.assoc, lift_fst] at e
    rw [← e, ← Category.assoc, hh, ← Category.assoc, hs, lift_fst]
  refine ⟨h, hp, SSet.yonedaEquiv.symm.injective (qcoh_hom_ext ?_)⟩
  rw [whiskerLeft_sectionSheaf, hh]
  simp only [s, ← Category.assoc]
  have hfi : fst P (Δ[0] : SSet.{u + 1}) ≫ i = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [i]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [hfi, Category.id_comp]

/-- **Maps equivalent over the algebras give one class.** -/
theorem sheafClass_sectionSheaf_eq {h h' : (dgPoints Y : SSet.{u + 1}) ⟶ singleModuleFamilies k}
    {hh : h ≫ familiesProj k = dgPoints.algebra Y} {hh' : h' ≫ familiesProj k = dgPoints.algebra Y}
    (e : AreNaturallyEquivalentOver (familiesProj k) h h') :
    sheafClass (sectionSheaf h hh) = sheafClass (sectionSheaf h' hh') := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_qcoh Y
  have := (leftFibrations_markedFamiliesProj hq (singlePosition k) Δ[0]).kanComplex_mapOver
    (dgPoints.algebra Y)
  obtain ⟨H, H₀, H₁, hH, -⟩ := e.exists_invertibleTransformation
  let P : SSet.{u + 1} := (dgPoints Y : SSet.{u + 1})
  let E : Δ[1] ⟶ familyMaps Y := mapOver.curry (dgPoints.algebra Y) (familiesProj k) H
    (by rw [hH, hh])
  have hend : ∀ (j : Fin 2) (g : P ⟶ singleModuleFamilies k) (hg : g ≫ familiesProj k = _),
      lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ H = g →
        E.app _ (stdSimplex.obj₀Equiv.symm j) = SSet.yonedaEquiv (familyPoint g hg) := by
    intro j g hg hj
    rw [← Equiv.symm_apply_eq, ← SSet.yonedaEquiv_symm_comp]
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      familyPoint, mapOver.whiskerLeft_curry_ev, ← hj, ← Category.assoc]
    congr 1
  have hι : ∀ (j : Fin 2) (a : P ⟶ P ⊗ (Δ[1] : SSet.{u + 1})), a ≫ fst _ _ = 𝟙 P →
      a ≫ snd _ _ = SSet.const (stdSimplex.obj₀Equiv.symm j) →
        a = lift (𝟙 P) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := fun j a ha hb =>
    CartesianMonoidalCategory.hom_ext _ _ (by simpa using ha) (by simpa using hb)
  let ε : Edge (SSet.yonedaEquiv (familyPoint h hh)) (SSet.yonedaEquiv (familyPoint h' hh')) :=
    ((Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))).map E).ofEq
      ((congrArg (E.app _) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)).trans
        (hend 0 h hh ((congrArg (· ≫ H) (hι 0 ι₀ (ι₀_fst _) (ι₀_snd _))).symm.trans H₀)))
      ((congrArg (E.app _) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)).trans
        (hend 1 h' hh' ((congrArg (· ≫ H) (hι 1 ι₁ (ι₁_fst _) (ι₁_snd _))).symm.trans H₁)))
  have := (InfinityCat.isInvertibleEdge_iff_isIso_class (ε.map (toSheaves Y))).1
    ((isInvertibleEdge_of_kanComplex ε).map (toSheaves Y))
  exact sheafClass_eq_iff.2 ⟨@asIso _ _ _ _ _ this⟩

/-- **Pullback is composition with the map of dg points.** -/
theorem underlyingPullback_sectionSheaf (f : Y' ⟶ Y)
    (h : (dgPoints Y : SSet.{u + 1}) ⟶ singleModuleFamilies k)
    (hh : h ≫ familiesProj k = dgPoints.algebra Y) :
    (underlyingPullback f).app _ (sectionSheaf h hh) = sectionSheaf (dgPointsMap f ≫ h)
      (by rw [Category.assoc, hh, dgPointsMap_algebra]) := by
  refine SSet.yonedaEquiv.symm.injective (qcoh_hom_ext ?_)
  rw [whiskerLeft_sectionSheaf, ← SSet.yonedaEquiv_symm_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whiskerLeft_underlyingPullback, whisker_exchange_assoc,
    whiskerLeft_sectionSheaf, whiskerRight_fst_assoc]
  simp

/-- The families of free modules of rank one give the structure sheaf. -/
theorem sectionSheaf_freeFamilies (Y : Prestack k) :
    sectionSheaf (dgPoints.algebra Y ≫ freeFamilies k PUnit.{u + 1})
        (by rw [Category.assoc, freeFamilies_proj, Category.comp_id]) = structureSheaf Y := by
  refine SSet.yonedaEquiv.symm.injective (qcoh_hom_ext ?_)
  rw [whiskerLeft_sectionSheaf, Category.assoc]
  have h : freeFamilies k PUnit.{u + 1} ≫ moduleValue k = unitSection k :=
    (exists_freeFamilies k PUnit.{u + 1}).choose_spec.trans (by
      -- compared functor by functor, on simplices of maps, rather than by unfolding both sections
      have hF : freeFunctor (k := k) (fun _ : PUnit.{u + 1} => (0 : ℤ)) = unitFunctor k :=
        EnrichedFunctor.ext _ (fun _ => rfl) fun R S => (Category.comp_id _).trans
          (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun F => Subtype.ext rfl))
      exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun T =>
        congrArg (EnrichedFunctor.comp SSet T) hF))
  rw [h]
  ext d z
  rfl

/-- **Maps giving one class are equivalent over the algebras.** -/
theorem areNaturallyEquivalentOver_of_sheafClass_eq
    {h h' : (dgPoints Y : SSet.{u + 1}) ⟶ singleModuleFamilies k}
    {hh : h ≫ familiesProj k = dgPoints.algebra Y} {hh' : h' ≫ familiesProj k = dgPoints.algebra Y}
    (e : sheafClass (sectionSheaf h hh) = sheafClass (sectionSheaf h' hh')) :
    AreNaturallyEquivalentOver (familiesProj k) h h' := by
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin (DGAlgebra k)
  have := hq.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have := quasicategory_qcoh Y
  obtain ⟨i⟩ := sheafClass_eq_iff.1 e
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := (QCoh Y : SSet.{u + 1})) i.hom
  have hinv : InfinityCat.IsInvertibleEdge a :=
    (InfinityCat.isInvertibleEdge_iff_isIso_class a).2 (ha ▸ i.isIso_hom)
  let P : SSet.{u + 1} := (dgPoints Y : SSet.{u + 1})
  let m : Δ[1] ⟶ (QCoh Y : SSet.{u + 1}) := SSet.yonedaEquiv.symm a.edge
  let l := P ◁ m ≫ qcohFamily Y
  have hend : ∀ (j : P ⟶ P ⊗ (Δ[1] : SSet.{u + 1})) (x : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
      (g : P ⟶ singleModuleFamilies k) (hg : g ≫ familiesProj k = _), j ≫ fst _ _ = 𝟙 P →
      j ≫ snd _ _ ≫ m = SSet.const x → sectionSheaf g hg = x →
        j ≫ l = g ≫ moduleValue k := by
    intro j x g hg hj hx hgx
    have hj' : j ≫ P ◁ m = lift (𝟙 P) (SSet.stdSimplex.isTerminalObj₀.from P) ≫
        P ◁ SSet.yonedaEquiv.symm (sectionSheaf g hg) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp [hj]) ?_
      simp only [Category.assoc, whiskerLeft_snd, hx, lift_snd_assoc]
      rw [SSet.yonedaEquiv_symm_zero, hgx, comp_const]
    simp only [l]
    rw [← Category.assoc, hj', Category.assoc, whiskerLeft_sectionSheaf, lift_fst_assoc,
      Category.id_comp]
  have h₀ : ι₀ ≫ l = h ≫ moduleValue k := hend _ _ h hh (ι₀_fst _) (by
    rw [← Category.assoc, ι₀_snd, SSet.const_comp]
    exact congrArg SSet.const (yonedaEquiv_symm_edge_app a).1) rfl
  have h₁ : ι₁ ≫ l = h' ≫ moduleValue k := hend _ _ h' hh' (ι₁_fst _) (by
    rw [← Category.assoc, ι₁_snd, SSet.const_comp]
    exact congrArg SSet.const (yonedaEquiv_symm_edge_app a).2) rfl
  have hlp : l ≫ moduleFamilyProj k =
      fst _ _ ≫ lift (dgPoints.algebra Y) (SSet.const (NFin.pt.{u + 1} 1)) := by
    simp only [l, Category.assoc, qcohFamily_comp_proj]
    rfl
  -- every edge is coCartesian
  have hedge : ∀ z, IsCoCartesianEdge (moduleFamilyProj k) (l.app _ z) := fun z => by
    have hside : ∀ (j : P ⟶ P ⊗ (Δ[1] : SSet.{u + 1})) (g : P ⟶ singleModuleFamilies k),
        j ≫ l = g ≫ moduleValue k → ∀ x, IsCoCartesianEdge (moduleFamilyProj k)
          (l.app _ (j.app _ x)) := fun j g hg x => by
      rw [← NatTrans.comp_app_apply, hg, NatTrans.comp_app_apply]
      exact isCoCartesianEdge_moduleValue _
    obtain ⟨x, θ⟩ := z
    rcases cylinder_edge_cases (K := P) (x, θ) with hz | hz | hz
    · rw [← hz]
      exact hside _ _ h₀ _
    · rw [← hz]
      exact hside _ _ h₁ _
    · subst hz
      let ζ := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))
      let τ : (P ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ := (P.σ 0 x, (Δ[1] : SSet.{u + 1}).σ 1 ζ)
      have e₂ : (P ⊗ Δ[1] : SSet.{u + 1}).δ 2 τ = (P.σ 0 (P.δ 1 x), ζ) :=
        Prod.ext (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) x)
          (δ_comp_σ_succ_apply (1 : Fin 2) ζ)
      have e₀ : (P ⊗ Δ[1] : SSet.{u + 1}).δ 0 τ = (SSet.ι₁ : P ⟶ _).app _ x :=
        Prod.ext (δ_comp_σ_self_apply (0 : Fin 2) x) (SSet.stdSimplex.ext _ _ fun i => by
          fin_cases i <;> rfl)
      have e₁ : (P ⊗ Δ[1] : SSet.{u + 1}).δ 1 τ = (x, ζ) :=
        Prod.ext (δ_comp_σ_succ_apply (0 : Fin 2) x) (δ_comp_σ_self_apply (1 : Fin 2) ζ)
      have key := IsCoCartesianEdge.long_of_triangle hq.1 (l.app _ τ) (by
          rw [← SSet.δ_naturality_apply, e₂]
          let f : (QCoh Y : SSet.{u + 1}) ⟶ moduleFamily k :=
            lift (SSet.const (P.δ 1 x)) (𝟙 _) ≫ qcohFamily Y
          refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mp
            (isCoCartesianEdge_of_isInvertibleEdge hq.1 (a.map f)
              ((InfinityCat.isInvertibleEdge_iff_edge _).1 (hinv.map f)))
          show f.app _ a.edge = (qcohFamily Y).app _ (P.σ 0 (P.δ 1 x), m.app _ ζ)
          refine congrArg ((qcohFamily Y).app (op ⦋1⦌)) (Prod.ext ?_ ?_)
          · exact InfinityCat.const_app_one (P.δ 1 x) a.edge
          · exact ((ConcreteCategory.congr_hom
              (NatTrans.congr_app (Category.id_comp m) _) _).symm.trans
              (SSet.yonedaEquiv.apply_symm_apply a.edge)).symm)
        (by rw [← SSet.δ_naturality_apply, e₀]; exact hside _ _ h₁ _)
      rwa [← SSet.δ_naturality_apply, e₁] at key
  obtain ⟨H, hH⟩ := exists_comp_moduleValue_eq l
    (by
      have := hlp =≫ snd _ _
      simpa only [moduleFamilyProj, Category.assoc, lift_snd, comp_const] using this) hedge
  have hp : H ≫ familiesProj k = fst _ _ ≫ dgPoints.algebra Y := by
    have e := (comp_moduleValue_proj H) =≫ fst _ _
    simp only [Category.assoc, lift_fst] at e
    rw [← e, ← Category.assoc, hH, ← Category.assoc, hlp, Category.assoc, lift_fst]
  refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (dgPoints.algebra Y))
    (Q := Over.mk (familiesProj k)) (leftFibrations_markedFamiliesProj hq (singlePosition k) Δ[0])
    H (hom_ext_moduleValue ?_) (hom_ext_moduleValue ?_) hp
  · rw [Category.assoc, hH, h₀]
  · rw [Category.assoc, hH, h₁]

end LanglandsSpectral.LineBundleMaps

end
