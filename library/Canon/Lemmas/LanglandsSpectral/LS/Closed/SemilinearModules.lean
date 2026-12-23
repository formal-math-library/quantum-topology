import Canon.Lemmas.LanglandsSpectral.LS.Bridge.SuspendedGenerator
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Semilinear maps out of simplicial modules of complexes

A simplicial module of a complex has generators in every degree; maps out of it agree when they
agree there, and a semilinear map of complexes extends to one of simplicial modules.  Such maps
give maps of square-zero extensions.

## Main definitions

* `LanglandsSpectral.dkGenerator`: the generators.
* `LanglandsSpectral.semilinearExtensions`: the map of square-zero extensions.

## Main results

* `LanglandsSpectral.dk_hom_ext`, `LanglandsSpectral.exists_semilinearLift`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology
open AlgebraicTopology.NormalizedMooreComplex (objX)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {T K : CommAlgCat.{u} k}

/-- The simplicial module of a chain complex. -/
abbrev dkInverse (R : Type u) [CommRing R] :=
  CategoryTheory.Equivalence.inverse
    (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} R))

/-- The inclusion of the normalised chains is natural. -/
theorem normalizedMooreComplex_map_arrow_degree {M U : SimplicialObject (ModuleCat.{u} K)}
    (e : M ⟶ U) (n : ℕ) :
    ((normalizedMooreComplex (ModuleCat.{u} K)).map e).f n ≫ (objX U n).arrow =
      (objX M n).arrow ≫ e.app _ := by
  rw [normalizedMooreComplex_map, NormalizedMooreComplex.map_f]
  apply Subobject.factorThru_arrow

/-- **The generators** of the simplicial module of a complex. -/
def dkGenerator (E : ChainComplex (ModuleCat.{u} K) ℕ) (n : ℕ) :
    E.X n ⟶ ((dkInverse K).obj E) _⦋n⦌ :=
  (suspendedAdjunction.unit.app E).f n ≫ (objX ((dkInverse K).obj E) n).arrow

/-- The generators are natural in the complex. -/
theorem dkGenerator_naturality {E E' : ChainComplex (ModuleCat.{u} K) ℕ} (g : E ⟶ E') (n : ℕ) :
    dkGenerator E n ≫ ((dkInverse K).map g).app _ = g.f n ≫ dkGenerator E' n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact (congr($(normalizedMooreComplex_map_arrow_degree ((dkInverse K).map g) n)
      (((suspendedAdjunction.unit.app E).f n).hom v))).symm.trans
    (congrArg (objX ((dkInverse K).obj E') n).arrow.hom
      (congr(($(suspendedAdjunction.unit.naturality g)).f n v)).symm)

/-- Their faces but the zeroth vanish. -/
theorem dkGenerator_δ_succ (E : ChainComplex (ModuleCat.{u} K) ℕ) (n : ℕ) (i : Fin (n + 1)) :
    dkGenerator E (n + 1) ≫ ((dkInverse K).obj E).δ i.succ = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => δ_succ_objX_arrow _ n i _)

/-- Their zeroth face is the generator of the differential. -/
theorem dkGenerator_δ_zero (E : ChainComplex (ModuleCat.{u} K) ℕ) (n : ℕ) :
    dkGenerator E (n + 1) ≫ ((dkInverse K).obj E).δ 0 = E.d (n + 1) n ≫ dkGenerator E n := by
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact (congr($(arrow_normalizedMooreComplex_d ((dkInverse K).obj E) n)
      (((suspendedAdjunction.unit.app E).f (n + 1)).hom v))).symm.trans
    (congrArg (objX ((dkInverse K).obj E) n).arrow.hom
      (congr($((suspendedAdjunction.unit.app E).comm (n + 1) n) v)))

/-- **Maps out of the simplicial module of a complex agree when they do on the generators.** -/
theorem dk_hom_ext {E : ChainComplex (ModuleCat.{u} K) ℕ} {U : SimplicialObject (ModuleCat.{u} K)}
    {f g : (dkInverse K).obj E ⟶ U}
    (h : ∀ n, dkGenerator E n ≫ f.app _ = dkGenerator E n ≫ g.app _) :
    f = g := by
  refine (suspendedAdjunction.homEquiv _ _).injective (HomologicalComplex.hom_ext _ _ fun n => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  refine (cancel_mono (objX U n).arrow).1 (ModuleCat.hom_ext (LinearMap.ext fun v => ?_))
  let w := ((suspendedAdjunction.unit.app E).f n).hom v
  exact ((congr($(normalizedMooreComplex_map_arrow_degree f n) w)).trans congr($(h n) v)).trans
    (congr($(normalizedMooreComplex_map_arrow_degree g n) w)).symm

/-- The generators of the normalised chains of a simplicial module are the chains. -/
theorem dkGenerator_normalizedMooreComplex (X : SimplicialObject (ModuleCat.{u} K)) (n : ℕ) :
    dkGenerator ((normalizedMooreComplex (ModuleCat.{u} K)).obj X) n =
      (objX X n).arrow ≫
        ((CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).unitIso.hom.app X).app
          _ := by
  refine Eq.trans ?_ (normalizedMooreComplex_map_arrow_degree _ n)
  refine congrArg (fun m => HomologicalComplex.Hom.f m n ≫ _) ?_
  exact (CategoryTheory.Abelian.DoldKan.equivalence
    (A := ModuleCat.{u} K)).counitInv_app_functor X

variable (γ : T ⟶ K)

/-- Restriction of scalars along a map of algebras. -/
abbrev scalarsAlong : ModuleCat.{u} K ⥤ ModuleCat.{u} T :=
  ModuleCat.restrictScalars γ.hom.toRingHom

variable {γ}

/-- **A semilinear map of complexes extends to the simplicial modules.** -/
theorem exists_semilinearLift {E : ChainComplex (ModuleCat.{u} T) ℕ}
    {E' : ChainComplex (ModuleCat.{u} K) ℕ} (ψ : ∀ n, E.X n ⟶ (scalarsAlong γ).obj (E'.X n))
    (hψ : ∀ n, ψ (n + 1) ≫ (scalarsAlong γ).map (E'.d (n + 1) n) = E.d (n + 1) n ≫ ψ n) :
    ∃ α : (dkInverse T).obj E ⟶ (dkInverse K).obj E' ⋙ scalarsAlong γ,
      ∀ n, dkGenerator E n ≫ α.app _ = ψ n ≫ (scalarsAlong γ).map (dkGenerator E' n) := by
  let U : SimplicialObject (ModuleCat.{u} T) := (dkInverse K).obj E' ⋙ scalarsAlong γ
  let φ : ∀ n, E.X n ⟶ U _⦋n⦌ := fun n => ψ n ≫ (scalarsAlong γ).map (dkGenerator E' n)
  have hU : ∀ {n : ℕ} (i : Fin (n + 2)),
      U.δ i = (scalarsAlong γ).map (((dkInverse K).obj E').δ i) := fun _ => rfl
  have hfac : ∀ n, (objX U n).Factors (φ n) := by
    intro n
    cases n with
    | zero => exact Subobject.top_factors _
    | succ n =>
      refine (Subobject.finset_inf_factors _).2 fun i _ => kernelSubobject_factors _ _ ?_
      rw [hU, Category.assoc, ← Functor.map_comp, dkGenerator_δ_succ, Functor.map_zero,
        comp_zero]
  let χ : E ⟶ (normalizedMooreComplex (ModuleCat.{u} T)).obj U :=
    { f := fun n => (objX U n).factorThru (φ n) (hfac n)
      comm' := fun i j hij => by
        obtain rfl : i = j + 1 := hij.symm
        refine (cancel_mono (objX U j).arrow).1 ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) (arrow_normalizedMooreComplex_d U j)).trans ?_
        refine ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ U.δ 0) (Subobject.factorThru_arrow _ _ _))).trans ?_
        refine Eq.trans ?_ ((congrArg (E.d (j + 1) j ≫ ·)
          (Subobject.factorThru_arrow _ _ (hfac j))).symm.trans (Category.assoc _ _ _).symm)
        simp only [φ, hU]
        rw [Category.assoc, ← Functor.map_comp, dkGenerator_δ_zero, Functor.map_comp,
          ← Category.assoc, hψ, Category.assoc] }
  refine ⟨(suspendedAdjunction.homEquiv _ _).symm χ, fun n => ?_⟩
  have h := Equiv.apply_symm_apply (suspendedAdjunction.homEquiv E U) χ
  rw [Adjunction.homEquiv_unit] at h
  refine Eq.trans ?_ (Subobject.factorThru_arrow _ _ (hfac n))
  refine Eq.trans ?_ (congrArg (fun m => HomologicalComplex.Hom.f m n ≫ (objX U n).arrow) h)
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  exact (congr($(normalizedMooreComplex_map_arrow_degree _ n)
    (((suspendedAdjunction.unit.app E).f n).hom v))).symm

/-- Extensions of semilinear maps that agree with maps of complexes commute with them. -/
theorem semilinearLift_comm {E F : ChainComplex (ModuleCat.{u} T) ℕ}
    {E' F' : ChainComplex (ModuleCat.{u} K) ℕ} {g : E ⟶ F} {g' : E' ⟶ F'}
    {ψ : ∀ n, E.X n ⟶ (scalarsAlong γ).obj (E'.X n)}
    {χ : ∀ n, F.X n ⟶ (scalarsAlong γ).obj (F'.X n)}
    {α : (dkInverse T).obj E ⟶ (dkInverse K).obj E' ⋙ scalarsAlong γ}
    {β : (dkInverse T).obj F ⟶ (dkInverse K).obj F' ⋙ scalarsAlong γ}
    (hα : ∀ n, dkGenerator E n ≫ α.app _ = ψ n ≫ (scalarsAlong γ).map (dkGenerator E' n))
    (hβ : ∀ n, dkGenerator F n ≫ β.app _ = χ n ≫ (scalarsAlong γ).map (dkGenerator F' n))
    (h : ∀ n, g.f n ≫ χ n = ψ n ≫ (scalarsAlong γ).map (g'.f n)) :
    (dkInverse T).map g ≫ β =
      α ≫ Functor.whiskerRight ((dkInverse K).map g') (scalarsAlong γ) := by
  refine dk_hom_ext fun n => ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β.app _)
    (dkGenerator_naturality g n)).trans ((Category.assoc _ _ _).trans ?_))
  rw [hβ, reassoc_of% h, ← Functor.map_comp, ← dkGenerator_naturality g' n, Functor.map_comp,
    reassoc_of% hα]

attribute [local instance] DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

/-- The map of square-zero extensions of a semilinear map. -/
def semilinearExtension {M : ModuleCat.{u} T} {N : ModuleCat.{u} K}
    (α : M ⟶ (scalarsAlong γ).obj N) :
    (DerivedGeometry.squareZeroOfModule T).obj M ⟶
      (DerivedGeometry.squareZeroOfModule K).obj N :=
  CommAlgCat.ofHom
    { toFun := fun x => (γ.hom x.fst, α.hom x.snd)
      map_one' := Prod.ext (map_one γ.hom) (map_zero α.hom)
      map_mul' := fun _ _ => Prod.ext (map_mul γ.hom _ _)
        ((map_add α.hom _ _).trans (congrArg₂ (· + ·) (α.hom.map_smul _ _) (α.hom.map_smul _ _)))
      map_zero' := Prod.ext (map_zero γ.hom) (map_zero α.hom)
      map_add' := fun _ _ => Prod.ext (map_add γ.hom _ _) (map_add α.hom _ _)
      commutes' := fun r => Prod.ext (γ.hom.commutes r) (map_zero α.hom) }

/-- The map of square-zero extensions is `(t, x) ↦ (γ t, α x)`. -/
theorem semilinearExtension_apply {M : ModuleCat.{u} T} {N : ModuleCat.{u} K}
    (α : M ⟶ (scalarsAlong γ).obj N) (x : TrivSqZeroExt T M) :
    (semilinearExtension α).hom x = (γ.hom x.fst, α.hom x.snd) :=
  rfl

/-- **The maps of square-zero extensions of a semilinear map of simplicial modules.** -/
def semilinearExtensions {X : SimplicialObject (ModuleCat.{u} T)}
    {Y : SimplicialObject (ModuleCat.{u} K)} (α : X ⟶ Y ⋙ scalarsAlong γ) :
    X ⋙ DerivedGeometry.squareZeroOfModule T ⟶ Y ⋙ DerivedGeometry.squareZeroOfModule K where
  app d := semilinearExtension (α.app d)
  naturality d d' θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    refine Eq.trans (b := (γ.hom x.fst, (α.app d').hom ((X.map θ).hom x.snd))) ?_ ?_
    · exact (semilinearExtension_apply (α.app d') _).trans (Prod.ext
        (congrArg γ.hom (TrivSqZeroExt.fst_map _ x))
        (congrArg (α.app d').hom (TrivSqZeroExt.snd_map _ x)))
    · exact Prod.ext
        (TrivSqZeroExt.fst_map (Y.map θ).hom ((semilinearExtension (α.app d)).hom x)).symm
        ((congr($(α.naturality θ) x.snd)).trans
          (TrivSqZeroExt.snd_map (Y.map θ).hom ((semilinearExtension (α.app d)).hom x)).symm)

/-- A square of semilinear maps gives one of square-zero extensions. -/
theorem semilinearExtensions_comm {X X' : SimplicialObject (ModuleCat.{u} T)}
    {Y Y' : SimplicialObject (ModuleCat.{u} K)} {g : X ⟶ X'} {g' : Y ⟶ Y'}
    {α : X ⟶ Y ⋙ scalarsAlong γ} {β : X' ⟶ Y' ⋙ scalarsAlong γ}
    (h : g ≫ β = α ≫ Functor.whiskerRight g' (scalarsAlong γ)) :
    Functor.whiskerRight g (DerivedGeometry.squareZeroOfModule T) ≫ semilinearExtensions β =
      semilinearExtensions α ≫
        Functor.whiskerRight g' (DerivedGeometry.squareZeroOfModule K) := by
  refine NatTrans.ext (funext fun d => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  refine Eq.trans (b := (γ.hom x.fst, (β.app d).hom ((g.app d).hom x.snd))) ?_ ?_
  · exact (semilinearExtension_apply (β.app d) _).trans (Prod.ext
      (congrArg γ.hom (TrivSqZeroExt.fst_map _ x))
      (congrArg (β.app d).hom (TrivSqZeroExt.snd_map _ x)))
  · exact Prod.ext
      (TrivSqZeroExt.fst_map (g'.app d).hom ((semilinearExtension (α.app d)).hom x)).symm
      ((congr(($h).app d x.snd)).trans
        (TrivSqZeroExt.snd_map (g'.app d).hom ((semilinearExtension (α.app d)).hom x)).symm)

/-- They commute with the augmentations. -/
theorem semilinearExtensions_augmentation {X : SimplicialObject (ModuleCat.{u} T)}
    {Y : SimplicialObject (ModuleCat.{u} K)} (α : X ⟶ Y ⋙ scalarsAlong γ) :
    semilinearExtensions α ≫ (DerivedGeometry.simplicialAugmentation K).app Y =
      (DerivedGeometry.simplicialAugmentation T).app X ≫ (Functor.const _).map γ :=
  NatTrans.ext (funext fun _ => CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

end LanglandsSpectral

end
