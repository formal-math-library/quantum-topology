import Canon.Lemmas.InfinityCat.NerveAsSmall
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedChains
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan

/-!
# The squares of paths of simplicial modules

A simplicial module is the fibre, at zero, of the paths on the delooping of its normalised chains.
This gives a natural pullback square with a surjective leg, whose end is the delooping and whose
feet are contractible.

## Main definitions

* `LanglandsSpectral.deloopedModules`, `LanglandsSpectral.pathModules`.
* `LanglandsSpectral.moduleSquares`: the squares.

## Main results

* `LanglandsSpectral.isPullback_moduleSquare`, `LanglandsSpectral.surjective_moduleSquare`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite DerivedGeometry
open scoped ZeroObject

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] (K : CommAlgCat.{u} k)

/-- The delooping of a complex, as a simplicial module. -/
abbrev deloopedModules : ChainComplex (ModuleCat.{u} K) ℤ ⥤ SimplicialObject (ModuleCat.{u} K) :=
  deloopedChains ⋙ (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).inverse

/-- The paths of a complex, as a simplicial module. -/
abbrev pathModules : ChainComplex (ModuleCat.{u} K) ℤ ⥤ SimplicialObject (ModuleCat.{u} K) :=
  pathChains ⋙ (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).inverse

variable {K}

/-- A degree of the normalised chains in natural degrees. -/
abbrev chainsIso (M : SimplicialObject (ModuleCat.{u} K)) (n : ℕ) :
    ((normalisedChains K).obj M).X (n : ℤ) ≅
      ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K)).obj M).X n :=
  HomologicalComplex.extendXIso _ natDegrees (rfl : natDegrees.f n = (n : ℤ))

/-- The inclusion of a degree in the paths. -/
def pathInl (E : ChainComplex (ModuleCat.{u} K) ℤ) (n : ℕ) :
    E.X ((n + 1 : ℕ) : ℤ) ⟶ pathX E (n + 1) :=
  ModuleCat.ofHom (LinearMap.inl K _ _)

/-- The components of the start of the paths. -/
def pathStartF (M : SimplicialObject (ModuleCat.{u} K)) (n : ℕ) :
    ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K)).obj M).X n ⟶
      pathX ((normalisedChains K).obj M) n :=
  match n with
  | 0 => (chainsIso M 0).inv
  | n + 1 => (chainsIso M (n + 1)).inv ≫ pathInl _ n

/-- The differential of the normalised chains in natural degrees. -/
theorem chainsIso_inv_d (M : SimplicialObject (ModuleCat.{u} K)) (n : ℕ) :
    (chainsIso M (n + 1)).inv ≫ ((normalisedChains K).obj M).d ((n + 1 : ℕ) : ℤ) (n : ℤ) =
      ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K)).obj M).d (n + 1) n ≫
        (chainsIso M n).inv := by
  refine (congrArg ((chainsIso M (n + 1)).inv ≫ ·)
    (HomologicalComplex.extend_d_eq _ natDegrees rfl rfl)).trans ?_
  exact Iso.inv_hom_id_assoc _ _

/-- The start of the paths of the normalised chains. -/
def pathStart : AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K) ⟶
    normalisedChains K ⋙ pathChains where
  app M :=
    { f := pathStartF M
      comm' := fun i j hij => by
        obtain rfl : i = j + 1 := hij.symm
        refine (congrArg (pathStartF M (j + 1) ≫ ·) (deloopPathObj_d _ j)).trans ?_
        cases j with
        | zero =>
          refine Eq.trans ?_ (chainsIso_inv_d M 0)
          refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
          exact add_zero _
        | succ j =>
          change _ = _ ≫ (chainsIso M (j + 1)).inv ≫ pathInl _ j
          rw [← reassoc_of% chainsIso_inv_d M (j + 1)]
          refine ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext (add_zero _) ?_)
          exact neg_eq_zero.2 (map_zero (((normalisedChains K).obj M).d ((j + 1 : ℕ) : ℤ)
            (j : ℤ)).hom) }
  naturality {M M'} φ := by
    ext n : 1
    have h : (chainsIso M n).inv ≫ ((normalisedChains K).map φ).f (n : ℤ) =
        ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K)).map φ).f n ≫
          (chainsIso M' n).inv := by
      refine (congrArg ((chainsIso M n).inv ≫ ·)
        (HomologicalComplex.extendMap_f _ natDegrees rfl)).trans ?_
      exact Iso.inv_hom_id_assoc _ _
    cases n with
    | zero => exact h.symm
    | succ n =>
      change ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{u} K)).map φ).f (n + 1) ≫
          (chainsIso M' (n + 1)).inv ≫ pathInl _ n =
        ((chainsIso M (n + 1)).inv ≫ pathInl _ n) ≫
          pathMapF ((normalisedChains K).map φ) (n + 1)
      rw [← reassoc_of% h]
      exact ModuleCat.hom_ext (LinearMap.ext fun x => Prod.ext rfl
        (map_zero (((normalisedChains K).map φ).f (n : ℤ)).hom).symm)

/-- The normalised chains have no cycles of negative degree. -/
theorem lowCycles_normalisedChains (M : SimplicialObject (ModuleCat.{u} K))
    (x : deloopX ((normalisedChains K).obj M) 0) : x = 0 := by
  refine Subtype.ext ?_
  have h : IsZero (((normalisedChains K).obj M).X (-1)) :=
    HomologicalComplex.isZero_extend_X _ natDegrees (-1) fun i hi => by
      change (i : ℤ) = -1 at hi
      omega
  have := ModuleCat.subsingleton_of_isZero h
  exact Subsingleton.elim _ _

/-- The start of the paths ends at zero. -/
theorem pathStart_comp_pathEnd :
    pathStart (K := K) ≫ Functor.whiskerLeft (normalisedChains K) pathEnd = 0 := by
  ext M n : 3
  cases n with
  | zero => exact ModuleCat.hom_ext (LinearMap.ext fun x => lowCycles_normalisedChains M _)
  | succ n => exact ModuleCat.hom_ext (LinearMap.ext fun x => rfl)

/-- An injective map onto the kernel of the next makes a pullback over zero. -/
theorem isPullback_of_injective_of_exact {A B C Z : ModuleCat.{u} K} (f : A ⟶ B) (g : B ⟶ C)
    (l : A ⟶ Z) (r : Z ⟶ C) (hz : IsZero Z) (w : f ≫ g = l ≫ r) (hf : Function.Injective f.hom)
    (hex : ∀ x, g.hom x = 0 → ∃ a, f.hom a = x) : IsPullback f l g r := by
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w (fun s => ModuleCat.ofHom
    ((LinearEquiv.ofInjective f.hom hf).symm.toLinearMap.comp
      (s.fst.hom.codRestrict _ fun x => ?_))) (fun s => ?_) (fun s => hz.eq_of_tgt _ _)
    (fun s m hm _ => ?_)⟩⟩
  · obtain ⟨a, ha⟩ := hex (s.fst.hom x) (by
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom s.condition) x
      have := ModuleCat.subsingleton_of_isZero hz
      change g.hom (s.fst.hom x) = r.hom (s.snd.hom x) at h
      rw [h, Subsingleton.elim (s.snd.hom x) 0, map_zero])
    exact ⟨a, ha⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact LinearEquiv.ofInjective_symm_apply (h := hf) _ _
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => hf ?_)
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hm) x).trans
      (LinearEquiv.ofInjective_symm_apply (h := hf) _ ⟨s.fst.hom x, _⟩).symm

/-- **The normalised chains are the fibre of the end of the paths.** -/
theorem isPullback_pathStart (M : SimplicialObject (ModuleCat.{u} K)) :
    IsPullback ((pathStart (K := K)).app M) 0 (pathEnd.app ((normalisedChains K).obj M))
      (0 : (0 : ChainComplex (ModuleCat.{u} K) ℕ) ⟶ _) := by
  have w : (pathStart (K := K)).app M ≫ pathEnd.app ((normalisedChains K).obj M) =
      (0 : _ ⟶ (0 : ChainComplex (ModuleCat.{u} K) ℕ)) ≫ (0 : _ ⟶ _) := by
    rw [zero_comp]
    exact congrArg (fun α => α.app M) (pathStart_comp_pathEnd (K := K))
  refine ⟨⟨w⟩, ⟨HomologicalComplex.isLimitOfEval _ _ fun n => ?_⟩⟩
  refine (isLimitMapConePullbackConeEquiv (HomologicalComplex.eval _ _ n) w).symm ?_
  refine IsPullback.isLimit ?_
  have hz : IsZero ((0 : ChainComplex (ModuleCat.{u} K) ℕ).X n) :=
    Functor.map_isZero (HomologicalComplex.eval _ _ n) (isZero_zero _)
  refine isPullback_of_injective_of_exact _ _ _ _ hz
    (congrArg (fun f => HomologicalComplex.Hom.f f n) w) ?_ ?_
  all_goals cases n with
  | zero =>
    first
    | exact (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono (chainsIso M 0).inv))
    | exact fun x _ => ⟨(chainsIso M 0).hom x, (chainsIso M 0).hom_inv_id_apply x⟩
  | succ n => ?_
  · exact fun x y h => (ModuleCat.mono_iff_injective _).1
      (inferInstanceAs (Mono (chainsIso M (n + 1)).inv)) (congrArg Prod.fst h)
  · intro x hx
    obtain ⟨x, y⟩ := (x : ((normalisedChains K).obj M).X ((n + 1 : ℕ) : ℤ) ×
      ((normalisedChains K).obj M).X (n : ℤ))
    refine ⟨(chainsIso M (n + 1)).hom x, Prod.ext ((chainsIso M (n + 1)).hom_inv_id_apply x) ?_⟩
    exact hx.symm

variable (K)

/-- The natural cospan of the squares: the paths and zero over the delooping. -/
abbrev squaresCospan : WalkingCospan ⥤
    (SimplicialObject (ModuleCat.{u} K) ⥤ SimplicialObject (ModuleCat.{u} K)) :=
  cospan (Functor.whiskerLeft (normalisedChains K)
      (Functor.whiskerRight pathEnd
        (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).inverse))
    (0 : 0 ⟶ normalisedChains K ⋙ deloopedModules K)

/-- The natural map of a simplicial module to the paths. -/
def squaresStart : 𝟭 (SimplicialObject (ModuleCat.{u} K)) ⟶ normalisedChains K ⋙ pathModules K :=
  (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).unitIso.hom ≫
    Functor.whiskerRight (pathStart (K := K))
      (CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)).inverse

/-- It ends at zero. -/
theorem squaresStart_end :
    squaresStart K ≫ (squaresCospan K).map WalkingCospan.Hom.inl = 0 := by
  rw [cospan_map_inl]
  ext M : 2
  let e := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)
  have h₀ : (pathStart (K := K)).app M ≫ pathEnd.app ((normalisedChains K).obj M) = 0 :=
    congrArg (fun α => α.app M) (pathStart_comp_pathEnd (K := K))
  have h : e.inverse.map ((pathStart (K := K)).app M) ≫
      e.inverse.map (pathEnd.app ((normalisedChains K).obj M)) = 0 := by
    rw [← Functor.map_comp, h₀, Functor.map_zero]
  exact (Category.assoc (e.unitIso.hom.app M) (e.inverse.map ((pathStart (K := K)).app M))
    (e.inverse.map (pathEnd.app ((normalisedChains K).obj M)))).trans
      ((congrArg (e.unitIso.hom.app M ≫ ·) h).trans comp_zero)

/-- **The squares of paths**, natural in the simplicial module. -/
def moduleSquares : WithInitial WalkingCospan ⥤
    (SimplicialObject (ModuleCat.{u} K) ⥤ SimplicialObject (ModuleCat.{u} K)) :=
  WithInitial.lift (squaresCospan K)
    (fun c => match c with
      | WalkingCospan.left => squaresStart K
      | WalkingCospan.right => 0
      | WalkingCospan.one => 0)
    (by
      rintro _ _ (⟨⟩ | _ | _)
      · exact (congrArg (_ ≫ ·) ((squaresCospan K).map_id _)).trans (Category.comp_id _)
      · exact squaresStart_end K
      · exact zero_comp)

variable {K}

/-- **The squares are pullbacks.** -/
theorem isPullback_moduleSquare (M : SimplicialObject (ModuleCat.{u} K)) :
    IsPullback (((moduleSquares K).flip.obj M).map (WithInitial.homTo WalkingCospan.left))
      (((moduleSquares K).flip.obj M).map (WithInitial.homTo WalkingCospan.right))
      (((moduleSquares K).flip.obj M).map (WithInitial.incl.map WalkingCospan.Hom.inl))
      (((moduleSquares K).flip.obj M).map (WithInitial.incl.map WalkingCospan.Hom.inr)) := by
  let e := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)
  have h := (isPullback_pathStart M).map e.inverse
  have hz : IsZero (((moduleSquares K).flip.obj M).obj
      (WithInitial.incl.obj WalkingCospan.right)) :=
    (Functor.isZero_iff (0 : SimplicialObject (ModuleCat.{u} K) ⥤
      SimplicialObject (ModuleCat.{u} K))).1 (isZero_zero _) M
  refine h.of_iso (e.unitIso.app M).symm (Iso.refl _) ((Functor.map_isZero e.inverse
    (isZero_zero _)).iso hz) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans ((e.unitIso.app M).inv_hom_id_assoc _).symm
  · exact hz.eq_of_tgt _ _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact ((Functor.map_isZero e.inverse (isZero_zero _)).eq_of_src _ _)

/-- **The paths map onto the delooping.** -/
theorem surjective_moduleSquare (M : SimplicialObject (ModuleCat.{u} K)) (n : SimplexCategoryᵒᵖ) :
    Function.Surjective
      ((((moduleSquares K).flip.obj M).map (WithInitial.incl.map
        WalkingCospan.Hom.inl)).app n) := by
  let e := CategoryTheory.Abelian.DoldKan.equivalence (A := ModuleCat.{u} K)
  have : Epi (pathEnd.app ((normalisedChains K).obj M)) := by
    refine HomologicalComplex.epi_of_epi_f _ fun i => ?_
    rw [ModuleCat.epi_iff_surjective]
    cases i with
    | zero => exact fun x => ⟨0, (map_zero _).trans (lowCycles_normalisedChains M x).symm⟩
    | succ i => exact fun x => ⟨((0 : ((normalisedChains K).obj M).X ((i + 1 : ℕ) : ℤ)), x), rfl⟩
  have : Epi ((e.inverse.map (pathEnd.app ((normalisedChains K).obj M))).app n) :=
    inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 this

end LanglandsSpectral

end
