import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.BimodulePair

/-!
# The active morphisms into the bar construction

The bar construction `[a] ↦ [a + 2]` receives an active morphism from `[1]` at every object.  These
form a natural transformation, along which the families `(M, A, …, A, N)` of a pair of modules are
tensored.

## Main definitions and results

* `InfinityCat.barToCorolla`: the active morphisms into the bar construction.
* `InfinityCat.isDeltaAlg_bimodulePair_of_pullback`: the pair of bimodules of an object of
  `Mod_A(C)^⊗` over `⟨2⟩` is an algebra over the cellular objects over `[2]`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- The pair of modules is an algebra over the cellular objects over `[2]`. -/
theorem isDeltaAlg_bimodulePair_of_pullback {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌) :
    IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (Limits.pullback.fst (NDelta.cut.{u} 1) q)
      (bimodulePair q A X) := by
  refine ⟨Limits.pullback.lift_fst _ _ _, fun e _ hi => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _).flip ?_
  have hmap : (Limits.pullback.snd (NDelta.cut.{u} 1) q).app _ ((bimodulePair q A X).app _ e) =
      X.1.1.map.app _ ((bimodulePairShape q A X).app _ e) :=
    congrArg (fun φ : NDelta.cellOver.{u} DeltaN.two ⟶ C => φ.app _ e)
      (Limits.pullback.lift_snd _ _ _)
  rw [hmap]
  refine X.1.1.map_inert (stdSimplex.obj₀Equiv.symm 0) _
    (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => Subsingleton.elim (α := Fin 1) _ _)))) fun j => ?_
  exact DeltaN.existsUnique_cut_map_eq_some_of_isInert hi j

/-- The active morphism into an object of the bar construction. -/
def barActive (m : ℕ) : (⦋1⦌ : SimplexCategory) ⟶ ⦋m + 2⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ if i = 0 then 0 else Fin.last _, fun i j h ↦ by
    change (if i = 0 then (0 : Fin (m + 3)) else Fin.last _) ≤ if j = 0 then 0 else Fin.last _
    split_ifs with hi hj hj
    · exact le_rfl
    · exact Fin.zero_le _
    · exact absurd (le_antisymm (hj ▸ h) (Fin.zero_le _)) hi
    · exact le_rfl⟩

/-- It is active. -/
theorem isActiveMap_barActive (m : ℕ) : IsActiveMap (barActive m) :=
  ⟨rfl, rfl⟩

/-- The bar construction with the active morphisms from `[1]`. -/
def barToCorolla :
    DeltaN.bar.{u}.op ⋙ ((DeltaN.cellular.{u} DeltaN.two).ι ⋙
      Over.forget (DeltaN.of.{u} DeltaN.two)).op ⟶
        (Functor.const (DeltaN.{u} 1)ᵒᵖ).obj (op (DeltaN.corolla.{u} 1)) where
  app X := (show DeltaN.corolla.{u} 1 ⟶ DeltaN.of fun _ ↦ ⦋(X.unop.shape 0).len + 2⦌ from
    fun _ ↦ barActive _).op
  naturality {X Y} f := by
    refine Quiver.Hom.unop_inj (funext fun k ↦ SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ ?_)))
    change DeltaN.barFun (f.unop 0).toOrderHom ((barActive _).toOrderHom i) =
      (barActive _).toOrderHom i
    change DeltaN.barFun _ (if i = 0 then 0 else Fin.last _) = if i = 0 then 0 else Fin.last _
    split_ifs with hi
    · rfl
    · rw [← Fin.succ_last]
      exact DeltaN.barFun_last _

/-- Maps of pointed sets onto a point that forget nothing agree. -/
theorem heq_of_ne_none {a b a' b' : FinPtd.{u}} (g : a ⟶ b) (g' : a' ⟶ b') (ha : a = a')
    (hb : b = b') (h1 : b.card = 1) (hg : ∀ i, g i ≠ none) (hg' : ∀ i, g' i ≠ none) :
    HEq g g' := by
  subst ha hb
  refine heq_of_eq (funext fun i ↦ ?_)
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (hg i)
  obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 (hg' i)
  have : Subsingleton (Fin b.card) := h1 ▸ inferInstance
  rw [hz, hz', Subsingleton.elim z z']

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- The objects under the bar construction in the base. -/
abbrev barShape : (DeltaN.{u} 1)ᵒᵖ ⥤ (DeltaN.{u} 1)ᵒᵖ :=
  DeltaN.bar.{u}.op ⋙ ((DeltaN.cellular.{u} DeltaN.two).ι ⋙
    Over.forget (DeltaN.of.{u} DeltaN.two)).op

/-- The bar construction of a pair of modules lies over the bar construction. -/
theorem bar_bimodulePair_fst
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌) :
    NDelta.bar.{u} ≫ bimodulePair q A X ≫ Limits.pullback.fst (NDelta.cut.{u} 1) q =
      nerveMap barShape :=
  (congrArg (NDelta.bar.{u} ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans rfl

end InfinityCat
