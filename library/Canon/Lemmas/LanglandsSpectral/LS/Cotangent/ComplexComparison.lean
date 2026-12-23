import Canon.Lemmas.HigherCat.FibrewiseComparison
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComplexLocality
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FormalFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LocalityAlong
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LoopClosedFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.SquareFibres

/-!
# Comparing left fibrations that are local over complexes

A map of left fibrations local over complexes is a weak equivalence over every connective complex
without differential when it is one over a module in degree minus one, is bijective on components
over those complexes and their fibres in high degrees are connected.  The homotopy fibre at a
section is local again, its fibres over connective families are connected and closed under loops,
so they are contractible; the general case follows by looping twice.

## Main results

* `LanglandsSpectral.IsLocalOverComplexes.pathFibreProduct`.
* `LanglandsSpectral.IsLocalOverComplexes.isWeakEquivalence_overFibreMap_connective`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra InfinityCat InfinityCat.mapOver DerivedGeometry
open scoped SSet.modelCategoryQuillen

namespace LanglandsSpectral

/-- A map to a connected Kan complex with a weakly contractible homotopy fibre is a weak
equivalence. -/
theorem isWeakEquivalence_of_connected_of_hoFibre {X Y : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [Subsingleton (π₀ Y)] (f : X ⟶ Y) (b : Δ[0] ⟶ Y)
    (h : HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback f b))) :
    HigherCat.IsWeakEquivalence f := by
  have := HigherCat.fibration_hoPullback_snd f (𝟙 Y)
  have hsnd : HigherCat.IsWeakEquivalence (HigherCat.hoPullback.snd f (𝟙 Y)) := by
    refine SSet.leftFibrations.isWeakEquivalence_of_fibres
      (HigherCat.leftFibrations_of_fibration (HigherCat.hoPullback.snd f (𝟙 Y)))
      (HigherCat.leftFibrations_of_fibration (𝟙 Y)) _ (Category.comp_id _) fun y => ?_
    let c : Δ[0] ⟶ Y := SSet.const y
    have hc : HigherCat.IsWeakEquivalence (HigherCat.hoPullback.snd f c) :=
      HigherCat.IsWeakEquivalence.of_comp_right HigherCat.isWeakEquivalence_toUnit_stdSimplex_zero
        ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr
          (HigherCat.isWeakEquivalence_toUnit_hoPullback_congr f (Subsingleton.elim _ _) h))
    have sq := HigherCat.isPullback_hoPullback_map_snd_of_eq c f (𝟙 Y) (g' := c) (by simp)
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (HigherCat.isWeakEquivalence_of_isIso (pullback.snd (𝟙 Y) c)) ?_
    rw [SSet.pullbackFibreMap_snd]
    refine (HigherCat.isWeakEquivalence_of_isIso sq.isoPullback.hom).of_comp_left ?_
    rwa [sq.isoPullback_hom_snd]
  exact (congrArg HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift_snd _)).mp
    ((HigherCat.isWeakEquivalence_hoPullback_lift_id f).comp hsnd)

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {F G : Over (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})}

/-- An acyclic complex has a weakly contractible fibre. -/
theorem IsLocalOverComplexes.isWeakEquivalence_toUnit_of_exactAt (hF : IsLocalOverComplexes F)
    {E : ChainComplex (ModuleCat.{u} K) ℤ} (hE : ∀ n, E.ExactAt n) :
    HigherCat.IsWeakEquivalence (toUnit (objectFibre F E)) := by
  have hsub : ∀ _ : ℤ, Subsingleton (ModuleCat.of K PUnit.{u + 1}) := fun _ =>
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  have hZ := isZero_zeroDiffComplex hsub
  refine (hF.isWeakEquivalence_toUnit_iff
    (0 : E ⟶ zeroDiffComplex fun _ => ModuleCat.of K PUnit.{u + 1}) ?_).2 (hF.zero hZ)
  exact ⟨fun n => (quasiIsoAt_iff_exactAt _ n (hE n)).2
    (HomologicalComplex.ExactAt.of_isZero ((ModuleCat.isZero_of_iff_subsingleton).2 (hsub n)))⟩

/-- A left fibration local over complexes has a section. -/
theorem IsLocalOverComplexes.exists_section (hF : IsLocalOverComplexes F) :
    Nonempty (Over.mk (𝟙 (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})) ⟶ F) := by
  have hZ := isZero_zeroDiffComplex (V := fun _ => ModuleCat.of K PUnit.{u + 1}) fun _ =>
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  obtain ⟨c, -⟩ := (hF.zero hZ).bijective_mapπ₀.2
    (π₀.mk (SSet.yonedaEquiv (toUnit (Δ[0] : SSet.{u + 1}))))
  obtain ⟨y, rfl⟩ := π₀.mk_surjective c
  have : HasLiftingProperty (SSet.yonedaEquiv.symm (objectVertex
      (zeroDiffComplex fun _ : ℤ => ModuleCat.of K PUnit.{u + 1}))) F.hom :=
    sectionArrows.leftAnodyne_vertex_of_isInitial hZ.isInitial F.hom hF.leftFibration
  have sq : CommSq (SSet.yonedaEquiv.symm ((pullback.fst _ _ : _ ⟶ F.left).app _ y))
      (SSet.yonedaEquiv.symm (objectVertex
        (zeroDiffComplex fun _ : ℤ => ModuleCat.of K PUnit.{u + 1}))) F.hom (𝟙 _) :=
    ⟨by rw [SSet.yonedaEquiv_symm_comp, Category.comp_id, hom_app_fst]⟩
  exact ⟨Over.homMk sq.lift sq.fac_right⟩

/-- The fibre of the homotopy fibre at a section is the homotopy fibre of the fibres. -/
theorem exists_isWeakEquivalence_fibre_hoFibre (hF : leftFibrations F.hom)
    (hG : leftFibrations G.hom) (g : F ⟶ G)
    (t : Over.mk (𝟙 (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})) ⟶ G)
    (E : ChainComplex (ModuleCat.{u} K) ℤ) :
    ∃ φ : objectFibre (InfinityCat.pathFibreProduct g t) E ⟶
        HigherCat.hoPullback (overFibreMap g (objectVertex E)) (sectionPointAt t (objectVertex E)),
      HigherCat.IsWeakEquivalence φ := by
  let B : SSet.{u + 1} := nerve (ChainComplex (ModuleCat.{u} K) ℤ)
  let b : B _⦋0⦌ := objectVertex E
  have hid : leftFibrations (Over.mk (𝟙 B)).hom := (SSet.leftHornInclusions.rlp).id_mem _
  have := kanComplex_fibre_of_leftFibration hF b
  have := kanComplex_fibre_of_leftFibration hG b
  have := kanComplex_fibre_of_leftFibration hid b
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have : IsIso (pullback.snd (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 B) _))
  have e : overFibreMap t b ≫ 𝟙 _ =
      pullback.snd (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b) ≫ sectionPointAt t b := by
    rw [Category.comp_id]
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, overFibreMap, SSet.pullbackFibreMap_fst, sectionPointAt,
      pullback.lift_fst, ← Category.assoc, ← pullback.condition]
    · rfl
    · exact Over.w t
  exact ⟨_, (HigherCat.isWeakEquivalence_of_isIso
    (pathFibreProduct.toFibreHoPullback g t b)).comp
      (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
        (HigherCat.isWeakEquivalence_id _)
        (HigherCat.isWeakEquivalence_of_isIso
          (pullback.snd (Over.mk (𝟙 B)).hom (SSet.const (X := Δ[0]) b)))
        (HigherCat.isWeakEquivalence_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm) e)⟩

/-- Over a weak equivalence of fibres the homotopy fibre is contractible. -/
theorem isWeakEquivalence_toUnit_hoFibre_of_isWeakEquivalence (hF : leftFibrations F.hom)
    (hG : leftFibrations G.hom) (g : F ⟶ G)
    (t : Over.mk (𝟙 (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})) ⟶ G)
    {E : ChainComplex (ModuleCat.{u} K) ℤ}
    (h : HigherCat.IsWeakEquivalence (overFibreMap g (objectVertex E))) :
    HigherCat.IsWeakEquivalence (toUnit (objectFibre (InfinityCat.pathFibreProduct g t) E)) := by
  obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_fibre_hoFibre hF hG g t E
  have := kanComplex_fibre_of_leftFibration hF (objectVertex E)
  have := kanComplex_fibre_of_leftFibration hG (objectVertex E)
  refine (HigherCat.isWeakEquivalence_toUnit_iff hφ).2 ?_
  have := HigherCat.isWeakEquivalence_toUnit_hoFiber_of_isWeakEquivalence h
    (SSet.yonedaEquiv (sectionPointAt t (objectVertex E)))
  rwa [HigherCat.hoFiber, HigherCat.const_yonedaEquiv] at this

/-- **The homotopy fibre of a map at a section is local over complexes.** -/
theorem IsLocalOverComplexes.pathFibreProduct (hF : IsLocalOverComplexes F)
    (hG : IsLocalOverComplexes G) (g : F ⟶ G)
    (t : Over.mk (𝟙 (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})) ⟶ G) :
    IsLocalOverComplexes (InfinityCat.pathFibreProduct g t) := by
  have hid : leftFibrations (Over.mk (𝟙 (nerve (ChainComplex (ModuleCat.{u} K) ℤ) :
      SSet.{u + 1}))).hom := (SSet.leftHornInclusions.rlp).id_mem _
  refine ⟨pathFibreProduct.leftFibrations_hom g t hF.leftFibration hid hG.leftFibration,
    fun f hf => ?_, fun {S} hS => ?_, fun {Z} hZ => ?_⟩
  · exact isLocalAlong_pathFibreProduct _ g t hF.leftFibration hid hG.leftFibration
      (hF.inverts f hf) (isLocalAlong_base _) (hG.inverts f hf)
  · have : Mono cospanShape.{u} := mono_cospanShape
    have : Mono (Over.homMk cospanShape rfl :
        Over.mk (cospanShape ≫ chainsDiagram S) ⟶ Over.mk (chainsDiagram S)).left := this
    exact isLocalAlong_pathFibreProduct _ g t hF.leftFibration hid hG.leftFibration
      (hF.square hS) (isLocalAlong_base _) (hG.square hS)
  · exact isWeakEquivalence_toUnit_hoFibre_of_isWeakEquivalence hF.leftFibration hG.leftFibration
      g t (HigherCat.IsWeakEquivalence.of_comp_right (hG.zero hZ)
        ((congrArg HigherCat.IsWeakEquivalence (toUnit_unique _ _)).mpr (hF.zero hZ)))

variable (hF : IsLocalOverComplexes F) (hG : IsLocalOverComplexes G) (g : F ⟶ G)

include hF hG in
/-- A map bijective on components at both parts of a splitting is so at the whole. -/
theorem IsLocalOverComplexes.bijective_mapπ₀_of_split {U A B : ℤ → ModuleCat.{u} K}
    (l : ∀ n, U n ⟶ A n) (r : ∀ n, U n ⟶ B n)
    (h : ∀ n, Function.Bijective fun z => ((l n).hom z, (r n).hom z))
    (hA : Function.Bijective (mapπ₀ (overFibreMap g (objectVertex (zeroDiffComplex A)))))
    (hB : Function.Bijective (mapπ₀ (overFibreMap g (objectVertex (zeroDiffComplex B))))) :
    Function.Bijective (mapπ₀ (overFibreMap g (objectVertex (zeroDiffComplex U)))) := by
  have sF := hF.bijective_map_splitSquare l r h
  have sG := hG.bijective_map_splitSquare l r h
  let ν := componentsMap hF.leftFibration hG.leftFibration g
  refine (Function.Bijective.of_comp_iff' sG _).1 ?_
  refine (congrArg Function.Bijective (funext fun c => ?_)).mp ((hA.prodMap hB).comp sF)
  have h₁ := ConcreteCategory.congr_hom (ν.naturality (formalMap l)) c
  have h₂ := ConcreteCategory.congr_hom (ν.naturality (formalMap r)) c
  exact Prod.ext h₁ h₂

variable
  (hneg : ∀ A : ModuleCat.{u} K,
    HigherCat.IsWeakEquivalence (overFibreMap g (objectVertex (zeroDiffComplex (negOneFamily A)))))
  (hconn : ∀ V : ℕ → ModuleCat.{u} K, Function.Bijective
    (mapπ₀ (overFibreMap g (objectVertex (zeroDiffComplex (connectiveFamily V))))))

include hF hG hneg hconn

/-- Components over shifted families agree. -/
theorem IsLocalOverComplexes.bijective_mapπ₀_shifted (V : ℕ → ModuleCat.{u} K) :
    Function.Bijective (mapπ₀ (overFibreMap g
      (objectVertex (zeroDiffComplex (formalShift (connectiveFamily V)))))) :=
  hF.bijective_mapπ₀_of_split hG g (toTail V) (toNegOne V) (bijective_toTail_toNegOne V)
    (hconn _) (hneg (V 0)).bijective_mapπ₀

variable (hhigh : ∀ V : ℕ → ModuleCat.{u} K, Subsingleton (π₀ (objectFibre G
  (zeroDiffComplex (connectiveFamily (prependFamily (prependFamily V)))))))

/-- **The homotopy fibres over connective families are connected.** -/
theorem IsLocalOverComplexes.subsingleton_π₀_hoFibre
    (s : Over.mk (𝟙 (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})) ⟶ F)
    (V : ℕ → ModuleCat.{u} K) :
    Subsingleton (π₀ (objectFibre (InfinityCat.pathFibreProduct g (s ≫ g))
      (zeroDiffComplex (connectiveFamily V)))) := by
  let E := zeroDiffComplex (connectiveFamily V)
  obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_fibre_hoFibre hF.leftFibration hG.leftFibration g
    (s ≫ g) E
  have := kanComplex_fibre_of_leftFibration hF.leftFibration (objectVertex E)
  have := kanComplex_fibre_of_leftFibration hG.leftFibration (objectVertex E)
  let S := loopSquare (connectiveFamily V)
  have hcone := fun {W} (hW : IsLocalOverComplexes W) =>
    hW.isWeakEquivalence_toUnit_of_exactAt (exactAt_formalCone (connectiveFamily V))
  have hzero := fun {W} (hW : IsLocalOverComplexes W) => hW.zero
    (isZero_zeroDiffComplex (V := fun _ => ModuleCat.of K PUnit.{u + 1}) fun _ =>
      inferInstanceAs (Subsingleton PUnit.{u + 1}))
  have hS : IsExactComplexSquare S :=
    isExactComplexSquare_loopSquare _ (inferInstanceAs (Subsingleton PUnit.{u + 1}))
  have hsurj := surjective_mapπ₀_pathsMap_end (chainsDiagram_app_mk₀ S _)
    (chainsDiagram_app_mk₀ S _) (chainsDiagram_app_mk₀ S _) (chainsDiagram_app_mk₀ S _)
    hF.leftFibration (hF.square hS) (hcone hF) (hzero hF) hG.leftFibration (hG.square hS)
    (hcone hG) (hzero hG) s g (hF.bijective_mapπ₀_shifted hG g hneg hconn V).2
  have := HigherCat.subsingleton_π₀_hoPullback_self (overFibreMap g (objectVertex E))
    (sectionPointAt s (objectVertex E))
    (fun y hy => (hconn V).1 (by
      rw [mapπ₀_mk, mapπ₀_mk, ← SSet.yonedaEquiv_comp]
      exact hy))
    hsurj
  rw [sectionPointAt_overFibreMap] at this
  exact hφ.bijective_mapπ₀.1.subsingleton

/-- **The homotopy fibres over connective families are contractible.** -/
theorem IsLocalOverComplexes.isWeakEquivalence_toUnit_hoFibre
    (s : Over.mk (𝟙 (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})) ⟶ F)
    (V : ℕ → ModuleCat.{u} K) :
    HigherCat.IsWeakEquivalence (toUnit (objectFibre (InfinityCat.pathFibreProduct g (s ≫ g))
      (zeroDiffComplex (connectiveFamily V)))) := by
  have hH := hF.pathFibreProduct hG g (s ≫ g)
  let h : Over.mk (𝟙 (nerve (ChainComplex (ModuleCat.{u} K) ℤ) : SSet.{u + 1})) ⟶
      InfinityCat.pathFibreProduct g (s ≫ g) :=
    InfinityCat.pathFibreProduct.lift s (𝟙 _) (Category.id_comp _).symm
  have := fun b => kanComplex_fibre_of_leftFibration hH.leftFibration b
  refine isWeakEquivalence_toUnit_of_loops_closed
    (fun V : ℕ → ModuleCat.{u} K => objectFibre (InfinityCat.pathFibreProduct g (s ≫ g))
      (zeroDiffComplex (connectiveFamily V)))
    (hF.subsingleton_π₀_hoFibre hG g hneg hconn s) (fun W => ?_) V
  let T := splitSquare (toTail W) (toNegOne W)
  have hzero := hH.zero (isZero_zeroDiffComplex (V := fun _ => ModuleCat.of K PUnit.{u + 1})
    fun _ => inferInstanceAs (Subsingleton PUnit.{u + 1}))
  obtain ⟨ψ, hψ⟩ := exists_isWeakEquivalence_apex_leg (chainsDiagram_app_mk₀ T _)
    (chainsDiagram_app_mk₀ T _) (chainsDiagram_app_mk₀ T _) (chainsDiagram_app_mk₀ T _)
    hH.leftFibration
    (hH.square (isExactComplexSquare_splitSquare _ _ (bijective_toTail_toNegOne W))) hzero
    (isWeakEquivalence_toUnit_hoFibre_of_isWeakEquivalence hF.leftFibration hG.leftFibration g _
      (hneg (W 0)))
  let S := loopSquare (connectiveFamily W)
  obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_apex_loops (chainsDiagram_app_mk₀ S _)
    (chainsDiagram_app_mk₀ S _) (chainsDiagram_app_mk₀ S _) (chainsDiagram_app_mk₀ S _)
    hH.leftFibration
    (hH.square (isExactComplexSquare_loopSquare _ (inferInstanceAs (Subsingleton PUnit.{u + 1}))))
    (hH.isWeakEquivalence_toUnit_of_exactAt (exactAt_formalCone (connectiveFamily W))) hzero h
  obtain ⟨χ, h₁, h₂⟩ := hψ.exists_homotopyInverse
  exact ⟨_, fun i => W (i + 1), _,
    (HigherCat.isWeakEquivalence_of_homotopyInverse χ ψ h₂ h₁).comp hφ⟩

include hhigh

/-- **A map of left fibrations local over complexes is a weak equivalence over connective
families.** -/
theorem IsLocalOverComplexes.isWeakEquivalence_overFibreMap_connective
    (V : ℕ → ModuleCat.{u} K) :
    HigherCat.IsWeakEquivalence
      (overFibreMap g (objectVertex (zeroDiffComplex (connectiveFamily V)))) := by
  obtain ⟨s⟩ := hF.exists_section
  have high : HigherCat.IsWeakEquivalence (overFibreMap g (objectVertex
      (zeroDiffComplex (connectiveFamily (prependFamily (prependFamily V)))))) := by
    let E := zeroDiffComplex (connectiveFamily (prependFamily (prependFamily V)))
    have := kanComplex_fibre_of_leftFibration hF.leftFibration (objectVertex E)
    have := kanComplex_fibre_of_leftFibration hG.leftFibration (objectVertex E)
    have := hhigh V
    obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_fibre_hoFibre hF.leftFibration hG.leftFibration g
      (s ≫ g) E
    exact isWeakEquivalence_of_connected_of_hoFibre _ _
      ((HigherCat.isWeakEquivalence_toUnit_iff hφ).1
        (hF.isWeakEquivalence_toUnit_hoFibre hG g hneg hconn s _))
  -- looping
  have step : ∀ U : ℕ → ModuleCat.{u} K, HigherCat.IsWeakEquivalence (overFibreMap g
      (objectVertex (zeroDiffComplex (connectiveFamily (prependFamily U))))) →
      HigherCat.IsWeakEquivalence
        (overFibreMap g (objectVertex (zeroDiffComplex (connectiveFamily U)))) := fun U hU => by
    let S := loopSquare (connectiveFamily (prependFamily U))
    have hS : IsExactComplexSquare S :=
      isExactComplexSquare_loopSquare _ (inferInstanceAs (Subsingleton PUnit.{u + 1}))
    have hcone := fun {W} (hW : IsLocalOverComplexes W) => hW.isWeakEquivalence_toUnit_of_exactAt
      (exactAt_formalCone (connectiveFamily (prependFamily U)))
    have hzero := fun {W} (hW : IsLocalOverComplexes W) => hW.zero
      (isZero_zeroDiffComplex (V := fun _ => ModuleCat.of K PUnit.{u + 1}) fun _ =>
        inferInstanceAs (Subsingleton PUnit.{u + 1}))
    rw [← formalShift_prependFamily U]
    exact isWeakEquivalence_overFibreMap_apex (chainsDiagram_app_mk₀ S _)
      (chainsDiagram_app_mk₀ S _) (chainsDiagram_app_mk₀ S _) (chainsDiagram_app_mk₀ S _)
      hF.leftFibration (hF.square hS) (hcone hF) (hzero hF) hG.leftFibration (hG.square hS)
      (hcone hG) (hzero hG) g hU
  exact step V (step _ high)

/-- **A map of left fibrations local over complexes is a weak equivalence over every complex
quasi-isomorphic to a connective family.** -/
theorem IsLocalOverComplexes.isWeakEquivalence_overFibreMap_of_quasiIso
    {V : ℕ → ModuleCat.{u} K} {E : ChainComplex (ModuleCat.{u} K) ℤ}
    (f : zeroDiffComplex (connectiveFamily V) ⟶ E) (hf : QuasiIso f) :
    HigherCat.IsWeakEquivalence (overFibreMap g (objectVertex E)) :=
  (hF.isWeakEquivalence_overFibreMap_iff hG g f hf).1
    (hF.isWeakEquivalence_overFibreMap_connective hG g hneg hconn hhigh V)

end LanglandsSpectral

end
