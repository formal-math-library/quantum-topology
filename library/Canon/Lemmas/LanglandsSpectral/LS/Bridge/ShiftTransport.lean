import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftComparison
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftNaturality

/-!
# Squares of deformations along semilinear maps

A square from the path of one deformation to that of another, over a semilinear map of the
coefficients, takes a correspondent over the model to a pushforward of the correspondent.

## Main results

* `LanglandsSpectral.edgeClass_sides_of_square`;
* `LanglandsSpectral.exists_startEdge_of_square`;
* `LanglandsSpectral.Corresponds.isPushforward_semilinear`,
  `LanglandsSpectral.Corresponds.isPushforward_of_square`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

/-- **The sides of a square commute.** -/
theorem edgeClass_sides_of_square {B : SSet.{u}} [Quasicategory B] {a b c d : B _⦋0⦌}
    (H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B) (bot : Edge a b) (r : Edge b d) (l : Edge a c)
    (top : Edge c d) (hbot : bot.edge = SSet.yonedaEquiv (ι₀ ≫ H))
    (hr : r.edge = SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫ H))
    (hl : l.edge = SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H))
    (htop : top.edge = SSet.yonedaEquiv (ι₁ ≫ H)) :
    edgeClass bot ≫ edgeClass r = edgeClass l ≫ edgeClass top := by
  obtain ⟨S₂, S₀, S₁⟩ := faces_startTriangle.{u}
  obtain ⟨E₂, E₀, E₁⟩ := faces_endTriangle.{u}
  have hface : ∀ (i : Fin 3) (m : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]),
      B.δ i (SSet.yonedaEquiv (m ≫ H)) = SSet.yonedaEquiv ((stdSimplex.δ i ≫ m) ≫ H) :=
    fun i m => by rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
  let D : Edge a d := Edge.mk (B.δ 1 (SSet.yonedaEquiv (startTriangle ≫ H)))
    ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl _).symm.trans ((congrArg (B.δ 1)
      ((hface 2 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) S₂).trans hl.symm))).trans
        l.src_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans ((congrArg (B.δ 0)
      ((hface 0 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) S₀).trans htop.symm))).trans
        top.tgt_eq))
  have hD : D.edge = SSet.yonedaEquiv (lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ H) :=
    (hface 1 _).trans (congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) S₁)
  have hT := (TwoCells.nonempty_compStruct_iff l top D).1
    ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (startTriangle ≫ H))
      ((hface 2 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) S₂).trans hl.symm))
      ((hface 0 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) S₀).trans htop.symm))
      rfl⟩
  have hL := (TwoCells.nonempty_compStruct_iff bot r D).1
    ⟨Edge.CompStruct.mk (SSet.yonedaEquiv (endTriangle ≫ H))
      ((hface 2 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) E₂).trans hbot.symm))
      ((hface 0 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) E₀).trans hr.symm))
      ((hface 1 _).trans ((congrArg (fun m => SSet.yonedaEquiv (m ≫ H)) E₁).trans hD.symm))⟩
  exact hL.trans hT.symm

variable {k : Type u} [CommRing k] {T K : CommAlgCat.{u} k} {Y : Prestack k}
  {σ σ' : Y.points _⦋0⦌} {M : SimplicialObject (ModuleCat.{u} T)}
  {M' : SimplicialObject (ModuleCat.{u} K)}

/-- **A square between the paths of two deformations** gives an edge of their starts. -/
theorem exists_startEdge_of_square [Quasicategory Y.points]
    {z : (moduleFibre (deformationsOver T Y σ) M) _⦋0⦌}
    {z' : (moduleFibre (deformationsOver K Y σ') M') _⦋0⦌}
    (H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points) (h₀ : ι₀ ≫ H = deformationPath z)
    (h₁ : ι₁ ≫ H = deformationPath z') (ε : Edge σ σ')
    (hend : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫ H =
      SSet.yonedaEquiv.symm ε.edge) :
    ∃ η : Edge (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z)))
        (Y.points.δ 1 (SSet.yonedaEquiv (deformationPath z'))),
      η.edge = SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H) ∧
        edgeClass η ≫ edgeClass (deformationEdge z') =
          edgeClass (deformationEdge z) ≫ edgeClass ε := by
  refine ⟨Edge.mk (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H)) ?_ ?_, rfl, Eq.symm ?_⟩
  · rw [← h₀, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (fun m => SSet.yonedaEquiv (m ≫ H))
      (square_hom_ext (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))
        (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)))
  · rw [← h₁, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (fun m => SSet.yonedaEquiv (m ≫ H))
      (square_hom_ext (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl))
        (SSet.yonedaEquiv.injective (by ext i; fin_cases i; rfl)))
  · exact edgeClass_sides_of_square H _ _ _ _ (congrArg SSet.yonedaEquiv h₀).symm
      ((congrArg SSet.yonedaEquiv hend).trans (Equiv.apply_symm_apply _ _)).symm rfl
      (congrArg SSet.yonedaEquiv h₁).symm

variable [Algebra ℚ k] {V V' : Type u} [AddCommGroup V] [Module k V] [Module T V]
  [Module Tᵐᵒᵖ V] [IsCentralScalar T V] [IsScalarTower k T V] [AddCommGroup V'] [Module k V']
  [Module K V'] [Module Kᵐᵒᵖ V'] [IsCentralScalar K V'] [IsScalarTower k K V']
  {d : ShiftDeformation T V σ} {d' : ShiftDeformation K V' σ'}
  {z : (moduleFibre (deformationsOver T Y σ)
    ((suspendedModules T).obj (ModuleCat.of T V))) _⦋0⦌}
  {z' : (moduleFibre (deformationsOver K Y σ')
    ((suspendedModules K).obj (ModuleCat.of K V'))) _⦋0⦌}
  {γ : T ⟶ K} {ψ : V →+ V'} (hψ : ∀ (t : T) (v : V), ψ (t • v) = γ.hom t • ψ v)
  (β : (suspendedModules T).obj (ModuleCat.of T V) ⟶
    (suspendedModules K).obj (ModuleCat.of K V') ⋙ scalarsAlong γ)
  (hβ : ∀ v : V, (β.app _).hom ((suspendedGenerator (ModuleCat.of T V)).hom v) =
    (suspendedGenerator (ModuleCat.of K V')).hom (ψ v))

include hβ

/-- **An edge of starts over a semilinear map gives a pushforward.** -/
theorem Corresponds.isPushforward_semilinear (hd : Corresponds d z) (hd' : Corresponds d' z')
    (η : Edge (shiftStart z) (shiftStart z'))
    (hη : Y.proj.app _ η.edge = ((nerve.edgeMk (semilinearExtensions β)).map
      (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge)
    (m : hoObj σ ⟶ hoObj σ')
    (hm : edgeClass η ≫ edgeClass (deformationEdge z') = edgeClass (deformationEdge z) ≫ m) :
    d'.IsPushforward (d.map ≫ m) (resolutionProj _ ≫ shiftNat γ.hom ψ hψ 1) :=
  Corresponds.isPushforward hd hd' _ _
    (semilinearExtensions_comp_shiftSimplicialMap γ ψ hψ β hβ) η hη m hm

/-- **A square over a semilinear map gives a pushforward.** -/
theorem Corresponds.isPushforward_of_square (hd : Corresponds d z) (hd' : Corresponds d' z')
    (H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ Y.points) (h₀ : ι₀ ≫ H = deformationPath z)
    (h₁ : ι₁ ≫ H = deformationPath z') (ε : Edge σ σ')
    (hend : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫ H =
      SSet.yonedaEquiv.symm ε.edge)
    (hstart : SSet.yonedaEquiv
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ H ≫ Y.proj) =
      ((nerve.edgeMk (semilinearExtensions β)).map
        (animatedAlgebras.ofSimplicialAlgebraFunctor k)).edge) :
    d'.IsPushforward (d.map ≫ edgeClass ε) (resolutionProj _ ≫ shiftNat γ.hom ψ hψ 1) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨η, hη, hm⟩ := exists_startEdge_of_square H h₀ h₁ ε hend
  refine hd.isPushforward_semilinear hψ β hβ hd' η ?_ _ hm
  exact (congrArg (Y.proj.app _) hη).trans ((SSet.yonedaEquiv_comp _ Y.proj).symm.trans
    ((congrArg SSet.yonedaEquiv (Category.assoc _ _ _)).trans hstart))

end LanglandsSpectral

end
