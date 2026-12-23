import Canon.InfinityCat.ModuleForget
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.CommutativeModules.InertPushforward

/-!
# The forgetful map of modules is a map of operads

Over an inert map of pointed finite sets the values of a module, at the identities, form a
coCartesian edge when the edge of modules is coCartesian: it is the pushforward by precomposition,
up to an invertible edge.

## Main results

* `InfinityCat.commutativeModulesOver.isOperadMap_forget`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

namespace commutativeModulesOver

open SemiInertOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The values at the identities of an edge that comes from its start by precomposition with an
inert map form a coCartesian edge. -/
theorem isCoCartesianEdge_forget_of_toNerve {σ : ComposableArrows FinPtd.{u} 1}
    (hφ : FinPtd.IsInert (σ.map (homOfLE (Fin.zero_le (1 : Fin (1 + 1))))))
    {w : CommutativeModuleSimplex q ⦋1⦌} {x : CommutativeModuleSimplex q ⦋0⦌}
    (hw : w.chain = SSet.yonedaEquiv.symm σ) (hx : x.chain = SSet.yonedaEquiv.symm (startChain σ))
    (h : w.toNerve hw = nerveMap (toStart σ hφ) ≫ x.toNerve hx) :
    IsCoCartesianEdge q (w.map.app _ (commutativeModules.diagonalPoint w)) := by
  obtain ⟨z, hz, hv⟩ := w.exists_toNerve_eq hw (commutativeModules.diagonalPoint w)
  obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective z
  have ht : Arrow.mk g.hom.right = Arrow.mk σ.hom :=
    (congrArg (fun w : ComposableArrows FinPtd.{u} 1 => Arrow.mk w.hom)
      ((congrArg (semiInertArrows.target.app _) (congrArg Prod.snd hz)).trans
        ((congrArg SSet.yonedaEquiv hw).trans (Equiv.apply_symm_apply _ _))) :)
  have hg := (x.isInertPreserving_toNerve hx).2 _ _
    ((toStart σ hφ).map g) rfl
    ((congrArg (fun f : Arrow FinPtd.{u} => FinPtd.IsInert f.hom) ht).mpr hφ)
  refine (congrArg (IsCoCartesianEdge q) (hv.trans ?_)).mpr hg
  rw [h]
  exact congrArg ((x.toNerve hx).app (op ⦋1⦌)) (nerveMap_app_mk₁ (toStart σ hφ) g)

variable (q) in
/-- **The forgetful map of modules is a map of operads.** -/
theorem isOperadMap_forget [InnerFibration q]
    (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌) :
    IsOperadMap (proj q A) q ((commutativeModulesOver q A).ι ≫ commutativeModules.forget q) := by
  have hc : ((commutativeModulesOver q A).ι ≫ commutativeModules.forget q) ≫ q = proj q A := by
    rw [Category.assoc, forget_comp_proj]
    rfl
  refine ⟨hc, fun e he => ⟨?_, ?_⟩⟩
  · exact (congrArg NFin.IsInertEdge (ConcreteCategory.congr_hom (NatTrans.congr_app hc _) e)).mpr
      he.1
  let σ : ComposableArrows FinPtd.{u} 1 := (proj q A).app _ e
  have hx : CommutativeModuleSimplex.chain ((commutativeModulesOver q A : SSet.{u}).δ 1 e).1 =
      SSet.yonedaEquiv.symm (startChain σ) :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm
      ((δ_naturality_apply (proj q A) 1 e).trans (ComposableArrows.ext₀ rfl)))
  obtain ⟨w, hw, hws, hwc, hwn⟩ :=
    commutativeModules.exists_coCartesian_edge_of_isInert σ he.1 _ hx
  have hp : InnerFibration (proj q A) := ⟨MorphismProperty.of_isPullback (isPullback_proj q A)
    (commutativeModules.innerFibration_proj q).mem⟩
  exact IsCoCartesianEdge.app_of_same_source hp ‹_› _ he.2 hwc hws.symm
    ((congrArg SSet.yonedaEquiv hw).trans (Equiv.apply_symm_apply _ _))
    (isCoCartesianEdge_forget_of_toNerve he.1 hw hx hwn)

end commutativeModulesOver

end InfinityCat

end
