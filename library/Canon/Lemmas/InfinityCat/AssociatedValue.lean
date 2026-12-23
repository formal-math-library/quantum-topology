import Canon.InfinityCat.ExchangeMap
import Canon.Lemmas.InfinityCat.CoCartesianTargets
import Canon.Lemmas.InfinityCat.CoreflectionFibre

/-!
# The values of an associated functor

The value of a functor associated to an edge at an object is, up to isomorphism in the homotopy
category of the fibre, the end of any coCartesian edge over the edge starting at the object.

* `InfinityCat.IsAssociatedFunctor.nonempty_hoObj_iso`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The value of an associated functor is the end of a coCartesian edge. -/
theorem IsAssociatedFunctor.nonempty_hoObj_iso [Quasicategory S] (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} {f : SSet.Edge s t} {F : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hF : IsAssociatedFunctor p f F) (x : (fibre p s : SSet.{u}) _⦋0⦌) {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) (hpe : p.app _ e = f.edge) (h₁ : X.δ 1 e = x.1)
    {y : (fibre p t : SSet.{u}) _⦋0⦌} (h₀ : X.δ 0 e = y.1) :
    Nonempty (SSet.hoObj (F.app _ x) ≅ SSet.hoObj y) := by
  obtain ⟨h, ⟨hhp, hc⟩, hh₀, hh₁⟩ := hF
  let a : Δ[1] ⟶ X := lift (SSet.const x) (𝟙 Δ[1]) ≫ h
  have hpa : p.app _ (SSet.yonedaEquiv a) = f.edge := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hhp, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  refine hp.nonempty_iso_of_isCoCartesianEdge (hc x) he (hpe.trans hpa.symm) (h₁.trans ?_) ?_ h₀
  · refine ((δ_yonedaEquiv_eq_app a 1).trans ((congrArg (h.app _) ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hh₀ (op ⦋0⦌)) x))).symm
    exact Prod.ext ((congrFun (congrArg DFunLike.coe rfl) _).trans (const_app_zero (X := Δ[1]) x _))
      (stdSimplex.obj₀Equiv.injective rfl)
  · refine (δ_yonedaEquiv_eq_app a 0).trans ((congrArg (h.app _) ?_).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hh₁ (op ⦋0⦌)) x))
    exact Prod.ext ((congrFun (congrArg DFunLike.coe rfl) _).trans (const_app_zero (X := Δ[1]) x _))
      (stdSimplex.obj₀Equiv.injective rfl)

end InfinityCat
