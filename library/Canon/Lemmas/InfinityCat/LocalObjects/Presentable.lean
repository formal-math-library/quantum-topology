import Canon.InfinityCat.AccessibleFunctor
import Canon.Lemmas.InfinityCat.Generation.FullColimitClosed
import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.LocalObjects.LocalSubcategory
import Canon.Lemmas.InfinityCat.Presentable.Reflective

/-!
# Local objects of a presentable quasicategory

For a small set `S` of edges of a presentable quasicategory the inclusion of the `S`-local
objects has a left adjoint and is accessible: the ends of `S` are compact for one regular
cardinal `κ`, and the local objects are closed under `κ`-filtered colimits (Lurie, *Higher topos
theory*, Proposition 5.5.4.15).

## Main results

* `InfinityCat.IsPresentable.exists_isLeftAdjoint_localSubcategory`: the left adjoint.
* `InfinityCat.IsPresentable.isAccessibleFunctor_localSubcategory`: accessibility.
* `InfinityCat.IsPresentable.exists_isPresentable_localSubcategory`: presentability.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- The inclusion of the local objects of a presentable quasicategory has a left adjoint. -/
theorem IsPresentable.exists_isLeftAdjoint_localSubcategory (hC : IsPresentable.{w} C)
    (S : Set (C _⦋1⦌)) [Small.{w} S] :
    ∃ L, IsLeftAdjoint L (localSubcategory S).ι := by
  obtain ⟨κ, hκ, hS⟩ := hC.exists_cardinal_compactEnds S
  exact InfinityCat.exists_isLeftAdjoint_localSubcategory hκ
    (fun U hU => hC.hasColimitsOfShape hU) (hasSmallFillers_of_locallySmall hC.2.1) hS

/-- The inclusion of the local objects of a presentable quasicategory is accessible. -/
theorem IsPresentable.isAccessibleFunctor_localSubcategory (hC : IsPresentable.{w} C)
    (S : Set (C _⦋1⦌)) [Small.{w} S] :
    IsAccessibleFunctor.{w} (localSubcategory S).ι := by
  obtain ⟨κ, hκ, hS⟩ := hC.exists_cardinal_compactEnds S
  refine ⟨κ, hκ, fun K hK p c hfil hc => ?_⟩
  obtain ⟨d, hd⟩ := hC.1 K hK (p ≫ (localSubcategory S).ι)
  refine mapsToColimit_fullSubcomplex_ι (P := {Z | IsLocalObject S Z}) hd ?_ hc
  refine isLocalObject_of_isColimitCocone hκ hS hfil (isColimitCocone_of_sset hd) fun k => ?_
  refine (congrArg (fun φ : K ⟶ C => IsLocalObject S (φ.app _ k)) (ι₀_coconeCylinder d)).mpr ?_
  exact (vertex_mem_fullSubcomplex_iff (P := {Z | IsLocalObject S Z}) _).1 (p.app _ k).2

/-- The local objects of a presentable quasicategory form a presentable quasicategory. -/
theorem IsPresentable.exists_isPresentable_localSubcategory (hC : IsPresentable.{w} C)
    (S : Set (C _⦋1⦌)) [Small.{w} S] :
    ∃ _ : Quasicategory (localSubcategory S : SSet.{u}),
      IsPresentable.{w} (localSubcategory S : SSet.{u}) :=
  ⟨quasicategory_fullSubcomplex _, hC.fullSubcomplex_of_isLeftAdjoint
    (hC.exists_isLeftAdjoint_localSubcategory S) (hC.isAccessibleFunctor_localSubcategory S)⟩

end InfinityCat
