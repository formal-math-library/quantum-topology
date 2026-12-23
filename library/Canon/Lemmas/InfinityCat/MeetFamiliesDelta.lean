import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.MeetFamiliesCut
import Canon.Lemmas.InfinityCat.MonoidalTensorExists

/-!
# The monoidal infinity-category of a meet-semilattice

Let `L` be a meet-semilattice with a greatest element and `p : V ⟶ NDelta 1` the monoidal
infinity-category of `L` with the meet as tensor product, a pullback along the nerve of the
cut functor of the nerve of the finite families of elements of `L`.  Under the identification
of the underlying infinity-category of `p` with the nerve of `L`, the tensor products of `p`
are exactly the one map that takes the meet.

The results are stated for the pullbacks along any map `g : NDelta 1 ⟶ NFin` that cuts `[2]`
into two points (`InfinityCat.NDelta.CutsTwo`), as the nerve of the cut functor does
(`InfinityCat.NDelta.cutsTwo_cut`).

## Main results

* `InfinityCat.MeetFam.nerveEquiv_deltaIso_app_of_isMonoidalProduct`: a tensor product of `p`
  sends objects carrying `a` and `b` to an object carrying `a ⊓ b`.
* `InfinityCat.MeetFam.isMonoidalProduct_iff`: the tensor products of `p` are the maps
  conjugate to the meet.
* `InfinityCat.MeetFam.exists_homotopy_fst_of_isMonoidalProduct`: there is a natural
  transformation from a tensor product of `p` to the first projection.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace MeetFam

variable {L : Type w} [SemilatticeInf L] [OrderTop L] {V : SSet.{w}}
  {t : V ⟶ nerve (MeetFam L)} {p : V ⟶ NDelta.{w} 1} {g : NDelta.{w} 1 ⟶ NFin.{w}} {m : ℕ}
  {i₀ i₁ : Fin m}

/-- A tensor product of a pullback of the nerve of the finite families of elements of `L`,
along a map that cuts `[2]` into two points, sends a pair of objects carrying `a` and `b` to
an object carrying the meet of `a` and `b`. -/
theorem nerveEquiv_deltaIso_app_of_isMonoidalProduct (sq : IsPullback t p (proj L) g)
    (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ⟶
      (deltaUnderlying 1 p : SSet.{w})} (hT : IsMonoidalProduct p T)
    (x : ((deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w})) _⦋0⦌) :
    nerveEquiv ((deltaIso sq hg.app_corolla).hom.app _ (T.app _ x)) =
      nerveEquiv ((deltaIso sq hg.app_corolla).hom.app _ x.1) ⊓
        nerveEquiv ((deltaIso sq hg.app_corolla).hom.app _ x.2) := by
  obtain ⟨-, F₀, F₁, D, G, h₀, h₁, hD, -, hG, hT'⟩ := hT
  rw [← eq_of_areNaturallyEquivalent_deltaUnderlying sq hg.app_corolla hT']
  exact nerveEquiv_deltaIso_app_comp sq hg hg.app_edgeMk h₀ h₁ hD hG x

/-- There is a natural transformation from a tensor product of a pullback of the nerve of the
finite families of elements of `L`, along a map that cuts `[2]` into two points, to the first
projection: the meet of two elements is below the first of them. -/
theorem exists_homotopy_fst_of_isMonoidalProduct (sq : IsPullback t p (proj L) g)
    (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ⟶
      (deltaUnderlying 1 p : SSet.{w})} (hT : IsMonoidalProduct p T) :
    ∃ h : ((deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w})) ⊗ Δ[1] ⟶
        (deltaUnderlying 1 p : SSet.{w}),
      ι₀ ≫ h = T ∧ ι₁ ≫ h = fst _ _ := by
  obtain ⟨-, F₀, F₁, D, G, h₀, h₁, hD, -, hG, hT'⟩ := hT
  rw [← eq_of_areNaturallyEquivalent_deltaUnderlying sq hg.app_corolla hT']
  exact exists_homotopy_comp_fst sq hg hg.app_edgeMk h₀ h₁ hD hG

/-- A tensor product of a pullback of the nerve of the finite families of elements of `L`,
along a map that cuts `[2]` into two points, is, under the identification of the underlying
infinity-category with the nerve of `L`, the meet. -/
theorem eq_of_isMonoidalProduct (sq : IsPullback t p (proj L) g) (hg : NDelta.CutsTwo g i₀ i₁)
    {T : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ⟶
      (deltaUnderlying 1 p : SSet.{w})} (hT : IsMonoidalProduct p T) :
    T = ((deltaIso sq hg.app_corolla).hom ⊗ₘ (deltaIso sq hg.app_corolla).hom) ≫ infMap L ≫
      (deltaIso sq hg.app_corolla).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  refine nerve_hom_ext_of_isThin fun x => nerveEquiv.injective ?_
  exact (nerveEquiv_deltaIso_app_of_isMonoidalProduct sq hg hT x).trans
    (nerveEquiv_infMap_app (((deltaIso sq hg.app_corolla).hom ⊗ₘ
      (deltaIso sq hg.app_corolla).hom).app (op ⦋0⦌) x)).symm

/-- The tensor products of a monoidal infinity-category that is a pullback of the nerve of
the finite families of elements of `L`, along a map that cuts `[2]` into two points, are the
maps that are, under the identification of the underlying infinity-category with the nerve of
`L`, the meet. -/
theorem isMonoidalProduct_iff (sq : IsPullback t p (proj L) g) (hg : NDelta.CutsTwo g i₀ i₁)
    (hp : IsDeltaMonoidal 1 p)
    (T : (deltaUnderlying 1 p : SSet.{w}) ⊗ (deltaUnderlying 1 p : SSet.{w}) ⟶
      (deltaUnderlying 1 p : SSet.{w})) :
    IsMonoidalProduct p T ↔
      T = ((deltaIso sq hg.app_corolla).hom ⊗ₘ (deltaIso sq hg.app_corolla).hom) ≫ infMap L ≫
        (deltaIso sq hg.app_corolla).inv := by
  refine ⟨eq_of_isMonoidalProduct sq hg, fun h => ?_⟩
  obtain ⟨T₀, hT₀⟩ := hp.exists_isMonoidalProduct
  rw [h, ← eq_of_isMonoidalProduct sq hg hT₀]
  exact hT₀

end MeetFam

end InfinityCat
