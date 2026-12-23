import Canon.InfinityCat.RelativeTensorProduct
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Uniqueness of relative tensor products of a pair

Two relative tensor products of one pair of modules are equivalent: two pushforwards of the bar
construction along the active edges differ by a natural equivalence, and colimits of equivalent
diagrams are equivalent.

## Main results

* `InfinityCat.IsRelativeTensorProduct.exists_isInvertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Two active edges of `N(Δᵒᵖ)` with one source that end at the corolla are equal. -/
theorem NDelta.eq_of_isActiveEdge {e e' : (NDelta.{u} 1) _⦋1⦌}
    (h₁ : (NDelta.{u} 1).δ 1 e = (NDelta.{u} 1).δ 1 e')
    (h₀ : (NDelta.{u} 1).δ 0 e = NDelta.corolla 1) (h₀' : (NDelta.{u} 1).δ 0 e' = NDelta.corolla 1)
    (he : NDelta.IsActiveEdge e) (he' : NDelta.IsActiveEdge e') : e = e' := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨a', b', f', rfl⟩ := ComposableArrows.mk₁_surjective e'
  obtain rfl : a = a' := congrArg nerveEquiv h₁
  obtain rfl : b = op (DeltaN.corolla 1) := congrArg nerveEquiv h₀
  obtain rfl : b' = op (DeltaN.corolla 1) := congrArg nerveEquiv h₀'
  refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun k =>
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))))
  fin_cases i
  exacts [(he k).1.trans (he' k).1.symm, (he k).2.trans (he' k).2.symm]

/-- Two relative tensor products of one pair of modules are joined by an invertible edge. -/
theorem IsRelativeTensorProduct.exists_isInvertibleEdge {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    {B : NDelta.cellOver.{u} DeltaN.two ⟶ C}
    {x y : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌}
    (hx : IsRelativeTensorProduct p B x) (hy : IsRelativeTensorProduct p B y) :
    ∃ e : Edge x y, IsInvertibleEdge e := by
  obtain ⟨hp, hB, d, G, h, hG, hG₀, hG₁, hh₀, hh⟩ := hx
  obtain ⟨-, -, d', G', h', hG', hG₀', hG₁', hh₀', hh'⟩ := hy
  have hc : IsCoCartesianFibration p := hp.1
  have := hc.1
  let U : SSet.{u} := deltaUnderlying 1 p
  have : Quasicategory U := quasicategory_fibre p _
  have : (NDelta.{u} 1).IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hbase : G' ≫ p = G ≫ p := by
    have h₁ : ∀ (d₀ : NDelta.{u} 1 ⟶ U) (G₀ : NDelta.{u} 1 ⊗ Δ[1] ⟶ C),
        ι₁ ≫ G₀ = d₀ ≫ (deltaUnderlying 1 p).ι →
          ι₁ ≫ G₀ ≫ p = SSet.const (NDelta.corolla 1) := fun d₀ G₀ hd => by
      rw [reassoc_of% hd, fibre_ι_comp, comp_const]
    refine cylinder_hom_ext ?_ ((h₁ d' G' hG₁').trans (h₁ d G hG₁).symm) fun k => ?_
    · rw [reassoc_of% hG₀', reassoc_of% hG₀]
    · rw [← component_eq_app_σ, ← component_eq_app_σ]
      have hδ : ∀ (d₀ : NDelta.{u} 1 ⟶ U) (G₀ : NDelta.{u} 1 ⊗ Δ[1] ⟶ C),
          ι₁ ≫ G₀ = d₀ ≫ (deltaUnderlying 1 p).ι →
            (NDelta.{u} 1).δ 0 (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ G₀ ≫ p)) =
              NDelta.corolla 1 := fun d₀ G₀ hd => by
        rw [δ_zero_component, h₁ d₀ G₀ hd, SSet.const_app_vertex]
      refine NDelta.eq_of_isActiveEdge ?_ (hδ d' G' hG₁') (hδ d G hG₁) ?_ ?_
      · rw [δ_one_component, δ_one_component, reassoc_of% hG₀', reassoc_of% hG₀]
      · rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact (hG' k).2
      · rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact (hG k).2
  obtain ⟨c, -, -, hc₀, hc₁, hcp, hci⟩ := hc.exists_homotopy_between_ends G G' hbase
    (hG₀'.trans hG₀.symm) (fun k => (hG k).1) fun k => (hG' k).1
  have hcp' : c ≫ p = SSet.const (NDelta.corolla 1) := by
    rw [hcp, reassoc_of% hG₁, fibre_ι_comp, comp_const, comp_const]
  let c' : NDelta.{u} 1 ⊗ Δ[1] ⟶ U := Subcomplex.lift c (range_le_fibre p _ _ hcp')
  have hc' : c' ≫ (deltaUnderlying 1 p).ι = c := Subcomplex.lift_ι _ _
  have hdd : AreNaturallyEquivalent (ι₀ ≫ h) d' := by
    refine ⟨c', ?_, ?_, fun k => ?_⟩
    · rw [← cancel_mono (deltaUnderlying 1 p).ι, Category.assoc, hc', hc₀, hG₁, hh₀]
    · rw [← cancel_mono (deltaUnderlying 1 p).ι, Category.assoc, hc', hc₁, hG₁']
    · have : Quasicategory C := quasicategory_of_innerFibration p
      refine Straightening.isInvertibleEdge_fibre hc _ ?_
      refine isCoCartesianEdge_of_invStruct p ?_
      obtain ⟨I⟩ := (hci k).nonempty_invStruct
      exact ⟨I.ofEq rfl⟩
  obtain ⟨h'', hh₀'', hh''⟩ := hh.exists_of_areNaturallyEquivalent_of_apex hdd
  exact hh''.exists_isInvertibleEdge hh' (hh₀''.trans hh₀'.symm)

end InfinityCat
