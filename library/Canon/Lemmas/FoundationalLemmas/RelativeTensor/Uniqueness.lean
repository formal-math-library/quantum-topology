import Canon.InfinityCat.RelativeTensorProduct
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Uniqueness of the pushforward of the bar construction

A simplicial object to which the bar construction of a pair of modules is actively pushed forward
is unique up to an invertible transformation in the underlying infinity-category, so the choice
of pushforward in a relative tensor product is harmless.

An active edge out of `[a]` into `[1]` is unique, so two active pushforwards of one diagram to
the fibre over `[1]` lie over one homotopy of the base; a coCartesian fibration then joins their
ends by an invertible transformation inside the fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace FoundationalLemmas

open InfinityCat

/-- Two active edges of `N(Δᵒᵖ)` into `[1]` with the same source are equal: an active map out
of `[1]` has its two values fixed. -/
theorem activeEdge_ext {e e' : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsActiveEdge e)
    (he' : NDelta.IsActiveEdge e') (h₁ : (NDelta.{u} 1).δ 1 e = (NDelta.{u} 1).δ 1 e')
    (h : (NDelta.{u} 1).δ 0 e = NDelta.corolla 1)
    (h' : (NDelta.{u} 1).δ 0 e' = NDelta.corolla 1) : e = e' := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨X', Y', f', rfl⟩ := ComposableArrows.mk₁_surjective e'
  obtain rfl : X = X' := congrArg (fun z : (NDelta.{u} 1) _⦋0⦌ => z.left) h₁
  obtain rfl : Y = op (DeltaN.corolla 1) := congrArg (fun z : (NDelta.{u} 1) _⦋0⦌ => z.left) h
  obtain rfl : Y' = op (DeltaN.corolla 1) := congrArg (fun z : (NDelta.{u} 1) _⦋0⦌ => z.left) h'
  suffices f = f' by rw [this]
  apply Quiver.Hom.unop_inj
  funext k
  ext i
  fin_cases i
  · exact congrArg Fin.val ((he k).1.trans (he' k).1.symm)
  · exact congrArg Fin.val ((he k).2.trans (he' k).2.symm)

/-- Two active pushforwards with one start to the fibre over `[1]` lie over one homotopy of the
base. -/
theorem activePushforward_comp_eq {C K : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
    {d d' : K ⟶ (deltaUnderlying 1 p : SSet.{u})} {G G' : K ⊗ Δ[1] ⟶ C}
    (hG : IsActivePushforward p G) (hG' : IsActivePushforward p G') (h₀ : ι₀ ≫ G = ι₀ ≫ G')
    (hd : ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι)
    (hd' : ι₁ ≫ G' = d' ≫ (deltaUnderlying 1 p).ι) :
    G ≫ p = G' ≫ p := by
  have : (NDelta.{u} 1).IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
  have hend : ∀ (H : K ⊗ Δ[1] ⟶ C) (e : K ⟶ (deltaUnderlying 1 p : SSet.{u})),
      ι₁ ≫ H = e ≫ (deltaUnderlying 1 p).ι → ι₁ ≫ H ≫ p = const (NDelta.corolla 1) :=
    fun H e he => by rw [← Category.assoc, he, Category.assoc, fibre_ι_comp, comp_const]
  refine cylinder_hom_ext (by rw [← Category.assoc, h₀, Category.assoc])
    ((hend G d hd).trans (hend G' d' hd').symm) fun k => ?_
  rw [← component_eq_app_σ, ← component_eq_app_σ]
  have hact : ∀ {H : K ⊗ Δ[1] ⟶ C}, IsActivePushforward p H →
      NDelta.IsActiveEdge (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H ≫ p)) :=
    fun hH => (congrArg NDelta.IsActiveEdge
      ((component_comp _ p k).symm)).mp (hH k).2
  refine activeEdge_ext (hact hG) (hact hG') ?_ ?_ ?_
  · rw [δ_one_component, δ_one_component, ← Category.assoc ι₀, h₀, Category.assoc]
  · rw [δ_zero_component, hend G d hd, const_app_vertex]
  · rw [δ_zero_component, hend G' d' hd', const_app_vertex]

/-- Two active pushforwards with one start to the underlying infinity-category of a monoidal
infinity-category end at diagrams that an invertible transformation of that infinity-category
joins. -/
theorem exists_invertibleTransformation_of_isActivePushforward {C K : SSet.{u}}
    {p : C ⟶ NDelta.{u} 1} (hp : IsDeltaMonoidal 1 p)
    {d d' : K ⟶ (deltaUnderlying 1 p : SSet.{u})} {G G' : K ⊗ Δ[1] ⟶ C}
    (hG : IsActivePushforward p G) (hG' : IsActivePushforward p G') (h₀ : ι₀ ≫ G = ι₀ ≫ G')
    (hd : ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι)
    (hd' : ι₁ ≫ G' = d' ≫ (deltaUnderlying 1 p).ι) :
    ∃ W : K ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{u}),
      ι₀ ≫ W = d ∧ ι₁ ≫ W = d' ∧ IsInvertibleTransformation W := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hfib : IsCoCartesianFibration p := hp.isCoCartesianFibration
  have := hfib.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨c, hc₀, hc₁, hcp, hc⟩ := hfib.exists_invertible_between_ends G G'
    (activePushforward_comp_eq hG hG' h₀ hd hd').symm h₀.symm
    (fun k => (hG k).1) (fun k => (hG' k).1)
  have hcp' : c ≫ p = const (NDelta.corolla 1) := by
    rw [hcp, ← Category.assoc ι₁, hd, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  refine ⟨Subcomplex.lift c (range_le_fibre p _ c hcp'),
    (cancel_mono (deltaUnderlying 1 p).ι).1
      (by rw [Category.assoc, Subcomplex.lift_ι, hc₀, hd]),
    (cancel_mono (deltaUnderlying 1 p).ι).1
      (by rw [Category.assoc, Subcomplex.lift_ι, hc₁, hd']), fun k => ?_⟩
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := hc k
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫
      Subcomplex.lift c (range_le_fibre p _ c hcp'))))
    (isCoCartesianEdge_of_isInvertibleEdge hfib.1
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)))
      (SSet.isInvertibleEdge_of_left_right _ s t))
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end FoundationalLemmas
