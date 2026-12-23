import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.Separately
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.TransportCocone
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.Underlying
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.UniversalTransport
import Canon.Lemmas.InfinityCat.ParallelArrows

/-!
# Operadic colimits of presentable infinity-categories are universal

An operadic colimit of finite families of presentable infinity-categories, along the maps that
collect a family into one member, is a functor out of the elements of the products of the families.
Restriction along it is an equivalence from the functors that preserve small colimits to those that
invert the coCartesian edges and preserve small colimits separately in each variable.

## Main results

* `InfinityCat.PrLTensor.isEquivalenceBetween_of_isOperadicColimit`
* `InfinityCat.PrLTensor.isEquivalenceBetween_of_isTransportToFibre`: the same for transport to the
  fibre over the end of the cocone.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (pre)

noncomputable section

namespace InfinityCat

open BarRealization
open FurtherTheory (partOf)

/-- A prism whose last side lies in the underlying infinity-category lies over the two other sides
alike. -/
theorem app_yonedaEquiv_first_eq {C X : SSet.{u}} {q : C ⟶ NFin.{u}} {σ : X ⊗ Δ[2] ⟶ C}
    {h : X ⊗ Δ[1] ⟶ (underlying q : SSet.{u})}
    (hσ : X ◁ stdSimplex.δ 0 ≫ σ = h ≫ (underlying q).ι) (x : X _⦋0⦌) :
    q.app _ (SSet.yonedaEquiv (lift (SSet.const x) (stdSimplex.δ 2) ≫ σ)) =
      q.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ X ◁ stdSimplex.δ 1 ≫ σ)) := by
  let t : NFin.{u} _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ σ ≫ q)
  have ht : ∀ i : Fin 3, NFin.{u}.δ i t =
      SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ X ◁ stdSimplex.δ i ≫ σ ≫ q) := fun i => by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    rfl
  have h₀ : NFin.{u}.δ 0 t = NFin.{u}.σ 0 (NFin.pt 1) := by
    rw [ht, ← Category.assoc (X ◁ _), hσ, Category.assoc, fibre_ι_comp, comp_const, comp_const]
    exact yonedaEquiv_const_one _
  have h₁ := nerve_δ_one_eq_δ_two (C := FinPtd.{u}) t (NFin.pt 1) h₀
  refine Eq.trans ?_ (h₁.symm.trans ?_)
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans (ht 2).symm
  · exact (ht 1).trans (SSet.yonedaEquiv_comp _ _)

namespace PrLTensor

variable {K : SSet.{w + 1}} [Quasicategory K]

/-- A functor that corresponds to a universal one along an equivalence of the targets is
universal. -/
theorem isEquivalenceBetween_multilinearOnValues
    {g : SSet.uliftFunctor.{w + 2, w + 1}.obj K ⟶ PrLTensor.{w, w + 1}} {E X Y : SSet.{w + 1}}
    [Quasicategory E] {e : X ⟶ Y} (he : IsEquivalence e) {i : catElements (products g) ⟶ X}
    {j : catElements (products g) ⟶ Y} (h : AreNaturallyEquivalent j (i ≫ e))
    (hi : IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} X E)
      (multilinearOnValues.{w} g E)) :
    IsEquivalenceBetween ((pre j).app E) (cocontinuousMaps.{w} Y E)
      (multilinearOnValues.{w} g E) := by
  have := (isCoCartesianFibration_catElementsProj (products g)).1
  have : Quasicategory (catElements (products g)) :=
    quasicategory_of_innerFibration (catElements.proj (products g))
  let c : (catElements (products g) ⟶ E) → Prop := fun F =>
    (∀ a, IsCoCartesianEdge (catElements.proj (products g)) a →
      E.IsInvertibleEdge (F.app _ a)) ∧ ∀ s, PreservesColimitsSeparately.{w} (productAt g s ≫ F)
  exact isEquivalenceBetween_pre_of_square (c := c) (c' := c) (t := 𝟙 _)
    (isEquivalence_of_isIso _) he h (fun G => Iff.rfl)
    (fun h hF => inverts_and_separately_of_areNaturallyEquivalent g h hF) hi

/-- **Operadic colimits of presentable infinity-categories are universal**: restriction along the
functor of an operadic colimit is an equivalence from the functors that preserve small colimits to
those that do so separately in each variable. -/
theorem isEquivalenceBetween_of_isOperadicColimit (hK : ∀ n, Small.{w} (K.obj n))
    {F : SSet.uliftFunctor.{w + 2, w + 1}.obj K ⊗ (Δ[1] : SSet.{w + 2}) ⟶ PrLTensor.{w, w + 1}}
    {g : SSet.uliftFunctor.{w + 2, w + 1}.obj K ⟶ PrLTensor.{w, w + 1}}
    {y : (underlying PrLTensor.proj.{w, w + 1} : SSet.{w + 2}) _⦋0⦌} (hF : IsOperadicColimit g F y)
    (ha : ∀ k : K _⦋0⦌, ∃ n, proj.{w, w + 1}.app _ (SSet.yonedaEquiv
      (lift (SSet.const (⟨k⟩ : (SSet.uliftFunctor.{w + 2, w + 1}.obj K) _⦋0⦌)) (𝟙 _) ≫ F)) =
        (NFin.fold.{w + 2} n).edge) {T : CatObj.{w + 1}}
    (hT : underlyingCategory.app _ y = CoherentNerve.vertexOf (C := CatObj.{w + 1}) T)
    {i : catElements (products g) ⟶ T.carrier} (hi : IsFunctorOfCocone (F ≫ toCatInfty) i)
    {E : SSet.{w + 1}} (hE : IsCocompleteCategory.{w} E) :
    IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} T.carrier E)
      (multilinearOnValues.{w} g E) := by
  obtain ⟨_, -⟩ := id hE
  obtain ⟨hg, σ, h, hσF, hσc, hσh, hh, -⟩ := hF
  let A : SSet.uliftFunctor.{w + 2, w + 1}.obj (K ⊗ Δ[1]) ⟶ PrLTensor.{w, w + 1} :=
    loweredTime K ≫ _ ◁ stdSimplex.δ (2 : Fin 3) ≫ σ
  obtain rfl : g = SSet.uliftFunctor.{w + 2, w + 1}.map ι₀ ≫ A := by
    rw [← hg, ← hσF]
    exact congrArg (· ≫ σ) (ι₀_whiskerLeft_δ_two _).symm
  obtain ⟨V, θ, hV, hV₀, hVc, hV₁, hθ⟩ := exists_transport_of_ends
    (isCoCartesianFibration_catElementsProj (A ≫ toCatInfty))
    (isPullback_elementsPull CatObj.forget ι₀ (A ≫ toCatInfty))
    (isPullback_elementsPull CatObj.forget ι₁ (A ≫ toCatInfty))
  let q₁ := SSet.uliftFunctor.{w + 2, w + 1}.map ι₁ ≫ A ≫ toCatInfty
  have hq₁ : ι₀ ≫ h ≫ underlyingCategory = q₁ :=
    (congrArg (ι₀ ≫ · ≫ toCatInfty) hσh).symm.trans
      (congrArg (· ≫ σ ≫ toCatInfty) (ι₀_whiskerLeft_δ_zero _))
  have hv : ι₁ ≫ h ≫ underlyingCategory =
      SSet.const (CoherentNerve.vertexOf (C := CatObj.{w + 1}) T) := by
    rw [← Category.assoc, hh.1, const_comp, hT]
    rfl
  obtain ⟨j, hj⟩ := exists_isFunctorOfCocone (h ≫ underlyingCategory) hq₁ hv
  have hju : IsEquivalenceBetween ((pre j).app E) (cocontinuousMaps.{w} T.carrier E)
      (cocontinuousOnValues.{w} q₁ E) := by
    obtain ⟨hj', h₀, h₁, e, he⟩ := hj
    exact isEquivalenceBetween_of_isColimitCocone hK hh hT h₀ h₁ hj' e he hE
  have hside : ∀ k : K _⦋0⦌, ((liftedCylinderEdge k).map A).edge = SSet.yonedaEquiv
      (lift (SSet.const (⟨k⟩ : (SSet.uliftFunctor.{w + 2, w + 1}.obj K) _⦋0⦌))
        (stdSimplex.δ 2) ≫ σ) := fun _ => rfl
  obtain ⟨P, hP, -⟩ := exists_isEquivalence_underlyingCategory.{w, w + 1}
  have hqm : ∀ x : (SSet.uliftFunctor.{w + 2, w + 1}.obj K) _⦋1⦌,
      q₁.app _ x ∈ presentableSubcategory.{w, w + 1}.obj (op ⦋1⦌) := fun x => by
    rw [← hq₁, ← hP]
    exact ((ι₀ ≫ h ≫ P).app _ x).2
  have hθu := isEquivalenceBetween_of_transport A
    (fun k => (hside k).symm ▸ hσc ⟨k⟩) (fun k => by
      obtain ⟨n, hn⟩ := ha k
      exact ⟨n, (congrArg _ (hside k)).trans ((app_yonedaEquiv_first_eq hσh _).trans
        ((congrArg (fun f => proj.app _ (SSet.yonedaEquiv (lift _ (𝟙 _) ≫ f))) hσF).trans hn))⟩)
    (fun e => ((edge_mem_cocontinuousEdges (e.map q₁)).1
      (edge_mem_of_mem_edgeSubcomplex (hqm e.edge))).2.2) hV hV₀ hVc hV₁ hθ hE
  have key : AreNaturallyEquivalent i (θ ≫ j) := by
    refine IsFunctorOfCocone.areNaturallyEquivalent_of_triangle (D := σ ≫ toCatInfty)
      (α := A ≫ toCatInfty) ?_ rfl rfl (V := V) ?_ ?_ ?_ ?_ hVc
    · simp only [A, Category.assoc]
    · exact cast (congrArg (IsFunctorOfCocone · i) (congrArg (· ≫ toCatInfty) hσF).symm) hi
    · exact cast (congrArg (IsFunctorOfCocone · j) (congrArg (· ≫ toCatInfty) hσh).symm) hj
    · exact hV₀.trans (Category.id_comp _).symm
    · exact hV₁.symm.trans (congrArg (θ ≫ ·) (Category.id_comp _).symm)
  have : Quasicategory T.carrier := T.property
  exact isEquivalenceBetween_multilinearOnValues (isEquivalence_of_isIso (𝟙 T.carrier)) key
    (BarExistence.isEquivalenceBetween_pre_comp hju hθu)

/-- **Transport to the end of an operadic colimit is universal.**  Here the operadic colimit is the
image under a diagram `G` of a homotopy `τ` with constant end, and transport is along `τ` in the
elements of the products of `G`. -/
theorem isEquivalenceBetween_of_isTransportToFibre {S : SSet.{w + 1}}
    (hK : ∀ n, Small.{w} (K.obj n)) (k : K _⦋0⦌)
    {G : SSet.uliftFunctor.{w + 2, w + 1}.obj S ⟶ PrLTensor.{w, w + 1}} {s : S _⦋0⦌}
    {τ : K ⊗ Δ[1] ⟶ S} (hτ : ι₁ ≫ τ = SSet.const s)
    {y : (underlying PrLTensor.proj.{w, w + 1} : SSet.{w + 2}) _⦋0⦌}
    (hy : IsOperadicColimit (ι₀ ≫ liftedCocone G τ) (liftedCocone G τ) y)
    (ha : ∀ k : K _⦋0⦌, ∃ n, proj.{w, w + 1}.app _ (SSet.yonedaEquiv
      (lift (SSet.const (⟨k⟩ : (SSet.uliftFunctor.{w + 2, w + 1}.obj K) _⦋0⦌)) (𝟙 _) ≫
        liftedCocone G τ)) = (NFin.fold.{w + 2} n).edge)
    {i : catElements (products (SSet.uliftFunctor.{w + 2, w + 1}.map (ι₀ ≫ τ) ≫ G)) ⟶
      (fibre (catElements.proj (products G)) s : SSet.{w + 1})}
    (hi : FurtherNotions.IsTransportToFibre (catElements.proj (products G))
      (catElements.proj _ ▷ Δ[1] ≫ τ) (partOf (r := ι₀ ≫ τ) (Category.assoc _ _ _)) i)
    {E : SSet.{w + 1}} (hE : IsCocompleteCategory.{w} E) :
    IsEquivalenceBetween ((pre i).app E)
      (cocontinuousMaps.{w} (fibre (catElements.proj (products G)) s : SSet.{w + 1}) E)
      (multilinearOnValues.{w} (SSet.uliftFunctor.{w + 2, w + 1}.map (ι₀ ≫ τ) ≫ G) E) := by
  obtain ⟨_, -⟩ := id hE
  obtain ⟨T, hT⟩ := CoherentNerve.exists_eq_vertexOf (underlyingCategory.app _ y)
  have hG : ι₁ ≫ liftedCocone G τ = SSet.const (G.app (op ⦋0⦌) ⟨s⟩) := by
    refine Eq.trans (b := SSet.const (⟨s⟩ : (SSet.uliftFunctor.{w + 2, w + 1}.obj S) _⦋0⦌) ≫ G) ?_
      (const_comp _ _)
    exact congrArg (SSet.uliftFunctor.{w + 2, w + 1}.map · ≫ G) hτ
  have hs : (products G).app (op ⦋0⦌) ⟨s⟩ = CoherentNerve.vertexOf (C := CatObj.{w + 1}) T := by
    obtain ⟨-, σ, h, hσF, -, hσh, hh, -⟩ := id hy
    have hy' : ι₁ ≫ liftedCocone G τ = SSet.const y.1 := by
      rw [← hσF, ← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, hσh, ← Category.assoc,
        hh.1]
      exact const_comp _ _
    have hGy : G.app (op ⦋0⦌) ⟨s⟩ = y.1 := (const_app_zero _ _).symm.trans
      ((congrArg (fun f => f.app (op ⦋0⦌) ⟨k⟩) (hG.symm.trans hy')).trans (const_app_zero _ _))
    exact (congrArg (toCatInfty.app (op ⦋0⦌)) hGy).trans hT
  obtain ⟨i₀, h₀⟩ := exists_isFunctorOfCocone (T := T)
    (q := products (SSet.uliftFunctor.{w + 2, w + 1}.map (ι₀ ≫ τ) ≫ G))
    (liftedCocone G τ ≫ toCatInfty) rfl ((congrArg (· ≫ toCatInfty) hG).trans
      ((const_comp _ _).trans (congrArg _ hs)))
  obtain ⟨β, hβ, h⟩ := IsFunctorOfCocone.exists_isEquivalence_of_isTransportToFibre hτ _ hs h₀ hi
  exact isEquivalenceBetween_multilinearOnValues hβ h
    (isEquivalenceBetween_of_isOperadicColimit hK hy ha hT h₀ hE)

end PrLTensor

end InfinityCat
