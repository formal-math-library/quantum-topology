import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.CoconeLegs
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.CompositeCocone
import Canon.Lemmas.InfinityCat.SectionPushforward
import Canon.Lemmas.FurtherNotions.ModuleTensor.ToFibre

/-!
# Transport to a fibre and the functor of a cocone

A map out of a cylinder that is constant at its end gives, for every diagram of infinity-categories
on its target, a cocone under the diagram at its start.  Transport of the elements to the fibre over
the end is the functor of this cocone.

## Main results

* `InfinityCat.IsFunctorOfCocone.isEquivalence_of_constantCocone`
* `InfinityCat.IsFunctorOfCocone.exists_isEquivalence_of_isTransportToFibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open FurtherTheory (partOf isPullback_partOf partOf_comp partOf_congr)

variable {S K : SSet.{u}} {P : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}} {s : S _⦋0⦌}
  {T : CatObj.{u}}

/-- The functor of the constant cocone under a diagram on the point is an equivalence. -/
theorem IsFunctorOfCocone.isEquivalence_of_constantCocone
    {q : SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⟶ CatInfty.{u}}
    {i : catElements q ⟶ T.carrier}
    (h : IsFunctorOfCocone (SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T)) i) :
    IsEquivalence i := by
  obtain ⟨-, h₀, -, -⟩ := id h
  obtain rfl : q = SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T) :=
    h₀.symm.trans (comp_const _ _)
  have hE := isEquivalence_inclusion_point
    (SSet.const (CoherentNerve.vertexOf (C := CatObj.{u}) T) :
      SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⟶ CatInfty.{u})
  let v : CatInfty.{u} _⦋0⦌ := CoherentNerve.vertexOf (C := CatObj.{u}) T
  have hv : (Edge.id v).edge = SSet.yonedaEquiv (SSet.const v) :=
    (SSet.yonedaEquiv_const_one v).symm
  have he := h.areNaturallyEquivalent_leg pointShapeVertex (Edge.id v)
    (hv.trans (congrArg SSet.yonedaEquiv (comp_const _ v).symm))
  have hf := CatTransfer.isEquivalence_functor (isInvertibleEdge_id v)
  exact hE.of_comp_left (hf.of_areNaturallyEquivalent he.symm)

/-- **Transport to the fibre over the end of a cocone is the functor of the cocone.**  A homotopy
`τ` of maps to the shape with constant end is a cocone under the diagram at its start. -/
theorem IsFunctorOfCocone.exists_isEquivalence_of_isTransportToFibre {τ : K ⊗ Δ[1] ⟶ S}
    (hτ : ι₁ ≫ τ = SSet.const s) {q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
    (hq : q = SSet.uliftFunctor.{u + 1, u}.map (ι₀ ≫ τ) ≫ P)
    (hT : P.app (op ⦋0⦌) ⟨s⟩ = CoherentNerve.vertexOf (C := CatObj.{u}) T)
    {i₀ : catElements q ⟶ T.carrier}
    (h₀ : IsFunctorOfCocone (liftedTime K ≫ SSet.uliftFunctor.{u + 1, u}.map τ ≫ P) i₀)
    {i : catElements q ⟶ (fibre (catElements.proj P) s : SSet.{u})}
    (hi : FurtherNotions.IsTransportToFibre (catElements.proj P) (catElements.proj q ▷ Δ[1] ≫ τ)
      (partOf hq) i) :
    ∃ β : T.carrier ⟶ (fibre (catElements.proj P) s : SSet.{u}), IsEquivalence β ∧
      AreNaturallyEquivalent i (i₀ ≫ β) := by
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := hi
  let v : CatInfty.{u} _⦋0⦌ := CoherentNerve.vertexOf (C := CatObj.{u}) T
  -- the diagram over the cylinder and its ends
  let α := SSet.uliftFunctor.{u + 1, u}.map τ ≫ P
  let hα : α = SSet.uliftFunctor.{u + 1, u}.map τ ≫ P := rfl
  have hq₀ : q = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ α := hq
  let q₁ := SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ α
  let hq₁ : q₁ = SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ α := rfl
  -- the fibre as the elements over the point
  let p₀ := SSet.uliftFunctor.{u + 1, u}.map (SSet.const (X := (Δ[0] : SSet.{u})) s) ≫ P
  let hp₀ : p₀ = SSet.uliftFunctor.{u + 1, u}.map (SSet.const (X := (Δ[0] : SSet.{u})) s) ≫ P := rfl
  have hpv : p₀ = SSet.const v := by
    refine Eq.trans (b := SSet.const (P.app (op ⦋0⦌) ⟨s⟩)) ?_ (congrArg _ hT)
    exact const_comp (⟨s⟩ : (SSet.uliftFunctor.{u + 1, u}.obj S) _⦋0⦌) P
  obtain ⟨j, hj⟩ := exists_isFunctorOfCocone (q := p₀) (T := T) (SSet.const v)
    ((comp_const _ _).trans hpv.symm) (comp_const _ _)
  let κ := (isPullback_fibre_const (catElements.proj P) s).isoIsPullback _ _ (isPullback_partOf hp₀)
  have hκ : κ.hom ≫ partOf hp₀ = (fibre (catElements.proj P) s).ι :=
    IsPullback.isoIsPullback_hom_fst _ _ _ _
  -- the constant cocone at the end
  let r : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from K
  have hrs : r ≫ SSet.const s = ι₁ ≫ τ := (comp_const _ _).trans hτ.symm
  have hr : q₁ = SSet.uliftFunctor.{u + 1, u}.map r ≫ p₀ :=
    congrArg (SSet.uliftFunctor.{u + 1, u}.map · ≫ P) hrs.symm
  have h₁ := hj.restrict hr
  -- the homotopy over the cylinder
  let V : catElements q ⊗ Δ[1] ⟶ catElements α := (isPullback_partOf hα).lift G _ hG
  have hV : V ≫ partOf hα = G := IsPullback.lift_fst _ _ _ _
  have hVp : V ≫ catElements.proj α = catElements.proj q ▷ Δ[1] := IsPullback.lift_snd _ _ _ _
  have hVq : (ι₁ ≫ V) ≫ catElements.proj α = catElements.proj q ≫ ι₁ := by
    rw [Category.assoc, hVp, SSet.ι₁_comp]
  let θ : catElements q ⟶ catElements q₁ := (isPullback_partOf hq₁).lift _ _ hVq
  have hθ : θ ≫ partOf hq₁ = ι₁ ≫ V := IsPullback.lift_fst _ _ _ _
  let D := SSet.uliftFunctor.{u + 1, u}.obj K ◁ stdSimplex.σ (1 : Fin 2) ≫ liftedTime K ≫ α
  have key : AreNaturallyEquivalent i₀ (θ ≫ partOf hr ≫ j) := by
    refine IsFunctorOfCocone.areNaturallyEquivalent_of_triangle (D := D) ?_ hq₀ hq₁ ?_ ?_ (V := V)
      ?_ hθ.symm fun x => ?_
    · rw [whiskerLeft_δ_two_σ_one, ← Category.assoc, loweredTime_liftedTime, Category.id_comp]
    · rwa [whiskerLeft_δ_one_σ_one]
    · refine cast (congrArg (IsFunctorOfCocone · _) ?_) h₁
      refine Eq.trans (b := fst _ _ ≫ q₁) (by rw [hr, hpv]; rfl) ?_
      exact (whiskerLeft_δ_zero_σ_one (liftedTime K ≫ α)).symm
    · refine (isPullback_partOf hα).hom_ext ?_ ?_
      · rw [Category.assoc, hV, hG₀, partOf_comp]
      · rw [Category.assoc, hVp, SSet.ι₀_comp, (isPullback_partOf hq₀).w]
    · refine IsCoCartesianEdge.of_isPullback (isPullback_partOf hα) ?_
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hV]
      exact hGc x
  have hi : θ ≫ partOf hr = i ≫ κ.hom := by
    refine (isPullback_partOf hp₀).hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Category.assoc, hκ, ← hG₁, ← hV, ← Category.assoc ι₁, ← hθ, Category.assoc,
      partOf_comp, partOf_comp]
    exact congrArg (θ ≫ ·) (partOf_congr hrs _ _)
  have hj' := hj.isEquivalence_of_constantCocone
  have := (isCoCartesianFibration_catElementsProj P).1
  have := quasicategory_fibre (catElements.proj P) s
  have hφ : IsEquivalence (κ.hom ≫ j) := (isEquivalence_of_isIso κ.hom).comp hj'
  obtain ⟨_, _, β, hβ, hβ'⟩ := id hφ
  refine ⟨β, ⟨inferInstance, inferInstance, _, hβ'.symm, hβ.symm⟩, ?_⟩
  have e : i ≫ (κ.hom ≫ j) ≫ β = (θ ≫ partOf hr ≫ j) ≫ β := by
    rw [← Category.assoc θ, hi]
    simp only [Category.assoc]
  have h := hβ.comp_left i
  rw [e, Category.comp_id] at h
  exact h.trans (key.comp_right β).symm

end InfinityCat
