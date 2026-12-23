/-
Straightening of coCartesian fibrations from a natural span of trivial fibrations.
-/
import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.Evaluation
import Canon.Lemmas.InfinityCat.LeftStraighten.Formal.FunctorSpan
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceTransport
import Canon.Lemmas.InfinityCat.Straightening.MappingSpace

/-!
# Straightening from a natural span of trivial fibrations

Suppose given a simplicial set `U` and, for each small simplicial set `S`, a simplicial set
`R S` with trivial fibrations to `Fun(S, U)` and to `coCart(S)`, natural in `S`, and the
identification of coCartesian fibrations over a point with ∞-categories as an isomorphism.  Then
the functors into `Cat_∞` from `S` are equivalent to `coCart(S)`, naturally in `S`, compatibly
with the identification over a point; and if each compatible pair of an element of `R S` and a
functor from `S` into `R (Δ[0])` provides equivalences to the fibres and transformations along
the edges, the values of a functor at edges are the coCartesian transports.

## Main results

* `InfinityFoundations.exists_coCartesianStraightening_of_spans`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SSet CobordismGeneral.Localisation

namespace InfinityFoundations

open InfinityCat

variable {U : SSet.{u + 1}} {R : SSet.{u} → SSet.{u + 1}}

/-- A natural span of trivial fibrations between functors into a simplicial set `U` and
coCartesian fibrations, with data along the edges, gives the straightening of coCartesian
fibrations. -/
theorem exists_coCartesianStraightening_of_spans
    [IsIso pointCoCartesianFibrationsToCatInfty.{u}]
    (a : ∀ S : SSet.{u}, R S ⟶ (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj U)
    (b : ∀ S : SSet.{u}, R S ⟶ coCartesianFibrationCategory S)
    (ha : ∀ S, trivialFibrations (a S)) (hb : ∀ S, trivialFibrations (b S))
    (w : ∀ {S T : SSet.{u}}, (T ⟶ S) → (R S ⟶ R T))
    (hwa : ∀ {S T : SSet.{u}} (f : T ⟶ S),
      w f ≫ a T = a S ≫ (pre (SSet.uliftFunctor.{u + 1, u}.map f)).app U)
    (hwb : ∀ {S T : SSet.{u}} (f : T ⟶ S), w f ≫ b T = b S ≫ coCartesianFibrationPullback f)
    (hdata : ∀ (S : SSet.{u}) (g : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ R (Δ[0] : SSet.{u}))
      (r : (R S) _⦋0⦌),
      (a S).app _ r = SSet.unitHomEquiv _ (curry' (g ≫ a (Δ[0] : SSet.{u}) ≫
        lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
          (ihom.ev (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))).app U)) →
      ∃ β : ∀ s : S _⦋0⦌, (CatInfty.obj ((g ≫ b (Δ[0] : SSet.{u}) ≫
          pointCoCartesianFibrationsToCatInfty).app _ (ULift.up s))).obj ⟶
            coCartesianFibrationCategory.fibreAt ((b S).app _ r) s,
        (∀ s, InfinityCat.IsEquivalence (β s)) ∧
        ∀ (s t : S _⦋0⦌) (e : Edge s t),
          ∃ h : (CatInfty.obj ((g ≫ b (Δ[0] : SSet.{u}) ≫
              pointCoCartesianFibrationsToCatInfty).app _ (ULift.up s))).obj ⊗ Δ[1] ⟶
                (coCartesianFibrationCategory.toOver ((b S).app _ r)).left,
            IsCoCartesianTransformation (coCartesianFibrationCategory.toOver ((b S).app _ r)).hom
                e.edge h ∧
              ι₀ ≫ h = β s ≫
                (fibre (coCartesianFibrationCategory.toOver ((b S).app _ r)).hom s).ι ∧
              ι₁ ≫ h = ((CatInfty.functor
                  ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up e.edge)
                    (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)).map
                      (g ≫ b (Δ[0] : SSet.{u}) ≫ pointCoCartesianFibrationsToCatInfty))).hom ≫
                  β t) ≫ (fibre (coCartesianFibrationCategory.toOver ((b S).app _ r)).hom t).ι) :
    ∃ e : ∀ S : SSet.{u},
        (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj InfinityCat.CatInfty.{u} ⟶
          coCartesianFibrationCategory S,
      (∀ S : SSet.{u}, InfinityCat.IsEquivalence (e S)) ∧
      (∀ (S T : SSet.{u}) (f : T ⟶ S),
        SSet.NatEquiv
          ((MonoidalClosed.pre (SSet.uliftFunctor.{u + 1, u}.map f)).app
              InfinityCat.CatInfty.{u} ≫ e T)
          (e S ≫ coCartesianFibrationPullback f)) ∧
      SSet.NatEquiv
        (MonoidalClosed.curry (snd (SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}))
            InfinityCat.CatInfty.{u}) ≫
          e (Δ[0] : SSet.{u}) ≫ pointCoCartesianFibrationsToCatInfty)
        (𝟙 InfinityCat.CatInfty.{u}) ∧
      ∀ (S : SSet.{u}) (F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ InfinityCat.CatInfty.{u})
        (X : (coCartesianFibrationCategory S) _⦋0⦌)
        (i : Edge ((e S).app _ (SSet.unitHomEquiv _ (MonoidalClosed.curry' F))) X),
        (coCartesianFibrationCategory S).IsInvertibleEdge i.edge →
        ∃ α : ∀ s : S _⦋0⦌, (InfinityCat.CatInfty.obj (F.app _ (ULift.up s))).obj ⟶
            coCartesianFibrationCategory.fibreAt X s,
          (∀ s, InfinityCat.IsEquivalence (α s)) ∧
          ∀ (s t : S _⦋0⦌) (a : Edge s t),
            (∃ P : coCartesianFibrationCategory.fibreAt X s ⟶
                coCartesianFibrationCategory.fibreAt X t,
              InfinityCat.IsAssociatedFunctor (coCartesianFibrationCategory.toOver X).hom a P) ∧
            ∀ P : coCartesianFibrationCategory.fibreAt X s ⟶
                coCartesianFibrationCategory.fibreAt X t,
              InfinityCat.IsAssociatedFunctor (coCartesianFibrationCategory.toOver X).hom a P →
              SSet.NatEquiv (α s ≫ P)
                ((InfinityCat.CatInfty.functor
                    ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up a.edge)
                      (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map F)).hom ≫
                  α t) := by
  have hN : ∀ S : SSet.{u}, Quasicategory (coCartesianFibrationCategory S) :=
    fun S => Straightening.quasicategory_coCartesianFibrationCategory S
  have : Quasicategory CatInfty.{u} :=
    quasicategory_of_iso (asIso pointCoCartesianFibrationsToCatInfty.{u})
  let P : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u})
  let pt : P _⦋0⦌ := ULift.up (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hP : ∀ n, Subsingleton (P.obj n) := fun n =>
    (stdSimplex.objEquiv.injective.comp ULift.down_injective).subsingleton
  let e : ∀ X : SSet.{u + 1}, (ihom P).obj X ⟶ X := fun X =>
    lift (SSet.const pt) (𝟙 _) ≫ (ihom.ev P).app X
  have he : ∀ {X Y : SSet.{u + 1}} (f : X ⟶ Y), (ihom P).map f ≫ e Y = e X ≫ f := fun f =>
    (ihom_map_comp_lift_const_ev pt f).trans (Category.assoc _ _ _).symm
  have hei : ∀ X, IsIso (e X) := fun X => isIso_lift_const_ev pt X
  have hcurry : curry (snd P CatInfty.{u}) ≫ e CatInfty.{u} = 𝟙 _ := by
    calc curry (snd P CatInfty.{u}) ≫ e _
        = lift (SSet.const pt) (𝟙 _) ≫ (P ◁ curry (snd P CatInfty.{u})) ≫
            (ihom.ev P).app _ := by
          rw [comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc,
            Category.id_comp]
      _ = 𝟙 _ := by
          rw [whiskerLeft_curry_ihom_ev_app]
          exact lift_snd _ _
  let p₀ : R Δ[0] ⟶ CatInfty.{u} := b Δ[0] ≫ pointCoCartesianFibrationsToCatInfty
  let r₀ : R Δ[0] ⟶ U := a Δ[0] ≫ e U
  have hp₀ : trivialFibrations p₀ :=
    trivialFibrations_comp (hb _) (trivialFibrations_of_isIso _)
  have hr₀ : trivialFibrations r₀ := trivialFibrations_comp (ha _) (trivialFibrations_of_isIso _)
  let Φ := fun S : SSet.{u} => InfinityCat.functorSpanMap hp₀ r₀ (ha S) (b S)
  have hsq : ∀ (S T : SSet.{u}) (f : T ⟶ S),
      SSet.NatEquiv ((pre (SSet.uliftFunctor.{u + 1, u}.map f)).app CatInfty.{u} ≫ Φ T)
        (Φ S ≫ coCartesianFibrationPullback f) :=
    fun S T f => natEquiv_symm (natEquiv_of_areNaturallyEquivalent
      (InfinityCat.areNaturallyEquivalent_functorSpanMap_square hp₀ (ha S) (ha T) _ (hwa f)
        (hwb f)))
  have hpt : SSet.NatEquiv (Φ Δ[0] ≫ pointCoCartesianFibrationsToCatInfty)
      (e CatInfty.{u}) := by
    have h := natEquiv_comp_right (natEquiv_of_areNaturallyEquivalent
      (InfinityCat.areNaturallyEquivalent_functorSpanMap (r₀ := r₀) (b := b Δ[0]) hp₀ (ha Δ[0])
        (φ := e _ ≫ inv pointCoCartesianFibrationsToCatInfty) (e (R Δ[0])) ?_ ?_))
        pointCoCartesianFibrationsToCatInfty
    · rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h
    · rw [← cancel_mono (e U), Category.assoc, he r₀]
    · rw [reassoc_of% (he p₀)]
      simp [p₀]
  refine ⟨Φ, fun S => InfinityCat.isEquivalence_functorSpanMap hp₀ hr₀ (ha S) (hb S), hsq, ?_,
    fun S F X i hi => ?_⟩
  · have h := natEquiv_comp_left (curry (snd P CatInfty.{u})) hpt
    rwa [hcurry] at h
  -- the functor into `R (Δ[0])` and the element of `R S` chosen by the span
  let K : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj S
  obtain ⟨z, hz, j, hj⟩ : ∃ z : (pullback ((ihom K).map r₀) (a S)) _⦋0⦌,
      (InfinityCat.functorSpanLeft p₀ r₀ (a S)).app _ z = SSet.unitHomEquiv _ (curry' F) ∧
        ∃ i : Edge ((b S).app _ ((pullback.snd ((ihom K).map r₀) (a S)).app _ z)) X,
          (coCartesianFibrationCategory S).IsInvertibleEdge i.edge :=
    ⟨(trivialFibrationSection (trivialFibrations_functorSpanLeft (r₀ := r₀) hp₀ (ha S))).app _
        (SSet.unitHomEquiv _ (curry' F)),
      congrArg (fun φ : (ihom K).obj CatInfty.{u} ⟶ (ihom K).obj CatInfty.{u} => φ.app _
        (SSet.unitHomEquiv _ (curry' F))) (trivialFibrationSection_comp
          (trivialFibrations_functorSpanLeft (r₀ := r₀) hp₀ (ha S))), i, hi⟩
  let y : ((ihom K).obj (R Δ[0])) _⦋0⦌ := (pullback.fst ((ihom K).map r₀) (a S)).app _ z
  let g : K ⟶ R Δ[0] := uncurry' ((SSet.unitHomEquiv _).symm y)
  have hy : SSet.unitHomEquiv _ (curry' g) = y := by
    rw [curry'_uncurry', Equiv.apply_symm_apply]
  have hmap : ∀ {V : SSet.{u + 1}} (f : R Δ[0] ⟶ V),
      SSet.unitHomEquiv _ (curry' (g ≫ f)) = ((ihom K).map f).app _ y := fun f => by
    rw [← hy, ← curry'_ihom_map]
    rfl
  have hF : g ≫ p₀ = F := by
    refine curry'_injective ((SSet.unitHomEquiv _).injective ?_)
    rw [hmap]
    exact hz
  subst hF
  obtain ⟨β, hβ, hβ'⟩ := hdata S g ((pullback.snd ((ihom K).map r₀) (a S)).app _ z) (by
    refine Eq.trans ?_ (hmap r₀).symm
    exact (congrArg (fun φ : pullback ((ihom K).map r₀) (a S) ⟶ _ => φ.app _ z)
      pullback.condition).symm)
  exact Straightening.exists_transport_equivalences _ β hβ hβ' j hj

end InfinityFoundations
