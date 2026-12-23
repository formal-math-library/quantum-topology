import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentNatZero
import Canon.Lemmas.HigherCat.CoherentRan

/-!
# Cells along which restriction of coherent transformations is a trivial fibration

Maps into the space of homotopy coherent natural transformations out of `P` are strict maps out of
`P` into the cotensor of the coherent resolution of the target. So a map of simplicial sets lifts
against restriction along `f` exactly when `f` lifts against a map between such cotensors, and
the maps of diagrams along which restriction is a trivial fibration are closed under coproducts,
cobase change, transfinite composition and retracts: it suffices to check them on the cells of a
small object argument.

## Main results

* `HigherFusion.coherentNat.hasLiftingProperty_precomp_iff`
* `HigherFusion.coherentNat.rlp_precomp_of_llp_rlp`
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  HigherCat

universe u

namespace HigherFusion.coherentNat

variable {D : Type} [SmallCategory D] {P P' G : D ⥤ SSet.{u}} {A K : SSet.{u}}

/-- The cotensor by `K` of the coherent resolution of a diagram. -/
abbrev resolvedPower (G : D ⥤ SSet.{u}) (K : SSet.{u}) : D ⥤ SSet.{u} :=
  coherentRan (𝟭 D) G ⋙ ihom K

/-- The map of cotensors of the coherent resolution induced by a map of exponents. -/
abbrev resolvedPowerMap (G : D ⥤ SSet.{u}) (i : A ⟶ K) : resolvedPower G K ⟶ resolvedPower G A :=
  Functor.whiskerLeft _ (MonoidalClosed.pre i)

/-- A coherent family with parameters in `K` as a strict map into the cotensor by `K` of the
coherent resolution of the target, and conversely. -/
noncomputable def toResolvedPower (φ : K ⟶ coherentNat P G) : P ⟶ resolvedPower G K :=
  let ψ := (coherentRan.homEquiv (𝟭 D) P G K).symm
    ⟨(HigherCat.coherentNat.universal P G).comap φ,
      (HigherCat.coherentNat.universal_isCoherent P G).comap φ⟩
  { app := fun d => curry ((β_ K (P.obj d)).hom ≫ ψ.app d)
    naturality := fun d d' g => by
      apply uncurry_injective
      have h := ψ.naturality g
      rw [uncurry_natural_left, uncurry_curry]
      refine Eq.trans ?_ (uncurry_natural_right _ _).symm
      refine Eq.trans ?_ (congrArg (· ≫ (coherentRan (𝟭 D) G).map g) (uncurry_curry _)).symm
      ext n ⟨x, a⟩
      exact congrArg (fun m => m.app n (a, x)) h }

/-- A strict map into the cotensor of the coherent resolution as a map into coherent
transformations. -/
noncomputable def ofResolvedPower (g : P ⟶ resolvedPower G K) : K ⟶ coherentNat P G :=
  let ψ : P ⊗ (Functor.const D).obj K ⟶ coherentRan (𝟭 D) G :=
    { app := fun d => (β_ (P.obj d) K).hom ≫ uncurry (g.app d)
      naturality := fun d d' h => by
        have e : K ◁ P.map h ≫ uncurry (g.app d') =
            uncurry (g.app d) ≫ (coherentRan (𝟭 D) G).map h :=
          (uncurry_natural_left _ _).symm.trans
            ((congrArg uncurry (g.naturality h)).trans (uncurry_natural_right _ _))
        ext n ⟨a, x⟩
        exact congrArg (fun m => m.app n (x, a)) e }
  HigherCat.coherentNat.ofFamily (coherentRan.toFamily ψ) (coherentRan.toFamily_isCoherent ψ)

/-- The family classified by `ofFamily` is the family. -/
theorem universal_comap_ofFamily (φ : CoherentFamily P G K) (h : φ.IsCoherent) :
    (HigherCat.coherentNat.universal P G).comap (HigherCat.coherentNat.ofFamily φ h) = φ := by
  funext m σ
  ext q ⟨a, t, x⟩
  refine congrArg (fun v => (φ m σ).app q ⟨a, t, v⟩) ?_
  exact (SSet.yonedaEquiv_symm_app_objEquiv_symm x (𝟙 q.unop)).trans
    (ConcreteCategory.congr_hom (K.map_id q) x)

/-- The two passages are inverse. -/
theorem ofResolvedPower_toResolvedPower (φ : K ⟶ coherentNat P G) :
    ofResolvedPower (toResolvedPower φ) = φ := by
  refine HigherCat.coherentNat.hom_ext_universal
    ((universal_comap_ofFamily _ (coherentRan.toFamily_isCoherent _)).trans ?_)
  refine Eq.trans (congrArg coherentRan.toFamily (NatTrans.ext (funext fun d => ?_)))
    (congrArg Subtype.val ((coherentRan.homEquiv (𝟭 D) P G K).apply_symm_apply
      ⟨_, (HigherCat.coherentNat.universal_isCoherent P G).comap φ⟩))
  change (β_ (P.obj d) K).hom ≫ uncurry (curry _) = _
  rw [uncurry_curry]
  exact SymmetricCategory.symmetry_assoc _ _ _

/-- The two passages are inverse. -/
theorem toResolvedPower_ofResolvedPower (g : P ⟶ resolvedPower G K) :
    toResolvedPower (ofResolvedPower g) = g := by
  refine NatTrans.ext (funext fun d => uncurry_injective ?_)
  refine (uncurry_curry _).trans ?_
  let ψ := (coherentRan.homEquiv (𝟭 D) P G K).symm
  refine (congrArg (fun e => (β_ K (P.obj d)).hom ≫ (ψ e).app d)
    (Subtype.ext (a2 := ⟨_, coherentRan.toFamily_isCoherent _⟩)
      (universal_comap_ofFamily _ (coherentRan.toFamily_isCoherent _)))).trans ?_
  refine (congrArg (fun e => (β_ K (P.obj d)).hom ≫ NatTrans.app e d)
    ((coherentRan.homEquiv (𝟭 D) P G K).symm_apply_apply _)).trans ?_
  exact SymmetricCategory.symmetry_assoc _ _ _

/-- Restriction of sources corresponds to composition. -/
theorem ofResolvedPower_comp (α : P' ⟶ P) (g : P ⟶ resolvedPower G K) :
    ofResolvedPower (α ≫ g) = ofResolvedPower g ≫ HigherCat.coherentNat.precomp α G := by
  refine HigherCat.coherentNat.hom_ext_universal
    ((universal_comap_ofFamily _ (coherentRan.toFamily_isCoherent _)).trans ?_)
  rw [CoherentFamily.comap_comp, ← HigherCat.coherentNat.universal_precomp,
    ← CoherentFamily.precomp_comap]
  unfold ofResolvedPower
  rw [universal_comap_ofFamily]
  funext m σ
  ext q ⟨a, t, x⟩
  rfl

/-- Restriction of parameters corresponds to the map of cotensors. -/
theorem comp_ofResolvedPower (i : A ⟶ K) (g : P ⟶ resolvedPower G K) :
    i ≫ ofResolvedPower g = ofResolvedPower (g ≫ resolvedPowerMap G i) := by
  refine HigherCat.coherentNat.hom_ext_universal ?_
  rw [CoherentFamily.comap_comp]
  unfold ofResolvedPower
  rw [universal_comap_ofFamily, universal_comap_ofFamily]
  funext m σ
  ext q ⟨a, t, x⟩
  have h : ∀ d, uncurry ((g ≫ resolvedPowerMap G i).app d) = i ▷ P.obj d ≫ uncurry (g.app d) :=
    fun d => by
      refine (uncurry_natural_left _ _).trans ?_
      change _ ≫ uncurry ((MonoidalClosed.pre i).app _) = _
      rw [uncurry_pre]
      exact whisker_exchange_assoc (g := g.app d) (f := i) _
  change _ = (((uncurry ((g ≫ resolvedPowerMap G i).app σ.left)).app q (x, a)).1 m σ).app q _
  rw [h]
  rfl

/-- A map of simplicial sets lifts against restriction of coherent transformations along `f`
exactly when `f` lifts against the induced map of cotensors of the resolved target. -/
theorem hasLiftingProperty_precomp_iff (i : A ⟶ K) (f : P' ⟶ P) (G : D ⥤ SSet.{u}) :
    HasLiftingProperty i (HigherCat.coherentNat.precomp f G) ↔
      HasLiftingProperty f (resolvedPowerMap G i) := by
  have inj : ∀ {Q : D ⥤ SSet.{u}} {L : SSet.{u}} {g g' : Q ⟶ resolvedPower G L},
      ofResolvedPower g = ofResolvedPower g' → g = g' := fun {Q L g g'} e => by
    rw [← toResolvedPower_ofResolvedPower g, e, toResolvedPower_ofResolvedPower]
  constructor
  · refine fun _ => ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq (ofResolvedPower b) i (HigherCat.coherentNat.precomp f G)
        (ofResolvedPower a) := ⟨by rw [← ofResolvedPower_comp, comp_ofResolvedPower, sq.w]⟩
    refine ⟨⟨⟨toResolvedPower sq'.lift, inj ?_, inj ?_⟩⟩⟩
    · rw [ofResolvedPower_comp, ofResolvedPower_toResolvedPower, sq'.fac_right]
    · rw [← comp_ofResolvedPower, ofResolvedPower_toResolvedPower, sq'.fac_left]
  · refine fun _ => ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq (toResolvedPower b) f (resolvedPowerMap G i) (toResolvedPower a) := ⟨inj (by
      rw [← comp_ofResolvedPower, ofResolvedPower_comp, ofResolvedPower_toResolvedPower,
        ofResolvedPower_toResolvedPower, sq.w])⟩
    refine ⟨⟨⟨ofResolvedPower sq'.lift, ?_, ?_⟩⟩⟩
    · rw [comp_ofResolvedPower, sq'.fac_right, ofResolvedPower_toResolvedPower]
    · rw [← ofResolvedPower_comp, sq'.fac_left, ofResolvedPower_toResolvedPower]

/-- **Trivial fibrations of coherent transformations are checked on cells**: if restriction along
every map of a class `W` lifts against monomorphisms, so does restriction along every map in the
saturation of `W`. -/
theorem rlp_precomp_of_llp_rlp {W : MorphismProperty (D ⥤ SSet.{u})}
    (h : ∀ ⦃S T : D ⥤ SSet.{u}⦄ (w : S ⟶ T), W w →
      (MorphismProperty.monomorphisms SSet.{u}).rlp (HigherCat.coherentNat.precomp w G))
    {f : P' ⟶ P} (hf : W.rlp.llp f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (HigherCat.coherentNat.precomp f G) :=
  fun _ _ i hi => (hasLiftingProperty_precomp_iff i f G).2
    (hf _ fun _ _ w hw => (hasLiftingProperty_precomp_iff i w G).1 (h w hw i hi))

end HigherFusion.coherentNat
