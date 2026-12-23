import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationFunctors
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.Knorrer.Adjoints

/-!
# Units with constant coefficients

The unit of the adjunction between the push-forward from a subspace of the right kind and the
twisted restriction to it is a linear map with constant coefficients.

## Main definitions

* `FurtherTheory.IsUnitMap`: a linear map that is such a unit.

## Main results

* `FurtherTheory.IsUnitMap.comp`: the composite of two of them.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open MatrixFactorization.EquivariantFactorization (IsConstantMap)
open FurtherTheory.EquivariantSplitting (constC)

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S U : BorelSpace G R₀ n ℓ}

/-- The functor to the homotopy category. -/
abbrev toHomotopy (F : S.Point → ℂ) :
    MixedFactorization S F ⥤ LargeHomotopyCategory S F (split := false) :=
  CategoryTheory.Quotient.functor _

section Pullback

variable (i : Morphism Z S) (χ : EquivGroup G n ℓ →* ℂˣ)
  (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (p : ℕ) {F : S.Point → ℂ}

/-- The pullback along `i`, twisted by `χ` and shifted `p` times. -/
abbrev twistedPullback : MixedFactorization S F ⥤
    MixedFactorization Z fun z => F (i.toFun z) :=
  i.pullback ⋙ characterTwist χ hχ ⋙ shiftParity p

/-- The pullback along `i`, twisted by `χ` and shifted `p` times, on the homotopy categories. -/
abbrev twistedPullbackHomotopy : LargeHomotopyCategory S F (split := false) ⥤
    LargeHomotopyCategory (split := false) Z fun z => F (i.toFun z) :=
  i.pullbackHomotopy ⋙ characterTwistHomotopy χ hχ ⋙ shiftParityHomotopy p

variable {X Y : MixedFactorization S F} {L : X.carrier →ₗ[ℂ] Y.carrier}

theorem isConstantMap_twistedPullback (h : IsConstantMap X Y L) :
    IsConstantMap ((twistedPullback i χ hχ p).obj X) ((twistedPullback i χ hχ p).obj Y) L where
  map_rep g v := (_root_.map_smul L _ _).trans (congrArg _ ((h.pullback i).map_rep g v))
  map_sign v := (_root_.map_smul L _ _).trans (congrArg _ ((h.pullback i).map_sign v))
  map_total v T z := (congrArg L (congrFun (congrFun (total_twistShift (i.pullbackObj X) _) T)
    z)).trans (((h.pullback i).map_total v T z).trans
      (congrFun (congrFun (total_twistShift (i.pullbackObj Y) _) T) z).symm)

theorem twistedPullback_map_hom (h : IsConstantMap X Y L) :
    (twistedPullback i χ hχ p).map h.hom = (isConstantMap_twistedPullback i χ hχ p h).hom :=
  EquivariantFactorization.Hom.ext (i.comap_single_empty L)

end Pullback

/-- A linear map that is, with constant coefficients, a map to the twisted pullback of `P` through
which all maps to twisted pullbacks factor in one way, up to homotopy. -/
structure IsUnitMap (i : Morphism Z S) (χ : EquivGroup G n ℓ →* ℂˣ)
    (hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ) (p : ℕ) {F : S.Point → ℂ}
    (M : MixedFactorization Z fun z => F (i.toFun z)) (P : MixedFactorization S F)
    (L : M.carrier →ₗ[ℂ] P.carrier) : Prop where
  isConstant : IsConstantMap M ((twistedPullback i χ hχ p).obj P) L
  bijective : ∀ X, Function.Bijective fun g : (toHomotopy F).obj P ⟶ X =>
    (toHomotopy _).map isConstant.hom ≫ (twistedPullbackHomotopy i χ hχ p).map g

variable {i : Morphism Z S} {j : Morphism S U} {χ ψ : EquivGroup G n ℓ →* ℂˣ}
  {hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ}
  {hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ} {p q : ℕ} {F : U.Point → ℂ}

theorem IsUnitMap.comp {M : MixedFactorization Z fun z => F (j.toFun (i.toFun z))}
    {K : MixedFactorization S fun z => F (j.toFun z)} {P : MixedFactorization U F}
    {L : M.carrier →ₗ[ℂ] K.carrier} {L' : K.carrier →ₗ[ℂ] P.carrier}
    (h : IsUnitMap i χ hχ p M K L) (h' : IsUnitMap j ψ hψ q K P L') :
    IsUnitMap (i.comp j) (χ * ψ) (mul_character_mem hχ hψ) (p + q) M P (L' ∘ₗ L) where
  isConstant := h.isConstant.comp ((isConstantMap_twistedPullback i χ hχ p h'.isConstant).comp
    (twistedPullbackComp i j P).isConstant)
  bijective X := by
    let α := twistedPullbackHomotopyComp (F := F) (hχ := hχ) (hψ := hψ) (p := p) (q := q) i j
    let T := twistedPullbackHomotopy (F := fun z => F (j.toFun z)) i χ hχ p
    let c' := isConstantMap_twistedPullback i χ hχ p h'.isConstant
    let c := c'.comp (twistedPullbackComp i j P).isConstant
    have e : (toHomotopy _).map (h.isConstant.comp c).hom = (toHomotopy _).map h.isConstant.hom ≫
        T.map ((toHomotopy _).map h'.isConstant.hom) ≫ α.hom.app ((toHomotopy F).obj P) :=
      (congrArg (toHomotopy _).map (IsConstantMap.hom_comp h.isConstant c).symm).trans
        (((toHomotopy _).map_comp _ _).trans (congrArg (_ ≫ ·) ((congrArg (toHomotopy _).map
          (IsConstantMap.hom_comp c' (twistedPullbackComp i j P).isConstant).symm).trans
            (((toHomotopy _).map_comp _ _).trans (congrArg (fun f => (toHomotopy _).map f ≫ _)
              (twistedPullback_map_hom i χ hχ p h'.isConstant).symm)))))
    refine (congrArg Function.Bijective (funext fun g => ?_)).mp
      ((α.app X).homToEquiv.bijective.comp ((h.bijective _).comp (h'.bijective X)))
    refine Eq.trans ?_ (congrArg (· ≫ _) e).symm
    have key : ∀ {K' X' : LargeHomotopyCategory (split := false) S fun z => F (j.toFun z)}
        (a : (toHomotopy _).obj M ⟶ T.obj ((toHomotopy _).obj K)) (b : (toHomotopy _).obj K ⟶ K')
        (x : K' ⟶ X')
        {u u' : LargeHomotopyCategory (split := false) Z fun z => F (j.toFun (i.toFun z))}
        (s : T.obj K' ⟶ u) (s' : T.obj X' ⟶ u') (y : u ⟶ u') (_ : T.map x ≫ s' = s ≫ y),
        (a ≫ T.map (b ≫ x)) ≫ s' = (a ≫ T.map b ≫ s) ≫ y := by
      intro K' X' a b x u u' s s' y hy
      simp [hy]
    exact key _ _ _ _ _ _ (α.hom.naturality g)

/-- The inclusion in the line of an equation is a unit. -/
theorem Equation.isUnitMap (E : Equation Z S) {F : S.Point → ℂ}
    (M : MixedFactorization Z fun z => F (E.toFun z)) (hF : F ∈ S.ring)
    (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) :
    IsUnitMap E.incl E.twist E.twist_mem 1 M (E.koszul M hF hF') (E.koszulInr M hF hF') := by
  let L := E.koszulInr M hF hF'
  have hu : ∀ m, cochainMap (E.unit hF hF' M) m = valueC L m := fun m => by
    obtain ⟨m, rfl⟩ := E.res_surjective m
    exact (E.cochainMap_unit hF hF' M m).trans (E.res_valueC L m)
  have hc : IsConstantMap M ((twistedPullback E.incl E.twist E.twist_mem 1).obj
      (E.koszul M hF hF')) L :=
    { map_rep := fun g w => Prod.ext (((congrArg ((E.twist g : ℂ) • ·) (map_zero (M.rep g))).trans
        (smul_zero _)).symm) (by
          show M.rep g w = (E.twist g : ℂ) • (((E.twist g)⁻¹ : ℂˣ) : ℂ) • M.rep g w
          rw [smul_smul, Units.mul_inv, one_smul])
      map_sign := fun w => Prod.ext (((congrArg (((-1 : ℂ) ^ 1) • ·) (map_zero M.sign)).trans
        (smul_zero _)).symm) (by
          show M.sign w = (-1 : ℂ) ^ 1 • -M.sign w
          rw [pow_one, neg_smul, one_smul, neg_neg])
      map_total := fun w T z => by
        have h := cochainMap_cochainTotal (E.unit hF hF' M) (constC w)
        rw [hu, hu] at h
        exact (congrFun (congrFun (congrArg Subtype.val h) T) z).trans (congrFun (congrFun
          (congrArg Subtype.val (congrArg (cochainTotal (E.dualPullback.obj (E.koszul M hF hF')))
            (valueC_constC L w))) T) z) }
  have e : hc.hom = E.unit hF hF' M := cochainMap_injective fun m =>
    (Subtype.ext (hc.act_eq m.1)).trans (hu m).symm
  refine ⟨hc, fun X => ?_⟩
  rw [e]
  refine ⟨fun f f' h => ?_, fun g => ?_⟩
  · obtain ⟨f, rfl⟩ := (toHomotopy _).map_surjective f
    obtain ⟨f', rfl⟩ := (toHomotopy _).map_surjective f'
    exact CategoryTheory.Quotient.sound _ (E.homotopic_of_unit_comp hF hF'
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 h))
  · obtain ⟨g, rfl⟩ := (toHomotopy _).map_surjective g
    obtain ⟨f, rfl⟩ := E.exists_unit_comp hF hF' g
    exact ⟨(toHomotopy _).map f, rfl⟩

/-- On the subspace of all points, an isomorphism with the restriction is a unit. -/
theorem isUnitMap_of_forall_mem {V : SubMulAction (EquivGroup G n ℓ) S.Point}
    [Fact (S.IsClosedLocus V)] (hV : ∀ z, z ∈ V) {F : S.Point → ℂ}
    {M : MixedFactorization (S.restrictSpace V) fun z => F z.1}
    {P : MixedFactorization S F} (c : ConstantIso M ((S.inclusion V).pullbackObj P))
    (h : (fun h => ((1 : EquivGroup G n ℓ →* ℂˣ) h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    IsUnitMap (S.inclusion V) 1 h 0 M P c.toEquiv.toLinearMap := by
  let i := S.inclusion V
  let d := twistOne _ h (i.pullbackObj P)
  let β : i.pullbackHomotopy (F := F) ≅ twistedPullbackHomotopy i 1 h 0 :=
    CategoryTheory.Quotient.natIsoLift _ (homotopyNatIso (A := i.pullback)
      (B := twistedPullback i 1 h 0) (fun X => twistOne _ h (i.pullbackObj X)) fun f =>
        ConstantIso.natural_refl (i.pullbackMap f))
  have hc : IsConstantMap M ((twistedPullback i 1 h 0).obj P) c.toEquiv.toLinearMap :=
    c.isConstant.comp d.isConstant
  refine ⟨hc, fun X => ?_⟩
  let e := wholeEquivalence S hV F
  let c' := (toHomotopy _).mapIso c.iso
  have hT : (toHomotopy _).map hc.hom = c'.hom ≫ β.hom.app ((toHomotopy F).obj P) :=
    (congrArg (toHomotopy _).map (ConstantIso.iso_hom_trans c d)).trans
      ((toHomotopy _).map_comp _ _)
  refine (congrArg Function.Bijective (funext fun g => ?_)).mp
    ((β.app X).homToEquiv.bijective.comp (c'.symm.homFromEquiv.bijective.comp
      (⟨e.functor.map_injective, e.functor.map_surjective⟩ :
        Function.Bijective fun g : (toHomotopy F).obj P ⟶ X => e.functor.map g)))
  exact (Category.assoc _ _ _).trans ((congrArg (c'.hom ≫ ·) (β.hom.naturality g)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hT.symm)))

end FurtherTheory
