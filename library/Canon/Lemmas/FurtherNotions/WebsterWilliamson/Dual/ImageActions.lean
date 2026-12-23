import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.EulerMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ChernImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FlagTwists
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.PulledActions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SequenceOperators
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TorsionParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TwistedParts
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Derived

/-!
# Products with Chern classes and base change

Let `φ : T ⟶ S`, `p : G ⟶ T` and `q : G ⟶ T` be smooth maps of quotient stacks such that the inverse
image of a direct image for `φ` is the direct image for `p` of the inverse image for `q`. The
products with the Chern class of a character of `T` on the one side are those with the class of its
inverse image for `p` on the other side. On the constant sheaf of a closed part of `T`, the products
with Euler classes of quotients of characters become products of differences.

## Main results

* `FurtherNotions.WebsterWilliamson.comp_map_pulledAction`: base change for the products.
* `FurtherNotions.WebsterWilliamson.exists_directTwist_iso`: the constant sheaf on a closed part.
* `FurtherNotions.WebsterWilliamson.comp_map_pulledMap_eulerMap`: Euler classes.
-/

open CategoryTheory WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section General

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {U : D ⥤ C} {V : C ⥤ D}
  {Q : C ⥤ E} {V' : E ⥤ C} (β : V ⋙ U ≅ Q ⋙ V') {K : ℕ → C}

/-- Base change respects composites of differences. -/
theorem comp_map_chain_sub [Preadditive C] [Preadditive E] [V'.Additive] {r : ℕ}
    {x : Fin r → ∀ n, Q.obj (K n) ⟶ Q.obj (K (n + 1))} {y : Fin r → ∀ n, K n ⟶ K (n + 1)}
    {a : Fin r → ∀ n, U.obj (V.obj (K n)) ⟶ U.obj (V.obj (K (n + 1)))}
    (ha : ∀ i n, β.hom.app (K n) ≫ V'.map (x i n) = a i n ≫ β.hom.app (K (n + 1))) :
    β.hom.app (K 0) ≫ V'.map (chain fun i n ↦ x i n - Q.map (y i n)) =
      chain (fun i n ↦ a i n - U.map (V.map (y i n))) ≫ β.hom.app (K r) := by
  induction r with
  | zero => simp [chain]
  | succ r ih =>
    have h₁ : U.map (V.map (y (Fin.last r) r)) ≫ β.hom.app (K (r + 1)) =
        β.hom.app (K r) ≫ V'.map (Q.map (y (Fin.last r) r)) := β.hom.naturality _
    have h₂ := ih (x := x ∘ Fin.castSucc) (y := y ∘ Fin.castSucc) (a := a ∘ Fin.castSucc)
      fun i n ↦ ha i.castSucc n
    rw [chain, chain, V'.map_comp, V'.map_sub, Category.assoc, Preadditive.sub_comp, h₁, ← ha,
      ← Preadditive.comp_sub]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))

/-- Maps that commute, after base change. -/
theorem comp_map_map_eq {K₀ K₁ K₂ : C} {x : Q.obj K₀ ⟶ Q.obj K₁} {x' : Q.obj K₁ ⟶ Q.obj K₂}
    {a : U.obj (V.obj K₀) ⟶ U.obj (V.obj K₁)} {a' : U.obj (V.obj K₁) ⟶ U.obj (V.obj K₂)}
    (ha : β.hom.app K₀ ≫ V'.map x = a ≫ β.hom.app K₁)
    (ha' : β.hom.app K₁ ≫ V'.map x' = a' ≫ β.hom.app K₂) {y : K₀ ⟶ K₁} {y' : K₁ ⟶ K₂}
    (h : x ≫ Q.map y' = Q.map y ≫ x') : a ≫ U.map (V.map y') = U.map (V.map y) ≫ a' := by
  have h₁ : U.map (V.map y) ≫ β.hom.app K₁ = β.hom.app K₀ ≫ V'.map (Q.map y) := β.hom.naturality y
  have h₂ : U.map (V.map y') ≫ β.hom.app K₂ = β.hom.app K₁ ≫ V'.map (Q.map y') :=
    β.hom.naturality y'
  refine (cancel_mono (β.hom.app K₂)).1 ?_
  rw [Category.assoc, Category.assoc, h₂, ← ha', reassoc_of% h₁, ← reassoc_of% ha, ← V'.map_comp,
    ← V'.map_comp, h]

end General

open Charts

variable {k F : Type} [Field k] [Fintype k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {S T G : QuotientStack k} {φ : Map T S}
  (hφ : φ.IsSmooth)

/-- The Tate twist with a shift by two is an equivalence. -/
instance (S : QuotientStack k) : (tateShift F S ℓ).IsEquivalence :=
  have : (unitTwist S F (twistUnit k ℓ 1)).IsEquivalence :=
    (unitTwistEquivalence S F (twistUnit k ℓ 1)).isEquivalence_functor
  inferInstance

/-- The action of a difference on the inverse image of the constant sheaf on a closed part. -/
theorem pulledMap_sub (V : OpenPart S) {b b' : ℤ}
    (m m' : constantTwist F ℓ T b ⟶ constantTwist F ℓ T b') :
    pulledMap hφ V (m - m') = pulledMap hφ V m - pulledMap hφ V m' := by
  simp [pulledMap, Functor.map_sub]

variable [IsAlgClosed F] (J : UnitsResolution.{0, 0} k) {p q : Map G T} (hp : p.IsSmooth)
  (hq : q.IsSmooth)
  {α : (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus ⋙ (inverseImage hp ℤ_[ℓ]).mapDerivedPlus ≅
    (inverseImage (F := F) hφ ℤ_[ℓ]).mapDerivedPlus ⋙ (inverseImage hq ℤ_[ℓ]).mapDerivedPlus}
  (hα : RespectsSquare α (tateShiftPullIso F ℓ hφ) (tateShiftPullIso F ℓ hp)
    (tateShiftPullIso F ℓ hφ) (tateShiftPullIso F ℓ hq))
  {β : (inverseImage (F := F) hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus ⋙
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus ≅
    (inverseImage hq ℤ_[ℓ]).mapDerivedPlus ⋙
      (inverseImage hp ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus}
  (hβ : ∀ K, (inverseImage hp ℤ_[ℓ]).mapDerivedPlus.map (β.hom.app K) ≫
        (Adjunction.ofIsLeftAdjoint (inverseImage hp ℤ_[ℓ])).derivedPlus.counit.app _ =
      α.hom.app _ ≫ (inverseImage hq ℤ_[ℓ]).mapDerivedPlus.map
        ((Adjunction.ofIsLeftAdjoint (inverseImage hφ ℤ_[ℓ])).derivedPlus.counit.app K))

include hα hβ

/-- **Base change** for products with Chern classes. -/
theorem comp_map_pulledAction {K K' : WeilComplex T F ℓ} (hK : IsLevelTorsion ℓ K)
    (τ : (tateShift F T ℓ).obj K ≅ K') (χ : Character T) :
    β.hom.app K ≫ (inverseImage (F := F) hp ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
        (pulledAction hq J hK τ (χ.pullback p)) =
      pulledAction hφ J (hK.directImage hφ) (asIso (adjointTwist (tateShiftPullIso F ℓ hφ)
        (Adjunction.ofIsLeftAdjoint (inverseImage hφ ℤ_[ℓ])).derivedPlus K) ≪≫
          (inverseImage (F := F) hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.mapIso τ) χ ≫
        β.hom.app K' := by
  have h₁ := inverseImage_chernAction ℓ @hp J (χ := χ) rfl
    ((hK.directImage @hφ).inverseImage @hφ)
  have h₂ := (χ.pullback p).chernAction_naturality ℓ J (α.hom.app _ ≫
    (inverseImage hq ℤ_[ℓ]).mapDerivedPlus.map
      ((Adjunction.ofIsLeftAdjoint (inverseImage hφ ℤ_[ℓ])).derivedPlus.counit.app K))
        (((hK.directImage @hφ).inverseImage @hφ).inverseImage @hp) (hK.inverseImage @hq)
  exact comp_map_twistedClass (tateShiftPullIso F ℓ hφ) _ _ (tateShiftPullIso F ℓ hp)
    (tateShiftPullIso F ℓ hq) hβ hα ((Category.assoc _ _ _).symm.trans (h₂.trans
      ((congrArg (· ≫ _) h₁.symm).trans (Category.assoc _ _ _)))) τ.hom

section Constant

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{w} k F ℓ} (hc : ∀ {S : QuotientStack k} (χ : Character S) {b b' : ℤ}
    (h : b + 1 = b'), χ.chernAction ℓ J (isLevelTorsion_constantTwist F S ℓ b) ≫
      (tateShiftConstantIso F S ℓ h).hom = chernMap c χ h) (V : OpenPart T)

include hc

/-- Base change for the constant sheaf on a closed part. -/
theorem exists_directTwist_iso {b b' : ℤ} (h : b + 1 = b') :
    ∃ τ : (tateShift F S ℓ).obj ((inverseImage hφ
          ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.obj (partTwist F ℓ V b)) ≅
        (inverseImage hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.obj (partTwist F ℓ V b'),
      ∀ χ : Character T, β.hom.app (partTwist F ℓ V b) ≫
          (inverseImage (F := F) hp ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
            (pulledMap hq V (chernMap c (χ.pullback p) h)) =
        pulledAction hφ J ((isLevelTorsion_partTwist F ℓ V b).directImage hφ) τ χ ≫
          β.hom.app (partTwist F ℓ V b') := by
  obtain ⟨τ, hτ⟩ := exists_closedPart_unitTwist_iso (twistUnit k ℓ 1) 2 V
    (tateShiftConstantIso F _ ℓ h)
  refine ⟨_, fun χ ↦ Eq.trans ?_ (comp_map_pulledAction @hφ J @hp @hq hα hβ
    (isLevelTorsion_partTwist F ℓ V b) τ χ)⟩
  rw [pulledAction_partTwist @hq J hc h (isLevelTorsion_partTwist F ℓ V b) hτ]

omit [IsAlgClosed F] hα hβ hc in
/-- The action of an Euler class on the inverse image of the constant sheaf on a closed part. -/
theorem pulledMap_eulerMap {r : ℕ} (χ : Fin r → Character G) {b : ℕ → ℤ}
    (hb : ∀ n, b n + 1 = b (n + 1)) (h : b 0 + r = b r) : pulledMap hq V (eulerMap c χ h) =
      chain (A := fun n ↦ (inverseImage hq ℤ_[ℓ]).mapDerivedPlus.obj (partTwist F ℓ V (b n)))
        fun i n ↦ pulledMap hq V (chernMap c (χ i) (hb n)) := by
  induction r with
  | zero =>
    rw [eulerMap_zero]
    simp [pulledMap, chain]
  | succ r ih =>
    have h₁ : b 0 + r = b r := by
      have := hb r
      push_cast at h
      lia
    rw [eulerMap_succ c χ h h₁ (hb r), ← pulledMap_comp, ih (χ ∘ Fin.castSucc) h₁]
    rfl

omit hα hβ hc in
/-- The Chern class of a quotient of characters. -/
theorem chernMap_div (χ χ' : Character S) {b b' : ℤ} (h : b + 1 = b') :
    chernMap c (χ / χ') h = chernMap c χ h - chernMap c χ' h := by
  have h₁ := congrArg (twistExt · (b := b) (b' := b') (by push_cast; lia))
    (c.chern_mul (χ / χ') χ' h)
  rw [div_mul_cancel] at h₁
  exact eq_sub_of_add_eq (h₁.trans (extShift_add _ _ _)).symm

omit hα hβ hc

variable {b : ℕ → ℤ} (hb : ∀ n, b n + 1 = b (n + 1))
  {τ : ∀ n, (tateShift F S ℓ).obj ((inverseImage hφ
      ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.obj (partTwist F ℓ V (b n))) ≅
    (inverseImage hφ ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.obj (partTwist F ℓ V (b (n + 1)))}
  (hτ : ∀ n (χ : Character T), β.hom.app (partTwist F ℓ V (b n)) ≫
      (inverseImage (F := F) hp ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
        (pulledMap hq V (chernMap c (χ.pullback p) (hb n))) =
    pulledAction hφ J ((isLevelTorsion_partTwist F ℓ V (b n)).directImage hφ) (τ n) χ ≫
      β.hom.app (partTwist F ℓ V (b (n + 1))))

include hτ

/-- Base change for the product with an Euler class. -/
theorem comp_map_pulledMap_eulerMap {r : ℕ} (χ χ' : Fin r → Character T) (h : b 0 + r = b r) :
    β.hom.app (partTwist F ℓ V (b 0)) ≫
        (inverseImage (F := F) hp ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map
          (pulledMap hq V (eulerMap c (fun i ↦ (χ i).pullback p / (χ' i).pullback q) h)) =
      chain (A := fun n ↦ (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.obj ((inverseImage hφ
          ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.obj (partTwist F ℓ V (b n)))) (fun i n ↦
        pulledAction hφ J ((isLevelTorsion_partTwist F ℓ V (b n)).directImage hφ) (τ n) (χ i) -
          (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map ((inverseImage hφ
            ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map ((closedPart F ℤ_[ℓ] V false).map
              (chernMap c (χ' i) (hb n))))) ≫ β.hom.app (partTwist F ℓ V (b r)) := by
  rw [pulledMap_eulerMap @hq V _ hb h]
  have h₁ (i : Fin r) (n : ℕ) :
      pulledMap hq V (chernMap c ((χ i).pullback p / (χ' i).pullback q) (hb n)) =
        pulledMap hq V (chernMap c ((χ i).pullback p) (hb n)) -
          (inverseImage hq ℤ_[ℓ]).mapDerivedPlus.map
            ((closedPart F ℤ_[ℓ] V false).map (chernMap c (χ' i) (hb n))) := by
    rw [chernMap_div, pulledMap_sub, pulledMap_chernMap @hq V c rfl]
  simp only [h₁]
  exact comp_map_chain_sub β fun i n ↦ hτ n (χ i)

/-- The products with Chern classes commute with those on the direct image. -/
theorem pulledAction_comp_map (χ χ' : Character T) (n : ℕ) :
    pulledAction hφ J ((isLevelTorsion_partTwist F ℓ V (b n)).directImage hφ) (τ n) χ ≫
        (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map ((inverseImage hφ
          ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map ((closedPart F ℤ_[ℓ] V false).map
            (chernMap c χ' (hb (n + 1))))) =
      (inverseImage hφ ℤ_[ℓ]).mapDerivedPlus.map ((inverseImage hφ
          ℤ_[ℓ]).rightAdjoint.rightDerivedFunctorPlus.map ((closedPart F ℤ_[ℓ] V false).map
            (chernMap c χ' (hb n)))) ≫
        pulledAction hφ J ((isLevelTorsion_partTwist F ℓ V (b (n + 1))).directImage hφ)
          (τ (n + 1)) χ := by
  refine comp_map_map_eq β (hτ n χ) (hτ (n + 1) χ) ?_
  rw [← pulledMap_chernMap @hq V c rfl, ← pulledMap_chernMap @hq V c rfl, pulledMap_comp,
    pulledMap_comp, chernMap_comp_chernMap]

end Constant

end FurtherNotions.WebsterWilliamson
