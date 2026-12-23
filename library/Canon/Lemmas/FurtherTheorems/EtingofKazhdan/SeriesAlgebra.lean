/-
Morphisms and monoid objects of topologically free modules, on formal series.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesRealisation

/-!
# Morphisms and monoid objects on formal series

The realisation of the category `FormalHom.SeriesModule k` by modules of formal series is faithful,
and full in a strong sense: a linear map on constant series and a bilinear map between modules of
formal series come from morphisms.  So a structure of algebra over `k⟦ħ⟧` on the module `V⟦ħ⟧` is
the same as a structure of monoid object on `V`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.constElt`: a vector, as a constant formal series.

## Main results

* `FurtherTheorems.EtingofKazhdan.series_hom_ext_pair`: morphisms out of a tensor product are
  determined by their values at the elements `x ⊠ y`.
* `FurtherTheorems.EtingofKazhdan.exists_series_map`: a linear map on constant series comes from a
  morphism.
* `FurtherTheorems.EtingofKazhdan.exists_monObj`: an algebra structure comes from a monoid object.
-/

universe u w

open CategoryTheory MonoidalCategory FormalHom
open FormalHom.Series (ofHom)
open scoped TensorProduct PowerSeries MonObj

namespace FurtherTheorems.EtingofKazhdan

variable {k : Type u} [CommRing k]

section Constant

variable {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The constant series of a sum. -/
theorem constSeries_add (v w : V) : constSeries (v + w) = constSeries v + constSeries w :=
  Series.ext (funext fun n => by cases n <;> simp [constSeries])

/-- The constant series of a multiple. -/
theorem constSeries_smul (c : k) (v : V) :
    constSeries (c • v) = (PowerSeries.C c : k⟦X⟧) • constSeries v :=
  Series.mk_single_smul k c v

/-- A semilinear map to a module of formal series is the restriction of a linear map to the constant
series. -/
theorem exists_ofHom_constSeries (a : V →ₛₗ[(PowerSeries.C : k →+* k⟦X⟧)] Series W) :
    ∃ f : ℕ → V →ₗ[k] W, ∀ v, ofHom f (constSeries v) = a v :=
  ⟨fun n =>
    { toFun := fun v => (a v).coeff n
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun c v => by
        rw [map_smulₛₗ]
        exact congrFun (Series.coeff_C_smul c _) n },
    fun v => Series.ext (funext fun n => coeff_ofHom_constSeries _ _ n)⟩

/-- A bilinear map between modules of formal series is a linear map out of the completed tensor
product. -/
theorem exists_ofHom_tmulBilin (B : Series U →ₗ[k⟦X⟧] Series V →ₗ[k⟦X⟧] Series W) :
    ∃ a : ℕ → U ⊗[k] V →ₗ[k] W, ∀ x y, ofHom a (Series.tmulBilin k U V x y) = B x y := by
  let b : ∀ n : ℕ, U →ₗ[k] V →ₗ[k] W := fun n =>
    LinearMap.mk₂ k (fun x y => Series.coeff (B (constSeries x) (constSeries y)) n)
      (fun x x' y => by rw [constSeries_add, map_add, LinearMap.add_apply]; rfl)
      (fun c x y => by
        rw [constSeries_smul, map_smul, LinearMap.smul_apply]
        exact congrFun (Series.coeff_C_smul c _) n)
      (fun x y y' => by rw [constSeries_add, map_add]; rfl)
      (fun c x y => by
        rw [constSeries_smul, map_smul]
        exact congrFun (Series.coeff_C_smul c _) n)
  have h : (Series.tmulBilin k U V).compr₂ (ofHom fun n => TensorProduct.lift (b n)) = B :=
    series_hom_ext₂ fun x y => by
      rw [LinearMap.compr₂_apply, tmulBilin_constSeries]
      exact Series.ext (funext fun n => coeff_ofHom_constSeries _ _ n)
  exact ⟨fun n => TensorProduct.lift (b n), LinearMap.congr_fun₂ h⟩

end Constant

/-- A vector, as a constant formal series. -/
noncomputable def constElt (V : SeriesModule.{u, w} k) :
    V.carrier →ₛₗ[(PowerSeries.C : k →+* k⟦X⟧)] (seriesRealisation k).obj V where
  toFun := constSeries
  map_add' := constSeries_add
  map_smul' := constSeries_smul

variable {U V W Z : SeriesModule.{u, w} k}

instance : IsHausdorff (Ideal.span {(PowerSeries.X : k⟦X⟧)}) ((seriesRealisation k).obj V) :=
  (Series.isAdicComplete (k := k) (V := V.carrier)).toIsHausdorff

/-- A formal series is congruent to a constant one modulo `ħ`. -/
theorem exists_eq_constElt_add_smul (x : (seriesRealisation k).obj V) :
    ∃ v z, x = constElt V v + (PowerSeries.X : k⟦X⟧) • z := by
  obtain ⟨z, hz⟩ := Series.exists_eq_mk_single_add_X_smul k (V := V.carrier) x
  exact ⟨_, z, hz⟩

/-- The tensor product of constant series is constant. -/
theorem pair_constElt (v : V.carrier) (w : W.carrier) :
    (seriesRealisation k).pair (constElt V v) (constElt W w) = constElt (V ⊗ W) (v ⊗ₜ[k] w) :=
  tmulBilin_constSeries v w

/-- A constant morphism on constant series. -/
theorem map_const_constElt (f : V.carrier →ₗ[k] W.carrier) (v : V.carrier) :
    (seriesRealisation k).map (⟨const f⟩ : V ⟶ W) (constElt V v) = constElt W (f v) :=
  ofHom_const_constSeries f v

/-- Linear maps between modules of formal series that agree at constant series are equal. -/
theorem series_linearMap_ext
    {F G : (seriesRealisation k).obj V →ₗ[k⟦X⟧] (seriesRealisation k).obj W}
    (h : ∀ v, F (constElt V v) = G (constElt V v)) : F = G :=
  series_hom_ext h

/-- Morphisms with the same values at constant series are equal. -/
theorem series_map_injective {f g : V ⟶ W}
    (h : ∀ v, (seriesRealisation k).map f (constElt V v) =
      (seriesRealisation k).map g (constElt V v)) : f = g :=
  SeriesModule.hom_ext (Series.ofHom_injective (series_hom_ext h))

/-- A semilinear map to a module of formal series is the restriction of a morphism to the constant
series. -/
theorem exists_series_map
    (a : V.carrier →ₛₗ[(PowerSeries.C : k →+* k⟦X⟧)] (seriesRealisation k).obj W) :
    ∃ f : V ⟶ W, ∀ v, (seriesRealisation k).map f (constElt V v) = a v := by
  obtain ⟨f, hf⟩ := exists_ofHom_constSeries (k := k) (V := V.carrier) (W := W.carrier) a
  exact ⟨⟨f⟩, hf⟩

/-- Every bilinear map between modules of formal series comes from a morphism out of the tensor
product. -/
theorem exists_series_map_pair (B : (seriesRealisation k).obj U →ₗ[k⟦X⟧]
      (seriesRealisation k).obj V →ₗ[k⟦X⟧] (seriesRealisation k).obj W) :
    ∃ f : U ⊗ V ⟶ W, ∀ x y, (seriesRealisation k).map f ((seriesRealisation k).pair x y) =
      B x y := by
  obtain ⟨a, ha⟩ := exists_ofHom_tmulBilin (k := k) (U := U.carrier) (V := V.carrier)
    (W := W.carrier) B
  exact ⟨⟨a⟩, ha⟩

/-- Linear maps from the formal series of a tensor product that agree at the elements `x ⊠ y` are
equal. -/
theorem series_linearMap_ext_pair
    {F G : (seriesRealisation k).obj (U ⊗ V) →ₗ[k⟦X⟧] (seriesRealisation k).obj W}
    (h : ∀ x y, F ((seriesRealisation k).pair x y) = G ((seriesRealisation k).pair x y)) :
    F = G := by
  refine series_linearMap_ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => exact (congrArg F (map_zero _)).trans ((map_zero F).trans
      ((map_zero G).symm.trans (congrArg G (map_zero _).symm)))
  | tmul v w => rw [← pair_constElt, h]
  | add s t hs ht => exact (congrArg F (map_add _ s t)).trans ((map_add F _ _).trans
      ((congrArg₂ (· + ·) hs ht).trans ((map_add G _ _).symm.trans
        (congrArg G (map_add _ s t).symm))))

/-- Morphisms out of a tensor product are determined by their values at the elements `x ⊠ y`. -/
theorem series_hom_ext_pair {f g : U ⊗ V ⟶ W}
    (h : ∀ x y, (seriesRealisation k).map f ((seriesRealisation k).pair x y) =
      (seriesRealisation k).map g ((seriesRealisation k).pair x y)) : f = g :=
  series_map_injective fun t => LinearMap.congr_fun (series_linearMap_ext_pair h) (constElt _ t)

/-- Morphisms out of a triple tensor product are determined by their values at the elements
`(x ⊠ y) ⊠ z`. -/
theorem series_hom_ext_pair_pair {f g : (U ⊗ V) ⊗ W ⟶ Z}
    (h : ∀ x y z, (seriesRealisation k).map f
        ((seriesRealisation k).pair ((seriesRealisation k).pair x y) z) =
      (seriesRealisation k).map g
        ((seriesRealisation k).pair ((seriesRealisation k).pair x y) z)) : f = g := by
  refine SeriesModule.hom_ext (funext fun n => TensorProduct.ext_threefold fun x y z => ?_)
  have h1 := h (constElt U x) (constElt V y) (constElt W z)
  rw [pair_constElt, pair_constElt] at h1
  have h2 := congrArg (fun z : Series Z.carrier => z.coeff n) h1
  exact (coeff_ofHom_constSeries _ _ _).symm.trans (h2.trans (coeff_ofHom_constSeries _ _ _))

/-- Morphisms out of the unit object are determined by their value at the unit element. -/
theorem series_hom_ext_one {f g : 𝟙_ (SeriesModule.{u, w} k) ⟶ V}
    (h : (seriesRealisation k).map f (seriesRealisation k).one =
      (seriesRealisation k).map g (seriesRealisation k).one) : f = g := by
  refine series_map_injective fun c => ?_
  have h1 : constElt (𝟙_ (SeriesModule.{u, w} k)) c =
      (PowerSeries.C c.down : k⟦X⟧) • (seriesRealisation k).one := by
    refine Eq.trans ?_ ((constElt (𝟙_ (SeriesModule.{u, w} k))).map_smulₛₗ c.down (ULift.up 1))
    exact congrArg _ (ULift.down_injective (mul_one _).symm)
  rw [h1, map_smul, map_smul, h]

/-- An algebra structure on a module of formal series comes from a monoid object. -/
theorem exists_monObj (B : (seriesRealisation k).obj V →ₗ[k⟦X⟧]
      (seriesRealisation k).obj V →ₗ[k⟦X⟧] (seriesRealisation k).obj V)
    (e : (seriesRealisation k).obj V) (h₁ : ∀ x, B e x = x) (h₂ : ∀ x, B x e = x)
    (h₃ : ∀ x y z, B (B x y) z = B x (B y z)) :
    ∃ _ : MonObj V, (∀ x y : (seriesRealisation k).obj V, x * y = B x y) ∧
      (1 : (seriesRealisation k).obj V) = e := by
  obtain ⟨m, hm⟩ := exists_series_map_pair B
  obtain ⟨j, hj⟩ := exists_series_map (V := 𝟙_ (SeriesModule.{u, w} k)) (W := V)
    { toFun := fun c => (PowerSeries.C c.down : k⟦X⟧) • e
      map_add' := fun c d => by
        change (PowerSeries.C (c.down + d.down) : k⟦X⟧) • e = _
        rw [map_add, add_smul]
      map_smul' := fun c d => by
        change (PowerSeries.C (c * d.down) : k⟦X⟧) • e = _
        rw [map_mul, mul_smul] }
  have hj' : (seriesRealisation k).map j (seriesRealisation k).one = e := by
    refine (hj (ULift.up 1)).trans ?_
    change (PowerSeries.C (1 : k) : k⟦X⟧) • e = e
    rw [map_one, one_smul]
  refine ⟨{
    one := j
    mul := m
    one_mul := ?_
    mul_one := ?_
    mul_assoc := series_hom_ext_pair_pair fun x y z => by simp [hm, h₃] }, fun x y => hm x y, hj'⟩
  · rw [← Iso.inv_comp_eq_id]
    refine series_map_injective fun v => ?_
    simp [hm, hj', h₁]
  · rw [← Iso.inv_comp_eq_id]
    refine series_map_injective fun v => ?_
    simp [hm, hj', h₂]

end FurtherTheorems.EtingofKazhdan
