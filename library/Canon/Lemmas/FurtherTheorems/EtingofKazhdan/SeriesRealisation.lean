/-
The modules of formal series, as a realisation of the category of series of linear maps.
-/
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Canon.Lemmas.FormalHom.TensorInjective
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Realisation
import Canon.Lemmas.Quantization.SeriesModuleLinear

/-!
# Formal series and constant terms as realisations

The category `FormalHom.SeriesModule k` of topologically free modules over `k⟦ħ⟧` has two
realisations: by the modules `V⟦ħ⟧` over `k⟦ħ⟧` of formal series, and by the modules `V` over `k`
of constant terms.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.seriesRealisation`: the realisation by formal series.
* `FurtherTheorems.EtingofKazhdan.constantRealisation`: the realisation by constant terms.

## Main results

* `FurtherTheorems.EtingofKazhdan.series_hom_ext`: a linear map between modules of formal series is
  determined by its values at constant series.
-/

universe u w

open CategoryTheory MonoidalCategory FormalHom
open FormalHom.Series (ofHom tmul)
open scoped TensorProduct PowerSeries

namespace FurtherTheorems.EtingofKazhdan

variable {k : Type u} [CommRing k]

section Constant

variable {V W Z Y : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z] [AddCommGroup Y] [Module k Y]

/-- The constant formal series of a vector. -/
def constSeries (v : V) : Series V :=
  Series.mk (Pi.single 0 v)

/-- The coefficients of the image of a constant series. -/
theorem coeff_ofHom_constSeries (f : ℕ → V →ₗ[k] W) (v : V) (n : ℕ) :
    (ofHom f (constSeries v)).coeff n = f n v :=
  applySeries_single f v n

/-- The image of a constant series under a constant series of linear maps. -/
theorem ofHom_const_constSeries (f : V →ₗ[k] W) (v : V) :
    ofHom (const f) (constSeries v) = constSeries (f v) := by
  refine Series.ext (funext fun n => ?_)
  rw [coeff_ofHom_constSeries]
  cases n <;> simp [constSeries]

/-- A linear map between modules of formal series is determined by its values at constant
series. -/
theorem series_hom_ext {f g : Series V →ₗ[k⟦X⟧] Series W}
    (h : ∀ v, f (constSeries v) = g (constSeries v)) : f = g := by
  obtain ⟨a, rfl⟩ := Series.ofHom_surjective f
  obtain ⟨b, rfl⟩ := Series.ofHom_surjective g
  congr 1
  funext n
  refine LinearMap.ext fun v => ?_
  rw [← coeff_ofHom_constSeries, h, coeff_ofHom_constSeries]

/-- A bilinear map between modules of formal series is determined by its values at constant
series. -/
theorem series_hom_ext₂ {f g : Series V →ₗ[k⟦X⟧] Series W →ₗ[k⟦X⟧] Series Z}
    (h : ∀ v w, f (constSeries v) (constSeries w) = g (constSeries v) (constSeries w)) : f = g := by
  have h' : ∀ v, f (constSeries v) = g (constSeries v) := fun v => series_hom_ext (h v)
  refine LinearMap.ext₂ fun v w => ?_
  have h1 : f.flip w = g.flip w := series_hom_ext fun v => LinearMap.congr_fun (h' v) w
  exact LinearMap.congr_fun h1 v

end Constant

section Tensor

variable {V W Z : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

/-- The tensor product of two constant series is constant. -/
theorem tmulBilin_constSeries (v : V) (w : W) :
    Series.tmulBilin k V W (constSeries v) (constSeries w) = constSeries (v ⊗ₜ[k] w) :=
  Series.tmul_mk_single k v w

/-- The tensor product of formal series is associative. -/
theorem ofHom_assoc_tmulBilin (x : Series V) (y : Series W) (z : Series Z) :
    ofHom (const (TensorProduct.assoc k V W Z).toLinearMap)
        (Series.tmulBilin k (V ⊗[k] W) Z (Series.tmulBilin k V W x y) z) =
      Series.tmulBilin k V (W ⊗[k] Z) x (Series.tmulBilin k W Z y z) := by
  have h1 (v : V) (w : W) : ofHom (const (TensorProduct.assoc k V W Z).toLinearMap) ∘ₗ
      Series.tmulBilin k (V ⊗[k] W) Z (Series.tmulBilin k V W (constSeries v) (constSeries w)) =
        Series.tmulBilin k V (W ⊗[k] Z) (constSeries v) ∘ₗ
          Series.tmulBilin k W Z (constSeries w) := series_hom_ext fun z => by
    simp only [LinearMap.comp_apply, tmulBilin_constSeries, ofHom_const_constSeries,
      LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
  have h2 (v : V) : ofHom (const (TensorProduct.assoc k V W Z).toLinearMap) ∘ₗ
      (Series.tmulBilin k (V ⊗[k] W) Z).flip z ∘ₗ Series.tmulBilin k V W (constSeries v) =
        Series.tmulBilin k V (W ⊗[k] Z) (constSeries v) ∘ₗ (Series.tmulBilin k W Z).flip z :=
    series_hom_ext fun w => LinearMap.congr_fun (h1 v w) z
  have h3 : ofHom (const (TensorProduct.assoc k V W Z).toLinearMap) ∘ₗ
      (Series.tmulBilin k (V ⊗[k] W) Z).flip z ∘ₗ (Series.tmulBilin k V W).flip y =
        (Series.tmulBilin k V (W ⊗[k] Z)).flip (Series.tmulBilin k W Z y z) :=
    series_hom_ext fun v => LinearMap.congr_fun (h2 v) y
  exact LinearMap.congr_fun h3 x

end Tensor

variable (k) in
/-- The realisation of the category of series of linear maps by the modules of formal series. -/
noncomputable def seriesRealisation : Realisation (SeriesModule.{u, w} k) k⟦X⟧ where
  obj X := Series X.carrier
  map f := ofHom f.series
  map_id x := LinearMap.congr_fun Series.ofHom_const_id x
  map_comp f g x := LinearMap.congr_fun (Series.ofHom_comp g.series f.series) x
  map_add f g x := LinearMap.congr_fun (Series.ofHom_add f.series g.series) x
  pair {X Y} := Series.tmulBilin k X.carrier Y.carrier
  one := constSeries (ULift.up 1)
  map_whiskerRight f Z x z := Series.ofHom_rTensor_tmul f.series x z
  map_whiskerLeft f Z z x := Series.ofHom_lTensor_tmul f.series z x
  map_associator x y z := ofHom_assoc_tmulBilin x y z
  map_leftUnitor {X} x := by
    have h : ofHom (λ_ X).hom.series ∘ₗ
        Series.tmulBilin k (ULift.{w} k) X.carrier (constSeries (ULift.up 1)) = LinearMap.id :=
      series_hom_ext fun v => by
        rw [LinearMap.comp_apply, tmulBilin_constSeries]
        exact (ofHom_const_constSeries _ _).trans
          (congrArg constSeries ((SeriesModule.lidEquiv_tmul _ _).trans (one_smul k v)))
    exact LinearMap.congr_fun h x
  map_rightUnitor {X} x := by
    have h : ofHom (ρ_ X).hom.series ∘ₗ
        (Series.tmulBilin k X.carrier (ULift.{w} k)).flip (constSeries (ULift.up 1)) =
          LinearMap.id :=
      series_hom_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.flip_apply, tmulBilin_constSeries]
        exact (ofHom_const_constSeries _ _).trans
          (congrArg constSeries ((SeriesModule.ridEquiv_tmul _ _).trans (one_smul k v)))
    exact LinearMap.congr_fun h x
  map_braiding {X Y} x y := by
    have h : (Series.tmulBilin k X.carrier Y.carrier).compr₂ (ofHom (β_ X Y).hom.series) =
        (Series.tmulBilin k Y.carrier X.carrier).flip :=
      series_hom_ext₂ fun v w => by
        rw [LinearMap.compr₂_apply, LinearMap.flip_apply, tmulBilin_constSeries,
          tmulBilin_constSeries]
        exact ofHom_const_constSeries _ _
    exact LinearMap.congr_fun₂ h x y

variable (k) in
/-- The realisation of the category of series of linear maps by the constant terms. -/
def constantRealisation : Realisation (SeriesModule.{u, w} k) k where
  obj X := X.carrier
  map f := f.series 0
  map_id _ := rfl
  map_comp f g x := by
    rw [SeriesModule.series_comp, FormalHom.comp_apply, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton]
    rfl
  map_add _ _ _ := rfl
  pair {X Y} := TensorProduct.mk k X.carrier Y.carrier
  one := ULift.up 1
  map_whiskerRight _ _ _ _ := rfl
  map_whiskerLeft _ _ _ _ := rfl
  map_associator _ _ _ := rfl
  map_leftUnitor x := (SeriesModule.lidEquiv_tmul _ _).trans (one_smul k x)
  map_rightUnitor x := (SeriesModule.ridEquiv_tmul _ _).trans (one_smul k x)
  map_braiding _ _ := rfl

end FurtherTheorems.EtingofKazhdan
