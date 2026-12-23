import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.Lemmas.LanglandsTheory.CartanPosition.Expansion
import Canon.Lemmas.LanglandsTheory.Tori.DiscParameters
import Mathlib.RingTheory.LaurentSeries

/-!
# The disc of one point as power series over the parameters

Where one function generates the ideal of the point, the functions on the disc around one point
are the power series over the parameters in that function, and those on the punctured disc are
the Laurent series, naturally in the parameters.

## Main results

* `LanglandsTheory.exists_discSeries`: the identifications.
* `LanglandsTheory.discSeries_natural`, `LanglandsTheory.discLaurent_natural`: naturality.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open scoped PowerSeries LaurentSeries

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D D' : PuncturedDiscData X}

/-- **The functions on the disc and on the punctured disc are series in a coordinate.** -/
theorem exists_discSeries (hD : D.punctured = ∅) (hone : D.points.card = 1)
    {ϖ : (PuncturedDiscData.functionsFunctor.obj D : Type u)}
    (hϖ : graphsFunctionsIdeal D = Ideal.span {ϖ}) (i : D ⟶ punctureAll D)
    (hi : i.map = 𝟙 D.algebra) :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj D : Type u) ≃ₐ[k] (D.algebra : Type u)⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u) ≃ₐ[k]
        (D.algebra : Type u)⸨X⸩),
      φ ϖ = PowerSeries.X ∧ (∀ c, φ (D.baseHom c) = PowerSeries.C c) ∧
        ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map i).hom r) =
          LaurentSeries.ofPowerSeriesAlgHom k _ (φ r) := by
  obtain ⟨π, hπ, -⟩ := exists_retraction_disc (D := D) hD hone
  have hker : RingHom.ker π = Ideal.span {ϖ} := by
    rw [← hϖ]
    exact Ideal.ext fun s => (RingHom.mem_ker).trans (hπ s)
  obtain ⟨hreg, hinj, hu, hden⟩ := coordinate_properties (f := i) hD hi hϖ
  have ht : ϖ ∈ nonZeroDivisors (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    mem_nonZeroDivisors_iff_right.2 fun s hs => hreg (hs.trans (zero_mul ϖ).symm)
  have : IsAdicComplete (Ideal.span {ϖ}) (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    hϖ ▸ isAdicComplete_graphsFunctionsIdeal hD
  have : IsScalarTower k D.algebra (PuncturedDiscData.functionsFunctor.obj D : Type u) :=
    .of_algebraMap_eq fun c => (baseHom_algebraMap c).symm
  have : IsScalarTower k D.algebra (D.algebra : Type u)⟦X⟧ :=
    .of_algebraMap_eq fun c => by simp [PowerSeries.algebraMap_apply]
  let φ : (PuncturedDiscData.functionsFunctor.obj D : Type u) ≃ₐ[k] (D.algebra : Type u)⟦X⟧ :=
    (AlgEquiv.ofBijective _ (expansionAt_bijective π hker ht)).restrictScalars k
  have hX : φ ϖ = PowerSeries.X := expansionAt_self π hker ht
  let _ := (PuncturedDiscData.functionsFunctor.map i).hom.toRingHom.toAlgebra
  have : IsLocalization (Submonoid.powers ϖ)
      (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u) := by
    refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩
    · rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact hu.pow n
    · obtain ⟨n, r, hr⟩ := hden z
      exact ⟨⟨r, ϖ ^ n, n, rfl⟩, ((congrArg (z * ·) (map_pow _ _ _)).trans hr.symm)⟩
    · rw [hinj h]
  have hsub : (Submonoid.powers ϖ).map φ.toRingEquiv.toMonoidHom =
      Submonoid.powers (PowerSeries.X : (D.algebra : Type u)⟦X⟧) := by
    rw [Submonoid.map_powers]
    exact congrArg _ hX
  let e := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers ϖ)
    (T := Submonoid.powers (PowerSeries.X : (D.algebra : Type u)⟦X⟧))
    (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u) (D.algebra : Type u)⸨X⸩
    φ.toRingEquiv hsub
  have he : ∀ r, e ((PuncturedDiscData.functionsFunctor.map i).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (φ r) :=
    fun r => IsLocalization.ringEquivOfRingEquiv_eq hsub r
  refine ⟨φ, AlgEquiv.ofRingEquiv (f := e) fun c => ?_, hX,
    (AlgEquiv.ofBijective _ (expansionAt_bijective π hker ht)).commutes, he⟩
  refine (congrArg e ((PuncturedDiscData.functionsFunctor.map i).hom.commutes c).symm).trans
    ((he _).trans ?_)
  rw [AlgEquiv.commutes, AlgHom.commutes]

/-- Maps into power series that agree on the parameters and send the coordinate to the variable
are equal. -/
theorem discSeries_ext (hD : D.punctured = ∅) (hone : D.points.card = 1)
    {ϖ : (PuncturedDiscData.functionsFunctor.obj D : Type u)}
    (hϖ : graphsFunctionsIdeal D = Ideal.span {ϖ}) {R : Type u} [CommRing R] [Algebra k R]
    {f g : (PuncturedDiscData.functionsFunctor.obj D : Type u) →ₐ[k] R⟦X⟧}
    (hf : f ϖ = PowerSeries.X) (hg : g ϖ = PowerSeries.X)
    (h : ∀ c, f (D.baseHom c) = g (D.baseHom c)) : f = g := by
  obtain ⟨π, hπ, -⟩ := exists_retraction_disc (D := D) hD hone
  refine AlgHom.ext fun x => PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (hϖ ▸ (hπ (x - D.baseHom (π x))).1 (by
      rw [map_sub]
      exact sub_eq_zero.2 (π.commutes _).symm) : x - D.baseHom (π x) ∈ Ideal.span {ϖ})
    rw [sub_eq_iff_eq_add'] at hy
    rw [hy, map_add f, map_add g, map_mul f, map_mul g, hf, hg, map_add, map_add, h]
    refine congrArg (_ + ·) ?_
    cases n with
    | zero => rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
      exact ih n n.lt_succ_self y

/-- **The identifications of the discs are natural in the parameters.** -/
theorem discSeries_natural (hD : D.punctured = ∅) (hone : D.points.card = 1)
    {ϖ : (PuncturedDiscData.functionsFunctor.obj D : Type u)}
    (hϖ : graphsFunctionsIdeal D = Ideal.span {ϖ})
    (φ : (PuncturedDiscData.functionsFunctor.obj D : Type u) ≃ₐ[k] (D.algebra : Type u)⟦X⟧)
    (hφ : φ ϖ = PowerSeries.X) (hφc : ∀ c, φ (D.baseHom c) = PowerSeries.C c) (f : D ⟶ D')
    (φ' : (PuncturedDiscData.functionsFunctor.obj D' : Type u) ≃ₐ[k] (D'.algebra : Type u)⟦X⟧)
    (hφ' : φ' ((PuncturedDiscData.functionsFunctor.map f).hom ϖ) = PowerSeries.X)
    (hφc' : ∀ c, φ' (D'.baseHom c) = PowerSeries.C c) :
    φ'.toAlgHom.comp (PuncturedDiscData.functionsFunctor.map f).hom =
      (PowerSeries.mapAlgHom f.map.hom).comp φ.toAlgHom := by
  refine discSeries_ext hD hone hϖ hφ' ?_ fun c => ?_
  · simp [hφ, PowerSeries.mapAlgHom_apply]
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [PuncturedDiscData.functionsFunctor_baseHom, hφc', hφc, PowerSeries.mapAlgHom_apply,
      PowerSeries.map_C]
    rfl

/-- **So are those of the punctured discs.** -/
theorem discLaurent_natural (hD : D.punctured = ∅)
    {ϖ : (PuncturedDiscData.functionsFunctor.obj D : Type u)}
    (hϖ : graphsFunctionsIdeal D = Ideal.span {ϖ}) (i : D ⟶ punctureAll D)
    (hi : i.map = 𝟙 D.algebra)
    (φ : (PuncturedDiscData.functionsFunctor.obj D : Type u) ≃ₐ[k] (D.algebra : Type u)⟦X⟧)
    (ψ : (PuncturedDiscData.functionsFunctor.obj (punctureAll D) : Type u) ≃ₐ[k]
      (D.algebra : Type u)⸨X⸩)
    (hψ : ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map i).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (φ r))
    (f : D ⟶ D') (f' : punctureAll D ⟶ punctureAll D') (i' : D' ⟶ punctureAll D')
    (hc : i ≫ f' = f ≫ i')
    (φ' : (PuncturedDiscData.functionsFunctor.obj D' : Type u) ≃ₐ[k] (D'.algebra : Type u)⟦X⟧)
    (ψ' : (PuncturedDiscData.functionsFunctor.obj (punctureAll D') : Type u) ≃ₐ[k]
      (D'.algebra : Type u)⸨X⸩)
    (hψ' : ∀ r, ψ' ((PuncturedDiscData.functionsFunctor.map i').hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (φ' r))
    (hnat : φ'.toAlgHom.comp (PuncturedDiscData.functionsFunctor.map f).hom =
      (PowerSeries.mapAlgHom f.map.hom).comp φ.toAlgHom) :
    ψ'.toAlgHom.comp (PuncturedDiscData.functionsFunctor.map f').hom =
      (LaurentSeries.mapAlgHom f.map.hom).comp ψ.toAlgHom := by
  have key : ∀ r, ψ' ((PuncturedDiscData.functionsFunctor.map f').hom
      ((PuncturedDiscData.functionsFunctor.map i).hom r)) =
      LaurentSeries.mapAlgHom f.map.hom (ψ ((PuncturedDiscData.functionsFunctor.map i).hom r)) := by
    intro r
    rw [← AlgHom.comp_apply (PuncturedDiscData.functionsFunctor.map f').hom, ← CommAlgCat.hom_comp,
      ← Functor.map_comp, hc, Functor.map_comp, CommAlgCat.hom_comp, AlgHom.comp_apply, hψ', hψ,
      show φ' ((PuncturedDiscData.functionsFunctor.map f).hom r) =
        PowerSeries.mapAlgHom f.map.hom (φ r) from AlgHom.congr_fun hnat r]
    refine HahnSeries.ext (funext fun n => ?_)
    change (HahnSeries.ofPowerSeries ℤ _ _).coeff n =
      f.map.hom ((HahnSeries.ofPowerSeries ℤ _ _).coeff n)
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    · exact (map_zero _).symm
    · simp [PowerSeries.mapAlgHom_apply]
  obtain ⟨-, -, hu, hden⟩ := coordinate_properties (f := i) hD hi hϖ
  refine AlgHom.ext fun x => ?_
  obtain ⟨N, r, hr⟩ := hden x
  refine ((hu.map (ψ'.toAlgHom.comp (PuncturedDiscData.functionsFunctor.map f').hom)).pow
    N).mul_left_injective ?_
  have h := key r
  rw [show (PuncturedDiscData.functionsFunctor.map i).hom r = _ from hr] at h
  simp only [map_mul, map_pow] at h
  have hw := key ϖ
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h ⊢
  rw [h, hw]

end LanglandsTheory

end
