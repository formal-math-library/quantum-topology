import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.LanglandsTheory.LoopPosition.GroupExtension

/-!
# The Cartan decomposition of loops with values in a field extension

For a field `L` over `k` a connected reductive group over the algebraically closed field `k` is
split over `L`, so a loop `g ∈ G(L((t)))` is `a t^l b` for arcs `a`, `b` over `L` and exactly one
dominant cocharacter `l` of a torus over `k`.

## Main definitions

* `LanglandsTheory.variableUnit`: the variable as a unit of the Laurent series.
* `LanglandsTheory.cocharacterUnitPoint`: the value of a cocharacter at a unit.

## Main results

* `LanglandsTheory.exists_cartan_extension`: existence.
* `LanglandsTheory.eq_of_doubleCoset_extension`: uniqueness.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra
open Multiplicative (ofAdd)
open scoped TensorProduct PowerSeries LaurentSeries

namespace LanglandsTheory

/-- The variable of Laurent series as a unit. -/
def variableUnit (R : Type*) [CommRing R] : R⸨X⸩ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by simp [HahnSeries.single_mul_single]
  inv_val := by simp [HahnSeries.single_mul_single]

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

/-- The value of a cocharacter at a unit, as a point of the group. -/
def cocharacterUnitPoint (l : Λ →+ ℤ) {R : Type*} [CommRing R] [Algebra k R] (v : Rˣ) :
    Points k H R :=
  torusPoint (P.cocharacterHom l : H →ₐ[k] LaurentPolynomial k)
    ((Units.coeHom R).comp (zpowersHom Rˣ v))

/-- The loop `t^l` over an algebra. -/
abbrev loopTranslation (l : Λ →+ ℤ) (R : Type*) [CommRing R] [Algebra k R] : LoopGroup k H R :=
  cocharacterUnitPoint P l (variableUnit R)

/-- The image of the value of a cocharacter. -/
theorem pointsMap_cocharacterUnitPoint (l : Λ →+ ℤ) {R S : Type*} [CommRing R] [Algebra k R]
    [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) (v : Rˣ) :
    pointsMap k H φ (cocharacterUnitPoint P l v) =
      cocharacterUnitPoint P l (Units.map (φ : R →* S) v) := by
  rw [cocharacterUnitPoint, cocharacterUnitPoint, pointsMap_torusPoint]
  refine congrArg _ (MonoidHom.ext fun n => ?_)
  simp [← map_zpow]

/-- The value of a cocharacter on the torus. -/
theorem cocharacterUnitPoint_eq_torusPoint {ι : Type*} (D : CellDatum k H ι Λ (Λ →+ ℤ))
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) (l : Λ →+ ℤ)
    {R : Type*} [CommRing R] [Algebra k R] (v : Rˣ) :
    cocharacterUnitPoint P l v = torusPoint (D.torus : H →ₐ[k] AddMonoidAlgebra k Λ)
      (HopfAlgebra.cocharacterPoint (D.P.toLinearMap.flip l) v) := by
  refine Points.toAlgHom_injective ?_
  rw [cocharacterUnitPoint, torusPoint, torusPoint, Points.toAlgHom_ofAlgHom,
    Points.toAlgHom_ofAlgHom, htor]
  have h : (AddMonoidAlgebra.lift k R ℤ ((Units.coeHom R).comp (zpowersHom Rˣ v))).comp
      (AddMonoidAlgebra.mapDomainBialgHom k l : AddMonoidAlgebra k Λ →ₐ[k] LaurentPolynomial k) =
      AddMonoidAlgebra.lift k R Λ (HopfAlgebra.cocharacterPoint (D.P.toLinearMap.flip l) v) :=
    algHom_ext_single fun x => by
      simp [HopfAlgebra.cocharacterPoint, hev, -LaurentPolynomial.single_eq_C_mul_T]
  exact (congrArg (fun f => f.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ)) h)

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (L : Type u) [Field L] [Algebra k L]

omit [IsAlgClosed k] [CharZero k] in
/-- Power series over an algebra form a tower. -/
instance isScalarTower_powerSeries : IsScalarTower k L L⟦X⟧ :=
  .of_algebraMap_eq fun c => by simp [PowerSeries.algebraMap_apply]

omit [IsAlgClosed k] [CharZero k] in
/-- Laurent series over an algebra form a tower. -/
instance isScalarTower_laurentSeries :
    @IsScalarTower k L L⸨X⸩ _ Algebra.toSMul Algebra.toSMul :=
  .of_algebraMap_eq fun c => congrArg (HahnSeries.ofPowerSeries ℤ L)
    (IsScalarTower.algebraMap_apply k L L⟦X⟧ c)

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The inclusions of arcs into loops correspond. -/
theorem extensionPoints_toLoopGroup
    (a : ArcGroup L (L ⊗[k] H) L) :
    extensionPoints H L L⸨X⸩ (ArcGroup.toLoopGroup L (L ⊗[k] H) L a) =
      ArcGroup.toLoopGroup k H L (extensionPoints H L L⟦X⟧ a) :=
  rfl

omit [Algebra.FiniteType k H] in
/-- **Cartan decomposition over a field extension**: existence. -/
theorem exists_cartan_extension (hH : IsReductive k H) (g : LoopGroup k H L) :
    ∃ l : Λ →+ ℤ, P.IsDominant l ∧ ∃ a b : ArcGroup k H L,
      g = ArcGroup.toLoopGroup k H L a * loopTranslation P l L *
        ArcGroup.toLoopGroup k H L b := by
  obtain ⟨ι, _, D, b, F, htor, -, -, _, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hH
  obtain ⟨D', hP, htor'⟩ := D.exists_extension L
  obtain ⟨P', torus', root', lneg', lpos', h₁, h₂, h₃, h₄, h₅, h₆⟩ := D'
  obtain rfl : P' = D.P := hP
  obtain rfl : torus' = extensionTorus L D.torus := htor'
  let D' : CellDatum L (L ⊗[k] H) ι Λ (Λ →+ ℤ) :=
    ⟨_, _, root', lneg', lpos', h₁, h₂, h₃, h₄, h₅, h₆⟩
  have : Infinite L := .of_injective _ (algebraMap k L).injective
  have : D'.P.IsReduced := ‹D.P.IsReduced›
  obtain ⟨g', rfl⟩ := (extensionPoints H L L⸨X⸩).surjective g
  obtain ⟨x, hx, h, h', rfl⟩ := D'.exists_cartan b g'
  refine ⟨x, (BorelTorus.isDominant_iff hev hpos).2 hx, extensionPoints H L L⟦X⟧ h,
    extensionPoints H L L⟦X⟧ h', ?_⟩
  rw [map_mul, map_mul, extensionPoints_toLoopGroup, extensionPoints_toLoopGroup,
    show extensionPoints H L L⸨X⸩ (D'.tpow (ofAdd x)) = loopTranslation P x L from ?_]
  rw [loopTranslation, cocharacterUnitPoint_eq_torusPoint P D hev htor]
  exact extensionPoints_torusPoint L D.torus _

omit [Algebra.FiniteType k H] in
/-- **Cartan decomposition over a field extension**: uniqueness. -/
theorem eq_of_doubleCoset_extension (hH : IsReductive k H) {l m : Λ →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) {a b : ArcGroup k H L}
    (e : loopTranslation P m L =
      ArcGroup.toLoopGroup k H L a * loopTranslation P l L * ArcGroup.toLoopGroup k H L b) :
    m = l := by
  obtain ⟨ι, _, D, base, F, htor, -, hsurj, _, hev, -, -, -, -, hpos⟩ := P.exists_cellDatum hH
  obtain ⟨D', hP, htor'⟩ := D.exists_extension L
  obtain ⟨P', torus', root', lneg', lpos', h₁, h₂, h₃, h₄, h₅, h₆⟩ := D'
  obtain rfl : P' = D.P := hP
  obtain rfl : torus' = extensionTorus L D.torus := htor'
  let D' : CellDatum L (L ⊗[k] H) ι Λ (Λ →+ ℤ) :=
    ⟨_, _, root', lneg', lpos', h₁, h₂, h₃, h₄, h₅, h₆⟩
  have : Infinite L := .of_injective _ (algebraMap k L).injective
  have : D'.P.IsReduced := ‹D.P.IsReduced›
  have hsurj' : Function.Surjective D'.torus := by
    intro p
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
    | single x c =>
      obtain ⟨h, hh⟩ := hsurj (AddMonoidAlgebra.single x 1)
      refine ⟨c ⊗ₜ h, ?_⟩
      change extensionTorus L D.torus (c ⊗ₜ h) = _
      rw [extensionTorus_tmul, hh, coefficientsHom_single, AddMonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
  have ht : ∀ y, extensionPoints H L L⸨X⸩ (D'.tpow (ofAdd y)) = loopTranslation P y L :=
    fun y => by
      rw [loopTranslation, cocharacterUnitPoint_eq_torusPoint P D hev htor]
      exact extensionPoints_torusPoint L D.torus _
  obtain ⟨a', rfl⟩ := (extensionPoints H L L⟦X⟧).surjective a
  obtain ⟨b', rfl⟩ := (extensionPoints H L L⟦X⟧).surjective b
  refine D'.cartan_unique base hsurj' ((BorelTorus.isDominant_iff hev hpos).1 hl)
    ((BorelTorus.isDominant_iff hev hpos).1 hm) (g := a') (g' := b') ?_
  refine (extensionPoints H L L⸨X⸩).injective ?_
  rw [map_mul, map_mul, extensionPoints_toLoopGroup, extensionPoints_toLoopGroup, ht, ht]
  exact e

end LanglandsTheory

end
