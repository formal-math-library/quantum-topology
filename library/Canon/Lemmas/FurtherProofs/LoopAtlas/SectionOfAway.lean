/-
Sections of torsors on smooth affine curves.
-/
import Canon.Lemmas.AffineGroup.Torsor.Hom
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.FurtherProofs.LoopAtlas.Approximation
import Canon.Lemmas.FurtherProofs.LoopAtlas.Discs

/-!
# Torsors on smooth affine curves

A torsor under a simply connected group on a smooth affine curve `Spec A` has sections over the
formal discs at the zeros of a function `b`.  They differ from a section where `b ≠ 0` by loops, and
a point of the group over `A[1/b]` that approximates these loops moves that section to one without
poles.

## Main results

* `HopfAlgebra.AffineTorsor.exists_section_disc`: a torsor has a section over a formal disc.
* `HopfAlgebra.AffineTorsor.exists_loop`: a loop moves a section over a punctured disc to such a
  section.
* `LaurentSeries.exists_away_sub_mem_degreeGE`: `A[1/b]` is dense in the Laurent series.
* `HopfAlgebra.CellDatum.exists_section_of_away`: **a torsor on a smooth affine curve with a section
  over a non-empty open set has a section.**
-/

noncomputable section

open AlgebraicGeometry (LoopGroup ArcGroup)
open WithConv
open scoped PowerSeries TensorProduct

universe u

namespace LaurentSeries

variable {k : Type*} [Field k]

/-- Finitely many Laurent series have bounded poles. -/
theorem exists_forall_mem_degreeGE {S : Type*} [Finite S] (r : S → LaurentSeries k) :
    ∃ m : ℕ, ∀ v, r v ∈ degreeGE (-m) := by
  obtain ⟨d, hd⟩ := (Set.finite_range fun v ↦ (r v).order).bddBelow
  refine ⟨(-d).toNat, fun v i hi ↦ HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le ?_
    (hd ⟨v, rfl⟩))⟩
  omega

/-- A power series divisible by `X ^ m` has no terms below degree `m`. -/
theorem ofPowerSeriesAlgHom_mem_degreeGE {m : ℕ} {p : k⟦X⟧} (h : PowerSeries.X ^ m ∣ p) :
    ofPowerSeriesAlgHom k k p ∈ degreeGE m := by
  obtain ⟨p, rfl⟩ := h
  have hX : ofPowerSeriesAlgHom k k PowerSeries.X ∈ degreeGE 1 := by
    show HahnSeries.ofPowerSeries ℤ k PowerSeries.X ∈ _
    rw [HahnSeries.ofPowerSeries_X]
    exact single_mem_degreeGE 1 1
  rw [map_mul, map_pow]
  simpa using mul_mem_degreeGE (pow_mem_degreeGE hX m) (mem_degreeGE_zero_iff.2 ⟨p, rfl⟩)

/-- If the expansions of the functions in `A` at finitely many zeros of `b` approximate all power
series, those of the functions in `A[1/b]` approximate all Laurent series. -/
theorem exists_away_sub_mem_degreeGE {A S : Type*} [CommRing A] [Algebra k A] [Finite S] {b : A}
    {φ : S → (A →ₐ[k] k⟦X⟧)} (hb : ∀ v, φ v b ≠ 0) (hX : ∀ v, PowerSeries.X ∣ φ v b)
    (hφ : ∀ (f : S → k⟦X⟧) (n : ℕ), ∃ a, ∀ v, PowerSeries.X ^ n ∣ φ v a - f v)
    {ψ : S → (Localization.Away b →ₐ[k] LaurentSeries k)}
    (hψ : ∀ v a, ψ v (algebraMap A _ a) = ofPowerSeriesAlgHom k k (φ v a))
    (f : S → LaurentSeries k) (n : ℤ) : ∃ a, ∀ v, ψ v a - f v ∈ degreeGE n := by
  set j := ofPowerSeriesAlgHom k k
  obtain ⟨m, hm⟩ := exists_forall_mem_degreeGE f
  obtain ⟨l, hl⟩ := exists_forall_mem_degreeGE fun v ↦ (j (φ v b) ^ m)⁻¹
  have hint : ∀ v, j (φ v b) ^ m * f v ∈ degreeGE 0 := fun v ↦ by
    simpa using mul_mem_degreeGE (pow_mem_degreeGE
      (ofPowerSeriesAlgHom_mem_degreeGE (m := 1) (by simpa using hX v)) m) (hm v)
  choose h hh using fun v ↦ mem_degreeGE_zero_iff.1 (hint v)
  obtain ⟨a, ha⟩ := hφ h (n + l).toNat
  let z : Localization.Away b := IsLocalization.mk' _ a (⟨b ^ m, m, rfl⟩ : Submonoid.powers b)
  have hz : ∀ v, ψ v z * j (φ v b) ^ m = j (φ v a) := fun v ↦ by
    rw [← map_pow, ← map_pow, ← hψ, ← hψ, ← map_mul]
    exact congrArg (ψ v) (IsLocalization.mk'_spec _ a (⟨b ^ m, m, rfl⟩ : Submonoid.powers b))
  refine ⟨z, fun v ↦ ?_⟩
  have hjb : j (φ v b) ≠ 0 := fun h ↦
    hb v (HahnSeries.ofPowerSeries_injective (h.trans (map_zero j).symm))
  have hf : ψ v z - f v = j (φ v a - h v) * (j (φ v b) ^ m)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero m hjb), sub_mul, hz, map_sub, mul_comm (f v)]
    exact congrArg _ (hh v).symm
  rw [hf]
  exact degreeGE_anti (by omega) (mul_mem_degreeGE (ofPowerSeriesAlgHom_mem_degreeGE (ha v)) (hl v))

end LaurentSeries

namespace HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {A : Type u} [CommRing A] [Algebra k A]

/-- A torsor has a section over a formal disc in its base. -/
theorem AffineTorsor.exists_section_disc (T : AffineTorsor k H A) (φ : A →ₐ[k] k⟦X⟧) :
    ∃ t : T.A →ₐ[k] k⟦X⟧, ∀ a, t (algebraMap A T.A a) = φ a := by
  let _ : Algebra A k⟦X⟧ := φ.toAlgebra
  have : IsScalarTower k A k⟦X⟧ := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have := T.isTorsor.smooth
  have := T.isTorsor.faithfullyFlat
  let I : Ideal k⟦X⟧ := .span {PowerSeries.X}
  have hI : Function.Surjective (algebraMap k (k⟦X⟧ ⧸ I)) := fun z ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨PowerSeries.constantCoeff z, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)⟩
    rw [PowerSeries.X_dvd_iff]
    simp
  have : Nontrivial (k⟦X⟧ ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun h ↦
    PowerSeries.X_prime.not_isUnit (Ideal.span_singleton_eq_top.1 h)
  let i : T.A →ₐ[A] (k⟦X⟧ ⧸ I) ⊗[A] T.A := Algebra.TensorProduct.includeRight
  have : Algebra.FiniteType k (k⟦X⟧ ⧸ I) := .of_surjective (Algebra.ofId k _) hI
  have : Algebra.FiniteType k ((k⟦X⟧ ⧸ I) ⊗[A] T.A) :=
    .trans (S := k⟦X⟧ ⧸ I) inferInstance inferInstance
  obtain ⟨p⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := k) (B := (k⟦X⟧ ⧸ I) ⊗[A] T.A)
  have hp : ∀ a, algebraMap k (k⟦X⟧ ⧸ I) (p (i (algebraMap A T.A a))) =
      algebraMap A (k⟦X⟧ ⧸ I) a := fun a ↦ by
    obtain ⟨c, hc⟩ := hI (algebraMap A (k⟦X⟧ ⧸ I) a)
    rw [i.commutes, IsScalarTower.algebraMap_apply A (k⟦X⟧ ⧸ I), ← hc,
      ← IsScalarTower.algebraMap_apply k, p.commutes]
    rfl
  let f : T.A →ₐ[A] k⟦X⟧ ⧸ I :=
    { ((algebraMap k (k⟦X⟧ ⧸ I)).comp p.toRingHom).comp i.toRingHom with commutes' := hp }
  obtain ⟨t, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  exact ⟨t.restrictScalars k, t.commutes⟩

/-- The products of some loop with arcs move a section over a punctured disc to sections over the
disc. -/
theorem AffineTorsor.exists_loop (T : AffineTorsor k H A) {φ : A →ₐ[k] k⟦X⟧}
    {x : T.A →ₐ[k] LaurentSeries k}
    (hx : ∀ a, x (algebraMap A T.A a) = LaurentSeries.ofPowerSeriesAlgHom k k (φ a)) :
    ∃ g : LoopGroup k H k, ∀ κ : ArcGroup k H k, ∃ y : T.A →ₐ[k] k⟦X⟧,
      T.isAlgebraCoaction.act x ((g * ArcGroup.toLoopGroup k H k κ : LoopGroup k H k) :
        WithConv (H →ₐ[k] LaurentSeries k)) = (LaurentSeries.ofPowerSeriesAlgHom k k).comp y := by
  obtain ⟨t, ht⟩ := T.exists_section_disc φ
  let hP := T.isAlgebraCoaction
  let j : k⟦X⟧ →ₐ[k] LaurentSeries k := LaurentSeries.ofPowerSeriesAlgHom k k
  have hxt : ∀ a, x (algebraMap A T.A a) = j.comp t (algebraMap A T.A a) := fun a ↦ by
    rw [hx, AlgHom.comp_apply, ht]
  refine ⟨.ofAlgHom k H (T.isTorsor.translation x (j.comp t) hxt).ofConv, fun κ ↦
    ⟨hP.act t (κ : WithConv (H →ₐ[k] k⟦X⟧)), ?_⟩⟩
  rw [Units.val_mul, ← hP.act_act]
  exact (congrArg (hP.act · _) (T.isTorsor.act_translation x (j.comp t) hxt)).trans
    (hP.comp_act j t _).symm

namespace CellDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- **A torsor on a smooth affine curve with a section over a non-empty open set has a section**, if
the group is simply connected. -/
theorem exists_section_of_away [Algebra.FiniteType k H] [Module.Finite ℤ X]
    (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) [IsDedekindDomain A]
    [Algebra.FiniteType k A] (T : AffineTorsor k H A) {b : A} (hb : b ≠ 0)
    (s : T.A →ₐ[A] Localization.Away b) : Nonempty (T.A →ₐ[A] A) := by
  obtain ⟨S, _, φ, hφb, hφX, hφ, hdvd⟩ := exists_discs (k := k) b hb
  let hP := T.isAlgebraCoaction
  let j : k⟦X⟧ →ₐ[k] LaurentSeries k := LaurentSeries.ofPowerSeriesAlgHom k k
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
  -- The expansions of the functions with poles where `b` vanishes.
  have hloc : ∀ v, ∃ ψ : Localization.Away b →ₐ[k] LaurentSeries k,
      ∀ a, ψ (algebraMap A _ a) = j (φ v a) := fun v ↦
    ⟨IsLocalization.liftAlgHom (M := .powers b) (f := j.comp (φ v)) fun ⟨_, n, hn⟩ ↦ by
      subst hn
      show IsUnit (j (φ v (b ^ n)))
      rw [map_pow, map_pow]
      exact (isUnit_iff_ne_zero.2 fun h ↦ hφb v (hj (h.trans (map_zero j).symm))).pow n,
      IsLocalization.lift_eq _⟩
  choose ψ hψ using hloc
  -- The loops from the given section to those over the discs, and a point that approximates them.
  choose g hg using fun v ↦ T.exists_loop (φ := φ v) (x := (ψ v).comp (s.restrictScalars k))
    fun a ↦ (congrArg (ψ v) (s.commutes a)).trans (hψ v a)
  obtain ⟨γ, -, hγ⟩ := D.exists_approximation hD ψ
    (LaurentSeries.exists_away_sub_mem_degreeGE hφb hφX hφ hψ) fun v ↦ (g v)⁻¹
  choose κ hκ using hγ
  -- The section moved by this point has no poles.
  let s' : T.A →ₐ[k] Localization.Away b :=
    hP.act (s.restrictScalars k) (γ : WithConv (H →ₐ[k] Localization.Away b))
  have hs' : ∀ a, s' (algebraMap A T.A a) = algebraMap A _ a := fun a ↦
    (hP.act_algebraMap T.isTorsor.isInvariantOver _ _ a).trans (s.commutes a)
  have hreg : ∀ v, ∃ y, (ψ v).comp s' = j.comp y := fun v ↦ by
    obtain ⟨y, hy⟩ := hg v (κ v)
    rw [hκ v, mul_inv_cancel_left] at hy
    exact ⟨y, (hP.comp_act (ψ v) _ _).trans hy⟩
  choose y hy using hreg
  have hrange : ∀ z, ∃ a, algebraMap A _ a = s' z := fun z ↦ by
    obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers b) (s' z)
    obtain ⟨c, rfl⟩ := hdvd a n fun v ↦ ⟨y v z, hj <| by
      rw [← hψ, ← ha, map_mul, hψ, mul_comm, map_mul j, map_pow]
      exact congrArg _ (DFunLike.congr_fun (hy v) z)⟩
    refine ⟨c, (IsLocalization.map_units (Localization.Away b)
      (⟨b ^ n, n, rfl⟩ : Submonoid.powers b)).mul_left_injective ?_⟩
    show algebraMap A _ c * algebraMap A _ (b ^ n) = s' z * algebraMap A _ (b ^ n)
    rw [ha, ← map_mul, mul_comm]
  have hinj : Function.Injective (algebraMap A (Localization.Away b)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  choose r hr using hrange
  exact ⟨{
    toFun := r
    map_one' := hinj (by rw [hr, map_one, map_one])
    map_mul' := fun z w ↦ hinj (by rw [hr, map_mul, map_mul, hr, hr])
    map_zero' := hinj (by rw [hr, map_zero, map_zero])
    map_add' := fun z w ↦ hinj (by rw [hr, map_add, map_add, hr, hr])
    commutes' := fun a ↦ hinj (by rw [hr, hs']; rfl) }⟩

end CellDatum

end HopfAlgebra
