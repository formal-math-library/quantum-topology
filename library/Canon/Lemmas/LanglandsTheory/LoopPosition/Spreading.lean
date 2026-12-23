import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion

/-!
# Spreading the Cartan decomposition of a loop

Conjugation by `t^l` takes arcs that are congruent to the unit modulo a high power of `t` to arcs.
By smoothness of the group an arc over a field is congruent, modulo each power of `t`, to one over
an algebra of finite type, so a decomposition `g = a t^l b` over a field of a loop `g` over an
algebra of finite type is one over an algebra of finite type between them.

## Main results

* `LanglandsTheory.exists_conj_bound`: conjugation of arcs near the unit.
* `LanglandsTheory.exists_cartan_spreading`: spreading of a decomposition.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra
open scoped PowerSeries LaurentSeries LaurentPolynomial

namespace LanglandsTheory

/-- The powers of an ideal of completeness are ideals of completeness. -/
theorem isAdicComplete_pow {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] {N : ℕ}
    (hN : N ≠ 0) : IsAdicComplete (I ^ N) R where
  haus' f hf := IsHausdorff.haus (I := I) inferInstance f fun n => by
    have h := hf n
    simp only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← pow_mul] at h ⊢
    exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hN)) h
  prec' f hf := by
    have hle : ∀ n, n ≤ N * n := fun n => Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hN)
    simp only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← pow_mul] at hf ⊢
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance (f := f) fun {m n} hmn => by
      simp only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right (hle m) (hf hmn)
    simp only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at hL
    exact ⟨L, fun n => by simpa using add_mem (hf (hle n)) (hL (N * n))⟩

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A loop with values in power series is an arc. -/
theorem exists_toLoopGroup_eq {R : Type u} [CommRing R] [Algebra k R] {g : LoopGroup k H R}
    (hg : ∀ h, g.toAlgHom h ∈ (LaurentSeries.ofPowerSeriesAlgHom k R).range) :
    ∃ c : ArcGroup k H R, ArcGroup.toLoopGroup k H R c = g := by
  let e := AlgEquiv.ofInjective (LaurentSeries.ofPowerSeriesAlgHom k R)
    HahnSeries.ofPowerSeries_injective
  refine ⟨Points.ofAlgHom k H (e.symm.toAlgHom.comp (g.toAlgHom.codRestrict _ hg)),
    Points.toAlgHom_injective (AlgHom.ext fun h => ?_)⟩
  rw [ArcGroup.toLoopGroup, Points.toAlgHom_pointsMap, Points.toAlgHom_ofAlgHom]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨g.toAlgHom h, hg h⟩)

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ) [Algebra.FiniteType k H]

/-- **Arcs congruent to the unit modulo a high power of the variable stay arcs under conjugation
by `t^l`.** -/
theorem exists_conj_bound :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (R : Type u) [CommRing R] [Algebra k R] (c : ArcGroup k H R),
      (∀ h, (PowerSeries.X : R⟦X⟧) ^ N ∣
        c.toAlgHom h - algebraMap k R⟦X⟧ (Coalgebra.counit h)) →
      ∃ d : ArcGroup k H R, ArcGroup.toLoopGroup k H R d =
        (loopTranslation P l R)⁻¹ * ArcGroup.toLoopGroup k H R c * loopTranslation P l R := by
  let u : (H[T;T⁻¹])ˣ :=
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      (LaurentPolynomial.T_add 1 (-1)).symm.trans LaurentPolynomial.T_zero,
      (LaurentPolynomial.T_add (-1) 1).symm.trans LaurentPolynomial.T_zero⟩
  let C' : H →ₐ[k] H[T;T⁻¹] := IsScalarTower.toAlgHom k H H[T;T⁻¹]
  let P₀ : Points k H H[T;T⁻¹] :=
    (cocharacterUnitPoint P l u)⁻¹ * Points.ofAlgHom k H C' * cocharacterUnitPoint P l u
  obtain ⟨S, hS⟩ := (inferInstance : Algebra.FiniteType k H).out
  let N : ℕ := S.sup (fun h => (P₀.toAlgHom h).coeff.support.sup fun n => (-n).toNat) + 1
  refine ⟨N, Nat.succ_ne_zero _, fun R _ _ c hc => exists_toLoopGroup_eq ?_⟩
  let φ : H[T;T⁻¹] →ₐ[k] R⸨X⸩ := AddMonoidAlgebra.liftNCAlgHom
    ((LaurentSeries.ofPowerSeriesAlgHom k R).comp c.toAlgHom)
    ((Units.coeHom R⸨X⸩).comp (zpowersHom R⸨X⸩ˣ (variableUnit R))) fun _ _ => Commute.all _ _
  have hφ : ∀ (h : H) (n : ℤ), φ (AddMonoidAlgebra.single n h) =
      LaurentSeries.ofPowerSeriesAlgHom k R (c.toAlgHom h) *
        ((variableUnit R ^ n : R⸨X⸩ˣ) : R⸨X⸩) :=
    fun h n => by simp [φ, -LaurentPolynomial.single_eq_C_mul_T]
  have hu : Units.map (φ : H[T;T⁻¹] →* R⸨X⸩) u = variableUnit R := Units.ext <| by
    refine (hφ 1 1).trans ?_
    simp
  have hC : φ.comp C' = (LaurentSeries.ofPowerSeriesAlgHom k R).comp c.toAlgHom :=
    AlgHom.ext fun h => by
      have h' : C' h = AddMonoidAlgebra.single (0 : ℤ) h := rfl
      rw [AlgHom.comp_apply, h', hφ]
      simp
  have hP : pointsMap k H φ P₀ =
      (loopTranslation P l R)⁻¹ * ArcGroup.toLoopGroup k H R c * loopTranslation P l R := by
    rw [map_mul, map_mul, map_inv, pointsMap_cocharacterUnitPoint, hu]
    refine congrArg (· * _) (congrArg (_ * ·) (Points.toAlgHom_injective ?_))
    rw [ArcGroup.toLoopGroup, Points.toAlgHom_pointsMap, Points.toAlgHom_pointsMap,
      Points.toAlgHom_ofAlgHom, hC]
  let κ : H[T;T⁻¹] →ₐ[k] k[T;T⁻¹] :=
    AddMonoidAlgebra.mapAlgHom ℤ (Bialgebra.counitAlgHom k H)
  have hκ : pointsMap k H κ P₀ = 1 := by
    have : pointsMap k H κ (Points.ofAlgHom k H C') = 1 :=
      Points.toAlgHom_injective (AlgHom.ext fun h => by
        rw [Points.toAlgHom_pointsMap, Points.toAlgHom_ofAlgHom, Points.toAlgHom_one_apply]
        change κ (AddMonoidAlgebra.single 0 h) = algebraMap k k[T;T⁻¹] _
        simp [κ, -LaurentPolynomial.single_eq_C_mul_T])
    rw [map_mul, map_mul, this, mul_one, map_inv, inv_mul_cancel]
  have hcounit : ∀ h n, n ≠ 0 → Coalgebra.counit (R := k) ((P₀.toAlgHom h).coeff n) = 0 := by
    intro h n hn
    have := congrArg (fun Q : Points k H k[T;T⁻¹] => (Q.toAlgHom h).coeff n) hκ
    simp only [Points.toAlgHom_pointsMap, AlgHom.comp_apply, Points.toAlgHom_one_apply] at this
    refine Eq.trans ?_ (this.trans ?_)
    · exact (AddMonoidAlgebra.coeff_mapAlgHom (Bialgebra.counitAlgHom k H) _ _).symm
    · simp [Ne.symm hn, -LaurentPolynomial.single_eq_C_mul_T]
  suffices hgen : ∀ h ∈ S, φ (P₀.toAlgHom h) ∈ (LaurentSeries.ofPowerSeriesAlgHom k R).range by
    intro h
    rw [← hP, Points.toAlgHom_pointsMap]
    have hle : Algebra.adjoin k (S : Set H) ≤
        (LaurentSeries.ofPowerSeriesAlgHom k R).range.comap (φ.comp P₀.toAlgHom) :=
      Algebra.adjoin_le hgen
    exact hle (hS ▸ Algebra.mem_top)
  intro h hh
  rw [← AddMonoidAlgebra.sum_coeff_single (P₀.toAlgHom h), Finsupp.sum, map_sum]
  refine sum_mem fun n hn => ?_
  rw [hφ]
  rcases lt_or_ge n 0 with hneg | hpos
  · obtain ⟨q, hq⟩ := hc ((P₀.toAlgHom h).coeff n)
    rw [hcounit h n (by omega), map_zero, sub_zero] at hq
    have hle : (-n).toNat ≤ N :=
      ((Finset.le_sup (f := fun m : ℤ => (-m).toNat) hn).trans (Finset.le_sup
        (f := fun x => (P₀.toAlgHom x).coeff.support.sup fun m => (-m).toNat) hh)).trans
        (Nat.le_succ _)
    refine ⟨PowerSeries.X ^ (N - (-n).toNat) * q, ?_⟩
    have hv : LaurentSeries.ofPowerSeriesAlgHom k R PowerSeries.X = variableUnit R := by
      simp [LaurentSeries.ofPowerSeriesAlgHom, variableUnit]
    change LaurentSeries.ofPowerSeriesAlgHom k R _ = _
    rw [hq, map_mul, map_mul, map_pow, map_pow, hv, mul_right_comm]
    refine congrArg (· * _) ?_
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    refine congrArg Units.val ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 1
    omega
  · lift n to ℕ using hpos
    refine ⟨c.toAlgHom ((P₀.toAlgHom h).coeff n) * PowerSeries.X ^ n, ?_⟩
    simp [LaurentSeries.ofPowerSeriesAlgHom, variableUnit]

variable [CharZero k]

/-- **A decomposition `g = a t^l b` over a field spreads over an algebra of finite type.** -/
theorem exists_cartan_spreading {A : Type u} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {L : Type u} [Field L] [Algebra k L] (ι : A →ₐ[k] L) (g : LoopGroup k H A)
    {a b : ArcGroup k H L}
    (e : LoopGroup.map k H ι g =
      ArcGroup.toLoopGroup k H L a * loopTranslation P l L * ArcGroup.toLoopGroup k H L b) :
    ∃ (D : Subalgebra k L) (hι : ι.range ≤ D), D.FG ∧ ∃ a' b' : ArcGroup k H D,
      LoopGroup.map k H ((Subalgebra.inclusion hι).comp ι.rangeRestrict) g =
        ArcGroup.toLoopGroup k H D a' * loopTranslation P l D *
          ArcGroup.toLoopGroup k H D b' := by
  classical
  obtain ⟨N, hN, hbound⟩ := exists_conj_bound P l
  obtain ⟨S, hS⟩ := (inferInstance : Algebra.FiniteType k H).out
  let coeffs : Finset L :=
    (S ×ˢ Finset.range N).image fun p => PowerSeries.coeff p.2 (a.toAlgHom p.1)
  let D : Subalgebra k L := ι.range ⊔ Algebra.adjoin k (coeffs : Set L)
  have hι : ι.range ≤ D := le_sup_left
  have hDFG : D.FG := by
    refine Subalgebra.FG.sup ?_ ⟨coeffs, rfl⟩
    rw [← Algebra.map_top]
    exact (Algebra.FiniteType.out (R := k) (A := A)).map ι
  have hcoeff : ∀ h i, i < N → PowerSeries.coeff i (a.toAlgHom h) ∈ D := fun h => by
    have hh : h ∈ Algebra.adjoin k (S : Set H) := hS ▸ Algebra.mem_top
    induction hh using Algebra.adjoin_induction with
    | mem x hx =>
      intro i hi
      exact (le_sup_right : Algebra.adjoin k (coeffs : Set L) ≤ D) (Algebra.subset_adjoin
        (Finset.mem_image.2 ⟨(x, i), Finset.mem_product.2 ⟨hx, Finset.mem_range.2 hi⟩, rfl⟩))
    | algebraMap r =>
      intro i hi
      rw [AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs
      · exact D.algebraMap_mem r
      · exact D.zero_mem
    | add x y _ _ hx hy => exact fun i hi => by simpa using add_mem (hx i hi) (hy i hi)
    | mul x y _ _ hx hy =>
      intro i hi
      rw [map_mul, PowerSeries.coeff_mul]
      refine sum_mem fun p hp => mul_mem (hx _ ?_) (hy _ ?_) <;>
        (have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega)
  let j : D⟦X⟧ →ₐ[k] L⟦X⟧ := PowerSeries.mapAlgHom D.val
  let J : Ideal D⟦X⟧ := Ideal.span {PowerSeries.X} ^ N
  have hJ : ∀ p q : D⟦X⟧, Ideal.Quotient.mk J p = Ideal.Quotient.mk J q ↔
      ∀ i < N, PowerSeries.coeff i (j p) = PowerSeries.coeff i (j q) := fun p q => by
    rw [Ideal.Quotient.eq, show J = _ from Ideal.span_singleton_pow PowerSeries.X N,
      Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    refine forall₂_congr fun i _ => ?_
    simp [j, PowerSeries.mapAlgHom_apply, sub_eq_zero]
  let trunc : H → D⟦X⟧ := fun h => PowerSeries.mk fun i =>
    if hi : i < N then ⟨PowerSeries.coeff i (a.toAlgHom h), hcoeff h i hi⟩ else 0
  have htrunc : ∀ h i, i < N →
      PowerSeries.coeff i (j (trunc h)) = PowerSeries.coeff i (a.toAlgHom h) :=
    fun h i hi => by simp [j, PowerSeries.mapAlgHom_apply, trunc, hi]
  let f : H →ₐ[k] D⟦X⟧ ⧸ J :=
    { toFun := fun h => Ideal.Quotient.mk J (trunc h)
      map_one' := (hJ _ 1).2 fun i hi => by simp [htrunc _ i hi]
      map_mul' := fun x y => (hJ _ _).2 fun i hi => by
        rw [htrunc _ i hi]
        simp only [map_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
        rw [htrunc _ _ (by omega), htrunc _ _ (by omega)]
      map_zero' := (hJ _ 0).2 fun i hi => by simp [htrunc _ i hi]
      map_add' := fun x y => (hJ _ _).2 fun i hi => by
        simp [map_add, htrunc _ i hi]
      commutes' := fun r => (hJ _ (algebraMap k D⟦X⟧ r)).2 fun i hi => by
        rw [htrunc _ i hi, AlgHom.commutes, AlgHom.commutes] }
  have : IsAdicComplete J D⟦X⟧ := isAdicComplete_pow _ hN
  have : Algebra.Smooth k H := smooth_of_finiteType_of_charZero k H
  obtain ⟨a₁, ha₁⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  let a' : ArcGroup k H D := Points.ofAlgHom k H a₁
  have hclose : ∀ h, (PowerSeries.X : L⟦X⟧) ^ N ∣
      j (a'.toAlgHom h) - a.toAlgHom h := fun h => by
    rw [PowerSeries.X_pow_dvd_iff]
    intro i hi
    rw [map_sub, sub_eq_zero, Points.toAlgHom_ofAlgHom,
      (hJ (a₁ h) (trunc h)).1 (congr($ha₁ h)) i hi, htrunc h i hi]
  let c : ArcGroup k H L := (ArcGroup.map k H D.val a')⁻¹ * a
  have hc : ∀ h, (PowerSeries.X : L⟦X⟧) ^ N ∣
      c.toAlgHom h - algebraMap k L⟦X⟧ (Coalgebra.counit h) := by
    let J' : Ideal L⟦X⟧ := Ideal.span {PowerSeries.X ^ N}
    have hq : pointsMap k H (Ideal.Quotient.mkₐ k J') (ArcGroup.map k H D.val a') =
        pointsMap k H (Ideal.Quotient.mkₐ k J') a :=
      Points.toAlgHom_injective (AlgHom.ext fun h => by
        rw [Points.toAlgHom_pointsMap, Points.toAlgHom_pointsMap, ArcGroup.map,
          Points.toAlgHom_pointsMap]
        exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hclose h)))
    have hc1 : pointsMap k H (Ideal.Quotient.mkₐ k J') c = 1 := by
      rw [map_mul, map_inv, hq, inv_mul_cancel]
    intro h
    refine Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_)
    have := congr($(hc1).toAlgHom h)
    rwa [Points.toAlgHom_pointsMap, Points.toAlgHom_one_apply] at this
  obtain ⟨d, hd⟩ := hbound L c hc
  let γ : A →ₐ[k] D := (Subalgebra.inclusion hι).comp ι.rangeRestrict
  let m : LaurentSeries D →ₐ[k] LaurentSeries L := LaurentSeries.mapAlgHom D.val
  have hloop : ∀ x : ArcGroup k H D, pointsMap k H m (ArcGroup.toLoopGroup k H D x) =
      ArcGroup.toLoopGroup k H L (ArcGroup.map k H D.val x) := fun x => by
    refine Points.toAlgHom_injective (AlgHom.ext fun h => ?_)
    simp only [ArcGroup.toLoopGroup, ArcGroup.map, Points.toAlgHom_pointsMap, AlgHom.comp_apply]
    refine HahnSeries.ext (funext fun i => ?_)
    change ((HahnSeries.ofPowerSeries ℤ D _).coeff i : L) =
      (HahnSeries.ofPowerSeries ℤ L _).coeff i
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    split_ifs
    · rfl
    · simp [PowerSeries.mapAlgHom_apply]
  have hmv : pointsMap k H m (loopTranslation P l D) = loopTranslation P l L := by
    rw [loopTranslation, loopTranslation, pointsMap_cocharacterUnitPoint]
    congr 1
    exact Units.ext (HahnSeries.map_single (D.val : D →+* L).toAddMonoidHom.toZeroHom)
  have hg : pointsMap k H m (LoopGroup.map k H γ g) = LoopGroup.map k H ι g := by
    refine Points.toAlgHom_injective (AlgHom.ext fun h => ?_)
    simp only [LoopGroup.map, Points.toAlgHom_pointsMap, AlgHom.comp_apply]
    exact HahnSeries.ext (funext fun i => rfl)
  let r : LoopGroup k H D :=
    (loopTranslation P l D)⁻¹ * (ArcGroup.toLoopGroup k H D a')⁻¹ * LoopGroup.map k H γ g
  have hr : pointsMap k H m r = ArcGroup.toLoopGroup k H L (d * b) := by
    rw [map_mul, map_mul, map_inv, map_inv, hmv, hloop, hg, e, map_mul, hd]
    simp only [c, map_mul, map_inv]
    group
  obtain ⟨b', hb'⟩ := exists_toLoopGroup_eq (g := r) fun h => by
    refine ⟨PowerSeries.mk fun i => (r.toAlgHom h).coeff (i : ℤ), ?_⟩
    refine HahnSeries.ext (funext fun i => Subtype.ext ?_)
    have hneg : i < 0 → ((r.toAlgHom h).coeff i : L) = 0 := fun hi => by
      have := congr(($(hr).toAlgHom h).coeff i)
      simp only [ArcGroup.toLoopGroup, Points.toAlgHom_pointsMap, AlgHom.comp_apply] at this
      refine Eq.trans ?_ (this.trans ?_)
      · rfl
      · exact (PowerSeries.coeff_coe _ _).trans (if_pos hi)
    refine Eq.trans (congrArg Subtype.val (PowerSeries.coeff_coe _ _)) ?_
    split_ifs with hi
    · exact (hneg hi).symm
    · lift i to ℕ using not_lt.1 hi
      simp
  refine ⟨D, hι, hDFG, a', b', ?_⟩
  rw [hb']
  simp only [r, γ]
  group

end LanglandsTheory

end
