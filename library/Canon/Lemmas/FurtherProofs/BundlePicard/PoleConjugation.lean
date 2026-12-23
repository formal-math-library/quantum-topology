/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Generation

/-!
# Conjugation by root loops with a simple pole

Let `i` be a root of a split group whose negative is the only root with pairing less than `-1` with
the coroot of `i`, for instance the highest root.  A loop without pole becomes, after
multiplication on the right by a constant and by one root loop for `-i` that vanishes at `t = 0`, a
loop whose conjugates by the root loops `x_i (α / t)` have no pole either, for all numbers `α`
(`exists_conj_pole_mem_range`).

The proof puts `t = s ^ 2` and conjugates by the coroot of `i` at `s`.  This turns `x_i (α / t)`
into the constant `x_i α`, and a loop that is `1` at `t = 0` into a loop in `s` without pole whose
value at `s = 0` lies in the root subgroup of `-i`; the factor in the theorem makes this value `1`.
Then the conjugates by `x_i α` are `1` at `s = 0` too, so they lie in the big cell with coordinates
that vanish at `s = 0`, and conjugating back gives coordinates whose poles in `s` are at most
simple.  They are series in `t = s ^ 2`, so they have no pole.
-/

noncomputable section

open HopfAlgebra
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries

universe u

namespace LaurentSeries

variable (k : Type u) [Field k]

/-- The map of Laurent series with `t ↦ t ^ 2`. -/
def doubleAlgHom : LaurentSeries k →ₐ[k] LaurentSeries k where
  __ := HahnSeries.embDomainRingHom (R := k) (AddMonoidHom.mulLeft (2 : ℤ))
    (mul_right_injective₀ two_ne_zero) fun m n => by simp
  commutes' c := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    exact HahnSeries.embDomainRingHom_C

variable {k}

theorem coeff_doubleAlgHom_two_mul (f : LaurentSeries k) (n : ℤ) :
    (doubleAlgHom k f).coeff (2 * n) = f.coeff n :=
  HahnSeries.embDomain_coeff (f := ⟨⟨fun n => 2 * n, mul_right_injective₀ two_ne_zero⟩, by simp⟩)

theorem doubleAlgHom_single (n : ℤ) (c : k) :
    doubleAlgHom k (HahnSeries.single n c) = HahnSeries.single (2 * n) c :=
  HahnSeries.embDomain_single

theorem doubleAlgHom_mem_degreeGE {f : LaurentSeries k} {n : ℤ} (hf : f ∈ degreeGE n) :
    doubleAlgHom k f ∈ degreeGE (2 * n) := fun m hm => by
  by_cases h : ∃ l, 2 * l = m
  · obtain ⟨l, rfl⟩ := h
    rw [coeff_doubleAlgHom_two_mul]
    exact hf l (by omega)
  · exact HahnSeries.embDomain_of_notMem_range h

theorem mem_degreeGE_of_doubleAlgHom {f : LaurentSeries k} {n : ℤ}
    (hf : doubleAlgHom k f ∈ degreeGE (2 * n - 1)) : f ∈ degreeGE n := fun m hm => by
  rw [← coeff_doubleAlgHom_two_mul]
  exact hf _ (by omega)

/-- The constant coefficient of a power series as a Laurent series. -/
theorem coeff_zero_ofPowerSeriesAlgHom (f : PowerSeries k) :
    (ofPowerSeriesAlgHom k k f).coeff 0 = PowerSeries.constantCoeff f :=
  (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) f 0).trans
    (PowerSeries.coeff_zero_eq_constantCoeff_apply f)

/-- Power series without constant coefficient vanish at `t = 0`. -/
theorem ofPowerSeriesAlgHom_mem_degreeGE_one {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 0) : ofPowerSeriesAlgHom k k f ∈ degreeGE (k := k) 1 :=
  fun m hm => by
    rcases (show m < 0 ∨ m = 0 by omega) with h | rfl
    · exact mem_degreeGE_zero_iff.2 ⟨f, rfl⟩ m h
    · rw [coeff_zero_ofPowerSeriesAlgHom, hf]

/-- The map `t ↦ t ^ 2` of power series. -/
theorem exists_double_powerSeries : ∃ σ : PowerSeries k →ₐ[k] PowerSeries k,
    (∀ f, ofPowerSeriesAlgHom k k (σ f) = doubleAlgHom k (ofPowerSeriesAlgHom k k f)) ∧
      ∀ f, PowerSeries.constantCoeff (σ f) = PowerSeries.constantCoeff f := by
  let j := AlgEquiv.ofInjective (ofPowerSeriesAlgHom k k)
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
  let σ := j.symm.toAlgHom.comp (((doubleAlgHom k).comp (ofPowerSeriesAlgHom k k)).codRestrict
    (ofPowerSeriesAlgHom k k).range fun f => mem_degreeGE_zero_iff.1 (by
      simpa using doubleAlgHom_mem_degreeGE (mem_degreeGE_zero_iff.2 ⟨f, rfl⟩)))
  have h (f) : ofPowerSeriesAlgHom k k (σ f) = doubleAlgHom k (ofPowerSeriesAlgHom k k f) :=
    congrArg Subtype.val (j.apply_symm_apply _)
  refine ⟨σ, h, fun f => ?_⟩
  rw [← coeff_zero_ofPowerSeriesAlgHom, h, ← mul_zero (2 : ℤ), coeff_doubleAlgHom_two_mul,
    coeff_zero_ofPowerSeriesAlgHom]

end LaurentSeries

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- Arcs through the unit have coordinates on the big cell that are trivial at `t = 0`. -/
theorem exists_cellPt_eq_of_reduction {g : ArcGroup k H k} (h : ArcGroup.reduction k H g = 1) :
    ∃ (s : Multiplicative X →* PowerSeries k) (a : ι → PowerSeries k), D.cellPt s a = g ∧
      (∀ y, PowerSeries.constantCoeff (s y) = 1) ∧ ∀ i, PowerSeries.constantCoeff (a i) = 0 := by
  obtain ⟨f, hf, hsurj⟩ := D.exists_cellFunction
  obtain ⟨s, a, rfl⟩ := hsurj g (by
    have h1 := congrArg (fun p => Points.toAlgHom p f) h
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    rw [show PowerSeries.constantCoeff (g.toAlgHom f) = _ from h1, Points.toAlgHom_one_apply]
    exact hf.isUnit)
  rw [ArcGroup.reduction, map_cellPt, ← D.cellPt_one_zero] at h
  exact ⟨s, a, rfl, DFunLike.congr_fun (D.cellPoint_inj h).1, congrFun (D.cellPoint_inj h).2⟩

/-- The coroot at `t` and root points. -/
theorem cotor_unitT_x (i j : ι) (f : LaurentSeries k) :
    D.cotor i (unitT k) * D.x j f * (D.cotor i (unitT k))⁻¹ =
      D.x j (HahnSeries.single (D.P.pairing j i) 1 * f) := by
  rw [cotor, tor_x, ← coe_unitT_zpow]
  simp [cocharacterPoint]

/-- The coroot at `t` and points of the big cell. -/
theorem cotor_unitT_cellPt (i : ι) (s : Multiplicative X →* LaurentSeries k)
    (a : ι → LaurentSeries k) :
    D.cotor i (unitT k) * D.cellPt s a * (D.cotor i (unitT k))⁻¹ =
      D.cellPt s fun j => HahnSeries.single (D.P.pairing j i) 1 * a j := by
  rw [cotor, tor_cellPt]
  congr 1
  funext j
  rw [← coe_unitT_zpow]
  simp [cocharacterPoint]

/-- A point over a field lies in the big cell if its image under a map of rings does. -/
theorem exists_cellPt_of_map {K K' : Type u} [Field K] [Algebra k K] [CommRing K'] [Algebra k K']
    [Nontrivial K'] (σ : K →ₐ[k] K') {u : Points k H K} {s' : Multiplicative X →* K'} {a' : ι → K'}
    (h : pointsMap k H σ u = D.cellPt s' a') :
    ∃ s a, D.cellPt s a = u ∧ (∀ y, σ (s y) = s' y) ∧ ∀ i, σ (a i) = a' i := by
  obtain ⟨hinj, f, hf, hsurj⟩ := D.cell
  have h1 := congrArg (fun p => Points.toAlgHom p f) h
  obtain ⟨s, a, rfl⟩ := exists_cellPoint_eq hinj hf hsurj u (IsUnit.mk0 _ fun h0 => by
    refine (hf.map (cellEval (k := k) s' a')).ne_zero ?_
    rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint]
    exact h1.symm.trans ((congrArg σ h0).trans (map_zero σ)))
  have h2 := D.cellPoint_inj ((D.map_cellPt σ s a).symm.trans h)
  exact ⟨s, a, rfl, DFunLike.congr_fun h2.1, congrFun h2.2⟩

variable {D} in
/-- Let `-i` be the only root whose pairing with the coroot of `i` is less than `-1`.  Every loop
without pole becomes, after multiplication on the right by a constant and a multiple of the root
loop `x_{-i} z`, `z = t + ⋯`, a loop whose conjugates by all `x_i (α / t)` are without pole. -/
theorem exists_conj_pole_mem_range {i : ι} (hi : ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i)
    {z : LaurentSeries k} (hz : z - HahnSeries.single 1 1 ∈ degreeGE 2) {p : LoopGroup k H k}
    (hp : p ∈ (ArcGroup.toLoopGroup k H k).range) :
    ∃ (g : Points k H k) (β : k), ∀ α : k, D.x i (HahnSeries.single (-1) α) *
      (p * pointsMap k H (Algebra.ofId k (LaurentSeries k)) g * D.x (D.opp i) (β • z)) *
        (D.x i (HahnSeries.single (-1) α))⁻¹ ∈ (ArcGroup.toLoopGroup k H k).range := by
  classical
  obtain ⟨g, rfl⟩ := hp
  let j := ofPowerSeriesAlgHom k k
  let σ := doubleAlgHom k
  let τ := D.cotor i (unitT k)
  let L : LoopGroup k H k →* LoopGroup k H k := (MulAut.conj τ).toMonoidHom.comp (pointsMap k H σ)
  have hL (p : LoopGroup k H k) : L p = τ * pointsMap k H σ p * τ⁻¹ := rfl
  let c := (ArcGroup.reduction k H g)⁻¹
  let h := g * pointsMap k H (Algebra.ofId k (PowerSeries k)) c
  have hred (p : Points k H k) :
      ArcGroup.reduction k H (pointsMap k H (Algebra.ofId k (PowerSeries k)) p) = p := by
    rw [ArcGroup.reduction, pointsMap_pointsMap,
      Subsingleton.elim (AlgHom.comp _ _) (AlgHom.id k k)]
    rfl
  have hh : ArcGroup.reduction k H h = 1 := by
    rw [map_mul, hred, mul_inv_cancel]
  have hopp (l : ι) : D.P.pairing (D.opp l) i = -D.P.pairing l i :=
    RootPairing.pairing_reflectionPerm_self_left (P := D.P) l i
  have hp (l : ι) : -2 ≤ D.P.pairing l i := by
    rcases eq_or_ne l (D.opp i) with rfl | hl
    · rw [hopp, RootPairing.pairing_same]
    · exact (hi l hl).trans' (by norm_num)
  have hp' (l : ι) : D.P.pairing l i ≤ 2 := by
    have := hp (D.opp l)
    rw [hopp] at this
    linarith
  obtain ⟨s, a, hs, hs0, ha0⟩ := D.exists_cellPt_eq_of_reduction hh
  obtain ⟨σ₀, hσ₀, hσ₀'⟩ := exists_double_powerSeries (k := k)
  -- the coordinates after conjugation
  have ha1 (l : ι) : σ (j (a l)) ∈ degreeGE (2 * 1) :=
    doubleAlgHom_mem_degreeGE (ofPowerSeriesAlgHom_mem_degreeGE_one (ha0 l))
  have ha2 (l : ι) := mul_mem_degreeGE (single_mem_degreeGE (D.P.pairing l i) (1 : k)) (ha1 l)
  choose b hb using fun l => mem_degreeGE_zero_iff.1 (degreeGE_anti (by linarith [hp l]) (ha2 l))
  have hz1 : z ∈ degreeGE 1 := by
    simpa using add_mem (degreeGE_anti one_le_two hz) (single_mem_degreeGE 1 1)
  obtain ⟨z', hz'⟩ := mem_degreeGE_zero_iff.1 (show HahnSeries.single (-2) 1 * σ z ∈ degreeGE 0 from
    degreeGE_anti (by norm_num)
      (mul_mem_degreeGE (single_mem_degreeGE (-2) 1) (doubleAlgHom_mem_degreeGE hz1)))
  let v := D.cellPt ((σ₀ : PowerSeries k →* PowerSeries k).comp s) b
  have hv : ArcGroup.toLoopGroup k H k v = L (ArcGroup.toLoopGroup k H k h) := by
    rw [hL, ← hs, ArcGroup.toLoopGroup, map_cellPt, map_cellPt, map_cellPt, cotor_unitT_cellPt]
    exact congrArg₂ D.cellPt (MonoidHom.ext fun y => hσ₀ (s y)) (funext hb)
  let β := PowerSeries.constantCoeff (b (D.opp i))
  have hv' : ArcGroup.reduction k H v = D.x (D.opp i) β := by
    rw [ArcGroup.reduction, map_cellPt, ← cellPt_single]
    refine congrArg₂ D.cellPt (MonoidHom.ext fun y => (hσ₀' (s y)).trans (hs0 y))
      (funext fun l => ?_)
    rcases eq_or_ne l (D.opp i) with rfl | hl
    · exact (Pi.single_eq_same (M := fun _ => k) _ β).symm
    · refine Eq.trans ?_ (Pi.single_eq_of_ne (M := fun _ => k) hl β).symm
      refine (coeff_zero_ofPowerSeriesAlgHom (b l)).symm.trans ?_
      rw [hb]
      exact ha2 l 0 (by linarith [hi l hl])
  let v' := v * D.x (D.opp i) (PowerSeries.C (-β) * z')
  have hz0 : PowerSeries.constantCoeff z' = 1 := by
    have h1 := hz 1 one_lt_two
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_eq_zero] at h1
    rw [← coeff_zero_ofPowerSeriesAlgHom, hz', ← add_neg_cancel (2 : ℤ),
      HahnSeries.coeff_single_mul_add, one_mul, ← mul_one (2 : ℤ), coeff_doubleAlgHom_two_mul, h1]
  have hv'' : ArcGroup.reduction k H v' = 1 := by
    rw [map_mul, hv', ArcGroup.reduction, map_x, ← x_add]
    refine Eq.trans (congrArg (D.x (D.opp i)) ?_) (D.x_zero (D.opp i))
    refine (congrArg (β + ·) (map_mul PowerSeries.constantCoeff _ z')).trans ?_
    rw [hz0, PowerSeries.constantCoeff_C, mul_one, add_neg_cancel]
  have hx (l : ι) (f : LaurentSeries k) :
      L (D.x l f) = D.x l (HahnSeries.single (D.P.pairing l i) 1 * σ f) := by
    rw [hL, map_x, cotor_unitT_x]
  refine ⟨c, -β, fun α => ?_⟩
  obtain ⟨s', a', hs', hs0', ha0'⟩ := D.exists_cellPt_eq_of_reduction
    (g := D.x i (PowerSeries.C α) * v' * (D.x i (PowerSeries.C α))⁻¹) (by
      rw [map_mul, map_mul, map_inv, hv'', mul_one, mul_inv_cancel])
  set u := D.x i (HahnSeries.single (-1) α) *
      (ArcGroup.toLoopGroup k H k g * pointsMap k H (Algebra.ofId k (LaurentSeries k)) c *
        D.x (D.opp i) (-β • z)) * (D.x i (HahnSeries.single (-1) α))⁻¹ with hu
  have hxi (f : PowerSeries k) (l : ι) :
      ArcGroup.toLoopGroup k H k (D.x l f) = D.x l (j f) := by
    rw [ArcGroup.toLoopGroup, map_x]
  have hLu : L u = ArcGroup.toLoopGroup k H k (D.cellPt s' a') := by
    have h1 : L (D.x i (HahnSeries.single (-1) α)) =
        ArcGroup.toLoopGroup k H k (D.x i (PowerSeries.C α)) := by
      rw [hx, hxi, RootPairing.pairing_same, doubleAlgHom_single, HahnSeries.single_mul_single,
        one_mul]
      exact congrArg (D.x i) (HahnSeries.ofPowerSeries_C α).symm
    have h2 : L (D.x (D.opp i) (-β • z)) =
        ArcGroup.toLoopGroup k H k (D.x (D.opp i) (PowerSeries.C (-β) * z')) := by
      rw [← HahnSeries.C_mul_eq_smul, hx, hxi, hopp, RootPairing.pairing_same, map_mul, map_mul,
        hz', mul_left_comm]
      exact congrArg (fun c => D.x (D.opp i) (c * _))
        ((doubleAlgHom_single 0 (-β)).trans (HahnSeries.ofPowerSeries_C (-β)).symm)
    have h3 : ArcGroup.toLoopGroup k H k g * pointsMap k H (Algebra.ofId k (LaurentSeries k)) c =
        ArcGroup.toLoopGroup k H k h := by
      rw [map_mul, ArcGroup.toLoopGroup, pointsMap_pointsMap,
        Subsingleton.elim (AlgHom.comp _ _) (Algebra.ofId k (LaurentSeries k))]
    rw [hs', hu, h3]
    simp only [map_mul, map_inv, h1, h2, ← hv, v']
  have hu' : pointsMap k H σ u = D.cellPt ((j : PowerSeries k →* LaurentSeries k).comp s')
      fun l => HahnSeries.single (-D.P.pairing l i) 1 * j (a' l) := by
    refine (MulAut.conj τ).injective (hLu.trans ?_)
    rw [MulAut.conj_apply, cotor_unitT_cellPt, ArcGroup.toLoopGroup, map_cellPt]
    refine congrArg (D.cellPt _) (funext fun l => ?_)
    rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, one_mul]
    exact (one_mul _).symm
  obtain ⟨s'', a'', hs'', h1, h2⟩ := D.exists_cellPt_of_map σ hu'
  rw [← hs'']
  refine D.cellPt_mem _ (D.torusArcs_le_range ⟨s'', fun y => ?_, rfl⟩) fun l =>
    D.loopRoot_le_range le_rfl (D.x_mem_loopRoot ?_)
  · have h3 : σ (s'' y) ∈ degreeGE 0 := by
      rw [h1]
      exact mem_degreeGE_zero_iff.2 ⟨s' y, rfl⟩
    exact mem_degreeGE_of_doubleAlgHom (degreeGE_anti (by norm_num) h3)
  · have h3 : σ (a'' l) ∈ degreeGE (-D.P.pairing l i + 1) := by
      rw [h2]
      exact mul_mem_degreeGE (single_mem_degreeGE _ 1)
        (ofPowerSeriesAlgHom_mem_degreeGE_one (ha0' l))
    exact mem_degreeGE_of_doubleAlgHom (degreeGE_anti (by linarith [hp' l]) h3)

end HopfAlgebra.CellDatum
