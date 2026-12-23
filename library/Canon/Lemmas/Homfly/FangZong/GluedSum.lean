/-
The invariants of a torus-knot brane as glued cumulants of framed products.
-/
import Canon.Lemmas.Homfly.FangZong.Assembly
import Canon.Lemmas.Homfly.FangZong.GraphValue
import Canon.Lemmas.Homfly.FangZong.VertexEquality
import Canon.Lemmas.Homfly.TorusKnot.LogCumulant
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# The glued form of the invariants of a torus-knot brane

In every degree the sum over all graphs with given discs, times their factors, is a constant for
each disc times the framed product of the discs at `p_k = (1 - q^k) / ς(k)` times the factor
without discs, after `ħ = i x`.  Divided by the sum without discs and passed to cumulants, that
makes the sums over connected graphs the cumulants of the framed products, so the open invariants
are glued.  The equalities hold in degrees at most the bound `N` on the degrees of the edges; so
they are stated in the series modulo `q^(N+1)`.

## Main results

* `GromovWitten.TorusKnotBrane.isGlued`: **the invariants are glued**.
-/

noncomputable section

open Finset MvPolynomial SymmetricFunction BipartiteGraphSum GromovWitten
  GromovWitten.TorusKnotBrane
open TopologicalVertex.Continuation (powerProduct pointValues)

namespace Homfly.TorusKnot

/-- The framing of a product of power sums is the framed product. -/
theorem framing_powerProduct_eq_gPos {f : ℂ} (hf : f ≠ 0) (L : List ℕ+) :
    framing f (powerProduct (↑(L.map PNat.val) : Multiset ℕ)) = gPos f L := by
  induction L with
  | nil => simp [powerProduct, gPos_nil, framing_one]
  | cons k L ih =>
    rw [List.map_cons, ← Multiset.cons_coe, TopologicalVertex.Continuation.powerProduct_cons,
      gPos_cons, opE_apply, ← ih, ← varsigma_mul_framing_X_mul f k.pos, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ (varsigma_ne_zero (mul_ne_zero hf (by exact_mod_cast k.pos.ne'))), map_one,
      one_mul]

/-- The evaluation at `p_k = (1 - q^k) / ς(k)`, the powers of `q` outside. -/
def glueHom : MvPolynomial ℕ (LaurentSeries ℂ) →+* PowerSeries (LaurentSeries ℂ) :=
  eval₂Hom PowerSeries.C fun j =>
    PowerSeries.C (pointValues ⊥ (j + 1)) * (1 - PowerSeries.X ^ (j + 1))

/-- The powers of `q` and of the coupling commute. -/
theorem coeff_glueHom (H : MvPolynomial ℕ (LaurentSeries ℂ)) (d : ℕ) (e : ℤ) :
    (PowerSeries.coeff d (glueHom H)).coeff e = PowerSeries.coeff d
      ((evalSigma PowerSeries.C (fun j => 1 - PowerSeries.X ^ (j + 1)) H).coeff e) := by
  induction H using MvPolynomial.induction_on' with
  | monomial μ c =>
    set p : PowerSeries ℂ := μ.prod fun j k => (1 - PowerSeries.X ^ (j + 1)) ^ k with hp
    have hmap : (μ.prod fun j k => (1 - PowerSeries.X ^ (j + 1) :
        PowerSeries (LaurentSeries ℂ)) ^ k) =
        PowerSeries.map (HahnSeries.C : ℂ →+* LaurentSeries ℂ) p := by
      rw [hp, map_finsuppProd]
      simp
    rw [glueHom, eval₂Hom_monomial, evalSigma_monomial]
    simp only [fun j => TopologicalVertex.Continuation.pointValues_bot (K := ℂ) (Nat.succ_pos j)]
    simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
    rw [show (μ.prod fun j k => (1 - PowerSeries.X ^ (j + 1) : PowerSeries ℂ) ^ k) = p from rfl,
      hmap, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, mul_comm,
      HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
    exact (PowerSeries.coeff_mul_C d p _).symm
  | add p q hp hq => simp [map_add, HahnSeries.coeff_add, hp, hq]

/-- A homomorphism of rings carries cumulants to cumulants. -/
theorem map_cumulant {α A C : Type*} [CommRing A] [CommRing C] (φ : A →+* C) (G : List α → A)
    (hG : G [] = 1) (m : α) (K : List α) :
    φ (cumulant G m K) = cumulant (fun S => φ (G S)) m K :=
  map_connectedPart φ _ G hG K

end Homfly.TorusKnot

namespace GromovWitten.TorusKnotBrane

open Homfly.TorusKnot

variable {P Q : ℕ}

/-- The constant of a disc of winding `k`. -/
def discConstant (P Q : ℕ) (k : ℕ) : ℂ :=
  -((-1) ^ ((P + Q) * k) * Complex.I / (k : ℂ))

/-- The substitution `ħ = i x` as a homomorphism of rings. -/
def scaleI : LaurentSeries ℂ →+* LaurentSeries ℂ :=
  RingHomClass.toRingHom (LaurentSeries.scaleVariable Complex.I_ne_zero)

/-- The factor without discs. -/
def vacuumSeries : PowerSeries (LaurentSeries ℂ) :=
  PowerSeries.mk fun m => completeOfPowerSum
    (fun k => -(pointValues ⊥ k * pointValues ⊥ k : LaurentSeries ℂ)) m

/-- **The sum over all graphs with a list of discs**, in degrees at most `N`. -/
theorem coeff_disks_mul_diagonal_allList (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
    (K : List ℕ+) {N J : ℕ} (hJ : J ≤ N) :
    PowerSeries.coeff J
        ((K.map fun k : ℕ+ =>
            PowerSeries.C (HahnSeries.C ((diskFactor P Q k : ℚ) : ℂ))).prod *
          PowerSeries.diagonal (allList (firstVertex P Q ℂ N) (secondVertex P Q ℂ N)
            (edgeSeries P Q ℂ N) (K.map fun k : ℕ+ => (1 / (k : ℕ) : ℚ)))) =
      PowerSeries.coeff J (PowerSeries.map scaleI vacuumSeries *
        ((K.map fun k : ℕ+ => PowerSeries.C (HahnSeries.C (discConstant P Q k))).prod *
          PowerSeries.map scaleI
            (glueHom (gPos ((P : ℂ) / Q) (K.map fun k => Q.toPNat hQ * k))))) := by
  classical
  set μ : Fin K.length → ℕ := fun j => (K.get j : ℕ) with hμdef
  have h := disk_mul_coeff_allSeries_eq hP hQ hPQ
    (fun L hL => hodgeAmplitude_eq_markingAmplitude hP hQ 0 (fun p hp => by
        rcases hL p hp with h' | ⟨ν, hν, rfl⟩
        exacts [h'.2.1, Nat.mul_pos hQ hν])
      fun p hp q hq => flagParameter_add_ne_zero hP hQ (hL p hp) (hL q hq))
    (fun L hL => hodgeAmplitude_eq_markingAmplitude hP hQ 1 (fun p hp => (hL p hp).2)
      fun p hp q hq => flagParameter_add_ne_zero_one hP (hL p hp) (hL q hq))
    μ (fun j => (K.get j).pos) hJ
  have hprod : ∀ f : ℕ → ℂ, HahnSeries.C (∏ j, f (μ j)) =
      (K.map fun k : ℕ+ => (HahnSeries.C (f k) : LaurentSeries ℂ)).prod := fun f => by
    rw [map_prod, ← List.prod_ofFn]
    exact congrArg List.prod
      (List.ofFn_getElem_eq_map K fun k : ℕ+ => (HahnSeries.C (f k) : LaurentSeries ℂ))
  have hpC : ∀ f : ℕ+ → LaurentSeries ℂ,
      (K.map fun k => PowerSeries.C (f k)).prod = PowerSeries.C (K.map f).prod := fun f => by
    rw [map_list_prod, List.map_map]
    rfl
  have hall : allList (firstVertex P Q ℂ N) (secondVertex P Q ℂ N) (edgeSeries P Q ℂ N)
      (K.map fun k : ℕ+ => (1 / (k : ℕ) : ℚ)) = allSeries (firstVertex P Q ℂ N)
        (secondVertex P Q ℂ N) (edgeSeries P Q ℂ N) fun j => 1 / (μ j : ℚ) := by
    refine allSeries_eq_of_map_eq _ _ _ ?_
    rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_get]
    exact congrArg _ (List.ofFn_getElem_eq_map K fun k : ℕ+ => (1 / (k : ℕ) : ℚ)).symm
  have hdisc : discFunction P Q μ =
      gPos ((P : ℂ) / Q) (K.map fun k => Q.toPNat hQ * k) := by
    rw [← framing_powerProduct_eq_gPos (div_ne_zero (Nat.cast_ne_zero.2 hP.ne')
      (Nat.cast_ne_zero.2 hQ.ne')), discFunction, discParts, Fin.univ_val_map, List.map_map]
    exact congrArg (fun L : List ℕ => framing ((P : ℂ) / Q) (powerProduct (L : Multiset ℕ)))
      (List.ofFn_getElem_eq_map K fun k : ℕ+ => Q * (k : ℕ))
  rw [map_prod (algebraMap ℚ ℂ), hprod (fun k => algebraMap ℚ ℂ (diskFactor P Q k)),
    show (∏ j, -((-1) ^ ((P + Q) * μ j) * Complex.I / (μ j : ℂ))) =
      ∏ j, discConstant P Q (μ j) from rfl, hprod, hdisc, ← hall] at h
  rw [hpC, hpC, PowerSeries.coeff_C_mul, mul_left_comm, PowerSeries.coeff_C_mul, ← map_mul,
    PowerSeries.coeff_map]
  simp only [← eq_ratCast (algebraMap ℚ ℂ)]
  exact h

/-- **The open invariants are glued.** -/
theorem isGlued {g : ℕ} (H : HasHodgeNumbers g) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) :
    IsGlued P hQ g := by
  classical
  intro h μ
  ext d
  set F : ℂ := (P : ℂ) / Q
  set z : ℕ+ → ℚ := fun μ => 1 / (μ : ℕ) with hz
  set D : ℕ+ → PowerSeries (LaurentSeries ℂ) := fun k =>
    PowerSeries.C (HahnSeries.C ((diskFactor P Q k : ℚ) : ℂ)) with hD
  set κ : ℕ+ → PowerSeries (LaurentSeries ℂ) := fun k =>
    PowerSeries.C (HahnSeries.C (discConstant P Q k)) with hκ
  set m : ℕ+ := μ 0
  set rest : List ℕ+ := List.ofFn fun i => μ i.succ with hrest
  set scale : ℕ+ → ℕ+ := fun k => Q.toPNat hQ * k with hscale
  set I : Ideal (PowerSeries (LaurentSeries ℂ)) := Ideal.span {PowerSeries.X ^ (d + 1)}
  set π : PowerSeries (LaurentSeries ℂ) →+* PowerSeries (LaurentSeries ℂ) ⧸ I :=
    Ideal.Quotient.mk I
  obtain ⟨u, hu⟩ := isUnit_allList_nil (φ := firstVertex P Q ℂ d) (ψ := secondVertex P Q ℂ d)
    (edgeSeries P Q ℂ d) (α := ℚ)
  set GA : List ℚ → PowerSeries (PowerSeries (LaurentSeries ℂ)) := fun K =>
    allList (firstVertex P Q ℂ d) (secondVertex P Q ℂ d) (edgeSeries P Q ℂ d) K * ↑u⁻¹ with hGA
  have hGA1 : GA [] = 1 := by
    simp only [hGA]
    rw [← hu, Units.mul_inv]
  set ψ : MvPolynomial ℕ (LaurentSeries ℂ) →+* PowerSeries (LaurentSeries ℂ) :=
    (PowerSeries.map scaleI).comp glueHom with hψ
  set A : List ℕ+ → PowerSeries (LaurentSeries ℂ) := fun K =>
    (K.map D).prod * PowerSeries.diagonal (GA (K.map z)) with hA
  set B : List ℕ+ → PowerSeries (LaurentSeries ℂ) := fun K =>
    (K.map κ).prod * ψ (gPos F (K.map scale)) with hB
  have hA1 : A [] = 1 := by simp [hA, hGA1]
  have hB1 : B [] = 1 := by simp [hB, gPos_nil]
  have hall : ∀ K : List ℕ+, π ((K.map D).prod * PowerSeries.diagonal
      (allList (firstVertex P Q ℂ d) (secondVertex P Q ℂ d) (edgeSeries P Q ℂ d) (K.map z))) =
        π (PowerSeries.map scaleI vacuumSeries * B K) := fun K =>
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (PowerSeries.X_pow_dvd_iff.2 fun n hn => by
      rw [map_sub, sub_eq_zero]
      exact coeff_disks_mul_diagonal_allList hP hQ hPQ K (Nat.lt_succ_iff.1 hn)))
  have hnorm : ∀ K : List ℕ+, π (A K) = π (B K) := fun K => by
    have h0 := hall []
    rw [List.map_nil, List.map_nil, List.prod_nil, one_mul, ← hu, hB1, mul_one] at h0
    simp only [hA, hGA, map_mul PowerSeries.diagonal, ← mul_assoc]
    rw [map_mul π, hall K, map_mul π, ← h0, mul_comm (π (PowerSeries.diagonal (u : PowerSeries _))),
      mul_assoc, ← map_mul π (PowerSeries.diagonal (u : PowerSeries _)),
      ← map_mul PowerSeries.diagonal, Units.mul_inv, map_one, ← map_mul π, mul_one]
  have hcum : π (((m :: rest).map D).prod * PowerSeries.diagonal (connectedList
      (firstVertex P Q ℂ d) (secondVertex P Q ℂ d) (edgeSeries P Q ℂ d) (z m) (rest.map z))) =
      π (((m :: rest).map κ).prod * ψ (cumulant (gPos F) (scale m) (rest.map scale))) := by
    rw [connectedList_eq_cumulant (edgeSeries P Q ℂ d) (firstVertex_zero P Q ℂ d)
      (secondVertex_zero P Q ℂ d) u hu, cumulant_map z GA hGA1,
      cumulant_map scale (gPos F) (gPos_nil F),
      map_cumulant PowerSeries.diagonal (fun S => GA (S.map z)) hGA1 m rest,
      map_cumulant (A := MvPolynomial ℕ (LaurentSeries ℂ)) ψ (fun S => gPos F (S.map scale))
        (by exact gPos_nil F) m rest,
      ← cumulant_mul_prod D (fun S => PowerSeries.diagonal (GA (S.map z)))
        (by simp [hGA1]) m rest,
      ← cumulant_mul_prod κ (fun S => ψ (gPos F (S.map scale))) (by simp [gPos_nil]) m rest]
    refine (map_cumulant (A := PowerSeries (LaurentSeries ℂ))
      (C := PowerSeries (LaurentSeries ℂ) ⧸ I) π A hA1 m rest).trans ?_
    simp only [hnorm]
    exact (map_cumulant (A := PowerSeries (LaurentSeries ℂ))
      (C := PowerSeries (LaurentSeries ℂ) ⧸ I) π B hB1 m rest).symm
  have hcoeff := (PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1
    (Ideal.Quotient.eq.1 hcum)) d (Nat.lt_succ_self d))
  rw [map_sub, sub_eq_zero] at hcoeff
  have hconn : connectedList (firstVertex P Q ℂ d) (secondVertex P Q ℂ d) (edgeSeries P Q ℂ d)
      (z m) (rest.map z) = connectedSeries (firstVertex P Q ℂ d) (secondVertex P Q ℂ d)
        (edgeSeries P Q ℂ d) (0 : Fin (h + 1)) fun j => z (μ j) := by
    refine connectedSeries_eq_of_map_eq _ _ _ rfl ?_
    rw [Fin.univ_succ, Fin.univ_succ, erase_cons, erase_cons, map_val, map_val, Multiset.map_map,
      Multiset.map_map, Fin.univ_val_map, Fin.univ_val_map]
    refine congrArg _ ((List.ofFn_get _).trans ?_)
    rw [hrest, List.map_ofFn]
    rfl
  have hprod : ∀ f : ℕ+ → ℂ, ((m :: rest).map fun k =>
      PowerSeries.C (HahnSeries.C (f k) : LaurentSeries ℂ)).prod =
        PowerSeries.C (HahnSeries.C (∏ j, f (μ j))) := fun f => by
    rw [Fin.prod_univ_succ, map_mul, map_mul, map_prod, map_prod, List.map_cons, List.prod_cons,
      hrest, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [hD, hκ, hprod, hprod, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hψ,
    RingHom.comp_apply, PowerSeries.coeff_map] at hcoeff
  have hval := congrArg (fun s : LaurentSeries ℂ => s.coeff (2 * (g : ℤ) - 2 + (h + 1 : ℕ))) hcoeff
  simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul] at hval
  rw [hconn, coeff_connectedSeries_eq ℂ H P Q _ (0 : Fin (h + 1)) le_rfl,
    show scaleI (PowerSeries.coeff d (glueHom
        (cumulant (gPos F) (scale m) (rest.map scale)))) = LaurentSeries.scaleVariable
          Complex.I_ne_zero (PowerSeries.coeff d (glueHom
            (cumulant (gPos F) (scale m) (rest.map scale)))) from rfl,
    LaurentSeries.scaleVariable_coeff, coeff_glueHom,
    show (2 : ℤ) * g - 2 + (h + 1 : ℕ) = 2 * g - 1 + h by push_cast; ring] at hval
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, openInvariant_nil hP hQ g d fun j => (μ j).pos,
    Rat.cast_mul, Rat.cast_prod,
    ← eq_ratCast (algebraMap ℚ ℂ) (closedGraphSum _ _ _ _ 1 _ _ _)]
  refine hval.trans ?_
  rw [← mul_assoc, hrest, List.map_ofFn]
  refine congrArg₂ (· * ·) ?_ rfl
  simp only [discConstant, prod_neg, card_univ, Fintype.card_fin, prod_div_distrib,
    prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, ← mul_sum]
  rw [mul_div_assoc', div_mul_eq_mul_div]
  refine congrArg₂ (· / ·) ?_ rfl
  have hI : (Complex.I : ℂ) ^ (h + 1) * Complex.I ^ (2 * (g : ℤ) - 1 + h) = (-1) ^ (g + h) := by
    rw [← zpow_natCast Complex.I, ← zpow_add₀ Complex.I_ne_zero,
      show ((h + 1 : ℕ) : ℤ) + (2 * (g : ℤ) - 1 + h) = ((2 * (g + h) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul, Complex.I_sq]
  have hh : (-1 : ℂ) ^ h * (-1) ^ h = 1 := by rw [← mul_pow]; norm_num
  have hg : (-1 : ℂ) ^ ((g : ℤ) - 1) = -(-1) ^ g := by
    rw [zpow_sub₀ (neg_ne_zero.2 one_ne_zero), zpow_natCast, zpow_one, div_neg, div_one]
  rw [pow_add (-1 : ℂ) g h] at hI
  rw [hg]
  linear_combination ((-1 : ℂ) ^ ((P + Q) * ∑ j, (μ j : ℕ)) * (-1) ^ (h + 1)) * hI -
    ((-1 : ℂ) ^ ((P + Q) * ∑ j, (μ j : ℕ)) * (-1) ^ g) * hh

/-- The invariants of genus zero are glued. -/
theorem isGlued_zero (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) : IsGlued P hQ 0 :=
  isGlued (hasHodgeNumbers_one.mono zero_le_one) hP hQ hPQ

end GromovWitten.TorusKnotBrane
