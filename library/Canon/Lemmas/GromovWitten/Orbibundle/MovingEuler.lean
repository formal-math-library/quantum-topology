/-
Euler classes of orbibundles on which the multiplicative group fixes only the zero vectors.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ActionProduct
import Canon.Lemmas.GromovWitten.Orbibundle.BranchEuler
import Canon.Lemmas.GromovWitten.Orbibundle.CircleCoordinates
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Even

/-!
# Euler classes of moving orbibundles

Let the multiplicative group act by linear maps on the fibres of an orbibundle over a compact space,
and let the unit circle fix only the zero vectors.  Then the equivariant Euler class divides a power
of the parameter.  So it is no divisor of zero.

## Main results

* `GromovWitten.Orbibundle.LinearAction.exists_pow_eq_of_mul_euler`: it divides a power.
* `GromovWitten.Orbibundle.LinearAction.eq_of_mul_euler`: it can be cancelled.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {B : Type} [TopologicalSpace B]

/-- The polynomial of a multiple by a number. -/
theorem toPolynomial_smul (t : ℂ) (y : ComplexCohomology (HomotopyQuotient Unit (Still B))) :
    toPolynomial B (t • y) = t • toPolynomial B y := by
  obtain ⟨f, rfl⟩ : ∃ f, ofPolynomial B f = y := ⟨_, ofPolynomial_toPolynomial y⟩
  have h : ofPolynomial B (C (t • 1) * f) = t • ofPolynomial B f := by
    rw [map_mul, ofPolynomial_C, map_smul, map_one, smul_one_mul]
  rw [← h, toPolynomial_ofPolynomial, toPolynomial_ofPolynomial, ← smul_C, smul_mul_assoc, C_1,
    one_mul]

namespace Orbibundle.LinearAction

variable {D v N : ℕ} {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}
  {E : Orbibundle chart w} (ρ : LinearAction E)

/-- The norm of a sequence, as a scalar. -/
def seqNorm : C(NonzeroSeq, ℂˣ) :=
  ⟨fun e => Units.mk0 (‖e.1‖ : ℂ) (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 e.2)),
    Units.isEmbedding_val₀.continuous_iff.2
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))⟩

/-- Scalars change the norm by their absolute value. -/
theorem norm_mul_inv_seqNorm_smul (t : ℂˣ) (e : NonzeroSeq) :
    ‖((t * seqNorm e * (seqNorm (t • e))⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  have h : (seqNorm (t • e) : ℂ) = ‖(t : ℂ)‖ * ‖e.1‖ := by
    change ((‖(t : ℂ) • e.1‖ : ℝ) : ℂ) = _
    rw [norm_smul, Complex.ofReal_mul]
  have h1 : (seqNorm e : ℂ) = ‖e.1‖ := rfl
  have h2 := norm_ne_zero_iff.2 e.2
  have h3 := norm_ne_zero_iff.2 t.ne_zero
  rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, h, h1, norm_mul, norm_mul, norm_inv,
    norm_mul, Complex.norm_real, norm_norm, Complex.norm_real, norm_norm, mul_inv_cancel₀]
  exact mul_ne_zero h3 h2

variable {k : Fin N → ℕ} (hk : ∀ i, 0 < k i) (H : C(E.Total, Fin N → ℂ))
  (hH : ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 → ∀ x, H (ρ.act z x) = weightScale k z (H x))

/-- A map for which the unit circle acts on the coordinates with weights, on the homotopy
quotients. -/
def circleMap : C(HomotopyQuotient Unit ρ.Space,
    HomotopyQuotient Unit (pointBundle k hk).scaleAction.Space) :=
  CharacterFrame.orbitSpaceLift (.id _)
    (⟨fun x => (weightScale k (seqNorm (x.2 ())) (H (ρ.act (seqNorm (x.2 ()))⁻¹ x.1)), x.2), by
      have h : Continuous fun x : ρ.Space × (Unit → NonzeroSeq) => seqNorm (x.2 ()) := by fun_prop
      have h1 : Continuous fun x : ρ.Space × (Unit → NonzeroSeq) =>
          H (ρ.act (seqNorm (x.2 ()))⁻¹ x.1) :=
        H.continuous.comp (ρ.continuous_act.comp (h.inv.prodMk continuous_fst))
      exact (continuous_pi fun i => ((Units.continuous_val.comp h).pow (k i)).mul
        ((continuous_apply i).comp h1)).prodMk continuous_snd⟩ : C(ρ.Space × (Unit → NonzeroSeq),
        (pointBundle k hk).scaleAction.Space × (Unit → NonzeroSeq)))
    fun t x => by
      have h : ∀ (r s u : ℂˣ) (y : E.Total), ρ.act r⁻¹ (ρ.act s y) =
          ρ.act (s * u * r⁻¹) (ρ.act u⁻¹ y) := fun r s u y => by
        rw [← ρ.mul_act, ← ρ.mul_act, mul_right_comm, mul_inv_cancel_right, mul_comm]
      have h1 : ∀ (r s u : ℂˣ) (y : Fin N → ℂ), weightScale k r
          (weightScale k (s * u * r⁻¹ : ℂˣ) y) = weightScale k s (weightScale k u y) :=
        fun r s u y => funext fun i => by
          simp only [weightScale]
          rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, ← Units.val_mul, ← Units.val_mul,
            mul_comm r, inv_mul_cancel_right]
      exact Prod.ext (((congrArg (fun y => weightScale k (seqNorm (t.1 () • x.2 ())) (H y))
        (h _ _ (seqNorm (x.2 ())) x.1)).trans (congrArg (weightScale k _)
          (hH _ (norm_mul_inv_seqNorm_smul _ _) _))).trans (h1 _ _ _ _)) rfl

include hk hH in
/-- The zero vectors go to zero. -/
theorem map_zero_eq_zero (b : B) : H (E.zero b) = 0 := funext fun i => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (hk i)
  have hz1 : ‖z‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg z) (hk i).ne').1 ?_
    rw [← norm_pow, hz, norm_neg, norm_one]
  have h := congrFun (hH (Units.mk0 z (norm_ne_zero_iff.1 (by rw [hz1]; exact one_ne_zero))) hz1
    (E.zero b)) i
  rw [ρ.act_zero, weightScale, Units.val_mk0, hz, neg_one_mul] at h
  exact self_eq_neg.1 h

variable {H} (h0 : ∀ x, H x = 0 → x ∈ range E.zero)

include h0 in
/-- Vectors which are not zero go to vectors which are not zero. -/
theorem mapsTo_circleMap : MapsTo (ρ.circleMap hk H hH) (range ρ.borelZero)ᶜ
    (range (pointBundle k hk).scaleAction.borelZero)ᶜ := fun z hz h => by
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  obtain ⟨_, h1⟩ := ((pointBundle k hk).scaleAction.toHomotopyQuotient_mem_range _).1 h
  refine hz ((ρ.toHomotopyQuotient_mem_range p).2 ?_)
  obtain ⟨b, hb⟩ := h0 (ρ.act (seqNorm (p.2 ()))⁻¹ p.1) (funext fun i => by
    have h2 : (0 : ℂ) = (seqNorm (p.2 ()) : ℂ) ^ k i * _ := congrFun h1 i
    exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (Units.ne_zero _)))
  have h2 : ∀ (t : ℂˣ) (x : E.Total), ρ.act t (ρ.act t⁻¹ x) = x := fun t x => by
    rw [← ρ.mul_act, mul_inv_cancel, ρ.one_act]
  exact ⟨b, ((ρ.act_zero (seqNorm (p.2 ())) b).symm.trans (congrArg (ρ.act _) hb)).trans (h2 _ _)⟩

variable [CompactSpace B] [Nonempty B]

include hk hH h0 in
/-- **The Euler class divides a power of the parameter** if there is a map on the coordinates of
which the unit circle acts with weights and which is zero on the zero vectors alone. -/
theorem exists_pow_eq_of_mul_euler_of_map (hv : v ≤ N) :
    ∃ (j : ℕ) (a : singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * j)), j + v = N ∧
      X ^ N = toPolynomial B (ComplexCohomology.of (2 * j) a) * ρ.euler := by
  let σ := (pointBundle k hk).scaleAction
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hv
  obtain ⟨c, hc⟩ := ρ.exists_cup (k := 2 * j) (n := 2 * N) (by omega)
    (map_mem_relativeCocycles (ρ.mapsTo_circleMap hk hH h0) σ.thomCochain_mem)
  let eE := singularCocycleMap ℂ ℂ (2 * v) ρ.borelZero ⟨ρ.thomCochain, ρ.thomCochain_mem.2⟩
  obtain ⟨u, hu, hu'⟩ := exists_of_mul_of_mk (n := 2 * N) (by omega) c eE
  have h2 : ∀ (t : ℂˣ) b, weightScale k t (H (ρ.act t⁻¹ (E.zero b))) = 0 := fun t b => by
    rw [ρ.act_zero, ρ.map_zero_eq_zero hk H hH]
    exact funext fun _ => mul_zero _
  have h3 : (ρ.circleMap hk H hH).comp ρ.borelZero = σ.borelZero.comp (stillMap (.const B ())) :=
    homotopyQuotient_ext fun p => congrArg (fun y => toHomotopyQuotient (ι := Unit) (P := σ.Space)
      (y, p.2)) (h2 (seqNorm (p.2 ())) p.1)
  have h1 := singularCochainMap_mem_singularCoboundaries ρ.borelZero hc
  rw [map_sub, singularCochainMap_cochainCupAux, singularCochainMap_comm (g' := .id _)
    (f' := .id _) (by exact ρ.borelProj_comp_borelZero), singularCochainMap_comm
      (by exact h3), singularCochainMap_id] at h1
  let eN := singularCocycleMap ℂ ℂ (2 * N) σ.borelZero ⟨σ.thomCochain, σ.thomCochain_mem.2⟩
  have h4 : ComplexCohomology.pullback (stillMap (.const B ()))
      (ComplexCohomology.of (2 * N) (Submodule.Quotient.mk eN)) =
        ComplexCohomology.of (2 * j) (Submodule.Quotient.mk c) *
          ComplexCohomology.of (2 * v) (Submodule.Quotient.mk eE) := by
    refine (pullback_of _ _ _).trans (Eq.trans (congrArg _ ((singularCohomologyB.map_mk ..).trans
      (singularCohomologyB.mk_eq_mk_iff.2 ?_))) hu'.symm)
    rw [hu]
    exact h1
  have h5 : σ.euler.map (ComplexCohomology.pullback (.const B ())).toRingHom =
      toPolynomial B (ComplexCohomology.of (2 * j) (Submodule.Quotient.mk c)) * ρ.euler :=
    (toPolynomial_pullback_stillMap _ _).symm.trans ((congrArg (fun x => toPolynomial B
      (ComplexCohomology.pullback _ x)) (ofPolynomial_toPolynomial _)).trans
        ((congrArg _ h4).trans (map_mul ..)))
  have h6 : (∏ i, (k i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (hk i).ne'
  refine ⟨j, (∏ i, (k i : ℂ))⁻¹ • Submodule.Quotient.mk c, hj.symm, Eq.trans ?_ (congrArg
    (toPolynomial B · * ρ.euler) (map_smul (ComplexCohomology.of (2 * j)) _ _).symm)⟩
  rw [toPolynomial_smul, smul_mul_assoc, ← h5, euler_scaleAction, eulerOfRank_pointBundle,
    Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, ← smul_mul_assoc, smul_C]
  simp [h6]

/-- The Euler class commutes with all polynomials. -/
theorem commute_euler (a : (ComplexCohomology B)[X]) : Commute a ρ.euler := by
  have h := ((isEvenClass_of_isPureDegree (even_two_mul v) (⟨_, rfl⟩ : IsPureDegree (2 * v)
    (ComplexCohomology.of (2 * v) (Submodule.Quotient.mk (singularCocycleMap ℂ ℂ (2 * v)
      ρ.borelZero ⟨ρ.thomCochain, ρ.thomCochain_mem.2⟩))))).commute (ofPolynomial B a)).map
        (toPolynomial B)
  rw [toPolynomial_ofPolynomial] at h
  exact h.symm

variable [T2Space B] (h : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero)

include h in
/-- **The Euler class divides a power of the parameter** if the unit circle fixes only the zero
vectors. -/
theorem exists_pow_eq_of_mul_euler :
    ∃ (j : ℕ) (a : singularCohomologyB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * j)),
      X ^ (j + v) = toPolynomial B (ComplexCohomology.of (2 * j) a) * ρ.euler := by
  obtain ⟨N, k, H, hv, hk, hH, h0⟩ := ρ.exists_circle_coordinates h
  obtain ⟨j, a, rfl, ha⟩ := ρ.exists_pow_eq_of_mul_euler_of_map hk hH h0 hv
  exact ⟨j, a, ha⟩

include h in
/-- **The Euler class is invertible after localisation** if the unit circle fixes only the zero
vectors. -/
theorem exists_pow_eq_mul_euler :
    ∃ (N : ℕ) (a : (ComplexCohomology B)[X]), X ^ N = a * ρ.euler :=
  (ρ.exists_pow_eq_of_mul_euler h).elim fun _ ⟨_, ha⟩ => ⟨_, _, ha⟩

include h in
/-- **The Euler class is no divisor of zero** if the unit circle fixes only the zero vectors. -/
theorem eq_of_mul_euler {a b : (ComplexCohomology B)[X]} (hab : a * ρ.euler = b * ρ.euler) :
    a = b := by
  obtain ⟨N, c, hc⟩ := ρ.exists_pow_eq_mul_euler h
  refine (isRegular_X_pow N).right ?_
  change a * X ^ N = b * X ^ N
  rw [hc, (ρ.commute_euler c).eq, ← mul_assoc, hab, mul_assoc]

end Orbibundle.LinearAction

end GromovWitten
