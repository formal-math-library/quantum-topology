/-
The values of the closed idempotents at `v = s ^ (-N)`.
-/
import Canon.ColoredJones.RossoJones
import Canon.Lemmas.Hecke.Seminormal.MarkovFamily
import Canon.Lemmas.Homfly.SkeinHeckeValue
import Canon.Lemmas.Homfly.TorusSatelliteValue
import Canon.Lemmas.QuantumInvariant.TorusKnot.TypeAFormula
import Canon.Lemmas.QuantumInvariant.TorusKnot.Values
import Canon.Lemmas.RootSystem.TypeAAdams
import Canon.Lemmas.Tilting.LowRank.CartanData
import Canon.RootSystem.SlPartition

/-!
# The closed idempotents at `v = s ^ (-N)`

At `v = s ^ (-N)` the value in the plane of the normalised element of Aiston and Morton of `ν` is
the Schur function of `ν` in `s ^ (1 - N), …, s ^ (N - 1)`, which for `s = u ^ (m N)` is the
quantum dimension of the module of `sl_N`, and the framing twist is the ribbon twist times a power
of the parameter.

## Main results

* `Homfly.TorusPlethysm.skeinTrace_normalised_eq_jtDet`.
* `Homfly.TorusPlethysm.jtDet_eq_slQuantumDimension`.
* `Homfly.TorusPlethysm.zpow_twist_eq_twistScalar`.
-/

noncomputable section

namespace Homfly.TorusPlethysm

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram JacobiTrudi QuantumGroup

/-- A map that fixes the generators takes matrix units to matrix units. -/
theorem map_matUnit_of_map_T {R : Type*} [CommRing R] {t t' : Rˣ} (e : t = t') {n : ℕ}
    (G : HeckeAlgebraB R ((t : R) - 1) t n →ₐ[R] HeckeAlgebraB R ((t' : R) - 1) t' n)
    (hG : ∀ i, G (T _ _ i) = T _ _ i) (ht : Admissible t) (ht' : Admissible t') (U : Std n) :
    G (matUnit ht U U) = matUnit ht' U U := by
  subst e
  rw [show G = AlgHom.id R _ from HeckeAlgebraB.algHom_ext _ _ hG]
  rfl

/-- A map out of the skein algebra, read with an equal parameter. -/
theorem exists_algHom_skeinClass {K : Type*} [Field K] {y y' z : K} (hy : y = y') {n : ℕ}
    {A : Type*} [Ring A] [Algebra K A] (J₀ : SkeinAlgebra K y z n →ₐ[K] A) :
    ∃ J : SkeinAlgebra K y' z n →ₐ[K] A,
      ∀ a, J (braidSkeinClass y' z n a) = J₀ (braidSkeinClass y z n a) := by
  subst hy
  exact ⟨J₀, fun _ => rfl⟩

/-- **The value of the closed idempotent at `v = s ^ (-N)`.** -/
theorem skeinTrace_normalised_eq_jtDet {K : Type} [Field K] [CharZero K] (x v s : Kˣ)
    (hs : Transcendental ℤ (s : K)) {N : ℕ} (hN : 0 < N) (hv : v = s ^ (-(N : ℤ)))
    (ν : YoungDiagram) {α : K}
    (hα : braidSkeinClass (x : K)⁻¹ ((s : K) - (s : K)⁻¹) ν.cells.card (aistonMortonSum x s ν) *
        braidSkeinClass (x : K)⁻¹ ((s : K) - (s : K)⁻¹) ν.cells.card (aistonMortonSum x s ν) =
      α • braidSkeinClass (x : K)⁻¹ ((s : K) - (s : K)⁻¹) ν.cells.card (aistonMortonSum x s ν)) :
    α⁻¹ • skeinTrace x v s ν.cells.card
        (braidSkeinClass (x : K)⁻¹ ((s : K) - (s : K)⁻¹) ν.cells.card (aistonMortonSum x s ν)) =
      jtDet (completeHom fun a : Fin N => ((s ^ (2 * (a : ℤ) + 1 - N) : Kˣ) : K))
        (ν.rowSeq (ν.colLen 0)) := by
  set n := ν.cells.card with hn
  have hx : (x : K)⁻¹ = ((x⁻¹ : Kˣ) : K) := (Units.val_inv_eq_inv_val x).symm
  have hz : ((s : K) - (s : K)⁻¹) = (s : K) - ((s⁻¹ : Kˣ) : K) := by
    rw [Units.val_inv_eq_inv_val]
  have hz0 : (s : K) - (s : K)⁻¹ ≠ 0 := by
    intro h
    refine hs ⟨Polynomial.X ^ 2 - 1, Polynomial.X_pow_sub_C_ne_zero two_pos 1, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, pow_two]
    calc (s : K) * s - 1 = (s : K) * ((s : K) - (s : K)⁻¹) := by
          rw [mul_sub, mul_inv_cancel₀ (Units.ne_zero s)]
      _ = 0 := by rw [h, mul_zero]
  have hord : ¬ IsOfFinOrder s := fun h => by
    obtain ⟨j, hj, hsj⟩ := h.exists_pow_eq_one
    refine hs ⟨Polynomial.X ^ j - 1, Polynomial.X_pow_sub_C_ne_zero hj 1, ?_⟩
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, ← Units.val_pow_eq_pow_val, hsj,
      Units.val_one, sub_self]
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  have hts : Admissible (s ^ 2) := pow_two s ▸ ht
  obtain ⟨P, q, hP, hq, hφq⟩ := exists_normalised_heckeElt (x := x) (C := K) (K := K) s
    (z := (s : K) - (s : K)⁻¹) hz hs ht ν (rfl : ν.cells.card = ν.cells.card) (α := α) (by
      rw [aistonMortonAt_self, ← hx]; exact hα)
  obtain ⟨J, hJ⟩ := exists_algHom_skeinClass hx (skeinToHecke x s n)
  let G : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n →ₐ[K] SqHecke s n :=
    J.comp (heckeToSkein x s hz n).toAlgHom
  have hG : ∀ i, G (T _ _ i) = T _ _ i := fun i => by
    have hJσ := hJ (MonoidAlgebra.single (Braid.BraidGroup.σ i) 1)
    rw [braidSkeinClass_single, braidSkeinClass_single, one_smul, one_smul] at hJσ
    show J (heckeToSkein x s hz n (T _ _ i)) = _
    rw [heckeToSkein_T, map_smul, hJσ, skeinToHecke_ofBraid, skeinBraidHom_σ, smul_smul,
      ← Units.val_mul, mul_mul_mul_comm, inv_mul_cancel, one_mul, mul_inv_cancel, Units.val_one,
      one_smul]
  have hGq : skeinTrace x v s n (α⁻¹ • braidSkeinClass (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n
      (aistonMortonSum x s ν)) = markovFamily (s ^ 2) (circleValue v s) (heckeParam v s) n (G q) := by
    rw [skeinTrace_apply, markovFamily_apply]
    congr 2
    show _ = J (heckeToSkein x s hz n q)
    rw [hq, map_smul, map_smul, aistonMortonAt_self, hJ]
  let φ : HeckeAlgebraB K (((s * s : Kˣ) : K) - 1) ((s * s : Kˣ) : K) n →ₗ[K] K :=
    (markovFamily (s ^ 2) (circleValue v s) (heckeParam v s) n).comp G.toLinearMap
  have hfam := isTraceFamily_markovFamily (t := s ^ 2) (circleValue v s) (heckeParam v s)
  have hφ : ∀ a b, φ (a * b) = φ (b * a) := fun a b => by
    show markovFamily _ _ _ n (G (a * b)) = markovFamily _ _ _ n (G (b * a))
    rw [map_mul G, map_mul G]
    exact hfam.map_mul_comm n _ _
  have h1 : (v : K)⁻¹ = ((s ^ (N : ℤ) : Kˣ) : K) := by
    rw [hv, ← Units.val_inv_eq_inv_val, ← zpow_neg, neg_neg]
  have hv2 : 1 - (v : K) ^ 2 ≠ 0 := fun h => by
    refine hs ⟨Polynomial.X ^ (2 * N) - 1, Polynomial.X_pow_sub_C_ne_zero (by omega) 1, ?_⟩
    have h2 : (v : K) * v = 1 := by linear_combination -h
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, two_mul, pow_add]
    have h3 : (v : K) = ((s : K) ^ N)⁻¹ := by rw [hv]; simp
    rw [h3, ← mul_inv, inv_eq_one] at h2
    rw [h2, sub_self]
  rw [← map_smul, hGq, show markovFamily _ _ _ n (G q) = φ q from rfl, hφq φ hφ]
  show markovFamily _ _ _ n (G (matUnit ht P P)) = _
  rw [map_matUnit_of_map_T (pow_two s).symm G hG ht hts,
    markovFamily_matUnit s hord hts N _ _ ?_ ?_ P, hP]
  · rw [circleValue, ← hz, div_mul_cancel₀ _ hz0, h1, hv]
  · have hne : (v : K)⁻¹ - v = (1 - (v : K) ^ 2) * (v : K)⁻¹ := by
      field_simp
    rw [circleValue, heckeParam, hne, zpow_add, zpow_one, Units.val_mul, ← h1]
    field_simp
    rw [div_self]
    intro h
    apply hz0
    field_simp
    linear_combination h

/-- The weight of a diagram for `sl_(n + 1)`. -/
theorem slWeight_eq_typeAWeight (μ : YoungDiagram) (n : ℕ) :
    μ.slWeight (n + 1) = CartanDatum.typeAWeight n fun i => (μ.rowLen i : ℤ) := by
  funext i
  simp [YoungDiagram.slWeight, CartanDatum.typeAWeight_apply]

/-- **The quantum dimension of `sl_N`.** -/
theorem jtDet_eq_slQuantumDimension {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (μ : YoungDiagram) :
    jtDet (completeHom fun a : Fin N =>
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ (m * N)) ^ (2 * (a : ℤ) + 1 - N) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ)) (μ.rowSeq (μ.colLen 0)) =
      RatFunc.eval (algebraMap ℚ (RatFunc ℚ)) (RatFunc.X ^ (m * N))
        (slQuantumDimension N μ) := by
  set X : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hX : ¬ IsOfFinOrder (X ^ m) := fun h =>
    QuantumInvariant.not_isOfFinOrder_ratFuncX (h.of_pow hm.ne')
  have hpow : (X ^ m) ^ ((n : ℤ) + 1) = X ^ (m * (n + 1)) := by
    rw [← Nat.cast_succ, zpow_natCast, ← pow_mul]
  rw [slQuantumDimension]
  split_ifs with h hn
  · obtain rfl : n = 0 := by omega
    rw [RatFunc.eval_one]
    refine Eq.trans (jtDet_eq_of_le _ (completeHom_zero _) h (fun i : Fin 1 => μ.rowLen i)
      fun i hi => rowLen_eq_zero_of_colLen_le μ hi).symm ?_
    have e1 := weylQuantumDim_typeAWeight (n := 0) hX (a := fun i : Fin 1 => μ.rowLen i)
      (CartanDatum.antitone_rowLen μ)
    have e2 := weylQuantumDim_typeAWeight (n := 0) hX (a := fun _ : Fin 1 => 0)
      (fun i j _ => le_rfl)
    rw [hpow] at e1 e2
    rw [jtDet_zero_seq _ (completeHom_zero _)] at e2
    rw [← e1, ← e2, Subsingleton.elim (CartanDatum.typeAWeight 0 _)
      (CartanDatum.typeAWeight 0 fun i : Fin 1 => ((0 : ℕ) : ℤ))]
  · have hn0 : 0 < n := by omega
    have : NeZero n := ⟨hn0.ne'⟩
    have e1 := weylQuantumDim_typeAWeight (n := n) hX (a := fun i : Fin (n + 1) => μ.rowLen i)
      (CartanDatum.antitone_rowLen μ)
    rw [hpow] at e1
    have hdom := QuantumInvariant.isDominant_typeAWeight_rowLen (r := n) μ
    refine Eq.trans (jtDet_eq_of_le _ (completeHom_zero _) h
      (fun i : Fin (n + 1) => μ.rowLen i) fun i hi => rowLen_eq_zero_of_colLen_le μ hi).symm ?_
    rw [← e1, QuantumInvariant.weylQuantumDim_pow_eq_eval (CartanDatum.typeA n)
      (CartanDatum.isSimple_typeA hn0) m hm _ hdom, CartanDatum.index_typeA,
      slWeight_eq_typeAWeight]
    congr 1
  · rw [RatFunc.eval_zero]
    refine jtDet_completeHom_eq_zero _ _ (fun i => ?_) (not_le.1 h)
    exact YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 i.isLt)

/-- **The framing twist is the ribbon twist.** -/
theorem zpow_twist_eq_twistScalar (m : ℕ) {N : ℕ} (hN : 0 < N) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) {K : Type*} [Field K] (u : Kˣ) :
    (u ^ (-((m : ℤ) * N ^ 2))) ^ (-(μ.cells.card : ℤ)) *
        ((u ^ N) ^ m) ^ (2 * HeckeAlgebraB.ContentRep.contentSum μ) =
      (slDatum N).twistScalar (u ^ m) (μ.slWeight N) * u ^ ((m : ℤ) * μ.cells.card ^ 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := zpow_contentSum_typeAWeight (n := n) (u ^ m) fun i : Fin (n + 1) => (μ.rowLen i : ℤ)
  have hsize : (μ.cells.card : ℤ) = ∑ i : Fin (n + 1), (μ.rowLen i : ℤ) := by
    rw [show μ.cells.card = μ.card from rfl, ← YoungDiagram.sum_rowLen hμ, Nat.cast_sum,
      Fin.sum_univ_eq_sum_range fun i => (μ.rowLen i : ℤ)]
  rw [← hsize, ← YoungDiagram.two_mul_contentSum μ hμ] at h
  rw [CartanDatum.twistScalar, slWeight_eq_typeAWeight]
  refine Eq.trans ?_ (h.trans ?_)
  · simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  · rw [← zpow_natCast u m, ← zpow_mul u (m : ℤ) ((μ.cells.card : ℤ) ^ 2)]
    rfl

end Homfly.TorusPlethysm
