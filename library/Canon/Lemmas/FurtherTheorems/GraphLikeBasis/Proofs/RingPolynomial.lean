/-
The polynomial of the rings round a loop and the straight strands of its band.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.CombConcat
import Canon.Gauge.AsymptoticExpansion.Proofs.Semiclassical.StateSpace.Sigma.PetalTurns

/-!
# Rings round a loop

Let `p = 2 m + 1` be a prime, `A` a primitive `2 p`-th root of unity, `h = 1 - A²` and `O` a
subring with `A`.  The product of the `z - λ (2 k)`, `1 ≤ k ≤ e`, where `λ` are the loop values,
divided by `h ^ e` is a combination over `O` of the powers of `v = h⁻¹ (z + 2)`, and its value at
`δ = -A² - A⁻²` is a unit times `h ^ e`.  The straight strands have a unit as coefficient in the
band between two petals of colour `e`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_ringPolynomial`
* `FurtherTheorems.GraphLikeBasis.exists_unit_eq_repr_petalBand_id`
-/

noncomputable section

open CategoryTheory Polynomial Canon
open Canon.PlanarMatching (petalSize)
open Canon.Skein.Encircling (loopEigen rootPoly)

namespace FurtherTheorems.GraphLikeBasis

/-- Straight strands side by side are straight strands. -/
theorem id_tensor_id (n m : ℕ) :
    (PlanarMatching.id n).tensor (PlanarMatching.id m) = PlanarMatching.id (n + m) := by
  have h : ((PlanarMatching.id n).tensor (PlanarMatching.id m)).partner =
      (PlanarMatching.id (n + m)).partner := by
    funext x
    obtain ⟨y, rfl⟩ := (PlanarMatching.tensorEquiv n n m m).surjective x
    change PlanarMatching.tensorEquiv n n m m (Sum.map Sum.swap Sum.swap
      ((PlanarMatching.tensorEquiv n n m m).symm _)) = Sum.swap _
    rw [Equiv.symm_apply_apply]
    rcases y with (i | i) | (i | i) <;> rfl
  cases hD : (PlanarMatching.id n).tensor (PlanarMatching.id m)
  rw [hD] at h
  subst h
  rfl

variable {m : ℕ} {A : ℂˣ} [hp : Fact (2 * m + 1).Prime] {O : Subring ℂ} {δ : ℂ}
  (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) (hAO : (A : ℂ) ∈ O)
  (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) {e : ℕ} (he : e < m)
include hA hAO hδ he

/-- **The polynomial of the rings.** For a colour `e` below `m` there is a polynomial that is
divisible by the root polynomial of `2 e`, is a combination over the subring of powers of `v`, and
has a unit times `h ^ e` as value at the loop value. -/
theorem exists_ringPolynomial :
    ∃ q : ℂ[X], rootPoly A (e + e) ∣ q ∧
      q ∈ Submodule.span O (Set.range fun j : ℕ => BHMVPlanar.vColour A ^ j) ∧
      ∃ u : Oˣ, q.eval δ = (1 - (A : ℂ) ^ 2) ^ e * ((u : O) : ℂ) := by
  have hne : 1 - (A : ℂ) ^ 2 ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by omega) rfl).ne_one hp.out.one_lt).symm
  choose x hx hxu using BHMVPlanar.exists_eq_one_sub_mul_sub_inv hA hAO
  have hinv (k : ℕ) : (A : ℂ) ^ k * ((A⁻¹ : ℂˣ) : ℂ) ^ k = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  have hspan : Submodule.span O (Set.range fun j : ℕ => BHMVPlanar.vColour A ^ j) =
      Subalgebra.toSubmodule (Algebra.adjoin O {BHMVPlanar.vColour A}) := by
    rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submonoid.coe_powers]
  simp_rw [hspan, Subalgebra.mem_toSubmodule]
  induction e with
  | zero => exact ⟨1, dvd_refl _, one_mem _, 1, by simp⟩
  | succ e ih =>
    obtain ⟨q, hdvd, hmem, u, hu⟩ := ih (by omega)
    refine ⟨C (1 - (A : ℂ) ^ 2)⁻¹ * (X - C (loopEigen A (e + e + 2))) * q, ?_, ?_, ?_⟩
    · rw [show e + 1 + (e + 1) = e + e + 2 by omega, rootPoly]
      exact mul_dvd_mul (dvd_mul_left _ _) hdvd
    · refine mul_mem ?_ hmem
      set c : O := -(⟨1 - (A : ℂ) ^ 2, O.sub_mem O.one_mem (O.pow_mem hAO 2)⟩ *
        x (e + e + 2 + 1) * x (e + e + 2 + 1)) with hc
      have h : loopEigen A (e + e + 2) + 2 = (1 - (A : ℂ) ^ 2) * (c : ℂ) := by
        have h1 := hx (e + e + 2 + 1)
        rw [loopEigen, hc]
        push_cast [-Units.val_inv_eq_inv_val]
        linear_combination (-((A : ℂ) ^ (e + e + 2 + 1) - ((A⁻¹ : ℂˣ) : ℂ) ^ (e + e + 2 + 1) +
          (1 - (A : ℂ) ^ 2) * (x (e + e + 2 + 1) : ℂ))) * h1 + (-2 : ℂ) * hinv (e + e + 2 + 1)
      have h' : C (1 - (A : ℂ) ^ 2)⁻¹ * (X - C (loopEigen A (e + e + 2))) =
          BHMVPlanar.vColour A - algebraMap O ℂ[X] c := by
        rw [BHMVPlanar.vColour, show (X : ℂ[X]) - C (loopEigen A (e + e + 2)) =
          X + C 2 - C (loopEigen A (e + e + 2) + 2) by rw [map_add]; ring, mul_sub, ← map_mul, h,
          inv_mul_cancel_left₀ hne]
        rfl
      rw [h']
      exact sub_mem (Algebra.self_mem_adjoin_singleton _ _) (algebraMap_mem _ c)
    · have h1 : IsUnit (x (e + e + 2)) := hxu _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have h2 : IsUnit (x (e + e + 4)) := hxu _ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      refine ⟨h1.unit * h2.unit * u, ?_⟩
      have hv : (X - C (loopEigen A (e + e + 2))).eval δ =
          (1 - (A : ℂ) ^ 2) ^ 2 * (x (e + e + 2) * x (e + e + 4)) := by
        rw [eval_sub, eval_X, eval_C, loopEigen, hδ,
          show (1 - (A : ℂ) ^ 2) ^ 2 * ((x (e + e + 2) : ℂ) * x (e + e + 4)) =
            ((1 - (A : ℂ) ^ 2) * x (e + e + 2)) * ((1 - (A : ℂ) ^ 2) * x (e + e + 4)) by ring,
          ← hx, ← hx]
        linear_combination ((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * hinv (e + e + 2)
      rw [eval_mul, eval_mul, eval_C, hv, hu]
      push_cast [IsUnit.unit_spec]
      field_simp
      ring

/-- The inverse closed trace of the idempotent of a colour below `m` is a unit. -/
theorem exists_unit_eq_closureTrace_inv :
    ∃ u : Oˣ, (TL.closureTrace (TL.jonesWenzl δ e).asHom)⁻¹ = ((u : O) : ℂ) := by
  replace hδ : δ = -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := hδ.trans (neg_add' _ _).symm
  have hm : 1 ≤ m := by omega
  have hne : 1 - (A : ℂ) ^ 2 ≠ 0 :=
    sub_ne_zero.2 ((hA.pow (by omega) rfl).ne_one hp.out.one_lt).symm
  obtain ⟨hδq, hq, -, -⟩ := BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero hm hA hδ
  have hδ0 : δ ≠ 0 := hδq ▸ neg_ne_zero.2 (hq 2 two_pos (by omega))
  have hO (d : ℕ) (hd : d < 2 * m + 1) := BHMVPlanar.qInt_mem_of_mem hm hA hAO hd
  -- one loop of this colour on a stick of colour zero
  let x : BHMVPlanar.LollipopPath (2 * m - 1) m 1 := ⟨(fun _ => ⟨e, he⟩, 0, 0), fun _ => by
    simp [TL.truncatedCG]; omega, by simp [TL.colourPaths, TL.truncatedCG]⟩
  obtain ⟨u, hu⟩ := BHMVPlanar.exists_unit_eq_combWeight x hm hA hδ hδ0 hO hAO
  obtain ⟨v, hv⟩ := BHMVPlanar.exists_unit_eq_eval_probePoly hA hAO
  obtain ⟨-, hn0, hn, hn'⟩ := BHMVPlanar.combNorm_spec x hm hA hδ hδ0 hO
  set n : Oˣ := ⟨⟨_, hn⟩, ⟨_, hn'⟩, Subtype.ext (mul_inv_cancel₀ hn0),
    Subtype.ext (inv_mul_cancel₀ hn0)⟩
  have hvn : (((v * n : Oˣ) : O) : ℂ) * (((u * (v * n)⁻¹ : Oˣ) : O) : ℂ) = ((u : O) : ℂ) := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one]
  refine ⟨u * (v * n)⁻¹, mul_left_cancel₀ (pow_ne_zero (m - 1) hne)
    (mul_left_cancel₀ (a := (((v * n : Oˣ) : O) : ℂ)) ?_ ?_)⟩
  · exact fun h => (v * n).ne_zero (Subtype.ext h)
  · rw [BHMVPlanar.combWeight, congrArg (fun d => (BHMVPlanar.probePoly A m).eval d) hδ, hv,
      pow_one, Fin.prod_univ_one, one_mul] at hu
    rw [mul_left_comm _ _ (((u * (v * n)⁻¹ : Oˣ) : O) : ℂ), hvn, ← hu, Units.val_mul,
      Subring.coe_mul]
    change _ = (1 - (A : ℂ) ^ 2) ^ (m - 1) * _ *
      ((TL.closureTrace (TL.jonesWenzl δ e).asHom)⁻¹ * ((n : O) : ℂ))
    ring

/-- **The straight strands in the band** between two petals of a colour below `m` have a unit as
coefficient. -/
theorem exists_unit_eq_repr_petalBand_id :
    ∃ u : Oˣ, (TL.basis δ _ _).repr (TL.petalBand δ ![e] ![e])
      (PlanarMatching.id (petalSize ![e])) = ((u : O) : ℂ) := by
  obtain ⟨u, hu'⟩ := exists_unit_eq_closureTrace_inv hA hAO hδ he
  have hzero := exists_unit_eq_closureTrace_inv (e := 0) hA hAO hδ (by omega)
  replace hδ : δ = -((A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2) := hδ.trans (neg_add' _ _).symm
  have hm : 1 ≤ m := by omega
  obtain ⟨hδq, hq, hu, hG⟩ := BHMVPlanar.qInt_chebyshevS_gramMatrix_ne_zero hm hA hδ
  have hδ0 : δ ≠ 0 := hδq ▸ neg_ne_zero.2 (hq 2 two_pos (by omega))
  have ha (j : Fin 1) : ![e] j ≤ 2 * m - 1 := by fin_cases j; simp; omega
  -- the idempotent of the petal does not vanish, as a loop without stick has a nonzero value
  have hP : TL.petalIdem δ ![e] ≠ 0 := fun h => by
    obtain ⟨F, -, G, -, hF, hG, -⟩ := BHMVPlanar.exists_lollipopFork (R := ⊤) hm hA hδ trivial
      trivial (fun _ _ => trivial) hδ0 he (c := 0) ⟨Even.zero, by omega⟩
    obtain ⟨s, hs, -, -, h'⟩ := BHMVPlanar.exists_lollipop_comp_petalBand_comp_self (R := ⊤) hm hA
      hδ trivial trivial (fun _ _ => trivial) hδ0 he (c := 0) ⟨Even.zero, by omega⟩ hF hG
    rw [h] at h'
    simp only [Limits.zero_comp, Limits.comp_zero] at h'
    obtain ⟨u, hu⟩ := hzero
    rw [(smul_eq_zero.1 h'.symm).resolve_left hs, map_zero, inv_zero] at hu
    exact u.ne_zero (Subtype.ext hu.symm)
  have hid : PlanarMatching.petalMatching (a := ![e]) (b := ![e])
      (fun j => (PlanarMatching.id (![e] j), PlanarMatching.id (![e] j))) =
        PlanarMatching.id (petalSize ![e]) :=
    (congrArg (fun D => D.tensor (PlanarMatching.id e)) (id_tensor_id 0 e)).trans
      (id_tensor_id (0 + e) e)
  have hone : TL.diagram δ (PlanarMatching.id (petalSize ![e])) = 𝟙 _ := rfl
  have hne (X : ∀ j, PlanarMatching (![e] j) (![e] j) × PlanarMatching (![e] j) (![e] j))
      (hX : X ≠ fun j => (PlanarMatching.id (![e] j), PlanarMatching.id (![e] j))) :
      TL.petalIdem δ ![e] ≫ TL.diagram δ (PlanarMatching.petalMatching X) = 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hX
    exact ConjectureProofs.Semiclassical.petalIdem_comp_diagram_eq_zero hu ha X
      ⟨j, not_and_or.1 fun h => hj (Prod.ext h.1 h.2)⟩
  have hc := ConjectureProofs.Semiclassical.petalIdem_comp_petalBand_self hu ha hG
  rw [Fin.prod_univ_one, TL.petalBand, Preadditive.comp_sum, Finset.sum_eq_single
    (fun j => (PlanarMatching.id (![e] j), PlanarMatching.id (![e] j)))
    (fun X _ hX => by rw [Linear.comp_smul, hne X hX, smul_zero])
    (fun h => absurd (Finset.mem_univ _) h), Linear.comp_smul, hid, hone, Category.comp_id] at hc
  have hrepr (D : PlanarMatching (petalSize ![e]) (petalSize ![e])) :
      (TL.basis δ _ _).repr (TL.diagram δ D) = Finsupp.single D 1 := (TL.basis δ _ _).repr_self D
  refine ⟨u, ?_⟩
  rw [TL.petalBand, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single
    (fun j => (PlanarMatching.id (![e] j), PlanarMatching.id (![e] j))) (fun X _ hX => ?_)
    (fun h => absurd (Finset.mem_univ _) h), map_smul, hid]
  · rw [hrepr, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, ← hu']
    exact smul_left_injective ℂ hP hc
  · rw [map_smul, hrepr, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
    intro h
    have := hne X hX
    rw [← h, hone, Category.comp_id] at this
    exact hP this

end FurtherTheorems.GraphLikeBasis

end
