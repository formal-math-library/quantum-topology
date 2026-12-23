/-
Only finitely many translates of the limit set of a finitely generated subgroup are large.
-/
import Canon.Lemmas.Kleinian.SubgroupTranslates.Potential
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.ClusterPt

/-!
# Large translates of a finitely generated subgroup

Let `G` have a free orbit off the bounded invariant set `Λ`, and let `H ≤ G` be finitely generated.
The weights on the orbit that are invariant under `H` and whose potentials vanish at the fixed
points of `H` with multipliers off the unit circle form a space of bounded codimension, while a
differential of high weight with poles in three clusters separates the cosets of the translates
that accumulate at three separated points.  Hence there are finitely many such cosets, for any
discrete group with a nonempty domain of discontinuity: no finiteness theorem is used.

## Main results

* `Kleinian.SubgroupTranslates.IsFreeOrbit.exists_finset_large`: the finiteness.
-/

open Finset Polynomial Filter Topology
open Kleinian.Deformation
open scoped MatrixGroups

noncomputable section

namespace Kleinian.SubgroupTranslates

/-- The points of `Λ` fixed by some element of `H` with multiplier off the unit circle. -/
def hyperbolicPoints (H : Subgroup SL(2, ℂ)) (Λ : Set ℂ) : Set ℂ :=
  {a | a ∈ Λ ∧ ∃ h ∈ H, moebiusMap h a = a ∧ ‖denomAt h a‖ ≠ 1}

/-- `g` moves the fixed points of `H` to a set accumulating at three points `ε` apart. -/
def IsLarge (H : Subgroup SL(2, ℂ)) (Λ : Set ℂ) (ε : ℝ) (g : SL(2, ℂ)) : Prop :=
  ∃ x : Fin 3 → ℂ, (∀ k l, k ≠ l → ε ≤ ‖x k - x l‖) ∧
    ∀ k, AccPt (x k) (𝓟 (moebiusMap g '' hyperbolicPoints H Λ))

/-- The weight that is `c j` on the coset of `(e j)⁻¹`. -/
def cosetWeight {G : Subgroup SL(2, ℂ)} (H : Subgroup SL(2, ℂ)) {N : ℕ} (e : Fin N → G)
    (c : Fin N → ℂ) (g : G) : ℂ :=
  open Classical in ∑ j, if ((g * e j : G) : SL(2, ℂ)) ∈ H then c j else 0

namespace IsFreeOrbit

variable {G H : Subgroup SL(2, ℂ)} {Λ : Set ℂ} {v : ℂ} {K : ℝ} (hG : IsFreeOrbit G Λ v K)
include hG

/-- The potential of a bounded invariant weight vanishes at the hyperbolic points as soon as it
vanishes at the images of the nodes under generators. -/
theorem potential_eq_zero {q : ℕ} (hq : 3 ≤ q) {T : Finset SL(2, ℂ)}
    (hT : Subgroup.closure (T : Set SL(2, ℂ)) = H) (hHG : H ≤ G) {B : Finset ℂ} (hB : ↑B ⊆ Λ)
    (hcard : B.card = 2 * q - 1) {χ : G → ℂ} {C : ℝ} (hχ : ∀ g, ‖χ g‖ ≤ C)
    (hinv : ∀ h : G, (h : SL(2, ℂ)) ∈ H → ∀ g, χ (h * g) = χ g)
    (hzero : ∀ h ∈ T, ∀ b ∈ B, potential G v q χ B (moebiusMap h b) = 0) {a : ℂ}
    (ha : a ∈ hyperbolicPoints H Λ) : potential G v q χ B a = 0 := by
  set F := potential G v q χ B with hF
  have hgen : ∀ h ∈ T, ∀ x ∈ Λ,
      F (moebiusMap h x) * denomAt h x ^ (2 * q - 2) = F x := by
    intro h hh x hx
    have hhH : h ∈ H := hT ▸ Subgroup.subset_closure hh
    have hden : ∀ b ∈ B, denomAt h b ≠ 0 := fun b hb => hG.denomAt_mem h (hHG hhH) b (hB hb)
    have e := hG.potential_map (by omega : 1 ≤ q) hB hcard hx ⟨h, hHG hhH⟩ χ
    rw [show (fun g => χ ((⟨h, hHG hhH⟩ : G)⁻¹ * g)) = χ from
      funext fun g => hinv _ (inv_mem hhH) g] at e
    rw [hF, hG.potential_change hq hB (B' := B.image (moebiusMap h))
      (by simpa [Set.subset_def] using fun b hb => hG.mapsTo h (hHG hhH) b (hB hb))
      (by rw [card_image_of_injOn fun i hi j hj e =>
        moebiusMap_injOn h (hden i hi) (hden j hj) e])
      (card_pos.1 (by omega)) (hG.mapsTo h (hHG hhH) x hx) hχ, sum_eq_zero, add_zero]
    · exact e
    · intro b' hb'
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hb'
      exact mul_eq_zero_of_right _ (hzero h hh b hb)
  have hall : ∀ h ∈ H, ∀ x ∈ Λ, F (moebiusMap h x) * denomAt h x ^ (2 * q - 2) = F x := by
    intro h hh
    rw [← hT] at hh
    induction hh using Subgroup.closure_induction with
    | mem g hg => exact hgen g hg
    | one => intro x _; simp [moebiusMap_one]
    | mul g k hg hk ihg ihk =>
      intro x hx
      have hkG : k ∈ G := hHG (hT ▸ hk)
      have hd := hG.denomAt_mem k hkG x hx
      rw [moebiusMap_mul g k hd, denomAt_mul g k hd, mul_pow, ← mul_assoc,
        ihg _ (hG.mapsTo k hkG x hx), ihk x hx]
    | inv g hg ih =>
      intro x hx
      have hgG : g⁻¹ ∈ G := inv_mem (hHG (hT ▸ hg))
      have hd := hG.denomAt_mem _ hgG x hx
      have h1 : moebiusMap g (moebiusMap g⁻¹ x) = x := by
        rw [← moebiusMap_mul g g⁻¹ hd, mul_inv_cancel, (moebiusMap_one x).1]
      have h2 : denomAt g (moebiusMap g⁻¹ x) * denomAt g⁻¹ x = 1 := by
        rw [← denomAt_mul g g⁻¹ hd, mul_inv_cancel, (moebiusMap_one x).2]
      rw [← ih _ (hG.mapsTo _ hgG x hx), h1, mul_assoc, ← mul_pow, h2, one_pow, mul_one]
  obtain ⟨haΛ, h, hh, hfix, hne⟩ := ha
  have e := hall h hh a haΛ
  rw [hfix] at e
  by_contra h0
  have h1 : denomAt h a ^ (2 * q - 2) = 1 := mul_left_cancel₀ h0 (e.trans (mul_one _).symm)
  refine hne ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : 2 * q - 2 ≠ 0)).1 ?_)
  rw [← norm_pow, h1, norm_one]

/-- The factors of the three clusters: all but one are far from a given point. -/
theorem prod_inv_dist_le {ε : ℝ} (hε : 0 < ε) {m : ℕ} {x : Fin 3 → ℂ}
    (hsep : ∀ k l, k ≠ l → ε ≤ ‖x k - x l‖) {A : Fin 3 → Finset ℂ}
    (hA : ∀ k, ↑(A k) ⊆ Λ ∩ Metric.ball (x k) (ε / 8)) (hm : ∀ k, (A k).card = m)
    {g : SL(2, ℂ)} (hg : g ∈ G) :
    ∏ k, ∏ a ∈ A k, ‖moebiusMap g v - a‖⁻¹ ≤
      (K * ‖denomAt g v‖ ^ 2) ^ m * ((8 / ε) ^ m) ^ 2 := by
  set u := moebiusMap g v
  obtain ⟨k, hk⟩ : ∃ k, ∀ l, l ≠ k → ε / 4 ≤ ‖u - x l‖ := by
    by_cases h : ∃ k, ‖u - x k‖ < ε / 4
    · obtain ⟨k, hk⟩ := h
      refine ⟨k, fun l hl => ?_⟩
      have : ‖x k - x l‖ ≤ ‖u - x l‖ + ‖u - x k‖ := by
        rw [show x k - x l = (u - x l) - (u - x k) by ring]
        exact norm_sub_le _ _
      linarith [hsep k l hl.symm]
    · push Not at h
      exact ⟨0, fun l _ => h l⟩
  rw [← mul_prod_erase _ _ (mem_univ k)]
  refine mul_le_mul ?_ ?_ (prod_nonneg fun l _ => prod_nonneg fun a _ => by positivity)
    (by have := hG.one_le; positivity)
  · calc ∏ a ∈ A k, ‖u - a‖⁻¹ ≤ ∏ _a ∈ A k, K * ‖denomAt g v‖ ^ 2 :=
        prod_le_prod (fun a _ => by positivity) fun a ha => hG.inv_dist_le hg ((hA k ha).1)
      _ = _ := by rw [prod_const, hm]
  · calc ∏ l ∈ univ.erase k, ∏ a ∈ A l, ‖u - a‖⁻¹ ≤ ∏ _l ∈ univ.erase k, (8 / ε) ^ m := by
          refine prod_le_prod (fun l _ => prod_nonneg fun a _ => by positivity) fun l hl => ?_
          rw [← hm l, ← prod_const]
          refine prod_le_prod (fun a _ => by positivity) fun a ha => ?_
          have h1 : ‖a - x l‖ < ε / 8 := by
            simpa [Metric.mem_ball, dist_eq_norm] using (hA l ha).2
          have h2 := hk l (mem_erase.1 hl).1
          have h3 : ‖u - x l‖ ≤ ‖u - a‖ + ‖a - x l‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          calc ‖u - a‖⁻¹ ≤ (ε / 8)⁻¹ := inv_anti₀ (by positivity) (by linarith)
            _ = 8 / ε := inv_div ε 8
      _ = _ := by rw [prod_const, card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]

omit hG in
/-- Clusters of poles: in a set accumulating at three separated points there are, for every
size, three disjoint finite subsets of that size close to the points. -/
theorem exists_clusters {ε : ℝ} (hε : 0 < ε) {S : Set ℂ} {x : Fin 3 → ℂ}
    (hsep : ∀ k l, k ≠ l → ε ≤ ‖x k - x l‖) (hacc : ∀ k, AccPt (x k) (𝓟 S)) (m : ℕ) :
    ∃ A : Fin 3 → Finset ℂ, (∀ k, ↑(A k) ⊆ S ∩ Metric.ball (x k) (ε / 8)) ∧
      (∀ k, (A k).card = m) ∧ ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint A := by
  have hclus : ∀ k, ∃ A : Finset ℂ, ↑A ⊆ S ∩ Metric.ball (x k) (ε / 8) ∧ A.card = m := by
    intro k
    refine Set.Infinite.exists_subset_card_eq (fun hfin => ?_) m
    obtain ⟨y, hy, hyne⟩ := accPt_iff_nhds.1 (hacc k)
      (Metric.ball (x k) (ε / 8) \ ((S ∩ Metric.ball (x k) (ε / 8)) \ {x k}))
      (inter_mem (Metric.ball_mem_nhds _ (by positivity))
        ((hfin.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)))
    exact hy.1.2 ⟨⟨hy.2, hy.1.1⟩, hyne⟩
  choose A hA hAm using hclus
  refine ⟨A, hA, hAm, fun k _ l _ hkl => ?_⟩
  rw [Function.onFun, Finset.disjoint_left]
  intro a hak hal
  have h1 : ‖a - x k‖ < ε / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using (hA k hak).2
  have h2 : ‖a - x l‖ < ε / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using (hA l hal).2
  have : ‖x k - x l‖ ≤ ‖a - x l‖ + ‖a - x k‖ := by
    rw [show x k - x l = (a - x l) - (a - x k) by ring]
    exact norm_sub_le _ _
  linarith [hsep k l hkl]

/-- **The tail.** A differential vanishing on `W` with three clusters of `m` poles is small at the
orbit points of small derivative. -/
theorem norm_testValue_le {ε : ℝ} (hε : 0 < ε) {W : Finset ℂ} (hW : ∀ w ∈ W, ‖w‖ ≤ K)
    {x : Fin 3 → ℂ} (hsep : ∀ k l, k ≠ l → ε ≤ ‖x k - x l‖) {t : ℕ} (ht : 2 ≤ t)
    {A : Fin 3 → Finset ℂ} (hA : ∀ k, ↑(A k) ⊆ Λ ∩ Metric.ball (x k) (ε / 8))
    (hAm : ∀ k, (A k).card = W.card + 2 * t)
    (hdisj : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint A) {η : ℝ} {g : SL(2, ℂ)}
    (hg : g ∈ G) (hη : (‖denomAt g v‖ ^ 2)⁻¹ ≤ η) :
    ‖(∏ w ∈ W, (moebiusMap g v - w)) / (∏ a ∈ univ.biUnion A, (moebiusMap g v - a)) *
        (denomAt g v ^ (2 * (W.card + 3 * t)))⁻¹‖ ≤
      (2 * K) ^ W.card * (K * (8 / ε) ^ 2) ^ (W.card + 2 * t) * η ^ (t - 2) *
        ((‖denomAt g v‖ ^ 2)⁻¹) ^ 2 := by
  have hK := hG.one_le
  set u := moebiusMap g v
  set m := W.card + 2 * t with hm
  set d := ‖denomAt g v‖ with hd_def
  have hd : 0 < d := norm_pos_iff.2 (hG.denomAt_ne g hg)
  have hnum : ∏ w ∈ W, ‖u - w‖ ≤ (2 * K) ^ W.card := by
    refine (prod_le_prod (fun i _ => norm_nonneg _) (g := fun _ => 2 * K) fun i hi => ?_).trans
      (le_of_eq (prod_const _))
    linarith [norm_sub_le u i, hG.norm_orbit g hg, hW i hi]
  have hden : ∏ a ∈ univ.biUnion A, ‖u - a‖⁻¹ ≤ (K * (8 / ε) ^ 2) ^ m * (d ^ 2) ^ m := by
    rw [prod_biUnion hdisj]
    refine (hG.prod_inv_dist_le hε hsep hA hAm hg).trans (le_of_eq ?_)
    rw [← hd_def, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm m 2]
    ring
  calc _ = (∏ w ∈ W, ‖u - w‖) * (∏ a ∈ univ.biUnion A, ‖u - a‖⁻¹) *
        (d ^ (2 * (W.card + 3 * t)))⁻¹ := by
        rw [norm_mul, norm_div, norm_inv, norm_pow, norm_prod, norm_prod, prod_inv_distrib,
          div_eq_mul_inv]
    _ ≤ (2 * K) ^ W.card * ((K * (8 / ε) ^ 2) ^ m * (d ^ 2) ^ m) *
        (d ^ (2 * (W.card + 3 * t)))⁻¹ := by gcongr
    _ = (2 * K) ^ W.card * (K * (8 / ε) ^ 2) ^ m * ((d ^ 2)⁻¹) ^ t := by
        rw [show 2 * (W.card + 3 * t) = 2 * m + 2 * t by omega, pow_add d, pow_mul d 2 m,
          pow_mul d 2 t, inv_pow]
        field_simp
    _ ≤ (2 * K) ^ W.card * (K * (8 / ε) ^ 2) ^ m * (η ^ (t - 2) * ((d ^ 2)⁻¹) ^ 2) := by
        gcongr
        calc (d ^ 2)⁻¹ ^ t = (d ^ 2)⁻¹ ^ (t - 2) * (d ^ 2)⁻¹ ^ 2 := by
              rw [← pow_add]; congr 1; omega
          _ ≤ _ := by gcongr
    _ = _ := by ring

/-- **Test differentials.** For some weight `q`, at any three separated accumulation points of a
subset of `Λ` there are poles and residues whose series, for a bounded weight, is dominated by the
value of the weight at the units. -/
theorem exists_test {ε : ℝ} (hε : 0 < ε) :
    ∃ q, 3 ≤ q ∧ ∀ (S : Set ℂ), S ⊆ Λ → ∀ x : Fin 3 → ℂ,
      (∀ k l, k ≠ l → ε ≤ ‖x k - x l‖) → (∀ k, AccPt (x k) (𝓟 S)) →
      ∃ (A : Finset ℂ) (r : ℂ → ℂ), ↑A ⊆ S ∧
        (∀ p : ℂ[X], p.natDegree < 2 * q - 1 → ∑ a ∈ A, r a * p.eval a = 0) ∧
        ∀ χ : G → ℂ, (∀ g, ‖χ g‖ ≤ ‖χ 1‖) → (∀ g : G, (g : SL(2, ℂ)) = -1 → χ g = χ 1) →
          ∑' g : G, χ g * (∑ a ∈ A, r a / (moebiusMap (g : SL(2, ℂ)) v - a)) *
            (denomAt (g : SL(2, ℂ)) v ^ (2 * q))⁻¹ = 0 → χ 1 = 0 := by
  classical
  set R := 2 * K
  set J := K * (8 / ε) ^ 2 * R ^ 3
  have hK := hG.one_le
  have hR : 0 < R := by positivity
  have hJ : 0 < J := by positivity
  set η := min 1 (1 / (2 * J ^ 2)) with hη_def
  have hη : 0 < η := lt_min one_pos (by positivity)
  set s : G → ℝ := fun g => (‖denomAt (g : SL(2, ℂ)) v‖ ^ 2)⁻¹ with hs_def
  have hs : Summable fun g => s g ^ 2 :=
    hG.summable.congr fun g => by simp only [hs_def, inv_pow]; rw [← pow_mul]
  have hfin : {g : G | ¬ s g ^ 2 < η ^ 2}.Finite :=
    eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (Iio_mem_nhds (by positivity)))
  set W := (hfin.toFinset.image fun g : G => moebiusMap (g : SL(2, ℂ)) v).erase v with hW
  have hWv : ∀ w ∈ W, v - w ≠ 0 := fun w hw =>
    sub_ne_zero.2 fun e => (mem_erase.1 hw).1 e.symm
  have hWK : ∀ w ∈ W, ‖w‖ ≤ K := fun w hw => by
    obtain ⟨g, -, rfl⟩ := mem_image.1 (mem_of_mem_erase hw)
    exact hG.norm_orbit _ g.2
  set Qv := ∏ w ∈ W, ‖v - w‖
  have hQv : 0 < Qv := prod_pos fun w hw => norm_pos_iff.2 (hWv w hw)
  set Q : ℂ[X] := Lagrange.nodal W id with hQ
  have hQeval : ∀ z, Q.eval z = ∏ w ∈ W, (z - w) := fun z => by
    rw [hQ, Lagrange.eval_nodal]; rfl
  have hQd : Q.natDegree = W.card := Lagrange.natDegree_nodal
  set S2 := ∑' g : G, s g ^ 2
  obtain ⟨j, hj⟩ := exists_nat_gt (R ^ W.card * J ^ W.card * S2 / (Qv * η ^ 2))
  have hpow : (j : ℝ) ≤ 2 ^ (j + 2) := by
    exact_mod_cast (j.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))).le
  replace hj := hj.trans_le hpow
  refine ⟨W.card + 3 * (j + 2), by omega, fun S hS x hsep hacc => ?_⟩
  set t := j + 2
  obtain ⟨A, hA, hAm, hdisj⟩ := exists_clusters hε hsep hacc (W.card + 2 * t)
  set AA := univ.biUnion A
  have hAA : AA.card = 3 * (W.card + 2 * t) := by
    rw [card_biUnion hdisj, sum_congr rfl fun k _ => hAm k, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  have hAS : ↑AA ⊆ S := fun a ha => by
    obtain ⟨k, -, hk⟩ := mem_biUnion.1 (mem_coe.1 ha)
    exact (hA k hk).1
  refine ⟨AA, fun a => Lagrange.nodalWeight AA id a * Q.eval a, hAS, fun p hp =>
    sum_weight_eval (by rw [hQd, hAA]; omega), fun χ hχ hχneg hsum => ?_⟩
  set z : G → ℂ := fun g => (∏ w ∈ W, (moebiusMap (g : SL(2, ℂ)) v - w)) /
    (∏ a ∈ AA, (moebiusMap (g : SL(2, ℂ)) v - a)) *
    (denomAt (g : SL(2, ℂ)) v ^ (2 * (W.card + 3 * t)))⁻¹ with hz_def
  replace hsum : ∑' g, χ g * z g = 0 := by
    rw [← hsum]
    refine tsum_congr fun g => ?_
    rw [sum_weight_div (by rw [hQd, hAA]; omega) (hG.notMem g.2 (hAS.trans hS)), hQeval, mul_assoc]
  set E : Finset G := hfin.toFinset.filter fun g => moebiusMap (g : SL(2, ℂ)) v = v
  -- away from the units the series is small
  set T := R ^ W.card * (K * (8 / ε) ^ 2) ^ (W.card + 2 * t) * η ^ (t - 2)
  have htail : ∀ g : G, g ∉ E → ‖χ g * z g‖ ≤ ‖χ 1‖ * T * s g ^ 2 := by
    intro g hg
    rw [norm_mul, mul_assoc]
    refine mul_le_mul (hχ g) ?_ (norm_nonneg _) (norm_nonneg _)
    by_cases hbig : g ∈ hfin.toFinset
    · have hW' : moebiusMap (g : SL(2, ℂ)) v ∈ W :=
        mem_erase.2 ⟨fun e => hg (mem_filter.2 ⟨hbig, e⟩), mem_image_of_mem _ hbig⟩
      simp only [hz_def]
      rw [prod_eq_zero hW' (sub_self _), zero_div, zero_mul, norm_zero]
      positivity
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hbig
    exact hG.norm_testValue_le hε hWK hsep (by omega)
      (fun k a ha => ⟨hS (hA k ha).1, (hA k ha).2⟩) hAm hdisj g.2
      ((pow_lt_pow_iff_left₀ (by positivity) hη.le two_ne_zero).1 hbig).le
  -- the units add up
  have hone : (1 : G) ∈ E := by
    refine mem_filter.2 ⟨?_, (moebiusMap_one v).1⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hs_def, OneMemClass.coe_one,
      (moebiusMap_one v).2, norm_one, one_pow, inv_one]
    exact not_lt.2 (pow_le_one₀ hη.le (min_le_left _ _))
  have hzE : ∀ g ∈ E, χ g * z g = χ 1 * z 1 := by
    intro g hg
    rcases hG.eq_or_eq_neg g g.2 (mem_filter.1 hg).2 with h | h
    · rw [show g = 1 from Subtype.ext h]
    · rw [hχneg g h]
      simp [hz_def, h, moebiusMap, denomAt, pow_mul]
  have hmain : Qv * (R ^ (3 * (W.card + 2 * t)))⁻¹ ≤ ‖z 1‖ := by
    have e : z 1 = (∏ w ∈ W, (v - w)) / ∏ a ∈ AA, (v - a) := by
      simp [hz_def, (moebiusMap_one v).1, (moebiusMap_one v).2]
    rw [e, norm_div, norm_prod, norm_prod, ← div_eq_mul_inv]
    have hpos : 0 < ∏ a ∈ AA, ‖v - a‖ := prod_pos fun a ha => norm_pos_iff.2 (sub_ne_zero.2 (by
      simpa [(moebiusMap_one v).1] using hG.moebiusMap_ne G.one_mem (hS (hAS ha))))
    gcongr
    refine (prod_le_prod (fun i _ => norm_nonneg _) (g := fun _ => R) fun a ha => ?_).trans
      (le_of_eq (by rw [prod_const, hAA]))
    have hvK : ‖v‖ ≤ K := by simpa [(moebiusMap_one v).1] using hG.norm_orbit 1 G.one_mem
    linarith [norm_sub_le v a, hG.norm_mem a (hS (hAS ha))]
  have hf : Summable fun g => ‖χ 1‖ * T * s g ^ 2 := hs.mul_left _
  have hsmall : ∀ g : {g // g ∈ ((E : Set G))ᶜ},
      ‖χ g * z g‖ ≤ ‖χ 1‖ * T * s g ^ 2 := fun g => htail g g.2
  have hsum' : Summable fun g => χ g * z g := by
    rw [← E.summable_compl_iff]
    exact Summable.of_norm_bounded (hf.subtype _) hsmall
  rw [← hsum'.sum_add_tsum_compl (s := E), sum_congr rfl hzE, sum_const, nsmul_eq_mul] at hsum
  by_contra hne
  have hC : 0 < ‖χ 1‖ := norm_pos_iff.2 hne
  have h1 : ‖z 1‖ ≤ T * S2 := by
    refine le_of_mul_le_mul_left ?_ hC
    have hcard : (1 : ℝ) ≤ E.card := by exact_mod_cast card_pos.2 ⟨1, hone⟩
    calc ‖χ 1‖ * ‖z 1‖ ≤ (E.card : ℝ) * (‖χ 1‖ * ‖z 1‖) :=
          le_mul_of_one_le_left (by positivity) hcard
      _ = ‖-((E.card : ℂ) * (χ 1 * z 1))‖ := by simp
      _ = ‖∑' g : {g // g ∈ ((E : Set G))ᶜ}, χ g * z g‖ :=
          congrArg _ (eq_neg_of_add_eq_zero_right hsum).symm
      _ ≤ ∑' g : {g // g ∈ ((E : Set G))ᶜ}, ‖χ 1‖ * T * s g ^ 2 :=
          tsum_of_norm_bounded (hf.subtype _).hasSum hsmall
      _ ≤ ∑' g, ‖χ 1‖ * T * s g ^ 2 := hf.tsum_subtype_le _ _ fun g => by positivity
      _ = _ := by rw [tsum_mul_left]; ring
  set m := W.card + 2 * t with hm
  have h4 : J ^ m * η ^ t ≤ J ^ W.card / 2 ^ t := by
    calc J ^ m * η ^ t = J ^ W.card * (J ^ 2 * η) ^ t := by rw [hm, pow_add, pow_mul, mul_pow]; ring
      _ ≤ J ^ W.card * (1 / 2) ^ t := by
          gcongr
          calc J ^ 2 * η ≤ J ^ 2 * (1 / (2 * J ^ 2)) := by gcongr; exact min_le_right _ _
            _ = 1 / 2 := by field_simp
      _ = _ := by rw [div_pow, one_pow, mul_one_div]
  have h3 : Qv * η ^ 2 ≤ R ^ W.card * J ^ W.card * S2 / 2 ^ t := by
    have hS2 : 0 ≤ S2 := tsum_nonneg fun g => sq_nonneg _
    calc Qv * η ^ 2 = Qv * (R ^ (3 * m))⁻¹ * (R ^ (3 * m) * η ^ 2) := by field_simp
      _ ≤ T * S2 * (R ^ (3 * m) * η ^ 2) :=
        mul_le_mul_of_nonneg_right (hmain.trans h1) (by positivity)
      _ = R ^ W.card * ((K * (8 / ε) ^ 2) ^ m * R ^ (3 * m)) * (η ^ (t - 2) * η ^ 2) * S2 := by
          simp only [T]; ring
      _ = R ^ W.card * (J ^ m * η ^ t) * S2 := by
          rw [← pow_add, show t - 2 + 2 = t by omega, pow_mul R 3 m, ← mul_pow]; ring
      _ ≤ R ^ W.card * (J ^ W.card / 2 ^ t) * S2 := by gcongr
      _ = _ := by ring
  rw [div_lt_iff₀ (by positivity)] at hj
  rw [le_div_iff₀ (by positivity)] at h3
  linarith

/-- **Only finitely many translates are large.** -/
theorem exists_finset_large (hHG : H ≤ G) (hH : H.FG) (hneg : -1 ∈ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset SL(2, ℂ), ↑F ⊆ (G : Set SL(2, ℂ)) ∧
      ∀ g ∈ G, IsLarge H Λ ε g → ∃ f ∈ F, f⁻¹ * g ∈ H := by
  classical
  obtain ⟨q, hq, htest⟩ := hG.exists_test hε
  obtain ⟨T, hT⟩ := hH
  have hbound : ∀ N (e : Fin N → G), (∀ i, IsLarge H Λ ε (e i)) →
      (∀ i j, (((e i)⁻¹ * e j : G) : SL(2, ℂ)) ∈ H → i = j) → N ≤ T.card * (2 * q - 1) := by
    intro N e hlarge hsep
    rcases N.eq_zero_or_pos with rfl | hN
    · exact Nat.zero_le _
    obtain ⟨x, hxsep, hxacc⟩ := hlarge ⟨0, hN⟩
    have hinf : (hyperbolicPoints H Λ).Infinite := fun hfin => by
      have := (hxacc 0).mono (principal_mono.2 subset_rfl)
      have h' : (moebiusMap (e ⟨0, hN⟩ : SL(2, ℂ)) '' hyperbolicPoints H Λ).Finite := hfin.image _
      obtain ⟨y, hy, hyne⟩ := accPt_iff_nhds.1 this
        ((moebiusMap (e ⟨0, hN⟩ : SL(2, ℂ)) '' hyperbolicPoints H Λ) \ {x 0})ᶜ
        (h'.sdiff.isClosed.isOpen_compl.mem_nhds (by simp))
      exact hy.1 ⟨hy.2, hyne⟩
    obtain ⟨B, hB, hBcard⟩ := hinf.exists_subset_card_eq (2 * q - 1)
    have hBΛ : ↑B ⊆ Λ := fun b hb => (hB hb).1
    have hχle : ∀ c g, ‖cosetWeight H e c g‖ ≤ ‖c‖ := by
      intro c g
      by_cases h : ∃ j, ((g * e j : G) : SL(2, ℂ)) ∈ H
      · obtain ⟨j, hj⟩ := h
        rw [cosetWeight, sum_eq_single j, if_pos hj]
        · exact norm_le_pi_norm c j
        · intro i _ hij
          refine if_neg fun hi => hij (hsep i j ?_)
          have := mul_mem (inv_mem hi) hj
          simpa [mul_inv_rev, mul_assoc] using this
        · exact fun h => absurd (mem_univ j) h
      · push Not at h
        rw [cosetWeight, sum_eq_zero fun j _ => if_neg (h j), norm_zero]
        exact norm_nonneg c
    have hsum : ∀ c, ∀ a ∈ Λ, Summable fun g => cosetWeight H e c g * term G v q B a g :=
      fun c a ha => hG.summable_mul_term hq hBΛ ha (hχle c)
    have hmem : ∀ h ∈ T, ∀ b ∈ B, moebiusMap h b ∈ Λ := fun h hh b hb =>
      hG.mapsTo h (hHG (hT ▸ Subgroup.subset_closure hh)) b (hBΛ hb)
    let Φ : (Fin N → ℂ) →ₗ[ℂ] ((T ×ˢ B : Finset (SL(2, ℂ) × ℂ)) → ℂ) :=
      { toFun := fun c p => potential G v q (cosetWeight H e c) B (moebiusMap p.1.1 p.1.2)
        map_add' := fun c d => funext fun p => by
          have hp := mem_product.1 p.2
          simp only [Pi.add_apply, potential]
          rw [← (hsum c _ (hmem _ hp.1 _ hp.2)).tsum_add (hsum d _ (hmem _ hp.1 _ hp.2))]
          refine tsum_congr fun g => ?_
          rw [← add_mul, cosetWeight, cosetWeight, cosetWeight, ← sum_add_distrib]
          congr 1
          exact sum_congr rfl fun j _ => by split <;> simp
        map_smul' := fun k c => funext fun p => by
          simp only [Pi.smul_apply, potential, RingHom.id_apply, smul_eq_mul]
          rw [← tsum_mul_left]
          refine tsum_congr fun g => ?_
          rw [← mul_assoc, cosetWeight, cosetWeight, mul_sum]
          congr 1
          exact sum_congr rfl fun j _ => by split <;> simp }
    by_contra hlt
    have hker : LinearMap.ker Φ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      simpa [card_product, hBcard] using Nat.lt_of_not_le hlt)
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    obtain ⟨i, -, hi⟩ := exists_max_image (univ : Finset (Fin N)) (fun i => ‖c i‖)
      ⟨⟨0, hN⟩, mem_univ _⟩
    have hci : ‖c‖ = ‖c i‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hi j (mem_univ j)) (norm_le_pi_norm c i)
    have hinv : ∀ h : G, (h : SL(2, ℂ)) ∈ H → ∀ g,
        cosetWeight H e c (h * g) = cosetWeight H e c g := fun h hh g => by
      rw [cosetWeight, cosetWeight]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_assoc, Subgroup.coe_mul G h, Subgroup.mul_mem_cancel_left H hh]
    have hzero : ∀ a ∈ hyperbolicPoints H Λ, potential G v q (cosetWeight H e c) B a = 0 :=
      fun a ha => hG.potential_eq_zero hq hT hHG hBΛ hBcard (hχle c) hinv
        (fun h hh b hb => congrFun (LinearMap.mem_ker.1 hc) ⟨(h, b), mem_product.2 ⟨hh, hb⟩⟩) ha
    -- seen from the translate by `e i`
    set χ := fun g => cosetWeight H e c ((e i)⁻¹ * g)
    set B' := B.image (moebiusMap (e i : SL(2, ℂ)))
    obtain ⟨y, hysep, hyacc⟩ := hlarge i
    obtain ⟨A, r, hA, hr, hfinal⟩ :=
      htest (moebiusMap (e i : SL(2, ℂ)) '' hyperbolicPoints H Λ)
        (Set.image_subset_iff.2 fun b hb => hG.mapsTo _ (e i).2 b hb.1) y hysep hyacc
    have hB'Λ : ↑B' ⊆ Λ := by
      simpa [B', Set.subset_def] using fun b hb => hG.mapsTo _ (e i).2 b (hBΛ hb)
    have hB'card : B'.card = 2 * q - 1 := by
      rw [card_image_of_injOn fun a ha b hb h => moebiusMap_injOn _
        (hG.denomAt_mem _ (e i).2 a (hBΛ ha)) (hG.denomAt_mem _ (e i).2 b (hBΛ hb)) h, hBcard]
    have hA0 : ∀ a ∈ A, potential G v q χ B' a = 0 := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := hA ha
      have h := hG.potential_map (by omega : 1 ≤ q) hBΛ hBcard hb.1 (e i) (cosetWeight H e c)
      rw [hzero b hb] at h
      exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (hG.denomAt_mem _ (e i).2 b hb.1))
    have hsum0 := hG.sum_mul_potential hq hB'Λ (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := hA ha
      exact hG.mapsTo _ (e i).2 b hb.1) (card_pos.1 (by omega)) (χ := χ) (C := ‖c‖)
      (fun g => hχle c _) (r := r) (fun p hp => hr p (hB'card ▸ hp))
    rw [sum_eq_zero fun a ha => by rw [hA0 a ha, mul_zero], eq_comm] at hsum0
    have hχ1 : χ 1 = c i := by
      simp only [χ, mul_one, cosetWeight]
      rw [sum_eq_single i, if_pos (by simp)]
      · intro j _ hj
        exact if_neg fun h => hj (hsep i j h).symm
      · exact fun h => absurd (mem_univ i) h
    have hneg' : ∀ g : G, (g : SL(2, ℂ)) = -1 → χ g = χ 1 := fun g hg => by
      simp only [χ, cosetWeight]
      refine sum_congr rfl fun j _ => ?_
      have : (((e i)⁻¹ * g * e j : G) : SL(2, ℂ)) = -1 * ((e i)⁻¹ * 1 * e j : G) := by
        simp [hg]
      rw [this, Subgroup.mul_mem_cancel_left H hneg]
    have h0 := hfinal χ (fun g => by rw [hχ1, ← hci]; exact hχle c _) hneg' hsum0
    rw [hχ1] at h0
    exact hc0 (norm_eq_zero.1 (by rw [hci, h0, norm_zero]))
  by_contra hcon
  push Not at hcon
  have hN : ∀ N, ∃ e : Fin N → G, (∀ i, IsLarge H Λ ε (e i)) ∧
      ∀ i j, (((e i)⁻¹ * e j : G) : SL(2, ℂ)) ∈ H → i = j := by
    intro N
    induction N with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ N ih =>
      obtain ⟨e, h1, h2⟩ := ih
      obtain ⟨g, hg, hl, hne⟩ := hcon (univ.image fun i => (e i : SL(2, ℂ)))
        (by simp [Set.subset_def])
      refine ⟨Fin.snoc e ⟨g, hg⟩, fun i => ?_, fun i j hij => ?_⟩
      · induction i using Fin.lastCases with
        | last => simpa using hl
        | cast i => simpa using h1 i
      · induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => rfl
          | cast j =>
            refine absurd ?_ (hne (e j) (by simp))
            simpa using inv_mem hij
        | cast i =>
          induction j using Fin.lastCases with
          | last => exact absurd (by simpa using hij) (hne (e i) (by simp))
          | cast j => simpa using h2 i j (by simpa using hij)
  obtain ⟨e, h1, h2⟩ := hN (T.card * (2 * q - 1) + 1)
  exact absurd (hbound _ e h1 h2) (by omega)

end IsFreeOrbit

end Kleinian.SubgroupTranslates
