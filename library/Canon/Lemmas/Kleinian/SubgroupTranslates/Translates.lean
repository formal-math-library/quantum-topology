/-
Translates of the limit set of a finitely generated subgroup: a null family.
-/
import Canon.Lemmas.Kleinian.SubgroupTranslates.Finiteness
import Canon.Lemmas.Kleinian.SubgroupTranslates.FreeOrbit
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular

/-!
# Translates of the limit set of a finitely generated subgroup

For a discrete group `G`, a closed invariant set other than the sphere and a finitely generated
subgroup `H`, only finitely many cosets of `H` carry the accumulation points of the loxodromic
fixed points of `H` into three given disjoint closed sets, so only finitely many carry a connected
set of them to one meeting two given disjoint closed sets.

## Main definitions

* `Kleinian.SubgroupTranslates.loxodromicPoints`: the fixed points of the loxodromic elements.

## Main results

* `Kleinian.SubgroupTranslates.exists_finset_meets_three`: three closed sets.
* `Kleinian.SubgroupTranslates.exists_finset_connected`: two closed sets and a connected set.
-/

open Filter Topology Set
open Hyperbolic Kleinian.Deformation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.SubgroupTranslates

/-- The fixed points of the loxodromic elements of a group. -/
def loxodromicPoints (H : Subgroup SL(2, ℂ)) : Set (OnePoint ℂ) :=
  {x | ∃ h ∈ H, ¬((h.val.trace ^ 2).im = 0 ∧ 0 ≤ (h.val.trace ^ 2).re ∧
    (h.val.trace ^ 2).re ≤ 4) ∧ moebiusAtInfinity h x = x}

/-- At a finite fixed point the trace is the denominator plus its inverse. -/
theorem trace_eq_of_fixed {h : SL(2, ℂ)} {a : ℂ}
    (e : moebiusAtInfinity h (a : OnePoint ℂ) = a) :
    denomAt h a ≠ 0 ∧ moebiusMap h a = a ∧ h.val.trace = denomAt h a + (denomAt h a)⁻¹ := by
  have hd := denom_ne_zero_of_ne_infty (e ▸ OnePoint.coe_ne_infty a)
  rw [moebiusAtInfinity_coe_of_ne hd, OnePoint.coe_eq_coe] at e
  refine ⟨hd, e, ?_⟩
  rw [moebiusMap, div_eq_iff hd] at e
  have hinv : (denomAt h a)⁻¹ = h 0 0 - h 1 0 * a := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [denomAt]
    linear_combination det_entries h + h 1 0 * e
  rw [hinv, Matrix.trace_fin_two, denomAt]
  ring

/-- With a multiplier on the unit circle the squared trace lies between `0` and `4`. -/
theorem trace_sq_mem_of_norm {t l : ℂ} (ht : t = l + l⁻¹) (hl : ‖l‖ = 1) :
    (t ^ 2).im = 0 ∧ 0 ≤ (t ^ 2).re ∧ (t ^ 2).re ≤ 4 := by
  have e : t = ((2 * l.re : ℝ) : ℂ) := by
    rw [ht, Complex.inv_eq_conj hl, Complex.add_conj]
  have h1 : |l.re| ≤ 1 := hl ▸ Complex.abs_re_le_norm l
  rw [e, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨rfl, sq_nonneg _, by nlinarith [sq_abs l.re, abs_nonneg l.re]⟩

variable {G H : Subgroup SL(2, ℂ)} [DiscreteTopology G] {Λ : Set (OnePoint ℂ)}

/-- Loxodromic fixed points of a discrete group lie in every closed invariant set with two
points: elsewhere the stabilisers are finite. -/
theorem loxodromicPoints_subset (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial) (hHG : H ≤ G) :
    loxodromicPoints H ⊆ Λ := by
  rintro x ⟨h, hh, hlox, hfix⟩
  by_contra hx
  obtain ⟨U, hU, V, hV, hfin⟩ := exists_finite_setOf_inter hcl hinv hnt hx hx
  have hmem : ∀ n : ℕ, h ^ n ∈ {g ∈ G | ∃ y ∈ U, moebiusAtInfinity g y ∈ V} := by
    intro n
    refine ⟨pow_mem (hHG hh) n, x, mem_of_mem_nhds hU, ?_⟩
    suffices e : moebiusAtInfinity (h ^ n) x = x from e.symm ▸ mem_of_mem_nhds hV
    induction n with
    | zero => rw [pow_zero, moebiusAtInfinity_one]
    | succ n ih => rw [pow_succ, moebiusAtInfinity_mul, hfix, ih]
  obtain ⟨m, n, hmn, he⟩ : ∃ m n, m < n ∧ h ^ m = h ^ n := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective fun k => h ^ k := fun a b hab => by
      rcases lt_trichotomy a b with hlt | heq | hlt
      · exact absurd hab (hcon a b hlt)
      · exact heq
      · exact absurd hab.symm (hcon b a hlt)
    exact (infinite_range_of_injective hinj) (hfin.subset (by rintro _ ⟨k, rfl⟩; exact hmem k))
  have hk : h ^ (n - m) = 1 := by
    rw [pow_sub h hmn.le, ← he, mul_inv_cancel]
  -- a root of the characteristic polynomial is a root of unity
  have hpow : ∀ l : ℂ, ∀ v : Fin 2 → ℂ, v ≠ 0 → h.val.mulVec v = l • v → l ^ (n - m) = 1 := by
    intro l v hv hl
    have key : ∀ k : ℕ, ((h ^ k : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = l ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ih,
          Matrix.mulVec_smul, hl, smul_smul, pow_succ]
    have hk' := key (n - m)
    rw [hk, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hk'
    refine smul_left_injective ℂ hv ?_
    simp only [← hk', one_smul]
  induction x using OnePoint.rec with
  | infty =>
    rw [moebiusAtInfinity_infty] at hfix
    have hc : h 1 0 = 0 := by
      by_contra hc
      simp [hc] at hfix
    have hdet := det_entries h
    rw [hc, mul_zero, sub_zero] at hdet
    have h1 := hpow (h 0 0) ![1, 0] (fun e => one_ne_zero (congrFun e 0)) (by
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc])
    refine hlox (trace_sq_mem_of_norm (l := h 0 0) ?_ (Complex.norm_eq_one_of_pow_eq_one h1
      (by omega)))
    rw [Matrix.trace_fin_two, eq_inv_of_mul_eq_one_right hdet]
  | coe a =>
    obtain ⟨hd, hmap, htr⟩ := trace_eq_of_fixed hfix
    have h1 := hpow (denomAt h a) ![a, 1] (fun e => one_ne_zero (congrFun e 1)) (by
      have hmap' : h 0 0 * a + h 0 1 = a * (h 1 0 * a + h 1 1) := (div_eq_iff hd).1 hmap
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, denomAt, mul_comm]
      linear_combination hmap')
    exact hlox (trace_sq_mem_of_norm htr (Complex.norm_eq_one_of_pow_eq_one h1 (by omega)))

/-- The finiteness in good coordinates, where the orbit of `0` is free and avoids `∞`. -/
theorem exists_finset_meets_three_chart (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial)
    (hinf : ∞ ∉ Λ) (h0 : ((0 : ℂ) : OnePoint ℂ) ∉ Λ)
    (horb : ∀ g ∈ G, moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) ≠ ∞)
    (hstab : ∀ g ∈ G,
      moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) → g = 1 ∨ g = -1)
    (hHG : H ≤ G) (hH : H.FG) (hneg : -1 ∈ H) (C : Fin 3 → Set (OnePoint ℂ))
    (hC : ∀ k, IsClosed (C k)) (hdisj : ∀ k l, k ≠ l → Disjoint (C k) (C l)) :
    ∃ F : Finset SL(2, ℂ), ↑F ⊆ (G : Set SL(2, ℂ)) ∧ ∀ g ∈ G,
      (∀ k, ∃ x ∈ C k, AccPt x (𝓟 (moebiusAtInfinity g '' loxodromicPoints H))) →
        ∃ f ∈ F, f⁻¹ * g ∈ H := by
  obtain ⟨K, hG⟩ := exists_isFreeOrbit hcl hinv hnt hinf h0 horb hstab
  set Λ' : Set ℂ := {a | (a : OnePoint ℂ) ∈ Λ}
  set D : Fin 3 → Set ℂ := fun k => {a | (a : OnePoint ℂ) ∈ C k} ∩ Λ'
  have hΛ'cl : IsClosed Λ' := hcl.preimage OnePoint.continuous_coe
  have hΛ'bdd : Bornology.IsBounded Λ' :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := K)).subset fun a ha =>
      mem_closedBall_zero_iff.2 (hG.norm_mem a ha)
  have hD : ∀ k, IsCompact (D k) := fun k =>
    Metric.isCompact_of_isClosed_isBounded (((hC k).preimage OnePoint.continuous_coe).inter hΛ'cl)
      (hΛ'bdd.subset inter_subset_right)
  obtain ⟨ε, hε, hεD⟩ : ∃ ε > 0, ∀ k l, k ≠ l → ∀ x ∈ D k, ∀ y ∈ D l, ε ≤ ‖x - y‖ := by
    have h : ∀ k l, ∃ r > 0, k ≠ l → ∀ x ∈ D k, ∀ y ∈ D l, r ≤ ‖x - y‖ := by
      intro k l
      by_cases hkl : k = l
      · exact ⟨1, one_pos, fun h => absurd hkl h⟩
      rcases ((D k) ×ˢ (D l)).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, fun _ x hx y hy =>
          absurd (Set.mk_mem_prod hx hy) (by simp [he])⟩
      obtain ⟨p, hp, hmin⟩ := ((hD k).prod (hD l)).exists_isMinOn hne
        (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖) (by fun_prop)
      refine ⟨‖p.1 - p.2‖, norm_pos_iff.2 (sub_ne_zero.2 fun e => ?_),
        fun _ x hx y hy => hmin (Set.mk_mem_prod hx hy)⟩
      exact (hdisj k l hkl).notMem_of_mem_left hp.1.1 (e ▸ hp.2.1)
    choose r hr hrD using h
    obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun p => r p.1 p.2) Finset.univ_nonempty
    exact ⟨r p.1 p.2, hr _ _, fun k l hkl x hx y hy =>
      (hp (k, l) (Finset.mem_univ _)).trans (hrD k l hkl x hx y hy)⟩
  obtain ⟨F, hF, hlarge⟩ := hG.exists_finset_large hHG hH hneg hε
  refine ⟨F, hF, fun g hg hmeet => hlarge g hg ?_⟩
  set S := hyperbolicPoints H Λ'
  have himage : moebiusAtInfinity g '' loxodromicPoints H ⊆
      ((↑) : ℂ → OnePoint ℂ) '' (moebiusMap g '' S) := by
    rintro _ ⟨x, hx, rfl⟩
    have hxΛ := loxodromicPoints_subset hcl hinv hnt hHG hx
    obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun e => hinf (e ▸ hxΛ)
    obtain ⟨h, hh, hlox, hfix⟩ := hx
    obtain ⟨-, hmap, htr⟩ := trace_eq_of_fixed hfix
    exact ⟨_, ⟨a, ⟨hxΛ, h, hh, hmap, fun h1 => hlox (trace_sq_mem_of_norm htr h1)⟩, rfl⟩,
      (moebiusAtInfinity_coe_of_ne (hG.denomAt_mem g hg a hxΛ)).symm⟩
  have hsub : ((↑) : ℂ → OnePoint ℂ) '' (moebiusMap g '' S) ⊆ Λ := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact hG.mapsTo g hg a ha.1
  choose x hxC hxacc using hmeet
  have hmem : ∀ k, x k ∈ Λ := fun k => hcl.closure_subset_iff.2 (himage.trans hsub)
    (mem_closure_iff_clusterPt.2 (hxacc k).clusterPt)
  choose y hy using fun k => OnePoint.ne_infty_iff_exists.1 fun e => hinf (e ▸ hmem k)
  have hyD : ∀ k, y k ∈ D k := fun k =>
    ⟨show (y k : OnePoint ℂ) ∈ C k from (hy k).symm ▸ hxC k,
      show (y k : OnePoint ℂ) ∈ Λ from (hy k).symm ▸ hmem k⟩
  refine ⟨y, fun k l hkl => hεD k l hkl _ (hyD k) _ (hyD l), fun k => ?_⟩
  have h := (hxacc k).mono (principal_mono.2 himage)
  rw [← hy k, accPt_iff_nhds] at h
  refine accPt_iff_nhds.2 fun U hU => ?_
  obtain ⟨_, ⟨⟨b, hb, rfl⟩, ⟨c, hc, hcb⟩⟩, hne⟩ := h _
    (OnePoint.isOpenEmbedding_coe.image_mem_nhds.2 hU)
  rw [OnePoint.coe_eq_coe] at hcb
  exact ⟨b, ⟨hb, hcb ▸ hc⟩, fun e => hne (by rw [e])⟩

/-- **Three closed sets.** Only finitely many cosets of a finitely generated subgroup carry the
accumulation points of its loxodromic fixed points into three given disjoint closed sets. -/
theorem exists_finset_meets_three (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial) (hne : Λ ≠ univ)
    (hHG : H ≤ G) (hH : H.FG) (hneg : -1 ∈ H) (C : Fin 3 → Set (OnePoint ℂ))
    (hC : ∀ k, IsClosed (C k)) (hdisj : ∀ k l, k ≠ l → Disjoint (C k) (C l)) :
    ∃ F : Finset SL(2, ℂ), ↑F ⊆ (G : Set SL(2, ℂ)) ∧ ∀ g ∈ G,
      (∀ k, ∃ x ∈ C k, AccPt x (𝓟 (moebiusAtInfinity g '' loxodromicPoints H))) →
        ∃ f ∈ F, f⁻¹ * g ∈ H := by
  obtain ⟨p, q, hp, hq, hpq, hstab⟩ := exists_free_pair (G := G) hcl hne
  have hqp : q ≠ p := fun e => hpq 1 G.one_mem ((moebiusAtInfinity_one p).trans e.symm)
  obtain ⟨A, hAq, hAp⟩ := exists_moebiusAtInfinity_eq hqp
  have hA' : ∀ x, moebiusAtInfinity A⁻¹ (moebiusAtInfinity A x) = x := moebiusAtInfinity_inv_apply A
  have hA'' : ∀ x, moebiusAtInfinity A (moebiusAtInfinity A⁻¹ x) = x := fun x => by
    rw [← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  set c : SL(2, ℂ) →* SL(2, ℂ) := (MulAut.conj A⁻¹).toMonoidHom with hc
  have hcval : ∀ g, c g = A⁻¹ * g * A := fun g => by simp [hc]
  have hcinj : Function.Injective c := (MulAut.conj A⁻¹).injective
  have : DiscreteTopology (G.map c) := by
    have hmem : ∀ x : G.map c, A * (x : SL(2, ℂ)) * A⁻¹ ∈ G := by
      rintro ⟨_, g, hg, rfl⟩
      simpa [hcval, mul_assoc] using hg
    refine DiscreteTopology.of_continuous_injective
      (f := fun x : G.map c => (⟨A * (x : SL(2, ℂ)) * A⁻¹, hmem x⟩ : G)) (by fun_prop) ?_
    exact fun x y e => Subtype.ext (mul_left_cancel (mul_right_cancel (Subtype.ext_iff.1 e)))
  set τ := moebiusHomeomorph A⁻¹
  have hτ : ∀ g x, moebiusAtInfinity (c g) (τ x) = τ (moebiusAtInfinity g x) := fun g x => by
    simp only [τ, moebiusHomeomorph_apply, hcval, moebiusAtInfinity_mul, hA'']
  have hτinj := τ.injective
  have hτp : τ p = ((0 : ℂ) : OnePoint ℂ) := by
    simp only [τ, moebiusHomeomorph_apply, ← hAp, hA']
  have hτq : τ q = ∞ := by simp only [τ, moebiusHomeomorph_apply, ← hAq, hA']
  have hHc : (H.map c).FG := by
    obtain ⟨T, hT, hTf⟩ := (Subgroup.fg_iff _).1 hH
    exact (Subgroup.fg_iff _).2 ⟨c '' T, by rw [← MonoidHom.map_closure, hT], hTf.image c⟩
  obtain ⟨F, hF, hF'⟩ := exists_finset_meets_three_chart (G := G.map c) (H := H.map c)
    (Λ := τ '' Λ) (τ.isClosedMap _ hcl)
    (by
      rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
      exact ⟨_, hinv g hg x hx, (hτ g x).symm⟩)
    (hnt.image hτinj) (fun ⟨x, hx, e⟩ => hq (hτinj (e.trans hτq.symm) ▸ hx))
    (fun ⟨x, hx, e⟩ => hp (hτinj (e.trans hτp.symm) ▸ hx))
    (by
      rintro _ ⟨g, hg, rfl⟩
      rw [← hτp, hτ, ← hτq]
      exact fun e => hpq g hg (hτinj e))
    (by
      rintro _ ⟨g, hg, rfl⟩
      rw [← hτp, hτ]
      intro e
      rcases hstab g hg (hτinj e) with rfl | rfl
      · exact Or.inl (map_one c)
      · exact Or.inr (by simp [hcval]))
    (Subgroup.map_mono hHG) hHc ⟨-1, hneg, by simp [hcval]⟩
    (fun k => τ '' C k) (fun k => τ.isClosedMap _ (hC k))
    (fun k l hkl => (disjoint_image_iff hτinj).2 (hdisj k l hkl))
  classical
  refine ⟨F.image fun f => A * f * A⁻¹, ?_, fun g hg hmeet => ?_⟩
  · intro f hf
    obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hf)
    obtain ⟨g, hg, rfl⟩ := hF hf'
    simpa [hcval, mul_assoc] using hg
  have himage : τ '' (moebiusAtInfinity g '' loxodromicPoints H) ⊆
      moebiusAtInfinity (c g) '' loxodromicPoints (H.map c) := by
    rintro _ ⟨_, ⟨x, ⟨h, hh, hlox, hfix⟩, rfl⟩, rfl⟩
    refine ⟨τ x, ⟨c h, Subgroup.mem_map_of_mem c hh, ?_, by rw [hτ, hfix]⟩, hτ g x⟩
    rw [hcval, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    exact hlox
  obtain ⟨f, hf, h, hh, he⟩ := hF' (c g) (Subgroup.mem_map_of_mem c hg) fun k => by
    obtain ⟨x, hxC, hx⟩ := hmeet k
    refine ⟨τ x, ⟨x, hxC, rfl⟩, ?_⟩
    have hacc : AccPt (τ x) (𝓟 (τ '' (moebiusAtInfinity g '' loxodromicPoints H))) := by
      rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt, ← image_singleton,
        ← image_sdiff hτinj, ← τ.image_closure]
      exact mem_image_of_mem _ (mem_closure_iff_clusterPt.2 (accPt_principal_iff_clusterPt.1 hx))
    exact hacc.mono (principal_mono.2 himage)
  refine ⟨_, Finset.mem_image_of_mem _ hf, ?_⟩
  rw [hcval, hcval] at he
  have : (A * f * A⁻¹)⁻¹ * g = h := by
    calc (A * f * A⁻¹)⁻¹ * g = A * (f⁻¹ * (A⁻¹ * g * A)) * A⁻¹ := by group
      _ = A * (A⁻¹ * h * A) * A⁻¹ := by rw [he]
      _ = h := by group
  rwa [this]

/-- **Two closed sets and a connected set.** Only finitely many cosets of a finitely generated
subgroup carry a given connected set of accumulation points of its loxodromic fixed points to one
meeting two given disjoint closed sets. -/
theorem exists_finset_connected (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial) (hne : Λ ≠ univ)
    (hHG : H ≤ G) (hH : H.FG) (hneg : -1 ∈ H) {L : Set (OnePoint ℂ)} (hL : IsPreconnected L)
    (hLacc : ∀ x ∈ L, AccPt x (𝓟 (loxodromicPoints H))) {C₁ C₂ : Set (OnePoint ℂ)}
    (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂) (hdisj : Disjoint C₁ C₂) :
    ∃ F : Finset SL(2, ℂ), ↑F ⊆ (G : Set SL(2, ℂ)) ∧ ∀ g ∈ G,
      (moebiusAtInfinity g '' L ∩ C₁).Nonempty → (moebiusAtInfinity g '' L ∩ C₂).Nonempty →
        ∃ f ∈ F, f⁻¹ * g ∈ H := by
  obtain ⟨O₁, O₂, hO₁, hO₂, h₁, h₂, hO⟩ := normal_separation hC₁ hC₂ hdisj
  obtain ⟨F, hF, hF'⟩ := exists_finset_meets_three hcl hinv hnt hne hHG hH hneg
    ![C₁, C₂, (O₁ ∪ O₂)ᶜ]
    (fun k => by
      fin_cases k
      exacts [hC₁, hC₂, (hO₁.union hO₂).isClosed_compl])
    (fun k l hkl => by
      have h13 : Disjoint C₁ (O₁ ∪ O₂)ᶜ := disjoint_compl_right_iff_subset.2
        (h₁.trans subset_union_left)
      have h23 : Disjoint C₂ (O₁ ∪ O₂)ᶜ := disjoint_compl_right_iff_subset.2
        (h₂.trans subset_union_right)
      fin_cases k <;> fin_cases l <;>
        first
        | exact absurd rfl hkl
        | exact hdisj | exact hdisj.symm | exact h13 | exact h13.symm | exact h23 | exact h23.symm)
  refine ⟨F, hF, fun g hg hm₁ hm₂ => hF' g hg ?_⟩
  have hacc : ∀ x ∈ moebiusAtInfinity g '' L,
      AccPt x (𝓟 (moebiusAtInfinity g '' loxodromicPoints H)) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := hLacc x hx
    rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt] at h ⊢
    rw [← image_singleton, ← image_sdiff (f := moebiusAtInfinity g) (moebiusHomeomorph g).injective]
    exact image_closure_subset_closure_image (moebiusHomeomorph g).continuous
      (mem_image_of_mem _ h)
  have hm₃ : (moebiusAtInfinity g '' L ∩ (O₁ ∪ O₂)ᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, ← Set.sdiff_eq, sdiff_eq_empty] at h
    obtain ⟨z, hz⟩ := (hL.image _ (moebiusHomeomorph g).continuous.continuousOn) O₁ O₂ hO₁ hO₂ h
      (hm₁.mono (inter_subset_inter_right _ h₁)) (hm₂.mono (inter_subset_inter_right _ h₂))
    exact hO.notMem_of_mem_left hz.2.1 hz.2.2
  intro k
  fin_cases k
  · exact ⟨hm₁.some, hm₁.some_mem.2, hacc _ hm₁.some_mem.1⟩
  · exact ⟨hm₂.some, hm₂.some_mem.2, hacc _ hm₂.some_mem.1⟩
  · exact ⟨hm₃.some, hm₃.some_mem.2, hacc _ hm₃.some_mem.1⟩

end Kleinian.SubgroupTranslates
