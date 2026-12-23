/-
Free orbits of a discrete group off a closed invariant set.
-/
import Canon.Lemmas.Kleinian.ConicalCriterion
import Canon.Lemmas.Kleinian.SubgroupTranslates.Potential
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Free orbits

A discrete group acts properly discontinuously off every closed invariant set with two points.
So off such a set some point has a free orbit, and in coordinates with this point at `0` and
another orbit at `∞` the orbit has the properties that the finiteness of large translates needs:
the discs about its points of radius proportional to the derivatives are disjoint.

## Main results

* `Kleinian.SubgroupTranslates.exists_finite_setOf_inter`: proper discontinuity.
* `Kleinian.SubgroupTranslates.exists_free_pair`: a free orbit and another orbit.
* `Kleinian.SubgroupTranslates.exists_isFreeOrbit`: the orbit of `0` in good coordinates.
-/

open Filter Topology Set MeasureTheory
open Hyperbolic Kleinian.Deformation Kleinian.Uniformisation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.SubgroupTranslates

variable {G : Subgroup SL(2, ℂ)} [DiscreteTopology G] {Λ : Set (OnePoint ℂ)}

/-- **Proper discontinuity off a closed invariant set with two points.** -/
theorem exists_finite_setOf_inter (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial)
    {p q : OnePoint ℂ} (hp : p ∉ Λ) (hq : q ∉ Λ) :
    ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, {g ∈ G | ∃ x ∈ U, moebiusAtInfinity g x ∈ V}.Finite := by
  have : Countable G := (countable_of_discrete G).to_subtype
  obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat G
  have := OnePoint.isCountablyGenerated_nhds p
  have := OnePoint.isCountablyGenerated_nhds q
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hU⟩ := (𝓝 p).exists_antitone_basis
  obtain ⟨V, hV⟩ := (𝓝 q).exists_antitone_basis
  have hex : ∀ n, ∃ g : G, n ≤ enc g ∧
      ∃ x ∈ U n, moebiusAtInfinity (g : SL(2, ℂ)) x ∈ V n := by
    intro n
    by_contra h
    push Not at h
    have hn : ((Subtype.val : G → SL(2, ℂ)) '' (enc ⁻¹' Iio n)).Finite :=
      (Set.Finite.preimage henc_inj.injOn (Set.finite_Iio n)).image Subtype.val
    refine hcon (U n) (hU.mem n) (V n) (hV.mem n) ?_
    refine Set.Finite.subset hn ?_
    rintro g ⟨hg, x, hx, hgx⟩
    refine ⟨⟨g, hg⟩, ?_, rfl⟩
    show enc ⟨g, hg⟩ < n
    exact lt_of_not_ge fun hle => h ⟨g, hg⟩ hle x hx hgx
  choose g henc x hx hgx using hex
  rcases exists_mem_forall_eq_or_tendsto (Γ := G) (g := fun n => (g n : SL(2, ℂ)))
    fun n => (g n).2 with ⟨γ, hγ, φ, hφ, hc⟩ | hesc
  · set m := enc ⟨γ, hγ⟩ + 1
    have h1 := henc (φ m)
    rw [show g (φ m) = ⟨γ, hγ⟩ from Subtype.ext (hc m)] at h1
    have h2 : m ≤ φ m := hφ.id_le m
    omega
  obtain ⟨φ, hφ, a, b, hcol, -⟩ := exists_collapsesTo hesc
  have hout : Λᶜᶜ.Nontrivial := by rwa [compl_compl]
  have hinv' : ∀ n y, moebiusAtInfinity ((g (φ n)) : SL(2, ℂ)) y ∈ Λᶜ ↔ y ∈ Λᶜ := fun n y =>
    not_congr ⟨fun h => by
      have := hinv _ (inv_mem (g (φ n)).2) _ h
      rwa [moebiusAtInfinity_inv_apply] at this, hinv _ (g (φ n)).2 y⟩
  have ha : a ∈ Λ := not_not.1 (hcol.attracting_notMem hcl.isOpen_compl hout hinv')
  have hb : b ∈ Λ := not_not.1 (hcol.repelling_notMem hcl.isOpen_compl hout hinv')
  have hxp : Tendsto (fun n => x (φ n)) atTop (𝓝 p) :=
    (hU.tendsto hx).comp hφ.tendsto_atTop
  have hpb : p ≠ b := fun e => hp (e ▸ hb)
  have hpair : Tendsto (fun n : ℕ => (n, x (φ n))) atTop (atTop ×ˢ 𝓝 p) :=
    Tendsto.prodMk tendsto_id hxp
  have hlim := Tendsto.comp (hcol p hpb) hpair
  simp only [Function.comp_def] at hlim
  have hgxq := Tendsto.comp (g := fun i => moebiusAtInfinity (g i : SL(2, ℂ)) (x i))
    (y := atTop) (hV.tendsto hgx) hφ.tendsto_atTop
  have hqV : Tendsto (fun n => moebiusAtInfinity (g (φ n) : SL(2, ℂ)) (x (φ n))) atTop (𝓝 q) :=
    hgxq
  have haq : a = q := tendsto_nhds_unique hlim hqV
  exact hq (haq ▸ ha)

/-- An orbit avoids a neighbourhood of each point outside the set which it does not contain. -/
theorem exists_nhds_forall_notMem (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial)
    {p q : OnePoint ℂ} (hp : p ∉ Λ) (hq : q ∉ Λ) (hne : ∀ g ∈ G, moebiusAtInfinity g p ≠ q) :
    ∃ V ∈ 𝓝 q, ∀ g ∈ G, moebiusAtInfinity g p ∉ V := by
  obtain ⟨U, hU, V, hV, hfin⟩ := exists_finite_setOf_inter hcl hinv hnt hp hq
  have hclosed := (hfin.image fun g => moebiusAtInfinity g p).isClosed
  refine ⟨V ∩ ((fun g => moebiusAtInfinity g p) ''
    {g ∈ G | ∃ x ∈ U, moebiusAtInfinity g x ∈ V})ᶜ, inter_mem hV (hclosed.isOpen_compl.mem_nhds ?_),
    fun g hg h => h.2 ⟨g, ⟨hg, p, mem_of_mem_nhds hU, h.1⟩, rfl⟩⟩
  rintro ⟨g, ⟨hg, -⟩, e⟩
  exact hne g hg e

/-- A matrix other than `1` and `-1` fixes only finitely many points of the plane. -/
theorem finite_setOf_moebiusAtInfinity_eq {g : SL(2, ℂ)} (h1 : g ≠ 1) (h2 : g ≠ -1) :
    {z : ℂ | moebiusAtInfinity g (z : OnePoint ℂ) = z}.Finite := by
  set P : Polynomial ℂ :=
    Polynomial.C (g 1 0) * Polynomial.X ^ 2 + Polynomial.C (g 1 1 - g 0 0) * Polynomial.X -
      Polynomial.C (g 0 1) with hP
  refine (Multiset.finite_toSet P.roots).subset fun z hz => ?_
  have hd := denom_ne_zero_of_ne_infty (hz ▸ OnePoint.coe_ne_infty z)
  rw [Set.mem_ofPred_eq, moebiusAtInfinity_coe_of_ne hd, OnePoint.coe_eq_coe, moebiusMap,
    div_eq_iff hd] at hz
  refine Polynomial.mem_roots'.2 ⟨fun h0 => ?_, ?_⟩
  · have e0 : g 0 1 = 0 := by
      simpa [hP, Polynomial.coeff_X_pow] using congrArg (fun p => Polynomial.coeff p 0) h0
    have e1 : g 1 1 = g 0 0 := by
      simpa [hP, Polynomial.coeff_X_pow, sub_eq_zero] using
        congrArg (fun p => Polynomial.coeff p 1) h0
    have e2 : g 1 0 = 0 := by
      simpa [hP, Polynomial.coeff_X_pow] using congrArg (fun p => Polynomial.coeff p 2) h0
    have hdet := det_entries g
    rw [e0, e1, e2, zero_mul, sub_zero] at hdet
    rcases mul_self_eq_one_iff.1 hdet with h | h
    · exact h1 (by ext i j; fin_cases i <;> fin_cases j <;> simp [e0, e1, e2, h])
    · exact h2 (by ext i j; fin_cases i <;> fin_cases j <;> simp [e0, e1, e2, h])
  · simp only [Polynomial.IsRoot, hP, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    linear_combination -hz

/-- **A free orbit and another orbit** off the closed invariant set. -/
theorem exists_free_pair (hcl : IsClosed Λ) (hne : Λ ≠ univ) :
    ∃ p q, p ∉ Λ ∧ q ∉ Λ ∧ (∀ g ∈ G, moebiusAtInfinity g p ≠ q) ∧
      ∀ g ∈ G, moebiusAtInfinity g p = p → g = 1 ∨ g = -1 := by
  have : Countable G := (countable_of_discrete G).to_subtype
  set O : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' Λᶜ
  have hO : IsOpen O := hcl.isOpen_compl.preimage OnePoint.continuous_coe
  have hO' : O.Nonempty := by
    obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem Λ).1 hne
    exact OnePoint.denseRange_coe.exists_mem_open hcl.isOpen_compl ⟨x, hx⟩
  set S : Set ℂ := ⋃ g : G, {z | moebiusAtInfinity (g : SL(2, ℂ)) (z : OnePoint ℂ) = z ∧
    (g : SL(2, ℂ)) ≠ 1 ∧ (g : SL(2, ℂ)) ≠ -1}
  have hS : S.Countable := countable_iUnion fun g => by
    by_cases h : (g : SL(2, ℂ)) ≠ 1 ∧ (g : SL(2, ℂ)) ≠ -1
    · exact ((finite_setOf_moebiusAtInfinity_eq h.1 h.2).subset fun z hz => hz.1).countable
    · convert countable_empty using 1
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hz => h hz.2
  obtain ⟨p, hpS, hpO⟩ := (hS.dense_compl ℂ).exists_mem_open hO hO'
  have horb : ((↑) ⁻¹' range fun g : G => moebiusAtInfinity (g : SL(2, ℂ)) (p : OnePoint ℂ) :
      Set ℂ).Countable :=
    (countable_range _).preimage OnePoint.coe_injective
  obtain ⟨q, hq, hqO⟩ := (horb.dense_compl ℂ).exists_mem_open hO hO'
  refine ⟨p, q, hpO, hqO, fun g hg e => hq ⟨⟨g, hg⟩, e⟩, fun g hg e => ?_⟩
  by_contra h
  rw [not_or] at h
  exact hpS (mem_iUnion.2 ⟨⟨g, hg⟩, e, h.1, h.2⟩)

/-- Near a point with trivial stabiliser only the scalars move points to nearby points. -/
theorem exists_wandering_nhds (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial) {p : OnePoint ℂ}
    (hp : p ∉ Λ) (hstab : ∀ g ∈ G, moebiusAtInfinity g p = p → g = 1 ∨ g = -1) :
    ∃ W ∈ 𝓝 p, ∀ g ∈ G, ∀ x ∈ W, moebiusAtInfinity g x ∈ W → g = 1 ∨ g = -1 := by
  obtain ⟨U, hU, V, hV, hfin⟩ := exists_finite_setOf_inter hcl hinv hnt hp hp
  have hsep : ∀ g ∈ G, ∃ W ∈ 𝓝 p, g = 1 ∨ g = -1 ∨ ∀ x ∈ W, moebiusAtInfinity g x ∉ W := by
    intro g hg
    by_cases h : moebiusAtInfinity g p = p
    · exact ⟨univ, univ_mem, (hstab g hg h).imp_right Or.inl⟩
    obtain ⟨A, B, hA, hB, hgA, hpB, hAB⟩ := t2_separation h
    refine ⟨B ∩ moebiusAtInfinity g ⁻¹' A, inter_mem (hB.mem_nhds hpB)
      ((hA.preimage (moebiusHomeomorph g).continuous).mem_nhds hgA),
      Or.inr (Or.inr fun x hx h' => hAB.notMem_of_mem_left hx.2 h'.1)⟩
  choose! W hW hWg using hsep
  refine ⟨(U ∩ V) ∩ ⋂ g ∈ {g ∈ G | ∃ x ∈ U, moebiusAtInfinity g x ∈ V}, W g,
    inter_mem (inter_mem hU hV) ((biInter_mem hfin).2 fun g hg => hW g hg.1),
    fun g hg x hx hgx => ?_⟩
  have hmem : g ∈ {g ∈ G | ∃ x ∈ U, moebiusAtInfinity g x ∈ V} := ⟨hg, x, hx.1.1, hgx.1.2⟩
  rcases hWg g hg with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (mem_iInter₂.1 hgx.2 g hmem) (h x (mem_iInter₂.1 hx.2 g hmem))

/-- **The orbit of `0` in good coordinates** is free in the sense of the potentials. -/
theorem exists_isFreeOrbit (hcl : IsClosed Λ)
    (hinv : ∀ g ∈ G, ∀ x ∈ Λ, moebiusAtInfinity g x ∈ Λ) (hnt : Λ.Nontrivial)
    (hinf : ∞ ∉ Λ) (h0 : ((0 : ℂ) : OnePoint ℂ) ∉ Λ)
    (horb : ∀ g ∈ G, moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) ≠ ∞)
    (hstab : ∀ g ∈ G,
      moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) → g = 1 ∨ g = -1) :
    ∃ K, IsFreeOrbit G {a : ℂ | (a : OnePoint ℂ) ∈ Λ} 0 K := by
  classical
  have horb' : ∀ g ∈ G, moebiusAtInfinity g ∞ ≠ ((0 : ℂ) : OnePoint ℂ) := fun g hg e =>
    horb g⁻¹ (inv_mem hg) (by rw [← e, moebiusAtInfinity_inv_apply])
  obtain ⟨Vi, hVi, hVi'⟩ := exists_nhds_forall_notMem hcl hinv hnt h0 hinf horb
  obtain ⟨V0, hV0, hV0'⟩ := exists_nhds_forall_notMem hcl hinv hnt hinf h0 horb'
  obtain ⟨W, hW, hW'⟩ := exists_wandering_nhds hcl hinv hnt h0 hstab
  obtain ⟨s, ⟨-, hs⟩, hsVi⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1
    (inter_mem hVi (hcl.isOpen_compl.mem_nhds hinf))
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  have hbdd : ∀ a : ℂ, ((a : OnePoint ℂ) ∈ Vi → (a : OnePoint ℂ) ∈ Λ) → ‖a‖ ≤ R := fun a ha =>
    hR a (by_contra fun h => by
      have := hsVi (Or.inl ⟨a, h, rfl⟩)
      exact this.2 (ha this.1))
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 (OnePoint.continuous_coe.tendsto (0 : ℂ)
    (inter_mem (inter_mem hV0 hW) (hcl.isOpen_compl.mem_nhds h0)))
  have hden : ∀ g ∈ G, denomAt g 0 = g 1 1 ∧ g 1 1 ≠ 0 := fun g hg => by
    have := denom_ne_zero_of_ne_infty (horb g hg)
    simp only [mul_zero, zero_add] at this
    exact ⟨by simp [denomAt], this⟩
  have hc : ∀ g ∈ G, ‖g 1 0‖ * δ ≤ ‖g 1 1‖ := by
    intro g hg
    rcases eq_or_ne (g 1 0) 0 with h | h
    · simp [h]
    by_contra hlt
    refine hV0' g⁻¹ (inv_mem hg) ?_
    have e : moebiusAtInfinity g⁻¹ ∞ = ((-(g 1 1 / g 1 0) : ℂ) : OnePoint ℂ) := by
      rw [moebiusAtInfinity_infty, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
        if_neg (by simpa using h)]
      simp [div_neg]
    rw [e]
    refine (hδV ?_).1.1
    rw [mem_ball_zero_iff, norm_neg, norm_div, div_lt_iff₀ (norm_pos_iff.2 h)]
    linarith
  have hfin : ∀ g ∈ G, moebiusAtInfinity g ((0 : ℂ) : OnePoint ℂ) = (moebiusMap g 0 : ℂ) :=
    fun g hg => moebiusAtInfinity_coe_of_ne (denom_ne_zero_of_ne_infty (horb g hg))
  have hΛd : ∀ g ∈ G, ∀ a : ℂ, (a : OnePoint ℂ) ∈ Λ → denomAt g a ≠ 0 := fun g hg a ha =>
    denom_ne_zero_of_ne_infty fun e => hinf (e ▸ hinv g hg _ ha)
  have hΛδ : ∀ a : ℂ, (a : OnePoint ℂ) ∈ Λ → δ ≤ ‖a‖ := fun a ha => not_lt.1 fun h =>
    (hδV (mem_ball_zero_iff.2 h)).2 ha
  have horbR : ∀ g ∈ G, ‖moebiusMap g 0‖ ≤ R := fun g hg =>
    hbdd _ fun h => absurd (hfin g hg ▸ h) (hVi' g hg)
  set K1 := max 1 (max R ((1 + R / δ) / δ)) with hK1
  have hRK : R ≤ K1 := le_trans (le_max_left _ _) (le_max_right _ _)
  -- the discs about the orbit points are disjoint up to sign
  set D : SL(2, ℂ) → Set ℂ := fun g => Metric.ball (moebiusMap g 0) (δ / 2 / ‖g 1 1‖ ^ 2)
  have hback : ∀ g ∈ G, ∀ z ∈ D g, ∃ w : ℂ, (w : OnePoint ℂ) ∈ W ∧
      moebiusAtInfinity g (w : OnePoint ℂ) = z := by
    intro g hg z hz
    set u := moebiusMap g 0
    have hu : denomAt g⁻¹ u = (g 1 1)⁻¹ := by
      have h := denomAt_mul g⁻¹ g (z := 0) (by rw [(hden g hg).1]; exact (hden g hg).2)
      rw [inv_mul_cancel, (moebiusMap_one _).2, (hden g hg).1] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    have hu0 : moebiusMap g⁻¹ u = 0 := by
      rw [← moebiusMap_mul g⁻¹ g (by rw [(hden g hg).1]; exact (hden g hg).2), inv_mul_cancel,
        (moebiusMap_one _).1]
    set d := ‖g 1 1‖
    have hd : 0 < d := norm_pos_iff.2 (hden g hg).2
    have hzu : ‖z - u‖ < δ / 2 / d ^ 2 := by simpa [D, dist_eq_norm] using hz
    have hzden : 1 / (2 * d) ≤ ‖denomAt g⁻¹ z‖ := by
      have e : denomAt g⁻¹ u = denomAt g⁻¹ z + (g⁻¹ : SL(2, ℂ)) 1 0 * (u - z) := by
        simp only [denomAt]; ring
      have h2 : ‖(g⁻¹ : SL(2, ℂ)) 1 0‖ ≤ d / δ := by
        rw [le_div_iff₀ hδ, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simpa using hc g hg
      have h3 : ‖(g⁻¹ : SL(2, ℂ)) 1 0 * (u - z)‖ ≤ 1 / (2 * d) :=
        calc _ ≤ d / δ * (δ / 2 / d ^ 2) := by
              rw [norm_mul, norm_sub_rev]; gcongr
          _ = 1 / (2 * d) := by field_simp
      have h4 := norm_add_le (denomAt g⁻¹ z) ((g⁻¹ : SL(2, ℂ)) 1 0 * (u - z))
      rw [← e, hu, norm_inv] at h4
      have : d⁻¹ = 1 / (2 * d) + 1 / (2 * d) := by field_simp; norm_num
      linarith
    have hz0 : denomAt g⁻¹ z ≠ 0 :=
      norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hzden)
    refine ⟨moebiusMap g⁻¹ z, (hδV (mem_ball_zero_iff.2 ?_)).1.2, ?_⟩
    · have e := moebiusMap_sub g⁻¹ hz0 (y := u) (by rw [hu]; exact inv_ne_zero (hden g hg).2)
      rw [hu0, sub_zero, hu] at e
      rw [e, norm_div, norm_mul, norm_inv]
      calc ‖z - u‖ / (‖denomAt g⁻¹ z‖ * d⁻¹) ≤ ‖z - u‖ / (1 / (2 * d) * d⁻¹) := by gcongr
        _ < (δ / 2 / d ^ 2) / (1 / (2 * d) * d⁻¹) := by gcongr
        _ = δ := by field_simp
    · rw [← moebiusAtInfinity_coe_of_ne (g := g⁻¹) hz0, ← moebiusAtInfinity_mul, mul_inv_cancel,
        moebiusAtInfinity_one]
  have hdist : ∀ g ∈ G, ∀ a : ℂ, (a : OnePoint ℂ) ∈ Λ →
      1 ≤ K1 * ‖moebiusMap g 0 - a‖ * ‖denomAt g 0‖ ^ 2 := by
    intro g hg a ha
    have hga : (moebiusAtInfinity g⁻¹ (a : OnePoint ℂ)) ∈ Λ := hinv _ (inv_mem hg) _ ha
    obtain ⟨b, hb⟩ := OnePoint.ne_infty_iff_exists.1 fun e => hinf (e ▸ hga)
    rw [← hb] at hga
    have hdb := hΛd g hg b hga
    have hab : moebiusMap g b = a := by
      apply OnePoint.coe_injective
      rw [← moebiusAtInfinity_coe_of_ne hdb, hb, ← moebiusAtInfinity_mul, mul_inv_cancel,
        moebiusAtInfinity_one]
    have hd0 : denomAt g 0 ≠ 0 := (hden g hg).1 ▸ (hden g hg).2
    rw [← hab, moebiusMap_sub g hd0 hdb, zero_sub, norm_div, norm_neg, norm_mul]
    set d := ‖denomAt g 0‖ with hd_def
    have hd : 0 < d := norm_pos_iff.2 hd0
    set e := ‖denomAt g b‖ with he_def
    have he : 0 < e := norm_pos_iff.2 hdb
    have hbR : ‖b‖ ≤ R := hbdd b fun _ => hga
    have he' : e ≤ d * (1 + R / δ) := by
      have h1 : ‖g 1 0‖ ≤ d / δ := by
        rw [le_div_iff₀ hδ, hd_def, (hden g hg).1]; exact hc g hg
      calc e ≤ ‖g 1 0‖ * ‖b‖ + d := by
            rw [he_def, hd_def, (hden g hg).1, ← norm_mul]; exact norm_add_le _ _
        _ ≤ d / δ * R + d := by gcongr
        _ = d * (1 + R / δ) := by ring
    rw [show K1 * (‖b‖ / (d * e)) * d ^ 2 = K1 * ‖b‖ * d / e by field_simp, le_div_iff₀ he, one_mul]
    calc e ≤ d * (1 + R / δ) := he'
      _ = (1 + R / δ) / δ * δ * d := by field_simp
      _ ≤ K1 * ‖b‖ * d := by
          have : 0 ≤ K1 := le_trans zero_le_one (le_max_left _ _)
          gcongr
          · exact le_trans (le_max_right _ _) (le_max_right _ _)
          · exact hΛδ b hga
  refine ⟨K1, ⟨le_max_left _ _, fun g hg => (hden g hg).1 ▸ (hden g hg).2,
    fun g hg => (horbR g hg).trans hRK, fun a ha => (hbdd a fun _ => ha).trans hRK, hΛd,
    fun g hg a ha => ?_, hdist, ?_, fun g hg e => hstab g hg (by rw [hfin g hg, e])⟩⟩
  · show ((moebiusMap g a : ℂ) : OnePoint ℂ) ∈ Λ
    rw [← moebiusAtInfinity_coe_of_ne (hΛd g hg a ha)]
    exact hinv g hg _ ha
  obtain ⟨a₀, ha₀, -⟩ := hnt
  obtain ⟨a, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun e => hinf (e ▸ ha₀)
  have hrad : ∀ g ∈ G, δ / 2 / ‖g 1 1‖ ^ 2 ≤ δ / 2 * (K1 * (2 * R)) := by
    intro g hg
    have h := hdist g hg a ha₀
    rw [(hden g hg).1] at h
    rw [div_eq_mul_inv]
    gcongr
    rw [inv_le_iff_one_le_mul₀ (pow_pos (norm_pos_iff.2 (hden g hg).2) 2)]
    refine h.trans ?_
    have : 0 ≤ K1 := le_trans zero_le_one (le_max_left _ _)
    gcongr
    linarith [norm_sub_le (moebiusMap g 0) a, horbR g hg, hbdd a fun _ => ha₀]
  set B := Metric.ball (0 : ℂ) (R + δ / 2 * (K1 * (2 * R)))
  have hsub : ∀ g ∈ G, D g ⊆ B := fun g hg z hz => by
    rw [mem_ball_zero_iff]
    have : ‖z - moebiusMap g 0‖ < δ / 2 / ‖g 1 1‖ ^ 2 := by simpa [D, dist_eq_norm] using hz
    linarith [norm_le_norm_add_norm_sub' z (moebiusMap g 0), horbR g hg, hrad g hg]
  refine summable_of_sum_le (c := 2 * (volume B).toReal / ((δ / 2) ^ 2 * NNReal.pi))
    (fun g => by positivity) fun F => ?_
  have hle : ∑ g ∈ F, volume (D g) ≤ 2 * volume B := by
    have hball : ∀ g : G, MeasurableSet (D g) := fun g => measurableSet_ball
    calc ∑ g ∈ F, volume (D g) = ∑ g ∈ F, ∫⁻ z, (D g).indicator 1 z :=
          Finset.sum_congr rfl fun g _ => (lintegral_indicator_one (hball g)).symm
      _ = ∫⁻ z, ∑ g ∈ F, (D g).indicator 1 z :=
          (lintegral_finsetSum _ fun g _ => measurable_one.indicator (hball g)).symm
      _ ≤ ∫⁻ z, B.indicator (fun _ => 2) z := lintegral_mono fun z => by
          simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
          rcases (F.filter fun g : G => z ∈ D g).eq_empty_or_nonempty with h | ⟨g₀, h₀⟩
          · simp [h]
          obtain ⟨-, hz₀⟩ := Finset.mem_filter.1 h₀
          rw [if_pos (hsub _ g₀.2 hz₀)]
          have hcard : (F.filter fun g : G => z ∈ D g).card ≤ 2 := by
            rw [← Finset.card_image_of_injective _ Subtype.val_injective]
            refine (Finset.card_le_card (t := ({(g₀ : SL(2, ℂ)), -(g₀ : SL(2, ℂ))} :
              Finset SL(2, ℂ))) fun x hx => ?_).trans Finset.card_le_two
            obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
            obtain ⟨-, hz⟩ := Finset.mem_filter.1 hg
            obtain ⟨w, hw, hwe⟩ := hback _ g.2 z hz
            obtain ⟨w₀, hw₀, hwe₀⟩ := hback _ g₀.2 z hz₀
            rcases hW' ((g₀ : SL(2, ℂ))⁻¹ * g) (mul_mem (inv_mem g₀.2) g.2) _ hw (by
              rwa [moebiusAtInfinity_mul, hwe, ← hwe₀, moebiusAtInfinity_inv_apply]) with h | h
            · simp [(inv_mul_eq_one.1 h).symm]
            · simp [inv_mul_eq_iff_eq_mul.1 h]
          exact_mod_cast hcard
      _ = 2 * volume B := lintegral_indicator_const measurableSet_ball 2
  have hle' := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne) hle
  rw [ENNReal.toReal_sum fun g _ => measure_ball_lt_top.ne, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat] at hle'
  rw [le_div_iff₀ (mul_pos (by positivity) (NNReal.coe_pos.2 NNReal.pi_pos)), Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun g _ => ?_)) hle'
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
    (by positivity), (hden g g.2).1]
  simp only [ENNReal.coe_toReal]
  field_simp

end Kleinian.SubgroupTranslates
