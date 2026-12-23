/-
The frontier of an invariant open set consists of limits of loxodromic fixed points.
-/
import Canon.Lemmas.Kleinian.Jordan.Component
import Canon.Lemmas.Kleinian.SubgroupTranslates.LoxodromicPoints

/-!
# The frontier of a component and the limit set of its stabiliser

Let a discrete group `H` preserve an open set `U`, and let the translates of a compact set and a
set `D` cover `U`, where points of `D` near a point outside `U` are moved only little by many
elements of `H`, as parabolic elements do deep inside cusps.  Then every frontier point of `U` is
an accumulation point of loxodromic fixed points: elsewhere `H` acts properly discontinuously.

## Main results

* `Kleinian.Jordan.accPt_of_mem_closure_loxodromicPoints`: the closure has no isolated point.
* `Kleinian.Jordan.accPt_of_mem_frontier`: the frontier.
-/

open Filter Topology Set
open Hyperbolic Kleinian.Deformation Kleinian.Uniformisation Kleinian.SubgroupTranslates
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

variable {H : Subgroup SL(2, ℂ)} [DiscreteTopology H]

/-- A loxodromic element has infinite order. -/
theorem pow_injective_of_loxodromic {h : SL(2, ℂ)}
    (hlox : ¬((h.val.trace ^ 2).im = 0 ∧ 0 ≤ (h.val.trace ^ 2).re ∧ (h.val.trace ^ 2).re ≤ 4)) :
    Function.Injective fun n : ℕ => h ^ n := by
  suffices key : ∀ k : ℕ, 0 < k → h ^ k ≠ 1 by
    have hlt : ∀ m n : ℕ, m < n → h ^ m ≠ h ^ n := fun m n hmn e =>
      key (n - m) (by omega) (by rw [pow_sub h hmn.le, ← e, mul_inv_cancel])
    intro m n e
    rcases lt_trichotomy m n with hmn | hmn | hmn
    · exact absurd e (hlt m n hmn)
    · exact hmn
    · exact absurd e.symm (hlt n m hmn)
  intro k hk e
  -- an eigenvalue
  set t := h.val.trace
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4) two_pos
  set l := (t + s) / 2
  have hl : l * (t - l) = 1 := by simp only [l]; linear_combination (-1 / 4 : ℂ) * hs
  have hl0 : l ≠ 0 := left_ne_zero_of_mul_eq_one hl
  have hdet : (h.val - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [t, Matrix.trace_fin_two] at hl
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero]
    linear_combination det_entries h - hl
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
  have hpow : ∀ n : ℕ, ((h ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = l ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul, hv0, smul_smul, pow_succ]
  have hk' := hpow k
  rw [e, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at hk'
  have hl1 : l ^ k = 1 := smul_left_injective ℂ hv (by simp only [← hk', one_smul])
  refine hlox (trace_sq_mem_of_norm (l := l) ?_ (Complex.norm_eq_one_of_pow_eq_one hl1 hk.ne'))
  rw [eq_comm, ← eq_sub_iff_add_eq']
  exact inv_eq_of_mul_eq_one_right hl

/-- **No isolated points**: in a discrete group preserving no set of one or two points, the
closure of the loxodromic fixed points consists of their accumulation points. -/
theorem accPt_of_mem_closure_loxodromicPoints
    (hH : ∀ u v, ∃ h ∈ H, moebiusAtInfinity h u ∉ ({u, v} : Set (OnePoint ℂ)) ∨
      moebiusAtInfinity h v ∉ ({u, v} : Set (OnePoint ℂ)))
    {x : OnePoint ℂ} (hx : x ∈ closure (loxodromicPoints H)) :
    AccPt x (𝓟 (loxodromicPoints H)) := by
  have hpre : ∀ a ∈ loxodromicPoints H, AccPt a (𝓟 (loxodromicPoints H)) := by
    rintro a ⟨h, hh, hlox, hfix⟩
    have hfixn : ∀ n : ℕ, moebiusAtInfinity (h ^ n) a = a := fun n => by
      induction n with
      | zero => rw [pow_zero, moebiusAtInfinity_one]
      | succ n ih => rw [pow_succ, moebiusAtInfinity_mul, hfix, ih]
    have hesc : Tendsto (fun n : ℕ => h ^ n) atTop (cocompact SL(2, ℂ)) := by
      refine (exists_mem_forall_eq_or_tendsto (Γ := H) fun n : ℕ => pow_mem hh n).resolve_left ?_
      rintro ⟨γ, -, φ, hφ, hc⟩
      exact (hφ Nat.zero_lt_one).ne (pow_injective_of_loxodromic hlox ((hc 0).trans (hc 1).symm))
    obtain ⟨φ, hφ, c, d, hcol, -⟩ := exists_collapsesTo hesc
    by_cases had : a = d
    · -- then the inverses tend to `a`
      have hesc' : Tendsto (fun n => (h ^ φ n)⁻¹) atTop (cocompact SL(2, ℂ)) := by
        refine (exists_mem_forall_eq_or_tendsto (Γ := H)
          fun n => inv_mem (pow_mem hh (φ n))).resolve_left ?_
        rintro ⟨γ, -, ψ, hψ, hc⟩
        exact ((hφ.comp hψ) Nat.zero_lt_one).ne
          (pow_injective_of_loxodromic hlox (inv_injective ((hc 0).trans (hc 1).symm)))
      obtain ⟨ψ, hψ, c', d', hcol', -⟩ := exists_collapsesTo hesc'
      obtain ⟨y, hy⟩ := (Set.toFinite ({c, d'} : Set (OnePoint ℂ))).infinite_compl.nonempty
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
      have h1 : Tendsto (fun n => moebiusAtInfinity (h ^ φ (ψ n))⁻¹ y) atTop (𝓝 d) :=
        Tendsto.comp (g := fun n => moebiusAtInfinity (h ^ φ n)⁻¹ y) (y := atTop)
          (hcol.tendsto_inv_apply hy.1) hψ.tendsto_atTop
      have hdc : d = c' := tendsto_nhds_unique h1 (hcol'.tendsto_apply hy.2)
      rw [had, hdc]
      exact accPt_loxodromicPoints_of_collapsesTo hH
        (fun n => inv_mem (pow_mem hh (φ (ψ n)))) hcol'
    · have hca : a = c := tendsto_nhds_unique tendsto_const_nhds
        ((hcol.tendsto_apply had).congr fun n => hfixn (φ n))
      rw [hca]
      exact accPt_loxodromicPoints_of_collapsesTo hH (fun n => pow_mem hh (φ n)) hcol
  by_cases hxS : x ∈ loxodromicPoints H
  · exact hpre x hxS
  · rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
    rwa [sdiff_singleton_eq_self hxS]

/-- **The frontier.** -/
theorem accPt_of_mem_frontier
    (hH : ∀ u v, ∃ h ∈ H, moebiusAtInfinity h u ∉ ({u, v} : Set (OnePoint ℂ)) ∨
      moebiusAtInfinity h v ∉ ({u, v} : Set (OnePoint ℂ)))
    (hne : (loxodromicPoints H).Nonempty)
    {U K D : Set (OnePoint ℂ)} (hU : IsOpen U) (hout : Uᶜ.Nontrivial)
    (hinv : ∀ h ∈ H, ∀ x, moebiusAtInfinity h x ∈ U ↔ x ∈ U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hcover : ∀ w ∈ U, (∃ h ∈ H, ∃ k ∈ K, moebiusAtInfinity h k = w) ∨ w ∈ D)
    (hstep : ∀ x ∉ U, ∀ w : ℕ → OnePoint ℂ, (∀ n, w n ∈ D) → Tendsto w atTop (𝓝 x) →
      ∃ e : ℕ → ℕ → SL(2, ℂ), (∀ n, Function.Injective fun k => e k n) ∧
        (∀ k n, e k n ∈ H) ∧ ∀ k, Tendsto (fun n => moebiusAtInfinity (e k n) (w n)) atTop (𝓝 x))
    {x : OnePoint ℂ} (hx : x ∈ frontier U) : AccPt x (𝓟 (loxodromicPoints H)) := by
  by_contra hacc
  have hxU : x ∉ U := (hU.frontier_eq ▸ hx).2
  obtain ⟨hxcl, -⟩ := hx
  set Λ := closure (loxodromicPoints H) with hΛ
  have hxΛ : x ∉ Λ := fun h => hacc (accPt_of_mem_closure_loxodromicPoints hH h)
  have hΛinv : ∀ g ∈ H, ∀ y ∈ Λ, moebiusAtInfinity g y ∈ Λ := by
    intro g hg y hy
    refine map_mem_closure (Deformation.moebiusHomeomorph g).continuous hy ?_
    rintro z ⟨l, hl, hlox, hfix⟩
    refine ⟨g * l * g⁻¹, mul_mem (mul_mem hg hl) (inv_mem hg), ?_, ?_⟩
    · rwa [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
    · rw [moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
        moebiusAtInfinity_mul, hfix]
  have hnt : Λ.Nontrivial := by
    obtain ⟨a, ha⟩ := hne
    obtain ⟨y, hy, hya⟩ :=
      accPt_iff_nhds.1 (accPt_of_mem_closure_loxodromicPoints hH (subset_closure ha)) univ univ_mem
    exact ⟨a, subset_closure ha, y, subset_closure hy.2, hya.symm⟩
  obtain ⟨V₀, hV₀, V₁, hV₁, hfin⟩ :=
    exists_finite_setOf_inter (G := H) isClosed_closure hΛinv hnt hxΛ hxΛ
  have := OnePoint.isCountablyGenerated_nhds x
  have := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  obtain ⟨w₀, hw₀⟩ := exists_seq_tendsto (𝓝[U] x)
  obtain ⟨hw₀x, hw₀U⟩ := tendsto_nhdsWithin_iff.1 hw₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 hw₀U
  set w := fun n => w₀ (n + N)
  have hw : Tendsto w atTop (𝓝 x) := hw₀x.comp (tendsto_add_atTop_nat N)
  by_cases hfreq : ∃ᶠ n in atTop, w n ∈ D
  · obtain ⟨φ, hφ, hφD⟩ := extraction_of_frequently_atTop hfreq
    obtain ⟨e, hinj, hmem, hlim⟩ :=
      hstep x hxU (fun n => w (φ n)) hφD (hw.comp hφ.tendsto_atTop)
    -- more elements than the finite set has
    set M := hfin.toFinset.card
    obtain ⟨n, hn, hn'⟩ := (((eventually_all_finset (Finset.range (M + 1))).2 fun k _ =>
      (hlim k).eventually_mem hV₁).and ((hw.comp hφ.tendsto_atTop).eventually_mem hV₀)).exists
    have hle : (Finset.range (M + 1)).card ≤ hfin.toFinset.card :=
      Finset.card_le_card_of_injOn (fun k => e k n)
        (fun k hk => by
          simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
          exact ⟨hmem k n, _, hn', hn k hk⟩)
        (hinj n).injOn
    simp [M] at hle
  · rw [not_frequently] at hfreq
    obtain ⟨N', hN'⟩ := eventually_atTop.1 hfreq
    choose h hhH k hk hhk using fun n =>
      (hcover (w (n + N')) (hN _ (Nat.le_add_left _ _))).resolve_right (hN' _ (Nat.le_add_left _ _))
    have hwx : Tendsto (fun n => moebiusAtInfinity (h n) (k n)) atTop (𝓝 x) :=
      (hw.comp (tendsto_add_atTop_nat N')).congr fun n => (hhk n).symm
    rcases exists_mem_forall_eq_or_tendsto (Γ := H) hhH with ⟨γ, hγ, φ, hφ, hc⟩ | hesc
    · have hKc : IsClosed (moebiusAtInfinity γ '' K) :=
        (hK.image (Deformation.moebiusHomeomorph γ).continuous).isClosed
      obtain ⟨z, hz, he⟩ := hKc.mem_of_tendsto (Tendsto.comp
        (g := fun n => moebiusAtInfinity (h n) (k n)) (y := atTop) hwx hφ.tendsto_atTop)
        (Eventually.of_forall fun n => ⟨k (φ n), hk _, by simp only [Function.comp_apply, hc n]⟩)
      exact hxU (he ▸ (hinv γ hγ z).2 (hKU hz))
    · exact hacc (accPt_loxodromicPoints_of_tendsto hH hU hout hinv hK hKU hhH hesc hk hwx)

end Kleinian.Jordan
