/-
The stabiliser of a component preserves no pair of points.
-/
import Canon.Lemmas.Kleinian.Jordan.FrontierPoints

/-!
# No invariant pair

A discrete group fixing a point either fixes a second one or moves the plane beside it by
isometries, so a discrete group preserving a set of one or two points acts properly
discontinuously off such a set.  If translates of a compact set and of cusp half-planes cover an
invariant open set with exterior points, this would put the frontier into that set, which cannot
separate the sphere.  So the group preserves no such set.

## Main results

* `Kleinian.Jordan.forall_norm_eq_one_or_exists_fixed`: discrete groups fixing `∞`.
* `Kleinian.Jordan.exists_notMem_pair_of_cover`: no invariant pair.
-/

open Filter Topology Set
open Hyperbolic Kleinian.Uniformisation Kleinian.SubgroupTranslates
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

variable {H : Subgroup SL(2, ℂ)} [DiscreteTopology H]

/-- A discrete group fixing `g ∞` consists of isometries of the plane in the coordinates `g`, or
fixes a second point. -/
theorem forall_norm_eq_one_or_exists_fixed {g : SL(2, ℂ)}
    (hfix : ∀ h ∈ H, moebiusAtInfinity h (moebiusAtInfinity g ∞) = moebiusAtInfinity g ∞) :
    (∀ h ∈ H, ‖(g⁻¹ * h * g) 0 0‖ = 1) ∨
      ∃ a : ℂ, ∀ h ∈ H, moebiusAtInfinity h (moebiusAtInfinity g a) = moebiusAtInfinity g a := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨h, hh, hne⟩, hmove⟩ := hcon
  have hup : ∀ k ∈ H, (g⁻¹ * k * g) 1 0 = 0 := fun k hk => by
    rw [← moebiusAtInfinity_infty_iff, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hfix k hk,
      moebiusAtInfinity_inv_apply]
  have hnopar : ∀ τ ∈ H, ¬(τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := fun τ hτ hpar =>
    hne (norm_apply_zero_zero_eq_one hτ hh hpar (hfix τ hτ) (hfix h hh))
  set d := g⁻¹ * h * g with hd
  have d10 : d 1 0 = 0 := hup h hh
  have hd2 : d 0 0 ^ 2 ≠ 1 := fun e => hne (by
    rcases sq_eq_one_iff.1 e with e | e <;> simp [e])
  set a := d 0 0 * d 0 1 / (1 - d 0 0 ^ 2)
  have hd2' : 1 - d 0 0 ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hd2)
  obtain ⟨k, hk, hka⟩ := hmove a
  set e := g⁻¹ * k * g with he
  have e10 : e 1 0 = 0 := hup k hk
  -- the commutator is trivial
  set c := d * e * d⁻¹ * e⁻¹ with hc
  have hcH : h * k * h⁻¹ * k⁻¹ ∈ H := mul_mem (mul_mem (mul_mem hh hk) (inv_mem hh)) (inv_mem hk)
  have hcc : c = g⁻¹ * (h * k * h⁻¹ * k⁻¹) * g := by rw [hc, hd, he]; group
  have dd := diag_mul_eq_one_of_lower_left_eq_zero d d10
  have ee := diag_mul_eq_one_of_lower_left_eq_zero e e10
  have c00 : c 0 0 = 1 ∧ c 1 1 = 1 ∧ c 1 0 = 0 := by
    simp only [hc, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp [d10, e10]
    constructor <;> linear_combination (e 0 0 * e 1 1) * dd + ee
  have c01 : c 0 1 = 0 := by
    by_contra hb
    refine hnopar _ hcH ((isParabolic_conj_iff' g _).1 ?_)
    rw [← hcc]
    exact (Matrix.isParabolic_iff_of_upperTriangular c00.2.2).2 ⟨c00.1.trans c00.2.1.symm, hb⟩
  have hc1 : c = 1 := Matrix.SpecialLinearGroup.ext _ _ fun i j => by
    fin_cases i <;> fin_cases j <;> simp [c00.1, c00.2.1, c00.2.2, c01]
  have hcomm : d * e = e * d := by
    have := congrArg (· * e * d) hc1
    simpa [hc, mul_assoc] using this
  -- so the second fixed point of `d` is fixed by `e`
  have hda : moebiusAtInfinity d (a : OnePoint ℂ) = (a : OnePoint ℂ) := by
    rw [moebiusAtInfinity_coe_of_upper d10, OnePoint.coe_eq_coe]
    simp only [a]
    field_simp
    ring
  have h1 : moebiusAtInfinity d (moebiusAtInfinity e (a : OnePoint ℂ)) =
      moebiusAtInfinity e (a : OnePoint ℂ) := by
    rw [← moebiusAtInfinity_mul, hcomm, moebiusAtInfinity_mul, hda]
  rw [moebiusAtInfinity_coe_of_upper e10, moebiusAtInfinity_coe_of_upper d10,
    OnePoint.coe_eq_coe] at h1
  refine hka ?_
  rw [← moebiusAtInfinity_mul, show k * g = g * e by rw [he]; group, moebiusAtInfinity_mul,
    moebiusAtInfinity_coe_of_upper e10]
  congr 2
  show _ = d 0 0 * d 0 1 / (1 - d 0 0 ^ 2)
  rw [eq_div_iff hd2']
  linear_combination -h1

/-- **Proper discontinuity**: a discrete group preserving a set of one or two points acts properly
discontinuously off an invariant set of one or two points. -/
theorem exists_invariant_pair_properlyDiscontinuous {u v : OnePoint ℂ}
    (hpair : ∀ h ∈ H, moebiusAtInfinity h u ∈ ({u, v} : Set (OnePoint ℂ)) ∧
      moebiusAtInfinity h v ∈ ({u, v} : Set (OnePoint ℂ))) :
    ∃ Λ : Set (OnePoint ℂ), Λ.Finite ∧ (∀ h ∈ H, ∀ x ∈ Λ, moebiusAtInfinity h x ∈ Λ) ∧
      ∀ p ∉ Λ, ∀ q ∉ Λ,
        ∃ V ∈ 𝓝 p, ∃ V' ∈ 𝓝 q, {h ∈ H | ∃ y ∈ V, moebiusAtInfinity h y ∈ V'}.Finite := by
  have htwo : ∀ a b : OnePoint ℂ, a ≠ b → (∀ h ∈ H, moebiusAtInfinity h a ∈ ({a, b} : Set _) ∧
      moebiusAtInfinity h b ∈ ({a, b} : Set _)) →
      ∃ Λ : Set (OnePoint ℂ), Λ.Finite ∧ (∀ h ∈ H, ∀ x ∈ Λ, moebiusAtInfinity h x ∈ Λ) ∧
        ∀ p ∉ Λ, ∀ q ∉ Λ,
          ∃ V ∈ 𝓝 p, ∃ V' ∈ 𝓝 q, {h ∈ H | ∃ y ∈ V, moebiusAtInfinity h y ∈ V'}.Finite :=
    fun a b hab hinv => by
    have hinv' : ∀ h ∈ H, ∀ x ∈ ({a, b} : Set (OnePoint ℂ)),
        moebiusAtInfinity h x ∈ ({a, b} : Set (OnePoint ℂ)) := by
      rintro h hh x (rfl | rfl)
      exacts [(hinv h hh).1, (hinv h hh).2]
    exact ⟨_, Set.toFinite _, hinv', fun p hp q hq => exists_finite_setOf_inter (G := H)
      (Set.toFinite _).isClosed hinv' ⟨a, mem_insert _ _, b, Or.inr rfl, hab⟩ hp hq⟩
  rcases eq_or_ne u v with rfl | huv
  swap
  · exact htwo u v huv hpair
  obtain ⟨g, rfl⟩ := exists_moebiusAtInfinity_infty_eq u
  have hfix : ∀ h ∈ H, moebiusAtInfinity h (moebiusAtInfinity g ∞) = moebiusAtInfinity g ∞ :=
    fun h hh => by
    have := (hpair h hh).1
    rwa [insert_eq_of_mem (mem_singleton _), mem_singleton_iff] at this
  rcases forall_norm_eq_one_or_exists_fixed hfix with hunit | ⟨a, ha⟩
  swap
  · refine htwo _ _ (fun e => OnePoint.infty_ne_coe a
      ((Deformation.moebiusHomeomorph g).injective e)) fun h hh => ⟨?_, ?_⟩
    · exact Or.inl (hfix h hh)
    · exact Or.inr (ha h hh)
  refine ⟨{moebiusAtInfinity g ∞}, finite_singleton _, fun h hh x hx => ?_, fun p hp q hq => ?_⟩
  · rw [mem_singleton_iff.1 hx]
    exact hfix h hh
  obtain ⟨p', hp'⟩ := (Deformation.moebiusHomeomorph g).surjective p
  obtain ⟨q', hq'⟩ := (Deformation.moebiusHomeomorph g).surjective q
  subst hp' hq'
  induction p' using OnePoint.rec with
  | infty => exact absurd rfl hp
  | coe z =>
    induction q' using OnePoint.rec with
    | infty => exact absurd rfl hq
    | coe w =>
      set R := ‖z‖ + ‖w‖ + 3
      set N : ℝ := ∑ i, ∑ j, ‖g i j‖
      set N' : ℝ := ∑ i, ∑ j, ‖g⁻¹ i j‖
      refine ⟨_, (Deformation.moebiusHomeomorph g).isOpenMap.image_mem_nhds
          (OnePoint.isOpenMap_coe.image_mem_nhds (Metric.ball_mem_nhds z one_pos)),
        _, (Deformation.moebiusHomeomorph g).isOpenMap.image_mem_nhds
          (OnePoint.isOpenMap_coe.image_mem_nhds (Metric.ball_mem_nhds w one_pos)),
        finite_of_bounded (G := H) (fun h hh => hh.1) (C := N * R * N') ?_⟩
      rintro h ⟨hh, y, ⟨_, ⟨y', hy', rfl⟩, rfl⟩, _, ⟨w', hw', rfl⟩, e⟩ i j
      set d := g⁻¹ * h * g with hd
      have d10 : d 1 0 = 0 := by
        rw [← moebiusAtInfinity_infty_iff, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
          hfix h hh, moebiusAtInfinity_inv_apply]
      have hd0 := hunit h hh
      have e' : d 0 0 ^ 2 * y' + d 0 0 * d 0 1 = w' := by
        rw [← OnePoint.coe_eq_coe, ← moebiusAtInfinity_coe_of_upper d10, hd, moebiusAtInfinity_mul,
          moebiusAtInfinity_mul]
        simp only [Deformation.moebiusHomeomorph_apply] at e
        rw [← e, moebiusAtInfinity_inv_apply]
      have hy1 : ‖y'‖ ≤ ‖z‖ + 1 := (norm_le_norm_add_norm_sub' y' z).trans (by
        have : ‖y' - z‖ < 1 := by simpa [dist_eq_norm] using hy'
        linarith)
      have hw1 : ‖w'‖ ≤ ‖w‖ + 1 := (norm_le_norm_add_norm_sub' w' w).trans (by
        have : ‖w' - w‖ < 1 := by simpa [dist_eq_norm] using hw'
        linarith)
      have hd1 : ‖d 0 1‖ ≤ R := by
        have h1 : ‖d 0 0 * d 0 1‖ ≤ ‖w'‖ + ‖d 0 0 ^ 2 * y'‖ := by
          rw [show d 0 0 * d 0 1 = w' - d 0 0 ^ 2 * y' by rw [← e']; ring]
          exact norm_sub_le _ _
        rw [norm_mul, norm_mul, norm_pow, hd0, one_pow, one_mul, one_mul] at h1
        linarith
      have hd11 : ‖d 1 1‖ = 1 := by
        have := congrArg norm (diag_mul_eq_one_of_lower_left_eq_zero d d10)
        rwa [norm_mul, hd0, one_mul, norm_one] at this
      have hR : 1 ≤ R := by
        have := norm_nonneg z; have := norm_nonneg w
        simp only [R]; linarith
      have hdle : ∀ a b, ‖d a b‖ ≤ R := fun a b => by
        fin_cases a <;> fin_cases b
        exacts [hd0.le.trans hR, hd1, by simp [d10]; linarith, hd11.le.trans hR]
      have eh : h = g * d * g⁻¹ := by rw [hd]; group
      have hsum : ∀ (A : SL(2, ℂ)) (a b : Fin 2), ‖A a b‖ ≤ ∑ i, ∑ j, ‖A i j‖ := fun A a b =>
        (Finset.single_le_sum (fun j _ => norm_nonneg (A a j)) (Finset.mem_univ b)).trans
          (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (A i j))
            (Finset.mem_univ a))
      rw [eh, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ b, ‖(g.val * d.val) i b * g⁻¹.val b j‖
          ≤ ∑ b, (∑ a, ‖g i a‖ * R) * ‖g⁻¹ b j‖ := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [norm_mul, Matrix.mul_apply]
            refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun a _ => ?_)) (norm_nonneg _)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hdle a b) (norm_nonneg _)
        _ = (∑ a, ‖g i a‖) * R * ∑ b, ‖g⁻¹ b j‖ := by
            rw [← Finset.sum_mul, Finset.mul_sum]
        _ ≤ N * R * N' := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by linarith)) ?_
              (Finset.sum_nonneg fun b _ => norm_nonneg _) ?_
            · exact Finset.single_le_sum (f := fun i => ∑ a, ‖g i a‖)
                (fun i _ => Finset.sum_nonneg fun a _ => norm_nonneg _) (Finset.mem_univ i)
            · exact Finset.sum_le_sum fun b _ =>
                Finset.single_le_sum (fun k _ => norm_nonneg (g⁻¹ b k)) (Finset.mem_univ j)
            · exact mul_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
                norm_nonneg _) (by linarith)

/-- Finitely many points do not separate the sphere. -/
theorem isPreconnected_compl_of_finite {Λ : Set (OnePoint ℂ)} (hΛ : Λ.Finite) :
    IsPreconnected Λᶜ := by
  have hS : IsPreconnected (((↑) ⁻¹' Λ)ᶜ : Set ℂ) :=
    ((hΛ.preimage OnePoint.coe_injective.injOn).countable.isConnected_compl_of_one_lt_rank
      (by simp)).isPreconnected
  refine (hS.image _ OnePoint.continuous_coe.continuousOn).subset_closure
    (by rintro _ ⟨z, hz, rfl⟩; exact hz) fun x hx => mem_closure_iff.2 fun O hO hxO => ?_
  obtain ⟨_, hz, z, rfl⟩ := mem_closure_iff.1 (OnePoint.denseRange_coe x)
    (O \ Λ) (hO.sdiff hΛ.isClosed) ⟨hxO, hx⟩
  exact ⟨z, hz.1, z, hz.2, rfl⟩

/-- **No invariant pair**: a discrete group whose translates of a compact set and of cusp
half-planes cover an invariant open set with exterior points preserves no set of one or two
points. -/
theorem exists_notMem_pair_of_cover {U K : Set (OnePoint ℂ)} {κ : Type*} {M τ : κ → SL(2, ℂ)}
    {Y : ℝ} (hU : IsOpen U) (hne : U.Nonempty) (hext : (closure U)ᶜ.Nonempty)
    (hfront : (frontier U).Nontrivial)
    (hinv : ∀ h ∈ H, ∀ x, moebiusAtInfinity h x ∈ U ↔ x ∈ U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hY : 0 < Y)
    (hτ : ∀ j, τ j ∈ H ∧ ∀ z : ℂ, moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) z) =
      moebiusAtInfinity (M j) ((z + 1 : ℂ) : OnePoint ℂ))
    (hMU : ∀ j (z : ℂ), 0 < z.im → moebiusAtInfinity (M j) z ∈ U)
    (hcover : ∀ w ∈ U, ∃ h ∈ H, moebiusAtInfinity h w ∈ K ∨
      ∃ j, ∃ z : ℂ, Y ≤ z.im ∧ moebiusAtInfinity h w = moebiusAtInfinity (M j) z)
    (u v : OnePoint ℂ) :
    ∃ h ∈ H, moebiusAtInfinity h u ∉ ({u, v} : Set (OnePoint ℂ)) ∨
      moebiusAtInfinity h v ∉ ({u, v} : Set (OnePoint ℂ)) := by
  by_contra! hcon
  obtain ⟨Λ, hΛ, hΛinv, hprop⟩ := exists_invariant_pair_properlyDiscontinuous hcon
  have hout : Uᶜ.Nontrivial := hfront.mono fun x hx => by
    rw [hU.frontier_eq] at hx
    exact hx.2
  -- the set is outside
  have hdisj : ∀ a ∈ Λ, a ∉ U := by
    intro a ha haU
    have hinf := infinite_of_cover hU hfront.nonempty hinv hK hKU hτ hcover
    set e := hinf.natEmbedding _
    have hesc : Tendsto (fun n => (e n : SL(2, ℂ))) atTop (cocompact SL(2, ℂ)) := by
      refine (exists_mem_forall_eq_or_tendsto (Γ := H) fun n => (e n).2).resolve_left ?_
      rintro ⟨γ, -, ψ, hψ, hc⟩
      exact (hψ Nat.zero_lt_one).ne (e.injective (Subtype.ext ((hc 0).trans (hc 1).symm)))
    obtain ⟨ψ, -, c, d, hcol, -⟩ := exists_collapsesTo hesc
    replace hcol : CollapsesTo (fun n => (e (ψ n) : SL(2, ℂ))) c d := hcol
    have hinv' : ∀ n y, moebiusAtInfinity (e (ψ n) : SL(2, ℂ)) y ∈ U ↔ y ∈ U :=
      fun n => hinv _ (e (ψ n)).2
    refine hcol.attracting_notMem hU hout hinv' ((hΛ.inter_of_left U).isClosed.mem_of_tendsto
      (hcol.tendsto_apply fun h => hcol.repelling_notMem hU hout hinv' (h ▸ haU))
      (Eventually.of_forall fun n => ⟨hΛinv _ (e (ψ n)).2 a ha, (hinv' n a).2 haU⟩)).2
  have : FirstCountableTopology (OnePoint ℂ) := ⟨OnePoint.isCountablyGenerated_nhds⟩
  -- the frontier lies in the set
  have hsub : frontier U ⊆ Λ := by
    intro x hx
    by_contra hxΛ
    rw [hU.frontier_eq] at hx
    obtain ⟨hxcl, hxU⟩ := hx
    have := OnePoint.isCountablyGenerated_nhds x
    have := mem_closure_iff_nhdsWithin_neBot.1 hxcl
    obtain ⟨w₀, hw₀⟩ := exists_seq_tendsto (𝓝[U] x)
    obtain ⟨hw₀x, hw₀U⟩ := tendsto_nhdsWithin_iff.1 hw₀
    obtain ⟨N, hN⟩ := eventually_atTop.1 hw₀U
    set w := fun n => w₀ (n + N)
    have hw : Tendsto w atTop (𝓝 x) := hw₀x.comp (tendsto_add_atTop_nat N)
    by_cases hfreq : ∃ᶠ n in atTop, ∃ h ∈ H, ∃ j, ∃ z : ℂ, Y ≤ z.im ∧
        moebiusAtInfinity h (w n) = moebiusAtInfinity (M j) z
    · obtain ⟨φ, hφ, hφD⟩ := extraction_of_frequently_atTop hfreq
      obtain ⟨e, hinj, hmem, hlim⟩ := exists_moved_of_cusps hout hinv M τ hY hτ hMU hxU hφD
        (hw.comp hφ.tendsto_atTop)
      obtain ⟨V, hV, V', hV', hfin⟩ := hprop x hxΛ x hxΛ
      obtain ⟨n, hn, hn'⟩ := (((eventually_all_finset (Finset.range (hfin.toFinset.card + 1))).2
        fun k _ => (hlim k).eventually_mem hV').and
          ((hw.comp hφ.tendsto_atTop).eventually_mem hV)).exists
      have hle : (Finset.range (hfin.toFinset.card + 1)).card ≤ hfin.toFinset.card :=
        Finset.card_le_card_of_injOn (fun k => e k n)
          (fun k hk => by
            simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq]
            exact ⟨hmem k n, _, hn', hn k hk⟩)
          (hinj n).injOn
      simp at hle
    · rw [not_frequently] at hfreq
      obtain ⟨N', hN'⟩ := eventually_atTop.1 hfreq
      choose h hhH hc using fun n => hcover (w (n + N')) (hN _ (Nat.le_add_left _ _))
      have hk : ∀ n, moebiusAtInfinity (h n) (w (n + N')) ∈ K := fun n =>
        (hc n).resolve_right fun hD => hN' _ (Nat.le_add_left _ _) ⟨h n, hhH n, hD⟩
      obtain ⟨k, hkK, φ, hφ, hlim⟩ := hK.tendsto_subseq hk
      obtain ⟨V, hV, V', hV', hfin⟩ := hprop x hxΛ k fun hkΛ => hdisj k hkΛ (hKU hkK)
      have hwn : Tendsto (fun n => w (φ n + N')) atTop (𝓝 x) :=
        hw.comp ((tendsto_add_atTop_nat N').comp hφ.tendsto_atTop)
      have hev : ∀ᶠ n in atTop, h (φ n) ∈ hfin.toFinset := by
        filter_upwards [hwn.eventually_mem hV, hlim.eventually_mem hV'] with n h1 h2
        exact hfin.mem_toFinset.2 ⟨hhH _, _, h1, h2⟩
      obtain ⟨γ, hγ, hfr⟩ : ∃ γ ∈ hfin.toFinset, ∃ᶠ n in atTop, h (φ n) = γ := by
        by_contra! hall
        exact ((eventually_all_finset _).2 hall |>.and hev).exists.elim fun n hn => hn.1 _ hn.2 rfl
      obtain ⟨χ, hχ, hχγ⟩ := extraction_of_frequently_atTop hfr
      have he : k = moebiusAtInfinity γ x := tendsto_nhds_unique (hlim.comp hχ.tendsto_atTop)
        (((Deformation.moebiusHomeomorph γ).continuous.tendsto x).comp
          (hwn.comp hχ.tendsto_atTop) |>.congr fun n => by simp [hχγ n, Deformation.moebiusHomeomorph_apply])
      exact hxU ((hinv γ (hfin.mem_toFinset.1 hγ).1 x).1 (he ▸ hKU hkK))
  -- a finite set does not separate
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := hext
  have hcl := isPreconnected_compl_of_finite hΛ
  have hmeet : ∀ O : Set (OnePoint ℂ), IsOpen O → O.Nonempty → (Λᶜ ∩ O).Nonempty := by
    intro O hO ⟨o, ho⟩
    obtain ⟨z, hz⟩ : (((↑) : ℂ → OnePoint ℂ) ⁻¹' O).Nonempty :=
      OnePoint.denseRange_coe.exists_mem_open hO ⟨o, ho⟩
    obtain ⟨z', hz'O, hz'⟩ := ((hΛ.preimage
      OnePoint.coe_injective.injOn).countable.dense_compl ℝ).inter_open_nonempty _
        (hO.preimage OnePoint.continuous_coe) ⟨z, hz⟩
    exact ⟨z', hz', hz'O⟩
  obtain ⟨z, hz, hzU, hzE⟩ := hcl U (closure U)ᶜ hU isClosed_closure.isOpen_compl
    (fun z hz => (em (z ∈ U)).imp_right fun hzU hzcl =>
      hz (hsub (by rw [hU.frontier_eq]; exact ⟨hzcl, hzU⟩)))
    (hmeet U hU ⟨a, ha⟩) (hmeet _ isClosed_closure.isOpen_compl ⟨b, hb⟩)
  exact hzE (subset_closure hzU)

end Kleinian.Jordan

end
