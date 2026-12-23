/-
Smooth families of maps of the half-plane that are equivariant for affine actions.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSum
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrix

/-!
# Families of affine equivariant maps

For a smooth family of cocompact groups of Moebius transformations there is near every parameter a
smooth family of cut-off functions.  Sums over the group with such weights give smooth families of
maps that are equivariant for the affine actions of a smooth family of cocycles.

## Main results

* `FurtherTheory.Faithful.contDiffAt_finsum_moebius`: sums over the group are smooth.
* `FurtherTheory.Faithful.exists_cutoffFamily`: the cut-off functions.
* `FurtherTheory.Faithful.exists_affineFamily`: the equivariant maps.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ι : P → Γ →* SL(2, ℝ)} {q₀ : P} {z₀ : ℂ}

/-- **Sums over the group are smooth** in the parameter and the point, when the terms are smooth and
only the translates in a compact set count. -/
theorem contDiffAt_finsum_moebius {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : IsProperCocompact (ι q₀)) (hι : ∀ γ i j, ContDiffAt ℝ ∞ (fun q => (ι q γ).1 i j) q₀)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ upperHalfPlaneSet) (hz : z₀ ∈ upperHalfPlaneSet)
    {f : Γ → P → ℂ → W} (hf : ∀ γ, ContDiffAt ℝ ∞ (fun p : P × ℂ => f γ p.1 p.2) (q₀, z₀))
    (hs : ∀ᶠ p : P × ℂ in 𝓝 (q₀, z₀), ∀ γ, moebius (ι p.1 γ) p.2 ∉ L → f γ p.1 p.2 = 0) :
    ContDiffAt ℝ ∞ (fun p : P × ℂ => ∑ᶠ γ, f γ p.1 p.2) (q₀, z₀) := by
  obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_subset isOpen_upperHalfPlaneSet hz
  obtain ⟨S, hS⟩ := exists_finset_moebius h (fun γ i j => (hι γ i j).continuousAt) hK hKU hL hLU
  refine (ContDiffAt.sum (s := S) fun γ _ => hf γ).congr_of_eventuallyEq ?_
  filter_upwards [hs, continuousAt_fst.eventually hS,
    continuousAt_snd.eventually (mem_interior_iff_mem_nhds.1 hzK)] with p h1 h2 h3
  exact finsum_eq_sum_of_support_subset _ fun γ hγ => h2 _ h3 γ (by_contra fun hn => hγ (h1 γ hn))

variable {U : Set P} (hU : IsOpen U) (h : ∀ q ∈ U, IsProperCocompact (ι q))
  (hι : ∀ q ∈ U, ∀ γ i j, ContDiffAt ℝ ∞ (fun q => (ι q γ).1 i j) q)

include hU h hι

/-- **A smooth family of cut-off functions** with support in one compact set. -/
theorem exists_cutoffFamily (hq₀ : q₀ ∈ U) :
    ∃ (U' : Set P) (K : Set ℂ) (χ : P → ℂ → ℝ), IsOpen U' ∧ q₀ ∈ U' ∧ U' ⊆ U ∧ IsCompact K ∧
      K ⊆ upperHalfPlaneSet ∧ ContDiffOn ℝ ∞ (Function.uncurry χ) (U' ×ˢ univ) ∧
      ∀ q ∈ U', IsCutoff (ι q) (χ q) ∧ tsupport (χ q) ⊆ K := by
  obtain ⟨M, hM, hMU, hcov⟩ := exists_isCompact_moebius (h q₀ hq₀)
    fun γ i j => (hι q₀ hq₀ γ i j).continuousAt
  obtain ⟨K, hK, hMK, hKU⟩ := exists_compact_between hM isOpen_upperHalfPlaneSet hMU
  obtain ⟨θ, hθs, hθ, hθr⟩ := (isOpen_interior (s := K)).exists_contDiff_support_eq (n := ⊤)
  have hθ0 : ∀ w, 0 ≤ θ w := fun w => (hθr ⟨w, rfl⟩).1
  have hθK : ∀ w, w ∉ K → θ w = 0 := fun w hw => by
    by_contra hn
    exact hw (interior_subset (hθs ▸ hn))
  obtain ⟨U', hU', hU'o, hq₀'⟩ := mem_nhds_iff.1 (hcov.and (hU.mem_nhds hq₀))
  let Θ : P → ℂ → ℝ := fun q z => ∑ᶠ γ, θ (moebius (ι q γ) z)
  have hfin : ∀ q ∈ U', ∀ z ∈ upperHalfPlaneSet,
      (Function.support fun γ => θ (moebius (ι q γ) z)).Finite := fun q hq z hz => by
    obtain ⟨S, hS⟩ := (h q (hU' hq).2).exists_finset (isCompact_singleton (x := z)) (by simpa) hK
      hKU
    exact S.finite_toSet.subset fun γ hγ => hS z rfl γ (by_contra fun hn => hγ (hθK _ hn))
  have hpos : ∀ q ∈ U', ∀ z ∈ upperHalfPlaneSet, 0 < Θ q z := fun q hq z hz => by
    obtain ⟨γ, hγ⟩ := (hU' hq).1.2 z hz
    have hne : θ (moebius (ι q γ) z) ≠ 0 := by
      rw [← Function.mem_support, hθs]; exact hMK hγ
    exact finsum_pos (fun δ => hθ0 _) ⟨γ, lt_of_le_of_ne (hθ0 _) hne.symm⟩ (hfin q hq z hz)
  have hinv : ∀ q, ∀ z ∈ upperHalfPlaneSet, ∀ δ, Θ q (moebius (ι q δ) z) = Θ q z :=
    fun q z hz δ => finsum_eq_of_bijective (· * δ) (Group.mulRight_bijective δ) fun γ => by
      rw [map_mul, moebius_mul _ _ hz]
  have hsm : ∀ q ∈ U', ∀ z, ContDiffAt ℝ ∞ (fun p : P × ℂ => θ p.2 / Θ p.1 p.2) (q, z) := by
    intro q hq z
    by_cases hz : z ∈ K
    · refine (hθ.contDiffAt.comp (q, z) contDiffAt_snd).div ?_ (hpos q hq z (hKU hz)).ne'
      refine contDiffAt_finsum_moebius (f := fun γ q z => θ (moebius (ι q γ) z)) (h q (hU' hq).2)
        (hι q (hU' hq).2) hK hKU (hKU hz) (fun γ => ?_)
        (Eventually.of_forall fun p γ hn => hθK _ hn)
      exact hθ.contDiffAt.comp (q, z) (contDiffAt_moebius_param (hι q (hU' hq).2 γ) (hKU hz)).1
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually (hK.isClosed.isOpen_compl.mem_nhds hz)] with p hp
      rw [hθK p.2 hp, zero_div]
  have hts : ∀ q, tsupport (fun z => θ z / Θ q z) ⊆ K := fun q =>
    closure_minimal (fun z hz => by_contra fun hn => hz (by simp [hθK z hn])) hK.isClosed
  refine ⟨U', K, fun q z => θ z / Θ q z, hU'o, hq₀', fun q hq => (hU' hq).2, hK, hKU,
    fun p hp => (hsm p.1 hp.1 p.2).contDiffWithinAt, fun q hq => ⟨⟨
      contDiff_iff_contDiffAt.2 fun z => (hsm q hq z).comp z (f := fun w => (q, w)) (by fun_prop),
      hK.of_isClosed_subset (isClosed_tsupport _) (hts q), (hts q).trans hKU, fun z => ?_,
      fun z hz => ?_⟩, hts q⟩⟩
  · exact div_nonneg (hθ0 z) (finsum_nonneg fun γ => hθ0 _)
  · have e : ∀ γ, ((θ (moebius (ι q γ) z) / Θ q (moebius (ι q γ) z) : ℝ) : ℂ) =
        ((θ (moebius (ι q γ) z) * (Θ q z)⁻¹ : ℝ) : ℂ) := fun γ => by
      rw [hinv q z hz, div_eq_mul_inv]
    rw [periodize, finsum_congr e]
    have h1 : ∑ᶠ γ, θ (moebius (ι q γ) z) * (Θ q z)⁻¹ = 1 := by
      rw [← finsum_mul, mul_inv_cancel₀ (hpos q hq z hz).ne']
    have h2 := ofRealHom.toAddMonoidHom.map_finsum
      (f := fun γ => θ (moebius (ι q γ) z) * (Θ q z)⁻¹)
      ((hfin q hq z hz).subset (Function.support_mul_subset_left _ _))
    exact h2.symm.trans (by rw [h1]; exact ofReal_one)

/-- **A smooth family of affine equivariant maps** for a smooth family of cocycles. -/
theorem exists_affineFamily {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)} {c : P → Γ → V}
    (hc : ∀ q ∈ U, ∀ γ, ContDiffAt ℝ ∞ (fun q => c q γ) q)
    (hcc : ∀ q ∈ U, ∀ γ δ, c q (γ * δ) = c q γ + R q γ (c q δ)) (hq₀ : q₀ ∈ U) :
    ∃ (U' : Set P) (Φ : P → ℂ → V), IsOpen U' ∧ q₀ ∈ U' ∧ U' ⊆ U ∧
      ContDiffOn ℝ ∞ (Function.uncurry Φ) (U' ×ˢ upperHalfPlaneSet) ∧
      ∀ q ∈ U', IsAffineEquivariant (ι q) (R q) (c q) (Φ q) := by
  obtain ⟨U', K, χ, hU', hq₀', hU'U, hK, hKU, hχ, hχ'⟩ := exists_cutoffFamily hU h hι hq₀
  have h0 : ∀ q ∈ U', ∀ z ∉ K, χ q z = 0 := fun q hq z hz =>
    image_eq_zero_of_notMem_tsupport fun hn => hz ((hχ' q hq).2 hn)
  refine ⟨U', fun q z => ∑ᶠ γ, χ q (moebius (ι q γ) z) • c q γ⁻¹, hU', hq₀', hU'U, fun p hp => ?_,
    fun q hq δ z hz => ?_⟩
  · have hq := hU'U hp.1
    refine (contDiffAt_finsum_moebius (f := fun γ q z => χ q (moebius (ι q γ) z) • c q γ⁻¹)
      (h _ hq) (hι _ hq) hK hKU hp.2 (fun γ => ?_) ?_).contDiffWithinAt
    · refine ContDiffAt.smul (f := fun p : P × ℂ => χ p.1 (moebius (ι p.1 γ) p.2)) ?_
        ((hc _ hq γ⁻¹).comp p contDiffAt_fst)
      exact ContDiffAt.comp (g := Function.uncurry χ)
        (f := fun p : P × ℂ => (p.1, moebius (ι p.1 γ) p.2)) p
        (hχ.contDiffAt ((hU'.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ _⟩))
        (contDiffAt_fst.prodMk (contDiffAt_moebius_param (hι _ hq γ) hp.2).1)
    · filter_upwards [continuousAt_fst.eventually (hU'.mem_nhds hp.1)] with r hr γ hγ
      rw [h0 _ hr _ hγ, zero_smul]
  · obtain ⟨S, hS⟩ := (h q (hU'U hq)).exists_finset (isCompact_singleton (x := z)) (by simpa) hK
      hKU
    have hsum := (hχ' q hq).1.finsum_smul (h q (hU'U hq)) hz (c q δ)
    have hfin : ∀ v : Γ → V, (Function.support fun γ => χ q (moebius (ι q γ) z) • v γ).Finite :=
      fun v => S.finite_toSet.subset fun γ hγ => hS z rfl γ (by_contra fun hn => hγ (by
        simp only [h0 q hq _ hn, zero_smul]))
    have e : ∑ᶠ γ, χ q (moebius (ι q γ) (moebius (ι q δ) z)) • c q γ⁻¹ =
        ∑ᶠ γ, (χ q (moebius (ι q γ) z) • c q δ + χ q (moebius (ι q γ) z) • R q δ (c q γ⁻¹)) :=
      finsum_eq_of_bijective (· * δ) (Group.mulRight_bijective δ) fun γ => by
        rw [map_mul, moebius_mul _ _ hz, ← smul_add, ← hcc q (hU'U hq), mul_inv_rev,
          mul_inv_cancel_left]
    beta_reduce
    rw [e, finsum_add_distrib (hfin _) (hfin _), hsum]
    congr 1
    refine Eq.trans (finsum_congr fun γ => ?_) (AddMonoidHom.map_finsum
      (R q δ).toLinearEquiv.toLinearMap.toAddMonoidHom (hfin fun γ => c q γ⁻¹)).symm
    exact ((R q δ).toLinearEquiv.toLinearMap.map_smul_of_tower _ _).symm

end FurtherTheory.Faithful
