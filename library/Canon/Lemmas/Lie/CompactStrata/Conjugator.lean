/-
Continuous conjugators near an element of a simply connected compact form.
-/
import Canon.Lemmas.Lie.CompactStrata.Strata
import Canon.Lemmas.Lie.MatrixGroup.Transversal

/-!
# Continuous conjugators

Near an element `g₀` of a simply connected compact form the roots integral at the point of the
alcove are among those of `g₀`, so all conjugators of an element into the alcove lie in one coset of
the centraliser of the point of `g₀`, and this coset has a representative depending continuously on
the element.

## Main results

* `LieStrata.IsCompactFrame.eventually_integral_of_integral`: the integral roots near a point.
* `LieStrata.IsCompactFrame.exists_continuousOn_conjugator`: the continuous representative.
-/

open NormedSpace Module LieAlgebra Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)}
  {τ : L →ₛₗ[starRingEnd ℂ] L} [IsKilling ℂ L] [FiniteDimensional ℂ L]

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)
include hF

omit hF [DecidableEq ι] [Fintype n] [DecidableEq n] [IsKilling ℂ L] in
/-- Near a point only the roots integral at it take integral values. -/
theorem eventually_integral_of_integral (x₀ : ι → ℝ) : ∀ᶠ x in 𝓝 x₀,
    ∀ α ∈ rootForms b, (∃ k : ℤ, α x = k) → ∃ k : ℤ, α x₀ = k := by
  rw [eventually_all_finset]
  intro α _
  by_cases h : ∃ k : ℤ, α x₀ = k
  · exact Eventually.of_forall fun _ _ => h
  · have hc : IsClosed (α ⁻¹' Set.range ((↑) : ℤ → ℝ)) :=
      Int.isClosedEmbedding_coe_real.isClosed_range.preimage α.continuous_of_finiteDimensional
    filter_upwards [hc.isOpen_compl.mem_nhds fun ⟨k, hk⟩ => h ⟨k, hk.symm⟩] with x hx
    exact fun ⟨k, hk⟩ => absurd ⟨k, hk.symm⟩ hx

/-- **Continuous conjugators.**  Near an element the conjugators into the alcove lie, modulo the
centraliser of the point of that element, in the cosets of a continuous family. -/
theorem exists_continuousOn_conjugator (g₀ : G) :
    ∃ U : Set G, IsOpen U ∧ g₀ ∈ U ∧ ∃ κ : G → G, ContinuousOn κ U ∧ ∀ g ∈ U,
      (∀ α ∈ rootForms b, (∃ k : ℤ, α (hF.alcovePoint g) = k) →
        ∃ k : ℤ, α (hF.alcovePoint g₀) = k) ∧
      ∀ k : G, hF.orbitMap (k, hF.alcovePoint g) = g →
        (κ g : Matrix n n ℂ).adjugate * k ∈
          centralizerComponent φ τ (torusPoint b φ (hF.alcovePoint g₀)) := by
  classical
  have : CompactSpace G := isCompact_iff_compactSpace.1 hF.isCompactForm.isCompact
  have hGc : IsClosed (G : Set (Matrix n n ℂ)) := hF.isCompactForm.isCompact.isClosed
  set x₀ := hF.alcovePoint g₀ with hx₀def
  set C := centralizerComponent φ τ (torusPoint b φ x₀) with hCdef
  have hCG : C ≤ G := hF.centralizerComponent_le _
  have hCc : IsClosed (C : Set (Matrix n n ℂ)) :=
    (hF.isCompact_centralizerComponent _).isClosed
  obtain ⟨K, hKc, hKG, hcover, huniq⟩ := Gauge.exists_isCompact_transversal hGc
    hF.isCompactForm.exists_inv hCc (fun g hg =>
      ⟨_, hF.adjugate_mem_centralizerComponent hg, hF.mul_adjugate (hCG hg)⟩) hCG
  obtain ⟨V, hV, hVo, h1V⟩ := _root_.mem_nhds_iff.1 hcover
  obtain ⟨k₀', hk₀, hk₀g⟩ := hF.exists_conj_alcovePoint g₀
  let k₀ : G := ⟨k₀', hk₀⟩
  have hconj : ∀ g : G, ∃ k : G, hF.orbitMap (k, hF.alcovePoint g) = g := fun g => by
    obtain ⟨k, hk, h⟩ := hF.exists_conj_alcovePoint g
    exact ⟨⟨k, hk⟩, Subtype.ext h⟩
  -- the conjugators whose coset is near that of `k₀`
  let N : Set G := ⋃ c : C, (fun k : G => k₀'.adjugate * (k : Matrix n n ℂ) * c) ⁻¹' V
  have hN : IsOpen N := isOpen_iUnion fun c =>
    hVo.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  have hgraph : IsClosed {p : G × G | hF.orbitMap (p.2, hF.alcovePoint p.1) = p.1} :=
    isClosed_eq (hF.continuous_orbitMap.comp
      (continuous_snd.prodMk (hF.continuous_alcovePoint.comp continuous_fst))) continuous_fst
  have hnear : ∀ᶠ g in 𝓝 g₀, ∀ k : G, hF.orbitMap (k, hF.alcovePoint g) = g → k ∈ N := by
    have hbad := isClosedMap_fst_of_compactSpace _
      (hgraph.inter (hN.isClosed_compl.preimage (continuous_snd (X := G) (Y := G))))
    have hnot : g₀ ∉ Prod.fst '' ({p : G × G | hF.orbitMap (p.2, hF.alcovePoint p.1) = p.1} ∩
        Prod.snd ⁻¹' Nᶜ) := by
      rintro ⟨⟨g, k⟩, ⟨hgk, hkN⟩, rfl⟩
      have hmem := ((hF.orbitMap_eq_iff (hF.alcovePoint_mem _) (hF.alcovePoint_mem _)).1
        (show hF.orbitMap (k, hF.alcovePoint g) = hF.orbitMap (k₀, hF.alcovePoint g) from
          hgk.trans (Subtype.ext hk₀g).symm)).2
      refine hkN (Set.mem_iUnion.2 ⟨⟨_, hmem⟩, ?_⟩)
      show k₀'.adjugate * (k : Matrix n n ℂ) * ((k : Matrix n n ℂ).adjugate * k₀') ∈ V
      rwa [mul_assoc, ← mul_assoc (k : Matrix n n ℂ), hF.mul_adjugate k.2, one_mul,
        hF.adjugate_mul hk₀]
    filter_upwards [hbad.isOpen_compl.mem_nhds hnot] with g hg k hk
    by_contra hkN
    exact hg ⟨(g, k), ⟨hk, hkN⟩, rfl⟩
  obtain ⟨U, hU, hUo, hgU⟩ := _root_.mem_nhds_iff.1 (hnear.and
    ((hF.continuous_alcovePoint.tendsto g₀).eventually (eventually_integral_of_integral (b := b) x₀)))
  -- the representatives lie in `k₀ K` and are unique there
  have hex : ∀ g ∈ U, ∃ m ∈ K, ∀ k : G, hF.orbitMap (k, hF.alcovePoint g) = g →
      ∃ c ∈ C, k₀' * m * c = (k : Matrix n n ℂ) := fun g hg => by
    obtain ⟨k, hk⟩ := hconj g
    obtain ⟨hgN, hroots⟩ := hU hg
    obtain ⟨c, hcV⟩ := Set.mem_iUnion.1 (hgN k hk)
    obtain ⟨m, hm, c', hc', hmc⟩ :=
      hV hcV (mul_mem (mul_mem (hF.adjugate_mem hk₀) k.2) (hCG c.2))
    refine ⟨m, hm, fun k' hk' => ?_⟩
    have hkk' := hF.centralizerComponent_mono hroots
      ((hF.orbitMap_eq_iff (hF.alcovePoint_mem g) (hF.alcovePoint_mem g)).1
        (hk.trans hk'.symm)).2
    refine ⟨c' * (c : Matrix n n ℂ).adjugate * ((k : Matrix n n ℂ).adjugate * k'),
      mul_mem (mul_mem hc' (hF.adjugate_mem_centralizerComponent c.2)) hkk', ?_⟩
    have hmc' : k₀' * m * c' = (k : Matrix n n ℂ) * c := by
      rw [mul_assoc, hmc, ← mul_assoc, ← mul_assoc, hF.mul_adjugate hk₀, one_mul]
    simp only [← mul_assoc, hmc']
    rw [mul_assoc (k : Matrix n n ℂ), hF.mul_adjugate (hCG c.2), mul_one, hF.mul_adjugate k.2,
      one_mul]
  choose! m hm hmk using hex
  let κ : G → G := fun g =>
    if hg : g ∈ U then ⟨k₀' * m g, mul_mem hk₀ (hKG (hm g hg))⟩ else 1
  refine ⟨U, hUo, hgU, κ, ?_, fun g hg => ⟨(hU hg).2, fun k hk => ?_⟩⟩
  · -- the relation defining the representative is closed
    rw [continuousOn_iff_isClosed]
    intro F hFc
    let R : Set (G × (G × G)) :=
      {p | hF.orbitMap (p.2.1, hF.alcovePoint p.1) = p.1 ∧
        k₀'.adjugate * (p.2.2 : Matrix n n ℂ) ∈ K ∧
        (p.2.2 : Matrix n n ℂ).adjugate * (p.2.1 : Matrix n n ℂ) ∈ C ∧ p.2.2 ∈ F}
    have hR : IsClosed R :=
      (hgraph.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).inter
        ((hKc.isClosed.preimage (continuous_const.mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))).inter
        ((hCc.preimage ((continuous_subtype_val.comp
          (continuous_snd.comp continuous_snd)).matrix_adjugate.mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).inter
        (hFc.preimage (continuous_snd.comp continuous_snd))))
    refine ⟨Prod.fst '' R, isClosedMap_fst_of_compactSpace _ hR, ?_⟩
    ext g
    constructor
    · rintro ⟨hgF, hg⟩
      obtain ⟨k, hk⟩ := hconj g
      obtain ⟨c, hc, hck⟩ := hmk g hg k hk
      refine ⟨⟨(g, (k, κ g)), ⟨hk, ?_, ?_, hgF⟩, rfl⟩, hg⟩
      · simp only [κ, dif_pos hg, ← mul_assoc, hF.adjugate_mul hk₀, one_mul]
        exact hm g hg
      · simp only [κ, dif_pos hg, ← hck, ← mul_assoc,
          hF.adjugate_mul (mul_mem hk₀ (hKG (hm g hg))), one_mul]
        exact hc
    · rintro ⟨⟨⟨g, k, m'⟩, ⟨hk, hm'K, hm'k, hm'F⟩, rfl⟩, hg⟩
      obtain ⟨c, hc, hck⟩ := hmk g hg k hk
      have h : m g = k₀'.adjugate * (m' : Matrix n n ℂ) := by
        refine huniq _ (hm g hg) _ hm'K
          (c * ((m' : Matrix n n ℂ).adjugate * k).adjugate)
          (mul_mem hc (hF.adjugate_mem_centralizerComponent hm'k)) ?_
        rw [Matrix.adjugate_mul_distrib,
          show (m' : Matrix n n ℂ).adjugate.adjugate = m' from
            left_inv_eq_right_inv (hF.adjugate_mul (hF.adjugate_mem m'.2))
              (hF.adjugate_mul m'.2), ← hck]
        have h1 := hF.adjugate_mul (mul_mem (mul_mem hk₀ (hKG (hm g hg))) (hCG hc))
        calc m g * (c * ((k₀' * m g * c).adjugate * (m' : Matrix n n ℂ)))
            = k₀'.adjugate * (k₀' * m g * c * (k₀' * m g * c).adjugate) * m' := by
              simp only [mul_assoc, ← mul_assoc k₀'.adjugate k₀', hF.adjugate_mul hk₀, one_mul]
          _ = k₀'.adjugate * (m' : Matrix n n ℂ) := by
              rw [hF.mul_adjugate (mul_mem (mul_mem hk₀ (hKG (hm g hg))) (hCG hc)), mul_one]
      have heq : κ g = m' := Subtype.ext (by
        simp only [κ, dif_pos hg, h, ← mul_assoc, hF.mul_adjugate hk₀, one_mul])
      exact ⟨show κ g ∈ F from heq ▸ hm'F, hg⟩
  · obtain ⟨c, hc, hck⟩ := hmk g hg k hk
    simp only [κ, dif_pos hg, ← hck, ← mul_assoc,
      hF.adjugate_mul (mul_mem hk₀ (hKG (hm g hg))), one_mul]
    exact hc

end IsCompactFrame

end LieStrata
