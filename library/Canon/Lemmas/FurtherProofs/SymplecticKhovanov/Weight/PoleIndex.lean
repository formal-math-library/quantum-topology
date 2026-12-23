/-
The index of holomorphic discs with poles.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.OrbitChart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# The index of discs with poles

Let complex volume forms have a simple pole along the zeros of a function `f`, with gradings of two
subsets.  Then a holomorphic disc between the subsets that meets the zeros once, transversely, has
the index by the gradings, and two more.

## Main results

* `SeidelSmith.HasResidue.hasPoles`: the volume forms have one pole along the disc.
* `SeidelSmith.IsStraightPair.index_eq_of_hasPoles`: the index of discs that are cut out.
* `SeidelSmith.IsStraightPair.exists_isRegularOfIndex_of_hasPoles`: the index of regular discs.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis SymplecticKhovanov
open EmbeddedKahler (IsCutOutWithIndex)
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {ν ν' : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {D O : Set X} {f : X → ℂ}

/-- The poles of volume forms along a map depend on its values on the strip only. -/
theorem StripIndex.HasPoles.congr {u v : ℝ × ℝ → X} {P : Multiset (ℝ × ℝ)}
    (h : StripIndex.HasPoles D ν u P) (huv : ∀ q ∈ strip, v q = u q) :
    StripIndex.HasPoles D ν v P where
  mem_Ioo := h.mem_Ioo
  mem_of_mem q hq hD := h.mem_of_mem q hq (huv q hq ▸ hD)
  exists_tendsto p hp := by
    obtain ⟨ν', g, l, h1, h2, h3, h4, h5⟩ := h.exists_tendsto p hp
    have hps : strip ∈ 𝓝 p := prod_mem_nhds (Icc_mem_nhds (h.mem_Ioo p hp).1 (h.mem_Ioo p hp).2)
      univ_mem
    have hpv := huv p (mem_of_mem_nhds hps)
    refine ⟨ν', g, l, hpv ▸ h1, hpv ▸ h2, h3, h4, ?_⟩
    filter_upwards [h5, mem_nhdsWithin_of_mem_nhds hps] with q hq hqs
    rw [huv q hqs, hq]

/-- **Volume forms with a simple pole** along the zeros of `f` have one along a disc with one
pole. -/
theorem HasResidue.hasPoles {u : ℝ × ℝ → X} {a r : ℂ} (h : HasResidue O f u a r) (hO : IsOpen O)
    (hu : ContinuousAt u (Complex.equivRealProdCLM a))
    (hν' : StripIndex.IsContinuousVolumeAt ν' (u (Complex.equivRealProdCLM a)))
    (h0 : ν' (u (Complex.equivRealProdCLM a)) ≠ 0)
    (hν : ∀ x ∈ O, f x ≠ 0 → ν x = (f x)⁻¹ • ν' x) :
    StripIndex.HasPoles {x | x ∈ O ∧ f x = 0} ν u {Complex.equivRealProdCLM a} where
  mem_Ioo p hp := by
    rw [Multiset.mem_singleton.1 hp]
    exact h.re_mem
  mem_of_mem q hq hD := Multiset.mem_singleton.2 <| by
    have h1 := (h.eq_zero_iff (Complex.equivRealProdCLM.symm q) (by
      rw [StripDisc.re_equivRealProdCLM_symm]
      exact hq.1)).1 (by
        rwa [planeForm, Function.comp_apply, Function.comp_apply,
          ContinuousLinearEquiv.apply_symm_apply])
    rw [← h1, ContinuousLinearEquiv.apply_symm_apply]
  exists_tendsto p hp := by
    obtain rfl := Multiset.mem_singleton.1 hp
    obtain ⟨haO, ha0⟩ := (h.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).2 rfl
    have hz (q : ℝ × ℝ) : (q.1 + q.2 * Complex.I : ℂ) = Complex.equivRealProdCLM.symm q := by
      simp [Complex.equivRealProdCLM_symm_apply]
    have hsym : Tendsto Complex.equivRealProdCLM.symm (𝓝[≠] Complex.equivRealProdCLM a) (𝓝[≠] a) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.equivRealProdCLM.symm.continuous.tendsto' _ _
        (Complex.equivRealProdCLM.symm_apply_apply a)).mono_left nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with q hq h1
          exact hq ((Complex.equivRealProdCLM.symm_apply_eq.1 (mem_singleton_iff.1 h1)))⟩
    have hlim : Tendsto (fun q : ℝ × ℝ => (Complex.equivRealProdCLM.symm q - a) / f (u q))
        (𝓝[≠] Complex.equivRealProdCLM a) (𝓝 r) := by
      have h1 := ((hasDerivAt_iff_tendsto_slope.1 h.hasDerivAt).inv₀ (inv_ne_zero h.ne_zero)).comp
        hsym
      rw [inv_inv] at h1
      refine h1.congr fun q => ?_
      rw [Function.comp_apply, slope_def_field, ha0, sub_zero, inv_div, planeForm,
        Function.comp_apply, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨ν', _, r, hν', h0, h.ne_zero, hlim, ?_⟩
    have hs : Complex.re ⁻¹' Icc (0 : ℝ) 1 ∈ 𝓝 a := mem_of_superset
      ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds h.re_mem)
        (preimage_mono Ioo_subset_Icc_self)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hu.preimage_mem_nhds (hO.mem_nhds haO)), hsym (mem_nhdsWithin_of_mem_nhds hs)]
      with q hq hqO hqs
    have hf0 : f (u q) ≠ 0 := fun h1 => hq (by
      have h2 := (h.eq_zero_iff (Complex.equivRealProdCLM.symm q) hqs).1 (by
        rw [planeForm, Function.comp_apply, Function.comp_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        exact ⟨hqO, h1⟩)
      rw [← h2, ContinuousLinearEquiv.apply_symm_apply]
      rfl)
    rw [Multiset.count_singleton_self, pow_one, hν _ hqO hf0, hz, hz,
      ContinuousLinearEquiv.symm_apply_apply, smul_smul, div_eq_mul_inv]

namespace IsStraightPair

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {u : C(closedBall (0 : ℂ) 1, X)} {gα gβ : X → ℝ}
  {deg : X → ℤ} {P : Multiset (ℝ × ℝ)} (hT : IsStraightPair (d := d) Tα Tβ)
  (hJ : IsTamedPath Tα Tβ J)
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
  (hν : StripIndex.IsPhasedPairOff D ν Tα Tβ gα gβ)
  (hdeg : ∀ z ∈ Tα ∩ Tβ, ∃ (B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (θ : Fin d → ℝ),
    StripIndex.IsEndBasis Tα Tβ z B θ ∧ StripIndex.degree gα gβ θ z = deg z)
  (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hP : StripIndex.HasPoles D ν (stripForm u) P)
include hT hJ hI hν hdeg hx hy hP

/-- **The index of discs with poles.**  A disc that is cut out has the index by the gradings, and
two more for each pole. -/
theorem index_eq_of_hasPoles {n : ℕ} (h : IsCutOutWithIndex J φ u n) :
    (n : ℤ) = deg x - deg y + 2 * P.card := by
  obtain ⟨r, b, hr, hm, -, hb⟩ := h
  obtain ⟨Bm, θm, hm', hdx⟩ := hdeg x hx
  obtain ⟨Bp, θp, hp', hdy⟩ := hdeg y hy
  have h := ((hν.exists_isFraming_operator_iff hT.flattened_fst hT.flattened_snd hI hJ
    (hP.congr fun q hq => by rw [hm q hq, Transverse.diskExtension_stripPoint]) hr hm' hp' n).1
      ⟨b, hb⟩).2
  rw [hdx, hdy] at h
  exact_mod_cast h

/-- **Regular discs with poles** are regular of this index. -/
theorem exists_isRegularOfIndex_of_hasPoles {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsDiscBetween Tα Tβ J x y u) (h : TR.IsRegularDisc p J Tα Tβ x y u) :
    ∃ n : ℕ, (n : ℤ) = deg x - deg y + 2 * P.card ∧ IsRegularOfIndex p Tα Tβ J x y u n := by
  have hm := (mem_moduliSpace_iff hJ.1 hx hy).2 ⟨hu, rfl⟩
  obtain ⟨n, hn⟩ := hT.exists_isCutOutWithIndex hJ hI hx hy hm hp hp' h
  exact ⟨n, hT.index_eq_of_hasPoles hJ hI hν hdeg hx hy hP hn,
    hT.isRegularOfIndex hJ hI hx hy hm hp hp' hn⟩

end IsStraightPair

end SeidelSmith
