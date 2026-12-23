/-
Surfaces for insertions are moved off compact sets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InvariantPartition

/-!
# Surfaces are moved off compact sets

A place for an insertion is a surface, given as the set of zeros of a function.  On a compact
invariant set in the region of the place this function is bounded, so the surface is moved off the
set if a large multiple of a bump function is subtracted.

## Main results

* `FurtherProofs.PropertyP.Place.exists_isMove`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] [Finite G] {q : G → ℍ[ℝ]} {X : Piece G q}

/-- **A surface is moved off a compact set** in the region of its place, and it changes only near
this set. -/
theorem Place.exists_isMove (p : Place X) {K V : Set X} (hK : IsCompact K)
    (hKG : ∀ (g : G), ∀ x ∈ K, g • x ∈ K) (hKp : K ⊆ p.region) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ p' : Place X, p.IsMove p' ∧ Disjoint p'.zeros K ∧ p'.zeros ⊆ p.zeros ∪ V := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) X
  -- an invariant bump function
  obtain ⟨O, hO, hKO, hOV, hOc⟩ := exists_open_between_and_isCompact_closure hK
    (p.isOpen_region.inter hV) (subset_inter hKp hKV)
  let W : Set X := ⋂ g : G, (fun x => g • x) ⁻¹' O
  have hW : IsOpen W := isOpen_iInter_of_finite fun g =>
    hO.preimage (X.isTwist.contMDiff_smul g).continuous
  have hWO : W ⊆ O := fun x hx => by simpa using mem_iInter.1 hx 1
  obtain ⟨χ, hχ, hχ1⟩ := exists_invariant_partition X.isTwist.contMDiff_smul hK.isClosed hKG
    (ν := Unit) (U := fun _ => W) (fun _ => hW) (fun _ g x hx => mem_iInter.2 fun k => by
      rw [mem_preimage, ← mul_smul]
      exact mem_iInter.1 hx (k * g)) fun x hx => mem_iUnion.2 ⟨(), mem_iInter.2 fun g =>
        hKO (hKG g x hx)⟩
  obtain ⟨hχs, -, hχG, hχW⟩ := hχ ()
  obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (p.contMDiffOn.continuousOn.mono hKp)
  let h : ℝ × X → ℂ := fun z => p.toFun z.2 - (z.1 * ((|c| + 1) * χ () z.2) : ℝ)
  have hs : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ h (univ ×ˢ p.region) := by
    refine (p.contMDiffOn.comp contMDiffOn_snd fun z hz => hz.2).sub
      (ContMDiff.contMDiffOn ?_)
    exact Complex.ofRealCLM.contDiff.comp_contMDiff
      (contMDiff_fst.mul (contMDiff_const.mul (hχs.comp contMDiff_snd)))
  -- the zeros stay in a compact set
  let C : Set X := p.zeros ∪ tsupport (χ ())
  have hC : IsCompact C := p.isCompact.union
    (hOc.of_isClosed_subset (isClosed_tsupport _) ((hχW.trans hWO).trans subset_closure))
  have hCp : C ⊆ p.region := union_subset (fun x hx => hx.1)
    ((hχW.trans hWO).trans (subset_closure.trans (hOV.trans inter_subset_left)))
  have hhC : ∀ t, ∀ x ∈ p.region, h (t, x) = 0 → x ∈ C := fun t x hx h0 => by
    by_contra hxC
    have h1 : χ () x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxC (Or.inr h)
    simp only [h, h1, mul_zero, Complex.ofReal_zero, sub_zero] at h0
    exact hxC (Or.inl ⟨hx, h0⟩)
  have hcomp : IsCompact {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ p.region ∧ h z = 0} := by
    have h1 : IsCompact (Icc (0 : ℝ) 1 ×ˢ C) := isCompact_Icc.prod hC
    convert h1.of_isClosed_subset ((hs.continuousOn.mono (prod_mono (subset_univ _)
      hCp)).preimage_isClosed_of_isClosed h1.isClosed isClosed_singleton) inter_subset_left using 1
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, hhC _ _ hz.2.1 hz.2.2⟩, hz.2.2⟩, fun hz => ⟨hz.1.1, hCp hz.1.2, hz.2⟩⟩
  let p' : Place X :=
    { region := p.region
      toFun := fun x => h (1, x)
      isOpen_region := p.isOpen_region
      smul_mem := p.smul_mem
      apply_smul := fun g x hx => by simp only [h, p.apply_smul g hx, hχG]
      contMDiffOn := hs.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun x hx => ⟨mem_univ _, hx⟩
      isCompact := by
        convert (hcomp.inter_right (isClosed_singleton.preimage continuous_fst :
          IsClosed {z : ℝ × X | z.1 = 1})).image continuous_snd using 1
        ext x
        constructor
        · exact fun hx => ⟨(1, x), ⟨⟨⟨zero_le_one, le_rfl⟩, hx⟩, rfl⟩, rfl⟩
        · rintro ⟨⟨t, x⟩, ⟨⟨-, hx⟩, ht⟩, rfl⟩
          obtain rfl : t = 1 := ht
          exact hx }
  refine ⟨p', ⟨p.region, h, 1, p.isOpen_region, fun g x => p.smul_mem g,
    ⟨(inter_self _).ge, union_subset (fun x hx => hx.1) fun x hx => hx.1⟩, hs, contMDiffOn_const,
    fun g x hx => ⟨rfl, fun t => by simp only [h, p.apply_smul g hx, hχG]⟩,
    fun x hx => ⟨?_, ?_, ?_⟩, hcomp⟩, disjoint_left.2 fun x hx hxK => ?_,
    fun x hx => (hhC 1 x hx.1 hx.2).imp_right fun h => (hOV (subset_closure (hWO (hχW h)))).2⟩
  · simp [h]
  · exact one_ne_zero
  · exact (one_mul _).symm
  · have h1 : χ () x = 1 := by simpa using hχ1 x hxK
    have h2 : p.toFun x = (|c| + 1 : ℝ) := by
      have := hx.2
      simp only [p', h, h1, mul_one, one_mul] at this
      exact sub_eq_zero.1 this
    have h3 := hc x hxK
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
    linarith [le_abs_self c]

end FurtherProofs.PropertyP
