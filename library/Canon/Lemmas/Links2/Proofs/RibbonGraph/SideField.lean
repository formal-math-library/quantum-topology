/-
Side vectors of a ribbon diagram that are given by a field of vectors on a compact set.
-/
import Canon.Bridge.Proofs.CGP.Graph.Realisation

/-!
# Side vectors with prescribed values

A ribbon diagram (`RibbonGraphB.Diagram`) has normals along its ribbons.  A ribbon graph given by
curves and squares has vectors in its bands instead, the side vectors of a realisation of the
diagram (`RibbonGraphB.Diagram.Realisation`).  They can be prescribed on a compact set that contains
no end of a ribbon at a coupon, by any smooth field of vectors that are side vectors there.

## Main results

* `Published2.Links.RibbonGraph.exists_realisation_side`
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

open RibbonGraphB (det3 level)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : RibbonGraphB.Boundary C} {D : RibbonGraphB.Diagram A B}

/-- **Side vectors with prescribed values.**  Let `v` be a field of vectors, smooth near the compact
set `K`, which are side vectors of the ribbons of a diagram at their points in `K`.  If no end of a
ribbon at a coupon lies in `K`, the side vectors of a realisation can be changed near `K` into ones
with the values of `v` in `K`. -/
theorem exists_realisation_side (R : D.Realisation) {K Ω : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) {v : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hv : ContDiffOn ℝ ∞ v Ω)
    (hpos : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ K →
      0 < det3 (D.dirVel r s) (v (D.strand r s)) (D.framing r s))
    (hleg : ∀ ℓ : D.graph.Leg,
      D.strand (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2) ∉ K) :
    ∃ R' : D.Realisation, R'.g = R.g ∧
      (∀ r s, D.strand r s ∈ K → R'.side r s = v (D.strand r s)) ∧
      ∀ r s, D.strand r s ∉ Ω → R'.side r s = R.side r s := by
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  -- the points of `L` at which the field is no field of side vectors, and the ends at the coupons
  let f : Fin D.graph.ribbons → ℝ → ℝ := fun r s =>
    det3 (D.dirVel r s) (v (D.strand r s)) (D.framing r s)
  let bad : Fin D.graph.ribbons → Set ℝ := fun r =>
    {s | (s ∈ Icc (0 : ℝ) 1 ∧ D.strand r s ∈ L) ∧ f r s ≤ 0}
  have hbad : ∀ r, IsCompact (bad r) := fun r => by
    have hc : IsClosed (Icc (0 : ℝ) 1 ∩ D.strand r ⁻¹' L) :=
      isClosed_Icc.inter (hL.isClosed.preimage (D.strand_contDiff r).continuous)
    have hf : ContinuousOn (f r) (Icc (0 : ℝ) 1 ∩ D.strand r ⁻¹' L) := by
      have h1 : ContinuousOn (fun s => v (D.strand r s)) (Icc (0 : ℝ) 1 ∩ D.strand r ⁻¹' L) :=
        hv.continuousOn.comp (D.strand_contDiff r).continuous.continuousOn fun s hs => hLΩ hs.2
      have h2 : Continuous (D.dirVel r) :=
        ((D.strand_contDiff r).continuous_deriv (by simp)).const_smul
          (RibbonGraphB.outward (D.graph.dir r))
      have h3 : Continuous (D.framing r) := (D.framing_contDiff r).continuous
      have hd : ∀ {a b c : ℝ → ℝ × ℝ × ℝ} {S : Set ℝ}, ContinuousOn a S → ContinuousOn b S →
          ContinuousOn c S → ContinuousOn (fun s => det3 (a s) (b s) (c s)) S :=
        fun ha hb hc => by
          unfold det3
          fun_prop
      exact hd h2.continuousOn h1 h3.continuousOn
    exact isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed hc (isClosed_Iic (a := (0 : ℝ)))) fun s hs => hs.1.1
  let Q : Set (ℝ × ℝ × ℝ) := (fun x : Fin D.graph.ribbons × Bool => D.strand x.1 (level x.2)) ''
    range D.graph.legEnd
  let Bad : Set (ℝ × ℝ × ℝ) := (⋃ r, D.strand r '' bad r) ∪ Q
  have hBad : IsClosed Bad := IsClosed.union (isClosed_iUnion_of_finite fun r =>
    ((hbad r).image (D.strand_contDiff r).continuous).isClosed) (toFinite _).isClosed
  have hdisj : Disjoint ((interior L)ᶜ ∪ Bad) K := by
    rw [disjoint_left]
    rintro p (hp | hp | ⟨_, ⟨ℓ, rfl⟩, rfl⟩) hpK
    · exact hp (hKL hpK)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      exact (hpos r s hs.1.1 hpK).not_ge hs.2
    · exact hleg ℓ hpK
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    𝓘(ℝ, ℝ × ℝ × ℝ) (isOpen_interior.isClosed_compl.union hBad) hK.isClosed hdisj
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hw : ContDiff ℝ ∞ fun p => χ p • v p := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ interior L
    · exact hχs.contDiffAt.smul (hv.contDiffAt (hΩ.mem_nhds (hLΩ (interior_subset hp))))
    · refine (contDiffAt_const (c := (0 : ℝ × ℝ × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet (show p ∈ _ from .inl hp))] with q hq
      rw [hq, zero_smul]
  refine ⟨⟨R.g,
    fun r s => (1 - χ (D.strand r s)) • R.side r s + χ (D.strand r s) • v (D.strand r s),
    R.isSquareShear, fun r => ?_, fun r hr s => ?_, fun r s hs => ?_, fun ℓ => ?_⟩, rfl,
    fun r s hs => ?_, fun r s hs => ?_⟩
  · exact ((contDiff_const.sub (hχs.comp (D.strand_contDiff r))).smul (R.side_contDiff r)).add
      (hw.comp (D.strand_contDiff r))
  · simp only [(D.annular_periodic r hr).1 s, R.side_periodic r hr s]
  · have e : det3 (D.dirVel r s) ((1 - χ (D.strand r s)) • R.side r s +
        χ (D.strand r s) • v (D.strand r s)) (D.framing r s) =
        (1 - χ (D.strand r s)) * det3 (D.dirVel r s) (R.side r s) (D.framing r s) +
          χ (D.strand r s) * f r s := by
      simp only [f, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [e]
    have h1 := R.side_pos r s hs
    obtain ⟨h2, h3⟩ := hχ (D.strand r s)
    rcases h2.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using h1
    have h4 : 0 < f r s := by
      by_contra h
      have hm : D.strand r s ∈ (interior L)ᶜ ∪ Bad := by
        by_cases hp : D.strand r s ∈ interior L
        · exact .inr (.inl (mem_iUnion.2 ⟨r, s, ⟨⟨hs, interior_subset hp⟩, not_lt.1 h⟩, rfl⟩))
        · exact .inl hp
      exact h0.ne' (hχ0.self_of_nhdsSet _ hm)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h1.le) (mul_pos h0 h4)
  · have h0 : χ (D.strand (D.graph.legEnd ℓ).1 (level (D.graph.legEnd ℓ).2)) = 0 :=
      hχ0.self_of_nhdsSet _ (.inr (.inr ⟨_, ⟨ℓ, rfl⟩, rfl⟩))
    obtain ⟨c, hc, h⟩ := R.side_leg ℓ
    exact ⟨c, hc, by rw [h0, sub_zero, one_smul, zero_smul, add_zero, h]⟩
  · show (1 - χ (D.strand r s)) • R.side r s + χ (D.strand r s) • v (D.strand r s) = _
    rw [hχ1.self_of_nhdsSet _ hs, sub_self, zero_smul, one_smul, zero_add]
  · show (1 - χ (D.strand r s)) • R.side r s + χ (D.strand r s) • v (D.strand r s) = _
    rw [hχ0.self_of_nhdsSet _ (.inl fun h => hs (hLΩ (interior_subset h))), sub_zero, one_smul,
      zero_smul, add_zero]

end Published2.Links.RibbonGraph
