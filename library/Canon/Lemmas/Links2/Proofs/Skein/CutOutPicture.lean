/-
A tangle is cut out of a closed ribbon graph if its image is what the graph shows in the cube.
-/
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Links2.Proofs.Skein.CutOutRelation
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CutCongr

/-!
# Tangles cut out of a graph, recognised by their pictures

A tangle in the cube is cut out of a closed ribbon graph when the strands of the tangle are parts of
strands of the graph, with parameters, framings and coupons that agree.  It is enough that the
picture of the graph in the closed cube is the image of the picture of the tangle: a strand of the
tangle then runs inside a strand of the graph, with an increasing change of parameter.

## Main results

* `Published2.Links.RibbonSkein.exists_increasing_parameter`: strands of graphs with a common
  picture.
* `Published2.Links.RibbonSkein.isClosedCutOut_of_picture`: the criterion.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Published2.Links.RibbonSkein

open Canon Canon.Skein Canon.Skein.RibbonTangle

universe v u w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A curve that runs inside a strand of a graph is the strand after a continuous change of
parameter. -/
theorem exists_continuous_parameter (T : EmbeddedRibbonGraph κ Coupon I M) (e : T.Strand)
    {D : Set ℝ} (hD : D = univ ∨ D = Icc 0 1) {f : ℝ → M} (hf : ContinuousOn f D)
    (hcov : ∀ t ∈ D, ∃ t' ∈ T.domain e, T.curve e t' = f t) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ D ∧ MapsTo ψ D (T.domain e) ∧
      ∀ t ∈ D, T.curve e (ψ t) = f t := by
  rcases e with i | j
  · -- a closed strand is covered by the line
    obtain ⟨r, hr, hrD, hrid⟩ : ∃ r : ℝ → ℝ, Continuous r ∧ (∀ t, r t ∈ D) ∧ ∀ t ∈ D, r t = t := by
      rcases hD with rfl | rfl
      · exact ⟨id, continuous_id, fun t => mem_univ t, fun t _ => rfl⟩
      · exact ⟨fun t => projIcc 0 1 zero_le_one t, continuous_subtype_val.comp
            (continuous_projIcc (h := zero_le_one)),
          fun t => Subtype.prop _, fun t ht =>
            congrArg Subtype.val (projIcc_of_mem zero_le_one ht)⟩
    have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    obtain ⟨ψ, hψ, hψf⟩ := Knot.Link.exists_continuous_lift_of_range_subset
      (γ := fun s => T.curve (Sum.inl i) ((2 * Real.pi)⁻¹ * s)) (γ' := fun t => f (r t))
      ((continuousOn_univ.1 (T.contMDiffOn_curve (Sum.inl i)).continuousOn).comp (by fun_prop))
      (fun s => by
        have h := congrArg Bundle.TotalSpace.proj
          (T.band_inl_add_int i ((2 * Real.pi)⁻¹ * s) 1)
        show T.curve (Sum.inl i) ((2 * Real.pi)⁻¹ * (s + 2 * Real.pi)) = _
        rw [mul_add, inv_mul_cancel₀ hpi.ne', ← Int.cast_one]
        exact h)
      (fun s t h => by
        obtain ⟨-, k, hk, -⟩ := T.exists_shift_of_curve_eq (e := Sum.inl i) (e' := Sum.inl i)
          (mem_univ _) (mem_univ _) h
        refine ⟨-k, ?_⟩
        field_simp at hk
        push_cast
        linarith)
      (hf.comp_continuous hr hrD)
      (by
        rintro _ ⟨t, rfl⟩
        obtain ⟨t', -, h⟩ := hcov (r t) (hrD t)
        refine ⟨2 * Real.pi * t', ?_⟩
        simp only
        rw [inv_mul_cancel_left₀ hpi.ne']
        exact h)
    refine ⟨fun t => (2 * Real.pi)⁻¹ * ψ t, (continuous_const.mul hψ).continuousOn,
      fun t _ => mem_univ _, fun t ht => ?_⟩
    rw [← hψf t, hrid t ht]
  · -- an arc is an embedded interval
    choose! ψ hm hψ using hcov
    refine ⟨ψ, continuousOn_iff_continuous_domRestrict.2 ?_, hm, hψ⟩
    have hc : Continuous fun u : Icc (0 : ℝ) 1 => T.curve (Sum.inr j) u :=
      (T.contMDiffOn_curve (Sum.inr j)).continuousOn.domRestrict
    have hemb := hc.isClosedEmbedding fun u v h => Subtype.ext (by
      obtain ⟨-, k, hk, hk0, -⟩ := T.exists_shift_of_curve_eq (e := Sum.inr j) (e' := Sum.inr j)
        u.2 v.2 h
      rw [hk, hk0 j rfl, Int.cast_zero, add_zero])
    have hg : Continuous fun t : D => (⟨ψ t, hm t t.2⟩ : Icc (0 : ℝ) 1) :=
      hemb.isInducing.continuous_iff.2 (hf.domRestrict.congr fun t => (hψ t t.2).symm)
    exact continuous_subtype_val.comp hg

/-- A strand that runs inside a strand of another graph is that strand after a smooth change of
parameter. -/
theorem exists_smooth_parameter (T T' : EmbeddedRibbonGraph κ Coupon I M) (σ : T.Strand)
    (e : T'.Strand) (hcov : ∀ t ∈ T.domain σ, ∃ t' ∈ T'.domain e, T'.curve e t' = T.curve σ t) :
    ∃ ψ : ℝ → ℝ, ContDiffOn ℝ ∞ ψ (T.domain σ) ∧ MapsTo ψ (T.domain σ) (T'.domain e) ∧
      ∀ t ∈ T.domain σ, T'.curve e (ψ t) = T.curve σ t := by
  have hD : T.domain σ = univ ∨ T.domain σ = Icc 0 1 := by
    rcases σ with i | i
    exacts [.inl rfl, .inr rfl]
  obtain ⟨ψ, hψ, hm, heq⟩ :=
    exists_continuous_parameter T' e hD (T.contMDiffOn_curve σ).continuousOn hcov
  refine ⟨ψ, fun a ha => ?_, hm, heq⟩
  obtain ⟨L, N, hN, haN, hL, hLe, -⟩ := T'.exists_localParameter e (hm ha)
  rw [heq a ha] at haN
  have hev : ∀ᶠ t in 𝓝[T.domain σ] a, L (T.curve σ t) = ψ t := by
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hψ a ha, eventually_mem_nhdsWithin.mono hm⟩).eventually
      hLe, self_mem_nhdsWithin] with t h1 ht
    rw [← heq t ht]
    exact h1
  exact ((hL.contMDiffAt (hN.mem_nhds haN)).comp_contMDiffWithinAt a
    (T.contMDiffOn_curve σ a ha)).contDiffWithinAt.congr_of_eventuallyEq
    (EventuallyEq.symm hev) (hev.self_of_nhdsWithin ha).symm

omit [T2Space M] in
/-- If a graph shows in a region the picture of a second graph, then the points of the strands of
the second are points of strands of the first with the same colour, framing and direction. -/
theorem exists_band_eq_of_restrict {T T' : EmbeddedRibbonGraph κ Coupon I M} {U : Set M}
    (h : (RibbonPicture.ofGraph T').restrict U = RibbonPicture.ofGraph T) (σ : T.Strand) {t : ℝ}
    (ht : t ∈ T.domain σ) :
    ∃ (e : T'.Strand) (t' : ℝ), t' ∈ T'.domain e ∧ T'.band e t' = T.band σ t ∧
      T'.strandColour e = T.strandColour σ ∧
      ∃ r : ℝ, 0 < r ∧ (T.velocity σ t : E) = r • T'.velocity e t' := by
  have hm : ((T.band σ t, ⟨T.curve σ t, (1 : ℝ) • T.velocity σ t⟩, T.strandColour σ) :
      RibbonPoint κ I M) ∈ (RibbonPicture.ofGraph T).ribbons :=
    ⟨σ, t, ht, 1, one_pos, rfl⟩
  rw [← h] at hm
  obtain ⟨⟨e', t', ht', r, hr, he⟩, -⟩ := hm
  refine ⟨e', t', ht', (congrArg (fun d : RibbonPoint κ I M => d.1) he).symm,
    (congrArg (fun d : RibbonPoint κ I M => d.2.2) he).symm, r, hr, ?_⟩
  exact (one_smul ℝ (T.velocity σ t : E)).symm.trans
    (congrArg (fun d : RibbonPoint κ I M => (d.2.1.2 : E)) he)

/-- If a graph shows in a region the picture of a second graph, then each strand of the second is a
part of a strand of the first, run with an increasing change of parameter. -/
theorem exists_increasing_parameter {T T' : EmbeddedRibbonGraph κ Coupon I M} {U : Set M}
    (h : (RibbonPicture.ofGraph T').restrict U = RibbonPicture.ofGraph T) (σ : T.Strand) :
    ∃ (e : T'.Strand) (θ : ℝ → ℝ), ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧
      T'.strandColour e = T.strandColour σ ∧ ∀ u ∈ T.domain σ, θ u ∈ T'.domain e ∧
        T'.band e (θ u) = T.band σ u := by
  have hlie : EmbeddedRibbonGraph.CoresLie T T' := fun σ t ht =>
    let ⟨e, t', ht', hb, hcol, hr⟩ := exists_band_eq_of_restrict h σ ht
    ⟨e, t', ht', congrArg Bundle.TotalSpace.proj hb, hcol, hr⟩
  obtain ⟨e, hcol, hcov⟩ := EmbeddedRibbonGraph.exists_strand_covering hlie σ
  obtain ⟨ψ, hψ, hm, hc⟩ := exists_smooth_parameter T T' σ e hcov
  have hpos : ∀ t ∈ T.domain σ, 0 < derivWithin ψ (T.domain σ) t := fun t ht =>
    EmbeddedRibbonGraph.derivWithin_parameter_pos hlie (hψ.differentiableOn (by simp)) hm hc ht
  obtain ⟨θ, hθ, hθ', hEq⟩ : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧
      EqOn θ ψ (T.domain σ) := by
    rcases σ with i | i
    · refine ⟨ψ, contDiffOn_univ.1 hψ, fun x => ?_, fun _ _ => rfl⟩
      have := hpos x (mem_univ x)
      rwa [show T.domain (Sum.inl i) = univ from rfl, derivWithin_univ] at this
    · exact exists_extension_unit hψ hpos
  refine ⟨e, θ, hθ, hθ', hcol, fun u hu => ?_⟩
  rw [hEq hu]
  refine ⟨hm hu, ?_⟩
  obtain ⟨e₁, t₁, ht₁, hb, -⟩ := exists_band_eq_of_restrict h σ hu
  exact (T'.band_eq_of_curve_eq (hm hu) ht₁
    ((hc u hu).trans (congrArg Bundle.TotalSpace.proj hb).symm)).trans hb

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {φ : Space → M}
  {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {G : Tangle κ Coupon} {δ : ℝ}

/-- A tangle in the cube whose image has the picture of a closed graph in the closed cube is cut out
of the graph. -/
theorem isClosedCutOut_of_picture (hφ : IsPositiveEmbedding o φ) (hG : IsBoxed G δ)
    (h : (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox) = (RibbonPicture.ofGraph G).map φ) :
    IsClosedCutOut φ T G := by
  have hinj := hφ.1.injective
  have himm := fun x => (hφ.bijective_mfderiv x).1
  have hcov : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∈ φ '' closedBox →
      ∃ σ, ∃ u ∈ G.domain σ, φ (G.curve σ u) = T.1.curve e t := fun e t ht hm => by
    have hmem : ((T.1.band e t, ⟨T.1.curve e t, (1 : ℝ) • T.1.velocity e t⟩, T.1.strandColour e) :
        RibbonPoint κ I M) ∈ ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)).ribbons :=
      ⟨⟨e, t, ht, 1, one_pos, rfl⟩, hm⟩
    rw [h] at hmem
    obtain ⟨_, ⟨σ, u, hu, r, -, rfl⟩, hd⟩ := hmem
    exact ⟨σ, u, hu, congrArg (fun d : RibbonPoint κ I M => d.1.proj) hd⟩
  have hcoupon : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' closedBox →
      ∃ c₀, φ (G.coupon c₀ p) = T.1.coupon c p := fun c p hp hm => by
    have hmem : ((fun q : Icc (0 : ℝ × ℝ) 1 => T.1.coupon c q), T.1.label c) ∈
        ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)).coupons :=
      ⟨⟨c, rfl⟩, ⟨p, hp⟩, hm⟩
    rw [h] at hmem
    obtain ⟨_, ⟨c₀, rfl⟩, hd⟩ := hmem
    exact ⟨c₀, congrFun (congrArg Prod.fst hd) ⟨p, hp⟩⟩
  refine ⟨⟨hφ.2.1, hinj, himm, fun σ u hu => ?_, ?_, fun c p hp => (hG.coupon_mem c p hp).1,
    fun σ => ?_, fun c => ?_,
    fun e t ht hm => hcov e t ht (image_mono modelBox_subset_closedBox hm), fun c p hp hm => ?_⟩,
    hcov, fun c p hp hm => ?_⟩
  · rcases σ with i | i
    · exact .inl (hG.loop_mem i u).1
    by_cases hi : u ∈ Ioo (0 : ℝ) 1
    · exact .inl (hG.edge_mem i u hi)
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, u = ((b : ℕ) : ℝ) := by
      rcases eq_or_lt_of_le hu.1 with h0 | h0
      · exact ⟨0, by simp [h0]⟩
      rcases eq_or_lt_of_le hu.2 with h1 | h1
      · exact ⟨1, by simp [h1]⟩
      exact absurd ⟨h0, h1⟩ hi
    rcases hx : G.endpoint (i, b) with ⟨c, p⟩ | k
    · refine .inl ?_
      show (G.edge i ((b : ℕ) : ℝ)).proj ∈ modelBox
      rw [(G.attached i b c p hx).2.2.1]
      exact (hG.coupon_mem c _ ((G.label c).portPoint_mem p)).1
    · exact .inr ⟨i, b, rfl, rfl, k, hx⟩
  · rintro _ _ ⟨i, b, rfl, rfl, hb⟩ hm
    exact (hm 1).ne (hG.free_mem i b hb).2.1
  · have key := exists_increasing_parameter (h.trans (G.ofGraph_map hφ.2.1 hinj himm).symm) σ
    rcases σ with i | i <;> exact key
  · have hmem : (φ ∘ (fun q : Icc (0 : ℝ × ℝ) 1 => G.coupon c q), G.label c) ∈
        ((RibbonPicture.ofGraph G).map φ : RibbonPicture κ Coupon I M).coupons :=
      ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [← h] at hmem
    obtain ⟨⟨c', hc'⟩, -⟩ := hmem
    exact ⟨c', congrArg Prod.snd hc', fun p hp => congrFun (congrArg Prod.fst hc') ⟨p, hp⟩⟩
  · obtain ⟨c₀, hc₀⟩ := hcoupon c p hp (image_mono modelBox_subset_closedBox hm)
    exact ⟨c₀, p, hp, hc₀⟩
  · obtain ⟨c₀, hc₀⟩ := hcoupon c p hp hm
    exact hc₀ ▸ mem_image_of_mem φ (hG.coupon_mem c₀ p hp).1

end Published2.Links.RibbonSkein

end
