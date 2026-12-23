/-
The skein module over the complement of the intervals of banded points is that over the complement
of their centres.
-/
import Canon.Lemmas.FurtherNotions.PointAction.ArcFlow
import Canon.Lemmas.FurtherNotions.PointAction.Engulf
import Canon.Lemmas.FurtherNotions.PointAction.MarkedIntervals
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Lemmas.Skein.OpensChart
import Canon.QuantumRep.OperatorSpace

/-!
# Skeins off the intervals and skeins off the centres

Let `P` be banded points of a surface `S`.  The surface without the intervals of `P` lies in the
surface without their centres, and every compact part of the latter is moved off the intervals by
the flow that shrinks the intervals to their centres, run backwards.  So the two thickened surfaces
have the same skein module.

## Main results

* `FurtherNotions.PointAction.exists_stretchFlow`: the flow run backwards.
* `FurtherNotions.PointAction.bijective_map_punctured`: the comparison of the skein modules.
-/

open Set Function Filter TopologicalSpace Skein QuantumRep
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.PointAction

variable {S : BordismB.ExtendedSurface} (P : WRT.BandedPoints S)

/-- The surface without the intervals lies in the surface without their centres. -/
theorem punctured_intervalSet_le : punctured (intervalSet P) ≤ punctured (markedPoints P) :=
  compl_subset_compl.2 (closure_mono (markedPoints_subset_intervalSet P))

/-- **Moving compact sets off the intervals.**  A smooth family of diffeomorphisms of the surface
keeps the centres and the complement of the intervals for the times `s ≥ 0`, and moves every
compact set without centres off the intervals at last. -/
theorem exists_stretchFlow :
    ∃ Θ : ℝ → S.surface.carrier → S.surface.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S.surface.carrier => Θ p.1 p.2) ∧
      Θ 0 = id ∧ (∀ s, Injective (Θ s)) ∧
      (∀ s, S.surface.orientation.Preserves S.surface.orientation (Θ s)) ∧
      (∀ s, 0 ≤ s → ∀ x ∈ punctured (markedPoints P), Θ s x ∈ punctured (markedPoints P)) ∧
      (∀ s, 0 ≤ s → ∀ x ∈ punctured (intervalSet P), Θ s x ∈ punctured (intervalSet P)) ∧
      ∀ C : Set S.surface.carrier, IsCompact C → C ⊆ punctured (markedPoints P) →
        ∃ s, 0 ≤ s ∧ Θ s '' C ⊆ punctured (intervalSet P) := by
  obtain ⟨Θ, hΘ, h0, hadd, ho, harc⟩ := exists_shrinkFlow P.contMDiffOn_interval
    P.mfderivWithin_interval_ne_zero P.interval_injective
  have hleft : ∀ s x, Θ s (Θ (-s) x) = x := fun s x => by rw [← hadd, add_neg_cancel, h0]
  have hV : ∀ x, x ∈ punctured (markedPoints P) ↔ x ∉ markedPoints P := fun x => by
    change x ∉ closure (markedPoints P) ↔ _
    rw [(isClosed_markedPoints P).closure_eq]
  have hU : ∀ x, x ∈ punctured (intervalSet P) ↔ x ∉ intervalSet P := fun x => by
    change x ∉ closure (intervalSet P) ↔ _
    rw [(isClosed_intervalSet P).closure_eq]
  have hback : ∀ s, 0 ≤ s → ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x, P.interval i t = Θ (-s) x →
      P.interval i (Real.exp (-s) * t) = x := fun s hs i t ht x h => by
    rw [← harc i s hs t ht, h, hleft]
  refine ⟨fun s => Θ (-s), hΘ.comp (contMDiff_fst.neg.prodMk contMDiff_snd),
    funext fun x => (congrArg (Θ · x) neg_zero).trans (h0 x),
    fun s x y h => ((hleft s x).symm.trans (congrArg (Θ s) h)).trans (hleft s y),
    fun s => ho _ _, fun s hs x hx => ?_, fun s hs x hx => ?_, fun C hC hCV => ?_⟩
  · rw [hV] at hx ⊢
    rintro ⟨i, hi⟩
    exact hx ⟨i, by simpa using hback s hs i 0 (by norm_num) x hi⟩
  · rw [hU] at hx ⊢
    intro h
    obtain ⟨i, t, ht, hi⟩ := (mem_intervalSet P).1 h
    have he : |Real.exp (-s)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by linarith)
    exact hx ((mem_intervalSet P).2 ⟨i, _, abs_le.1 ((abs_mul _ _).trans_le
      (mul_le_one₀ he (abs_nonneg t) (abs_le.2 ht))), hback s hs i t ht x hi⟩)
  · -- the intervals shrink into the complement of the compact set
    have hev : ∀ i, ∀ᶠ s in atTop, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i (Real.exp (-s) * t) ∉ C := by
      intro i
      have hc : ContinuousAt (P.interval i) 0 :=
        (P.contMDiffOn_interval i).continuousOn.continuousAt
          (Icc_mem_nhds (by norm_num) (by norm_num))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds
        (hC.isClosed.isOpen_compl.mem_nhds fun h => (hV _).1 (hCV h) ⟨i, rfl⟩))
      have hlim : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      filter_upwards [hlim.eventually_lt_const hδ] with s hs t ht
      refine hball ?_
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le (abs_le.2 ht)).trans_lt hs
    obtain ⟨s, hs, hs0⟩ := ((eventually_all.2 hev).and (eventually_ge_atTop 0)).exists
    refine ⟨s, hs0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (hU _).2 fun h => ?_
    obtain ⟨i, t, ht, hi⟩ := (mem_intervalSet P).1 h
    exact hs i t ht (by rwa [hback s hs0 i t ht x hi])

/-- **Skeins off the intervals and off the centres.**  The inclusion of the thickened surface
without the intervals of the banded points into the thickened surface without their centres
induces a bijection of skein modules. -/
theorem bijective_map_punctured (R : Type*) [CommRing R] (A : Rˣ) :
    Bijective (SkeinModule.map
      (thickenedOrientation (S.surface.orientation.restrictOpens (punctured (intervalSet P))))
      (thickenedOrientation (S.surface.orientation.restrictOpens (punctured (markedPoints P)))) R A
      (Prod.map (Opens.inclusion (punctured_intervalSet_le P)) id)) := by
  set o := S.surface.orientation
  set V := punctured (markedPoints P)
  set U := punctured (intervalSet P)
  have hUV : U ≤ V := punctured_intervalSet_le P
  let oV := thickenedOrientation (o.restrictOpens V)
  let W : Opens (V × ℝ) :=
    ⟨{p | (p.1 : S.surface.carrier) ∈ U}, U.2.preimage (continuous_subtype_val.comp continuous_fst)⟩
  obtain ⟨Θ, hΘ, h0, hinj, ho, hkeepV, hkeepU, hcompact⟩ := exists_stretchFlow P
  -- the push of a compact set off the intervals
  have hW : Bijective (SkeinModule.map (oV.restrictOpens W) oV R A (Subtype.val : W → V × ℝ)) := by
    refine bijective_map_subtype_val_of_push (by simp) oV R A W fun C hC => ?_
    obtain ⟨s, hs, hsC⟩ := hcompact ((fun p : V × ℝ => (p.1 : S.surface.carrier)) '' C)
      (hC.image (continuous_subtype_val.comp continuous_fst)) (by
        rintro _ ⟨p, -, rfl⟩
        exact p.1.2)
    have hτ : ∀ u, 0 ≤ s * Real.smoothTransition u := fun u =>
      mul_nonneg hs (Real.smoothTransition.nonneg u)
    let k : ℝ → V → V := fun u x => ⟨Θ (s * Real.smoothTransition u) x, hkeepV _ (hτ u) x x.2⟩
    have hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × V => k p.1 p.2 :=
      (ContMDiff.subtypeVal_comp_iff V _).1 (hΘ.comp
        (((contDiff_const.mul Real.smoothTransition.contDiff).contMDiff.comp contMDiff_fst).prodMk
          (contMDiff_subtype_val.comp contMDiff_snd)))
    have hku : ∀ u, ContMDiff (𝓡 2) (𝓡 2) ∞ (k u) := fun u =>
      hk.comp (contMDiff_const.prodMk contMDiff_id)
    have hΘu : ∀ u, ContMDiff (𝓡 2) (𝓡 2) ∞ (Θ u) := fun u =>
      hΘ.comp (contMDiff_const.prodMk contMDiff_id)
    have hko : ∀ u, (o.restrictOpens V).Preserves (o.restrictOpens V) (k u) := fun u =>
      Manifold.Orientation.preserves_restrictOpens_of_comp (j := Θ (s * Real.smoothTransition u))
        (fun _ => rfl) (fun v => (hku u v).mdifferentiableAt (by simp))
        (fun x _ => (hΘu _ x).mdifferentiableAt (by simp)) (fun x _ => ho _ x)
    have hkinj : ∀ u, Injective (k u) := fun u x y h =>
      Subtype.ext (hinj _ (congrArg Subtype.val h))
    refine ⟨fun u => Prod.map (k u) id, ?_, fun u => (hkinj u).prodMap injective_id,
      fun u => preserves_prodMap_id_of_contMDiff (hku u) (hko u), ?_,
      fun u p hp => hkeepU _ (hτ u) _ hp, ?_⟩
    · exact (hk.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp contMDiff_snd)
    · funext p
      refine Prod.ext (Subtype.ext ?_) rfl
      show Θ (s * Real.smoothTransition 0) p.1 = p.1
      rw [Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero, h0, id]
    · rintro _ ⟨p, hp, rfl⟩
      show Θ (s * Real.smoothTransition 1) p.1 ∈ U
      rw [Real.smoothTransition.one_of_one_le le_rfl, mul_one]
      exact hsC ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  -- the thickened surface without the intervals is the open part `W`
  let oU := thickenedOrientation (o.restrictOpens U)
  have hι : ContMDiff (𝓡 2) (𝓡 2) ∞ (Opens.inclusion hUV) := contMDiff_inclusion hUV
  have hinclC := contMDiff_prodMap_id hι
  have hincl := preserves_prodMap_id_of_contMDiff hι (SkeinModule.preserves_inclusion o hUV)
  let g : W → U × ℝ := fun w => (⟨w.1.1, w.2⟩, w.1.2)
  let g' : U × ℝ → W := fun p => ⟨(Opens.inclusion hUV p.1, p.2), p.1.2⟩
  have hfst : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ fun w : W => (w.1.1 : S.surface.carrier) :=
    contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_subtype_val)
  have hg : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ g :=
    ((ContMDiff.subtypeVal_comp_iff U fun w : W => (⟨w.1.1, w.2⟩ : U)).1 hfst).prodMk
      (contMDiff_snd.comp contMDiff_subtype_val)
  have hg' : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ g' :=
    (ContMDiff.subtypeVal_comp_iff W g').1 hinclC
  have hgo' : oU.Preserves (oV.restrictOpens W) g' := fun p =>
    preservesAt_restrictOpens_of_comp (hg'.mdifferentiableAt (by simp)) (hincl p)
  have hgo : (oV.restrictOpens W).Preserves oU g := fun w =>
    Manifold.Orientation.PreservesAt.of_comp_left (hincl (g w))
      (show (oV.restrictOpens W).PreservesAt oV (Prod.map (Opens.inclusion hUV) id ∘ g) w from
        oV.restrictOpens_preserves W w)
      (hinclC.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
  have hgg' : LeftInverse g g' := fun _ => rfl
  have hg'g : LeftInverse g' g := fun _ => rfl
  have h1 := SkeinModule.map_comp_map_of_leftInverse (R := R) (A := A) hg hg'g.injective hgo hg'
    hgg'.injective hgo' hgg'
  have h2 := SkeinModule.map_comp_map_of_leftInverse (R := R) (A := A) hg' hgg'.injective hgo' hg
    hg'g.injective hgo hg'g
  have hb : Bijective (SkeinModule.map oU (oV.restrictOpens W) R A g') :=
    ⟨LeftInverse.injective (g := SkeinModule.map (oV.restrictOpens W) oU R A g)
        fun x => LinearMap.congr_fun h1 x,
      RightInverse.surjective (g := SkeinModule.map (oV.restrictOpens W) oU R A g)
        fun x => LinearMap.congr_fun h2 x⟩
  have e := SkeinModule.map_comp (R := R) (A := A)
    (contMDiff_subtype_val (U := W) (I := (𝓡 2).prod 𝓘(ℝ, ℝ))) Subtype.val_injective
    (oV.restrictOpens_preserves W) hg' hgg'.injective hgo'
  show Bijective (SkeinModule.map oU oV R A ((Subtype.val : W → V × ℝ) ∘ g'))
  rw [e]
  exact hW.comp hb

end FurtherNotions.PointAction
