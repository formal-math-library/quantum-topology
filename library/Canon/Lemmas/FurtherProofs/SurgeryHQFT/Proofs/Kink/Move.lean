/-
Graph braids carried along by isotopies of space onto the drawing of another word.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Straight.Moved
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.SumPrinciple.GermNormalisation
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.Twist
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.DrawnStrand
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Kink.Following
import Canon.Lemmas.Topology.TorusUntwist

/-!
# Moving a graph braid

An isotopy of space that takes the drawn coupons to the drawn coupons in the same places among
more slots, and every drawn loop of the old word onto that of the new one, takes a loose graph
braid to a loose one.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_move`: the moved graph braid.
-/

open Set Filter Function CategoryTheory TensorCat DefectTQFT HQFT
open Braid Braid.ClosedBraid IsotopyExtension
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.GraphBraid

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- **A graph braid moved to another word.** -/
theorem exists_move (Q : GraphBraid P) (hQ : Q.IsLoose) {M : ℕ} (hM : Q.slots ≤ M)
    (w : List (Fin (M - 1) × Bool))
    {H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hH : IsAmbientIsotopyRel ∅ H)
    (hbox : ∀ c, ∀ᶠ q in 𝓝ˢ box,
      H 1 (drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) q) =
        drawnCoupon M (Q.first + P.portStart c) (P.graph.size c) q)
    (hloop : ∀ i : Fin Q.slots, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧
      (∀ t, f (t + 2 * Real.pi) = f t + 2 * Real.pi) ∧
      ∀ t, H 1 (drawnLoop Q.word i t) = drawnLoop w (i.castLE hM) (f t))
    (hcover : ∀ i, ∃ j : Fin Q.slots, (strandPerm w).SameCycle (j.castLE hM) i) :
    ∃ Q' : GraphBraid P, Q'.IsLoose ∧ Q'.slots = M ∧ Q'.first = Q.first ∧
      (∀ a, ∀ᶠ q in 𝓝ˢ box, Q'.arc a q = H 1 (Q.arc a q)) ∧
      ∃ hc : Q'.components = Q.components, ∀ c,
        Q'.framingDefect c = (Q.tube.corePair (c.cast hc)).sphereLinkingNumber 0 1 -
          ReshetikhinTuraev.linkingMatrix w
            (ReshetikhinTuraev.Component.mk w ((Q.componentSlot (c.cast hc)).castLE hM))
            (ReshetikhinTuraev.Component.mk w ((Q.componentSlot (c.cast hc)).castLE hM)) := by
  classical
  have hpi := Real.pi_pos
  set π := strandPerm Q.word with hπ
  set π' := strandPerm w with hπ'
  let ι : Fin Q.slots → Fin M := fun i => i.castLE hM
  choose f hfs hfd hfp hfl using hloop
  have hHs : ContDiff ℝ ∞ (H 1) := hH.1.comp (contDiff_const.prodMk contDiff_id)
  have hHi : Injective (H 1) := by
    obtain ⟨⟨_, -, hl, -⟩, -⟩ := hH.2.2 1
    exact hl.injective
  have hsur : ∀ i, Surjective (f i) := fun i =>
    Circle.surjective_of_add_int_mul_two_pi (hfs i).continuous
      (Knot.Link.add_int_mul_two_pi_of_add_two_pi (hfp i))
  -- every old strand runs onto the new one along an increasing change of angle
  have hstrand : ∀ i, ∃ Ψ : ℝ → ℝ, ContDiff ℝ ∞ Ψ ∧ (∀ θ, 0 < deriv Ψ θ) ∧ Surjective Ψ ∧
      ∀ θ, H 1 (drawnStrand Q.word i θ) = drawnStrand w (ι i) (Ψ θ) := fun i => by
    set p : ℝ := (minimalPeriod π i : ℝ) with hp
    set p' : ℝ := (minimalPeriod π' (ι i) : ℝ) with hp'
    have hp0 : 0 < p := Nat.cast_pos.2 (minimalPeriod_pos π i)
    have hp0' : 0 < p' := Nat.cast_pos.2 (minimalPeriod_pos π' (ι i))
    refine ⟨fun θ => p' * f i (θ / p),
      contDiff_const.mul ((hfs i).comp (contDiff_id.div_const p)), fun θ => ?_, fun y => ?_,
      fun θ => ?_⟩
    · show 0 < deriv (fun y => p' * (f i ∘ fun x => x / p) y) θ
      rw [((((hfs i).differentiable (by simp)) (θ / p)).hasDerivAt.comp θ
        ((hasDerivAt_id' θ).div_const p) |>.const_mul p').deriv]
      have := hfd i (θ / p)
      positivity
    · obtain ⟨t, ht⟩ := hsur i (y / p')
      refine ⟨p * t, ?_⟩
      simp only [mul_div_cancel_left₀ _ hp0.ne', ht]
      field_simp
    · have h := hfl i (θ / p)
      rw [drawnLoop_eq_drawnStrand, drawnLoop_eq_drawnStrand, ← hp,
        mul_div_cancel₀ _ hp0.ne'] at h
      exact h
  -- cycles
  have hsame : ∀ i j, π'.SameCycle (ι i) (ι j) ↔ π.SameCycle i j := fun i j => by
    obtain ⟨Ψi, -, -, hsi, hi⟩ := hstrand i
    obtain ⟨Ψj, -, -, -, hj⟩ := hstrand j
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨θ, hθ⟩ := hsi (Ψj 0 + n * (2 * Real.pi))
      have h : H 1 (drawnStrand Q.word i θ) = H 1 (drawnStrand Q.word j 0) := by
        rw [hi, hj, hθ, drawnStrand_add_int, hn]
      obtain ⟨m, -, hm⟩ := (drawnStrand_eq_iff _).1 (hHi h)
      exact ⟨m, hm⟩
    · rintro ⟨n, hn⟩
      have h : drawnStrand Q.word i (0 + n * (2 * Real.pi)) = drawnStrand Q.word j 0 := by
        rw [drawnStrand_add_int, hn]
      have h' := congrArg (H 1) h
      rw [hi, hj] at h'
      obtain ⟨m, -, hm⟩ := (drawnStrand_eq_iff _).1 h'
      exact ⟨m, hm⟩
  -- the coupons stand at the same places
  have hline : ∀ a : P.graph.Arc, ∀ θ : ℝ, |θ| ≤ Real.pi / 4 →
      H 1 (drawnStrand Q.word (Q.slot a) θ) = drawnStrand w (ι (Q.slot a)) θ := fun a θ hθ => by
    have h2 : |θ| ≤ Real.pi / 2 := hθ.trans (by linarith)
    rw [drawnStrand_of_abs_le _ _ h2, drawnStrand_of_abs_le _ _ h2]
    obtain ⟨hl, hr⟩ := abs_le.1 hθ
    set t : ℝ := (1 - θ / (Real.pi / 4)) / 2 with ht
    have e : Real.pi / 4 * (1 - 2 * t) = θ := by
      rw [ht]
      field_simp
      ring
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      have h1 : θ / (Real.pi / 4) ≤ 1 := (div_le_one (by positivity)).2 hr
      have h0 : -1 ≤ θ / (Real.pi / 4) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      constructor <;> rw [ht] <;> linarith
    have h := (hbox a.1).self_of_nhdsSet (portPlace (P.graph.size a.1) a.2 (1 / 2), t, 0)
      ⟨P.graph.portPlace_mem a, htI, by norm_num⟩
    rw [drawnCoupon_port a.2.isLt (Q.slot a) (Q.slot_eq a),
      drawnCoupon_port a.2.isLt (ι (Q.slot a)) (by simpa [ι] using Q.slot_eq a), e] at h
    exact h
  -- the arcs
  have harc : ∀ a, ∃ (r : ℕ) (Ψ : ℝ → ℝ), 0 < r ∧ ContDiff ℝ ∞ Ψ ∧ (∀ θ, 0 < deriv Ψ θ) ∧
      Ψ (Real.pi / 4) = Real.pi / 4 ∧
      Ψ (drawnAngle (Q.turns a) 1) = drawnAngle r 1 ∧
      (π' ^ r) (ι (Q.slot a)) = ι (Q.slot (P.graph.perm a)) ∧
      (∀ i, 0 < i → i < r → ∀ a', (π' ^ i) (ι (Q.slot a)) ≠ ι (Q.slot a')) ∧
      ∀ θ, H 1 (drawnStrand Q.word (Q.slot a) θ) = drawnStrand w (ι (Q.slot a)) (Ψ θ) := fun a => by
    obtain ⟨Ψ₀, hs, hd, -, he⟩ := hstrand (Q.slot a)
    have hab : |(Real.pi / 4)| ≤ Real.pi / 4 := by rw [abs_of_pos (by positivity)]
    obtain ⟨i₀, hi₀, hk₀⟩ := (drawnStrand_eq_iff w).1
      ((he (Real.pi / 4)).symm.trans (hline a _ hab))
    let Ψ : ℝ → ℝ := fun θ => Ψ₀ θ - i₀ * (2 * Real.pi)
    have hΨd : ∀ θ, 0 < deriv Ψ θ := fun θ => by
      show 0 < deriv (fun θ => Ψ₀ θ - i₀ * (2 * Real.pi)) θ
      rw [deriv_sub_const]
      exact hd θ
    have hΨs : ContDiff ℝ ∞ Ψ := hs.sub contDiff_const
    have hΨe : ∀ θ, H 1 (drawnStrand Q.word (Q.slot a) θ) =
        drawnStrand w (ι (Q.slot a)) (Ψ θ) := fun θ => by
      rw [he, show Ψ₀ θ = Ψ θ + i₀ * (2 * Real.pi) by simp [Ψ], drawnStrand_add_int, hk₀]
    have hΨm : StrictMono Ψ := strictMono_of_deriv_pos hΨd
    have hΨ4 : Ψ (Real.pi / 4) = Real.pi / 4 := by simp [Ψ, hi₀]
    -- the far end
    set θe := drawnAngle (Q.turns a) 1 with hθe
    have hend : H 1 (drawnStrand Q.word (Q.slot a) θe) =
        drawnStrand w (ι (Q.slot (P.graph.perm a))) (-(Real.pi / 4)) := by
      rw [hθe, drawnAngle_one _,
        show 2 * Real.pi * (Q.turns a : ℝ) = ((Q.turns a : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring,
        drawnStrand_add_int, zpow_natCast, Q.turns_end]
      exact hline _ _ (by rw [abs_neg]; exact hab)
    obtain ⟨n, hn, hnk⟩ := (drawnStrand_eq_iff w).1 ((hΨe θe).symm.trans hend)
    have hr1 : (1 : ℝ) ≤ Q.turns a := by exact_mod_cast Q.turns_pos a
    have hlt : Real.pi / 4 < θe := by
      rw [hθe, drawnAngle_one _]
      nlinarith
    have hn0 : 0 < n := by
      have h := hΨm hlt
      rw [hΨ4, hn] at h
      have : (0 : ℝ) < n := by nlinarith
      exact_mod_cast this
    lift n to ℕ using hn0.le
    refine ⟨n, Ψ, by exact_mod_cast hn0, hΨs, hΨd, hΨ4, ?_, by simpa using hnk, ?_, hΨe⟩
    · rw [hn, drawnAngle_one _]
      push_cast
      ring
    · intro i hi hin a' h
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
      have hi2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hin
      obtain ⟨θ, hθ, hΨθ⟩ := intermediate_value_Icc hlt.le hΨs.continuous.continuousOn
        (show (i : ℝ) * (2 * Real.pi) ∈ Icc (Ψ (Real.pi / 4)) (Ψ θe) by
          rw [hΨ4, hn]
          constructor <;> push_cast <;> nlinarith)
      have e : H 1 (drawnStrand Q.word (Q.slot a) θ) = H 1 (drawnStrand Q.word (Q.slot a') 0) := by
        rw [hΨe, hΨθ, hline a' 0 (by rw [abs_zero]; positivity)]
        rw [show (i : ℝ) * (2 * Real.pi) = 0 + ((i : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          drawnStrand_add_int, zpow_natCast, h]
      obtain ⟨m, hm, hmk⟩ := (drawnStrand_eq_iff _).1 (hHi e)
      rw [zero_add] at hm
      obtain ⟨hθ1, hθ2⟩ := hθ
      rw [hθe, drawnAngle_one _] at hθ2
      have hm0 : (0 : ℝ) < m := by nlinarith
      have hmr : (m : ℝ) < Q.turns a := by nlinarith
      lift m to ℕ using (by exact_mod_cast hm0.le)
      rw [zpow_natCast] at hmk
      exact Q.turns_between a m (by exact_mod_cast hm0) (by exact_mod_cast hmr) a' hmk
  choose r Ψ hr hΨs hΨd hΨ0 hΨ1 hrk hrb hΨe using harc
  -- a compact set of the thickened graph, off the link
  have hcc : ∀ c, ∃ K : Set (ℝ × ℝ × ℝ), IsCompact K ∧ box ⊆ interior K ∧ ∀ q ∈ K,
      (∀ i t, Q.link i t ≠ drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) q) ∧
      P.graph.coupon c q = Q.surgery (Knot.stereoInv
        (drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) q)) ∧
      H 1 (drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) q) =
        drawnCoupon M (Q.first + P.portStart c) (P.graph.size c) q := fun c => by
    obtain ⟨U, hU, hbU, hUp⟩ := mem_nhdsSet_iff_exists.1 ((Q.coupon_eq c).and (hbox c))
    obtain ⟨K, hK, hbK, hKU⟩ := exists_compact_between
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact box) hU hbU
    exact ⟨K, hK, hbK, fun q hq => ⟨(hUp (hKU hq)).1.1, (hUp (hKU hq)).1.2, (hUp (hKU hq)).2⟩⟩
  choose Kc hKc hbKc hKcp using hcc
  have hca : ∀ a, ∃ (U K : Set (ℝ × ℝ × ℝ)), IsOpen U ∧ ContDiffOn ℝ ∞ (Q.arc a) U ∧
      InjOn (Q.arc a) U ∧ (∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
        RibbonGraphB.spaceOrientation).PreservesAt (Manifold.Orientation.euclidean 3)
          (Q.arc a) p) ∧
      IsCompact K ∧ box ⊆ interior K ∧ K ⊆ U ∧ ∀ q ∈ K, (∀ i t, Q.link i t ≠ Q.arc a q) ∧
        P.graph.arc a q = Q.surgery (Knot.stereoInv (Q.arc a q)) := fun a => by
    obtain ⟨V, hV, hbV, hVs, hVi, hVo⟩ := Q.isSpaceBox_arc a
    obtain ⟨U, hU, hbU, hUp⟩ := mem_nhdsSet_iff_exists.1 (Q.arc_eq a)
    obtain ⟨K, hK, hbK, hKU⟩ := exists_compact_between
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) : IsCompact box) (hV.inter hU)
      (subset_inter hbV hbU)
    exact ⟨V, K, hV, hVs, hVi, hVo, hK, hbK, hKU.trans inter_subset_left,
      fun q hq => hUp (hKU hq).2⟩
  choose Va Ka hVa hVas hVai hVao hKa hbKa hKaV hKap using hca
  have hdc : ∀ c, Continuous
      (drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c)) := fun c => by
    unfold drawnCoupon spacePoint
    refine (contDiff_cyl (f := fun q : ℝ × ℝ × ℝ => pagePos Q.slots _)
      ((contDiff_pagePos _).comp ?_) (contDiff_const.mul (contDiff_const.sub
        (contDiff_const.mul (contDiff_fst.comp contDiff_snd))))).continuous
    exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_fst.mul contDiff_const))).sub
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_snd.comp contDiff_snd).div_const _)).mul
        contDiff_const)
  set T := (⋃ c, drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) '' Kc c) ∪
    ⋃ a, Q.arc a '' Ka a with hTdef
  have hT : IsCompact T := (isCompact_iUnion fun c => (hKc c).image (hdc c)).union
    (isCompact_iUnion fun a => (hKa a).image_of_continuousOn
      ((hVas a).continuousOn.mono (hKaV a)))
  have hTlink : ∀ y ∈ T, ∀ i t, Q.link i t ≠ y := by
    rintro y (hy | hy) i t <;> obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
    exacts [(hKcp j q hq).1 i t, (hKap j q hq).1 i t]
  -- the parameters of the components are restored
  let γ : Fin Q.components → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun c => drawnLoop w (ι (Q.componentSlot c))
  have hγH : ∀ c t, γ c (f (Q.componentSlot c) t) = H 1 (Q.link c t) := fun c t => by
    rw [Q.link_eq]
    exact (hfl _ t).symm
  have hγs : ∀ c, ContDiff ℝ ∞ (γ c) := fun c =>
    (contDiff_drawnStrand w _).comp (contDiff_const.mul contDiff_id)
  obtain ⟨R, hR, hRT, hR1⟩ := exists_reparam_fixing (hT.image hHs.continuous).isClosed
    (γ := γ) hγs
    (fun c s => by
      obtain ⟨t, rfl⟩ := hsur (Q.componentSlot c) s
      rw [← hfp, hγH, hγH, Q.link.periodic c t])
    (fun i j s t e => by
      obtain ⟨s', rfl⟩ := hsur (Q.componentSlot i) s
      obtain ⟨t', rfl⟩ := hsur (Q.componentSlot j) t
      rw [hγH, hγH] at e
      obtain ⟨rfl, n, hn⟩ := Q.link.injective (hHi e)
      refine ⟨rfl, n, ?_⟩
      have hp : Periodic (fun t => f (Q.componentSlot i) t - t) (2 * Real.pi) := fun t => by
        simp only [hfp]
        ring
      have := hp.int_mul n t'
      rw [show s' = t' + n * (2 * Real.pi) by linarith]
      linarith)
    (fun c t => by
      have h := (((contDiff_drawnStrand w (ι (Q.componentSlot c))).differentiable (by simp)) _
        ).hasDerivAt.scomp t ((hasDerivAt_id' t).const_mul
          (minimalPeriod π' (ι (Q.componentSlot c)) : ℝ))
      show deriv (drawnStrand w (ι (Q.componentSlot c)) ∘ fun t => _ * t) t ≠ 0
      rw [h.deriv]
      exact smul_ne_zero (by simpa using (minimalPeriod_pos π' _).ne')
        (deriv_drawnStrand_ne_zero w _ _))
    (fun c s => by
      rintro ⟨y, hy, hye⟩
      obtain ⟨t, rfl⟩ := hsur (Q.componentSlot c) s
      rw [hγH] at hye
      exact hTlink y hy c t (hHi hye).symm)
    (fun c => hfs _) (fun c => hfd _) (fun c => hfp _)
  have hI := hH.comp hR
  let F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => R 1 (H 1 y)
  have hFi : Injective F := by
    obtain ⟨⟨_, -, hl, -⟩, -⟩ := hI.2.2 1
    exact hl.injective
  -- a diffeomorphism of compact support with the same effect on the graph and the link
  obtain ⟨rad, hrad⟩ := (hT.union (isCompact_iUnion fun c =>
    (Q.link.periodic c).compact_of_continuous Real.two_pi_pos.ne'
      (Q.link.contDiff c).continuous)).isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨D, KD, hKD, hDK, hDo, hDF⟩ := exists_compactlySupported_eqOn (J := F)
    (hI.1.comp (contDiff_const.prodMk contDiff_id)) hFi (fun y => hI.det_pos 1 y) rad
  have hDT : ∀ y ∈ T, D y = H 1 y := fun y hy => by
    rw [hDF (hrad (Or.inl hy))]
    exact hRT _ (mem_image_of_mem _ hy)
  have hDL : ∀ c t, D (Q.link c t) = F (Q.link c t) := fun c t =>
    hDF (hrad (Or.inr (mem_iUnion.2 ⟨c, mem_range_self t⟩)))
  set Ξ := Knot.stereoExtendDiffeo D hKD hDK with hΞdef
  have hΞo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ξ :=
    preserves_stereoExtendDiffeo hKD hDK hDo
  let L' := Q.link.mapDiffeo D
  let T' : Knot.Tube L'.toSphere := (Q.tube.mapDiffeo Ξ).copy _ fun i t =>
    (Knot.stereoExtend_stereoInv D (Q.link i t)).symm
  have hlk : ∀ c, (T'.corePair c).sphereLinkingNumber 0 1 =
      (Q.tube.corePair c).sphereLinkingNumber 0 1 := fun c => by
    rw [show T'.corePair c = (Q.tube.corePair c).mapDiffeo Ξ from Knot.Link.ext fun j t => rfl,
      Knot.Link.sphereLinkingNumber_mapDiffeo _ Ξ hΞo]
  have hσ'y : ∀ y, (Q.surgery ∘ Ξ.symm) (Knot.stereoInv (D y)) = Q.surgery (Knot.stereoInv y) :=
    fun y => by
      rw [comp_apply, ← Knot.stereoExtend_stereoInv D,
        ← Knot.stereoExtendDiffeo_apply D hKD hDK, Diffeomorph.symm_apply_apply]
  have hmem : ∀ c q, q ∈ Kc c →
      drawnCoupon Q.slots (Q.first + P.portStart c) (P.graph.size c) q ∈ T :=
    fun c q hq => Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)
  have hmema : ∀ a q, q ∈ Ka a → Q.arc a q ∈ T :=
    fun a q hq => Or.inr (mem_iUnion.2 ⟨a, mem_image_of_mem _ hq⟩)
  refine ⟨{
    slots := M
    components := Q.components
    word := w
    first := Q.first
    first_add_ports := Q.first_add_ports.trans hM
    slot := fun a => ι (Q.slot a)
    slot_eq := fun a => Q.slot_eq a
    turns := r
    turns_pos := hr
    turns_end := hrk
    turns_between := hrb
    componentSlot := fun c => ι (Q.componentSlot c)
    componentSlot_off := fun c a h => Q.componentSlot_off c a ((hsame _ _).1 h)
    componentSlot_unique := fun c c' h => Q.componentSlot_unique c c' ((hsame _ _).1 h)
    cover := fun i => by
      obtain ⟨j, hj⟩ := hcover i
      rcases Q.cover j with ⟨a, l, -, hl⟩ | ⟨c, hc⟩
      · left
        have hs : π'.SameCycle (ι (Q.slot a)) i :=
          ((hsame _ _).2 ⟨(l : ℤ), by rw [zpow_natCast]; exact hl⟩).trans hj
        obtain ⟨n, -, hn⟩ := hs.exists_pow_eq'
        rw [← hn]
        clear hn hs
        induction n with
        | zero => exact ⟨a, 0, hr a, rfl⟩
        | succ n ih =>
          obtain ⟨b, m, hm, hbm⟩ := ih
          rw [pow_succ', Equiv.Perm.mul_apply, ← hbm, ← Equiv.Perm.mul_apply, ← pow_succ']
          rcases (Nat.succ_le_of_lt hm).lt_or_eq with h | h
          · exact ⟨b, m + 1, h, rfl⟩
          · refine ⟨P.graph.perm b, 0, hr _, ?_⟩
            rw [show m + 1 = r b from h, hrk]
            rfl
      · exact Or.inr ⟨c, ((hsame _ _).2 hc).trans hj⟩
    link := L'
    link_eq := fun c t => by
      rw [show L' c t = D (Q.link c t) from rfl, hDL,
        show F (Q.link c t) = R 1 (H 1 (Q.link c t)) from rfl, ← hγH, hR1]
    tube := T'
    surgery := Q.surgery ∘ Ξ.symm
    isSurgeryMap := DefectTQFT.SurgeryHQFT.OpenBook.isSurgeryMap_comp_symm Q.isSurgeryMap _
      hΞo.diffeomorph_symm hΞo T' fun _ _ => rfl
    coupon_eq := fun c => by
      filter_upwards [mem_nhdsSet_iff_exists.2 ⟨_, isOpen_interior, hbKc c, Subset.rfl⟩] with q hq
      obtain ⟨h1, h2, h3⟩ := hKcp c q (interior_subset hq)
      rw [← h3, ← hDT _ (hmem c q (interior_subset hq))]
      exact ⟨fun i t e => h1 i t (D.injective e), h2.trans (hσ'y _).symm⟩
    arc := fun a => D ∘ Q.arc a
    isSpaceBox_arc := fun a => (Q.isSpaceBox_arc a).comp hDo
    arc_eq := fun a => by
      filter_upwards [mem_nhdsSet_iff_exists.2 ⟨_, isOpen_interior, hbKa a, Subset.rfl⟩] with q hq
      obtain ⟨h1, h2⟩ := hKap a q (interior_subset hq)
      exact ⟨fun i t e => h1 i t (D.injective e), h2.trans (hσ'y _).symm⟩ },
    fun a => ?_, rfl, rfl,
    fun a => mem_of_superset (isOpen_interior.mem_nhdsSet.2 (hbKa a))
      fun q hq => hDT _ (hmema a q (interior_subset hq)), rfl,
    fun c => by simp only [framingDefect, hlk]; rfl⟩
  -- loose again
  obtain ⟨τ, hτ, hτd, hτ0, hτ1, hτe⟩ := hQ a
  obtain ⟨hAd, hA, -⟩ := exists_drawnAngle_inverse (Q.turns_pos a)
  obtain ⟨-, -, g, hg, hgd, hgl, hgr⟩ := exists_drawnAngle_inverse (hr a)
  let θ₀ : ℝ → ℝ := fun t => drawnAngle (Q.turns a) (1 - τ t)
  refine ⟨fun t => 1 - g (Ψ a (θ₀ t)),
    contDiff_const.sub (hg.comp ((hΨs a).comp (hA.comp (contDiff_const.sub hτ)))), fun t => ?_,
    ?_, ?_, fun t ht => ?_⟩
  · have d1 := ((hτ.differentiable (by simp)) t).hasDerivAt.const_sub 1
    have d2 := ((hA.differentiable (by simp)) (1 - τ t)).hasDerivAt.comp t d1
    have d3 := (((hΨs a).differentiable (by simp)) (θ₀ t)).hasDerivAt.comp t d2
    have d4 := (((hg.differentiable (by simp)) (Ψ a (θ₀ t))).hasDerivAt.comp t d3).const_sub 1
    have e : deriv (fun t => 1 - g (Ψ a (θ₀ t))) t = deriv g (Ψ a (θ₀ t)) *
        (deriv (Ψ a) (θ₀ t) * (deriv (drawnAngle (Q.turns a)) (1 - τ t) * deriv τ t)) :=
      d4.deriv.trans (by ring)
    rw [e]
    exact mul_pos (hgd _) (mul_pos (hΨd a _) (mul_pos (hAd _) (hτd t)))
  · simp only [θ₀, hτ0, sub_zero, hΨ1, hgl, sub_self]
  · simp only [θ₀, hτ1, sub_self, drawnAngle_zero _, hΨ0]
    rw [← drawnAngle_zero (r a), hgl, sub_zero]
  · show D (Q.arc a (1 / 2, t, 0)) = drawnArc w (ι (Q.slot a)) (r a) (1 / 2, _, 0)
    rw [hDT _ (hmema a _ (interior_subset (hbKa a ⟨by norm_num, ht, by norm_num⟩))),
      drawnArc_mid, hτe t ht, drawnArc_mid, hΨe, sub_sub_cancel, hgr]

end FieldTheoryResults.SurgeryHQFT.GraphBraid

end
