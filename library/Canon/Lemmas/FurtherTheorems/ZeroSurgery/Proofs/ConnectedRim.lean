/-
Sheets with one curve in each part of the edge off the bands are banded.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GoodStep

/-!
# Sheets with a connected rim off the bands

If off the bands the rim in each part of the edge is connected, and the map has no lift to the reals
there, then the rim has no part to clear: a part of the edge bordered by the rim from one side
would be bordered by all of it and give a lift.  So the shifts of such a map that turns on the
sutures and climbs in the bands are banded.

## Main definitions

* `FurtherTheorems.ZeroSurgery.outerPart`
* `FurtherTheorems.ZeroSurgery.HasOneCurve`

## Main results

* `FurtherTheorems.ZeroSurgery.HasOneCurve.not_border`
* `FurtherTheorems.ZeroSurgery.isBanded_of_cleared`
* `FurtherTheorems.ZeroSurgery.isBanded_of_isShifted`
* `FurtherTheorems.ZeroSurgery.hasOneCurve_of_fibres`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- A map to the circle has a lift on a set that is cut by its level one into two sides. -/
theorem exists_lift_of_cut {X : Type*} [TopologicalSpace X] {A W : Set X} {f : X → ℂ}
    (hf : ContinuousOn f A) (h1 : ∀ x ∈ A, ‖f x‖ = 1)
    (hW : ∀ x ∈ A, f x ≠ 1 → ∀ᶠ y in 𝓝[A] x, y ∈ W ↔ x ∈ W)
    (hb : ∀ x ∈ A, f x = 1 → ∀ᶠ y in 𝓝[A] x, y ∈ W ↔ 0 < (f y).im) :
    ∃ θ : X → ℝ, ContinuousOn θ A ∧ ∀ x ∈ A, (Circle.exp (θ x) : ℂ) = f x := by
  classical
  set τ : X → ℝ := fun y => if y ∈ W then 2 * π else 0
  have hτ (y : X) : Circle.exp (τ y) = 1 := by
    simp only [τ]
    split_ifs
    · exact Circle.exp_two_pi
    · exact Circle.exp_zero
  have hre1 {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 < z.re) (him : z.im = 0) : z = 1 := by
    refine Complex.ext ?_ him
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply, him] at this
    rw [Complex.one_re]
    nlinarith
  refine ⟨fun y => Complex.arg (-f y) + π + τ y, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hfx : f x = 1
    · have hc : ContinuousWithinAt (fun y => Complex.arg (f y) + 2 * π) A x :=
        ((Complex.continuousAt_arg (by simp [hfx])).comp_continuousWithinAt (hf x hx)).add_const _
      have key (y : X) (hy : y ∈ A) (hyW : y ∈ W ↔ 0 < (f y).im) (hre : 0 < (f y).re) :
          Complex.arg (-f y) + π + τ y = Complex.arg (f y) + 2 * π := by
        rcases lt_trichotomy (f y).im 0 with h | h | h
        · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
          simp only [τ, if_neg (hyW.not.2 h.not_gt)]
          ring
        · rw [hre1 (h1 y hy) hre h]
          simp only [τ, if_neg (hyW.not.2 (by simp [h]))]
          simp
          ring
        · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
          simp only [τ, if_pos (hyW.2 h)]
          ring
      refine hc.congr_of_eventuallyEq ?_ (key x hx ((hb x hx hfx).self_of_nhdsWithin hx)
        (by simp [hfx]))
      filter_upwards [hb x hx hfx, self_mem_nhdsWithin, (Complex.continuous_re.continuousAt
        |>.comp_continuousWithinAt (hf x hx)).eventually (lt_mem_nhds
          (show 0 < (f x).re by simp [hfx]))] with y h2 h3 h4 using key y h3 h2 h4
    · have hs : -f x ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.2 (or_iff_not_imp_right.2 fun him => ?_)
        by_contra hre
        refine hfx (hre1 (h1 x hx) ?_ (by simpa using him))
        refine lt_of_le_of_ne (by simpa using hre) fun h0 => ?_
        have := h1 x hx
        rw [show f x = 0 from Complex.ext h0.symm (by simpa using him), norm_zero] at this
        exact zero_ne_one this
      refine (((Complex.continuousAt_arg hs).comp_continuousWithinAt (f := fun y => -f y)
        (hf x hx).neg).add_const π).add
          ((continuousWithinAt_const (b := τ x)).congr_of_eventuallyEq ?_ rfl)
      filter_upwards [hW x hx hfx] with y hy
      simp only [τ, hy]
  · have hn : ‖-f x‖ = 1 := by rw [norm_neg, h1 x hx]
    rw [Circle.exp_add, hτ, mul_one, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I]
    have := Complex.norm_mul_exp_arg_mul_I (-f x)
    rw [hn, Complex.ofReal_one, one_mul] at this
    rw [this]
    ring

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {r : ℝ}

/-- The part of the edge with one sign off the band of width `r`. -/
def outerPart (P : Piece N) (r : ℝ) (b : Bool) : Set N :=
  {x | x ∈ P.edge ∧ r ≤ Piece.sideSign b * P.sign x}

theorem isClosed_outerPart [T2Space N] (r : ℝ) (b : Bool) : IsClosed (outerPart P r b) :=
  P.isCompact_edge.isClosed.inter
    (isClosed_le continuous_const (continuous_const.mul P.continuous_sign))

/-- Off the band of width `r` the level one is connected in each part of the edge, and the map has
no lift to the reals there. -/
structure HasOneCurve (P : Piece N) (r : ℝ) (φ : N → ℂ) : Prop where
  isPreconnected : ∀ b, IsPreconnected {x ∈ outerPart P r b | φ x = 1}
  not_lift : ∀ b, ¬ ∃ θ : N → ℝ, ContinuousOn θ (outerPart P r b) ∧
    ∀ x ∈ outerPart P r b, (Circle.exp (θ x) : ℂ) = φ x

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A sheet with one curve in each part of the edge has no part to clear. -/
theorem HasOneCurve.not_border (h : HasOneCurve P r φ) (hφ : P.IsSheet φ) {W : Set N}
    (hWX : W ⊆ {y | y ∈ P.edge ∧ r ≤ |P.sign y|}) (s : ℝ)
    (hW : ∀ x ∈ W, W ∈ 𝓝[{y | y ∈ P.edge ∧ r ≤ |P.sign y|}] x) (hne : (closure W \ W).Nonempty)
    (hF : ∀ x ∈ closure W \ W, r < |P.sign x|) :
    ¬ ∀ x ∈ closure W \ W, φ x = 1 ∧
      ∀ᶠ y in 𝓝[{y | y ∈ P.edge ∧ r ≤ |P.sign y|}] x, y ∈ W ↔ 0 < s * (φ y).im := by
  intro hall
  set X := {y | y ∈ P.edge ∧ r ≤ |P.sign y|}
  have hX : IsClosed X :=
    P.isCompact_edge.isClosed.inter (isClosed_le continuous_const P.continuous_sign.abs)
  obtain ⟨x₀, hx₀⟩ := hne
  have hs : s ≠ 0 := by
    rintro rfl
    have : (𝓝[W] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx₀.1
    obtain ⟨y, hy, hyW⟩ := (((hall x₀ hx₀).2.filter_mono (nhdsWithin_mono _ hWX)).and
      self_mem_nhdsWithin).exists
    exact lt_irrefl _ ((hy.1 hyW).trans_eq (zero_mul _))
  -- the border is all of the level on one side
  obtain ⟨b, hb⟩ : ∃ b, r ≤ Piece.sideSign b * P.sign x₀ := by
    rcases lt_abs.1 (hF x₀ hx₀) with h' | h'
    · exact ⟨true, by simpa [Piece.sideSign] using h'.le⟩
    · exact ⟨false, by simpa [Piece.sideSign] using h'.le⟩
  have hAX : outerPart P r b ⊆ X := fun y hy => ⟨hy.1, hy.2.trans (by
    cases b <;> simp [Piece.sideSign, le_abs_self, neg_le_abs])⟩
  obtain ⟨O, hO, hWO⟩ : ∃ O, IsOpen O ∧ W = X ∩ O := by
    choose! O hOo hxO hOs using fun x hx => mem_nhdsWithin.1 (hW x hx)
    exact ⟨⋃ x ∈ W, O x, isOpen_biUnion hOo, Subset.antisymm
      (fun y hy => ⟨hWX hy, mem_iUnion₂.2 ⟨y, hy, hxO y hy⟩⟩) fun y ⟨hy, hyO⟩ => by
        obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hyO
        exact hOs x hx ⟨hyx, hy⟩⟩
  have hcX : closure W ⊆ X := closure_minimal hWX hX
  have hFc : IsClosed (closure W \ W) := by
    rw [show closure W \ W = closure W ∩ Oᶜ from Set.ext fun y =>
      ⟨fun h => ⟨h.1, fun hyO => h.2 (hWO ▸ ⟨hcX h.1, hyO⟩)⟩,
        fun h => ⟨h.1, fun hy => h.2 (hWO.subset hy).2⟩⟩]
    exact isClosed_closure.inter hO.isClosed_compl
  set K := {x ∈ outerPart P r b | φ x = 1}
  have hKF : K ⊆ closure W \ W := by
    have : PreconnectedSpace K := Subtype.preconnectedSpace (h.isPreconnected b)
    have hcl : IsClopen ((↑) ⁻¹' (closure W \ W) : Set K) := by
      refine ⟨hFc.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun v hv => ?_⟩
      have hev := eventually_eventually_nhdsWithin.2 (hall v hv).2
      have hev' : ∀ᶠ y in 𝓝 (v : N), y ∈ K → y ∈ closure W \ W := by
        filter_upwards [eventually_nhdsWithin_iff.1 hev,
          (isOpen_lt continuous_const P.continuous_sign.abs).mem_nhds (hF v hv)]
          with y hy (hyr : r < |P.sign y|) hyK
        have hyX := hAX hyK.1
        have hy' := hy hyX
        refine ⟨mem_closure_iff_frequently.2 ?_, fun hyW => ?_⟩
        · refine ((frequently_eq_zero_and_pos P.isCompactSide.contMDiff
            (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) hyK.1.1 (by simp [hyK.2])
            (hφ.transverse y hyK.1.1 hyK.2) hs).and_eventually
              ((eventually_nhdsWithin_iff.1 hy').and
                ((isOpen_lt continuous_const P.continuous_sign.abs).mem_nhds hyr))).mono ?_
          rintro z ⟨⟨hz, hzs⟩, hz', (hzr : r < |P.sign z|)⟩
          exact (hz' ⟨hz, hzr.le⟩).2 hzs
        · have := (hy'.self_of_nhdsWithin hyX).1 hyW
          rw [hyK.2, Complex.one_im, mul_zero] at this
          exact this.false
      exact mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hev')
        fun w hw => hw w.2
    have huniv := hcl.eq_univ ⟨⟨x₀, ⟨hcX hx₀.1 |>.1, hb⟩, (hall x₀ hx₀).1⟩, hx₀⟩
    exact fun y hy => huniv.ge (mem_univ ⟨y, hy⟩)
  have hloc (x) (hx : x ∈ outerPart P r b) (h1 : φ x ≠ 1) :
      ∀ᶠ y in 𝓝[outerPart P r b] x, y ∈ W ↔ x ∈ W := by
    by_cases hxW : x ∈ W
    · filter_upwards [nhdsWithin_mono _ hAX (hW x hxW)] with y hy using iff_of_true hy hxW
    · have : x ∉ closure W := fun hc => h1 (hall x ⟨hc, hxW⟩).1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds this)]
        with y hy using iff_of_false (fun hyW => hy (subset_closure hyW)) hxW
  have hcut (x) (hx : x ∈ outerPart P r b) (h1 : φ x = 1) :
      ∀ᶠ y in 𝓝[outerPart P r b] x, y ∈ W ↔ 0 < s * (φ y).im :=
    (hall x (hKF ⟨hx, h1⟩)).2.filter_mono (nhdsWithin_mono _ hAX)
  have hn (x) (hx : x ∈ outerPart P r b) : ‖φ x‖ = 1 := hφ.norm_eq_one x hx.1.ge
  rcases hs.lt_or_gt with hneg | hpos
  · obtain ⟨θ, hθ, he⟩ := exists_lift_of_cut (A := outerPart P r b) (W := W)
      (f := fun x => starRingEnd ℂ (φ x))
      (Complex.continuous_conj.comp hφ.contMDiff.continuous).continuousOn
      (fun x hx => by rw [RCLike.norm_conj, hn x hx])
      (fun x hx h1 => hloc x hx fun h => h1 (by simp [h])) fun x hx h1 => by
        filter_upwards [hcut x hx (by simpa using congrArg (starRingEnd ℂ) h1)] with y hy
        rw [hy, Complex.conj_im]
        constructor <;> intro h' <;> nlinarith
    refine h.not_lift b ⟨fun x => -θ x, hθ.neg, fun x hx => ?_⟩
    rw [Circle.exp_neg, Circle.coe_inv_eq_conj, he x hx, Complex.conj_conj]
  · obtain ⟨θ, hθ, he⟩ := exists_lift_of_cut (A := outerPart P r b) (W := W) (f := φ)
      hφ.contMDiff.continuous.continuousOn hn hloc fun x hx h1 => by
        filter_upwards [hcut x hx h1] with y hy
        rw [hy, mul_pos_iff_of_pos_left hpos]
    exact h.not_lift b ⟨θ, hθ, he⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A choice of sides is constant on the band about each suture. -/
theorem sideChoice_apply_band {δ : ℝ} {o : N → ℝ} {e : N × ℝ → N} (hδ : 0 ≤ δ)
    (he : P.IsBandChart δ e) (ho : P.IsSideChoice δ o) {x y : N} (hx : x ∈ P.sutures)
    (hy : y ∈ connectedComponentIn P.sutures x) {t : ℝ} (ht : t ∈ Icc (-δ) δ) :
    o (e (y, t)) = o x := by
  have hyS := connectedComponentIn_subset _ _ hy
  rw [← (ho.eq_of_component hδ hx hy).1]
  conv_rhs => rw [← he.zero y hyS]
  refine eq_of_isPreconnected_of_int (f := fun s => o (e (y, s))) isPreconnected_Icc
    (ho.contMDiff.continuous.comp_continuousOn (he.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hyS, hs⟩))
    (fun s hs => ?_) ht ⟨by linarith, hδ⟩
  have hm := he.bijOn.mapsTo (mk_mem_prod hyS hs)
  exact (ho.eq_zero_or_one hm.1 hm.2).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A straight band has a chart with smooth fibres, along which the map is constant. -/
theorem exists_smoothChart {δ : ℝ} (hs : P.IsStraight φ δ) :
    ∃ e, P.IsBandChart δ e ∧
      (∀ y ∈ P.sutures, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => e (y, t)) ∧
      ∀ y ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, φ (e (y, t)) = φ y := by
  obtain ⟨hδ, -, U, E, -, hSU, hE, hbij, hfib⟩ := hs
  have h0 : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨E, ⟨fun p => isEmptyElim p.1, hbij, fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
      fun y => isEmptyElim y, fun y => isEmptyElim y⟩
  have hEc : ContinuousOn E (P.sutures ×ˢ Icc (-δ) δ) :=
    hE.continuousOn.mono (prod_mono hSU (subset_univ _))
  set κ : N → N := fun x => (invFunOn E (P.sutures ×ˢ Icc (-δ) δ) x).1
  have hSB : P.sutures ⊆ {x | P.height x = 0 ∧ |P.sign x| ≤ δ} := fun x hx =>
    ⟨hx.1, by rw [hx.2, abs_zero]; exact hδ.le⟩
  have hκ (x) (hx : x ∈ P.sutures) : κ x ∈ P.sutures ∧ E (κ x, 0) = x := by
    have h1 := invFunOn_mem (hbij.surjOn (hSB hx))
    have h2 := invFunOn_eq (hbij.surjOn (hSB hx))
    refine ⟨h1.1, ?_⟩
    have h3 := (hfib _ h1.1 _ h1.2).1
    rw [Prod.mk.eta, h2, hx.2] at h3
    rw [h3]
    exact h2
  have hκE (y) (hy : y ∈ P.sutures) : κ (E (y, 0)) = y :=
    congrArg Prod.fst (hbij.injOn.leftInvOn_invFunOn (mk_mem_prod hy h0))
  have hκc : ContinuousOn κ P.sutures := continuous_fst.comp_continuousOn
    ((continuousOn_invFunOn (P.isCompact_sutures.prod isCompact_Icc) hEc hbij.injOn).mono
      (hSB.trans hbij.surjOn))
  refine ⟨fun p => E (κ p.1, p.2), ⟨?_, ⟨?_, ?_, ?_⟩, ?_, fun x hx => (hκ x hx).2⟩, ?_, ?_⟩
  · exact hEc.comp ((hκc.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
      fun p hp => ⟨(hκ _ hp.1).1, hp.2⟩
  · exact fun p hp => hbij.mapsTo ⟨(hκ _ hp.1).1, hp.2⟩
  · intro p hp q hq h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hbij.injOn (mk_mem_prod (hκ _ hp.1).1 hp.2)
      (mk_mem_prod (hκ _ hq.1).1 hq.2) h)
    refine Prod.ext ?_ h2
    rw [← (hκ _ hp.1).2, ← (hκ _ hq.1).2]
    exact congrArg (fun z => E (z, 0)) h1
  · intro z hz
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hbij.surjOn hz
    have h1 := hfib y hy 0 h0
    exact ⟨(E (y, 0), t), ⟨⟨(hbij.mapsTo (mk_mem_prod hy h0)).1, h1.1⟩, ht⟩, by
      show E (κ (E (y, 0)), t) = E (y, t)
      rw [hκE y hy]⟩
  · exact fun x hx t ht => (hfib _ (hκ x hx).1 t ht).1
  · exact fun y hy => hE.comp_contMDiff (f := fun t => (κ y, t))
      (contMDiff_const.prodMk contMDiff_id) fun t => ⟨hSU (hκ y hy).1, trivial⟩
  · intro y hy t ht
    have h1 := (hfib _ (hκ y hy).1 0 h0).2
    rw [(hκ y hy).2] at h1
    exact (hfib _ (hκ y hy).1 t ht).2.trans h1.symm

/-- The shifts of a map that turns on the sutures and is constant on the fibres of the band are
banded, if their rims have no part to clear. -/
theorem isBanded_of_cleared {δ w : ℝ} {o : N → ℝ} {e : N × ℝ → N} {φ₀ : N → ℂ} {k : ℕ}
    (hδ1 : δ ≤ 1) (he : P.IsBandChart δ e) (ho : P.IsSideChoice δ o)
    (ht : ∀ x ∈ P.sutures, ((∀ y ∈ connectedComponentIn P.sutures x, φ₀ y ≠ 1) →
        ∀ y ∈ connectedComponentIn P.sutures x, φ₀ y = -1) ∧
      ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = φ₀ (c.symm (Circle.exp t)))
    (hfib : ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, φ₀ (e (x, t)) = φ₀ x)
    (hw : w ∈ Ioc 0 (δ / 4)) (hsh : P.IsShifted φ₀ w o k φ)
    (hcl : ∀ W ⊆ {y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}, ∀ s : ℝ,
      (∀ x ∈ W, W ∈ 𝓝[{y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}] x) → (closure W \ W).Nonempty →
      (∀ x ∈ closure W \ W, δ / 2 < |P.sign x|) → ¬ ∀ x ∈ closure W \ W, φ x = 1 ∧
        ∀ᶠ y in 𝓝[{y | y ∈ P.edge ∧ δ / 4 ≤ |P.sign y|}] x, y ∈ W ↔ 0 < s * (φ y).im) :
    P.IsBanded δ o e φ := by
  have hδ : 0 < δ := by linarith [hw.1, hw.2]
  have ho' : P.IsSideChoice w o :=
    ⟨ho.contMDiff, ho.mem_Icc, fun x hx h => ho.eventually_eq x hx (h.trans (by linarith [hw.2]))⟩
  have hS : EqOn φ φ₀ P.sutures := hsh.eq_on_sutures ho' hw.1.le
  obtain ⟨a, b, v, ha, hbp, -, hφv, hv⟩ := hsh
  refine ⟨hδ, hδ1, he, fun x hx => ?_, fun x hx => ?_, hcl⟩
  · have hC := connectedComponentIn_subset P.sutures x
    obtain ⟨h1, c, θ, h2, h3, h4⟩ := ht x hx
    exact ⟨fun h y hy => (hS (hC hy)).trans
      (h1 (fun z hz => hS (hC hz) ▸ h z hz) y hy),
      c, θ, h2, h3, fun t => (h4 t).trans (hS (hC (c.symm _).2)).symm⟩
  · have hox := (ho.eq_of_component hδ.le hx (mem_connectedComponentIn hx)).2
    set U : ℝ → ℝ := fun t => (1 - o x) * a t + o x * (b (t + w) - k)
    have hU : Monotone U := fun t t' htt => by
      have := ha.monotone htt
      have := hbp.monotone (show t + w ≤ t' + w by linarith)
      obtain ⟨h0, h1⟩ := ho.mem_Icc x
      simp only [U]
      gcongr
    have hUc : Continuous U := (continuous_const.mul ha.contDiff.continuous).add
      (continuous_const.mul ((hbp.contDiff.continuous.comp
        (continuous_id.add continuous_const)).sub continuous_const))
    refine ⟨U, hUc.continuousOn, hU.monotoneOn _, ?_, fun h t ht => ?_, fun h t ht => ?_,
      fun t ht h4 => ?_, fun y hy t ht => ?_⟩
    · simp only [U]
      rw [ha.eq_zero 0 le_rfl, hbp.eq_natCast _ (by linarith)]
      ring
    · simp only [U]
      rw [h, ha.eq_zero t ht.2]
      ring
    · simp only [U]
      rw [h, hbp.eq_natCast _ (by linarith [ht.1])]
      ring
    · obtain ⟨i, hi⟩ : ∃ i : ℤ, o x = i :=
        hox.elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
      simp only [U]
      rcases le_abs.1 h4 with h | h
      · refine ⟨(1 - i) * k, ?_⟩
        rw [ha.eq_natCast _ (by linarith [hw.2]), hbp.eq_natCast _ (by linarith [hw.1]), hi]
        push_cast
        ring
      · refine ⟨-i * k, ?_⟩
        rw [ha.eq_zero _ (by linarith), hbp.eq_zero _ (by linarith [hw.2]), hi]
        push_cast
        ring
    · have hyS := connectedComponentIn_subset P.sutures x hy
      have hoz := sideChoice_apply_band hδ.le he ho hx hy ht
      set z := e (y, t)
      have hze : z ∈ P.edge := (he.bijOn.mapsTo (mk_mem_prod hyS ht)).1
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (m : ℝ) = o x * k := by
        rcases hox with h | h
        · exact ⟨0, by rw [h]; simp⟩
        · exact ⟨k, by rw [h]; simp⟩
      rw [hφv z (Piece.edge_subset_side hze), hv z hze, hoz, he.sign y hyS t ht, hS hyS,
        hfib y hyS t ht]
      congr 2
      exact Circle.exp_eq_exp.2 ⟨m, by simp only [U]; rw [hm]; ring⟩

/-- A map that turns on the sutures, is constant on the fibres of the band and has one curve in each
part of the edge off it: its shifts are banded. -/
theorem isBanded_of_isShifted {δ w : ℝ} {o : N → ℝ} {e : N × ℝ → N} {φ₀ : N → ℂ} {k : ℕ}
    (hδ1 : δ ≤ 1) (he : P.IsBandChart δ e) (ho : P.IsSideChoice δ o)
    (ht : ∀ x ∈ P.sutures, ((∀ y ∈ connectedComponentIn P.sutures x, φ₀ y ≠ 1) →
        ∀ y ∈ connectedComponentIn P.sutures x, φ₀ y = -1) ∧
      ∃ (c : connectedComponentIn P.sutures x ≃ₜ Circle) (θ : ℝ → ℝ), Continuous θ ∧ Monotone θ ∧
        ∀ t, (Circle.exp (θ t) : ℂ) = φ₀ (c.symm (Circle.exp t)))
    (hfib : ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, φ₀ (e (x, t)) = φ₀ x)
    (hc : HasOneCurve P (δ / 4) φ₀) (hφ : P.IsSheet φ) (hw : w ∈ Ioc 0 (δ / 4))
    (hsh : P.IsShifted φ₀ w o k φ) : P.IsBanded δ o e φ ∧ HasOneCurve P (δ / 4) φ := by
  have hoff (b) (y) (hy : y ∈ outerPart P (δ / 4) b) : φ y = φ₀ y :=
    hsh.eq_of_notMem_band hw.1.le hy.1 (by
      have := hy.2
      cases b <;> simp only [Piece.sideSign] at this
      · exact le_abs.2 (.inr (by linarith [hw.2]))
      · exact le_abs.2 (.inl (by linarith [hw.2])))
  have hc' : HasOneCurve P (δ / 4) φ := by
    refine ⟨fun b => ?_, fun b ⟨θ, hθ, hθe⟩ => hc.not_lift b
      ⟨θ, hθ, fun y hy => (hθe y hy).trans (hoff b y hy)⟩⟩
    rw [show {x ∈ outerPart P (δ / 4) b | φ x = 1} = {x ∈ outerPart P (δ / 4) b | φ₀ x = 1} from
      Set.ext fun y => and_congr_right fun hy => by rw [hoff b y hy]]
    exact hc.isPreconnected b
  exact ⟨isBanded_of_cleared hδ1 he ho ht hfib hw hsh fun W hW s hWo hne hF =>
    hc'.not_border hφ hW s hWo hne fun x hx => by linarith [hF x hx, hw.1, hw.2], hc'⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A part of the edge is pushed off the band along its fibres. -/
theorem exists_push_outerPart {δ : ℝ} {e : N × ℝ → N} (he : P.IsBandChart δ e)
    (hr : 0 ≤ r) (hrδ : r ≤ δ) (b : Bool) :
    ∃ p : N → N, ContinuousOn p (outerPart P 0 b) ∧ MapsTo p (outerPart P 0 b) (outerPart P r b) ∧
      (∀ x ∈ outerPart P r b, p x = x) ∧
      ∀ x ∈ outerPart P 0 b, p x = x ∨ ∃ y ∈ P.sutures, ∃ t ∈ Icc (-δ) δ, ∃ t' ∈ Icc (-δ) δ,
        x = e (y, t) ∧ p x = e (y, t') := by
  classical
  set σ := Piece.sideSign b
  have hσσ : σ * σ = 1 := by cases b <;> simp [σ, Piece.sideSign]
  have hσa : |σ| = 1 := by cases b <;> simp [σ, Piece.sideSign]
  have hσr : σ * r ∈ Icc (-δ) δ := abs_le.1 (by rwa [abs_mul, hσa, one_mul, abs_of_nonneg hr])
  rcases P.sutures.eq_empty_or_nonempty with hemp | hne
  · have hno (x) (hx : x ∈ P.edge) : δ < |P.sign x| := not_le.1 fun h => by
      obtain ⟨p, hp, -⟩ := he.bijOn.surjOn (show x ∈ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ} from ⟨hx, h⟩)
      exact hemp.le hp.1
    refine ⟨id, continuousOn_id, fun x hx => ⟨hx.1, ?_⟩, fun _ _ => rfl, fun _ _ => .inl rfl⟩
    have h1 := hno x hx.1
    rw [← one_mul |P.sign x|, ← hσa, ← abs_mul, abs_of_nonneg hx.2] at h1
    exact hrδ.trans h1.le
  have : Nonempty N := ⟨hne.some⟩
  set A := {x | x ∈ P.edge ∧ σ * P.sign x ∈ Icc 0 r}
  have hsub : A ⊆ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ} := fun x hx => ⟨hx.1, by
    rw [← one_mul |P.sign x|, ← hσa, ← abs_mul, abs_of_nonneg hx.2.1]
    exact hx.2.2.trans hrδ⟩
  have hA : IsClosed A := P.isCompact_edge.isClosed.inter
    (isClosed_Icc.preimage (continuous_const.mul P.continuous_sign))
  set q := invFunOn e (P.sutures ×ˢ Icc (-δ) δ)
  have hq : ContinuousOn q A := (continuousOn_invFunOn (P.isCompact_sutures.prod isCompact_Icc)
    he.continuousOn he.bijOn.injOn).mono (hsub.trans he.bijOn.surjOn)
  have hqm (x) (hx : x ∈ A) : (q x).1 ∈ P.sutures ∧ (q x).2 ∈ Icc (-δ) δ ∧ e (q x) = x :=
    have h := invFunOn_mem (he.bijOn.surjOn (hsub hx))
    ⟨h.1, h.2, invFunOn_eq (he.bijOn.surjOn (hsub hx))⟩
  have hqs (x) (hx : x ∈ A) : (q x).2 = P.sign x := by
    obtain ⟨h1, h2, h3⟩ := hqm x hx
    rw [← he.sign _ h1 _ h2]
    exact congrArg P.sign h3
  set p : N → N := fun x => if x ∈ A then e ((q x).1, σ * r) else x
  have hpo (x) (hx : x ∈ outerPart P r b) : p x = x := by
    simp only [p]
    split_ifs with hxA
    · have h : σ * P.sign x = r := le_antisymm hxA.2.2 hx.2
      obtain ⟨-, -, h3⟩ := hqm x hxA
      rw [← h, ← mul_assoc, hσσ, one_mul, ← hqs x hxA]
      exact h3
    · rfl
  have hcov : outerPart P 0 b = A ∪ outerPart P r b := Set.ext fun x => by
    refine ⟨fun hx => (le_total (σ * P.sign x) r).imp (fun h => ⟨hx.1, hx.2, h⟩) fun h => ⟨hx.1, h⟩,
      fun hx => hx.elim (fun h => ⟨h.1, h.2.1⟩) fun h => ⟨h.1, hr.trans h.2⟩⟩
  refine ⟨p, ?_, fun x hx => ?_, hpo, fun x hx => ?_⟩
  · rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA (isClosed_outerPart r b)
    · exact (he.continuousOn.comp ((continuous_fst.comp_continuousOn hq).prodMk continuousOn_const)
        fun x hx => ⟨(hqm x hx).1, hσr⟩).congr fun x hx => if_pos hx
    · exact continuousOn_id.congr hpo
  · rcases hcov.le hx with hxA | hxo
    · simp only [p, if_pos hxA]
      refine ⟨(he.bijOn.mapsTo (mk_mem_prod (hqm x hxA).1 hσr)).1, ?_⟩
      rw [he.sign _ (hqm x hxA).1 _ hσr, ← mul_assoc, hσσ, one_mul]
    · rwa [hpo x hxo]
  · rcases hcov.le hx with hxA | hxo
    · obtain ⟨h1, h2, h3⟩ := hqm x hxA
      exact .inr ⟨_, h1, _, h2, _, hσr, h3.symm, if_pos hxA⟩
    · exact .inl (hpo x hxo)

omit [IsManifold (𝓡 3) ∞ N] in
/-- A map that is constant on the fibres of the band, with a connected level in each part of the
edge and no lift there, has one curve in each part off the band. -/
theorem hasOneCurve_of_fibres {δ : ℝ} {e : N × ℝ → N} (he : P.IsBandChart δ e)
    (hfib : ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, φ (e (x, t)) = φ x) (hr : 0 ≤ r) (hrδ : r ≤ δ)
    (h : HasOneCurve P 0 φ) : HasOneCurve P r φ := by
  refine ⟨fun b => ?_, fun b ⟨θ, hθ, hθe⟩ => ?_⟩
  all_goals
    obtain ⟨p, hp, hpm, hpo, hpe⟩ := exists_push_outerPart he hr hrδ b
    have hφp (x) (hx : x ∈ outerPart P 0 b) : φ (p x) = φ x := by
      rcases hpe x hx with h1 | ⟨y, hy, t, ht, t', ht', rfl, h2⟩
      · rw [h1]
      · rw [h2, hfib y hy t ht, hfib y hy t' ht']
    have hsub : outerPart P r b ⊆ outerPart P 0 b := fun x hx => ⟨hx.1, hr.trans hx.2⟩
  · convert (h.isPreconnected b).image p (hp.mono fun x hx => hx.1) using 1
    refine Subset.antisymm (fun x hx => ⟨x, ⟨hsub hx.1, hx.2⟩, hpo x hx.1⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hpm hx.1, (hφp x hx.1).trans hx.2⟩
  · exact h.not_lift b ⟨θ ∘ p, hθ.comp hp hpm, fun x hx => (hθe _ (hpm hx)).trans (hφp x hx)⟩

end FurtherTheorems.ZeroSurgery
