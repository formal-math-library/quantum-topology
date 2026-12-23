/-
The two colours' push-offs of a common curve of two crossed surfaces.
-/
import Canon.Lemmas.GordonLitherland.AngleSum
import Canon.Lemmas.GordonLitherland.ComplementFrame
import Canon.Lemmas.GordonLitherland.HomologyForm
import Canon.Lemmas.GordonLitherland.SurfaceJoining

/-!
# Corner push-offs

For a crossing circle or a component `d` of the edge there are two short push-offs in each colour
which link the loops of either surface as `τ d` does, twice.  Turning those of one colour to those
of the other off `F`, or off `S`, gives lifts on `F`, or `S`, of the difference of their solid
angles; the two lifts differ by a nonzero multiple of `4π` on `d` and agree on the other curves.

## Main results

* `Knot.GordonLitherland.sum_mul_curveLinkingNumber_eq_zero_of_lift`,
  `Knot.GordonLitherland.exists_lift_angleSum`.
* `Knot.GordonLitherland.IsCrossedPair.exists_cornerLoops`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

namespace Knot.GordonLitherland

variable {J : Type*} [Fintype J] {w : J → ℤ} {a : J → ℝ → E3} {F : Set E3}

/-- If the weighted solid angle of loops off `F` has a lift on `F`, their weighted linking numbers
with the loops of `F` vanish. -/
theorem sum_mul_curveLinkingNumber_eq_zero_of_lift (ha : ∀ j, IsLoopIn Fᶜ (a j)) {f : E3 → ℝ}
    (hf : ContinuousOn f F) (hfa : ∀ z ∈ F, (f z : AddCircle (4 * Real.pi)) = angleSum w a z)
    {x : ℝ → E3} (hx : IsLoopIn F x) : ∑ j, w j * curveLinkingNumber x (a j) = 0 := by
  have hoff : ∀ t, x t ∉ curveSupport a := fun t h => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
    exact (ha j).mem s (hs ▸ hx.mem t)
  have h1 := liftIncrease_angleSum_eq_mul (w := w) (fun j => (ha j).contDiff.of_le ENat.LEInfty.out)
    (fun j => (ha j).periodic) (hx.contDiff.of_le ENat.LEInfty.out) hx.periodic hoff
  rw [AddCircle.liftIncrease_comp_eq (c := 0) hf (fun z hz => by rw [hfa z hz, add_zero])
    hx.contDiff.continuous.continuousOn fun t _ => hx.mem t, hx.periodic.eq, sub_self,
    zero_eq_mul, or_iff_right (by positivity)] at h1
  have h2 : ((∑ j, w j * curveLinkingNumber x (a j) : ℤ) : ℝ) = 0 := by
    rw [← h1]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne : ∀ s t, a j s ≠ x t := fun s t he => (ha j).mem s (he ▸ hx.mem t)
    rw [curveLinkingNumber, curveLinkingNumber,
      linkingIntegral_symm ((ha j).contDiff.of_le ENat.LEInfty.out)
        (hx.contDiff.of_le ENat.LEInfty.out) hne]
  exact_mod_cast h2

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m} {S B C : Set E3}

/-- If weighted loops off a smoothly joined set link all its loops in zero, their solid angle has
a lift on it. -/
theorem exists_lift_angleSum
    (hjoin : ∀ x ∈ F, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝[F] x, x ∈ V ∧ V ⊆ U ∩ F ∧
      ∀ y ∈ V, ∃ γ, IsSmoothPathIn V x y γ)
    (ha : ∀ j, IsLoopIn Fᶜ (a j))
    (hzero : ∀ x, IsLoopIn F x → ∑ j, w j * curveLinkingNumber x (a j) = 0) :
    ∃ f : E3 → ℝ, ContinuousOn f F ∧
      ∀ z ∈ F, (f z : AddCircle (4 * Real.pi)) = angleSum w a z := by
  have ha1 : ∀ j, ContDiff ℝ 1 (a j) := fun j => (ha j).contDiff.of_le ENat.LEInfty.out
  have hap : ∀ j, Function.Periodic (a j) (2 * Real.pi) := fun j => (ha j).periodic
  have hoff : ∀ z ∈ F, z ∉ curveSupport a := fun z hz hs => by
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hs
    exact (ha j).mem s (hs ▸ hz)
  refine AddCircle.exists_continuousOn_lift_of_smooth_loops
    ((continuousOn_angleSum ha1 hap).mono hoff) (fun x hx => ?_) fun g hg hgp hgF => ?_
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isClosed_curveSupport (fun j => (ha1 j).continuous) hap).isOpen_compl x (hoff x hx)
    obtain ⟨θ, hθ, hθa⟩ := AddCircle.exists_continuousOn_lift_convex (convex_ball x r)
      ⟨x, Metric.mem_ball_self hr⟩ ((continuousOn_angleSum (w := w) ha1 hap).mono hball)
    obtain ⟨V, hV, hxV, hsub, hV'⟩ := hjoin x hx _ (Metric.ball_mem_nhds x hr)
    exact ⟨V, θ, hV, hxV, hθ.mono fun z hz => (hsub hz).1, fun z hz => hθa z (hsub hz).1,
      fun z hz => (hsub hz).2, hV'⟩
  · rw [liftIncrease_angleSum_eq_mul ha1 hap (hg.of_le ENat.LEInfty.out) hgp
      fun t => hoff _ (hgF t)]
    have h0 : ((∑ j, w j * curveLinkingNumber g (a j) : ℤ) : ℝ) = 0 := by
      exact_mod_cast hzero g ⟨hg, hgp, hgF⟩
    push_cast at h0
    rw [mul_eq_zero, ← h0]
    refine .inr (Finset.sum_congr rfl fun j _ => ?_)
    rw [curveLinkingNumber, curveLinkingNumber,
      linkingIntegral_symm (ha1 j) (hg.of_le ENat.LEInfty.out)
        fun s t he => (ha j).mem s (he ▸ hgF t)]

/-- The crossing circles and the components of the edge, as one family. -/
def commonCurve (L : Link (𝓡 3) E3 n) (c : Link (𝓡 3) E3 m) : Fin m ⊕ Fin n → ℝ → E3 :=
  Sum.elim (fun j => c j) fun i => L i

/-- The common curves make up the intersection of the surfaces. -/
theorem IsCrossedPair.inter_eq_iUnion (h : IsCrossedPair L c F S) :
    F ∩ S = ⋃ e, range (commonCurve L c e) := by
  rw [h.inter_eq]
  ext z
  simp only [mem_union, Link.carrier, mem_iUnion, Sum.exists, commonCurve, Sum.elim_inl,
    Sum.elim_inr, or_comm]

/-- A common curve is a loop of both surfaces. -/
theorem IsCrossedPair.isLoopIn_commonCurve (h : IsCrossedPair L c F S) (e : Fin m ⊕ Fin n) :
    IsLoopIn F (commonCurve L c e) ∧ IsLoopIn S (commonCurve L c e) := by
  have hmem : ∀ t, commonCurve L c e t ∈ F ∩ S := fun t => by
    rw [h.inter_eq_iUnion]
    exact mem_iUnion.2 ⟨e, mem_range_self t⟩
  rcases e with j | i
  · exact ⟨⟨link_contDiff c j, c.periodic j, fun t => (hmem t).1⟩,
      link_contDiff c j, c.periodic j, fun t => (hmem t).2⟩
  · exact ⟨⟨link_contDiff L i, L.periodic i, fun t => (hmem t).1⟩,
      link_contDiff L i, L.periodic i, fun t => (hmem t).2⟩

/-- Different common curves do not meet. -/
theorem IsCrossedPair.disjoint_commonCurve (h : IsCrossedPair L c F S) {e e' : Fin m ⊕ Fin n}
    (hne : e ≠ e') : Disjoint (range (commonCurve L c e)) (range (commonCurve L c e')) := by
  have hd := h.disjoint_carrier
  rw [disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  rcases e with j | i <;> rcases e' with j' | i' <;>
    simp only [commonCurve, Sum.elim_inl, Sum.elim_inr] at ht
  · exact hne (congrArg Sum.inl (c.injective ht).1.symm)
  · exact disjoint_left.1 hd (mem_iUnion.2 ⟨i', t, rfl⟩) (mem_iUnion.2 ⟨j, s, ht.symm⟩)
  · exact disjoint_left.1 hd (mem_iUnion.2 ⟨i, s, rfl⟩) (mem_iUnion.2 ⟨j', t, ht⟩)
  · exact hne (congrArg Sum.inr (L.injective ht).1.symm)

/-- The common curves other than one of them form a compact set disjoint from it. -/
theorem IsCrossedPair.isCompact_inter_diff (h : IsCrossedPair L c F S) (e : Fin m ⊕ Fin n) :
    IsCompact ((F ∩ S) \ range (commonCurve L c e)) := by
  have hX : (F ∩ S) \ range (commonCurve L c e) =
      ⋃ e' ∈ {e' | e' ≠ e}, range (commonCurve L c e') := by
    rw [h.inter_eq_iUnion]
    ext z
    simp only [Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨⟨e', he'⟩, hz⟩ => ⟨e', fun heq => hz (heq ▸ he'), he'⟩,
      fun ⟨e', hne, he'⟩ => ⟨⟨e', he'⟩, disjoint_left.1 (h.disjoint_commonCurve hne) he'⟩⟩
  rw [hX]
  exact (Set.toFinite _).isCompact_biUnion fun e' _ =>
    (h.isLoopIn_commonCurve e').1.periodic.compact_of_continuous Real.two_pi_pos.ne'
      (h.isLoopIn_commonCurve e').1.contDiff.continuous

/-- The solid angles of two loops. -/
theorem angleSum_one_bool (z : Bool → ℝ → E3) (x : E3) :
    angleSum (fun _ : Bool => (1 : ℤ)) z x =
      solidAngleAt (z true) x + solidAngleAt (z false) x := by
  simp [angleSum]

section lifts

variable {d u v : ℝ → E3} {ε : ℝ} {α β γ : Bool → ℝ}

/-- The sweeps from the push-offs at `α` to those at `β`. -/
def pairSweep (d u v : ℝ → E3) (ε : ℝ) (α β : Bool → ℝ) (z : E3) : ℝ :=
  sweepIncrease d u v ε (α true) (β true) z + sweepIncrease d u v ε (α false) (β false) z

/-- Sweeps off a set give a lift on it of the difference of the solid angles at their ends. -/
theorem IsRingFrame.pairSweep_spec (h : IsRingFrame d u v) {G : Set E3}
    (hoff : ∀ k, ∀ θ ∈ uIcc (α k) (β k), ∀ t, ringPush d u v ε θ t ∉ G) :
    ContinuousOn (pairSweep d u v ε α β) G ∧
      ∀ z ∈ G, (pairSweep d u v ε α β z : AddCircle (4 * Real.pi)) =
        angleSum (fun _ : Bool => (1 : ℤ)) (fun k => ringPush d u v ε (β k)) z -
          angleSum (fun _ : Bool => (1 : ℤ)) (fun k => ringPush d u v ε (α k)) z := by
  have hne : ∀ k, ∀ θ ∈ uIcc (α k) (β k), ∀ z ∈ G, ∀ t, ringPush d u v ε θ t ≠ z :=
    fun k θ hθ z hz t he => hoff k θ hθ t (he ▸ hz)
  refine ⟨(h.continuousOn_sweepIncrease (hne true)).add (h.continuousOn_sweepIncrease (hne false)),
    fun z hz => ?_⟩
  rw [pairSweep, AddCircle.coe_add, h.coe_sweepIncrease fun θ hθ => hne true θ hθ z hz,
    h.coe_sweepIncrease fun θ hθ => hne false θ hθ z hz, angleSum_one_bool, angleSum_one_bool]
  abel

/-- **Two sweeps round the tube.**  If the push-offs at `γ` are those at `α` some turns later,
the sweeps to `β` differ on `F ∩ S` by a nonzero multiple of `4π` on `d` and nowhere else. -/
theorem IsRingFrame.exists_pairSweep_sub_eq (h : IsRingFrame d u v) {S : Set E3}
    (hdF : ∀ t, d t ∈ F ∩ S)
    (hoffF : ∀ k, ∀ θ ∈ uIcc (α k) (β k), ∀ t, ringPush d u v ε θ t ∉ F)
    (hoffS : ∀ k, ∀ θ ∈ uIcc (γ k) (β k), ∀ t, ringPush d u v ε θ t ∉ S)
    (hall : ∀ θ t, ringPush d u v ε θ t ∉ F ∩ S)
    (hαγ : ∀ z, angleSum (fun _ : Bool => (1 : ℤ)) (fun k => ringPush d u v ε (α k)) z =
      angleSum (fun _ : Bool => (1 : ℤ)) (fun k => ringPush d u v ε (γ k)) z)
    {K : ℝ} (hK : K ≠ 0)
    (hturn : ∀ (Θ : ℝ → ℝ) (W : ℝ), (∀ x, Θ (x + 2 * Real.pi) - Θ x = W) →
      Θ (γ true) + Θ (γ false) - (Θ (α true) + Θ (α false)) = K * W)
    (hzero : ∀ z ∈ (F ∩ S) \ range d, sweepIncrease d u v ε 0 (2 * Real.pi) z = 0)
    (hne : sweepIncrease d u v ε 0 (2 * Real.pi) (d 0) ≠ 0) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ z ∈ F ∩ S,
      (z ∈ range d → pairSweep d u v ε α β z - pairSweep d u v ε γ β z = 4 * Real.pi * k) ∧
      (z ∉ range d → pairSweep d u v ε α β z = pairSweep d u v ε γ β z) := by
  obtain ⟨hFc, hFe⟩ := h.pairSweep_spec hoffF
  obtain ⟨hSc, hSe⟩ := h.pairSweep_spec hoffS
  have hdiff : ∀ z ∈ F ∩ S, pairSweep d u v ε α β z - pairSweep d u v ε γ β z =
      K * sweepIncrease d u v ε 0 (2 * Real.pi) z := fun z hz => by
    obtain ⟨Θ, hΘ, hper⟩ := h.exists_sweep_lift (z := z) fun θ t he => hall θ t (he ▸ hz)
    rw [← hturn Θ _ hper]
    simp only [pairSweep, hΘ]
    ring
  have hcoe : ∀ z ∈ F ∩ S, ((pairSweep d u v ε α β z - pairSweep d u v ε γ β z : ℝ) :
      AddCircle (4 * Real.pi)) = 0 := fun z hz => by
    rw [AddCircle.coe_sub, hFe z hz.1, hSe z hz.2, hαγ z, sub_self]
  obtain ⟨k, hk⟩ := AddCircle.coe_eq_zero_iff _ |>.1 (hcoe (d 0) (hdF 0))
  rw [zsmul_eq_mul] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul, eq_comm, hdiff _ (hdF 0)] at hk
    exact mul_ne_zero hK hne hk
  refine ⟨k, hk0, fun z hz => ⟨fun hzd => ?_, fun hzd => ?_⟩⟩
  · have hsub : range d ⊆ F ∩ S := by rintro _ ⟨t, rfl⟩; exact hdF t
    have e := AddCircle.sub_eq_sub_of_coe_sub_eq (p := 4 * Real.pi) (c := 0)
      (isPreconnected_range h.contDiff_curve.continuous)
      (hFc.mono fun y hy => (hsub hy).1) (hSc.mono fun y hy => (hsub hy).2)
      (fun y hy => by
        rw [← AddCircle.coe_sub]
        exact hcoe y (hsub hy)) hzd (mem_range_self 0)
    rw [e, ← hk, mul_comm]
  · rw [← sub_eq_zero, hdiff z hz, hzero z ⟨hz, hzd⟩, mul_zero]

end lifts

/-- The push-offs of the colours of a common curve, with their lifts. -/
structure IsCornerData (F S B C : Set E3) (d : ℝ → E3) (zB zC : Bool → ℝ → E3) : Prop where
  /-- The first push-offs are loops of the first colour. -/
  mem_left : ∀ k, IsLoopIn B (zB k)
  /-- The second push-offs are loops of the second colour. -/
  mem_right : ∀ k, IsLoopIn C (zC k)
  /-- Both pairs link the loops of the first surface as twice the two-sided push-off. -/
  transfer_left : ∀ x t, IsLoopIn F x → IsTransferLinkingNumber F x d t →
    ∑ k, curveLinkingNumber x (zB k) = 2 * t ∧ ∑ k, curveLinkingNumber x (zC k) = 2 * t
  /-- Both pairs link the loops of the second surface as twice the two-sided push-off. -/
  transfer_right : ∀ x t, IsLoopIn S x → IsTransferLinkingNumber S x d t →
    ∑ k, curveLinkingNumber x (zB k) = 2 * t ∧ ∑ k, curveLinkingNumber x (zC k) = 2 * t
  /-- The difference of their solid angles has lifts on both surfaces that differ on `d` only. -/
  exists_lifts : ∃ (fF fS : E3 → ℝ) (k : ℤ), k ≠ 0 ∧ ContinuousOn fF F ∧ ContinuousOn fS S ∧
    (∀ z ∈ F, (fF z : AddCircle (4 * Real.pi)) =
      angleSum (fun _ : Bool => (1 : ℤ)) zB z - angleSum (fun _ : Bool => (1 : ℤ)) zC z) ∧
    (∀ z ∈ S, (fS z : AddCircle (4 * Real.pi)) =
      angleSum (fun _ : Bool => (1 : ℤ)) zB z - angleSum (fun _ : Bool => (1 : ℤ)) zC z) ∧
    ∀ z ∈ F ∩ S, (z ∈ range d → fF z - fS z = 4 * Real.pi * k) ∧ (z ∉ range d → fF z = fS z)

/-- Loops of the two colours whose difference of solid angles has a lift on `F` link its loops
alike. -/
theorem sum_curveLinkingNumber_eq_of_lift {zB zC : Bool → ℝ → E3}
    (hB : ∀ k, IsLoopIn Fᶜ (zB k)) (hC : ∀ k, IsLoopIn Fᶜ (zC k)) {f : E3 → ℝ}
    (hf : ContinuousOn f F) (hfz : ∀ z ∈ F, (f z : AddCircle (4 * Real.pi)) =
      angleSum (fun _ : Bool => (1 : ℤ)) zB z - angleSum (fun _ : Bool => (1 : ℤ)) zC z)
    {x : ℝ → E3} (hx : IsLoopIn F x) :
    ∑ k, curveLinkingNumber x (zB k) = ∑ k, curveLinkingNumber x (zC k) := by
  have := sum_mul_curveLinkingNumber_eq_zero_of_lift (J := Bool ⊕ Bool)
    (w := Sum.elim (fun _ => 1) fun _ => -1) (a := Sum.elim zB zC)
    (fun j => by rcases j with k | k; exacts [hB k, hC k]) hf
    (fun z hz => by
      rw [hfz z hz]
      simp [angleSum, Fintype.sum_sum_type, sub_eq_add_neg]) hx
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_mul,
    Finset.sum_neg_distrib] at this
  linarith

/-- The two lifts with the pairs exchanged. -/
theorem IsCornerData.of_swapped {d : ℝ → E3} {zB zC : Bool → ℝ → E3}
    (hB : ∀ k, IsLoopIn B (zB k)) (hC : ∀ k, IsLoopIn C (zC k))
    (hF : ∀ x t, IsLoopIn F x → IsTransferLinkingNumber F x d t →
      ∑ k, curveLinkingNumber x (zB k) = 2 * t ∧ ∑ k, curveLinkingNumber x (zC k) = 2 * t)
    (hS : ∀ x t, IsLoopIn S x → IsTransferLinkingNumber S x d t →
      ∑ k, curveLinkingNumber x (zB k) = 2 * t ∧ ∑ k, curveLinkingNumber x (zC k) = 2 * t)
    {fF fS : E3 → ℝ} {k : ℤ} (hk : k ≠ 0) (hfF : ContinuousOn fF F) (hfS : ContinuousOn fS S)
    (heF : ∀ z ∈ F, (fF z : AddCircle (4 * Real.pi)) =
      angleSum (fun _ : Bool => (1 : ℤ)) zC z - angleSum (fun _ : Bool => (1 : ℤ)) zB z)
    (heS : ∀ z ∈ S, (fS z : AddCircle (4 * Real.pi)) =
      angleSum (fun _ : Bool => (1 : ℤ)) zC z - angleSum (fun _ : Bool => (1 : ℤ)) zB z)
    (hd : ∀ z ∈ F ∩ S, (z ∈ range d → fF z - fS z = 4 * Real.pi * k) ∧
      (z ∉ range d → fF z = fS z)) :
    IsCornerData F S B C d zB zC := by
  refine ⟨hB, hC, hF, hS, fun z => -fF z, fun z => -fS z, -k, neg_ne_zero.2 hk, hfF.neg, hfS.neg,
    fun z hz => by rw [AddCircle.coe_neg, heF z hz, neg_sub],
    fun z hz => by rw [AddCircle.coe_neg, heS z hz, neg_sub],
    fun z hz => ⟨fun hzd => ?_, fun hzd => by simp only [(hd z hz).2 hzd]⟩⟩
  push_cast
  linarith [(hd z hz).1 hzd]

/-- A push-off off both surfaces has the colour of one of its points. -/
theorem IsRingFrame.isLoopIn_colour {d u v : ℝ → E3} (h : IsRingFrame d u v)
    (hc : IsColouring F S B C) {ε θ : ℝ} (hF : ∀ t, ringPush d u v ε θ t ∉ F)
    (hS : ∀ t, ringPush d u v ε θ t ∉ S) :
    (ringPush d u v ε θ 0 ∈ B → IsLoopIn B (ringPush d u v ε θ)) ∧
      (ringPush d u v ε θ 0 ∈ C → IsLoopIn C (ringPush d u v ε θ)) := by
  have hsm := h.contDiff_ringPush ε θ
  have hp := h.periodic_ringPush ε θ
  rcases hc.subset_or_subset (isPreconnected_range hsm.continuous)
    (disjoint_left.2 fun z hz => by obtain ⟨t, rfl⟩ := hz; exact hF t)
    (disjoint_left.2 fun z hz => by obtain ⟨t, rfl⟩ := hz; exact hS t) with hh | hh
  · exact ⟨fun _ => ⟨hsm, hp, fun t => hh (mem_range_self t)⟩,
      fun h0 => absurd h0 (disjoint_left.1 hc.disjoint (hh (mem_range_self 0)))⟩
  · exact ⟨fun h0 => absurd (hh (mem_range_self 0)) (disjoint_left.1 hc.disjoint h0),
      fun _ => ⟨hsm, hp, fun t => hh (mem_range_self t)⟩⟩

/-- A loop of either colour runs off both surfaces. -/
theorem IsColouring.isLoopIn_compl (hc : IsColouring F S B C) {x : ℝ → E3}
    (hx : IsLoopIn B x ∨ IsLoopIn C x) : IsLoopIn Fᶜ x ∧ IsLoopIn Sᶜ x := by
  have hx' : ∀ t, x t ∈ (F ∪ S)ᶜ := fun t => by
    rw [← hc.union_eq]; exact hx.imp (fun hh => hh.mem t) fun hh => hh.mem t
  obtain ⟨h1, h2⟩ : ContDiff ℝ ∞ x ∧ Function.Periodic x (2 * Real.pi) := by
    rcases hx with hh | hh <;> exact ⟨hh.contDiff, hh.periodic⟩
  exact ⟨⟨h1, h2, fun t ht => hx' t (.inl ht)⟩, h1, h2, fun t ht => hx' t (.inr ht)⟩

/-- The signs of the sine and the cosine on the eighths of a turn. -/
theorem trig_sign_arcs {θ : ℝ} :
    (θ ∈ Icc (Real.pi / 4) (3 * Real.pi / 4) → 0 < Real.sin θ) ∧
      (θ ∈ Icc (3 * Real.pi / 4) (5 * Real.pi / 4) → Real.cos θ < 0) ∧
      (θ ∈ Icc (5 * Real.pi / 4) (7 * Real.pi / 4) → Real.sin θ < 0) ∧
      (θ ∈ Icc (7 * Real.pi / 4) (9 * Real.pi / 4) → 0 < Real.cos θ) := by
  have hπ := Real.pi_pos
  refine ⟨fun h => Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2]),
    fun h => Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [h.1]) (by linarith [h.2]),
    fun h => ?_, fun h => ?_⟩
  · have := Real.sin_pos_of_pos_of_lt_pi (x := θ - Real.pi) (by linarith [h.1]) (by linarith [h.2])
    rw [Real.sin_sub_pi] at this
    linarith
  · have := Real.cos_pos_of_mem_Ioo (x := θ - 2 * Real.pi)
      ⟨by linarith [h.1], by linarith [h.2]⟩
    rwa [Real.cos_sub_two_pi] at this

/-- Every angle is, up to whole turns, in one of the arcs. -/
theorem ringPush_notMem_inter_of_arcs {d u v : ℝ → E3} {ε : ℝ}
    (h : ∀ θ ∈ Icc (Real.pi / 4) (9 * Real.pi / 4), ∀ t, ringPush d u v ε θ t ∉ F ∩ S) :
    ∀ θ t, ringPush d u v ε θ t ∉ F ∩ S := fun θ t => by
  have hper : Function.Periodic (fun θ => ringPush d u v ε θ t) (2 * Real.pi) := fun θ =>
    congrFun (ringPush_add_two_pi d u v ε θ) t
  obtain ⟨θ', hθ', e⟩ := hper.exists_mem_Ico Real.two_pi_pos θ (Real.pi / 4)
  rw [e]
  exact h θ' ⟨hθ'.1, by linarith [hθ'.2]⟩ t

/-- **Corner push-offs of a crossing circle.** -/
theorem IsCrossedPair.exists_cornerData_circle (h : IsCrossedPair L c F S)
    (hcol : IsColouring F S B C) (j : Fin m) : ∃ zB zC, IsCornerData F S B C (c j) zB zC := by
  obtain ⟨u, v, ν, ν', hsF, hsS, hcolour⟩ := h.exists_crossing_frame hcol j
  have hmem : ∀ t, c j t ∈ F ∩ S := fun t => ⟨hsF.mem t, hsS.mem t⟩
  have hX : IsCompact ((F ∩ S) \ range (c j)) := h.isCompact_inter_diff (.inl j)
  set a1 := Real.pi / 4 with ha1
  set a3 := 3 * Real.pi / 4 with ha3
  set a5 := 5 * Real.pi / 4 with ha5
  set a7 := 7 * Real.pi / 4 with ha7
  set a9 := 9 * Real.pi / 4 with ha9
  have eF := hsF.eventually_ringPush_notMem (K := Icc a1 a3 ∪ Icc a5 a7)
    (isCompact_Icc.union isCompact_Icc) fun θ hθ => .inl (hθ.elim
      (fun hh => (trig_sign_arcs.1 hh).ne') fun hh => (trig_sign_arcs.2.2.1 hh).ne)
  have eS := hsS.eventually_ringPush_notMem_swap (K := Icc a3 a5 ∪ Icc a7 a9)
    (isCompact_Icc.union isCompact_Icc) fun θ hθ => .inl (hθ.elim
      (fun hh => (trig_sign_arcs.2.1 hh).ne) fun hh => (trig_sign_arcs.2.2.2 hh).ne')
  have hsin : Real.sin a1 ≠ 0 := by rw [ha1, Real.sin_pi_div_four]; positivity
  have tF := hsF.eventually_transfer_eq hsin
  have tS := hsS.eventually_transfer_eq (θ := a1) hsin
  obtain ⟨ε, ⟨hεF, hεS⟩, ⟨hC1, hC5, hB3, hB7⟩, hz, ⟨-, hne⟩, hTF, hTS⟩ := ((eF.and eS).and
    (hcolour.and ((hsF.toIsRingFrame.eventually_sweepIncrease_eq_zero hX
      (disjoint_left.2 fun z hz => hz.2)).and
        (hsF.toIsRingFrame.eventually_sweepIncrease_ne_zero.and (tF.and tS))))).exists
  set R := ringPush (c j) u v ε with hR
  have hπ := Real.pi_pos
  have h13 : a1 ≤ a3 := by linarith
  have h35 : a3 ≤ a5 := by linarith
  have h57 : a5 ≤ a7 := by linarith
  have h79 : a7 ≤ a9 := by linarith
  have per9 : R a9 = R a1 := by
    rw [hR, ← ringPush_add_two_pi _ u v ε a1]; congr 1; linarith
  have hboth : ∀ θ, θ ∈ Icc a1 a3 ∪ Icc a5 a7 → θ ∈ Icc a3 a5 ∪ Icc a7 a9 →
      (R θ 0 ∈ B → IsLoopIn B (R θ)) ∧ (R θ 0 ∈ C → IsLoopIn C (R θ)) :=
    fun θ h1 h2 => hsF.toIsRingFrame.isLoopIn_colour hcol (hεF θ h1) (hεS θ h2)
  have l1 : IsLoopIn C (R a1) := by
    refine (hsF.toIsRingFrame.isLoopIn_colour hcol (hεF a1 (.inl ⟨le_rfl, h13⟩)) fun t => ?_).2 hC1
    show R a1 t ∉ S
    rw [← per9]
    exact hεS a9 (.inr ⟨h79, le_rfl⟩) t
  have l5 : IsLoopIn C (R a5) :=
    (hboth a5 (.inr ⟨le_rfl, h57⟩) (.inl ⟨h35, le_rfl⟩)).2 hC5
  have l3 : IsLoopIn B (R a3) :=
    (hboth a3 (.inl ⟨h13, le_rfl⟩) (.inl ⟨le_rfl, h35⟩)).1 hB3
  have l7 : IsLoopIn B (R a7) :=
    (hboth a7 (.inr ⟨h57, le_rfl⟩) (.inr ⟨le_rfl, h79⟩)).1 hB7
  set α : Bool → ℝ := fun k => bif k then a1 else a5 with hα
  set β : Bool → ℝ := fun k => bif k then a3 else a7 with hβ
  set γ : Bool → ℝ := fun k => bif k then a5 else a9 with hγ
  have hoffF : ∀ k, ∀ θ ∈ uIcc (α k) (β k), ∀ t, R θ t ∉ F := fun k θ hθ => by
    cases k <;> simp only [hα, hβ, cond_true, cond_false] at hθ
    · exact hεF θ (.inr (uIcc_of_le h57 ▸ hθ))
    · exact hεF θ (.inl (uIcc_of_le h13 ▸ hθ))
  have hoffS : ∀ k, ∀ θ ∈ uIcc (γ k) (β k), ∀ t, R θ t ∉ S := fun k θ hθ => by
    cases k <;> simp only [hγ, hβ, cond_true, cond_false] at hθ
    · exact hεS θ (.inr (uIcc_of_ge h79 ▸ hθ))
    · exact hεS θ (.inl (uIcc_of_ge h35 ▸ hθ))
  have hall := ringPush_notMem_inter_of_arcs (d := c j) (u := u) (v := v) (ε := ε) (F := F)
    (S := S) fun θ hθ t ht => by
    rcases le_total θ a3 with e | e
    · exact hεF θ (.inl ⟨hθ.1, e⟩) t ht.1
    rcases le_total θ a5 with e' | e'
    · exact hεS θ (.inl ⟨e, e'⟩) t ht.2
    rcases le_total θ a7 with e'' | e''
    · exact hεF θ (.inr ⟨e', e''⟩) t ht.1
    · exact hεS θ (.inr ⟨e'', hθ.2⟩) t ht.2
  have hαγ : ∀ z, angleSum (fun _ : Bool => (1 : ℤ)) (fun k => R (α k)) z =
      angleSum (fun _ : Bool => (1 : ℤ)) (fun k => R (γ k)) z := fun z => by
    simp only [angleSum_one_bool, hα, hγ, cond_true, cond_false, per9, add_comm]
  obtain ⟨k, hk, hdiff⟩ := hsF.toIsRingFrame.exists_pairSweep_sub_eq hmem hoffF hoffS hall hαγ
    one_ne_zero (fun Θ W hW => by
      simp only [hα, hγ, cond_true, cond_false]
      have := hW a1
      rw [show a1 + 2 * Real.pi = a9 by linarith] at this
      linarith) (fun z hzz => (hz z hzz).2) hne
  obtain ⟨cF, hFe⟩ := hsF.toIsRingFrame.pairSweep_spec hoffF
  obtain ⟨cS, hSe⟩ := hsF.toIsRingFrame.pairSweep_spec hoffS
  have hzB : ∀ k, IsLoopIn B (R (β k)) := fun k => by cases k <;> assumption
  have hzC : ∀ k, IsLoopIn C (R (α k)) := fun k => by cases k <;> assumption
  refine ⟨_, _, hzB, hzC, fun x t hx ht => ?_, fun x t hx ht => ?_, _, _, k, hk, cF, cS, hFe,
    fun z hzS => by rw [hSe z hzS, hαγ z], hdiff⟩
  · have e := sum_curveLinkingNumber_eq_of_lift (fun k => (hcol.isLoopIn_compl (.inl (hzB k))).1)
      (fun k => (hcol.isLoopIn_compl (.inr (hzC k))).1) cF hFe hx
    have e' : ∑ k, curveLinkingNumber x (R (α k)) = 2 * t := by
      simp only [Fintype.sum_bool, hα, cond_true, cond_false]
      rw [show a5 = a1 + Real.pi by linarith]
      exact hTF x t hx ht
    exact ⟨e.trans e', e'⟩
  · have e := sum_curveLinkingNumber_eq_of_lift (fun k => (hcol.isLoopIn_compl (.inl (hzB k))).2)
      (fun k => (hcol.isLoopIn_compl (.inr (hzC k))).2) cS
      (fun z hzS => by rw [hSe z hzS, hαγ z]) hx
    have e' : ∑ k, curveLinkingNumber x (R (α k)) = 2 * t := by
      have e5 : ringPush (c j) v u ε (a1 + Real.pi) = R a5 := by
        rw [hR, ← ringPush_swap (c j) u v ε a5, ← ringPush_add_two_pi _ v u ε (Real.pi / 2 - a5)]
        congr 1
        linarith
      have e1 : ringPush (c j) v u ε a1 = R a1 := by
        rw [hR, ← ringPush_swap (c j) u v ε a1]
        congr 1
        linarith
      simp only [Fintype.sum_bool, hα, cond_true, cond_false]
      rw [← e1, ← e5]
      exact hTS x t hx ht
    exact ⟨e.trans e', e'⟩

/-- **Corner push-offs of a component of the edge.** -/
theorem IsCrossedPair.exists_cornerData_edge (h : IsCrossedPair L c F S)
    (hcol : IsColouring F S B C) (i : Fin n) : ∃ zB zC, IsCornerData F S B C (L i) zB zC := by
  obtain ⟨u, v, ν, ν', hsF, hsS, hin, hcolour⟩ := h.exists_edge_frame hcol i
  have hmem : ∀ t, L i t ∈ F ∩ S := fun t => ⟨hsF.mem t, hsS.mem t⟩
  have hX : IsCompact ((F ∩ S) \ range (L i)) := h.isCompact_inter_diff (.inr i)
  set a1 := Real.pi / 4 with ha1
  set a5 := 5 * Real.pi / 4 with ha5
  set a9 := 9 * Real.pi / 4 with ha9
  have eF := hsF.eventually_ringPush_notMem (K := Icc a1 a5) isCompact_Icc fun θ hθ => by
    rcases le_total θ (3 * Real.pi / 4) with e | e
    · exact .inl (trig_sign_arcs.1 ⟨hθ.1, e⟩).ne'
    · exact .inr ⟨trig_sign_arcs.2.1 ⟨e, hθ.2⟩, fun t => (hin t).1⟩
  have eS := hsS.eventually_ringPush_notMem_swap (K := Icc a5 a9) isCompact_Icc fun θ hθ => by
    rcases le_total θ (7 * Real.pi / 4) with e | e
    · exact .inr ⟨trig_sign_arcs.2.2.1 ⟨hθ.1, e⟩, fun t => (hin t).2⟩
    · exact .inl (trig_sign_arcs.2.2.2 ⟨e, hθ.2⟩).ne'
  have hsin : Real.sin a1 ≠ 0 := by rw [ha1, Real.sin_pi_div_four]; positivity
  have tF := hsF.eventually_transfer_eq hsin
  have tS := hsS.eventually_transfer_eq (θ := a1) hsin
  obtain ⟨ε, ⟨hεF, hεS⟩, hcols, hz, ⟨-, hne⟩, hTF, hTS⟩ := ((eF.and eS).and
    (hcolour.and ((hsF.toIsRingFrame.eventually_sweepIncrease_eq_zero hX
      (disjoint_left.2 fun z hz => hz.2)).and
        (hsF.toIsRingFrame.eventually_sweepIncrease_ne_zero.and (tF.and tS))))).exists
  set R := ringPush (L i) u v ε with hR
  have hπ := Real.pi_pos
  have h15 : a1 ≤ a5 := by linarith
  have h59 : a5 ≤ a9 := by linarith
  have per9 : R a9 = R a1 := by
    rw [hR, ← ringPush_add_two_pi _ u v ε a1]; congr 1; linarith
  have hS1 : ∀ t, R a1 t ∉ S := fun t => per9 ▸ hεS a9 ⟨h59, le_rfl⟩ t
  have col1 := hsF.toIsRingFrame.isLoopIn_colour hcol (hεF a1 ⟨le_rfl, h15⟩) hS1
  have col5 := hsF.toIsRingFrame.isLoopIn_colour hcol (hεF a5 ⟨h15, le_rfl⟩)
    (hεS a5 ⟨le_rfl, h59⟩)
  have hoffF : ∀ k : Bool, ∀ θ ∈ uIcc ((fun _ => a1) k) ((fun _ => a5) k), ∀ t, R θ t ∉ F :=
    fun k θ hθ => hεF θ (uIcc_of_le h15 ▸ hθ)
  have hoffS : ∀ k : Bool, ∀ θ ∈ uIcc ((fun _ => a9) k) ((fun _ => a5) k), ∀ t, R θ t ∉ S :=
    fun k θ hθ => hεS θ (uIcc_of_ge h59 ▸ hθ)
  have hall := ringPush_notMem_inter_of_arcs (d := L i) (u := u) (v := v) (ε := ε) (F := F)
    (S := S) fun θ hθ t ht => by
    rcases le_total θ a5 with e | e
    · exact hεF θ ⟨hθ.1, e⟩ t ht.1
    · exact hεS θ ⟨e, hθ.2⟩ t ht.2
  have hαγ : ∀ z, angleSum (fun _ : Bool => (1 : ℤ)) (fun _ => R a1) z =
      angleSum (fun _ : Bool => (1 : ℤ)) (fun _ => R a9) z := fun z => by rw [per9]
  obtain ⟨k, hk, hdiff⟩ := hsF.toIsRingFrame.exists_pairSweep_sub_eq hmem hoffF hoffS hall hαγ
    two_ne_zero (fun Θ W hW => by
      have := hW a1
      rw [show a1 + 2 * Real.pi = a9 by linarith] at this
      linarith) (fun z hzz => (hz z hzz).2) hne
  obtain ⟨cF, hFe⟩ := hsF.toIsRingFrame.pairSweep_spec hoffF
  obtain ⟨cS, hSe⟩ := hsF.toIsRingFrame.pairSweep_spec hoffS
  have hSe' : ∀ z ∈ S, (pairSweep (L i) u v ε (fun _ => a9) (fun _ => a5) z :
      AddCircle (4 * Real.pi)) = angleSum (fun _ : Bool => (1 : ℤ)) (fun _ => R a5) z -
        angleSum (fun _ : Bool => (1 : ℤ)) (fun _ => R a1) z := fun z hzS => by
    rw [hSe z hzS, hαγ z]
  have hloop : ∀ θ, θ = a1 ∨ θ = a5 → IsLoopIn Fᶜ (R θ) ∧ IsLoopIn Sᶜ (R θ) := by
    rintro θ (rfl | rfl)
    · exact ⟨⟨hsF.toIsRingFrame.contDiff_ringPush ε _, hsF.toIsRingFrame.periodic_ringPush ε _,
        hεF _ ⟨le_rfl, h15⟩⟩, hsF.toIsRingFrame.contDiff_ringPush ε _,
        hsF.toIsRingFrame.periodic_ringPush ε _, hS1⟩
    · exact ⟨⟨hsF.toIsRingFrame.contDiff_ringPush ε _, hsF.toIsRingFrame.periodic_ringPush ε _,
        hεF _ ⟨h15, le_rfl⟩⟩, hsF.toIsRingFrame.contDiff_ringPush ε _,
        hsF.toIsRingFrame.periodic_ringPush ε _, hεS _ ⟨le_rfl, h59⟩⟩
  have keyF : ∀ x t, IsLoopIn F x → IsTransferLinkingNumber F x (L i) t →
      ∑ _k : Bool, curveLinkingNumber x (R a5) = 2 * t ∧
        ∑ _k : Bool, curveLinkingNumber x (R a1) = 2 * t := fun x t hx ht => by
    have e := sum_curveLinkingNumber_eq_of_lift (fun _ => (hloop a5 (.inr rfl)).1)
      (fun _ => (hloop a1 (.inl rfl)).1) cF hFe hx
    have e' : curveLinkingNumber x (R a1) + curveLinkingNumber x (R a5) = 2 * t := by
      rw [show a5 = a1 + Real.pi by linarith]
      exact hTF x t hx ht
    simp only [Fintype.sum_bool] at e ⊢
    omega
  have keyS : ∀ x t, IsLoopIn S x → IsTransferLinkingNumber S x (L i) t →
      ∑ _k : Bool, curveLinkingNumber x (R a5) = 2 * t ∧
        ∑ _k : Bool, curveLinkingNumber x (R a1) = 2 * t := fun x t hx ht => by
    have e := sum_curveLinkingNumber_eq_of_lift (fun _ => (hloop a5 (.inr rfl)).2)
      (fun _ => (hloop a1 (.inl rfl)).2) cS hSe' hx
    have e5 : ringPush (L i) v u ε (a1 + Real.pi) = R a5 := by
      rw [hR, ← ringPush_swap (L i) u v ε a5, ← ringPush_add_two_pi _ v u ε (Real.pi / 2 - a5)]
      congr 1
      linarith
    have e1 : ringPush (L i) v u ε a1 = R a1 := by
      rw [hR, ← ringPush_swap (L i) u v ε a1]
      congr 1
      linarith
    have e' := hTS x t hx ht
    rw [e1, e5] at e'
    simp only [Fintype.sum_bool] at e ⊢
    omega
  rcases hcols with ⟨hC, hB⟩ | ⟨hB, hC⟩
  · exact ⟨fun _ => R a5, fun _ => R a1, fun _ => col5.1 hB, fun _ => col1.2 hC, keyF, keyS,
      _, _, k, hk, cF, cS, hFe, hSe', hdiff⟩
  · exact ⟨fun _ => R a1, fun _ => R a5, IsCornerData.of_swapped (fun _ => col1.1 hB)
      (fun _ => col5.2 hC) (fun x t hx ht => (keyF x t hx ht).symm)
      (fun x t hx ht => (keyS x t hx ht).symm) hk cF cS hFe hSe' hdiff⟩

/-- **Corner push-offs exist.** -/
theorem IsCrossedPair.exists_cornerLoops (h : IsCrossedPair L c F S)
    (hcol : IsColouring F S B C) (e : Fin m ⊕ Fin n) :
    ∃ zB zC, IsCornerData F S B C (commonCurve L c e) zB zC := by
  rcases e with j | i
  · exact h.exists_cornerData_circle hcol j
  · exact h.exists_cornerData_edge hcol i

end Knot.GordonLitherland
