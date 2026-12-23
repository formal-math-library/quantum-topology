/-
The orthogonal complement of the common loops of two crossed surfaces, in linking numbers.
-/
import Canon.Lemmas.GordonLitherland.ComplementCorner
import Canon.Lemmas.GordonLitherland.QuadrantJump
import Mathlib.Topology.TietzeExtension

/-!
# The colours against the common curves

If weighted loops of one colour and weighted loops of the other link all loops of both surfaces
alike, then on either surface they link as a fixed combination of the two-sided push-offs of the
crossing circles and of the components of the edge.  For the difference of their solid angles has
lifts on both surfaces, which differ by constants along the common curves; after subtracting
multiples of the lifts of the corner push-offs the two lifts agree there, extend to space, and the
solid angle of the first colour so corrected has a lift on space.

## Main results

* `Knot.GordonLitherland.IsCrossedPair.exists_rat_sum_transfer_eq`.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

local instance : Fact ((0 : ℝ) < 4 * Real.pi) := ⟨by positivity⟩

namespace Knot.GordonLitherland

/-- Finitely many rational numbers have a common denominator. -/
theorem exists_common_den {A : Type*} [Fintype A] (w : A → ℚ) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ a, ∃ k : ℤ, (k : ℚ) = D * w a := by
  classical
  refine ⟨∏ a, ((w a).den : ℤ), Finset.prod_ne_zero_iff.2 fun a _ => mod_cast (w a).den_nz,
    fun a => ⟨(∏ b ∈ Finset.univ.erase a, ((w b).den : ℤ)) * (w a).num, ?_⟩⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a)]
  push_cast
  rw [mul_assoc, mul_comm ((w a).den : ℚ), Rat.mul_den_eq_num]

/-- The solid angle of a family with two parts, the second weighted by its first index. -/
theorem angleSum_elim {A E : Type*} [Fintype A] [Fintype E] (K : ℤ) (u : A → ℤ) (r : E → ℤ)
    (a : A → ℝ → E3) (b : E → Bool → ℝ → E3) (z : E3) :
    angleSum (Sum.elim (fun i => K * u i) fun p : E × Bool => -r p.1)
        (Sum.elim a fun p : E × Bool => b p.1 p.2) z =
      K • angleSum u a z - ∑ e, r e • angleSum (fun _ : Bool => (1 : ℤ)) (b e) z := by
  simp only [angleSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
    Finset.smul_sum, neg_smul, one_smul, mul_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The class of a combination of lifts. -/
theorem coe_mul_sub_sum {E : Type*} [Fintype E] {p : ℝ} (K : ℤ) (r : E → ℤ) {f : ℝ} {g : E → ℝ}
    {P Q : AddCircle p} {P' Q' : E → AddCircle p} (hf : (f : AddCircle p) = P - Q)
    (hg : ∀ e, (g e : AddCircle p) = P' e - Q' e) :
    (((K : ℝ) * f - ∑ e, (r e : ℝ) * g e : ℝ) : AddCircle p) =
      (K • P - ∑ e, r e • P' e) - (K • Q - ∑ e, r e • Q' e) := by
  have hsum : ((∑ e, r e • g e : ℝ) : AddCircle p) = ∑ e, r e • (g e : AddCircle p) :=
    (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples p)) _ _).trans
      (Finset.sum_congr rfl fun e _ => AddCircle.coe_zsmul p)
  simp only [← zsmul_eq_mul]
  rw [AddCircle.coe_sub, AddCircle.coe_zsmul, hsum, hf]
  simp only [hg, smul_sub, Finset.sum_sub_distrib]
  abel

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m} {F S B C : Set E3}
variable {A A' : Type*} [Fintype A] [Fintype A']

/-- Weighted loops of the colours that link the loops of both surfaces alike link them, up to a
nonzero factor, as a combination of the corner push-offs. -/
theorem IsCrossedPair.exists_int_sum_transfer_eq (h : IsCrossedPair L c F S)
    (hcol : IsColouring F S B C) {zB : A → ℝ → E3} {zC : A' → ℝ → E3}
    (hzB : ∀ a, IsLoopIn B (zB a)) (hzC : ∀ a, IsLoopIn C (zC a)) (u : A → ℤ) (u' : A' → ℤ)
    (hF : ∀ x, IsLoopIn F x →
      ∑ a, u a * curveLinkingNumber x (zB a) = ∑ a, u' a * curveLinkingNumber x (zC a))
    (hS : ∀ x, IsLoopIn S x →
      ∑ a, u a * curveLinkingNumber x (zB a) = ∑ a, u' a * curveLinkingNumber x (zC a)) :
    ∃ (K : ℤ) (r : Fin m ⊕ Fin n → ℤ), K ≠ 0 ∧
      (∀ x (t : Fin m ⊕ Fin n → ℤ), IsLoopIn F x →
        (∀ e, IsTransferLinkingNumber F x (commonCurve L c e) (t e)) →
        K * ∑ a, u a * curveLinkingNumber x (zB a) = ∑ e, r e * (2 * t e)) ∧
      ∀ x (t : Fin m ⊕ Fin n → ℤ), IsLoopIn S x →
        (∀ e, IsTransferLinkingNumber S x (commonCurve L c e) (t e)) →
        K * ∑ a, u a * curveLinkingNumber x (zB a) = ∑ e, r e * (2 * t e) := by
  classical
  -- lifts of the difference of the solid angles
  set W : A ⊕ A' → ℤ := Sum.elim u fun a => -u' a
  set zA : A ⊕ A' → ℝ → E3 := Sum.elim zB zC
  have hA : ∀ j, IsLoopIn Fᶜ (zA j) ∧ IsLoopIn Sᶜ (zA j) := fun j =>
    hcol.isLoopIn_compl (j.casesOn (fun a => .inl (hzB a)) fun a => .inr (hzC a))
  have hzero : ∀ {G : Set E3}, (∀ x, IsLoopIn G x →
      ∑ a, u a * curveLinkingNumber x (zB a) = ∑ a, u' a * curveLinkingNumber x (zC a)) →
      ∀ x, IsLoopIn G x → ∑ j, W j * curveLinkingNumber x (zA j) = 0 := fun hG x hx => by
    simp [W, zA, hG x hx]
  obtain ⟨fF, hfF, heF⟩ := exists_lift_angleSum (fun x hx U hU => h.exists_joined_nhd_left hx hU)
    (fun j => (hA j).1) (hzero hF)
  obtain ⟨fS, hfS, heS⟩ := exists_lift_angleSum (fun x hx U hU => h.exists_joined_nhd_right hx hU)
    (fun j => (hA j).2) (hzero hS)
  -- corner push-offs
  choose ZB ZC cd using fun e => h.exists_cornerLoops hcol e
  choose gF gS k hk hgF hgS hegF hegS hd using fun e => (cd e).exists_lifts
  have hdF : ∀ e, range (commonCurve L c e) ⊆ F ∩ S := fun e => by
    rintro _ ⟨t, rfl⟩
    exact ⟨(h.isLoopIn_commonCurve e).1.mem t, (h.isLoopIn_commonCurve e).2.mem t⟩
  have hN : ∀ e, ∃ N : ℤ, ∀ z ∈ range (commonCurve L c e), fF z - fS z = 4 * Real.pi * N := by
    intro e
    have hcoe : ∀ z ∈ range (commonCurve L c e),
        (fF z : AddCircle (4 * Real.pi)) - (fS z : AddCircle (4 * Real.pi)) = 0 := fun z hz => by
      rw [heF z (hdF e hz).1, heS z (hdF e hz).2, sub_self]
    have h0 := hcoe _ (mem_range_self 0)
    rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨N, hN⟩ := h0
    rw [zsmul_eq_mul] at hN
    refine ⟨N, fun z hz => ?_⟩
    rw [AddCircle.sub_eq_sub_of_coe_sub_eq
      (isPreconnected_range (h.isLoopIn_commonCurve e).1.contDiff.continuous)
      (hfF.mono fun y hy => (hdF e hy).1) (hfS.mono fun y hy => (hdF e hy).2) hcoe hz
      (mem_range_self 0), ← hN, mul_comm]
  choose N hN using hN
  set K : ℤ := ∏ e, k e with hKdef
  set r : Fin m ⊕ Fin n → ℤ := fun e => N e * ∏ e' ∈ Finset.univ.erase e, k e' with hrdef
  have hKr : ∀ e, (K : ℝ) * N e = r e * k e := fun e => by
    have : K * N e = r e * k e := by
      rw [hKdef, hrdef, ← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
      ring
    exact_mod_cast this
  set GF : E3 → ℝ := fun z => (K : ℝ) * fF z - ∑ e, (r e : ℝ) * gF e z with hGF
  set GS : E3 → ℝ := fun z => (K : ℝ) * fS z - ∑ e, (r e : ℝ) * gS e z with hGS
  have cGF : ContinuousOn GF F :=
    (continuousOn_const.mul hfF).sub (continuousOn_finsetSum _ fun e _ =>
      continuousOn_const.mul (hgF e))
  have cGS : ContinuousOn GS S :=
    (continuousOn_const.mul hfS).sub (continuousOn_finsetSum _ fun e _ =>
      continuousOn_const.mul (hgS e))
  have hagree : ∀ z ∈ F ∩ S, GF z = GS z := fun z hz => by
    obtain ⟨e₀, he₀⟩ := mem_iUnion.1 (h.inter_eq_iUnion ▸ hz)
    have hs : ∑ e, ((r e : ℝ) * gF e z - (r e : ℝ) * gS e z) =
        (r e₀ : ℝ) * (4 * Real.pi * k e₀) := by
      rw [Finset.sum_eq_single e₀ (fun e _ hne => ?_) (fun he => absurd (Finset.mem_univ _) he),
        ← mul_sub, (hd e₀ z hz).1 he₀]
      rw [(hd e z hz).2 fun hze => disjoint_left.1 (h.disjoint_commonCurve hne) hze he₀, sub_self]
    rw [Finset.sum_sub_distrib] at hs
    simp only [hGF, hGS]
    linear_combination (K : ℝ) * hN e₀ z he₀ - hs + 4 * Real.pi * hKr e₀
  -- the two colours' families
  set wB : A ⊕ (Fin m ⊕ Fin n) × Bool → ℤ := Sum.elim (fun a => K * u a) fun p => -r p.1
  set aB : A ⊕ (Fin m ⊕ Fin n) × Bool → ℝ → E3 := Sum.elim zB fun p => ZB p.1 p.2
  set wC : A' ⊕ (Fin m ⊕ Fin n) × Bool → ℤ := Sum.elim (fun a => K * u' a) fun p => -r p.1
  set aC : A' ⊕ (Fin m ⊕ Fin n) × Bool → ℝ → E3 := Sum.elim zC fun p => ZC p.1 p.2
  have hB : ∀ j, IsLoopIn B (aB j) := fun j =>
    j.casesOn hzB fun p => (cd p.1).mem_left p.2
  have hC : ∀ j, IsLoopIn C (aC j) := fun j =>
    j.casesOn hzC fun p => (cd p.1).mem_right p.2
  have hW : ∀ z, angleSum W zA z = angleSum u zB z - angleSum u' zC z := fun z => by
    simp only [W, zA, angleSum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_smul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have heGF : ∀ z ∈ F, (GF z : AddCircle (4 * Real.pi)) = angleSum wB aB z - angleSum wC aC z :=
    fun z hz => by
      rw [hGF, angleSum_elim, angleSum_elim]
      exact coe_mul_sub_sum K r ((heF z hz).trans (hW z)) fun e => hegF e z hz
  have heGS : ∀ z ∈ S, (GS z : AddCircle (4 * Real.pi)) = angleSum wB aB z - angleSum wC aC z :=
    fun z hz => by
      rw [hGS, angleSum_elim, angleSum_elim]
      exact coe_mul_sub_sum K r ((heS z hz).trans (hW z)) fun e => hegS e z hz
  -- the common extension
  have hFc := h.isCompact_left.isClosed
  have hSc := h.isCompact_right.isClosed
  set G₀ : E3 → ℝ := fun z => if z ∈ F then GF z else GS z with hG₀
  have cG₀ : ContinuousOn G₀ (F ∪ S) :=
    (cGF.congr fun z hz => if_pos hz).union_of_isClosed (cGS.congr fun z hz => by
      by_cases hzF : z ∈ F
      · exact (if_pos hzF).trans (hagree z ⟨hzF, hz⟩)
      · exact if_neg hzF) hFc hSc
  obtain ⟨g, -, hg⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    ⟨_, continuousOn_iff_continuous_domRestrict.1 cG₀⟩ (t := univ) (fun _ => mem_univ _)
    univ_nonempty (hFc.union hSc)
  have hgX : ∀ z ∈ F ∪ S, (g z : AddCircle (4 * Real.pi)) =
      angleSum wB aB z - angleSum wC aC z := fun z hz => by
    have e : g z = G₀ z := congrArg (fun f : C(_, ℝ) => f ⟨z, hz⟩) hg
    rw [e]
    simp only [hG₀]
    by_cases hzF : z ∈ F
    · rw [if_pos hzF]; exact heGF z hzF
    · rw [if_neg hzF]; exact heGS z (hz.resolve_left hzF)
  obtain ⟨hsub, hclC, hclB, huniv⟩ := h.closure_colour hcol
  have hX : ∀ z ∈ closure B, z ∈ closure C → z ∈ F ∪ S := fun z hzB hzC => by
    rw [hclB] at hzB
    rw [hclC] at hzC
    exact hzB.elim (fun hb => hzC.resolve_left (disjoint_left.1 hcol.disjoint hb)) id
  have hoffB : closure C ⊆ (curveSupport aB)ᶜ := fun z hz hs => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hs
    refine hclC ▸ hz |>.elim (disjoint_left.1 hcol.disjoint ((hB j).mem t)) fun hx => ?_
    exact (hcol.union_eq ▸ subset_union_left) ((hB j).mem t) hx
  have hoffC : closure B ⊆ (curveSupport aC)ᶜ := fun z hz hs => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hs
    refine hclB ▸ hz |>.elim (fun hb => disjoint_left.1 hcol.disjoint hb ((hC j).mem t))
      fun hx => ?_
    exact (hcol.union_eq ▸ subset_union_right) ((hC j).mem t) hx
  set U : E3 → AddCircle (4 * Real.pi) := fun z =>
    if z ∈ closure C then angleSum wB aB z else angleSum wC aC z + g z with hU
  have cU : ContinuousOn U univ := by
    rw [← huniv]
    refine ((((continuousOn_angleSum (w := wC) (fun j => (hC j).contDiff.of_le ENat.LEInfty.out)
      fun j => (hC j).periodic).mono hoffC).add ((AddCircle.continuous_mk' _).comp
        g.continuous).continuousOn).congr fun z hz => ?_).union_of_isClosed
      (((continuousOn_angleSum (w := wB) (fun j => (hB j).contDiff.of_le ENat.LEInfty.out)
        fun j => (hB j).periodic).mono hoffB).congr fun z hz => if_pos hz)
      isClosed_closure isClosed_closure
    by_cases hzC : z ∈ closure C
    · simp only [hU, if_pos hzC, Pi.add_apply, Function.comp_apply, QuotientAddGroup.mk'_apply]
      rw [hgX z (hX z hz hzC)]
      abel
    · simp only [hU, if_neg hzC]
      rfl
  obtain ⟨θ, hθ, hθU⟩ := AddCircle.exists_continuousOn_lift_convex convex_univ univ_nonempty cU
  have hθB : ∀ z ∈ F ∪ S, (θ z : AddCircle (4 * Real.pi)) = angleSum wB aB z := fun z hz =>
    (hθU z (mem_univ z)).trans (if_pos (hsub hz).2)
  have hfin : ∀ {G : Set E3}, G ⊆ F ∪ S → (∀ j, IsLoopIn Gᶜ (aB j)) →
      ∀ x (t : Fin m ⊕ Fin n → ℤ), IsLoopIn G x →
        (∀ e, ∑ i, curveLinkingNumber x (ZB e i) = 2 * t e) →
        K * ∑ a, u a * curveLinkingNumber x (zB a) = ∑ e, r e * (2 * t e) := by
    intro G hG hoff x t hx hsum
    have e := sum_mul_curveLinkingNumber_eq_zero_of_lift (w := wB) hoff
      (hθ.mono (subset_univ G)) (fun z hz => hθB z (hG hz)) hx
    simp only [wB, aB, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
      neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum] at e
    simp only [Fintype.sum_sum_type]
    linarith
  refine ⟨K, r, Finset.prod_ne_zero_iff.2 fun e _ => hk e, fun x t hx ht => ?_,
    fun x t hx ht => ?_⟩
  · exact hfin subset_union_left (fun j => (hcol.isLoopIn_compl (.inl (hB j))).1) x t hx
      fun e => ((cd e).transfer_left x (t e) hx (ht e)).1
  · exact hfin subset_union_right (fun j => (hcol.isLoopIn_compl (.inl (hB j))).2) x t hx
      fun e => ((cd e).transfer_right x (t e) hx (ht e)).1

/-- **The colours against the common curves.**  Rationally weighted loops of the two colours that
link the loops of both surfaces alike link them as a combination of the two-sided push-offs of
the crossing circles and of the components of the edge. -/
theorem IsCrossedPair.exists_rat_sum_transfer_eq (h : IsCrossedPair L c F S)
    (hcol : IsColouring F S B C) {zB : A → ℝ → E3} {zC : A' → ℝ → E3}
    (hzB : ∀ a, IsLoopIn B (zB a)) (hzC : ∀ a, IsLoopIn C (zC a)) (w : A → ℚ) (w' : A' → ℚ)
    (hF : ∀ x, IsLoopIn F x → ∑ a, w a * (curveLinkingNumber x (zB a) : ℚ) =
      ∑ a, w' a * (curveLinkingNumber x (zC a) : ℚ))
    (hS : ∀ x, IsLoopIn S x → ∑ a, w a * (curveLinkingNumber x (zB a) : ℚ) =
      ∑ a, w' a * (curveLinkingNumber x (zC a) : ℚ)) :
    ∃ r : Fin m ⊕ Fin n → ℚ,
      (∀ x (t : Fin m ⊕ Fin n → ℤ), IsLoopIn F x →
        (∀ e, IsTransferLinkingNumber F x (commonCurve L c e) (t e)) →
        ∑ a, w a * (curveLinkingNumber x (zB a) : ℚ) = ∑ e, r e * (t e : ℚ)) ∧
      ∀ x (t : Fin m ⊕ Fin n → ℤ), IsLoopIn S x →
        (∀ e, IsTransferLinkingNumber S x (commonCurve L c e) (t e)) →
        ∑ a, w a * (curveLinkingNumber x (zB a) : ℚ) = ∑ e, r e * (t e : ℚ) := by
  obtain ⟨D, hD, hk⟩ := exists_common_den (Sum.elim w w')
  choose k hk using hk
  have hu : ∀ a, (k (.inl a) : ℚ) = D * w a := fun a => hk (.inl a)
  have hu' : ∀ a, (k (.inr a) : ℚ) = D * w' a := fun a => hk (.inr a)
  have hint : ∀ {G : Set E3}, (∀ x, IsLoopIn G x → ∑ a, w a * (curveLinkingNumber x (zB a) : ℚ) =
      ∑ a, w' a * (curveLinkingNumber x (zC a) : ℚ)) → ∀ x, IsLoopIn G x →
      ∑ a, k (.inl a) * curveLinkingNumber x (zB a) =
        ∑ a, k (.inr a) * curveLinkingNumber x (zC a) := fun hG x hx => by
    refine Int.cast_injective (α := ℚ) ?_
    push_cast
    simp only [hu, hu', mul_assoc, ← Finset.mul_sum, hG x hx]
  obtain ⟨K, r, hK, h1, h2⟩ :=
    h.exists_int_sum_transfer_eq hcol hzB hzC _ _ (hint hF) (hint hS)
  have hKD : (K : ℚ) * D ≠ 0 := mul_ne_zero (mod_cast hK) (mod_cast hD)
  have key : ∀ {x : ℝ → E3} {t : Fin m ⊕ Fin n → ℤ},
      K * ∑ a, k (.inl a) * curveLinkingNumber x (zB a) = ∑ e, r e * (2 * t e) →
      ∑ a, w a * (curveLinkingNumber x (zB a) : ℚ) =
        ∑ e, 2 * r e / (K * D) * (t e : ℚ) := by
    intro x t e
    have e' := congrArg (fun z : ℤ => (z : ℚ)) e
    push_cast at e'
    simp only [hu, mul_assoc, ← Finset.mul_sum] at e'
    rw [← mul_assoc, mul_comm, ← eq_div_iff hKD] at e'
    rw [e', Finset.sum_div]
    exact Finset.sum_congr rfl fun e _ => by ring
  exact ⟨fun e => 2 * r e / (K * D), fun x t hx ht => key (h1 x t hx ht),
    fun x t hx ht => key (h2 x t hx ht)⟩

end Knot.GordonLitherland
