/-
The cap of a layering consists of copies of the positive part of the edge.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GoodStep
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.BasePair
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CopiesSheet
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.SameFilling
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurnedCap
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalCopies

/-!
# The cap of a layering

The sheet of a layering with narrow bands is capped straight.  The suture function of the filling
can be chosen as a multiple of that of the piece near the sutures, and for it the cap consists of
copies of `R₊` too.  So no circle of its rim bounds a disc in the edge.

## Main results

* `FurtherTheorems.ZeroSurgery.IsMatched.isShifted`
* `FurtherTheorems.ZeroSurgery.exists_shiftedCap`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

section Piece

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P Q : Piece M} {φ : M → ℂ}

/-- Whether a circle bounds a disc in a part of the edge depends only on the sets of the piece. -/
theorem hasTrivialCircle_of_hasSameSets (h : P.HasSameSets Q) {S : Set M}
    (ht : P.HasTrivialCircle S) : Q.HasTrivialCircle S := by
  obtain ⟨f, hf, hi, hm, hS⟩ := ht
  exact ⟨f, hf, hi, by rwa [h.rPlus_eq, h.rMinus_eq], hS⟩

/-- With onto germs both parts of the edge are connected. -/
theorem isConnected_part [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M]
    (hG : IsGermOnto Q.height Q.sign) (b : Bool) : IsConnected (Q.part b) := by
  obtain ⟨hm, hp⟩ := isGroupoidOnto_parts_of_isGermOnto Q hG
  cases b
  · exact (hm.isPathConnected (isPathConnected_side Q)).isConnected
  · exact (hp.isPathConnected (isPathConnected_side Q)).isConnected

end Piece

section Filling

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}
  {e : N × ℝ → N} {C r : ℝ}

/-- Thin bands about the filled sutures are inside the filling. -/
theorem exists_filledBand_notMem_edge [T2Space N] [IsManifold (𝓡 3) ∞ N]
    (hQ : IsFilling ι γ P Q) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∀ r ≤ r₀, ∀ y ∈ P.filledBand r, ι y ∉ Q.edge := by
  obtain ⟨U, -, hPU, hιU, -⟩ := hQ.exists_nhds
  have hι : ContinuousOn ι P.edge := (continuousOn_iff_continuous_domRestrict.2
    hιU.continuous).mono (Piece.edge_subset_side.trans hPU)
  have hE : IsClosed Q.edge := isClosed_eq Q.continuous_height continuous_const
  obtain ⟨r₀, V, h0, h1, -, hKV, hV, -⟩ := P.exists_filledBand_off
    (hι.preimage_isClosed_of_isClosed P.isCompact_edge.isClosed hE)
    (disjoint_left.2 fun x hx hxf => notMem_edge_of_filled hQ hxf hx.2)
  refine ⟨r₀, ⟨h0, h1⟩, fun r hr y hy hyQ => ?_⟩
  obtain ⟨x, hx, hxy⟩ := hy
  have hsub : {z ∈ P.edge | |P.sign z| ≤ r} ⊆ {z ∈ P.edge | |P.sign z| ≤ r₀} :=
    fun z hz => ⟨hz.1, hz.2.trans hr⟩
  exact disjoint_left.1 hV (hKV ⟨(connectedComponentIn_subset _ _ hxy).1, hyQ⟩)
    ⟨x, hx, connectedComponentIn_mono x hsub hxy⟩

end Filling

section Cap

/-- Off the band the climbs on both sides are none or all. -/
private theorem climb_eq {δ : ℝ} {n : ℕ} {a b : ℝ → ℝ} (ha : IsProfile δ n a)
    (hb : IsProfile δ n b) (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ |t|) (q : ℝ) :
    (1 - q) * a t + q * b (t + δ) = if 0 < t then (n : ℝ) else 0 := by
  rcases le_abs'.1 ht with h | h
  · rw [ha.eq_zero _ (by linarith), hb.eq_zero _ (by linarith), if_neg (by linarith)]
    ring
  · rw [ha.eq_natCast _ h, hb.eq_natCast _ (by linarith), if_pos (by linarith)]
    ring

/-- A profile stretched. -/
private theorem isProfile_div {δ C : ℝ} {n : ℕ} {a : ℝ → ℝ} (ha : IsProfile δ n a) (hC : 0 < C) :
    IsProfile (C * δ) n fun t => a (t / C) where
  contDiff := ha.contDiff.comp (contDiff_id.div_const C)
  monotone := fun s t hst => ha.monotone (by gcongr)
  eq_zero t ht := ha.eq_zero _ (div_nonpos_of_nonpos_of_nonneg ht hC.le)
  eq_natCast t ht := ha.eq_natCast _ ((le_div_iff₀' hC).2 ht)

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}
  {C δ : ℝ} {n : ℕ} {o D : N → ℝ} {o' : M → ℝ} {ψ : N → ℂ} {χ : M → ℂ}

/-- A cap of copies of `R₊` that is minus one on the two discs is made of copies of `R₊`. -/
theorem IsMatched.isShifted (hm : IsMatched ι P Q c f C) (hQ : IsFilling ι γ P Q)
    (hc : IsOneCap ι P Q c f) (hδ : 0 < δ) (hδC : C * δ ≤ 1) (hχ : Q.IsSheet χ)
    (hψ : P.IsShifted (fun _ => -1) δ o n ψ) (hD : ContinuousOn D P.side)
    (heq : ∀ y ∈ P.side, χ (ι y) = ψ y * (Circle.exp (D y) : ℂ))
    (hD0 : ∀ y ∈ coreEdge P c, D y = 0)
    (hcap : ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, χ (f b w) = -1)
    (ho : ∀ y ∈ coreEdge P c, C * |P.sign y| ≤ 1 → o' (ι y) = o y) :
    Q.IsShifted (fun _ => -1) (C * δ) o' n χ := by
  have hC : 0 < C := zero_lt_one.trans_le hm.one_le
  obtain ⟨a, b, u, ha, hb, hu, hψu, hua⟩ := hψ
  set L : N → ℝ := fun y => u y + D y / (2 * π) with hLdef
  have hL : ContinuousOn L P.side := hu.add (hD.div_const _)
  have hχL : ∀ y ∈ P.side, χ (ι y) = -(Circle.exp (2 * π * L y) : ℂ) := fun y hy => by
    rw [heq y hy, hψu y hy, neg_one_mul, neg_mul, ← Circle.coe_mul, ← Circle.exp_add]
    congr 3
    simp only [hLdef]
    field_simp
  -- the class of the cap and its lift
  have hn : ∀ x ∈ Q.side, ‖-χ x‖ = 1 := fun x hx => by rw [norm_neg, hχ.norm_eq_one x hx]
  have hg := continuousOn_sheetClass (φ := fun x => -χ x)
    hχ.contMDiff.continuous.neg.continuousOn hn
  have hgχ : ∀ x ∈ Q.side, (sheetClass (fun x => -χ x) x : ℂ) = -χ x := fun x hx =>
    coe_sheetClass (φ := fun x => -χ x) (hn x hx)
  obtain ⟨U, -, hPU, hιU, -⟩ := hQ.exists_nhds
  have hιc : ContinuousOn ι P.side := (continuousOn_iff_continuous_domRestrict.2
    hιU.continuous).mono hPU
  have hιi : InjOn ι P.side := (injOn_iff_injective.2 hιU.injective).mono hPU
  have : Nonempty N := P.isConnected.nonempty.to_type
  have hinv (y) (hy : y ∈ P.side) : invFunOn ι P.side (ι y) = y := hιi.leftInvOn_invFunOn hy
  have hl : HasLiftOn (sheetClass fun x => -χ x) (ι '' P.side) := by
    refine ⟨fun x => 2 * π * L (invFunOn ι P.side x), (continuousOn_const.mul hL).comp
      (continuousOn_invFunOn P.isCompactSide.isCompact hιc hιi) ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      rwa [hinv y hy]
    · rintro _ ⟨y, hy, rfl⟩
      simp only [hinv y hy]
      exact Circle.ext (by rw [hgχ _ (hQ.subset (mem_image_of_mem ι hy)), hχL y hy, neg_neg])
  obtain ⟨θ, hθ, hθg⟩ := hQ.hasLiftOn hg hl
  have hθχ : ∀ x ∈ Q.side, χ x = -(Circle.exp (θ x) : ℂ) := fun x hx => by
    rw [hθg x hx, hgχ x hx, neg_neg]
  -- on the piece the lift is the given one, up to whole turns
  obtain ⟨x₀, hx₀⟩ := P.isConnected.nonempty
  have hint : ∀ y ∈ P.side, ∃ m : ℤ, θ (ι y) / (2 * π) - L y = m := fun y hy => by
    have h1 := (hθχ _ (hQ.subset (mem_image_of_mem ι hy))).symm.trans (hχL y hy)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext (neg_injective h1))
    exact ⟨m, by rw [hm]; field_simp; ring⟩
  obtain ⟨m, hm₀⟩ := hint x₀ hx₀
  have hθL : ∀ y ∈ P.side, θ (ι y) / (2 * π) - m = L y := fun y hy => by
    have := eq_of_isPreconnected_of_int P.isConnected.isPreconnected
      (f := fun y => θ (ι y) / (2 * π) - L y) (((hθ.comp hιc fun y hy => hQ.subset
        (mem_image_of_mem ι hy)).div_const _).sub hL) hint hy hx₀
    simp only [hm₀] at this
    linarith
  have hfar (x) (hx : 1 < |Q.sign x|) : (1 - o' x) * a (Q.sign x / C) +
      o' x * b ((Q.sign x + C * δ) / C) = if 0 < Q.sign x then (n : ℝ) else 0 := by
    rw [add_div, mul_div_cancel_left₀ _ hC.ne', climb_eq ha hb hδ]
    · exact if_congr (div_pos_iff_of_pos_right hC) rfl rfl
    · rw [abs_div, abs_of_pos hC, le_div_iff₀' hC]
      linarith
  have hcore : ∀ y ∈ coreEdge P c, θ (ι y) / (2 * π) - m = (1 - o' (ι y)) * a (Q.sign (ι y) / C) +
      o' (ι y) * b ((Q.sign (ι y) + C * δ) / C) := fun y hy => by
    have h1 : θ (ι y) / (2 * π) - m = (1 - o y) * a (P.sign y) + o y * b (P.sign y + δ) := by
      rw [hθL y (Piece.edge_subset_side hy.1), ← hua y hy.1]
      simp [hLdef, hD0 y hy]
    rw [h1]
    rcases le_or_gt (C * |P.sign y|) 1 with hs | hs
    · rw [ho y hy hs, (hm.eventually_eq y hy (.inr hs)).self_of_nhds, ← mul_add,
        mul_div_cancel_left₀ _ hC.ne', mul_div_cancel_left₀ _ hC.ne']
    · rw [hfar, climb_eq ha hb hδ]
      · exact if_congr (hQ.sign y hy.1 (hc.core y hy).1).1 rfl rfl
      · nlinarith
      · refine not_le.1 fun h => ?_
        rw [(hm.eventually_eq y hy (.inl h)).self_of_nhds, abs_mul, abs_of_pos hC] at h
        linarith
  have hedge : ∀ x ∈ Q.edge, θ x / (2 * π) - m = (1 - o' x) * a (Q.sign x / C) +
      o' x * b ((Q.sign x + C * δ) / C) := fun x hx => by
    rcases hc.cover x hx with ⟨y, hy, rfl⟩ | ⟨s, w, hw, rfl⟩
    · exact hcore y hy
    have hw := ball_subset_closedBall hw
    have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hB : IsPreconnected (closedBall (0 : ℂ) 1) := (convex_closedBall 0 1).isPreconnected
    have hfE : MapsTo (f s) (closedBall 0 1) Q.side := fun w hw =>
      Piece.edge_subset_side (hc.sign_cap_ne_zero hQ s hw).1
    have hθ1 : θ (f s w) / (2 * π) = θ (f s 1) / (2 * π) := by
      refine eq_of_isPreconnected_of_int (f := fun w => θ (f s w) / (2 * π)) hB
        ((hθ.comp (hc.continuousOn_cap s) hfE).div_const _) (fun w hw => ?_) hw h1
      have h2 := (hθχ _ (hfE hw)).symm.trans (hcap s w hw)
      obtain ⟨i, hi⟩ := Circle.exp_eq_one.1 (Circle.ext (neg_injective h2))
      exact ⟨i, by rw [hi]; field_simp⟩
    have hsgn : 0 < Q.sign (f s w) ↔ 0 < Q.sign (f s 1) := by
      have hne : ∀ w ∈ closedBall (0 : ℂ) 1, Q.sign (f s w) ≠ 0 := fun w hw =>
        abs_pos.1 (zero_lt_one.trans (hm.one_lt s w hw))
      have hA := (hB.image _ (hc.continuousOn_cap s)).subset_or_subset
        (isOpen_lt continuous_const Q.continuous_sign)
        (isOpen_lt Q.continuous_sign continuous_const)
        (disjoint_left.2 fun y (h : 0 < Q.sign y) (h' : Q.sign y < 0) => lt_asymm h h')
        (by rintro _ ⟨w, hw, rfl⟩; exact (hne w hw).symm.lt_or_gt)
      rcases hA with h | h
      · exact iff_of_true (h (mem_image_of_mem _ hw)) (h (mem_image_of_mem _ h1))
      · exact iff_of_false (h (mem_image_of_mem _ hw)).not_gt (h (mem_image_of_mem _ h1)).not_gt
    obtain ⟨z, hz⟩ := hc.exists_eq_cap s (w := 1) norm_one
    have hcz := hcore _ ((hc.halfAnnulus_mem s (z, 1)).2.2 rfl)
    rw [hz, hfar _ (hm.one_lt s 1 h1)] at hcz
    rw [hfar _ (hm.one_lt s w hw), hθ1, hcz]
    exact if_congr hsgn.symm rfl rfl
  refine ⟨fun t => a (t / C), fun t => b (t / C), fun x => θ x / (2 * π) - m, isProfile_div ha hC,
    isProfile_div hb hC, (hθ.div_const _).sub continuousOn_const, fun x hx => ?_, hedge⟩
  rw [hθχ x hx, neg_one_mul, mul_sub, mul_div_cancel₀ _ (by positivity), Circle.exp_sub,
    Circle.exp_two_pi_mul_int, div_one]

end Cap

variable {N M : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- **The cap of a layering.**  On the edge the cap is made of copies of `R₊` too. -/
theorem exists_shiftedCap (oN : ManifoldOrientation (𝓡 3) N) (oM : ManifoldOrientation (𝓡 3) M)
    (hQ : IsFilling ι γ P Q) (hf : IsConnected P.filled)
    (hG : IsGermOnto Q.height Q.sign) (hoff : HasClassOffFilled P) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc 0 r₀, ∀ φ ψ ε, IsLayering P δ φ ψ ε →
      ∃ (P₁ : Piece N) (ψ₁ : N → ℂ) (Q₁ Q₂ : Piece M) (χ : M → ℂ) (δ' : ℝ) (o : M → ℝ) (n : ℕ)
        (e : M × ℝ → M),
        P.IsMovedSheet ψ P₁ ψ₁ ∧ P₁.IsMovedSheet ψ₁ P ψ ∧ IsStraightCap ι γ P₁ ψ₁ Q₁ χ ∧
        Q.HasSameSets Q₁ ∧ Q₁.HasSameSets Q₂ ∧ 0 < n ∧ δ' ∈ Ioc (0 : ℝ) 1 ∧ Q₂.IsBandChart δ' e ∧
        Q₂.IsSideChoice δ' o ∧ Q₂.IsShifted (fun _ => -1) δ' o n χ ∧
        ¬ Q₁.HasTrivialCircle (Q₁.rim χ) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hN := isOrientableManifold_of_manifoldOrientation oN
  have hM := isOrientableManifold_of_manifoldOrientation oM
  obtain ⟨c, f, hc₀⟩ := exists_isOneCap hQ hf
  obtain ⟨Q₂, C, hs, -, hQ₂, hC1, heq, hlt⟩ := exists_matched hQ hc₀
  have hc := isOneCap_of_hasSameSets hs hc₀
  have hm : IsMatched ι P Q₂ c f C := ⟨hC1, heq, hlt⟩
  have hG₂ := isGermOnto_of_hasSameSets hs hG
  have hC : 0 < C := zero_lt_one.trans_le hC1
  obtain ⟨r₁, hr₁, hcap⟩ := exists_turnedCap hN hQ hf
  obtain ⟨r₂, hr₂, hin⟩ := exists_filledBand_notMem_edge hQ
  have hR : 0 < min r₁ (min r₂ C⁻¹) := lt_min hr₁.1 (lt_min hr₂.1 (inv_pos.2 hC))
  refine ⟨min r₁ (min r₂ C⁻¹) / 4, ⟨by linarith, by linarith [min_le_left r₁ (min r₂ C⁻¹), hr₁.2]⟩,
    fun δ ⟨hδ, hδR⟩ φ ψ ε hL => ?_⟩
  have h4 : 4 * δ ≤ min r₁ (min r₂ C⁻¹) := by linarith
  have h41 : 4 * δ ≤ r₁ := h4.trans (min_le_left _ _)
  have h42 : 4 * δ ≤ r₂ := (h4.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h4C : C * (4 * δ) ≤ 1 := by
    have : 4 * δ ≤ C⁻¹ := (h4.trans (min_le_right _ _)).trans (min_le_right _ _)
    calc C * (4 * δ) ≤ C * C⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hC.ne'
  have hδC : C * δ ≤ 1 := by nlinarith
  have h40 : 4 * δ ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, h41.trans hr₁.2⟩
  -- the layering is banded with wide sides
  obtain ⟨o₀, n, hn, ho₀, hoa₀, hsh₀⟩ := hL.exists_isShifted
  obtain ⟨o, ho, hoo⟩ := exists_wideSides ⟨hδ, by linarith [h40.2]⟩ ho₀
  have hsh := isShifted_congr_sides hsh₀ hδ.le hoo
  have hoS : ∀ y ∈ P.sutures, o y = o₀ y := fun y hy =>
    hoo y hy.1 (by rw [hy.2, abs_zero]; exact hδ.le)
  have hoa : P.SidesAway o := fun s x hx h1 h2 => by
    obtain ⟨y, hy, h3⟩ := hoa₀ s x hx h1 h2
    exact ⟨y, hy, by rw [hoS y hy.2.1, h3]⟩
  have hmono {r : ℝ} (hr : r ≤ 1) : P.IsSideChoice r o :=
    ⟨ho.contMDiff, ho.mem_Icc, fun x hx h => ho.eventually_eq x hx (h.trans hr)⟩
  obtain ⟨e, he, -⟩ := (isStraight_const P 0 h40).exists_isBandChart
  have hb := isBanded_of_copies h40.2 he (hmono h40.2) ⟨hδ, by linarith⟩ hsh
  have hoff' : ∀ y ∈ P.edge, δ ≤ |P.sign y| → ψ y = -1 := fun y hy h =>
    hsh.eq_of_notMem_band hδ.le hy h
  have hpar : ∀ y, P.IsParallelToFilled ψ y → y ∈ P.filledBand (4 * δ) := fun y hy =>
    hb.mem_filledBand_of_isParallelToFilled hN hL.isSheet (hmono h40.2) hoa hy
  obtain ⟨θ, hθm, hθc, hθ0, hθ1, hθψ⟩ :=
    exists_climb_filledBand hf hδ (by linarith) (hmono h40.2) hsh
  -- off this band the layering is minus one near the annulus
  set K := coreEdge P c ∩ {y | |P.sign y| ≤ δ}
  have hK : IsClosed K := hc.isCompact_coreEdge.isClosed.inter
    (isClosed_le P.continuous_sign.abs continuous_const)
  have hKO : closure {y ∈ P.edge | ι y ∉ Q.edge} ⊆ Kᶜ := by
    have hA : IsClosed (c '' (univ ×ˢ Icc (-1) 1)) :=
      ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hc.continuousOn.mono
        (prod_mono le_rfl (Icc_subset_Icc (by norm_num) (by norm_num))))).isClosed
    refine (closure_minimal (fun y hy => ?_) hA).trans ?_
    · obtain ⟨z, t, ht, rfl⟩ := (mem_coreEdge_or hy.1).resolve_left fun h => hy.2 (hc₀.core y h).1
      exact ⟨(z, t), ⟨mem_univ _, Ioo_subset_Icc_self ht⟩, rfl⟩
    · rintro _ ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ ⟨h1, h2⟩
      have h3 : t = 1 ∨ t = -1 := by
        by_contra h3
        push Not at h3
        exact h1.2 ⟨(z, t), ⟨mem_univ _, lt_of_le_of_ne ht.1 h3.2.symm,
          lt_of_le_of_ne ht.2 h3.1⟩, rfl⟩
      have h4 : C * |P.sign (c (z, t))| ≤ 1 :=
        (mul_le_mul_of_nonneg_left h2 hC.le).trans hδC
      rcases h3 with rfl | rfl
      · exact (hm.one_lt_end hc z true).not_ge h4
      · exact (hm.one_lt_end hc z false).not_ge h4
  have hann : ∀ y ∈ P.edge, y ∉ coreEdge P c → |P.sign y| ≤ 4 * δ → y ∈ P.filledBand (4 * δ) :=
    fun y hy hyc h => by
      obtain ⟨z, t, ht, rfl⟩ := (mem_coreEdge_or hy).resolve_left hyc
      exact hm.mem_filledBand hc he h4C ⟨(z, t), ⟨mem_univ _, ht⟩, rfl⟩ h
  have hOψ : ∀ y ∈ Kᶜ, y ∈ P.edge → y ∉ P.filledBand (4 * δ) → ψ y = -1 := fun y hyK hy hyb => by
    rcases le_or_gt δ |P.sign y| with h | h
    · exact hoff' y hy h
    · exact absurd (hann y hy (fun h' => hyK ⟨h', h.le⟩) (h.le.trans (by linarith))) hyb
  obtain ⟨P₁, ψ₁, Q₁, χ, D, hmv, hmv', -, hcp, hsQ₁, -, hD, hDψ, hD0, hnew⟩ :=
    hcap (4 * δ) ⟨h40.1, h41⟩ ψ θ n hn hL.isSheet (hθm.monotoneOn _) hθc.continuousOn hθ0 hθ1 hθψ
      hpar Kᶜ hK.isOpen_compl hKO hOψ
  have hs₁₂ : Q₁.HasSameSets Q₂ := hsQ₁.symm.trans hs
  have hχ := hs₁₂.isSheet hcp.isSheet
  have hDE : ∀ y ∈ P.edge, ι y ∈ Q.edge → y ∉ P.filledBand (4 * δ) ∧ D y = 0 := fun y hy hyQ => by
    have hyb : y ∉ P.filledBand (4 * δ) := fun h => hin _ h42 y h hyQ
    exact ⟨hyb, hD0 y hy hyb⟩
  have heqχ : ∀ y ∈ P.side, χ (ι y) = ψ y * (Circle.exp (D y) : ℂ) := fun y hy => by
    rw [← hDψ y hy]
    exact hcp.apply_image y (hmv.hasSameSets.side_eq ▸ hy)
  have hsQ : Q₂.edge = Q.edge := hs.edge_eq
  have hcapχ : ∀ b, ∀ w ∈ closedBall (0 : ℂ) 1, χ (f b w) = -1 := fun b w hw => by
    have hwQ : f b w ∈ Q.edge := hsQ ▸ (hc.sign_cap_ne_zero hQ₂ b hw).1
    by_cases hwP : f b w ∈ ι '' P.side
    swap
    · exact hnew _ hwQ hwP
    obtain ⟨y, hy, hyw⟩ := hwP
    have hyE : y ∈ P.edge := by
      by_contra h
      have := hQ.height_pos_image (lt_of_le_of_ne hy fun h' => h h'.symm)
      rw [hyw] at this
      exact this.ne' hwQ
    obtain ⟨hyb, hyD⟩ := hDE y hyE (hyw ▸ hwQ)
    rw [← hyw, heqχ y hy, hyD, Circle.exp_zero, Circle.coe_one, mul_one]
    refine hoff' y hyE (not_lt.1 fun h => ?_)
    by_cases hyc : y ∈ coreEdge P c
    · have h1 : C * |P.sign y| ≤ 1 := (mul_le_mul_of_nonneg_left h.le hC.le).trans hδC
      have h2 := hm.one_lt b w hw
      rw [← hyw, (hm.eventually_eq y hyc (.inr h1)).self_of_nhds, abs_mul, abs_of_pos hC] at h2
      exact h2.not_ge h1
    · exact hyb (hann y hyE hyc (h.le.trans (by linarith)))
  -- the sides of the filling
  obtain ⟨o', ho', hoa', hoo'⟩ := exists_isSideChoice_filling oN hQ₂ hc hm (isConnected_part hG₂)
    ⟨one_pos, le_rfl⟩ (hmono (by rw [one_div]; exact inv_le_one_of_one_le₀ hC1)) hoa
  have hshQ := hm.isShifted hQ₂ hc hδ hδC hχ hsh hD heqχ
    (fun y hy => (hDE y hy.1 (hc₀.core y hy).1).2) hcapχ hoo'
  have hmono' {r : ℝ} (hr : r ≤ 1) : Q₂.IsSideChoice r o' :=
    ⟨ho'.contMDiff, ho'.mem_Icc, fun x hx h => ho'.eventually_eq x hx (h.trans hr)⟩
  have h4Q : 4 * (C * δ) ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  obtain ⟨e', he', -⟩ := (isStraight_const Q₂ 0 h4Q).exists_isBandChart
  have hbQ := isBanded_of_copies h4Q.2 he' (hmono' h4Q.2) ⟨by positivity, by linarith⟩ hshQ
  refine ⟨P₁, ψ₁, Q₁, Q₂, χ, C * δ, o', n, e', hmv, hmv', hcp, hsQ₁, hs₁₂, hn, ⟨by positivity, hδC⟩,
    he'.mono (by linarith [mul_pos hC hδ]), hmono' hδC, hshQ, ?_⟩
  obtain ⟨β, hβ, hβp⟩ := exists_class_filling hQ₂ hG₂ hoff
  have hβm : ¬ HasLiftOn β Q₂.rMinus := fun h => hβp ((hasLiftOn_side_of_isGroupoidOnto
    (isGroupoidOnto_parts_of_isGermOnto Q₂ hG₂).1 hβ h).mono fun x hx =>
      Piece.edge_subset_side hx.1)
  have hsf := sphereFree_edge_of_not_hasLiftOn (hβ.mono Piece.edge_subset_side)
    (fun b => by rw [outerPart_zero]; cases b <;> assumption)
    fun b => by rw [outerPart_zero]; exact (isConnected_part hG₂ b).isPreconnected
  refine fun h => hbQ.not_hasTrivialCircle hM hχ (hmono' h4Q.2) hoa'
    (Piece.not_hasFilledSphere_of_isEmpty_sphere hM hQ₂.filled hsf) ?_
  rw [hs₁₂.rim_eq]
  exact hasTrivialCircle_of_hasSameSets hs₁₂ h

end FurtherTheorems.ZeroSurgery

end
