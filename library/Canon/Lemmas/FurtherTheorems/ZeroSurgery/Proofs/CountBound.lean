/-
The Euler characteristic of a sheet with copies of the positive part of the edge.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.BasePair
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CapKeepingRim
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TautCutEuler
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalCopies

/-!
# The Euler characteristic of copies of `R₊`

A sheet with one curve in each part of the edge of a filling gives one of the piece.  If one or more
copies of `R₊` are added to it such that the children are good, then the Euler characteristic is at
least the sum: the new sheet is capped by a taut cut of the filling, and copies of `R₊` on the first
sheet give a sheet of its class with the same edge.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_shift_of_eqOn_edge`
* `FurtherTheorems.ZeroSurgery.exists_eulerCharacteristic_le`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured
open FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- The climb in the bands only depends on the ratio of the place to the width. -/
theorem bandClimb_mul {C : ℝ} (hC : C ≠ 0) (ρ o t : ℝ) :
    bandClimb (C * ρ) o (C * t) = bandClimb ρ o t := by
  rw [bandClimb, bandClimb, mul_div_assoc, mul_div_assoc, ← mul_sub, ← mul_add,
    mul_div_mul_left _ _ hC, mul_div_mul_left _ _ hC]

/-- Off the band the climb is a whole number of turns. -/
theorem exp_bandClimb_eq_one {ρ t : ℝ} (hρ : 0 < ρ) (o : ℝ) (ht : ρ / 8 ≤ |t|) (k : ℕ) :
    Circle.exp (2 * π * (k * bandClimb ρ o t)) = 1 := by
  rcases le_abs'.1 ht with ht | ht
  · rw [bandClimb_eq_zero hρ _ (by linarith), mul_zero, mul_zero, Circle.exp_zero]
  · rw [bandClimb_eq_one hρ _ ht]
    exact Circle.exp_eq_one.2 ⟨k, by push_cast; ring⟩

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}
  {C : ℝ}

variable [T2Space N]

/-- The narrow band about the filled suture is inside the annulus. -/
theorem IsMatched.filledBand_subset (hm : IsMatched ι P Q c f C) (hc : IsOneCap ι P Q c f) {δ : ℝ}
    (hδ : 0 ≤ δ) (hCδ : C * δ ≤ 1) {y : N} (hy : y ∈ P.filledBand δ) :
    ∃ z, ∃ t ∈ Ioo (-1 : ℝ) 1, c (z, t) = y := by
  obtain ⟨x, hx, hy⟩ := hy
  have hC := zero_le_one.trans hm.one_le
  have hxs := P.filled_subset hx
  have hxB : x ∈ {w ∈ P.edge | |P.sign w| ≤ δ} := ⟨hxs.1, by rw [hxs.2, abs_zero]; exact hδ⟩
  have hxA : x ∈ c '' (univ ×ˢ Ioo (-1) 1) := by
    rw [← hc.zero] at hx
    exact image_mono (prod_mono_right fun s hs => by rw [mem_singleton_iff.1 hs]; norm_num) hx
  obtain ⟨⟨z, t⟩, ⟨-, ht⟩, h⟩ := hm.subset_annulus hc isPreconnected_connectedComponentIn
    (fun w hw => ⟨(connectedComponentIn_subset _ _ hw).1, (mul_le_mul_of_nonneg_left
      (connectedComponentIn_subset _ _ hw).2 hC).trans hCδ⟩)
    ⟨x, mem_connectedComponentIn hxB, hxA⟩ hy
  exact ⟨z, t, ht, h⟩


omit [T2Space N] in
/-- Beside the sutures that are not filled the climb on the filling is that on the piece. -/
theorem IsMatched.bandClimb_eq (hm : IsMatched ι P Q c f C) (hQ : IsFilling ι γ P Q)
    (hc : IsOneCap ι P Q c f) {δ ρ : ℝ} (hCδ : C * δ ≤ 1) (hρ : 0 < ρ) (hρδ : ρ / 8 ≤ δ)
    {o : N → ℝ} {o' : M → ℝ} (ho : ∀ y ∈ coreEdge P c, C * |P.sign y| ≤ C * δ → o' (ι y) = o y)
    {y : N} (hy : y ∈ coreEdge P c) :
    bandClimb (C * ρ) (o' (ι y)) (Q.sign (ι y)) = bandClimb ρ (o y) (P.sign y) := by
  have hC := zero_lt_one.trans_le hm.one_le
  by_cases hs : C * |P.sign y| ≤ C * δ
  · rw [ho y hy hs, (hm.eventually_eq y hy (.inr (hs.trans hCδ))).self_of_nhds,
      bandClimb_mul hC.ne']
  have hs1 : δ < |P.sign y| := lt_of_mul_lt_mul_left (not_le.1 hs) hC.le
  have hs2 : C * ρ / 8 ≤ |Q.sign (ι y)| := by
    have h1 : C * ρ / 8 ≤ C * δ := by rw [mul_div_assoc]; gcongr
    by_cases hs3 : |Q.sign (ι y)| ≤ 1
    · rw [(hm.eventually_eq y hy (.inl hs3)).self_of_nhds, abs_mul, abs_of_pos hC]
      exact h1.trans (not_le.1 hs).le
    · exact h1.trans (hCδ.trans (not_le.1 hs3).le)
  obtain ⟨h2, h3⟩ := hQ.sign y hy.1 (hc.core y hy).1
  have hCρ : 0 < C * ρ := mul_pos hC hρ
  rcases lt_abs.1 hs1 with h4 | h4
  · rw [abs_of_pos (h2.1 (by linarith))] at hs2
    rw [bandClimb_eq_one hCρ _ hs2, bandClimb_eq_one hρ _ (hρδ.trans h4.le)]
  · have h5 : Q.sign (ι y) < 0 := lt_of_le_of_ne (not_lt.1 fun h' => by linarith [h2.2 h'])
      fun h' => by linarith [h3.2 h']
    rw [abs_of_neg h5] at hs2
    rw [bandClimb_eq_zero hCρ _ (by linarith), bandClimb_eq_zero hρ _ (by linarith)]

variable {α : M → ℂ} {φ₁ : N → ℂ} {u₁ : N → ℝ}

/-- Near the closed annulus the map on the piece is minus one on the edge, and the band about the
filled suture is all of the band there. -/
theorem IsBasePair.eventually_annulus (h : IsBasePair ι P Q c f α φ₁ u₁) (hQ : IsFilling ι γ P Q)
    (hc : IsOneCap ι P Q c f) (hm : IsMatched ι P Q c f C) {δ : ℝ} {e : N × ℝ → N}
    (he : P.IsBandChart δ e) (hCδ : C * δ ≤ 1) {y : N} (hy : y ∈ c '' (univ ×ˢ Icc (-1) 1)) :
    ∀ᶠ x in 𝓝 y, x ∈ P.edge → φ₁ x = -1 ∧ (x ∉ P.filledBand δ → δ ≤ |P.sign x|) := by
  obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hy
  have key : ∀ᶠ y in 𝓝 (c (z, t)), y ∈ coreEdge P c → α (ι y) = -1 ∧ 1 < C * |P.sign y| := by
    by_cases ht' : t ∈ Ioo (-1 : ℝ) 1
    · filter_upwards [hc.isCompact_coreEdge.isClosed.isOpen_compl.mem_nhds
        (fun h' : c (z, t) ∈ coreEdge P c => h'.2 ⟨_, ⟨trivial, ht'⟩, rfl⟩)] with y hy hy'
      exact absurd hy' hy
    obtain ⟨b, rfl⟩ : ∃ b, Piece.sideSign b = t := by
      rcases ht.1.eq_or_lt with h' | h'
      · exact ⟨false, h'⟩
      · exact ⟨true, (not_lt.1 fun h'' => ht' ⟨h', h''⟩).antisymm ht.2⟩
    obtain ⟨v, hv, hvz⟩ :=
      (hc.rim_cap b).ge ⟨_, ⟨(z, Piece.sideSign b), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
    have h1 := h.cap b v (sphere_subset_closedBall hv)
    rw [hvz] at h1
    obtain ⟨U, hU, hPU, -, hιs, -⟩ := hQ.exists_nhds
    filter_upwards [(hιs.continuousOn.continuousAt (hU.mem_nhds
      (hPU (Piece.edge_subset_side (hc.mem_coreEdge z b).1)))).eventually h1,
      (isOpen_lt continuous_const (continuous_const.mul P.continuous_sign.abs)).mem_nhds
        (hm.one_lt_end hc z b)] with y hy hy' _ using ⟨hy, hy'⟩
  have hC := zero_lt_one.trans_le hm.one_le
  filter_upwards [key] with y hy hyE
  rcases mem_coreEdge_or (c := c) hyE with h' | ⟨z, t, ht, rfl⟩
  · refine ⟨by rw [h.eqOn_edge hyE, edgeMap_of_mem h', (hy h').1], fun _ => ?_⟩
    exact (lt_of_mul_lt_mul_left (hCδ.trans_lt (hy h').2) hC.le).le
  · exact ⟨by rw [h.eqOn_edge hyE, edgeMap_annulus ht],
      fun hB => (not_le.1 fun hs => hB (hm.mem_filledBand hc he hCδ ⟨_, ⟨trivial, ht⟩, rfl⟩ hs)).le⟩

omit [T2Space N] in
/-- Two sheets of the filling with the same values on the edge, whose angles on the piece agree on
the core, differ by the exponential of a function that is zero on the edge. -/
theorem exists_shift_of_eqOn_edge [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M]
    (hQ : IsFilling ι γ P Q) (hc : IsOneCap ι P Q c f) (hG : IsGermOnto Q.height Q.sign)
    {T ψ : M → ℂ} (hT : Q.IsSheet T) (hψ : Q.IsSheet ψ) (he : EqOn T ψ Q.edge) {w : N → ℝ}
    (hw : ContinuousOn w P.side) (hw0 : ∀ y ∈ coreEdge P c, w y = 0)
    (hwT : ∀ y ∈ P.side, T (ι y) = ψ (ι y) * (Circle.exp (2 * π * w y) : ℂ)) :
    ∃ v : M → ℝ, ContinuousOn v Q.side ∧ EqOn v 0 Q.edge ∧
      ∀ x ∈ Q.side, T x = ψ x * (Circle.exp (2 * π * v x) : ℂ) := by
  have hne (x) (hx : x ∈ Q.side) : ψ x ≠ 0 := norm_ne_zero_iff.1 (by
    rw [hψ.norm_eq_one x hx]; exact one_ne_zero)
  obtain ⟨θ, hθ, hθg⟩ := hasLiftOn_side_of_isGroupoidOnto
    (isGroupoidOnto_parts_of_isGermOnto Q hG).2 (g := fun x => sheetClass T x / sheetClass ψ x)
    (hT.continuousOn_sheetClass.div' hψ.continuousOn_sheetClass)
    ⟨0, continuousOn_const, fun x hx => by simp [sheetClass, he hx.1]⟩
  have hTθ (x) (hx : x ∈ Q.side) : T x = ψ x * (Circle.exp (2 * π * (θ x / (2 * π))) : ℂ) := by
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hθg x hx, Circle.coe_div,
      coe_sheetClass (hT.norm_eq_one x hx), coe_sheetClass (hψ.norm_eq_one x hx),
      mul_div_cancel₀ _ (hne x hx)]
  have hint {s t : ℝ} {x : M} (hx : x ∈ Q.side)
      (h : ψ x * (Circle.exp (2 * π * s) : ℂ) = ψ x * (Circle.exp (2 * π * t) : ℂ)) :
      ∃ n : ℤ, s - t = n := by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective (mul_left_cancel₀ (hne x hx) h))
    exact ⟨n, by have := Real.pi_pos; field_simp at hn; linarith⟩
  have hedge (x) (hx : x ∈ Q.edge) : ∃ n : ℤ, θ x / (2 * π) = n := by
    simpa using hint (t := 0) (Piece.edge_subset_side hx) (by
      rw [← hTθ x (Piece.edge_subset_side hx), he hx]; simp)
  have hι : MapsTo ι P.side Q.side := fun y hy => hQ.subset (mem_image_of_mem ι hy)
  have hcore (b) : c (1, Piece.sideSign b) ∈ coreEdge P c := hc.mem_coreEdge 1 b
  obtain ⟨m, hm⟩ := hint (hι (Piece.edge_subset_side (hcore true).1))
    ((hTθ _ (hι (Piece.edge_subset_side (hcore true).1))).symm.trans
      (hwT _ (Piece.edge_subset_side (hcore true).1)))
  have hP (y) (hy : y ∈ P.side) : θ (ι y) / (2 * π) - w y = m := hm ▸
    eq_of_isPreconnected_of_int (f := fun y => θ (ι y) / (2 * π) - w y)
      P.isConnected.isPreconnected
      (((hθ.comp (continuousOn_injOn_side hQ).1 hι).div_const _).sub hw)
      (fun y hy => hint (hι hy) ((hTθ _ (hι hy)).symm.trans (hwT y hy))) hy
      (Piece.edge_subset_side (hcore true).1)
  refine ⟨fun x => θ x / (2 * π) - m, (hθ.div_const _).sub continuousOn_const, fun x hx => ?_,
    fun x hx => ?_⟩
  · have hx' (y) (hy : y ∈ coreEdge P c) : θ (ι y) / (2 * π) = m := by
      rw [← hP y (Piece.edge_subset_side hy.1), hw0 y hy, sub_zero]
    refine sub_eq_zero.2 ?_
    rcases hc.cover x hx with ⟨y, hy, rfl⟩ | ⟨b, w, hwb, rfl⟩
    · exact hx' y hy
    · obtain ⟨v, hv, hvc⟩ :=
        (hc.rim_cap b).ge ⟨_, ⟨(1, Piece.sideSign b), ⟨trivial, rfl⟩, rfl⟩, rfl⟩
      have hfe (v) (hv : v ∈ closedBall (0 : ℂ) 1) : f b v ∈ Q.edge :=
        (hc.sign_cap_ne_zero hQ b hv).1
      rw [← hx' _ (hcore b), ← hvc]
      exact eq_of_isPreconnected_of_int (f := fun v => θ (f b v) / (2 * π))
        (convex_closedBall (0 : ℂ) 1).isPreconnected
        ((hθ.comp (hc.continuousOn_cap b) fun v hv =>
          Piece.edge_subset_side (hfe v hv)).div_const _) (fun v hv => hedge _ (hfe v hv))
        (ball_subset_closedBall hwb) (sphere_subset_closedBall hv)
  · rw [hTθ x hx, mul_sub, Circle.exp_sub, Circle.exp_eq_one.2 ⟨m, mul_comm _ _⟩, div_one]


variable [T2Space M] [CompactSpace N] [CompactSpace M] [IsManifold (𝓡 3) ∞ N]
  [IsManifold (𝓡 3) ∞ M]

/-- **The Euler characteristic of copies of `R₊`.**  If copies of `R₊` in a narrow band are added to
the map that a sheet with one curve in each part of the edge of the filling gives on the piece, such
that the children have taut fillings, then the Euler characteristic is at least the sum. -/
theorem exists_eulerCharacteristic_le [ConnectedSpace M] (oN : ManifoldOrientation (𝓡 3) N)
    (oM : ManifoldOrientation (𝓡 3) M)
    (hM : Chartwise.SpheresBoundBalls (univ : Set M)) (hQ : IsFilling ι γ P Q)
    (hc : IsOneCap ι P Q c f) (hm : IsMatched ι P Q c f C) (hf : IsConnected P.filled)
    (hI : Q.HasClassOutside) (hG : IsGermOnto Q.height Q.sign) (hQt : Q.IsTaut) :
    ∃ r₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 r₀, ∀ (α : M → ℂ) (φ₁ : N → ℂ) (u₁ : N → ℝ),
      IsBasePair ι P Q c f α φ₁ u₁ → Q.IsStraight α (C * δ) →
      ∀ (o : N → ℝ) (e : N × ℝ → N) (φ : N → ℂ) (u : N → ℝ) (k : ℕ), ∀ ρ ∈ Ioc 0 (2 * δ), 0 < k →
      P.IsSideChoice δ o → P.SidesAway o → IsCountSheet P δ o e φ → ContinuousOn u P.side →
      (∀ x ∈ P.side, φ x = φ₁ x * (Circle.exp (2 * π * u x) : ℂ)) →
      (∀ x ∈ P.edge, u x = k * bandClimb ρ (o x) (P.sign x)) →
      (∀ P', P.IsChild φ P' → Claim γ P') →
      eulerCharacteristic ↥(Q.sheet α) + k * eulerCharacteristic P.rPlus ≤
        eulerCharacteristic ↥(P.sheet φ) := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hN := isOrientableManifold_of_manifoldOrientation oN
  have hMo := isOrientableManifold_of_manifoldOrientation oM
  have hιc := (continuousOn_injOn_side hQ).1
  have hC := zero_lt_one.trans_le hm.one_le
  obtain ⟨r₁, hr₁, hcap⟩ := exists_capKeepingRim hN hM hQ hf hI
  have hK : IsClosed {y | y ∈ P.edge ∧ ι y ∈ Q.edge} :=
    ((hιc.mono Piece.edge_subset_side).preimage_isClosed_of_isClosed P.isCompact_edge.isClosed
      Q.isCompact_edge.isClosed)
  obtain ⟨r₂, U, hr₂, -, -, hKU, hU, -⟩ := P.exists_filledBand_off hK
    (disjoint_left.2 fun y hy hyf => notMem_edge_of_filled hQ hyf hy.2)
  refine ⟨min (min r₁ r₂) (1 / C), by have := hr₁.1; positivity, ?_⟩
  intro δ hδ α φ₁ u₁ h hs o e φ u k ρ hρ hk ho hoa hφ hu hφu hue hch
  have hδ0 := hδ.1
  have hCδ : C * δ ≤ 1 := by
    have := hδ.2.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC, mul_comm] at this
  have hρδ : ρ / 8 ≤ δ := by linarith [hρ.2]
  have hedge : P.edge ⊆ P.side := Piece.edge_subset_side
  -- the band about the filled suture
  have hBE (y) (hy : y ∈ P.filledBand δ) : y ∈ P.edge ∧ |P.sign y| ≤ δ := by
    obtain ⟨x, -, hy⟩ := hy
    exact connectedComponentIn_subset {z ∈ P.edge | |P.sign z| ≤ δ} x hy
  have hBQ (y) (hy : y ∈ P.filledBand δ) : ι y ∉ Q.edge := fun hyQ => by
    refine disjoint_left.1 hU (hKU ⟨(hBE y hy).1, hyQ⟩) ?_
    obtain ⟨x, hx, hy⟩ := hy
    have hr : δ ≤ r₂ := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hsub : {z ∈ P.edge | |P.sign z| ≤ δ} ⊆ {z ∈ P.edge | |P.sign z| ≤ r₂} :=
      fun z hz => ⟨hz.1, hz.2.trans hr⟩
    exact ⟨x, hx, connectedComponentIn_mono x hsub hy⟩
  have hfar (z) (t) (ht : t ∈ Ioo (-1 : ℝ) 1) (hB : c (z, t) ∉ P.filledBand δ) :
      δ < |P.sign (c (z, t))| :=
    not_le.1 fun h' => hB (hm.mem_filledBand hc hφ.isBanded.chart hCδ ⟨_, ⟨trivial, ht⟩, rfl⟩ h')
  have hcoreB (y) (hy : y ∈ coreEdge P c) : y ∉ P.filledBand δ := fun hB => by
    obtain ⟨z, t, ht, rfl⟩ := hm.filledBand_subset hc hδ0.le hCδ hB
    exact hy.2 ⟨_, ⟨trivial, ht⟩, rfl⟩
  -- the sides of the sutures of the filling
  obtain ⟨hQm, hQp⟩ := isGroupoidOnto_parts_of_isGermOnto Q hG
  have hcon (b) : IsConnected (Q.part b) := by
    cases b
    exacts [(hQm.isPathConnected (isPathConnected_side Q)).isConnected,
      (hQp.isPathConnected (isPathConnected_side Q)).isConnected]
  have hns : ¬ Q.HasFilledSphere := Piece.not_hasFilledSphere_of_isEmpty_sphere hMo hQ.filled
    (sphereFree_edge h.isSheet h.hasOneCurve fun b =>
      outerPart_zero (Q := Q) b ▸ (hcon b).isPreconnected)
  obtain ⟨o', ho', hoa', hoo⟩ := exists_isSideChoice_filling oN hQ hc hm hcon
    (δ := C * δ) ⟨by positivity, hCδ⟩ (by rwa [mul_div_cancel_left₀ _ hC.ne']) hoa
  -- the sheet on the edge
  have hφe (y) (hy : y ∈ P.edge) :
      φ y = φ₁ y * (Circle.exp (2 * π * (k * bandClimb ρ (o y) (P.sign y))) : ℂ) := by
    rw [hφu y (hedge hy), hue y hy]
  have hφ0 (y) (hy : y ∈ P.edge) (h1 : ρ / 8 ≤ |P.sign y|) : φ y = φ₁ y := by
    rw [hφe y hy, exp_bandClimb_eq_one hρ.1 _ h1, Circle.coe_one, mul_one]
  have hE (z) (t) (ht : t ∈ Ioo (-1 : ℝ) 1) : c (z, t) ∈ P.edge :=
    hc.mapsTo (mk_mem_prod trivial ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hann (z) (t) (ht : t ∈ Ioo (-1 : ℝ) 1) : φ₁ (c (z, t)) = -1 := by
    rw [h.eqOn_edge (hE z t ht), edgeMap_annulus ht]
  obtain ⟨x₀, hx₀⟩ := hf.nonempty
  have hoB (y) (hy : y ∈ P.filledBand δ) : o y = o x₀ := by
    obtain ⟨x, hx, hy⟩ := hy
    have hint (z) (hz : z ∈ {z ∈ P.edge | |P.sign z| ≤ δ}) : ∃ n : ℤ, o z = n :=
      (ho.eq_zero_or_one hz.1 hz.2).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
    have hxB (x) (hx : x ∈ P.filled) : x ∈ {z ∈ P.edge | |P.sign z| ≤ δ} :=
      ⟨(P.filled_subset hx).1, by rw [(P.filled_subset hx).2, abs_zero]; exact hδ0.le⟩
    exact (eq_of_isPreconnected_of_int isPreconnected_connectedComponentIn
      ho.contMDiff.continuous.continuousOn (fun z hz => hint z (connectedComponentIn_subset _ _ hz))
      hy (mem_connectedComponentIn (hxB x hx))).trans
        (eq_of_isPreconnected_of_int hf.isPreconnected ho.contMDiff.continuous.continuousOn
          (fun z hz => hint z (hxB z hz)) hx hx₀)
  set θ : ℝ → ℝ := fun t => π + 2 * π * (k * bandClimb ρ (o x₀) t)
  have hexpπ : (Circle.exp π : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  have hθB (y) (hy : y ∈ P.filledBand δ) : φ y = Circle.exp (θ (P.sign y)) := by
    obtain ⟨z, t, ht, rfl⟩ := hm.filledBand_subset hc hδ0.le hCδ hy
    rw [hφe _ (hE z t ht), hann z t ht, hoB _ hy, Circle.exp_add, Circle.coe_mul, hexpπ]
  have hθc : Continuous θ := continuous_const.add (continuous_const.mul (continuous_const.mul
    ((contDiff_bandClimb ρ).continuous.comp (continuous_const.prodMk continuous_id))))
  have hθm : Monotone θ := fun s t hst => by
    have := monotone_bandClimb hρ.1 (ho.mem_Icc x₀) hst
    have := Real.pi_pos
    simp only [θ]
    gcongr
  -- near the annulus the sheet is minus one off the band
  have hclA : IsClosed (c '' (univ ×ˢ Icc (-1) 1)) :=
    ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn (hc.continuousOn.mono
      (prod_mono_right (Icc_subset_Icc (by norm_num) (by norm_num))))).isClosed
  set O : Set N := interior {y | y ∈ P.edge → y ∉ P.filledBand δ → φ y = -1}
  have hAO : closure {y ∈ P.edge | ι y ∉ Q.edge} ⊆ O := by
    refine (closure_minimal (fun y hy => ?_) hclA).trans ?_
    · rcases mem_coreEdge_or (c := c) hy.1 with h' | ⟨z, t, ht, rfl⟩
      · exact absurd (hc.core y h').1 hy.2
      · exact ⟨_, ⟨trivial, Ioo_subset_Icc_self ht⟩, rfl⟩
    refine fun y hy => mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [h.eventually_annulus hQ hc hm hφ.isBanded.chart hCδ hy] with x hx hxE hxB
    rw [hφ0 x hxE (hρδ.trans ((hx hxE).2 hxB)), (hx hxE).1]
  obtain ⟨ε, -, hε⟩ := hφ.isSheet.exists_isAdmissibleWidth one_pos
  obtain ⟨ψ, D, hψ, hD, hψφ, hD0, hψ1, hψχ⟩ := hcap δ ⟨hδ0, hδ.2.trans ((min_le_left _ _).trans
    (min_le_left _ _))⟩ φ θ k ε hk hφ.isSheet hφ.meetsEdge hφ.isNormal hε
    (fun P' hP' => hch P' ⟨ε, hP'⟩) (hθm.monotoneOn _) hθc.continuousOn
    (by simp only [θ]; rw [bandClimb_eq_zero hρ.1 _ (by linarith)]; ring)
    (by simp only [θ]; rw [bandClimb_eq_one hρ.1 _ hρδ]; ring) hθB
    (fun y hy => hφ.isBanded.mem_filledBand_of_isParallelToFilled hN hφ.isSheet ho hoa hy)
    O isOpen_interior hAO (fun y hy => interior_subset hy)
  -- copies of `R₊` on the vertical sheet
  have hclimb (y) (hy : y ∈ coreEdge P c) := hm.bandClimb_eq hQ hc hCδ hρ.1 hρδ hoo hy
  obtain ⟨T, t, hT, hTf, hTt, ht, hTα, htE, hTχ⟩ := exists_verticalCopies oM hQt hG
    (ρ := C * ρ) h.isSheet hs h.sphereFree h.hasOneCurve h.turning ho' hoa' hns
    (mul_pos hC hρ.1) (by
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left (by linarith [hρ.2]) hC) k
  have hTψ : EqOn T ψ Q.edge := fun x hx => by
    rw [hTα x (Piece.edge_subset_side hx), htE x hx]
    rcases hc.cover x hx with ⟨y, hy, rfl⟩ | ⟨b, w, hwb, rfl⟩
    · rw [hclimb y hy, hψφ y (hedge hy.1), hD0 y hy.1 (hcoreB y hy), hφe y hy.1,
        h.eqOn_edge hy.1, edgeMap_of_mem hy]
      simp
    · have hwb' := ball_subset_closedBall hwb
      have h1 : C * ρ / 8 ≤ |Q.sign (f b w)| := by
        have : C * ρ / 8 ≤ C * δ := by rw [mul_div_assoc]; gcongr
        exact this.trans (hCδ.trans (hm.one_lt b w hwb').le)
      rw [exp_bandClimb_eq_one (mul_pos hC hρ.1) _ h1, Circle.coe_one, mul_one,
        (h.cap b w hwb').self_of_nhds]
      by_cases hwP : f b w ∈ ι '' P.side
      · obtain ⟨y, hy, hyw⟩ := hwP
        have hyE : y ∈ P.edge := by
          refine (eq_of_le_of_not_lt hy fun h' => ?_).symm
          exact (hQ.height_pos_image h').ne' (hyw ▸ hx)
        have hyB : y ∉ P.filledBand δ := fun h' => hBQ y h' (hyw ▸ hx)
        rcases mem_coreEdge_or (c := c) hyE with h' | ⟨z, t, ht, rfl⟩
        · exact absurd ⟨w, hwb, hyw.symm⟩ ((hc.core y h').2 b)
        · rw [← hyw, hψφ _ hy, hD0 _ hyE hyB, hφ0 _ hyE (hρδ.trans (hfar z t ht hyB).le),
            hann z t ht]
          simp
      · exact (hψ1 _ hx hwP).symm
  obtain ⟨v, hv, hv0, hTv⟩ := exists_shift_of_eqOn_edge hQ hc hG hT hψ.isSheet hTψ
    (w := fun y => t (ι y) - u₁ y - u y - D y / (2 * π))
    ((((ht.comp hιc fun y hy => hQ.subset (mem_image_of_mem ι hy)).sub h.continuousOn).sub
      hu).sub (hD.div_const _)) (fun y hy => by
      rw [htE _ (hc.core y hy).1, hclimb y hy, h.eq_zero y hy, hue y hy.1,
        hD0 y hy.1 (hcoreB y hy)]
      ring) fun y hy => by
      rw [hTα _ (hQ.subset (mem_image_of_mem ι hy)), hψφ y hy, hφu y hy, h.apply_eq y hy]
      simp only [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
      congr 3
      have := Real.pi_pos
      field_simp
      ring
  have hle := eulerCharacteristic_sheet_le_of_isTautCut oM hψ (by
    rwa [show Q.rim ψ = Q.rim T from Set.ext fun x => and_congr_right fun hx => by
      rw [hTψ hx]]) hT hTf hv hv0 hTv
  have h1 : eulerCharacteristic P.rPlus + 1 = eulerCharacteristic Q.rPlus :=
    eulerCharacteristic_part_add_one oN hQ hc true
  rw [hTχ, hψχ, ← h1] at hle
  linarith

end FurtherTheorems.ZeroSurgery
