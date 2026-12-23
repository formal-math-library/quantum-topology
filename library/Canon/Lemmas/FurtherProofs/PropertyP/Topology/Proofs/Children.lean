/-
The components of a side that is cut along a sheet are copies of children.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.BallFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CutFactors
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CutMotion
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.NormalForm
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SheetCopy

/-!
# Copies of children

When a side with copies of pieces is cut along narrowed sheets of the pieces, its new components are
copies of children of the pieces.  Components that miss the sheet stay copies of the same piece.

## Main results

* `FurtherProofs.PropertyP.IsMappedCopy.exists_isModel`: the height and the map of a side, read on
  the piece.
* `FurtherProofs.PropertyP.IsSheetCopy.exists_children`
* `FurtherProofs.PropertyP.IsMappedCopy.exists_uncut`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured FloerLinks.Detection
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

/-- Narrowing commutes with the conjugation. -/
theorem narrow_conj {c : ℝ} {z : ℂ} : narrow c (conj z) = conj (narrow c z) := by
  have h : narrowAngle c (conj z) = -narrowAngle c z := by
    rw [narrowAngle, narrowAngle, conj_im, conj_re, neg_sq, neg_neg, ← map_neg]
    by_cases h : arg (-z) = Real.pi
    · obtain ⟨h1, h2⟩ := arg_eq_pi_iff.1 h
      rw [neg_im, neg_eq_zero] at h2
      rw [neg_re] at h1
      rw [Real.smoothTransition.zero_of_nonpos (by rw [h2]; linarith)]
      simp
    · rw [arg_conj, if_neg h]
      ring
  rw [narrow, narrow, h, map_mul, ← exp_conj, map_mul, conj_I, conj_ofReal]
  push_cast
  ring_nf

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ} {E Φ Ψ : N → ℂ} {P : Piece M} {φ : M → ℂ}
  {W : TopologicalSpace.Opens M} {j : W → N} {a : ℝ}

/-- A smooth function on an open set agrees near a compact set with one on the manifold. -/
private theorem exists_eventuallyEq {K : Set W} (hK : IsCompact K) {f : W → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : ∃ g : M → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ x ∈ K, ∀ᶠ y : W in 𝓝 x, g y = f y := by
  have hext : ∀ x : W, extend Subtype.val f 0 (x : M) = f x :=
    Subtype.val_injective.extend_apply f 0
  have : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  obtain ⟨g, hg, hgf, -⟩ := exists_contMDiff_eqOn (I := 𝓡 3)
    (hL.image continuous_subtype_val).isClosed univ_mem (f := extend Subtype.val f 0)
    fun x hx => ⟨W, W.isOpen.mem_nhds (by obtain ⟨z, -, rfl⟩ := hx; exact z.2), _,
      fun y hy => (contMDiffAt_subtype_iff (x := ⟨y, hy⟩).1
        ((hf _).congr_of_eventuallyEq (.of_forall hext))).contMDiffWithinAt, fun _ _ => rfl⟩
  refine ⟨g, hg, fun x hx => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 (hKL hx)] with y hy
  exact (hgf (mem_image_of_mem _ hy)).trans (hext y)

/-- **The side read on the piece.** The height of a side and the sign of the map extend from a copy
to a height and a sign of the piece. -/
theorem IsMappedCopy.exists_isModel (Hj : IsMappedCopy P W j a h E) (H : TurnsOutside h E) :
    ∃ h' s : M → ℝ, IsModel P h' s ∧ ∀ x : W, (x : M) ∈ P.side →
      h' x = h (j x) ∧ s x = -a * (E (j x)).im := by
  have hh := H.isCompactSide.contMDiff
  have hjs := Hj.isLocalDiffeomorph.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (E y).im :=
    imCLM.contDiff.contMDiff.comp H.contMDiff
  have hai : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => -a * (E y).im := contMDiff_const.mul him
  have ⟨x₀, hx₀⟩ := P.isConnected.nonempty
  have : Nonempty W := ⟨⟨x₀, Hj.side_subset hx₀⟩⟩
  have ha : a ≠ 0 := fun h0 => by simpa [h0] using Hj.sq_eq_one
  obtain ⟨g, hg, hgj⟩ := exists_eventuallyEq Hj.isCompact (hh.comp hjs)
  obtain ⟨s, hs, hsj⟩ := exists_eventuallyEq Hj.isCompact (hai.comp hjs)
  -- the height of the side near the piece, and that of the piece elsewhere
  set O : Set M := Subtype.val '' {x : W | ∀ᶠ y : W in 𝓝 x, g y = h (j y)}
  have hO : IsOpen O := W.isOpen.isOpenMap_subtype_val _ isOpen_setOfPred_eventually_nhds
  have hPO : P.side ⊆ O := fun x hx => ⟨⟨x, Hj.side_subset hx⟩, hgj ⟨x, Hj.side_subset hx⟩ hx, rfl⟩
  have hPc : IsClosed P.side := P.isCompactSide.isCompact.isClosed
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hO.isClosed_compl hPc (disjoint_left.2 fun x hx hx' => hx (hPO hx'))
  set h' : M → ℝ := fun x => χ x * g x + (1 - χ x) * P.height x
  have hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' :=
    (χ.contMDiff.mul hg).add ((contMDiff_const.sub χ.contMDiff).mul P.isCompactSide.contMDiff)
  have hnear : ∀ x ∈ P.side, h' =ᶠ[𝓝 x] g := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hx] with y hy
    simp [h', hy]
  have hval : ∀ x : W, (x : M) ∈ P.side → h' x = h (j x) := fun x hx =>
    (hnear x hx).self_of_nhds.trans (hgj x hx).self_of_nhds
  have hnonneg : ∀ x, 0 ≤ h' x ↔ 0 ≤ P.height x := fun x => by
    by_cases hx : x ∈ P.side
    · refine iff_of_true ?_ hx
      rw [hval ⟨x, Hj.side_subset hx⟩ hx]
      exact (Hj.nonneg_iff _).2 hx
    · refine iff_of_false (not_le.2 ?_) hx
      have h1 : P.height x < 0 := not_le.1 hx
      by_cases hxO : x ∈ O
      · obtain ⟨z, hz, rfl⟩ := hxO
        have h2 : g z < 0 := by
          rw [hz.self_of_nhds]
          exact not_le.1 fun h3 => hx ((Hj.nonneg_iff z).1 h3)
        rcases (hχ z).1.eq_or_lt with h3 | h3
        · simpa [h', ← h3] using h1
        · have h4 := mul_neg_of_pos_of_neg h3 h2
          have h5 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hχ z).2) h1.le
          show χ z * g z + (1 - χ z) * P.height z < 0
          linarith
      · simpa [h', (eventually_nhdsSet_iff_forall.1 hχ0 x hxO).self_of_nhds] using h1
  -- vectors at the points of the piece
  have hvec : ∀ x : W, (x : M) ∈ P.side → ∀ v : EuclideanSpace ℝ (Fin 3),
      ∃ w : EuclideanSpace ℝ (Fin 3),
        rateAlong (fun _ => w) h' x = rateAlong (fun _ => v) h (j x) ∧
        rateAlong (fun _ => w) s x = rateAlong (fun _ => v) (fun y => -a * (E y).im) (j x) :=
    fun x hx v => by
      obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (𝓡 3) j x u = v :=
        (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (Hj.isLocalDiffeomorph x)
          (by simp)).surjective v
      have hrate : ∀ {f : M → ℝ} {f₀ : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
          ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀ → (fun y : W => f y) =ᶠ[𝓝 x] (fun y => f₀ (j y)) →
          rateAlong (fun _ => mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → M) x u) f x =
            rateAlong (fun _ => v) f₀ (j x) := fun {f f₀} hf hf₀ he => by
        rw [rateAlong_of_mfderiv_eq (hf₀.mdifferentiableAt (by simp))
          ((hjs x).mdifferentiableAt (by simp)) hu, rateAlong_of_mfderiv_eq
            (j := (Subtype.val : W → M)) (hf.mdifferentiableAt (by simp))
            ((contMDiff_subtype_val (n := ∞) x).mdifferentiableAt (by simp)) rfl, rateAlong,
          he.mfderiv_eq]
        rfl
      have h1 : (fun y : W => h' y) =ᶠ[𝓝 x] fun y => g y :=
        continuous_subtype_val.continuousAt.eventually (hnear x hx)
      exact ⟨_, hrate hh' hh (h1.trans (hgj x hx)), hrate hs hai (hsj x hx)⟩
  have hmem : ∀ x, h' x = 0 → ∃ hx : x ∈ W, x ∈ P.side ∧ h (j ⟨x, hx⟩) = 0 := fun x hx => by
    have h1 : x ∈ P.side := (hnonneg x).1 hx.ge
    exact ⟨Hj.side_subset h1, h1, (hval ⟨x, Hj.side_subset h1⟩ h1).symm.trans hx⟩
  refine ⟨h', s, ⟨⟨hh', fun x hx h0 => ?_, ?_⟩, hs, hnonneg, fun x hx => ?_, fun x hx hsx => ?_⟩,
    fun x hx => ⟨hval x hx, (hsj x hx).self_of_nhds⟩⟩
  · obtain ⟨hxW, hxP, hj0⟩ := hmem x hx
    refine H.isCompactSide.regular _ hj0 (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, hw, -⟩ := hvec ⟨x, hxW⟩ hxP v
    exact hw.symm.trans (DFunLike.congr_fun h0 w)
  · simp only [hnonneg]
    exact P.isCompactSide.isCompact
  · have hxP : x ∈ P.side := hx.ge
    obtain ⟨h1, h2⟩ := Hj.sign_iff ⟨x, Hj.side_subset hxP⟩ hx
    have h3 : s x = -a * (E (j ⟨x, Hj.side_subset hxP⟩)).im :=
      (hsj ⟨x, Hj.side_subset hxP⟩ hxP).self_of_nhds
    rw [h3, neg_mul, neg_pos, neg_eq_zero, mul_eq_zero_iff_left ha]
    exact ⟨h1.symm, h2.symm⟩
  · obtain ⟨hxW, hxP, hj0⟩ := hmem x hx
    have h3 : s x = -a * (E (j ⟨x, hxW⟩)).im := (hsj ⟨x, hxW⟩ hxP).self_of_nhds
    have h4 := (surjective_mfderiv_pair_iff (hh.mdifferentiableAt (by simp))
      (him.mdifferentiableAt (by simp))).1 (H.surjective_mfderiv hj0
        ((mul_eq_zero_iff_left (neg_ne_zero.2 ha)).1 (h3.symm.trans hsx)))
    refine (surjective_mfderiv_pair_iff (hh'.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))).2 fun b c => ?_
    obtain ⟨v, hv1, hv2⟩ := h4 b (-a * c)
    obtain ⟨w, hw1, hw2⟩ := hvec ⟨x, hxW⟩ hxP v
    refine ⟨w, hw1.trans hv1, hw2.trans ?_⟩
    have h5 : rateAlong (fun _ => v) (fun y => -a * (E y).im) (j ⟨x, hxW⟩) =
        -a * mvfderiv (𝓡 3) (fun y => (E y).im) (j ⟨x, hxW⟩) v :=
      DFunLike.congr_fun (const_smul_mfderiv (him.mdifferentiableAt (by simp)) (-a)) v
    rw [h5, hv2]
    linear_combination c * Hj.sq_eq_one

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A sheet of the side on a copy, in terms of the sheet of the piece. -/
private theorem IsSheetCopy.narrow_eq {c : ℝ} (H : IsSheetCopy P φ W j a h E Ψ)
    (hΦ : ∀ x, 0 ≤ h x → Φ x = narrow c (Ψ x)) {x : W} (hx : (x : M) ∈ P.side) :
    (Φ (j x)).im = a * (narrow c (φ x)).im ∧
      normSq (Φ (j x) - 1) = normSq (narrow c (φ x) - 1) := by
  rw [hΦ _ ((H.nonneg_iff x).2 hx)]
  rcases sq_eq_one_iff.1 H.sq_eq_one with rfl | rfl
  · rw [Complex.ext (H.re_eq x hx) ((H.im_eq x hx).trans (one_mul _)), one_mul]
    exact ⟨rfl, rfl⟩
  · have h1 : Ψ (j x) = conj (φ x) :=
      Complex.ext (H.re_eq x hx) ((H.im_eq x hx).trans (neg_one_mul _))
    rw [h1, narrow_conj, conj_im, neg_one_mul]
    exact ⟨rfl, by simp [normSq_apply]⟩

/-- **Copies of children.** When a side is cut along a narrowed sheet of its pieces, for all small
widths its new components are copies of children of any admissible width. -/
theorem IsSheetCopy.exists_children {w c : ℝ} (H : IsSheetCopy P φ W j a h E Ψ)
    (T : TurnsOutside h E) (hφ : P.IsSheet φ) (hw : P.IsAdmissibleWidth φ w)
    (hΦ : ∀ x, 0 ≤ h x → Φ x = narrow c (Ψ x)) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁, ∀ G : N → ℂ,
      (∀ x, cutSide h Φ ε x = 0 → ∃ r > 0, (G x).im =
        r * (h x * (Φ x).im + normSq (Φ x - 1) * (E x).im)) →
      ∀ y ∈ range j, 0 ≤ cutSide h Φ ε y → ∃ P', P.IsChildOfWidth φ w P' ∧
        ∃ (W' : TopologicalSpace.Opens M) (j' : W' → N),
          IsMappedCopy P' W' j' a (cutSide h Φ ε) G ∧ y ∈ range j' := by
  obtain ⟨h', s, hM, hval⟩ := H.exists_isModel T
  obtain ⟨w₁, hw₁, hcut⟩ := exists_cutMotion (α := fun x => narrowAngle c (φ x))
    (contDiff_narrowAngle.contMDiff.comp hφ.contMDiff) (fun t ht => isSheet_exp_narrowAngle hφ ht)
    hw hM (ψ := fun x => narrow c (φ x)) rfl
  refine ⟨w₁, hw₁, fun ε hε G hG y hy hy0 => ?_⟩
  obtain ⟨e, he⟩ := hcut ε hε
  obtain ⟨x₀, rfl⟩ := hy
  set u : M → ℝ := fun x => normSq (narrow c (φ x) - 1) * h' x - ε
  have hneg : ∀ {r t : ℝ}, 0 ≤ r → t < 0 → r * t - ε < 0 := fun hr ht => by
    have h1 := mul_nonpos_of_nonneg_of_nonpos hr ht.le
    linarith [hε.1]
  have hu : ∀ x, 0 ≤ u x → x ∈ P.side := fun x hx =>
    (hM.nonneg_iff x).1 (not_lt.1 fun h1 => hx.not_gt (hneg (normSq_nonneg _) h1))
  have heq : ∀ x : W, (x : M) ∈ P.side → cutSide h Φ ε (j x) = u x := fun x hx => by
    rw [cutSide, (H.narrow_eq hΦ hx).2, ← (hval x hx).1]
  have hiff : ∀ x : W, 0 ≤ cutSide h Φ ε (j x) ↔ 0 ≤ u x := fun x => by
    by_cases hx : (x : M) ∈ P.side
    · rw [heq x hx]
    · have h1 : h (j x) < 0 := not_le.1 fun h1 => hx ((H.nonneg_iff x).1 h1)
      exact iff_of_false (hneg (normSq_nonneg _) h1).not_ge fun h2 => hx (hu x h2)
  have hue : ∀ x, 0 ≤ u (e x) ↔ 0 ≤ P.cutHeight φ w x := fun x => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, eq_comm (b := P.cutHeight φ w x)]
    exact or_congr (he x).1 (he x).2.1
  -- the child
  have hx₁ : 0 ≤ P.cutHeight φ w (e.symm x₀) := by
    rw [← hue, e.apply_symm_apply]
    exact (hiff x₀).1 hy0
  obtain ⟨P', hc, hside⟩ := hφ.exists_isChildOfWidth hw hx₁
  obtain ⟨U, hU, hPU, hUe⟩ := hc.2.2.1
  have hec : Continuous e := e.continuous
  let W' : TopologicalSpace.Opens M := ⟨U ∩ e ⁻¹' W, hU.inter (W.isOpen.preimage hec)⟩
  let ι : W' → W := fun x => ⟨e x, x.2.2⟩
  have hι : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι := fun x =>
    IsLocalDiffeomorphAt.of_comp_left ((hec.comp continuous_subtype_val).subtype_mk _).continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val W (ι x))
      ((Manifold.isLocalDiffeomorph_subtype_val W' x).comp (𝓡 3) M (e.isLocalDiffeomorph x))
  have hPW : ∀ x ∈ P'.side, x ∈ U ∩ e ⁻¹' W := fun x hx =>
    ⟨hPU hx, H.side_subset (hu _ ((hue x).2 (hc.cutHeight_nonneg hx)))⟩
  refine ⟨P', hc, W', j ∘ ι, ⟨hPW, fun x => (hι x).comp (𝓡 3) N (H.isLocalDiffeomorph (ι x)),
    H.injective.comp fun x y hxy => Subtype.ext (e.injective
      (congrArg (fun z : W => (z : M)) hxy)), H.sq_eq_one, fun x => ?_, fun x hx => ?_⟩,
    ⟨⟨e.symm x₀, hPW _ (hside ▸ mem_connectedComponentIn hx₁)⟩, congrArg j (Subtype.ext
      (e.apply_symm_apply _))⟩⟩
  · refine (hiff (ι x)).trans ((hue x).trans ?_)
    rw [← hUe x.2.1]
    rfl
  · have h0 : P.cutHeight φ w x = 0 := (hc.edge_eq.le hx).2
    have hxP : (ι x : M) ∈ P.side := hu _ ((hue x).2 h0.ge)
    obtain ⟨r, hr, hGr⟩ := hG (j (ι x)) ((heq _ hxP).trans ((he x).2.1.2 h0))
    obtain ⟨h1, h2⟩ := hc.2.2.2.1 x hx
    obtain ⟨h3, h4⟩ := (he x).2.2 h0
    obtain ⟨h5, h6⟩ := H.narrow_eq hΦ hxP
    obtain ⟨h7, h8⟩ := hval _ hxP
    have h9 : a * (G (j (ι x))).im = -(r * (normSq (narrow c (φ (e x)) - 1) * s (e x) -
        h' (e x) * (narrow c (φ (e x))).im)) := by
      rw [hGr, h5, h6, ← h7]
      have h10 : s (e x) = -a * (E (j (ι x))).im := h8
      rw [h10]
      linear_combination r * h' (e x) * (narrow c (φ (e x))).im * H.sq_eq_one
    have ha : a ≠ 0 := fun h0 => by simpa [h0] using H.sq_eq_one
    constructor
    · show 0 < P'.sign x ↔ a * (G (j (ι x))).im < 0
      rw [h9, neg_lt_zero, mul_pos_iff_of_pos_left hr]
      exact h1.trans h3.symm
    · show P'.sign x = 0 ↔ (G (j (ι x))).im = 0
      refine Iff.trans ?_ (mul_eq_zero_iff_left ha)
      rw [h9, neg_eq_zero, mul_eq_zero_iff_left hr.ne']
      exact h2.trans h4.symm

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- **Copies that are not cut.** Where the sheet map is `-1` on a copy, the component that is left
of it is a copy of the same piece. -/
theorem IsMappedCopy.exists_uncut [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (H : IsMappedCopy P W j a h E) (T : TurnsOutside h E)
    (hΦ : ∀ x : W, (x : M) ∈ P.side → Φ (j x) = -1) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioc 0 ε₁, ∀ G : N → ℂ,
      (∀ x, cutSide h Φ ε x = 0 → ∃ r > 0, (G x).im =
        r * (h x * (Φ x).im + normSq (Φ x - 1) * (E x).im)) →
      ∀ y ∈ range j, 0 ≤ cutSide h Φ ε y →
        ∃ (W' : TopologicalSpace.Opens M) (j' : W' → N),
          IsMappedCopy P W' j' a (cutSide h Φ ε) G ∧ y ∈ range j' := by
  have hh := T.isCompactSide.contMDiff.continuous
  obtain ⟨d₀, hd₀, hsub⟩ := T.exists_diffeomorph_sub
  refine ⟨4 * d₀, by positivity, fun ε hε G hG y hy hy0 => ?_⟩
  obtain ⟨-, e, heh, hes, hej⟩ := hsub (ε / 4) ⟨by linarith [hε.1], by linarith [hε.2]⟩
  have hΦj : ∀ z ∈ range j, 0 ≤ h z → Φ z = -1 := by
    rintro _ ⟨x, rfl⟩ hx
    exact hΦ x ((H.nonneg_iff x).1 hx)
  have h4 : normSq (-1 - 1) = 4 := by norm_num [normSq_apply]
  have hcut : ∀ z ∈ range j, (0 ≤ cutSide h Φ ε z ↔ 0 ≤ h z - ε / 4) ∧
      (h z - ε / 4 = 0 → cutSide h Φ ε z = 0) := fun z hz => by
    rcases lt_or_ge (h z) 0 with h1 | h1
    · have h2 := mul_nonpos_of_nonneg_of_nonpos (normSq_nonneg (Φ z - 1)) h1.le
      refine ⟨iff_of_false (fun h3 => ?_) fun h3 => ?_, fun h3 => ?_⟩
      · rw [cutSide] at h3
        linarith [hε.1]
      · linarith [hε.1]
      · linarith [hε.1]
    · rw [cutSide, hΦj z hz h1, h4]
      exact ⟨⟨fun h2 => by linarith, fun h2 => by linarith⟩, fun h2 => by linarith⟩
  -- the motion keeps the copy
  have hpath : ∀ x, 0 ≤ h x → (x ∈ range j ↔ e x ∈ range j) := fun x hx => by
    have h1 : range (hej x hx).somePath ⊆ range j ∨
        range (hej x hx).somePath ⊆ ({y | 0 ≤ h y} ∩ range j)ᶜ :=
      isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range (map_continuous _)) _ _
        H.isOpen_range H.isClosed.isOpen_compl
        (fun z _ => (em (z ∈ range j)).imp id fun h2 h3 => h2 h3.2)
        (eq_empty_of_forall_notMem fun z hz => by
          obtain ⟨⟨t, rfl⟩, h2, h3⟩ := hz
          exact h3 ⟨(hej x hx).somePath_mem t, h2⟩)
    have h2 : x ∈ range (hej x hx).somePath := ⟨0, (hej x hx).somePath.source⟩
    have h3 : e x ∈ range (hej x hx).somePath := ⟨1, (hej x hx).somePath.target⟩
    rcases h1 with h1 | h1
    · exact iff_of_true (h1 h2) (h1 h3)
    · exact iff_of_false (fun h4 => h1 h2 ⟨hx, h4⟩)
        fun h4 => h1 h3 ⟨(hej x hx).target_mem, h4⟩
  have H₁ := H.comp_diffeomorph (h₁ := fun x => h x - ε / 4) hh e heh hes
  obtain ⟨W', j', H', hr⟩ := H₁.exists_congr (hh.sub continuous_const) H.isOpen_range
    (h₁ := cutSide h Φ ε) (E₁ := G) (by
      rintro _ ⟨x, rfl⟩ hx
      exact (hpath _ ((heh _).1 hx)).1 (mem_range_self x)) (fun z hz => (hcut z hz).1)
    fun z hz hz0 => by
      obtain ⟨r, hr, h1⟩ := hG z ((hcut z hz).2 hz0)
      refine ⟨4 * r, by positivity, ?_⟩
      rw [h1, hΦj z hz (by linarith [hε.1]), h4]
      simp
      ring
  refine ⟨W', j', H', hr ▸ ⟨?_, hy⟩⟩
  have h5 : 0 ≤ h (e.symm y) := (heh _).1 (by
    rw [e.apply_symm_apply]
    exact (hcut y hy).1.1 hy0)
  obtain ⟨x, hx⟩ := (hpath _ h5).2 (by rwa [e.apply_symm_apply])
  exact ⟨x, by simp [hx]⟩

end FurtherProofs.PropertyP

end
