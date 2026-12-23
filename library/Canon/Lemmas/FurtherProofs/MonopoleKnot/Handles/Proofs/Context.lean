/-
The first step of the induction over a hierarchy in a closure of a knot with handles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Fibres
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Handles.Proofs.Sheet
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.DualCurves
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MirrorContext

/-!
# The first context on a closure with handles

On the closure of a knot with handles the squeezed angle, pulled back after a twist, has a fibre
that is made of the capped Seifert surface and the torus with handles.  Together with the coordinate
next to the sheet and the map dual to the surface of the closure it is a context with which the
induction over a hierarchy starts.

## Main results

* `MonopoleKnot.IsCollapse.exists_isContext`: the context and the genus of the fibre.
* `MonopoleKnot.IsCollapse.hasCopiesOf`: its side is a copy of the first piece.
-/

noncomputable section

open Set Function Topology Filter
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis.KnotClosure
open Manifold (FlatTorus)
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot PropertyP

attribute [local instance] finrank_real_complex_fact'

/-- A connected regular fibre of genus at least two has three dual pairs of curves. -/
theorem hasDualCurves_of_isOfType {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {E : N → ℂ}
    (hE : IsCircleMap E) (hr : ∀ x, E x = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) E x ≠ 0) {g : ℕ}
    (hg : Surface.IsOfType {x | E x = 1} g 0 0) (h2 : 2 ≤ g) : HasDualCurves {x | E x = 1} 3 := by
  have := hg.connectedSpace
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, -⟩ :=
    exists_isCollar hE.contMDiff hE.norm_eq_one hr (isConnected_iff_connectedSpace.2 this)
  obtain ⟨e⟩ := hJ.nonempty_homeomorph
  exact (hasDualCurves_of_two_le (hg.of_homeomorph e.symm) h2).of_homeomorph
    ((Homeomorph.Set.univ S).trans e)

variable {K : Canon.Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {L : _root_.Knot.Link (𝓡 3) SphereThree 1}
  {T : _root_.Knot.Tube L} {S W Z : Type} [TopologicalSpace S] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] [IsManifold (𝓡 3) ∞ W] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {N : Set (Circle × Circle)} {J : Circle × Circle → S} {Q : S × Circle → W} {Ψ : Closed T ⊕ W ≃ Z}
  {x : S → Circle} {C : Z → Closed T} {A : Z → ℂ} {oY : Manifold.Orientation (𝓡 3) (Closed T)}
  {oW : Manifold.Orientation (𝓡 3) W} {oZ : Manifold.Orientation (𝓡 3) Z}
  {v₁ v₂ : FlatTorus 2 × ℝ → Z} {ε ρ : ℝ} {h : Closed T → ℝ} {G : Closed T → ℂ}
  {R : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ Closed T}

/-- The side of the squeezed angle is a copy of the same piece. -/
theorem IsCollapse.hasCopiesOf (c : IsCollapse T φ N J Q Ψ x C A) (hQ : Surjective Q)
    (X : IsCrossGluing oY oW oZ (middleCollar T) (handleCollar J Q) v₁ v₂ Ψ)
    (H : IsSqueezedAngle T E φ ε ρ h G)
    (hR₂ : ∀ q : piece, (torusCoord 1 q.1 : ℂ).re ≤ 0 → R ((gluing T).inr q) ∉ range (gluing T).inl)
    {P : Piece SphereThree} (hP : IsMappedCopy P (exteriorInterior T) (gluing T).inl 1 h G) :
    HasCopiesOf {⟨SphereThree, P⟩} (h ∘ R ∘ C) (G ∘ R ∘ C) := by
  have hj (w : Closed T) : R (C (Ψ (.inl (R.symm w)))) = w := by
    rw [(c.apply_inl _).1, R.apply_symm_apply]
  refine fun z hz => ⟨⟨_, P⟩, rfl, _, fun w => Ψ (.inl (R.symm ((gluing T).inl w))), 1,
    ⟨hP.side_subset, fun w => ?_, fun w w' e => hP.injective (R.symm.injective (Sum.inl_injective
      (Ψ.injective e))), hP.sq_eq_one, fun w => ?_, fun w hw => ?_⟩, ?_⟩
  · refine ((hP.isLocalDiffeomorph w).comp _ _ (R.symm.isLocalDiffeomorph _)).comp _ _
      (X.isLocalDiffeomorphAt_inl _ ?_)
    rintro ⟨p, hp⟩
    exact hR₂ ⟨_, torusBand_mem_piece (p, 0)⟩ ((inr_mem_image_middleCollar (T := T) _).1 ⟨(p, 0),
      ⟨mem_univ _, neg_neg_of_pos thickness_pos, thickness_pos⟩, rfl⟩).le
        ⟨w, ((congrArg R hp).trans (R.apply_symm_apply _)).symm⟩
  · rw [comp_apply, comp_apply, hj]
    exact hP.nonneg_iff w
  · rw [comp_apply, comp_apply, hj]
    exact hP.sign_iff w hw
  · have h1 : R (C z) ∈ range (gluing T).inl := by
      by_contra h1
      exact (H.neg_of_notMem h1).not_ge hz
    obtain ⟨y | y, rfl⟩ := Ψ.surjective z
    · obtain ⟨w, hw⟩ := h1
      exact ⟨w, by simp only [hw, (c.apply_inl y).1, R.symm_apply_apply]⟩
    · obtain ⟨⟨y, b⟩, rfl⟩ := hQ y
      obtain ⟨q, hq, -, hq', -⟩ := c.apply_inr y b
      exact absurd h1 (hq ▸ hR₂ q hq')

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {n : ℕ}

/-- **The first context** on a closure with handles.  The fibre of the squeezed angle is made of
that of the angle and of the torus with handles. -/
theorem IsCollapse.exists_isContext [T2Space W] [T2Space Z] [CompactSpace Z]
    (c : IsCollapse T φ N J Q Ψ x C A) (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (H : IsSqueezedAngle T E φ ε ρ h G)
    (hR : ∀ p, closedAngle T φ (R p) = -(closedAngle T φ p * surfaceDual T p))
    (hR₁ : ∀ p, surfaceDual T (R p) = surfaceDual T p)
    (hR₂ : ∀ q : piece, (torusCoord 1 q.1 : ℂ).re ≤ 0 → R ((gluing T).inr q) ∉ range (gluing T).inl)
    (hJ : IsHandledTorus n N J) (hQ : Bijective Q) (hQ' : Continuous Q)
    (X : IsCrossGluing oY oW oZ (middleCollar T) (handleCollar J Q) v₁ v₂ Ψ) {g : ℕ}
    (hg : Surface.IsOfType {p | closedAngle T φ p = 1} g 0 0) (h2 : 2 ≤ g + n) :
    ∃ m, IsContext (h ∘ R ∘ C) A (narrowDual T m ∘ C) (G ∘ R ∘ C) ∧
      Surface.IsOfType {z | (G ∘ R ∘ C) z = 1} (g + n) 0 0 := by
  have hG (p) : G p = 1 ↔ closedAngle T φ p = 1 :=
    ⟨H.angle_eq_one p, fun hp => (H.eventually_eq p hp).self_of_nhds.trans hp⟩
  have hpiece (ζ : Circle) (q : piece) (hq : (torusCoord 1 q.1 : ℂ).re ≤ 0) :
      closedAngle T φ (R ((gluing T).inr q)) = ζ ↔ torusCoord 0 q.1 * torusCoord 2 q.1 = ζ := by
    rw [hR, closedAngle_inr T hX hT, surfaceDual_inr_of_re_nonpos T hq, mul_neg, neg_neg,
      ← Circle.coe_mul]
    exact Circle.coe_inj
  have ht := c.turnsOutside hX hT H hR hR₂
  have hE : IsCircleMap (G ∘ R ∘ C) := ⟨ht.contMDiff, ht.norm_eq_one⟩
  have hd (z) (hz : (G ∘ R ∘ C) z = 1) : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (G ∘ R ∘ C) z ≠ 0 := fun h1 => by
    have h3 : (h ∘ R ∘ C) z < 0 := not_le.1 fun h3 => by
      have := ht.re_neg z h3
      rw [hz, Complex.one_re] at this
      exact this.not_gt one_pos
    obtain ⟨v, hv, -⟩ := ht.exists_turn z h3.le
    have h4 : complexRate (fun _ => v) (G ∘ R ∘ C) z = 0 := by
      rw [complexRate, h1]
      rfl
    rw [turnRate_eq_im (hE.contMDiff.mdifferentiableAt (by simp)), h4, mul_zero, Complex.zero_im]
      at hv
    exact hv.false
  have hB : {z | (G ∘ R ∘ C) z = 1} = C ⁻¹' {p | closedAngle T φ (R p) = 1} := ext fun z => hG _
  have hconn : IsConnected {z | (G ∘ R ∘ C) z = 1} := by
    refine ⟨⟨Ψ (.inr (Q (J (1, Circle.exp (Real.pi / 2)), 1))), (hG _).2 ?_⟩, hB ▸
      c.isPreconnected_preimage hJ hQ hQ' X (ζ := 1) (R.toHomeomorph.isPreconnected_preimage.2
        (isConnected_fibre T hX hT).isPreconnected) fun q hq => ?_⟩
    · exact (c.apply_sheet hX hT hR _ _).1.trans (by rw [mul_one, Circle.coe_one])
    · simpa using hpiece 1 q hq
  have hgenus : Surface.IsOfType {z | (G ∘ R ∘ C) z = 1} (g + n) 0 0 := by
    obtain ⟨b, hb⟩ := exists_isOfType_fibre oZ hE hd hconn
    refine c.genus_preimage hJ hQ hQ' X (B := {p | closedAngle T φ (R p) = 1}) (fun p => ?_)
      (fun q hq => by simpa using hpiece 1 q hq) (hg.of_homeomorph ?_) (hB ▸ hb) ▸ hb
    · rw [mem_ofPred_eq, hR, surfaceDual_middleCollar, mul_neg, neg_neg, middleCollar,
        closedAngle_inr T hX hT, torusCoord_zero, ← Circle.coe_mul, Circle.coe_eq_one]
      rfl
    · exact (R.toHomeomorph.sets rfl).symm
  have hin (p) (hp : 0 ≤ h p) : p ∈ range (gluing T).inl := by
    by_contra h1
    exact (H.neg_of_notMem h1).not_ge hp
  obtain ⟨m, hm⟩ := exists_eventually_narrowDual_eq_one T H.turnsOutside.isCompactSide.isCompact
    fun p hp h1 => by
      obtain ⟨y, hy, rfl⟩ := (surfaceDual_eq_one_iff T p).1 h1
      refine inr_notMem_range_inl T (fun h1 => ?_) (hin _ hp)
      have h2 := h1.2
      rw [show torusCoord 2 y.1 = Circle.exp Real.pi from hy, Circle.coe_exp,
        Complex.exp_pi_mul_I] at h2
      norm_num [Complex.mem_slitPlane_iff] at h2
  have hA (z) (hz : 0 ≤ (h ∘ R ∘ C) z) : ∀ᶠ y in 𝓝 z, A y = 1 := by
    obtain ⟨-, h1⟩ | ⟨h1, -⟩ := c.local_or z
    · exact h1
    · obtain ⟨q, hq, hq'⟩ := h1.self_of_nhds
      exact absurd (hin _ hz) (by rw [comp_apply, hq]; exact hR₂ q hq')
  have him {f : Z → ℂ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (z) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) z :=
    (Complex.imCLM.contDiff.contMDiff.comp hf).mdifferentiableAt (by simp)
  have hb : IsCircleMap (narrowDual T m ∘ C) :=
    ⟨(contMDiff_narrowDual T m).comp c.contMDiff, fun _ => norm_narrowDual T m _⟩
  obtain ⟨η, hη⟩ : ∃ η : Circle, (η : ℂ) = -1 := ⟨Circle.exp Real.pi, by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]⟩
  have hodd : IsOddFibre A (narrowDual T m ∘ C) (G ∘ R ∘ C) := by
    refine ⟨c.isCircleMap.contMDiff, hb.contMDiff, hE.contMDiff, c.isCircleMap.norm_eq_one,
      hb.norm_eq_one, hE.norm_eq_one, hd, hconn, hasDualCurves_of_isOfType hE hd hgenus h2,
      fun z h3 h4 h5 => ?_, ?_⟩
    · refine (surjective_mfderiv_three_iff (him c.isCircleMap.contMDiff z) (him hb.contMDiff z)
        (him hE.contMDiff z)).2 fun r s t => ?_
      obtain ⟨v, h6, h7, h8⟩ := c.exists_rates hX hT H hR hR₂ m h4 r s t
      exact ⟨v, h6, h7 h5, (rateAlong_im_eq (e := 1) (by norm_num) (by rw [h3]; norm_num)
        fun _ => v).trans (by rw [h8, one_mul])⟩
    · have h3 : {z | (G ∘ R ∘ C) z = 1 ∧ A z = -1 ∧ (narrowDual T m ∘ C) z = -1} =
          {Ψ (.inr (Q (J (η, Circle.exp (Real.pi / 2)), η)))} := by
        have h4 : η * η = 1 := Circle.ext (by simp [hη])
        ext z
        constructor
        · rintro ⟨k1, k2, k3⟩
          obtain ⟨w, b, rfl⟩ := (c.sheet_iff z).1 k2
          have k4 := (c.apply_sheet hX hT hR w b).1.symm.trans ((hG _).1 k1)
          have k5 := (c.apply_sheet hX hT hR w b).2.symm.trans
            ((narrowDual_eq_neg_one_iff T m _).1 k3)
          obtain rfl : b = η := Circle.ext (by rw [hη, ← k5, neg_neg])
          rw [mul_right_cancel ((Circle.coe_eq_one.1 k4).trans h4.symm)]
          rfl
        · rintro rfl
          exact ⟨(hG _).2 ((c.apply_sheet hX hT hR _ _).1.trans (by rw [h4, Circle.coe_one])),
            (c.sheet_iff _).2 ⟨_, _, rfl⟩, (narrowDual_eq_neg_one_iff T m _).2
              ((c.apply_sheet hX hT hR _ _).2.trans (by rw [hη, neg_neg]))⟩
      rw [h3, ncard_singleton]
      exact odd_one
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Circle, (ζ : ℂ) = ofHalfAngle ρ :=
    ⟨⟨_, mem_sphere_zero_iff_norm.2 (norm_ofHalfAngle ρ)⟩, rfl⟩
  have hlevel : {z | closedAngle T φ (R (C z)) = ζ ∧ A z = -1} =
      {z | (G ∘ R ∘ C) z = -1 ∧ A z = -1} :=
    ext fun z => and_congr_left' ((H.eq_neg_one_iff _).trans (by rw [hζ]; rfl)).symm
  obtain ⟨β, h3, h4, h5, h6⟩ := c.exists_sheetCurve hX hT hR hJ hQ.injective hQ' X m ζ
  rw [hlevel] at h3 h5
  refine ⟨m, { ht, hodd with
    isPreconnected_level := c.isPreconnected_preimage hJ hQ hQ' X (ζ := ζ)
      (B := {p | h (R p) < 0 ∧ G (R p) = -1})
      (R.toHomeomorph.isPreconnected_preimage.2 (H.isPreconnected_level hX hT)) fun q hq =>
        (and_iff_right (H.neg_of_notMem (hR₂ q hq))).trans
          ((H.eq_neg_one_iff _).trans (hζ ▸ hpiece ζ q hq))
    eventually_eq_one := fun z hz => (hA z hz).and ?_
    surjective_turn := fun z hz hz' u => ?_
    exists_dual := ⟨A, β, c.isCircleMap.contMDiff, c.isCircleMap.norm_eq_one, hA,
      fun z hz hz' => ?_, h3, h4, h5, h6⟩ }, hgenus⟩
  · filter_upwards [(R.continuous.comp c.contMDiff.continuous).continuousAt.eventually (hm _ hz)]
      with y hy
    rwa [comp_apply, narrowDual, hR₁] at hy
  · obtain ⟨v, h6, h7, h8⟩ := c.exists_rates hX hT H hR hR₂ m hz u.1 u.2.1 u.2.2
    exact ⟨v, Prod.ext h6 (Prod.ext (h7 hz') h8)⟩
  · refine (surjective_mfderiv_pair_iff (him hE.contMDiff z) (him c.isCircleMap.contMDiff z)).2
      fun s t => ?_
    obtain ⟨v, h6, -, h8⟩ := c.exists_rates hX hT H hR hR₂ m hz' t 0 (-s)
    refine ⟨v, (rateAlong_im_eq (e := -1) (by norm_num) (by rw [hz]; norm_num) fun _ => v).trans ?_,
      h6⟩
    rw [h8]
    ring

end FurtherProofs.MonopoleKnot
