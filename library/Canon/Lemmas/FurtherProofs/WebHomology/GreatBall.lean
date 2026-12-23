/-
Balls with the Hopf link of two great circles.
-/
import Canon.Lemmas.Manifold.SphereInversion
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSum
import Canon.Lemmas.FurtherProofs.TightWeb.HopfTubes
import Canon.Lemmas.FurtherProofs.WebHomology.HopfSphere
import Canon.Lemmas.FurtherProofs.WebHomology.Transport

/-!
# Balls with the Hopf link of two great circles

The three-sphere without a small ball is a ball with the Hopf link of two great circles, and the
small ball may be put anywhere off the link.

## Main definition

* `FurtherProofs.WebHomology.IsGreatBall K φ`: balls with this link, off the set `K`.

## Main results

* `FurtherProofs.WebHomology.exists_isHopfBall_closedBall`: small balls.
* `FurtherProofs.WebHomology.exists_isGreatBall`: **the small ball may be chosen**.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric

noncomputable section

namespace FurtherProofs.WebHomology

open Lasagna.SphereSquare (complexCoords)
open TightWeb (hopfLink sphereMap)
open InstantonWeb (ThreeSphere Space)

/-- The unit ball of the chart `φ` is a part of the three-sphere without the set `K`, and the Hopf
link in it consists of the two great circles. -/
structure IsGreatBall (K : Set ThreeSphere) (φ : OpenPartialHomeomorph ThreeSphere Space) : Prop
    extends IsHopfBall (Manifold.sphereOrientation 3) K φ where
  image_hopfLink : φ.symm '' InstantonWeb.hopfLink 1 = hopfLink
  fst_eq_zero_iff {x : ThreeSphere} : x ∈ unitPart φ →
    ((hopfFunctions (φ x)).1 = 0 ↔ (sphereMap x).1 = 0)
  snd_eq_zero_iff {x : ThreeSphere} : x ∈ unitPart φ →
    ((hopfFunctions (φ x)).2 = 0 ↔ (sphereMap x).2 = 0)

/-- Inverse points are opposite up to a positive factor. -/
private theorem hopfFunctions_inverse {v : Space} (hv : v ≠ 0) :
    hopfFunctions (-(3 / 64 / ‖v‖ ^ 2) • v) = -(3 / 64 / ‖v‖ ^ 2) • hopfFunctions v := by
  obtain ⟨c, hc⟩ : ∃ c, c = 3 / 64 / ‖v‖ ^ 2 := ⟨_, rfl⟩
  have h1 : c * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 3 / 64 := by
    have h2 := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_three] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h2
    rw [hc, ← h2, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))]
  rw [← hc]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)
  · simp [hopfFunctions]
    linear_combination (-c - 1) * h1
  · simp [hopfFunctions]
  · simp [hopfFunctions]
    linear_combination (c + 1) * h1
  · simp [hopfFunctions]

variable {φ : OpenPartialHomeomorph ThreeSphere Space} {s : ℝ}

/-- Positive multiples on the sphere are equal. -/
private theorem eq_of_complexCoords {x y : ThreeSphere} {r : ℝ} (hr : 0 < r)
    (h : complexCoords x = r • complexCoords y) : x = y := by
  rw [← map_smul] at h
  have h1 : (x : EuclideanSpace ℝ (Fin 4)) = r • y := complexCoords.injective h
  have h2 := congrArg norm h1
  rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, Real.norm_of_nonneg hr.le,
    mul_one] at h2
  exact Subtype.ext (h1.trans (by rw [← h2, one_smul]))

/-- The norm of the inverse point. -/
private theorem norm_inverse {v : Space} (hv : v ≠ 0) :
    ‖-(3 / 64 / ‖v‖ ^ 2) • v‖ = 3 / 64 / ‖v‖ := by
  have h1 := norm_ne_zero_iff.2 hv
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
  field_simp

section

variable (hn : ∀ v, ∃ r : ℝ, 0 < r ∧ complexCoords (φ.symm v) =
  r • ((hopfFunctions v).1, s • conj (hopfFunctions v).2))

include hn

/-- Inverse points of the chart are opposite. -/
private theorem symm_inverse {v : Space} (hv : v ≠ 0) :
    φ.symm (-(3 / 64 / ‖v‖ ^ 2) • v) = -φ.symm v := by
  have h0 := hopfFunctions_inverse hv
  have hc : 0 < 3 / 64 / ‖v‖ ^ 2 := by
    have := norm_pos_iff.2 hv
    positivity
  generalize 3 / 64 / ‖v‖ ^ 2 = c at h0 hc ⊢
  obtain ⟨r, hr, h1⟩ := hn v
  obtain ⟨r', hr', h2⟩ := hn (-c • v)
  refine eq_of_complexCoords (r := r' * c / r) (by positivity) ?_
  rw [h2, h0, coe_neg_sphere, map_neg, h1, smul_neg, smul_smul, div_mul_cancel₀ _ hr.ne']
  exact Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc, mul_left_comm])

/-- Each point of the sphere is in the unit ball of the chart, or opposite to a point of a small
ball. -/
private theorem mem_or_neg_mem (ht : φ.target = univ) (x : ThreeSphere) :
    x ∈ φ.symm '' closedBall 0 1 ∨ -x ∈ φ.symm '' closedBall 0 (3 / 64) := by
  have : ConnectedSpace ThreeSphere := Manifold.connectedSpace_sphere 3
  have hc : Continuous φ.symm := by
    rw [← continuousOn_univ, ← ht]
    exact φ.continuousOn_symm
  have hs : φ.source = range φ.symm := by
    rw [← φ.symm_image_target_eq_source, ht, image_univ]
  have h1 : φ.symm '' closedBall 0 1 ∪ Neg.neg ⁻¹' (φ.symm '' closedBall 0 (3 / 64)) =
      φ.source ∪ Neg.neg ⁻¹' φ.source := by
    rw [hs]
    refine subset_antisymm (union_subset_union (image_subset_range _ _)
      (preimage_mono (image_subset_range _ _))) ?_
    rintro x (⟨v, rfl⟩ | ⟨v, hv⟩)
    · rcases le_or_gt ‖v‖ 1 with h | h
      · exact .inl (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h))
      have hv : v ≠ 0 := norm_pos_iff.1 (one_pos.trans h)
      refine .inr ⟨_, mem_closedBall_zero_iff.2 ?_, symm_inverse hn hv⟩
      rw [norm_inverse hv]
      exact div_le_self (by norm_num) h.le
    · rcases le_or_gt ‖v‖ (3 / 64) with h | h
      · exact .inr ⟨v, mem_closedBall_zero_iff.2 h, hv⟩
      have hv0 : v ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) h)
      refine .inl ⟨_, mem_closedBall_zero_iff.2 ?_,
        (symm_inverse hn hv0).trans (by rw [hv, neg_neg])⟩
      rw [norm_inverse hv0]
      exact (div_le_one (norm_pos_iff.2 hv0)).2 h.le
  have h2 : IsClopen (φ.symm '' closedBall 0 1 ∪ Neg.neg ⁻¹' (φ.symm '' closedBall 0 (3 / 64))) :=
    ⟨((isCompact_closedBall _ _).image hc).isClosed.union
      (((isCompact_closedBall _ _).image hc).isClosed.preimage continuous_neg),
        h1 ▸ φ.open_source.union (φ.open_source.preimage continuous_neg)⟩
  have h3 := h2.eq_univ ⟨φ.symm 0, .inl (mem_image_of_mem _ (mem_closedBall_self zero_le_one))⟩
  exact h3.ge (mem_univ x)

end

/-- A ball in the sphere is the unit ball of a chart which preserves the orientation. -/
private theorem exists_isHopfBall_of_isLocalDiffeomorph {b : Space → ThreeSphere}
    (hb : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ b) (hbi : Function.Injective b) {K : Set ThreeSphere}
    (hK : Disjoint (b '' closedBall 0 1) K) : ∃ ψ : OpenPartialHomeomorph ThreeSphere Space,
      IsHopfBall (Manifold.sphereOrientation 3) K ψ ∧ ψ.symm 0 = b 0 ∧
        ψ.symm '' closedBall 0 1 = b '' closedBall 0 1 := by
  obtain ⟨R, hR, hRo⟩ := Manifold.exists_preserves_comp_isometry hb
  have h1 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (b ∘ R) := fun x =>
    .comp _ _ (R.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (hb _)
  obtain ⟨e, he, -, hef, hes, hes'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn isOpen_univ
    (hbi.comp R.injective).injOn fun x _ => h1 x
  have h2 : e.symm.symm '' closedBall 0 1 = b '' closedBall 0 1 := by
    rw [e.symm_symm, hef, image_comp, R.image_closedBall, map_zero]
  refine ⟨e.symm, ⟨hes', hes, fun {x} hx => ?_, (subset_univ _).trans_eq he.symm, h2 ▸ hK⟩, ?_, h2⟩
  · rw [e.symm_symm, hef]
    exact hRo x
  · rw [e.symm_symm, hef, Function.comp_apply, map_zero]

/-- Opposite points. -/
private def antipode : ThreeSphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ ThreeSphere :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  { toEquiv := Equiv.neg _
    contMDiff_toFun := contMDiff_neg_sphere
    contMDiff_invFun := contMDiff_neg_sphere }

/-- A translation and a dilation. -/
private def affine (a : Space) {ε : ℝ} (hε : 0 < ε) : Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ Space where
  toFun v := a + ε • v
  invFun v := ε⁻¹ • (v - a)
  left_inv v := by simp [hε.ne']
  right_inv v := by simp [hε.ne']
  contMDiff_toFun := (contDiff_const.add (contDiff_const_smul ε)).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).const_smul ε⁻¹).contMDiff

/-- Small balls of a chart, moved by a diffeomorphism. -/
theorem exists_isHopfBall_closedBall (hφ : IsHopfBall (Manifold.sphereOrientation 3) ∅ φ)
    (ht : φ.target = univ) (A : ThreeSphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ ThreeSphere) (a : Space) {ε : ℝ}
    (hε : 0 < ε) {K : Set ThreeSphere} (hK : ∀ v ∈ closedBall a ε, A (φ.symm v) ∉ K) :
    ∃ ψ : OpenPartialHomeomorph ThreeSphere Space, IsHopfBall (Manifold.sphereOrientation 3) K ψ ∧
      ψ.symm 0 = A (φ.symm a) ∧ ψ.symm '' closedBall 0 1 = A ∘ φ.symm '' closedBall a ε := by
  have h0 (v : Space) : v ∈ φ.symm.source := ht.ge (mem_univ v)
  have h1 (v : Space) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ.symm v :=
    Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn φ.symm hφ.contMDiffOn_symm
      (by simpa using hφ.contMDiffOn) (h0 v)
  have h2 : A ∘ φ.symm ∘ affine a hε '' closedBall 0 1 = A ∘ φ.symm '' closedBall a ε := by
    have h3 : affine a hε '' closedBall 0 1 = closedBall a ε := by
      rw [← affinity_unitClosedBall hε.le a, ← image_vadd, ← image_smul, image_image]
      rfl
    rw [← Function.comp_assoc, image_comp _ (affine a hε), h3]
  obtain ⟨ψ, h3, h4, h5⟩ := exists_isHopfBall_of_isLocalDiffeomorph (b := A ∘ φ.symm ∘ affine a hε)
    (fun v => .comp _ _ (.comp _ _ ((affine a hε).isLocalDiffeomorph v) (h1 _))
      (A.isLocalDiffeomorph _)) (A.injective.comp (Function.Injective.comp
        (fun v w h => φ.symm.injOn (h0 v) (h0 w) h) (affine a hε).injective)) (K := K) (by
      rw [h2, disjoint_left]
      rintro _ ⟨v, hv, rfl⟩
      exact hK v hv)
  have h6 : affine a hε 0 = a := (congrArg (a + ·) (smul_zero ε)).trans (add_zero a)
  exact ⟨ψ, h3, h4.trans (congrArg (A ∘ φ.symm) h6), h5.trans h2⟩

/-- **Balls with the two great circles**, which contain all of the three-sphere but a small
neighbourhood of the point `p`. -/
theorem exists_isGreatBall {p : ThreeSphere} (hp : p ∉ hopfLink) {O : Set ThreeSphere}
    (hO : O ∈ 𝓝 p) : ∃ φ, ∃ O' ∈ 𝓝 p, IsGreatBall O' φ ∧ ∀ x ∉ O, x ∈ unitPart φ := by
  obtain ⟨φ, hφ, ht, hn, hl⟩ := exists_isHopfBall_sphere (one_pow 2)
  have hl' : φ.symm '' InstantonWeb.hopfLink 1 = hopfLink :=
    hl.trans (ext fun x => or_congr Complex.ext_iff Complex.ext_iff)
  have h0 (v : Space) : v ∈ φ.symm.source := ht.ge (mem_univ v)
  have hc : Continuous φ.symm := by
    rw [← continuousOn_univ, ← ht]
    exact φ.continuousOn_symm
  -- the link
  have hL : IsClosed hopfLink := by
    rw [← isOpen_compl_iff, ← TightWeb.range_hopfCollar]
    exact TightWeb.isLocalDiffeomorph_hopfCollar.isLocalHomeomorph.isOpenMap.isOpen_range
  have hL' : IsPreconnected hopfLinkᶜ := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    rw [← TightWeb.range_hopfCollar]
    exact isPreconnected_range TightWeb.isLocalDiffeomorph_hopfCollar.contMDiff.continuous
  -- the small ball outside of the unit ball
  have h1 (v : Space) (hv : v ∈ closedBall 0 (3 / 64)) : antipode (φ.symm v) ∉ hopfLink := by
    intro h
    have h2 : φ.symm v ∈ hopfLink := by
      simpa [hopfLink] using show -φ.symm v ∈ hopfLink from h
    rw [← hl'] at h2
    obtain ⟨w, hw, hwv⟩ := h2
    obtain rfl := φ.symm.injOn (h0 w) (h0 v) hwv
    have h3 := pow_le_pow_left₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hv) 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h3
    simp only [Real.norm_eq_abs, sq_abs] at h3
    rcases hw with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · nlinarith [sq_nonneg (w 0 - 1 / 16)]
    · nlinarith [sq_nonneg (w 0 + 1 / 16)]
  obtain ⟨ψ₀, hψ₀, hψ₀', hψ₀''⟩ := exists_isHopfBall_closedBall hφ ht antipode 0
    (by norm_num : (0 : ℝ) < 3 / 64) h1
  -- a small ball at the point
  obtain ⟨A, a, rfl⟩ : ∃ (A : ThreeSphere ≃ₘ⟮𝓡 3, 𝓡 3⟯ ThreeSphere) (a : Space),
      A (φ.symm a) = p := by
    rcases mem_or_neg_mem hn ht p with ⟨a, -, ha⟩ | ⟨a, -, ha⟩
    · exact ⟨.refl _ _ _, a, ha⟩
    · exact ⟨antipode, a, neg_eq_iff_eq_neg.2 ha⟩
  obtain ⟨ε, hε, hε'⟩ := nhds_basis_closedBall.mem_iff.1 ((A.continuous.comp
    hc).continuousAt.preimage_mem_nhds (Filter.inter_mem hO (hL.isOpen_compl.mem_nhds hp)))
  obtain ⟨ψ, hψ, hψ', hψ''⟩ := exists_isHopfBall_closedBall hφ ht A a hε (K := hopfLink)
    fun v hv => (hε' hv).2
  obtain ⟨g, hg, hgL, hgψ⟩ := hψ₀.exists_diffeomorph hL hL' hψ
  let G : OpenPartialHomeomorph ThreeSphere Space :=
    g.symm.toHomeomorph.toOpenPartialHomeomorph.trans φ
  have hG (x : ThreeSphere) : x ∈ unitPart G ↔ g.symm x ∈ unitPart φ := by
    simp [G, unitPart]
  have hG' : G.symm = g ∘ φ.symm := rfl
  -- the coordinates of the sphere
  have h2 {x : ThreeSphere} (hx : x ∈ unitPart G) : ∃ r : ℝ, r ≠ 0 ∧ sphereMap (g.symm x) =
      r • ((hopfFunctions (G x)).1, (1 : ℝ) • conj (hopfFunctions (G x)).2) := by
    obtain ⟨r, hr, h3⟩ := hn (G x)
    have h4 : φ.symm (G x) = g.symm x := φ.left_inv ((hG x).1 hx).1
    exact ⟨r, hr.ne', h4 ▸ h3⟩
  have h3 {S : Set ThreeSphere} (hS : S ⊆ hopfLink) (x : ThreeSphere) : g.symm x ∈ S ↔ x ∈ S := by
    nth_rw 1 [← hgL S hS]
    rw [mem_preimage, g.apply_symm_apply]
  refine ⟨G, (G.symm '' closedBall 0 1)ᶜ, ?_, ⟨⟨?_, ?_, fun {v} hv => ?_, ?_,
    disjoint_compl_right⟩, ?_, fun {x} hx => ?_, fun {x} hx => ?_⟩, fun x hx => ?_⟩
  · refine ((isCompact_closedBall (0 : Space) 1).image
      (g.continuous.comp hc)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨v, -, hv⟩
    rw [← hψ', ← hgψ 0 (mem_closedBall_self zero_le_one), hψ₀'] at hv
    have h4 : φ.symm v = -φ.symm 0 := g.injective hv
    rcases eq_or_ne v 0 with rfl | hv0
    · exact ne_neg_of_mem_unit_sphere ℝ _ h4
    · have h5 := φ.symm.injOn (h0 _) (h0 0) ((symm_inverse hn hv0).trans (by rw [h4, neg_neg]))
      have h6 := norm_pos_iff.2 hv0
      exact smul_ne_zero (neg_ne_zero.2 (by positivity)) hv0 h5
  · exact hφ.contMDiffOn.comp g.symm.contMDiff.contMDiffOn fun x hx => hx.2
  · exact g.contMDiff.comp_contMDiffOn (hφ.contMDiffOn_symm.mono fun v hv => hv.1)
  · exact (hg _).comp (hφ.preservesAt hv.1) (g.contMDiff.mdifferentiable (by simp) _)
      ((hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hv.1)).mdifferentiableAt (by simp))
  · exact fun v _ => ⟨h0 v, mem_univ _⟩
  · rw [hG', image_comp, hl']
    nth_rw 1 [← hgL _ Subset.rfl]
    exact image_preimage_eq _ g.surjective
  · obtain ⟨r, hr, h4⟩ := h2 hx
    have h5 := h3 (S := {x | (sphereMap x).1 = 0}) (fun x hx => .inl (Complex.ext_iff.1 hx)) x
    rw [mem_ofPred_eq, h4] at h5
    simpa [hr] using h5
  · obtain ⟨r, hr, h4⟩ := h2 hx
    have h5 := h3 (S := {x | (sphereMap x).2 = 0}) (fun x hx => .inr (Complex.ext_iff.1 hx)) x
    rw [mem_ofPred_eq, h4] at h5
    simpa [hr] using h5
  · by_contra h4
    rw [hG] at h4
    have h5 : -g.symm x ∈ φ.symm '' closedBall 0 (3 / 64) := by
      rcases mem_or_neg_mem hn ht (g.symm x) with ⟨v, -, hvx⟩ | h5
      · have h5 : 1 ≤ ‖v‖ := by
          by_contra! h5
          refine h4 (hvx ▸ ⟨φ.map_target (h0 v), ?_⟩)
          rw [mem_preimage, φ.right_inv (h0 v)]
          exact mem_ball_zero_iff.2 h5
        have hv0 : v ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h5)
        refine ⟨_, mem_closedBall_zero_iff.2 ?_, hvx ▸ symm_inverse hn hv0⟩
        rw [norm_inverse hv0]
        exact div_le_self (by norm_num) h5
      · exact h5
    obtain ⟨v, hv, hvx⟩ := h5
    have h6 : g.symm x ∈ ψ₀.symm '' closedBall 0 1 := hψ₀''.ge ⟨v, hv, neg_eq_iff_eq_neg.2 hvx⟩
    obtain ⟨w, hw, hwx⟩ := h6
    have h7 : x ∈ ψ.symm '' closedBall 0 1 :=
      ⟨w, hw, (hgψ w hw).symm.trans (by rw [hwx, g.apply_symm_apply])⟩
    rw [hψ''] at h7
    obtain ⟨u, hu, rfl⟩ := h7
    exact hx (hε' hu).1

end FurtherProofs.WebHomology
