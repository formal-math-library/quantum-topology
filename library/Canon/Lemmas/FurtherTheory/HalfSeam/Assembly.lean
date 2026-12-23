/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.HalfSeam.Crossing
import Canon.Lemmas.FurtherTheory.HalfSeam.Partner
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Teichmuller.Penner.WPAuxiliaryLoops

/-!
# The half seams at a curve

The two pieces beside a curve of a pants decomposition contain half seams of any system of seam
curves.  In every model their loops are seam partners, so they have a twist.

## Main statements

* `Teichmuller.FurtherTheory.exists_halfSeam_of_piece`: the half seam in a piece.
* `Teichmuller.FurtherTheory.exists_halfSeams`: the two halves, with a twist in every model.
-/

open UpperHalfPlane Topology Filter Set Matrix FareySet FareySet.IdealTriangulation
  FareySet.Developing Teichmuller.Penner
open scoped MatrixGroups unitInterval

noncomputable section

namespace Teichmuller.FurtherTheory

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {Sbar : Type*} [TopologicalSpace Sbar]
  {j : S → Sbar} {g₀ k₀ : ℕ} {T : FareySet.IdealTriangulation G p cusp ι} {B : BaseFace T}
  {κ : Type*} [Finite κ] {c : κ → C(Circle, S)} {ρ : G → (ι → ℝ) → Matrix (Fin 2) (Fin 2) ℝ}
  {hdet : ∀ g y, (ρ g y).det = 1} {l : κ → C(ℝ, E)} {γ : κ → G}
  (hS : Surface.IsPuncturedSurface j g₀ k₀) (hc : IsPantsSystem c)
  (hl : ∀ i (s : ℝ), p (l i s) = c i (Circle.exp (2 * Real.pi * s)))
  (hγ : ∀ i, γ i • l i 0 = l i 1) {A : Set S} (hA : IsSeamSystem c A) {i : κ} (hi : c i 1 ∈ A)

include hS hc hl hγ hA hi

/-- **The half seam in a piece.**  In every model its loop is a seam partner of the curve. -/
theorem exists_halfSeam_of_piece {R : Set E} (hR : IsPiece p c R)
    (hlR : range (l i) ⊆ frontier R) :
    ∃ a : C(Circle, S), IsHalfSeam c i A a ∧
      ∀ {y : ι → ℝ} {Φ : E ≃ₜ ℍ} {Δ : Subgroup SL(2, ℝ)}, IsDeckModel T B j hdet y Φ Δ →
        ∃ K ∈ Δ, IsSeamPartner Δ (p ∘ Φ.symm) c (Φ '' R) (range fun s => Φ (l i s))
            (slHolonomy hdet y (γ i)) K ∧
          ((slHolonomy hdet y (γ i) : Matrix (Fin 2) (Fin 2) ℝ) * K -
            (K : Matrix (Fin 2) (Fin 2) ℝ) * slHolonomy hdet y (γ i)).det < 0 ∧
          ∀ q : SL(2, ℝ), IsDeckOfLoop (fun z => p (Φ.symm (q • z))) a (q⁻¹ • Φ (l i 0))
            (q⁻¹ * K * q) := by
  have : T2Space S := hS.isOfType.t2Space
  have : LocallyPathConnectedSpace S := hS.isOfType.locallyPathConnectedSpace
  have cov : IsCoveringMap p := T.isQuotientCoveringMap.isCoveringMap
  obtain ⟨φ₀, hφ₀⟩ := exists_isCrossing hc.2.1 hA hi
  obtain ⟨φ, u, h, hu, hu0, huR⟩ := hφ₀.exists_lift cov hR.isOpen hR.free hR.frontier_over
    (x := l i 0) (by simp [hl]) (frontier_subset_closure (hlR (mem_range_self 0)))
  obtain ⟨χ, hχ⟩ := h.exists_isSideChart hA
  have hP := fun t s (ht : (0 : ℝ) < t) => h.mem_piece ht s
  obtain ⟨a, ha1, haP, haA, hlift⟩ := hχ.exists_loop h.isOpenEmbedding h.preimage_seams hP
  refine ⟨a, ⟨ha1.trans h.zero, hi, fun j z hz hmem =>
    connectedComponentIn_subset _ _ (haP z hz) (mem_iUnion.2 ⟨j, hmem⟩), haA⟩, fun {y Φ Δ} hM => ?_⟩
  obtain ⟨D, hDm, hDs, hDf⟩ := hM.exists_measurableSet
  have hR' := hR.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  let m : C(ℝ, ℍ) := ⟨fun s => Φ (l i s), Φ.continuous.comp (l i).continuous⟩
  have hm : ∀ s, (p ∘ Φ.symm) (m s) = turns (c i) s := fun s => by simp [m, turns, hl]
  let u' : C(ℝ × ℝ, ℍ) := ⟨fun x => Φ (u x), Φ.continuous.comp u.continuous⟩
  have hu' : ∀ x, (p ∘ Φ.symm) (u' x) = φ x := fun x => by simp [u', hu]
  have cov' : IsCoveringMap (p ∘ Φ.symm) := isCoveringMap_of_orbits Δ _ hM.isUniformization.2.1
    hM.isUniformization.2.2.1 hM.isUniformization.2.2.2
  obtain ⟨K, hK, hKP, hneg, F, F', hF, hF', hFu, hFu', hFF⟩ :=
    exists_partner_of_sideChart hM.isUniformization hc hR'.isOpen hR'.isPreconnected hR'.free
      hR'.frontier_over hDm hDs hDf hm (image_range_subset_frontier hlR) (hM.mem (γ i))
      (fun n s => hM.lift_add_intCast (hl i) (hγ i) n s) hχ rfl h.isOpenEmbedding h.preimage_seams
      hP hu' (congrArg Φ hu0) fun t s ht => mem_image_of_mem Φ (huR t s ht)
  refine ⟨K, hK, hKP, hneg, ?_⟩
  have hKp : ∀ z : ℍ, (p ∘ Φ.symm) (K • z) = (p ∘ Φ.symm) z := fun z =>
    hM.isUniformization.apply_smul hK z
  obtain ⟨L, hL0, hL1, hL⟩ := hlift ℍ ⟨p ∘ Φ.symm, cov'.continuous⟩ u' F F'
    ⟨fun z => K • z, continuous_const_smul K⟩ hKp hu' hF hF' hFu hFu' hFF
  obtain ⟨M, hM0, hM1, hMp⟩ := exists_line_lift cov' hL
  refine fun q => ⟨fun z => ?_, ⟨fun s => q⁻¹ • M s, (continuous_const_smul _).comp M.continuous⟩,
    congrArg (q⁻¹ • ·) ((hM0.trans hL0).trans (congrArg Φ hu0)), ?_, fun s => ?_⟩
  · show (p ∘ Φ.symm) (q • (q⁻¹ * K * q) • z) = _
    rw [mul_smul, mul_smul, smul_inv_smul, hKp]
    rfl
  · show q⁻¹ • M 1 = _
    rw [mul_smul, mul_smul, smul_inv_smul, hM1, hL1]
    exact congrArg (fun e => q⁻¹ • K • Φ e) hu0
  · show (p ∘ Φ.symm) (q • q⁻¹ • M s) = _
    rw [smul_inv_smul, hMp]

/-- **The two half seams at a curve.**  In every model they have a twist, in the orientation of the
triangulation. -/
theorem exists_halfSeams [Fintype ι] {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {π : C × C × C → Fin n × Fin 3} {F K : Type*} {T₁ : Surface.IdealTriangulation S F K}
    (hsgn : ∀ g d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ y, logVec T B y (g • d) = s • (ρ g y *ᵥ logVec T B y d))
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (ε : F ≃ Fin n) (hε : ∀ f z, T₁.faceMap f z = T₀.faceMap (ε f) z) {Rl Rr : Set E}
    (hRl : IsPiece p c Rl) (hRr : IsPiece p c Rr) (hlRl : range (l i) ⊆ frontier Rl)
    (hlRr : range (l i) ⊆ frontier Rr)
    (hside : ∀ (y : ι → ℝ) (Φ : E ≃ₜ ℍ) (x : DecoratedSpace j),
      IsVectorModel T j (pennerVec T (fun i => Real.exp (y i)) B) Φ x →
      ∀ (g : SL(2, ℝ)) (t : ℝ), 0 < t →
      (∀ w : ℍ, HSMul.hSMul (α := SL(2, ℝ)) ⟨ρ (γ i) y, hdet (γ i) y⟩ (g • w) =
        g • dil t • w) →
      IsRightOf (p ∘ Φ.symm) c (Φ '' Rl) (range fun s => Φ (l i s)) (g * axisFlip) ∧
        IsRightOf (p ∘ Φ.symm) c (Φ '' Rr) (range fun s => Φ (l i s)) g) :
    ∃ aR aL : C(Circle, S), IsHalfSeam c i A aR ∧ IsHalfSeam c i A aL ∧ ∀ x : DecoratedSpace j,
      ∃ p' hp', FiniteAreaSpace.mk p' hp' = x.forget ∧ PreservesFaceOrder T₁ p' ∧
        (auxiliaryTwists j p' c i aR aL).Nonempty := by
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  obtain ⟨aR, haR, hmodR⟩ := exists_halfSeam_of_piece (T := T) (B := B) (hdet := hdet) hS hc hl hγ
    hA hi hRr hlRr
  obtain ⟨aL, haL, hmodL⟩ := exists_halfSeam_of_piece (T := T) (B := B) (hdet := hdet) hS hc hl hγ
    hA hi hRl hlRl
  refine ⟨aR, aL, haR, haL, fun x => ?_⟩
  let y : ι → ℝ := fun e => DecoratedSpace.signedLength x (T₀.edgeSet e) / 2
  obtain ⟨Φ, x', hx', hlen⟩ := exists_isVectorModel_pennerVec (j := j) hS T hπ hL B
    (lam := fun i => Real.exp (y i)) fun i => Real.exp_pos _
  obtain rfl : x = x' := eq_of_signedLength_eq hS T hπ hL fun e => by
    have := hlen e
    simpa [y] using this.symm
  obtain ⟨Δ, hΔ, hmem⟩ := exists_isUniformization_developed T Φ hx'.map_smul hx'.exists_matrix
  have hM : IsDeckModel T B j hdet y Φ Δ :=
    ⟨⟨x, hx'⟩, hΔ, fun g => (hmem _).2 ⟨g, mobVec_holonomy hdet hsgn g y⟩,
      holonomy_smul_eq hdet hsgn hx', fun N hN => by
        obtain ⟨a, ha⟩ := (hmem N).1 hN
        refine ⟨a, fun z => ?_⟩
        rw [← Φ.apply_symm_apply z, ← hx'.map_smul a N ha, holonomy_smul_eq hdet hsgn hx']
        rfl⟩
  let m : κ → C(ℝ, ℍ) := fun k => ⟨fun s => Φ (l k s), Φ.continuous.comp (l k).continuous⟩
  have hm : ∀ k s, (p ∘ Φ.symm) (m k s) = turns (c k) s := fun k s => by simp [m, turns, hl]
  have hml : ∀ k (n : ℤ) (s : ℝ), m k (s + n) = slHolonomy hdet y (γ k) ^ n • m k s :=
    fun k n s => hM.lift_add_intCast (hl k) (hγ k) n s
  have hframe : ∀ k, ∃ (q : SL(2, ℝ)) (t κ' : ℝ), 0 < t ∧
      (∀ w : ℍ, slHolonomy hdet y (γ k) • q • w = q • dil t • w) ∧
      ∀ z ∈ range (m k), |(q⁻¹ • z).re| ≤ κ' * (q⁻¹ • z).im := by
    intro k
    obtain ⟨-, q, t, ht, hq, κ', hκ⟩ := exists_axis_coordinate hΔ hc (l := m k) (i := k)
      (hm k) (hM.mem (γ k)) (hml k)
    exact ⟨q, t, κ', ht, hq, hκ⟩
  choose g t κ' ht hg hκ using hframe
  have hG : IsFrameSystem (p ∘ Φ.symm) c g := fun k => ⟨m k, hm k, k, m k, hm k, rfl, κ' k, hκ k⟩
  obtain ⟨hsl, hsr⟩ := hside y Φ x hx' (g i) (t i) (ht i) (hg i)
  obtain ⟨hq, hforget⟩ := hx'.forget_eq
  choose Γ hΓc hΓ using fun k => hΔ.exists_geodesic_loop (l := m k) (hm k) (hM.mem (γ k))
    (by simpa using (hml k 1 0).symm) (L := 2 * t k)
    fun z => by rw [hg, mul_div_cancel_left₀ _ two_ne_zero]
  have hrange : ∀ k, range (Γ k) = range fun r => p (Φ.symm (g k • radialPoint r 0)) :=
    fun k => range_geodesic_loop (q := p ∘ Φ.symm) (mul_pos two_pos (ht k)).ne' (hΓ k)
  have hu : ∀ a b c, sbtw a c b → 0 < vecDet3 (pennerVec T (fun i => Real.exp (y i)) B a)
      (pennerVec T (fun i => Real.exp (y i)) B c) (pennerVec T (fun i => Real.exp (y i)) B b) :=
    fun a b c h => vecDet3_pos_of_sbtw
      (fun a b c he hc => vecDet3_pennerVec_pos T (fun i => Real.exp_pos (y i)) B he hc) h
  obtain ⟨Kr, hKr, hPr, hnr, hdr⟩ := hmodR hM
  obtain ⟨Kl, hKl, hPl, hnl, hdl⟩ := hmodL hM
  have hRr' := hRr.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  have hRl' := hRl.image Φ (p' := p ∘ Φ.symm) fun e => congrArg p (Φ.symm_apply_apply e)
  have hne : ∀ {K : SL(2, ℝ)}, K ∈ Δ →
      ((slHolonomy hdet y (γ i) : Matrix (Fin 2) (Fin 2) ℝ) * K -
        (K : Matrix (Fin 2) (Fin 2) ℝ) * slHolonomy hdet y (γ i)).det < 0 →
      ((g i)⁻¹ * K * g i) 1 0 ≠ 0 ∧ ((g i)⁻¹ * K * g i) 0 1 ≠ 0 := by
    intro K hK hneg
    have hun := unlinked_of_det_commutator_neg hΔ hc (hm i) (hM.mem (γ i)) (hml i) hK hneg
      (ht i).ne' (hg i) (hκ i)
    obtain ⟨⟨⟨-, hB⟩, hC⟩, -⟩ : ((_ ∧ _) ∧ _) ∧ _ := by simpa [mul_eq_zero, not_or] using hun.ne'
    exact ⟨hC, hB⟩
  refine ⟨_, hq, hforget.symm, hx'.preservesFaceOrder hu hπ hL ε hε, _, Γ,
    fun k => ⟨hΓc k, g k, 2 * t k, mul_pos two_pos (ht k), hΓ k⟩, g i, (g i)⁻¹ • Φ (l i 0),
    fun r => by rw [hrange]; exact ⟨r, rfl⟩,
    ⟨dil (t i), 2 * t i, mul_pos two_pos (ht i), ⟨fun w => ?_,
      ⟨fun s => (g i)⁻¹ • Φ (l i s), (continuous_const_smul _).comp (m i).continuous⟩, rfl, ?_,
      fun s => ?_⟩, fun w => dil_smul_coe (t i) w⟩,
    (g i)⁻¹ * Kr * g i, (g i)⁻¹ * Kl * g i, footHeight ((g i)⁻¹ * Kr * g i),
    footHeight ((g i)⁻¹ * Kl * g i), hdr (g i), ?_, hdl (g i), ?_, ?_, ?_, rfl⟩
  · show (p ∘ Φ.symm) (g i • dil (t i) • w) = _
    rw [← hg, hΔ.apply_smul (hM.mem _)]
  · show (g i)⁻¹ • Φ (l i 1) = dil (t i) • (g i)⁻¹ • Φ (l i 0)
    rw [inv_smul_eq_iff, ← hg, smul_inv_smul, ← hγ i, hM.map_smul]
  · show (p ∘ Φ.symm) (g i • (g i)⁻¹ • Φ (l i s)) = _
    simp [hl]
  · exact isFootOf_right_of_turn hΔ hc hG hRr'.isPreconnected hRr'.free
      (image_range_subset_frontier hlRr) hS hPr.turn (hne hKr hnr).1 (hne hKr hnr).2 hsr
  · exact isFootOf_left_of_turn hΔ hc hG hRl'.isPreconnected hRl'.free
      (image_range_subset_frontier hlRl) hS hPl.turn (hne hKl hnl).1 (hne hKl hnl).2 hsl
  · simp only [hrange]
    exact (hPr.isSeamFoot_right_iff hΔ hc hS hG hRr'.isOpen hRr'.isPreconnected hRr'.free
      hRr'.frontier_over hRr'.nonempty (image_range_subset_frontier hlRr) (ht i) (hM.mem _) (hg i)
      hsr _).2 ⟨0, by simp [footHeight]⟩
  · simp only [hrange]
    exact (hPl.isSeamFoot_left_iff hΔ hc hS hG hRl'.isOpen hRl'.isPreconnected hRl'.free
      hRl'.frontier_over hRl'.nonempty (image_range_subset_frontier hlRl) (ht i) (hM.mem _) (hg i)
      hsl _).2 ⟨0, by simp [footHeight]⟩

end Teichmuller.FurtherTheory
