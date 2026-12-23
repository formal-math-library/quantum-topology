/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.HalfSeam.Generators
import Canon.Lemmas.FurtherTheory.HalfSeam.PieceChart
import Canon.Lemmas.Teichmuller.Penner.PantsSeamFeet

/-!
# The loop of a half seam is a seam partner

In every metric the deck element of the loop of a half seam, at a lift of the crossing, is a
partner of the deck element of the curve.
-/

open UpperHalfPlane Topology Filter Set Surface.PointPush MeasureTheory
open scoped MatrixGroups unitInterval

noncomputable section

namespace Teichmuller.FurtherTheory

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {R : Set ℍ}
  {A P : Set S} {χ : OpenPartialHomeomorph S ℂ} {φ : ℝ × ℝ → S} {u : C(ℝ × ℝ, ℍ)}

/-- The lift of a closed half-plane along a lifted crossing. -/
theorem exists_sideLift (hq : IsPieceChart Δ R fun z => χ (p z)) (h : IsSideChart A P φ χ)
    (hφ : IsOpenEmbedding φ) (hP : ∀ t s, 0 < t → φ (t, s) ∈ P) (hu : ∀ x, p (u x) = φ x)
    (huR : ∀ t s, 0 < t → u (t, s) ∈ R) (hA : φ ⁻¹' A = {p | p.2 = 0}) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    ∃ F : C(sidePart ε, ℍ), (∀ w, F w ∈ R ∧ χ (p (F w)) = w) ∧
      ∀ t s, 0 < t → 0 ≤ ε * s → ∀ w : sidePart ε, (w : ℂ) = χ (φ (t, s)) → F w = u (t, s) := by
  have hs : ∀ t s, 0 < t → φ (t, s) ∈ χ.source := fun t s ht => h.source_eq ▸ hP t s ht
  have hmem : ∀ t s, 0 < t → 0 ≤ ε * s → χ (φ (t, s)) ∈ sidePart ε := by
    intro t s ht hs'
    have ht' := χ.map_source (hs t s ht)
    rw [h.target_eq] at ht'
    refine ⟨?_, by simpa using ht'⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [(h.mem_iff _ (hs t 0 ht)).1 (hA.symm.subset rfl), mul_zero]
    rcases hε with rfl | rfl
    · rw [one_mul] at hs' ⊢
      exact (h.im_pos t s ht (hs'.lt_of_ne hs0.symm)).le
    · rw [neg_one_mul, neg_nonneg] at hs' ⊢
      exact (h.im_neg t s ht (hs'.lt_of_ne hs0)).le
  have := contractibleSpace_sidePart (ε := ε) (by rcases hε with rfl | rfl <;> norm_num)
  have := locallyPathConnectedSpace_sidePart ε
  obtain ⟨F, hF0, hF⟩ := hq.exists_lift (sidePart ε) ⟨Subtype.val, continuous_subtype_val⟩
    (fun w => mem_twicePuncturedPlane.2 w.2.2) ⟨_, hmem 1 0 one_pos (by simp)⟩ (u (1, 0))
    (huR 1 0 one_pos) (by simp only [hu]; rfl)
  refine ⟨F, hF, fun t s ht hs' w hw => ?_⟩
  -- the two lifts agree on a connected set
  let X : Type := ↥(Ioi (0 : ℝ) ×ˢ {s : ℝ | 0 ≤ ε * s})
  have hX : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.1
    ((convex_Ioi (0 : ℝ)).prod ((convex_Ici (0 : ℝ)).linear_preimage
      (ε • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)))).isPreconnected
  have hc : Continuous fun x : X => χ (φ (x : ℝ × ℝ)) := χ.continuousOn.comp_continuous
    (hφ.continuous.comp continuous_subtype_val) fun x => hs _ _ x.2.1
  have e := hq.eq_of_lift X ⟨fun x => F ⟨χ (φ (x : ℝ × ℝ)), hmem _ _ x.2.1 x.2.2⟩,
      F.continuous.comp (hc.subtype_mk _)⟩ ⟨fun x => u x, u.continuous.comp continuous_subtype_val⟩
    (fun x => (hF _).1) (fun x => huR _ _ x.2.1) (fun x => by
      show χ (p (F _)) = χ (p (u x))
      rw [(hF _).2, hu]
      rfl) ⟨(1, 0), zero_lt_one' ℝ, by simp⟩ hF0
  have := DFunLike.congr_fun e ⟨(t, s), ht, hs'⟩
  rw [show w = ⟨χ (φ (t, s)), hmem t s ht hs'⟩ from Subtype.ext hw]
  exact this

variable {κ : Type*} [Finite κ] [T2Space S] {c : κ → C(Circle, S)}
  (hp : IsUniformization Δ p) (hc : IsPantsSystem c) (hR : IsOpen R) (hconn : IsPreconnected R)
  (hfree : ∀ z ∈ R, p z ∉ ⋃ i, range (c i)) (hfr : ∀ z ∈ frontier R, p z ∈ ⋃ i, range (c i))
  {D : Set ℍ} (hD : MeasurableSet D) (hDsurj : p '' D = univ) (hDfin : volume D < ⊤)
  {i : κ} {l : C(ℝ, ℍ)} (hl : ∀ s, p (l s) = turns (c i) s) (hlR : range l ⊆ frontier R)
  {N : SL(2, ℝ)} (hN : N ∈ Δ) (hNl : ∀ (n : ℤ) (s : ℝ), l (s + n) = N ^ n • l s)

include hp hc hR hconn hfree hfr hD hDsurj hDfin hl hlR hN hNl

/-- The turn of an end map that meets the seam near the crossing is the deck element of the curve or
its inverse. -/
theorem deck_eq_turn_of_crossing (hq : IsPieceChart Δ R fun z => χ (p z))
    (h : IsSideChart A P φ χ) (hu : ∀ x, p (u x) = φ x) (hu0 : u (0, 0) = l 0)
    (huR : ∀ t s, 0 < t → u (t, s) ∈ R) {E : C(leftHalfPlane, ℍ)} {γ : SL(2, ℝ)}
    (hE : IsEndMap Δ R (fun z => χ (p z)) E γ) (hEu : ∀ t, 0 < t → u (t, 0) ∈ range E) :
    (∀ z : ℍ, N • z = γ • z) ∨ ∀ z : ℍ, N • z = γ⁻¹ • z := by
  have hloc : ∀ v ∈ range l, ∀ U ∈ 𝓝 v, ∃ B ⊆ U, B ∈ 𝓝 v ∧ IsPreconnected (B ∩ R) :=
    fun v hv U hU => exists_nhds_isPreconnected_inter hp hc hR hconn hfree hfr hl hlR hv hU
  obtain ⟨k, hk⟩ := hq.exists_tendsto hR (isPreconnected_range l.continuous) hlR hloc
  have hlim : Tendsto (fun t : ℝ => u (t, 0)) (𝓝[>] 0) (𝓝[R] l 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← hu0]
      exact ((u.continuous.comp (Continuous.prodMk_left (0 : ℝ))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using huR t 0 ht
  -- the end beside the lift is the one at `0`
  obtain rfl : k = 0 := by
    have h1 := (hk _ (mem_range_self 0)).comp hlim
    have h2 : Tendsto (fun t : ℝ => toZero 0 (χ (p (u (t, 0))))) (𝓝[>] 0) (𝓝 0) := by
      show Tendsto (fun t : ℝ => χ (p (u (t, 0)))) _ _
      simpa only [hu] using h.tendsto
    have h3 := NormedAddGroup.tendsto_nhds_zero.1 h1 (1 / 4) (by norm_num)
    have h4 := NormedAddGroup.tendsto_nhds_zero.1 h2 (1 / 4) (by norm_num)
    obtain ⟨t, ⟨h5, h6⟩, ht⟩ := ((h3.and h4).and self_mem_nhdsWithin).exists
    exact eq_of_norm_toZero_lt (mem_twicePuncturedPlane.1 (hq.mem _ (huR t 0 ht))).1 h5 h6
  obtain ⟨E', γ', hE', hev⟩ := hq.exists_endMap_of_tendsto hR
    (isPreconnected_range l.continuous) ⟨l 0, mem_range_self 0⟩ hlR hloc hk
  obtain ⟨t, ht, ht0⟩ :=
    ((hlim.eventually (hev _ (mem_range_self 0))).and self_mem_nhdsWithin).exists
  have hrange := hE.range_eq hE' hq hR ⟨u (t, 0), hEu t ht0, ht⟩
  exact hE.deck_eq_turn_or_inv hp hc hR hconn hfree hfr hD hDsurj hDfin hl hlR hN hNl hq
    fun v hv => hrange ▸ hev v hv

/-- **The loop of a half seam is a seam partner.**  The element `K` carries the lift of the upper
side of the seam to that of the lower side. -/
theorem exists_partner_of_sideChart (h : IsSideChart A P φ χ)
    (hPc : P = connectedComponentIn (⋃ i, range (c i))ᶜ (φ (1, 0))) (hφ : IsOpenEmbedding φ)
    (hA : φ ⁻¹' A = {p | p.2 = 0}) (hP : ∀ t s, 0 < t → φ (t, s) ∈ P) (hu : ∀ x, p (u x) = φ x)
    (hu0 : u (0, 0) = l 0) (huR : ∀ t s, 0 < t → u (t, s) ∈ R) :
    ∃ K ∈ Δ, IsSeamPartner Δ p c R (range l) N K ∧
      ((N : Matrix (Fin 2) (Fin 2) ℝ) * K - (K : Matrix (Fin 2) (Fin 2) ℝ) * N).det < 0 ∧
      ∃ (F : C(sidePart 1, ℍ)) (F' : C(sidePart (-1), ℍ)), (∀ w, p (F w) = χ.symm w) ∧
        (∀ w, p (F' w) = χ.symm w) ∧
        (∀ w : sidePart 1, (w : ℂ) = χ (φ (1, 1)) → F w = u (1, 1)) ∧
        (∀ w : sidePart (-1), (w : ℂ) = χ (φ (1, -1)) → F' w = u (1, -1)) ∧
        ∀ (w : sidePart 1) (w' : sidePart (-1)), (w : ℂ) = 3 / 2 → (w' : ℂ) = 3 / 2 →
          F w = K • F' w' := by
  have hs : χ.source = connectedComponentIn (⋃ i, range (c i))ᶜ (p (u (1, 0))) := by
    rw [h.source_eq, hPc, hu]
  have hq : IsPieceChart Δ R fun z => χ (p z) :=
    isPieceChart_comp hp hR hconn hfree hfr (huR 1 0 one_pos) hs h.target_eq
  obtain ⟨F, hF, hFu⟩ := exists_sideLift hq h hφ hP hu huR hA (Or.inl rfl)
  obtain ⟨F', hF', hFu'⟩ := exists_sideLift hq h hφ hP hu huR hA (Or.inr rfl)
  have hcov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hPR : ∀ z ∈ R, p z ∈ χ.source := fun z hz => hs ▸
    (hconn.image p hcov.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem p (huR 1 0 one_pos))
      (by rintro _ ⟨w, hw, rfl⟩; exact hfree w hw) (mem_image_of_mem p hz)
  have hpF : ∀ z ∈ R, ∀ w, χ (p z) = w → p z = χ.symm w := fun z hz w hw => by
    rw [← hw, χ.left_inv (hPR z hz)]
  -- the seam between `0` and `1`
  have hmem : ∀ (ε : ℝ) (r : Ioo (0 : ℝ) 1), ((r : ℝ) : ℂ) ∈ sidePart ε := fun ε r =>
    ⟨by simp, by exact_mod_cast r.2.1.ne', by exact_mod_cast r.2.2.ne⟩
  let f : C(Ioo (0 : ℝ) 1, ℍ) := ⟨fun r => F ⟨(r : ℝ), hmem 1 r⟩, by fun_prop⟩
  let f' : C(Ioo (0 : ℝ) 1, ℍ) := ⟨fun r => F' ⟨(r : ℝ), hmem (-1) r⟩, by fun_prop⟩
  have hreal : ∀ t, 0 < t → χ (φ (t, 0)) = ((χ (φ (t, 0))).re : ℂ) := fun t ht =>
    Complex.ext (by simp) (by
      rw [Complex.ofReal_im]
      exact (h.mem_iff _ (h.source_eq ▸ hP t 0 ht)).1 (hA.symm.subset rfl))
  have hff : f = f' := by
    have : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
    refine hq.eq_of_lift _ f f' (fun r => (hF _).1) (fun r => (hF' _).1)
      (fun r => (hF ⟨(r : ℝ), hmem 1 r⟩).2.trans (hF' ⟨(r : ℝ), hmem (-1) r⟩).2.symm)
      ⟨_, h.re_mem 1 one_pos⟩ ?_
    exact (hFu 1 0 one_pos (by simp) _ (hreal 1 one_pos).symm).trans
      (hFu' 1 0 one_pos (by simp) _ (hreal 1 one_pos).symm).symm
  let m : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  set x := f m with hxdef
  have hx : ∀ w : sidePart 1, (w : ℂ) = 1 / 2 → F w = x := fun w hw =>
    congrArg F (Subtype.ext (hw.trans (by simp [m])))
  have hx' : ∀ w : sidePart (-1), (w : ℂ) = 1 / 2 → F' w = x := fun w hw => by
    rw [hxdef, hff]
    exact congrArg F' (Subtype.ext (hw.trans (by simp [m])))
  have hxR : x ∈ R := (hF _).1
  have hxb : χ (p x) = pantsBase := (hF _).2.trans (by simp [m, pantsBase])
  obtain ⟨A', hA', B, hB, ⟨LA, hA0, hA1, hLA⟩, ⟨LB, hB0, hB1, hLB⟩, hgen⟩ :=
    exists_generators_at hq hp hR hconn hxR hxb
  obtain ⟨E, hE⟩ := hq.exists_ends hp hxR hxb hA' hB hA0 hA1 hLA hB0 hB1 hLB
  obtain ⟨E₀, hE₀, hxE₀⟩ := exists_endMap_at hq hp hxR hxb hA' hA0 hA1 hLA
  have hrange : range f ⊆ range E₀ := hE₀.subset_range hq hR
    (by
      have : PreconnectedSpace (Ioo (0 : ℝ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
      exact isPreconnected_range f.continuous)
    (by rintro _ ⟨r, rfl⟩; exact (hF _).1) (by
      rintro _ ⟨r, rfl⟩
      rw [show χ (p (f r)) = ((r : ℝ) : ℂ) from (hF _).2, Complex.norm_real,
        Real.norm_of_nonneg r.2.1.le]
      exact r.2.2) ⟨x, mem_range_self m, hxE₀⟩
  have hNA := deck_eq_turn_of_crossing hp hc hR hconn hfree hfr hD hDsurj hDfin hl hlR hN hNl hq h
    hu hu0 huR hE₀ fun t ht => hrange ⟨⟨_, h.re_mem t ht⟩,
      hFu t 0 ht (by simp) _ (hreal t ht).symm⟩
  have hBK : ∀ z : ℍ, B⁻¹ • (1 : SL(2, ℝ)) • z = (1 : SL(2, ℝ)) • (pieceTurn A' B 1)⁻¹ • z :=
    fun z => by rw [one_smul, one_smul]; rfl
  have hNA1 : (∀ z : ℍ, N • (1 : SL(2, ℝ)) • z = (1 : SL(2, ℝ)) • pieceTurn A' B 0 • z) ∨
      ∀ z : ℍ, N • (1 : SL(2, ℝ)) • z = (1 : SL(2, ℝ)) • (pieceTurn A' B 0)⁻¹ • z := by
    simp only [one_smul]
    exact hNA
  have hdet := det_commutator_pieceTurn_neg_of_ne hp hc hR hconn hfree hfr hD hDsurj hDfin hq hE
    (j := 1) (k := 0) (by decide) hNA1 (Or.inr hBK)
  have hBR : ∀ z ∈ R, B • z ∈ R := hq.smul_mem B hB x hxR (hB1 ▸ (hLB 1).1)
  have hKR : ∀ z ∈ R, B⁻¹ • z ∈ R := hq.smul_mem B⁻¹ (Δ.inv_mem hB) (B • x) (hBR x hxR) (by
    rw [inv_smul_smul]; exact hxR)
  have hturn : ∀ {j : Fin 3} {δ X : SL(2, ℝ)}, δ ∈ Δ → X ∈ Δ → (∀ z ∈ R, δ • z ∈ R) →
      ((N : Matrix (Fin 2) (Fin 2) ℝ) * X - (X : Matrix (Fin 2) (Fin 2) ℝ) * N).det < 0 →
      ((∀ z : ℍ, X • δ • z = δ • pieceTurn A' B j • z) ∨
        ∀ z : ℍ, X • δ • z = δ • (pieceTurn A' B j)⁻¹ • z) → IsBoundaryTurn Δ p c R X :=
    fun hδ hX hδR hlt h => ⟨hX, (exists_horoball_or_lift_of_turn hp hc hR hconn hfree hfr hD hDsurj
      hDfin hq hE hl hN hNl hδ hδR hlt h).imp id
        fun ⟨i', m, M, h1, h2, _, h3⟩ => ⟨i', m, M, h1, h2, h3⟩⟩
  have hprod : ∀ N' : SL(2, ℝ), N' ∈ Δ → Commute N' N → (∀ z : ℍ, N' • z = A'⁻¹ • z) →
      IsBoundaryTurn Δ p c R (N' * B⁻¹) := by
    intro N' hN' hcomm h'
    refine hturn (j := 2) hB (Δ.mul_mem hN' (Δ.inv_mem hB)) hBR ?_ (Or.inl fun z => ?_)
    · have e : (N : Matrix (Fin 2) (Fin 2) ℝ) * N' = (N' : Matrix (Fin 2) (Fin 2) ℝ) * N :=
        congrArg Subtype.val hcomm.eq.symm
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc, e, Matrix.mul_assoc,
        Matrix.mul_assoc, ← Matrix.mul_sub, Matrix.det_mul, N'.det_coe, one_mul]
      exact hdet
    · show (N' * B⁻¹) • B • z = B • (A' * B)⁻¹ • z
      rw [mul_smul, inv_smul_smul, h', _root_.mul_inv_rev, mul_smul, smul_inv_smul]
  refine ⟨B⁻¹, Δ.inv_mem hB, ⟨hKR, fun γ hγ z hz hγz => ?_,
    hturn (j := 1) Δ.one_mem (Δ.inv_mem hB) (by simp) hdet (Or.inr hBK), ?_, fun e => ?_⟩, hdet, F,
    F', fun w => hpF _ (hF w).1 _ (hF w).2, fun w => hpF _ (hF' w).1 _ (hF' w).2,
    hFu 1 1 one_pos (by simp), hFu' 1 (-1) one_pos (by simp), fun w w' hw hw' => ?_⟩
  · obtain ⟨g, hg, e⟩ := hgen γ hγ z hz hγz
    suffices key : ∀ g ∈ Subgroup.closure ({A', B} : Set SL(2, ℝ)),
        ∃ w ∈ Subgroup.closure {N, B⁻¹}, ∀ z : ℍ, g • z = w • z by
      obtain ⟨w, hw, e'⟩ := key g hg
      exact ⟨w, hw, fun z => (e z).trans (e' z)⟩
    intro g hg
    have hNmem : N ∈ Subgroup.closure ({N, B⁻¹} : Set SL(2, ℝ)) :=
      Subgroup.subset_closure (Or.inl rfl)
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · rcases hNA with h' | h'
        · exact ⟨N, hNmem, fun z => (h' z).symm⟩
        · exact ⟨N⁻¹, inv_mem hNmem, fun z => by rw [eq_inv_smul_iff, h', inv_smul_smul]⟩
      · exact ⟨y, inv_mem_iff.1 (Subgroup.subset_closure (Or.inr rfl)), fun z => rfl⟩
    | one => exact ⟨1, one_mem _, fun z => rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨v, hv, ea⟩ := ha
      obtain ⟨w, hw, eb⟩ := hb
      exact ⟨v * w, mul_mem hv hw, fun z => by rw [mul_smul, mul_smul, eb, ea]⟩
    | inv a _ ha =>
      obtain ⟨v, hv, ea⟩ := ha
      exact ⟨v⁻¹, inv_mem hv, fun z => by rw [inv_smul_eq_iff, ea, smul_inv_smul]⟩
  · rcases hNA with h' | h'
    · exact Or.inr (hprod _ (Δ.inv_mem hN) (Commute.refl N).inv_left fun z => by
        rw [inv_smul_eq_iff, h', smul_inv_smul])
    · exact Or.inl (hprod _ hN (Commute.refl N) h')
  · obtain ⟨n, hn⟩ := exists_zpow_of_smul_mem_range hp hc hl hN hNl (Δ.inv_mem hB) (s := 0) (by
      rw [← e]
      exact mem_image_of_mem _ (mem_range_self 0))
    exact hdet.ne (det_commutator_eq_zero_of_zpow hn)
  · rw [eq_inv_smul_iff]
    exact (smul_eq_of_sideLifts hq hB hB0 hB1 hLB hF hF' hx hx' hw hw').symm

end Teichmuller.FurtherTheory
