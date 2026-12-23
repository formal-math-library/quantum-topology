/-
Discs near a building of framed discs are determined by the length of the neck.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearStar
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearbyDiscs

/-!
# Uniqueness near a building

Discs that converge to a building of framed discs, and on which the equations of these discs are
zero, are pairs along the glued maps on which the added equations are zero.  There is one such pair
for each length of the neck.

## Main results

* `KnotContact.Gluing.IsStar.exists_form_eq_zero`: the pairs.
* `KnotContact.Gluing.StarMap.eventually_eq`: the uniqueness.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc TendstoStar relDist)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Fintype ι] [DecidableEq ι]
  {V : Cylinders ν} {N : Phase → Phase} {δ δ₀ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- Structures that agree at a point have the same charts there. -/
theorem nearby_congr {J J' : Phase → Phase →L[ℝ] Phase} {x : Phase} (h : J x = J' x) (v : Vec) :
    nearby N J x v = nearby N J' x v := by
  rw [nearby, nearby, complexFrame, complexFrame, h]

/-- The added equations are zero on the pairs of normalised discs near a building. -/
theorem IsStar.exists_form_eq_zero (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀)
    (M : StarMap 𝒯 L N V δ δ₀ D E p e T) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∃ r₀ > 0, ∀ ρ ≤ r₀, ∀ (s : ℕ → ℝ) (u : ℕ → ℂ → Phase) (a : ℕ → StarIndex p k' → ℝ)
      (q t r : ℕ → Fin k → ℝ), Tendsto s atTop atTop →
      (∀ m, IsEndDisc (T (s m)) L R V (a m) c (starEnds p e e') (u m)) →
      TendstoStar (source p k') (range p) a u D.point D.map (starPoint p E) (lowerMap p E) q t
        (fun m _ => Real.exp (s m)) r →
      (∀ᶠ m in atTop, D.IsNormal N ρ ρ (u m) ∧ ∀ i, (E i).IsNormal N ρ ρ fun z =>
        scaleFibre (Real.exp (s m)) (u m (q m (p i) + t m (p i) * z))) →
      ∀ᶠ m in atTop, ∃ (v : ℂ → Vec) (Θ : StarParameter k k' → ℝ),
        let P := starPiece D E p δ (M.scale (s m)) (T (s m)) (M.map (s m))
        IsNearby N (T (s m)).acs P.marks (endWeight P.marks δ δ) (M.map (s m)) P.motion ρ₁ v Θ ∧
          (∀ z ∈ upperHalf \ P.marks,
            nearby N (T (s m)).acs (M.map (s m) z) (v z) = u m (P.motion.map Θ z)) ∧
          ∀ j, ((P.form j).sum fun z ℓ => ℓ (v z)) = 0 := by
  obtain ⟨n₁, C, M₁, hF⟩ := M.exists_isFramed
  obtain ⟨r₀, hr₀, K, hK, hchart⟩ := hN.exists_chart hV.isFamily hV.isLagrangianCone C
  refine ⟨r₀, hr₀, fun ρ hρ s u a q t r hs hu hstar hnorm => ?_⟩
  have e1 : ∀ᶠ m in atTop, ∀ i, √(M.scale (s m) i) * (M.size + 1) < min 1 M.radius :=
    eventually_all.2 fun i => Tendsto.eventually_lt_const (lt_min one_pos M.radius_pos.1)
      (by simpa using (((M.tendsto_scale i).comp hs).sqrt).mul_const (M.size + 1))
  filter_upwards [h.eventually_isNearby hV hN hδ hδ₀ hr M hs hu hstar (lt_min hρ₁ hr₀),
    hs.eventually hF, hs.eventually (M.isGluedMap 1 one_pos), hnorm, e1]
    with m ⟨v, Θ, hv, hvu, hD, hE⟩ hF hM hnorm e1
  refine ⟨v, Θ, hv.mono (min_le_left _ _), hvu, ?_⟩
  have hself (x : Phase) : relDist x x = 0 := by simp [relDist]
  have hself' (x : Phase) : relDist x x ≤ 1 / 2 := by norm_num [hself]
  have hinj {T' : Target} (hT' : T' ∈ 𝒯) {x : Phase} (hx : x.2 ≠ 0) (hxC : ‖x.1‖ ≤ C) {v w : Vec}
      (hv : ‖v‖ ≤ r₀) (hw : ‖w‖ ≤ r₀) (hvw : nearby N T'.acs x v = nearby N T'.acs x w) :
      v = w := by
    have h1 := ((hchart T' hT' x hx hxC).2.1 v w hv hw).1
    rw [hvw, hself, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have hpos {z : ℂ} (hz : 0 < z.im) :
      z ∈ upperHalf \ (starPiece D E p δ (M.scale (s m)) (T (s m)) (M.map (s m))).marks :=
    ⟨hz.le, fun h1 => (hF.isAdmissible.isMarking.2 z h1).not_gt hz⟩
  have hpos' {k n : ℕ} {D : MarkedDisc k n} {z : ℂ} (hz : 0 < z.im) : z ∈ upperHalf \ D.marks :=
    ⟨hz.le, fun h1 => by
      obtain h2 | ⟨j, rfl⟩ := MarkedDisc.im_neg_or_eq_of_mem_marks h1
      · exact h2.not_gt hz
      · exact hz.ne' (Complex.ofReal_im _)⟩
  have hΛ : 0 < M.margin := one_pos.trans M.one_lt_margin
  have hsize (i : ι) : 0 ≤ M.size := (abs_nonneg _).trans (M.isNest.abs_le i)
  rintro (j | ⟨i, j⟩)
  · obtain ⟨-, w, hw, hw0⟩ := hnorm.1
    refine Eq.trans (Finsupp.sum_congr fun z hz => ?_) (hw0 j)
    obtain ⟨hz0, -⟩ := h.isSpread.1.form_mem j z hz
    have hfar (i : ι) := M.isNest.le_form i j z hz
    have h1 : M.map (s m) z = D.map z := hM.eq_outer z hfar
    have h2 := hM.agree_outer z ⟨hpos' hz0, fun i => ?_⟩ (D.map z) (hself' _)
    · have h3 := hvu z (hpos hz0)
      rw [hD j z hz, ← (hw j z hz).2, nearby_congr (J := D.target.acs) h2, ← h1] at h3
      exact congrArg _ (hinj (h.mem _) (hF.isBoundedMap.fibre_ne_zero z (hpos hz0))
        (hF.isBoundedMap.norm_le z (hpos hz0))
        ((hv.norm_le z (hpos hz0)).trans (min_le_right _ _)) ((hw j z hz).1.trans hρ) h3)
    · refine lt_of_lt_of_le ?_ (hfar i)
      have h3 := (e1 i).trans_le (min_le_right _ _)
      have h4 : √(M.scale (s m) i) ≤ √(M.scale (s m) i) * (M.size + 1) :=
        le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith [hsize i])
      exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 hΛ.le))).trans_lt (h4.trans_lt h3)
  · obtain ⟨-, w, hw, hw0⟩ := hnorm.2 i
    have hl := M.scale_pos (s m) i
    have hl' : (M.scale (s m) i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    have hc := Real.exp_pos (-s m)
    have key : ∀ z ∈ ((E i).form j).support, v (M.scale (s m) i * z + D.point (p i)) = w z := by
      intro z hz
      obtain ⟨hz0, -⟩ := (h.isSpread_lower i).1.form_mem j z hz
      have hz1 : 0 < (M.scale (s m) i * z + D.point (p i) : ℂ).im := by
        simpa using mul_pos hl hz0
      have hzC := M.isNest.form_le i j z hz
      obtain ⟨_, _, _, hE₀⟩ := h.isFramed_lower i
      have hx : ((E i).map z).2 ≠ 0 := hE₀.isBoundedMap.fibre_ne_zero z (hpos' hz0)
      have h1 : M.map (s m) (M.scale (s m) i * z + D.point (p i)) =
          scaleFibre (Real.exp (-s m)) ((E i).map z) := by
        rw [add_comm]
        exact hM.eq_inner i z hzC
      have hT := hV.isFamily.scale_mem (T (s m)) (h.mem _) _ hc
      have hn : ‖(M.map (s m) (M.scale (s m) i * z + D.point (p i))).1‖ ≤ C :=
        hF.isBoundedMap.norm_le _ (hpos hz1)
      rw [h1] at hn
      have hv1 := (hv.norm_le _ (hpos hz1)).trans (min_le_right _ _)
      have h2 := hM.agree_inner i z ⟨hpos' hz0, ?_⟩ ((E i).map z) (hself' _)
      · have h3 := hvu _ (hpos hz1)
        rw [h1, nearby_scaleFibre hN hc hx ((hchart _ hT _ hx hn).1 _ hv1).1] at h3
        refine hinj hT hx hn hv1 ((hw j z hz).1.trans hρ) ?_
        rw [← nearby_congr (J := (E i).target.acs) h2 (w z), (hw j z hz).2]
        beta_reduce
        rw [← hE i j z hz, add_comm (D.point (p i) : ℂ), ← h3, Real.exp_neg]
        exact (scaleFibre_scaleFibre_inv (Real.exp_pos _).ne' _).symm
      · refine lt_of_le_of_lt ?_ (Real.one_lt_exp_iff.2 hΛ)
        refine le_trans ?_ ((e1 i).le.trans (min_le_left _ _))
        exact mul_le_mul_of_nonneg_left (hzC.trans (le_add_of_nonneg_right zero_le_one))
          (Real.sqrt_nonneg _)
    refine (Finsupp.sum_smul_index' (by simp)).trans ?_
    rw [Finsupp.sum_mapDomain_index_inj fun a b hab => by simpa [hl'] using hab]
    have h1 : (((E i).form j).sum fun z ℓ => (M.scale (s m) i ^ δ)⁻¹ * ℓ (w z)) = 0 := by
      rw [Finsupp.sum, ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (hw0 j)
    refine Eq.trans (Finsupp.sum_congr fun z hz => ?_) h1
    rw [key z hz]
    rfl

/-- **There is one disc near a glued map** for each long neck. -/
theorem StarMap.eventually_eq (M : StarMap 𝒯 L N V δ δ₀ D E p e T)
    (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N)
    (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ (s : ℕ → ℝ) (u : Bool → ℕ → ℂ → Phase) (a : Bool → ℕ → StarIndex p k' → ℝ)
      (q t r : Bool → ℕ → Fin k → ℝ), Tendsto s atTop atTop →
      (∀ b m, IsEndDisc (T (s m)) L R V (a b m) c (starEnds p e e') (u b m)) →
      (∀ b, TendstoStar (source p k') (range p) (a b) (u b) D.point D.map (starPoint p E)
        (lowerMap p E) (q b) (t b) (fun m _ => Real.exp (s m)) (r b)) →
      (∀ b, ∀ᶠ m in atTop, D.IsNormal N ρ ρ (u b m) ∧ ∀ i, (E i).IsNormal N ρ ρ fun z =>
        scaleFibre (Real.exp (s m)) (u b m (q b m (p i) + t b m (p i) * z))) →
      ∀ᶠ m in atTop, ∀ z : ℂ, 0 < z.im → u true m z = u false m z := by
  obtain ⟨n₁, C, M₁, hF⟩ := M.exists_isFramed
  obtain ⟨ρ₁, hρ₁, s₁, hs₁, _, hfam⟩ := exists_family (U := StarParameter k k')
    (Q := Fin n ⊕ Σ i, Fin (n' i)) hV.isFamily hV.isLagrangianCone hN n₁
      (by positivity : 0 < (2 * (1 + ‖-Complex.I‖))⁻¹ ^ δ) C M₁
  obtain ⟨r₀, hr₀, heq⟩ := h.exists_form_eq_zero hV hN hδ hδ₀ hr M
    (lt_min hρ₁ (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [Ioc_mem_nhdsGT hr₀] with ρ hρ s u a q t r hs hu hstar hnorm
  have h1 (b : Bool) := heq ρ hρ.2 s (u b) (a b) (q b) (t b) (r b) hs (hu b) (hstar b) (hnorm b)
  filter_upwards [h1 true, h1 false, hs.eventually hF, hs.eventually (M.defect_le s₁ hs₁)]
    with m ⟨v, Θ, hv, hvu, hv0⟩ ⟨v', Θ', hv', hvu', hv0'⟩ hF hdef z hz
  set P := starPiece D E p δ (M.scale (s m)) (T (s m)) (M.map (s m))
  have hI : -Complex.I ∈ P.marks := Piece.mem_marks_glue.2 (.inl ⟨Finset.mem_insert_self _ _,
    fun i h2 => by simpa using congrArg Complex.im h2⟩)
  obtain ⟨w, q₀, hw, -⟩ := hfam (T (s m)) (h.mem _) P.marks P.punctures (endWeight P.marks δ δ)
    (M.map (s m)) P.motion P.form hF.isAdmissible hF.isInvertible hF.isBoundedMap
    (fun z hz => le_endWeight hI hδ.le hz.2) hF.isMotion (fun a ha => Piece.mem_punctures.2 ha)
    hF.norm_part_le hF.eLpNorm_part_le hdef
  obtain ⟨-, -, huniq, -⟩ := hw 0 (by simpa using hs₁.le)
  obtain ⟨h2, rfl⟩ := huniq v Θ (hv.mono (min_le_left _ _)) hv0
  obtain ⟨h3, rfl⟩ := huniq v' Θ' (hv'.mono (min_le_left _ _)) hv0'
  have hsmall : P.motion.IsSmall (q₀ 0) := fun z => (hv.norm_part_le z).trans (min_le_right _ _)
  obtain ⟨z', hz', rfl⟩ := (hF.isMotion.bijOn _ hsmall).surjOn hz.le
  have hzP : z' ∉ P.marks := fun h4 => by
    have h5 : z'.im = 0 := le_antisymm (hF.isAdmissible.isMarking.2 z' h4) hz'
    have h6 : ((z'.re : ℝ) : ℂ) = z' := Complex.ext rfl h5.symm
    exact hz.ne' (h6 ▸ hF.isMotion.im_eq_zero _ hsmall z'.re)
  rw [← hvu z' ⟨hz', hzP⟩, ← hvu' z' ⟨hz', hzP⟩, h2 ⟨hz', hzP⟩, h3 ⟨hz', hzP⟩]

end KnotContact.Gluing
