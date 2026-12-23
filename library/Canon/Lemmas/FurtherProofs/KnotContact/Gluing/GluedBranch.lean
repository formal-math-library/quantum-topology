/-
Discs near buildings with a middle disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchPieces

/-!
# Glued discs near branches

Near a building with a middle disc there are discs with all long necks.  They are normalised near
all discs of the building.

## Main results

* `KnotContact.Gluing.BranchMap.exists_hasBranch`: curves near the maps of a branch have necks.
* `KnotContact.Gluing.IsBranch.exists_forall_hasBranch`: there are discs with all long necks.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc cylinderMaps)

attribute [local instance] decidableEqMiddleParameter

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Fintype ι]
  [DecidableEq ι] {V : Cylinders ν} {N : Phase → Phase} {δ δ₀ : ℝ} {k₀ k₁ n₀ n₁ : ℕ}
  {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν} {e₀ : Fin k₀ → ν}
  {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}

/-- **Curves near the maps of a branch have necks**, of the length of these maps. -/
theorem BranchMap.exists_hasBranch (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T)
    (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) {S : Subgroup ℝˣ} {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ ε' > 0, ∀ᶠ s in atTop, ∀ v q g, (M.piece s).IsNearCurve L N ε' v q g →
      ∀ u : HalfMap, (∀ z : ℍ, u z = g z) → HasBranch N ρ D₀ D₁ E p₀ p S σ ε u s := by
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  have hnear {k n : ℕ} {D : MarkedDisc k n} {c : ν} {e : Fin k → ν}
      (hD : Compactness.IsEndDisc D.target L R V D.point c e D.map) :=
    eventually_norm_sub_lt hD.contDiffOn.1.continuousOn hD.contDiffOn.2 hε
  obtain ⟨η, h0, h1, hi, hη⟩ := ((hnear h.isEndDisc).and ((hnear h.isEndDisc_middle).and
    ((eventually_all.2 fun i => hnear (h.isEndDisc_last i)).and self_mem_nhdsWithin))).exists
  replace hη : 0 < η := hη
  obtain ⟨ε₀, hε₀, hm₀⟩ := hD₀.1.exists_closedPiece_map hη
  obtain ⟨ε₁, hε₁, hm₁⟩ := hD₁.1.exists_openPiece_map hη
  choose εi hεi hmi using fun i => (hE i).1.exists_openPiece_map hη
  obtain ⟨ε₂, hε₂, hclose⟩ := M.exists_relDist_le h hV hN hη η⁻¹
  obtain ⟨r, hr, hform⟩ := M.exists_form_eq_zero h hV hN
  have hle {b : ℝ} (hb : 0 < b) : ∀ᶠ x : ℝ in 𝓝[>] 0, x ≤ b :=
    (eventually_le_nhds hb).filter_mono nhdsWithin_le_nhds
  have hlt {a : ℝ} : ∀ᶠ x : ℝ in 𝓝[>] 0, a * x < ε :=
    (Tendsto.eventually_lt_const hε ((continuous_const.mul continuous_id).tendsto' 0 0
      (mul_zero a))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε', b1, b2, b3, b4, b5, b6, b7, b8, b9, hε'⟩ := ((hle hε₀).and ((hle hε₁).and
    ((eventually_all.2 fun i => hle (hεi i)).and ((hle hε₂).and ((hle hr).and ((hle hρ).and
      ((hle (show (0 : ℝ) < 1 / 4 by norm_num)).and ((hlt (a := D₀.radius)).and
        ((hlt (a := D₁.radius)).and self_mem_nhdsWithin))))))))).exists
  replace hε' : 0 < ε' := hε'
  refine ⟨ε', hε', ?_⟩
  have hexp {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) : ∀ᶠ s in atTop, 2 * f s < Real.exp (-ε⁻¹) :=
    Tendsto.eventually_lt_const (Real.exp_pos _) (by simpa using hf.const_mul 2)
  filter_upwards [hclose, hform, M.eventually_isSmall, eventually_gt_atTop ε⁻¹,
    hexp M.tendsto_scale.1, eventually_all.2 fun i => hexp (M.tendsto_scale.2 i)]
    with s hclose hform ⟨hs, hs'⟩ hsε hl hl' v q g hg u hu
  obtain ⟨θ₀, θ₁, θ', rfl⟩ := exists_eq_branchParameters (δ := δ) hs.1 (fun i => (hs' i).1) q
  have hq z := (hg.norm_part_le z).trans b7
  obtain ⟨x, hx⟩ : ∃ x, x = D₀.point p₀ + D₀.radius * θ₀ (.inl (p₀, 0)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (1 + θ₀ (.inl (p₀, 1))) * M.scale s := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : ι → ℝ, ∀ i, x' i = x + t * (D₁.point (p i) + D₁.radius * θ₁ (p i, 0)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : ι → ℝ, ∀ i, t' i = t * ((1 + θ₁ (p i, 1)) * M.scale' s i) :=
    ⟨_, fun _ => rfl⟩
  have hm := isBranchMotion M.isNest M.isNest_middle M.radius_pos.1 hs hs' hD₀.1 hD₁.1
    (fun i => (hE i).1) (by linarith [M.radius_pos]) (by linarith [M.radius_pos]) hx ht hx' ht' hq
  obtain ⟨c1, c2, c3⟩ := norm_le_of_branchPiece M.isNest M.isNest_middle M.radius_pos.1 hs hs' hD₀.1
    hD₁.1 (fun i => (hE i).1) hε'.le hg.norm_part_le
  obtain ⟨d1, d2, d3⟩ := norm_part_le_of_branchPiece M.isNest M.isNest_middle M.radius_pos.1 hs hs'
    (by norm_num) hq
  obtain ⟨n1, n2, n3⟩ := hclose _ _ _ _ _ _ _ _ _ (hg.mono b4) hm
  obtain ⟨f1, f2, f3⟩ := hform _ b5 _ _ _ _ _ _ _ _ _ hg hm
  have hmov (a b χ : ℝ) : EqOn (fun z => scaleFibre (Real.exp χ) (g (b + Real.exp a * z)))
      (u.moved a b χ) {z | 0 < z.im} := fun z (hz : 0 < z.im) => by
    have h5 : 0 < (b + Real.exp a * z : ℂ).im := by
      rw [Compactness.im_affine]
      exact mul_pos (Real.exp_pos _) hz
    rw [HalfMap.moved, add_comm (_ * z), (u.toComplex_coe ⟨_, h5⟩).trans (hu ⟨_, h5⟩)]
    rfl
  have hθ₀ (j) : |θ₀ j| ≤ ε' := (norm_le_pi_norm θ₀ j).trans c1
  have hθ₁ (j) : |θ₁ j| ≤ ε' := (norm_le_pi_norm θ₁ j).trans c2
  have ht0 : 0 < t ∧ t < Real.exp (-ε⁻¹) := by
    have h1 := abs_le.1 (hθ₀ (.inl (p₀, 1)))
    rw [ht]
    exact ⟨mul_pos (by linarith) hs.1,
      (mul_le_mul_of_nonneg_right (by linarith) hs.1.le).trans_lt hl⟩
  have ht1 i : 0 < (1 + θ₁ (p i, 1)) * M.scale' s i ∧
      (1 + θ₁ (p i, 1)) * M.scale' s i < Real.exp (-ε⁻¹) := by
    have h1 := abs_le.1 (hθ₁ (p i, 1))
    exact ⟨mul_pos (by linarith) (hs' i).1,
      (mul_le_mul_of_nonneg_right (by linarith) (hs' i).1.le).trans_lt (hl' i)⟩
  have ht1' i : 0 < t' i := by
    rw [ht']
    exact mul_pos ht0.1 (ht1 i).1
  refine ⟨0, 0, 0, Real.log t, x, fun i => Real.log (t' i), x', {
    inv_lt := hsε
    eq_zero := fun _ => rfl
    isNormal := ?_
    isNormal_middle := ?_
    isNormal_last := fun i => ?_
    near_middle := ⟨?_, ?_⟩
    near_last := fun i => ⟨?_, ?_⟩ }⟩
  · obtain ⟨w, hw, hw'⟩ := f1
    have h2 : D₀.IsNormal N ρ ε g :=
      ⟨h0 g _ (hD₀.1.isMotion_closedPiece.bijOn _ d1).surjOn (hm₀ _ (c1.trans b1)) n1, w,
        fun j z hz => ⟨(hw j z hz).1.trans b6, (hw j z hz).2⟩, hw'⟩
    refine h2.congr hD₀.1 hε fun z hz => ?_
    rw [← hmov _ _ _ hz]
    simp [scaleFibre]
  · obtain ⟨w, hw, hw'⟩ := f2
    have h2 : D₁.IsNormal N ρ ε fun z => scaleFibre (Real.exp (σ * s)) (g (x + t * z)) :=
      ⟨h1 _ _ (hD₁.1.isMotion_openPiece.bijOn _ d2).surjOn (hm₁ _ (c2.trans b2)) n2, w,
        fun j z hz => ⟨(hw j z hz).1.trans b6, (hw j z hz).2⟩, hw'⟩
    refine h2.congr hD₁.1 hε fun z hz => ?_
    rw [← hmov _ _ _ hz, Real.exp_log ht0.1, zero_add]
  · obtain ⟨w, hw, hw'⟩ := f3 i
    have h2 : (E i).IsNormal N ρ ε fun z => g (x' i + t' i * z) :=
      ⟨hi i _ _ ((hE i).1.isMotion_openPiece.bijOn _ (d3 i)).surjOn (hmi i _ ((c3 i).trans (b3 i)))
        (n3 i), w, fun j z hz => ⟨(hw j z hz).1.trans b6, (hw j z hz).2⟩, hw'⟩
    refine h2.congr (hE i).1 hε fun z hz => ?_
    rw [← hmov _ _ _ hz, Real.exp_log (ht1' i)]
    simp [scaleFibre]
  · rw [sub_zero]
    exact (Real.log_lt_iff_lt_exp ht0.1).2 ht0.2
  · have h2 : Real.exp (-0) * (x - 0) - D₀.point p₀ = D₀.radius * θ₀ (.inl (p₀, 0)) := by
      rw [neg_zero, Real.exp_zero, hx]
      ring
    rw [h2, abs_mul, abs_of_pos hD₀.1.radius_pos]
    exact (mul_le_mul_of_nonneg_left (hθ₀ _) hD₀.1.radius_pos.le).trans_lt b8
  · rw [ht', Real.log_mul ht0.1.ne' (ht1 i).1.ne', add_sub_cancel_left]
    exact (Real.log_lt_iff_lt_exp (ht1 i).1).2 (ht1 i).2
  · have h2 : Real.exp (-Real.log t) * (x' i - x) - D₁.point (p i) = D₁.radius * θ₁ (p i, 0) := by
      rw [Real.exp_neg, Real.exp_log ht0.1, hx', add_sub_cancel_left,
        inv_mul_cancel_left₀ ht0.1.ne', add_sub_cancel_left]
    rw [h2, abs_mul, abs_of_pos hD₁.1.radius_pos]
    exact (mul_le_mul_of_nonneg_left (hθ₁ _) hD₁.1.radius_pos.le).trans_lt b9

omit [Fintype ι] [DecidableEq ι] in
/-- **There are discs with all long necks** near a branch. -/
theorem IsBranch.exists_forall_hasBranch [Finite ι]
    (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T) (hG : IsGluingSetting 𝒯 L R V N δ) {K : ℕ}
    {e : Fin K → ν} (j : Fin K ≃ BranchIndex p₀ p k')
    (he : ∀ x, e x = branchEnds p₀ p e₀ e₁ e' (j x)) (hj : ∀ x y, x < y →
      branchLevel p₀ p k' (j x) < branchLevel p₀ p k' (j y) ∨
        branchLevel p₀ p k' (j x) = branchLevel p₀ p k' (j y) ∧
          branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j y))
    (S : Subgroup ℝˣ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ u : ℝ → HalfMap, ∀ ε > 0, ∀ᶠ s in atTop,
      u s ∈ cylinderMaps T L R V c e ∧ HasBranch N ρ D₀ D₁ E p₀ p S σ ε (u s) s := by
  classical
  have := Fintype.ofFinite ι
  have hV := hG.toIsSetting
  obtain ⟨δ', hδ', ⟨M⟩⟩ := h.exists_branchMap hG
  obtain ⟨_, C, B, hF⟩ := M.exists_isFramed
  obtain ⟨ε₁, hε₁, hdisc⟩ := M.exists_isEndDisc h hG j hj
  obtain rfl : e = _ := funext he
  obtain ⟨u, hu⟩ := exists_forall_eventually (β := HalfMap) (P := fun ε s u => 0 < ε ∧
    u ∈ cylinderMaps T L R V c (fun x => branchEnds p₀ p e₀ e₁ e' (j x)) ∧
      HasBranch N ρ D₀ D₁ E p₀ p S σ ε u s)
    (fun ε ε' s u hε hu => ⟨hu.1.trans_le hε, hu.2.1, hu.2.2.mono hu.1 hε⟩) fun ε hε => by
      obtain ⟨ε₂, hε₂, hneck⟩ := M.exists_hasBranch h hV hG.isRetraction (S := S) hρ hε
      obtain ⟨s₀, hs₀, hcurve⟩ := exists_isNearCurve (U := BranchParameter k₀ k₁ k')
        (Q := Fin n₀ ⊕ Σ _ : Unit, Fin n₁ ⊕ Σ i, Fin (n' i)) hV.isFamily hV.isLagrangianCone
          hG.isRetraction _ C B hδ'.1.le (lt_min hε₁ hε₂)
      filter_upwards [hF, M.defect_le s₀ hs₀, hdisc, hneck] with s h1 h2 h3 h4
      obtain ⟨v, q, g, hg⟩ := hcurve _ h1 (Piece.mem_marks_glue.2 (.inl
        ⟨Finset.mem_insert_self _ _, fun i h2 => by simpa using congrArg Complex.im h2⟩)) h2
      obtain ⟨a, ha, hga⟩ := h3 v q g (hg.mono (min_le_left _ _))
      let u : HalfMap := ⟨fun z => g z,
        hga.contDiffOn.1.continuousOn.comp_continuous continuous_coe fun z => z.im_pos⟩
      exact ⟨u, hε, ⟨a, g, ha, hga, fun _ => rfl⟩,
        h4 v q g (hg.mono (min_le_right _ _)) u fun _ => rfl⟩
  exact ⟨u, fun ε hε => (hu ε hε).mono fun s hs => hs.2⟩

end KnotContact.Gluing

end
