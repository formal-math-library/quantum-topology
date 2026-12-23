/-
The ends of maps near buildings with a middle disc, and discs near these maps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscNests

/-!
# The ends of maps near branches

A map near a branch tends to the cylinders of its discs at the punctures that remain, with their
actions for the target.  So the curves near it are discs.

## Main results

* `KnotContact.Gluing.mem_punctures_branchPiece`: the punctures of a map near a branch.
* `KnotContact.Gluing.BranchMap.eventually_hasEndAt`: its ends.
* `KnotContact.Gluing.BranchMap.exists_level`: the discs that see its points.
* `KnotContact.Gluing.BranchMap.exists_isEndDisc`: the curves near it are discs.
-/

open Set Filter Topology Metric Bornology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsConfined IsEndDisc relDist)

attribute [local instance] decidableEqMiddleParameter

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Fintype ι]
  [DecidableEq ι] {V : Cylinders ν} {N : Phase → Phase} {δ δ₀ : ℝ} {k₀ k₁ n₀ n₁ : ℕ}
  {k' n' : ι → ℕ} {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν} {e₀ : Fin k₀ → ν}
  {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target}

/-- The punctures of a map near a branch. -/
theorem mem_punctures_branchPiece {l : ℝ} {lam : ι → ℝ} {v u : ℂ → Phase}
    (h₀ : Function.Injective D₀.point) (h₁ : Function.Injective D₁.point) (hl : 0 < l)
    (hlam : ∀ i, 0 < lam i) {b : ℝ} : b ∈ (branchPiece D₀ D₁ E p₀ p δ l lam T v u).punctures ↔
      ∃ j, branchMark D₀ D₁ E p₀ p l lam j = b := by
  have h2 : (branchPiece D₀ D₁ E p₀ p δ l lam T v u).punctures = _ :=
    Piece.punctures_glue (P₀ := D₀.closedPiece) (P := fun _ : Unit => middlePiece D₁ E p δ lam T v)
      (x := fun _ => D₀.point p₀) fun _ => hl
  have h3 : (middlePiece D₁ E p δ lam T v).punctures = _ := Piece.punctures_glue
    (P₀ := D₁.openPiece) (P := fun i => (E i).openPiece) (x := fun i => D₁.point (p i)) hlam
  have hD {k n : ℕ} {D : MarkedDisc k n} {b : ℝ} :
      b ∈ D.closedPiece.punctures ↔ ∃ j, D.point j = b :=
    Piece.mem_punctures.trans MarkedDisc.ofReal_mem_marks
  have hD' {k n : ℕ} {D : MarkedDisc k n} {b : ℝ} :
      b ∈ D.openPiece.punctures ↔ ∃ j, D.point j = b :=
    Piece.mem_punctures.trans MarkedDisc.ofReal_mem_marks
  rw [h2]
  simp only [h3, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and, hD, hD', not_exists]
  constructor
  · rintro (⟨⟨j, rfl⟩, hj⟩ | ⟨-, -, ⟨⟨j, rfl⟩, hj⟩ | ⟨i, -, ⟨j, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨.inl ⟨j, fun h => hj () (by rw [h])⟩, rfl⟩
    · exact ⟨.inr (.inl ⟨j, fun ⟨i, hi⟩ => hj i (by rw [hi])⟩), rfl⟩
    · exact ⟨.inr (.inr ⟨i, j⟩), rfl⟩
  · rintro ⟨j | j | ⟨i, j⟩, rfl⟩
    · exact .inl ⟨⟨j, rfl⟩, fun _ h => j.2 (h₀ h.symm)⟩
    · exact .inr ⟨(), _, .inl ⟨⟨j, rfl⟩, fun i h => j.2 ⟨i, h₁ h⟩⟩, rfl⟩
    · exact .inr ⟨(), _, .inr ⟨i, _, ⟨j, rfl⟩, rfl⟩, rfl⟩

/-- Where the targets agree the weights do. -/
theorem _root_.KnotContact.Compactness.Target.IsSame.eventually_weight_eq {T T' : Target}
    (h : T.IsSame T') {l : Filter ℂ} {f : ℂ → Phase} (hf : ∀ᶠ z in l, (f z).2 ≠ 0) :
    ∀ᶠ z in l, ∀ y, relDist y (f z) ≤ 1 / 2 → T.weight y = T'.weight y :=
  hf.mono fun _ hz _ hy => h.2 (norm_pos_iff.1 ((half_norm_le hz hy).1.trans_lt'
    (mul_pos one_half_pos (norm_pos_iff.2 hz))))

/-- The covectors of a disc are not zero near a puncture. -/
theorem MarkedDisc.eventually_ne_zero {k n : ℕ} {D : MarkedDisc k n} {c : ν} {e : Fin k → ν}
    (h : IsEndDisc D.target L R V D.point c e D.map) (hV : IsSetting 𝒯 L R V)
    (hT : D.target ∈ 𝒯) (j : Fin k) :
    ∀ᶠ z in 𝓝[upperHalf \ {(D.point j : ℂ)}] (D.point j : ℂ), (D.map z).2 ≠ 0 := by
  obtain ⟨C, hC⟩ := h.exists_isBoundedMap hV hT
  rw [← nhdsWithin_sdiff_finset (D.point_mem_marks j)]
  exact eventually_nhdsWithin_of_forall hC.fibre_ne_zero

variable (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T)
  (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
include h

/-- **The ends of the maps near a branch** are those of its discs. -/
theorem BranchMap.eventually_hasEndAt (hG : IsGluingSetting 𝒯 L R V N δ₀) : ∀ᶠ s in atTop,
    (∀ j, HasEndAt 𝒯 L R V T (branchEnds p₀ p e₀ e₁ e' j)
      (branchMark D₀ D₁ E p₀ p (M.scale s) (M.scale' s) j) (M.map s)) ∧
    HasEndAtTop 𝒯 L R V T c (M.map s) := by
  have hV := hG.toIsSetting
  obtain ⟨κ, hκ⟩ := hG.exists_isConicMap hG.exists_exponent
  obtain ⟨hT, hT₀, hT₁, hT'⟩ := h.mem
  filter_upwards [M.eventually_eq (M.size + 1)] with s hM
  obtain ⟨hl, hl'⟩ := M.scale_pos s
  have hr := M.radius_pos.1
  have hone (y : Phase) : scaleFibre 1 y = y := by simp [scaleFibre]
  have hapart {a b z : ℂ} (h1 : 3 * M.radius ≤ ‖a - b‖) (h2 : ‖z - a‖ < M.radius) :
      M.radius ≤ ‖z - b‖ := by
    have h3 := _root_.norm_sub_le (z - b) (z - a)
    rw [sub_sub_sub_cancel_left] at h3
    linarith
  -- points near a puncture, in the coordinates of a disc
  have hball (a x d : ℝ) : ∀ᶠ z : ℂ in 𝓝[upperHalf \ {(x : ℂ)}] (x : ℂ),
      ‖(a + d * (z - x) : ℂ) - a‖ < M.radius ∧
        ∀ C, ‖(a : ℂ)‖ ≤ C → ‖(a + d * (z - x) : ℂ)‖ ≤ C + 1 := by
    have h1 : Tendsto (fun z : ℂ => (a + d * (z - x) : ℂ)) (𝓝 (x : ℂ)) (𝓝 (a : ℂ)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [h1.eventually (ball_mem_nhds _ (lt_min hr one_pos))] with z hz
    have h1 := lt_min_iff.1 (mem_ball_iff_norm.1 hz)
    exact ⟨h1.1, fun C hC => by linarith [norm_le_insert' (a + d * (z - x) : ℂ) a]⟩
  refine ⟨?_, ?_⟩
  · rintro (j | j | ⟨i, m⟩)
    · refine h.isEndDisc.hasEndAt hV hT₀ j one_pos one_pos ?_ ?_
      · filter_upwards [hball (D₀.point j) (D₀.point j) 1] with z hz
        have h1 := hM.1 z (hapart (M.isNest.apart () _ (D₀.point_mem_marks j) fun h1 =>
          j.2 (h.strictMono.1.injective (Complex.ofReal_injective h1))) (by simpa using hz.1))
        simpa [scaleFibre, branchMark] using h1
      · refine Target.IsSame.eventually_weight_eq ?_ (MarkedDisc.eventually_ne_zero h.isEndDisc hV
          hT₀ j)
        rw [Target.scale_one]
        exact h.isSame.1
    · refine h.isEndDisc_middle.hasEndAt hV hT₁ j (Real.exp_pos (-(σ * s))) (inv_pos.2 hl) ?_ ?_
      · filter_upwards [hball (D₁.point j) _ (M.scale s)⁻¹] with z hz
        rw [← hM.2.1 _ (hz.2 _ (M.isNest.norm_le_marks () _ (D₁.point_mem_marks j))) fun i =>
          hapart (M.isNest_middle.apart i _ (D₁.point_mem_marks j) fun h1 =>
            j.2 ⟨i, (h.strictMono.2.1.injective (Complex.ofReal_injective h1)).symm⟩) hz.1]
        congr 1
        have h3 : (M.scale s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
        simp only [branchMark, Sum.elim_inr, Sum.elim_inl]
        push_cast
        field_simp
        ring
      · obtain ⟨b, hb0, hb, hTb⟩ := h.isBelow
        obtain ⟨t, ht, h1⟩ := h.isEndDisc_middle.exists_end j
        refine hTb.eventually_weight_eq hb0
          (MarkedDisc.eventually_ne_zero h.isEndDisc_middle hV hT₁ j) ?_ (σ * s)
        exact hb.imp_right fun h2 => (hκ _).2.tendsto_norm_zero ht
          (pos_of_mul_pos_left (hκ _).1 (h2.2 j j.2).le) h1
    · refine (h.isEndDisc_last i).hasEndAt hV (hT' i) m one_pos
        (inv_pos.2 (mul_pos hl (hl' i))) ?_ ?_
      · filter_upwards [hball ((E i).point m) _ (M.scale s * M.scale' s i)⁻¹] with z hz
        rw [hone, ← hM.2.2 i _ (hz.2 _
          (M.isNest_middle.norm_le_marks i _ ((E i).point_mem_marks m)))]
        congr 1
        have h3 : (M.scale s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
        have h4 : (M.scale' s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hl' i).ne'
        simp only [branchMark, Sum.elim_inr]
        push_cast
        field_simp
        ring
      · refine Target.IsSame.eventually_weight_eq ?_ (MarkedDisc.eventually_ne_zero
          (h.isEndDisc_last i) hV (hT' i) m)
        rw [Target.scale_one]
        exact h.isSame.2 i
  · refine h.isEndDisc.hasEndAtTop hT₀ ?_ ?_
    · have h2 : ∀ᶠ z : ℂ in cobounded ℂ, M.radius ≤ ‖z - D₀.point p₀‖ :=
        (tendsto_norm_cobounded_atTop.comp
          (tendsto_sub_const_cobounded (D₀.point p₀ : ℂ))).eventually_ge_atTop _
      filter_upwards [mem_inf_of_left h2] with z hz using hM.1 z hz
    · obtain ⟨C, hC⟩ := h.isEndDisc.exists_isBoundedMap hV hT₀
      refine h.isSame.1.eventually_weight_eq ?_
      filter_upwards [mem_inf_of_right (mem_principal_self upperHalf), mem_inf_of_left
        (isBounded_def.1 D₀.marks.finite_toSet.isBounded)] with z hz hz'
      exact hC.fibre_ne_zero z ⟨hz, hz'⟩

/-- **Each point is seen by one disc** of a branch, up to half of the necks. -/
theorem BranchMap.exists_level (s : ℝ) {z : ℂ} (hz : z ∈ upperHalf \ (M.piece s).marks) :
    z ∈ upperHalf \ D₀.marks ∧ Real.exp (-M.margin) * √(M.scale s) < ‖z - D₀.point p₀‖ ∨
    (∃ w ∈ upperHalf \ D₁.marks, z = D₀.point p₀ + M.scale s * w ∧
      √(M.scale s) * ‖w‖ ≤ Real.exp (-M.margin) ∧
        ∀ i, Real.exp (-M.margin) * √(M.scale' s i) < ‖w - D₁.point (p i)‖) ∨
    ∃ i, ∃ w ∈ upperHalf \ (E i).marks,
      z = D₀.point p₀ + M.scale s * (D₁.point (p i) + M.scale' s i * w) ∧
        √(M.scale' s i) * ‖w‖ ≤ Real.exp (-M.margin) := by
  have hmem {k n : ℕ} {D : MarkedDisc k n} {z : ℂ} (hz : z ∈ upperHalf)
      (hzD : ∀ j, z ≠ D.point j) : z ∈ upperHalf \ D.marks := ⟨hz, fun h1 =>
    (MarkedDisc.im_neg_or_eq_of_mem_marks h1).elim (not_lt.2 hz) fun ⟨j, hj⟩ => hzD j hj⟩
  have hin {l : ℝ} (hl : 0 < l) {x : ℝ} {z : ℂ} (hz : z ∈ upperHalf)
      (hzx : ‖z - x‖ ≤ Real.exp (-M.margin) * √l) :
      ∃ y ∈ upperHalf, z = x + l * y ∧ √l * ‖y‖ ≤ Real.exp (-M.margin) := by
    obtain ⟨y, hy, rfl⟩ := Compactness.exists_affine_eq hl x hz
    refine ⟨y, hy, rfl, le_of_mul_le_mul_left ?_ (Real.sqrt_pos.2 hl)⟩
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hl.le] at hzx
    rwa [← mul_assoc, Real.mul_self_sqrt hl.le, mul_comm √l]
  obtain ⟨hl, hl'⟩ := M.scale_pos s
  have hmark (j) : z ≠ branchMark D₀ D₁ E p₀ p (M.scale s) (M.scale' s) j := fun hj =>
    hz.2 (hj ▸ Piece.mem_punctures.1 ((mem_punctures_branchPiece h.strictMono.1.injective
      h.strictMono.2.1.injective hl hl').2 ⟨j, rfl⟩))
  have hself {l a : ℝ} {w : ℂ} (hw : Real.exp (-M.margin) * √l < ‖w - a‖) : w ≠ a := fun h1 => by
    rw [h1, sub_self, norm_zero] at hw
    exact hw.not_ge (by positivity)
  by_cases h0 : Real.exp (-M.margin) * √(M.scale s) < ‖z - D₀.point p₀‖
  · refine .inl ⟨hmem hz.1 fun j => ?_, h0⟩
    obtain rfl | hj := eq_or_ne j p₀
    · exact hself h0
    · exact hmark (.inl ⟨j, hj⟩)
  obtain ⟨y, hy, rfl, hyΛ⟩ := hin hl hz.1 (not_lt.1 h0)
  by_cases h1 : ∀ i, Real.exp (-M.margin) * √(M.scale' s i) < ‖y - D₁.point (p i)‖
  · refine .inr (.inl ⟨y, hmem hy fun j => ?_, rfl, hyΛ, h1⟩)
    by_cases hj : j ∈ range p
    · obtain ⟨i, rfl⟩ := hj
      exact hself (h1 i)
    · rintro rfl
      exact hmark (.inr (.inl ⟨j, hj⟩)) (by simp [branchMark])
  push Not at h1
  obtain ⟨i, hi⟩ := h1
  obtain ⟨y', hy', rfl, hyΛ'⟩ := hin (hl' i) hy hi
  refine .inr (.inr ⟨i, y', hmem hy' fun j hj => hmark (.inr (.inr ⟨i, j⟩)) ?_, rfl, hyΛ'⟩)
  rw [hj]
  simp [branchMark]

/-- The points of the maps near a branch are near those of its discs. -/
theorem BranchMap.eventually_norm_fst_le (hV : IsSetting 𝒯 L R V) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s in atTop, ∀ z ∈ upperHalf \ (M.piece s).marks, ‖(M.map s z).1‖ ≤ R + η := by
  have key {k n : ℕ} {D : MarkedDisc k n} {c : ν} {e : Fin k → ν}
      (hD : IsEndDisc D.target L R V D.point c e D.map) {z : ℂ} (hz : z ∈ upperHalf \ D.marks)
      {x y : Phase} (hy : y.1 = (D.map z).1) (hxy : relDist x y ≤ η) : ‖x.1‖ ≤ R + η := by
    have h1 : ‖x.1 - y.1‖ ≤ η := (le_add_of_nonneg_right (by positivity)).trans hxy
    have h2 := hD.isBoundedCurve.norm_le z ⟨fun j hj => hz.2 (hj ▸ D.point_mem_marks j), hz.1⟩
    rw [hy] at h1
    linarith [norm_sub_norm_le x.1 (D.map z).1]
  have hexp : Real.exp (-M.margin) < Real.exp M.margin :=
    Real.exp_lt_exp.2 (neg_lt_self (one_pos.trans M.one_lt_margin))
  filter_upwards [M.eventually_relDist_le h hV hη] with s hs z hz
  obtain ⟨h1, h2⟩ | ⟨w, hw, rfl, h1, h2⟩ | ⟨i, w, hw, rfl, h1⟩ := M.exists_level h s hz
  · exact key h.isEndDisc h1 rfl (hs.1 z hz.1 h2)
  · exact key h.isEndDisc_middle hw (y := scaleFibre _ (D₁.map w)) rfl
      (hs.2.1 w hw (h1.trans_lt hexp) h2)
  · exact key (h.isEndDisc_last i) hw rfl (hs.2.2 i w hw (h1.trans_lt hexp))

/-- **Curves near the maps of a branch are discs** in the end. -/
theorem BranchMap.exists_isEndDisc (hG : IsGluingSetting 𝒯 L R V N δ₀) {K : ℕ}
    (j : Fin K ≃ BranchIndex p₀ p k') (hj : ∀ x y, x < y →
      branchLevel p₀ p k' (j x) < branchLevel p₀ p k' (j y) ∨
        branchLevel p₀ p k' (j x) = branchLevel p₀ p k' (j y) ∧
          branchPoint D₀ D₁ E p₀ p (j x) < branchPoint D₀ D₁ E p₀ p (j y)) :
    ∃ ε > 0, ∀ᶠ s in atTop, ∀ v q g, (M.piece s).IsNearCurve L N ε v q g → ∃ a : Fin K → ℝ,
      StrictMono a ∧ IsEndDisc T L R V a c (fun x => branchEnds p₀ p e₀ e₁ e' (j x)) g := by
  have hV := hG.toIsSetting
  obtain ⟨_, B, _, hF⟩ := M.exists_isFramed
  obtain ⟨ρ, hρ, A, hA, hnear⟩ := exists_relDist_le_of_isNearCurve (BranchParameter k₀ k₁ k')
    (Fin n₀ ⊕ Σ _ : Unit, Fin n₁ ⊕ Σ i, Fin (n' i)) hV.isFamily hV.isLagrangianCone
      hG.isRetraction B
  refine ⟨min (min ρ (1 / 4)) (1 / (2 * (A + 1))), by positivity, ?_⟩
  filter_upwards [hF, M.eventually_isSmall, M.eventually_hasEndAt h hG,
    M.eventually_norm_fst_le h hV one_half_pos] with s hF hs hends hR v q g hg
  have hq (z : ℂ) := (hg.norm_part_le z).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmono : StrictMono fun x => branchMark D₀ D₁ E p₀ p (M.scale s) (M.scale' s) (j x) :=
    fun x y hxy => branchMark_lt M.isNest M.isNest_middle M.radius_pos.1 hs.1 hs.2 h.injective
      h.last h.strictMono (hj x y hxy)
  refine ⟨_, (hF.isMotion.strictMono_re hq).comp hmono, isEndDisc_of_motion hV hG.isConfined
    h.mem.1 hF.isMotion hq hF.isAdmissible.isMarking hF.isBoundedMap.fibre_ne_zero hg.isCurve
    (fun z hz => ?_) hg.tendsto hg.tendsto_top hmono.injective ?_
    (fun b => Piece.mem_punctures.symm) (fun x => ?_) (fun x => hends.1 (j x)) hends.2⟩
  · have h1 : ‖(g ((M.piece s).motion.map q z)).1 - (M.map s z).1‖ ≤
        A * min (min ρ (1 / 4)) (1 / (2 * (A + 1))) :=
      (le_add_of_nonneg_right (by positivity)).trans (hnear _ _ v q g hF.mem hF.isBoundedMap
        ((min_le_left _ _).trans (min_le_left _ _)) hg z hz)
    have h2 : A * min (min ρ (1 / 4)) (1 / (2 * (A + 1))) ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hA).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith [norm_sub_norm_le (g ((M.piece s).motion.map q z)).1 (M.map s z).1, hR z hz]
  · ext b
    rw [Finset.mem_coe, mem_punctures_branchPiece h.strictMono.1.injective
      h.strictMono.2.1.injective hs.1.1 fun i => (hs.2 i).1, mem_range]
    exact j.exists_congr fun _ => Iff.rfl
  · exact Complex.ext rfl (hF.isMotion.im_eq_zero q hq _)

end KnotContact.Gluing

end
