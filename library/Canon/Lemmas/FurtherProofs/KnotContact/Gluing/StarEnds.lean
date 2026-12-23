/-
The ends of maps near buildings of framed discs, and discs near these maps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MatchedStar
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarNecks

/-!
# The ends of maps near buildings

A map near a building tends to the cylinders of the discs of the building at its punctures, with
their actions for all targets with long necks.  So the curves near it are discs.

## Main results

* `KnotContact.Gluing.StarMap.hasEndAt`, `KnotContact.Gluing.StarMap.hasEndAtTop`: the ends.
* `KnotContact.Gluing.starPiece_map_starMark`: the motions carry punctures to punctures.
* `KnotContact.Gluing.StarMap.exists_isEndDisc`: curves near the glued maps are discs.
-/

open Set Filter Topology Metric Bornology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsConfined IsEndDisc relDist)

/-- The cylinders of a setting are conic maps. -/
theorem _root_.KnotContact.Compactness.IsSetting.isConicMap {𝒯 : Set Target} {L : Set Phase} {R : ℝ}
    {ν : Type*} {V : Cylinders ν} (hV : IsSetting 𝒯 L R V) {i : ν} {κ : ℝ}
    (hκ : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 →
      V.map i (t * z) = scaleFibre (t ^ κ) (V.map i z)) : IsConicMap L (V.map i) κ := by
  obtain ⟨T, -, hi, -⟩ := hV.isBoundedCurve i
  exact {
    contDiffOn := hi.contDiffOn.mono fun z hz => ⟨hz.2, hz.1⟩
    fibre_ne_zero := fun z hz h0 => hi.mapsTo ⟨h0, hz⟩
    boundary := fun s hs => hi.boundary
      ⟨Complex.ofReal_ne_zero.2 hs, Compactness.frontier_upperHalf.ge (Complex.ofReal_im s)⟩
    map_mul := hκ }

section Covectors

variable {L : Set Phase} {V w : ℂ → Phase} {κ t a : ℝ}

/-- The distance from a puncture tends to zero. -/
theorem tendsto_norm_sub_nhdsGT (a : ℝ) :
    Tendsto (fun z : ℂ => ‖z - a‖) (𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz =>
    norm_pos_iff.2 (sub_ne_zero.2 hz.2)⟩
  exact ((by fun_prop : Continuous fun z : ℂ => ‖z - a‖).tendsto' _ _ (by simp)).mono_left
    nhdsWithin_le_nhds

/-- At a puncture the covectors tend to infinity if the exponent of the cylinder is negative. -/
theorem IsConicMap.tendsto_norm_atTop (h : IsConicMap L V κ) (ht : 0 < t) (hκ : κ < 0)
    (hw : Tendsto (fun z => relDist (w z) (scaleFibre t (V (z - a))))
      (𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)) (𝓝 0)) :
    Tendsto (fun z => ‖(w z).2‖) (𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)) atTop := by
  obtain ⟨m, hm, _, -, h1⟩ := h.eventually_norm_bounds ht (eventually_end_mem a) hw
  exact tendsto_atTop_mono' _ (h1.mono fun z hz => hz.1)
    (((tendsto_rpow_neg_nhdsGT_zero hκ).comp (tendsto_norm_sub_nhdsGT a)).const_mul_atTop hm)

/-- They tend to zero if the exponent is positive. -/
theorem IsConicMap.tendsto_norm_zero (h : IsConicMap L V κ) (ht : 0 < t) (hκ : 0 < κ)
    (hw : Tendsto (fun z => relDist (w z) (scaleFibre t (V (z - a))))
      (𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)) (𝓝 0)) :
    Tendsto (fun z => ‖(w z).2‖) (𝓝[upperHalf \ {(a : ℂ)}] (a : ℂ)) (𝓝 0) := by
  obtain ⟨_, -, M, -, h1⟩ := h.eventually_norm_bounds ht (eventually_end_mem a) hw
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (h1.mono fun z hz => hz.2) ?_
  simpa [Real.zero_rpow hκ.ne'] using ((tendsto_nhds_of_tendsto_nhdsWithin
    (tendsto_norm_sub_nhdsGT a)).rpow_const (.inr hκ.le)).const_mul M

/-- Near infinity the covectors tend to infinity if the exponent is positive. -/
theorem IsConicMap.tendsto_norm_top (h : IsConicMap L V κ) (ht : 0 < t) (hκ : 0 < κ)
    (hw : Tendsto (fun z => relDist (w z) (scaleFibre t (V z))) (cobounded ℂ ⊓ 𝓟 upperHalf)
      (𝓝 0)) : Tendsto (fun z => ‖(w z).2‖) (cobounded ℂ ⊓ 𝓟 upperHalf) atTop := by
  obtain ⟨m, hm, _, -, h1⟩ := h.eventually_norm_bounds ht eventually_top_mem (by simpa using hw)
  simp only [sub_zero] at h1
  exact tendsto_atTop_mono' _ (h1.mono fun z hz => hz.1) (((tendsto_rpow_atTop hκ).comp
    (tendsto_norm_cobounded_atTop.mono_left inf_le_left)).const_mul_atTop hm)

end Covectors

section Weights

variable {T : ℝ → Target} {T' : Target} {b : ℝ} {l : Filter ℂ} {f : ℂ → Phase}

/-- Where the covectors are large the weights are those above the necks. -/
theorem IsAbove.eventually_weight_eq (hT : IsAbove T T' b) (hf0 : ∀ᶠ z in l, (f z).2 ≠ 0)
    (hf : b = 0 ∨ Tendsto (fun z => ‖(f z).2‖) l atTop) (s : ℝ) :
    ∀ᶠ z in l, ∀ y, relDist y (f z) ≤ 1 / 2 → (T s).weight y = T'.weight y := by
  have h1 : ∀ᶠ z in l, b * Real.exp (-s) ≤ 1 / 2 * ‖(f z).2‖ := by
    obtain rfl | hf := hf
    · exact .of_forall fun z => by rw [zero_mul]; positivity
    · exact (hf.const_mul_atTop one_half_pos).eventually_ge_atTop _
  filter_upwards [hf0, h1] with z hz h1 y hy
  have h2 := (half_norm_le hz hy).1
  exact (hT s y (norm_pos_iff.1 (h2.trans_lt' (by positivity))) (h1.trans h2)).2

/-- Where the covectors are small the weights are those below the necks. -/
theorem IsBelow.eventually_weight_eq (hT : IsBelow T T' b) (hb : 0 ≤ b)
    (hf0 : ∀ᶠ z in l, (f z).2 ≠ 0) (hf : b = 0 ∨ Tendsto (fun z => ‖(f z).2‖) l (𝓝 0)) (s : ℝ) :
    ∀ᶠ z in l, ∀ y, relDist y (f z) ≤ 1 / 2 →
      ((T s).scale (Real.exp (-s))).weight y = T'.weight y := by
  have h1 : ∀ᶠ z in l, b * (3 / 2 * ‖(f z).2‖) ≤ Real.exp s := by
    obtain rfl | hf := hf
    · exact .of_forall fun z => by rw [zero_mul]; positivity
    · exact ((hf.const_mul (3 / 2)).const_mul b).eventually_le_const (by simpa using Real.exp_pos s)
  filter_upwards [hf0, h1] with z hz h1 y hy
  have h2 := half_norm_le hz hy
  exact (hT s y (norm_pos_iff.1 (h2.1.trans_lt' (by positivity)))
    ((mul_le_mul_of_nonneg_left h2.2 hb).trans h1)).2

end Weights

section Star

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ι ν : Type} [Fintype ι] [DecidableEq ι]
  {V : Cylinders ν} {N : Phase → Phase} {δ δ₀ : ℝ} {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target} {s η : ℝ}

/-- **The punctures of a map near a building.** -/
theorem StarMap.hasEndAt (M : StarMap 𝒯 L N V δ δ₀ D E p e T)
    (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V)
    (hM : IsGluedMap L D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) (M.scale s)
      (fun _ => Real.exp (-s)) M.radius M.size M.margin η δ (T s) (M.map s)) (j : StarIndex p k') :
    HasEndAt 𝒯 L R V (T s) (starEnds p e e' j) (starMark D E p (M.scale s) j) (M.map s) := by
  choose κ hκ' hκ using h.exists_exponent
  have hc (i : ν) := hV.isConicMap (hκ i)
  obtain j | ⟨i, l⟩ := j
  · obtain ⟨b, hb, hb0, hT⟩ := h.isAbove
    obtain ⟨t, ht, h1⟩ := h.isEndDisc.2.exists_end j
    obtain ⟨_, _, _, hF⟩ := h.isFramed
    refine h.isEndDisc.2.hasEndAt hV h.isEndDisc.1 j one_pos one_pos ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ M.radius_pos.1)] with z hz
      have h2 : M.map s z = D.map z := hM.eq_outer z fun i => by
        have h2 := M.isNest.apart i (D.point j) (MarkedDisc.point_mem_marks _) fun h3 =>
          j.2 ⟨i, (h.isSpread.2.injective (Complex.ofReal_injective h3)).symm⟩
        have h3 := _root_.norm_sub_le (z - D.point (p i) : ℂ) (z - D.point j)
        rw [sub_sub_sub_cancel_left] at h3
        have h4 : ‖z - D.point j‖ < M.radius := mem_ball_iff_norm.1 hz
        linarith [M.radius_pos.1]
      simp [h2, scaleFibre, starMark]
    · filter_upwards [hT.eventually_weight_eq (nhdsWithin_sdiff_finset (D.point_mem_marks j) ▸
        eventually_nhdsWithin_of_forall hF.isBoundedMap.fibre_ne_zero) (hb0.imp_right fun h2 =>
          (hc _).tendsto_norm_atTop ht (neg_of_mul_pos_left (hκ' _) (h2 j j.2).le) h1) s] with z hz
      simpa [Target.scale, scaleFibre] using hz
  · obtain ⟨b, hb, hb0, hT⟩ := h.isBelow i
    obtain ⟨t, ht, h1⟩ := (h.isEndDisc_lower i).2.exists_end l
    obtain ⟨_, _, _, hF⟩ := h.isFramed_lower i
    have hl := M.scale_pos s i
    refine (h.isEndDisc_lower i).2.hasEndAt hV (h.isEndDisc_lower i).1 l (Real.exp_pos (-s))
      (inv_pos.2 hl) ?_ ?_
    · have h2 : Tendsto (fun z : ℂ => ‖(E i).point l + ((M.scale s i)⁻¹ : ℝ) *
          (z - starMark D E p (M.scale s) (.inr ⟨i, l⟩))‖)
            (𝓝 (starMark D E p (M.scale s) (.inr ⟨i, l⟩) : ℂ)) (𝓝 ‖((E i).point l : ℂ)‖) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (h2.eventually_lt_const (h.norm_point_lt M.isNest i l))] with z hz
      refine Eq.trans (congrArg _ ?_) (hM.eq_inner i _ hz.le)
      have h3 : (M.scale s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
      simp only [starMark, Sum.elim_inr]
      push_cast
      field_simp
      ring
    · exact hT.eventually_weight_eq hb (nhdsWithin_sdiff_finset ((E i).point_mem_marks l) ▸
        eventually_nhdsWithin_of_forall hF.isBoundedMap.fibre_ne_zero) (hb0.imp_right fun h2 =>
          (hc _).tendsto_norm_zero ht (pos_of_mul_pos_left (hκ' _) (h2 l).le) h1) s

/-- **The end at infinity of a map near a building.** -/
theorem StarMap.hasEndAtTop (M : StarMap 𝒯 L N V δ δ₀ D E p e T)
    (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V)
    (hM : IsGluedMap L D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) (M.scale s)
      (fun _ => Real.exp (-s)) M.radius M.size M.margin η δ (T s) (M.map s)) :
    HasEndAtTop 𝒯 L R V (T s) c (M.map s) := by
  obtain ⟨κ, hκ', hκ⟩ := h.exists_exponent c
  obtain ⟨b, hb, -, hT⟩ := h.isAbove
  obtain ⟨t, ht, h1⟩ := h.isEndDisc.2.exists_top
  obtain ⟨_, _, _, hF⟩ := h.isFramed
  refine h.isEndDisc.2.hasEndAtTop h.isEndDisc.1 ?_ ?_
  · have h2 : ∀ᶠ z : ℂ in cobounded ℂ, ∀ i, M.radius ≤ ‖z - D.point (p i)‖ :=
      eventually_all.2 fun i => (tendsto_norm_cobounded_atTop.comp
        (tendsto_sub_const_cobounded (D.point (p i) : ℂ))).eventually_ge_atTop _
    filter_upwards [mem_inf_of_left h2] with z hz using hM.eq_outer z hz
  · refine hT.eventually_weight_eq ?_ (.inr ((hV.isConicMap hκ).tendsto_norm_top ht
      (pos_of_mul_pos_left hκ' h.action_pos.1.le) h1)) s
    filter_upwards [mem_inf_of_right (mem_principal_self upperHalf), mem_inf_of_left
      (isBounded_def.1 D.marks.finite_toSet.isBounded)] with z hz hz'
    exact hF.isBoundedMap.fibre_ne_zero z ⟨hz, hz'⟩

section Marks

variable {r C : ℝ} {lam : ι → ℝ} {T' : Target} {u : ℂ → Phase} {q : StarParameter k k' → ℝ}
  (hn : IsNest D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) r C) (hr : 0 < r)
  (hl : ∀ i, 0 < lam i ∧ 2 * (C * lam i) ≤ r) (hD : Function.Injective D.point)
include hn hr hl hD

omit [Fintype ι] [DecidableEq ι] in
/-- The punctures of a map near a building are different points. -/
theorem injective_starMark (hE : ∀ i, Function.Injective (E i).point) :
    Function.Injective (starMark D E p lam : StarIndex p k' → ℝ) := by
  have h1 (i : ι) (l : Fin (k' i)) : |lam i * (E i).point l| < r := by
    have h2 := hn.norm_le_marks i _ (MarkedDisc.point_mem_marks l)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    rw [abs_mul, abs_of_pos (hl i).1]
    nlinarith [(hl i).1, (hl i).2]
  have h2 (i : ι) (j : Fin k) (hj : j ≠ p i) : 3 * r ≤ |D.point j - D.point (p i)| := by
    have h3 := hn.apart i (D.point j) (MarkedDisc.point_mem_marks j) fun h =>
      hj (hD (Complex.ofReal_injective h))
    rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
  have h3 (j : {j // j ∉ range p}) (i : ι) (l : Fin (k' i)) :
      D.point j ≠ D.point (p i) + lam i * (E i).point l := fun h => by
    have h3 := h2 i j fun h => j.2 ⟨i, h.symm⟩
    rw [h, add_sub_cancel_left] at h3
    linarith [h1 i l]
  rintro (j | ⟨i, l⟩) (j' | ⟨i', l'⟩) h
  · exact congrArg _ (Subtype.ext (hD h))
  · exact (h3 j i' l' h).elim
  · exact (h3 j' i l h.symm).elim
  · change D.point (p i) + lam i * (E i).point l = D.point (p i') + lam i' * (E i').point l' at h
    obtain rfl | hi := eq_or_ne i i'
    · rw [hE i (mul_left_cancel₀ (hl i).1.ne' (add_left_cancel h))]
    · have h4 := h2 i' (p i) fun h => hi (hn.injective (congrArg D.point h))
      have h5 : D.point (p i) - D.point (p i') =
          lam i' * (E i').point l' - lam i * (E i).point l := by linarith
      rw [h5] at h4
      linarith [h1 i l, h1 i' l', abs_sub (lam i' * (E i').point l') (lam i * (E i).point l)]

/-- **The motions carry punctures to punctures.** -/
theorem starPiece_map_starMark (hp : Function.Injective p) (hrD : r ≤ D.radius) (hDs : D.IsSpread)
    (hE : ∀ i, (E i).IsSpread) (hq : ∀ z, ‖(starPiece D E p δ lam T' u).motion.part z q‖ ≤ 1 / 4)
    (j : StarIndex p k') : (starPiece D E p δ lam T' u).motion.map q (starMark D E p lam j) =
      starPuncture D E p δ lam q j := by
  obtain j | ⟨i, l⟩ := j
  · refine (hn.map_glue_of_le (fun i => (hl i).1) (hn.norm_part_le hr hl (by norm_num) hq).2
      fun i => ?_).trans ?_
    · have h1 := hn.apart i (D.point j) (MarkedDisc.point_mem_marks _) fun h =>
        j.2 ⟨i, (hD (Complex.ofReal_injective h)).symm⟩
      refine le_trans ?_ h1
      linarith [(hl i).2]
    · refine (MarkedDisc.closedPiece_map_eq (j := j) hDs _ ?_).trans ?_
      · simpa [starMark] using hDs.radius_pos.le
      · simp [starMark, starPuncture, starPlace]
  · have h1 := starPiece_map_of_mul_le hn hp hr hrD hDs hE hl hq (i := i) (z := (E i).point l)
      (Complex.ofReal_im _).ge ?_
    · rw [MarkedDisc.openPiece_map_eq (j := l) (hE i) _ (by simpa using (hE i).radius_pos.le)] at h1
      simpa [starMark, starPuncture] using h1
    · have h2 := hn.norm_le_marks i _ (MarkedDisc.point_mem_marks l)
      nlinarith [(hl i).1, (hl i).2]

end Marks

/-- The points of a map near a building are near those of its discs. -/
theorem StarMap.norm_fst_le (M : StarMap 𝒯 L N V δ δ₀ D E p e T)
    (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (hM : IsGluedMap L D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i)) (M.scale s)
      (fun _ => Real.exp (-s)) M.radius M.size M.margin η δ (T s) (M.map s)) {z : ℂ}
    (hz : z ∈ upperHalf \ (starPiece D E p δ (M.scale s) (T s) (M.map s)).marks) :
    ‖(M.map s z).1‖ ≤ R + η := by
  have hne {k n : ℕ} {D : MarkedDisc k n} {z : ℂ} (hz : z ∉ D.marks) (i : Fin k) :
      z ≠ D.point i := fun h => hz (h ▸ D.point_mem_marks i)
  have key {x y : Phase} (hy : ‖y.1‖ ≤ R) (hxy : relDist x y ≤ η) : ‖x.1‖ ≤ R + η := by
    have h1 : ‖x.1 - y.1‖ ≤ η := (le_add_of_nonneg_right (by positivity)).trans hxy
    linarith [norm_sub_norm_le x.1 y.1]
  by_cases hfar : ∀ i, Real.exp (-M.margin) * √(M.scale s i) < ‖z - D.point (p i)‖
  · have hzD : z ∉ D.marks := fun hzD => hz.2 (Piece.mem_marks_glue.2 (.inl ⟨hzD, fun i hi => by
      have h1 := hfar i
      rw [hi, sub_self, norm_zero] at h1
      exact h1.not_ge (by positivity)⟩))
    exact key (h.isEndDisc.2.isBoundedCurve.norm_le z ⟨hne hzD, hz.1⟩)
      ((relDist_le_jetDist (inv_nonneg.2 (Real.sqrt_nonneg _))).trans
        (hM.outer z ⟨hz.1, hzD⟩ hfar))
  · push Not at hfar
    obtain ⟨i, hi⟩ := hfar
    have hl := M.scale_pos s i
    have hl' : (M.scale s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    obtain ⟨y, hy, rfl⟩ := Compactness.exists_affine_eq hl (D.point (p i)) hz.1
    have hyE : y ∉ (E i).marks := fun hyE => hz.2 (Piece.mem_marks_glue.2 (.inr ⟨i,
      Finset.mem_image.2 ⟨y, hyE, add_comm _ _⟩⟩))
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hl.le] at hi
    refine key (x := scaleFibre (Real.exp (-s))⁻¹ (M.map s (D.point (p i) + M.scale s i * y)))
      ((h.isEndDisc_lower i).2.isBoundedCurve.norm_le y ⟨hne hyE, hy⟩)
      ((relDist_le_jetDist (u := fun y => scaleFibre (Real.exp (-s))⁻¹
        (M.map s (D.point (p i) + M.scale s i * y))) (inv_nonneg.2 (Real.sqrt_nonneg _))).trans
        (hM.inner i y ⟨hy, hyE⟩ ?_))
    have h1 : √(M.scale s i) * (√(M.scale s i) * ‖y‖) ≤ √(M.scale s i) * Real.exp (-M.margin) := by
      rw [← mul_assoc, Real.mul_self_sqrt hl.le, mul_comm √_]
      exact hi
    refine (le_of_mul_le_mul_left h1 (Real.sqrt_pos.2 hl)).trans_lt (Real.exp_lt_exp.2 ?_)
    linarith [M.one_lt_margin]

/-- **Curves near the glued maps are discs** for long necks. -/
theorem StarMap.exists_isEndDisc (M : StarMap 𝒯 L N V δ δ₀ D E p e T)
    (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V) (hR : IsConfined 𝒯 L R V)
    (hN : IsRetraction L N) : ∃ ε > 0, ∀ᶠ s in atTop, ∀ v q g,
      (starPiece D E p δ (M.scale s) (T s) (M.map s)).IsNearCurve L N ε v q g →
        IsEndDisc (T s) L R V (starPuncture D E p δ (M.scale s) q) c (starEnds p e e') g := by
  obtain ⟨ρ, hρ, K, hK, hnear⟩ := M.exists_relDist_le hV hN
  obtain ⟨_, C, _, hF⟩ := M.exists_isFramed
  have hsmall : ∀ᶠ s in atTop, ∀ i, 2 * (M.size * M.scale s i) ≤ M.radius :=
    eventually_all.2 fun i => Tendsto.eventually_le_const M.radius_pos.1
      (by simpa using ((M.tendsto_scale i).const_mul M.size).const_mul 2)
  refine ⟨min (min ρ (1 / 4)) (1 / (2 * (K + 1))), by positivity, ?_⟩
  filter_upwards [hnear, hF, hsmall, M.isGluedMap (1 / 2) one_half_pos] with s hnear hF hl hM v q g
    hg
  have hl' (i : ι) := And.intro (M.scale_pos s i) (hl i)
  have hq (z : ℂ) := (hg.norm_part_le z).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hpt := h.isSpread.2.injective
  refine isEndDisc_of_motion hV hR (h.mem s) hF.isMotion hq hF.isAdmissible.isMarking
    hF.isBoundedMap.fibre_ne_zero hg.isCurve (fun z hz => ?_) hg.tendsto hg.tendsto_top
    (injective_starMark M.isNest M.radius_pos.1 hl' hpt fun i => (h.isSpread_lower i).2.injective)
    ?_ (fun b => Piece.mem_punctures.symm) (starPiece_map_starMark M.isNest M.radius_pos.1 hl' hpt
      h.injective (by linarith [M.radius_pos]) h.isSpread.1 (fun i => (h.isSpread_lower i).1) hq)
    (M.hasEndAt h hV hM) (M.hasEndAtTop h hV hM)
  · have h1 := hnear _ v q g ((min_le_left _ _).trans (min_le_left _ _)) hg z hz
    have h2 := M.norm_fst_le h hM hz
    have h3 : K * min (min ρ (1 / 4)) (1 / (2 * (K + 1))) ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have h4 : ‖(g ((starPiece D E p δ (M.scale s) (T s) (M.map s)).motion.map q z)).1 -
        (M.map s z).1‖ ≤ 1 / 2 := (le_add_of_nonneg_right (by positivity)).trans (h1.trans h3)
    have h5 := norm_sub_norm_le
      (g ((starPiece D E p δ (M.scale s) (T s) (M.map s)).motion.map q z)).1 (M.map s z).1
    linarith
  · ext b
    rw [Finset.mem_coe, Piece.mem_punctures, ofReal_mem_marks_starPiece hpt (M.scale_pos s),
      mem_range]

end Star

end KnotContact.Gluing

end
