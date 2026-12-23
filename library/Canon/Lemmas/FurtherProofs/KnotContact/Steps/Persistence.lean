/-
Regular discs persist under small changes of the almost complex structure.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.HalfMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Normalise
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.PairDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Stretch
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FramedMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.SmallDefect
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearForms

/-!
# Regular discs persist

Near a regular disc there is one disc, up to the symmetries, for each near almost complex structure.

## Main results

* `KnotContact.Gluing.MarkedDisc.exists_tendsto`: there is a disc for each near structure.
* `KnotContact.Gluing.MarkedDisc.eventually_isMoved`: there is one only.
-/

open MeasureTheory Set Filter Topology UpperHalfPlane
open scoped ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Chord chordCylinders IsSetting IsConfined IsEndDisc cylinderMaps
  TendstoTarget punctured IsFamily relDist)
open ScaledHalfPlane (area)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {R δ δ₀ C M : ℝ} {m k n : ℕ}
  {T : ℕ → Target} {c : Chord L × Bool} {e : Fin k → Chord L × Bool} {u : HalfMap}

/-- The scalings keep the targets of cylindrical structures. -/
private theorem isSame_scale {T : Target} (hT : IsCylindrical T.acs)
    (hT' : EqOn T.weight (fun x => ‖x.2‖⁻¹) punctured) {s : ℝ} (hs : 0 < s) :
    (T.scale s).IsSame T := by
  have h := (Compactness.isFamily_cylindricalTargets hT).scale_mem T ⟨fun _ _ => rfl, hT'⟩ s hs
  exact ⟨h.1, h.2.trans hT'.symm⟩

/-- **The pairs near a disc** for near structures and near added equations. -/
private theorem exists_pair (D : MarkedDisc k n) (h : IsSetting 𝒯 L R (chordCylinders L))
    (hc : ∀ T ∈ 𝒯, IsCylindrical T.acs ∧ EqOn T.weight (fun x => ‖x.2‖⁻¹) punctured)
    (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hV : HasRate 𝒯 L R (chordCylinders L) δ₀) (hD₀ : D.target ∈ 𝒯)
    (hdisc : IsEndDisc D.target L R (chordCylinders L) D.point c e D.map)
    (hf : D.closedPiece.IsFramed 𝒯 L N m C M (endWeight D.marks δ δ))
    (hT : ∀ j, T j ∈ 𝒯) (hlim : TendstoTarget T D.target)
    {f : ℕ → Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf₁ : ∀ j i, ∀ z ∈ (f j i - D.form i).support, z ∈ upperHalf \ D.marks)
    (hf₂ : ∀ η > 0, ∀ᶠ j in atTop, ∀ i,
      ((f j i - D.form i).sum fun z ℓ => ‖ℓ‖ / endWeight D.marks δ δ z) ≤ η) :
    ∃ ρ > 0, ∃ M' : ℝ, ∀ᶠ j in atTop, ∃ ξ q,
      IsNearby N (T j).acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion ρ ξ q ∧
      (∀ ξ' q', IsNearby N (T j).acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion ρ
        ξ' q' → (∀ i, ((f j i).sum fun z ℓ => ℓ (ξ' z)) = 0) →
          EqOn ξ' ξ (upperHalf \ D.marks) ∧ q' = q) ∧
      ∀ ε, 0 ≤ ε → eLpNorm (defect N (T j).acs D.marks D.map) 4
        (area D.marks (endWeight D.marks δ δ)) ≤ ENNReal.ofReal ε →
          (∀ z ∈ upperHalf \ D.marks, ‖ξ z‖ ≤ M' * ε) ∧
            ∀ z, ‖D.closedPiece.motion.part z q‖ ≤ M' * ε := by
  have h𝒯 := h.isFamily
  have hL := h.isLagrangianCone
  have hsame (j) {s : ℝ} (hs : 0 < s) := isSame_scale (hc _ (hT j)).1 (hc _ (hT j)).2 hs
  have hXZ (a : ℝ) (ha : (a : ℂ) ∈ D.marks) : a ∈ D.closedPiece.punctures :=
    Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha, Complex.ofReal_im a⟩, Complex.ofReal_re a⟩
  have hbd : IsBoundedMap L D.marks C D.map := hf.isBoundedMap
  have hadm : (linearised N D.target.acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion
    D.form).IsAdmissible m C := hf.isAdmissible
  have hinv : (linearised N D.target.acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion
    D.form).IsInvertible M := hf.isInvertible
  have hlim' (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) :
      TendstoTarget (fun j => (T j).scale (s j)) D.target :=
    ⟨hlim.1.congr Compactness.isOpen_punctured fun j => (hsame j (hs j)).1.symm,
      hlim.2.congr Compactness.isOpen_punctured fun j => (hsame j (hs j)).2.symm⟩
  obtain ⟨C', M₁, h1⟩ := exists_eventually_isInvertible (u := fun _ => D.map) h𝒯 hL hN hT hD₀ hlim'
    hf.isMotion hXZ hbd hadm hinv (fun _ => hbd.contDiffOn) (fun _ => hbd.boundary)
    fun η hη => .of_forall fun j z hz => jetDist_self.trans_le hη.le
  obtain ⟨η, hη, h2⟩ := ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_form 3 m C' M₁
  obtain ⟨κ, hκ, hκw⟩ := exists_le_endWeight D.isMarking.1 hδ.le
  obtain ⟨ρ, hρ, s, hs, M', h3⟩ := exists_family (U := Fin k × Fin 2 ⊕ Unit) (Q := Fin n) h𝒯 hL hN m
    hκ (max (C' + η) C) (2 * M₁)
  have hdef := tendsto_eLpNorm_defect h (fun T hT => (hc T hT).1) hN hV hδ₀ hD₀ hdisc hT hlim
  refine ⟨ρ, hρ, M', ?_⟩
  filter_upwards [h1, hf₂ η hη, hdef.eventually_le_const (ENNReal.ofReal_pos.2 hs)]
    with j hj hj' hj''
  have hadm' : (linearised N (T j).acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion
      (f j)).IsAdmissible m (max (C' + η) C) :=
    (hj.2.1.of_form (hf₁ j) hη.le hj').mono le_rfl (le_max_left _ _)
  have hinv' : (linearised N (T j).acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion
      (f j)).IsInvertible (2 * M₁) := by
    have h4 := h2 (linearised N (T j).acs D.marks (endWeight D.marks δ δ) D.map
      D.closedPiece.motion D.form) (f j) hj.2.1 hj.2.2 (hf₁ j) hj'
    exact h4
  have hbd' : IsBoundedMap L D.marks (max (C' + η) C) D.map :=
    { hbd with
      norm_le := fun z hz => (hbd.norm_le z hz).trans (le_max_right _ _)
      gradient_le := fun z hz => (hbd.gradient_le z hz).trans (le_max_right _ _) }
  obtain ⟨v, q, h4, -, -⟩ := h3 (T j) (hT j) D.marks D.closedPiece.punctures _ D.map _ (f j) hadm'
    hinv' hbd' hκw hf.isMotion hXZ
    (fun z => (hf.norm_part_le z).trans (le_max_right _ _))
    (fun i => (hf.eLpNorm_part_le i).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) hj''
  obtain ⟨h5, -, h6, h7⟩ := h4 0 (norm_zero.trans_le hs.le)
  exact ⟨v 0, q 0, h5, h6, fun ε hε => h7 ε (norm_zero.trans_le hε)⟩

/-- **Regular discs persist.**  For cylindrical structures that converge there are discs that
converge to a given framed disc for the limit. -/
theorem MarkedDisc.exists_tendsto (D : MarkedDisc k n) (h : IsSetting 𝒯 L R (chordCylinders L))
    (hc : ∀ T ∈ 𝒯, IsCylindrical T.acs ∧ EqOn T.weight (fun x => ‖x.2‖⁻¹) punctured)
    (hR : IsConfined 𝒯 L R (chordCylinders L)) (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hV : HasRate 𝒯 L R (chordCylinders L) δ₀) (hD₀ : D.target ∈ 𝒯) (hD : D.IsSpread)
    (hmono : StrictMono D.point)
    (hdisc : IsEndDisc D.target L R (chordCylinders L) D.point c e D.map)
    (hf : D.closedPiece.IsFramed 𝒯 L N m C M (endWeight D.marks δ δ)) (hu : ∀ z : ℍ, u z = D.map z)
    (hT : ∀ j, T j ∈ 𝒯) (hlim : TendstoTarget T D.target) :
    ∃ v : ℕ → HalfMap, (∀ᶠ j in atTop, v j ∈ cylinderMaps (T j) L R (chordCylinders L) c e) ∧
      Tendsto v atTop (𝓝 u) := by
  have h0 (i) : D.form i - D.form i = 0 := sub_self (D.form i)
  obtain ⟨ρ, hρ, M', h1⟩ := exists_pair D h hc hN hδ hδ₀ hV hD₀ hdisc hf hT hlim
    (f := fun _ => D.form) (fun j i => by simp [h0]) fun η hη => .of_forall fun j i => by
      simpa [h0] using hη.le
  obtain ⟨ρ₀, hρ₀, h2⟩ := D.exists_isEndDisc h hR hN hδ hD₀ hD hmono hdisc
  have hdef := tendsto_eLpNorm_defect h (fun T hT => (hc T hT).1) hN hV hδ₀ hD₀ hdisc hT hlim
  have hbd : IsBoundedMap L D.marks C D.map := hf.isBoundedMap
  obtain ⟨r, hr, K, hK, hchart⟩ := hN.exists_chart h.isFamily h.isLagrangianCone C
  have hK0 : 0 < K := one_pos.trans_le hK
  -- the sizes tend to zero
  have hsize {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∃ ε', 0 ≤ ε' ∧
      eLpNorm (Gluing.defect N (T j).acs D.marks D.map) 4 (area D.marks (endWeight D.marks δ δ)) ≤
        ENNReal.ofReal ε' ∧ M' * ε' ≤ ε := by
    have h3 : 0 < ε / (|M'| + 1) := by positivity
    filter_upwards [hdef.eventually_le_const (ENNReal.ofReal_pos.2 h3)] with j hj
    refine ⟨_, h3.le, hj, ?_⟩
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_abs_self M').trans (le_add_of_nonneg_right zero_le_one))
      hε.le
  -- the discs
  have h3 : ∀ᶠ j in atTop, ∃ s : (Fin k × Fin 2 ⊕ Unit → ℝ) × (Fin k → ℝ) × HalfMap,
      s.2.2 ∈ cylinderMaps (T j) L R (chordCylinders L) c e ∧
      (∀ i, D.closedPiece.motion.map s.1 (D.point i) = s.2.1 i) ∧
      ∀ ε, 0 ≤ ε → eLpNorm (Gluing.defect N (T j).acs D.marks D.map) 4
        (area D.marks (endWeight D.marks δ δ)) ≤ ENNReal.ofReal ε →
          (∀ z, ‖D.closedPiece.motion.part z s.1‖ ≤ M' * ε) ∧
            ∀ z ∈ upperHalf \ D.marks, 0 < (D.closedPiece.motion.map s.1 z).im →
              relDist (s.2.2.toComplex (D.closedPiece.motion.map s.1 z)) (D.map z) ≤
                K * (M' * ε) := by
    filter_upwards [h1, hsize (lt_min hρ₀ hr)] with j hj hj'
    obtain ⟨ξ, q, h4, -, h5⟩ := hj
    obtain ⟨ε', hε', h6, h7⟩ := hj'
    obtain ⟨h8, h9⟩ := h5 ε' hε' h6
    obtain ⟨a, w, ha, hw, hqa, hwξ⟩ := h2 (T j) (hT j) ((hc _ (hT j)).2.trans (hc _ hD₀).2.symm) ξ q
      { h4 with
        norm_le := fun z hz => (h8 z hz).trans (h7.trans (min_le_left _ _))
        norm_part_le := fun z => (h9 z).trans (h7.trans (min_le_left _ _)) }
    obtain ⟨W, hW⟩ := hw.exists_halfMap
    refine ⟨(q, a, W), ⟨a, w, ha, hw, hW⟩, hqa, fun ε hε hε' =>
      ⟨(h5 ε hε hε').2, fun z hz hz' => ?_⟩⟩
    have h10 := ((hchart (T j) (hT j) (D.map z) (hbd.fibre_ne_zero z hz) (hbd.norm_le z hz)).2.1
      (ξ z) 0 ((h8 z hz).trans (h7.trans (min_le_right _ _))) (norm_zero.trans_le hr.le)).2
    rw [nearby_zero, sub_zero, ← hwξ z hz] at h10
    rw [HalfMap.toComplex, hW, ofComplex_apply_of_im_pos hz']
    exact h10.trans (mul_le_mul_of_nonneg_left ((h5 ε hε hε').1 z hz) hK0.le)
  obtain ⟨s, hs⟩ := h3.choice
  refine ⟨fun j => (s j).2.2, hs.mono fun j hj => hj.1, ?_⟩
  -- they converge
  have hpart {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ z, ‖D.closedPiece.motion.part z (s j).1‖ ≤ ε := by
    filter_upwards [hs, hsize hε] with j hj ⟨ε', hε', h4, h5⟩ z
    exact ((hj.2.2 ε' hε' h4).1 z).trans h5
  have hq : Tendsto (fun j => (s j).1) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => (hpart (half_pos hε)).mono fun j hj => ?_
    rw [dist_zero_right]
    exact (norm_le_of_discMotion hD.radius_pos hD.apart (inv_pos.2 hD.radius_pos) hD.abs_lt
      (half_pos hε).le hj).trans_lt (half_lt_self hε)
  obtain ⟨l, hl, hφl⟩ := exists_norm_discMotion_le (x := D.point) hD.radius_pos
    (inv_pos.2 hD.radius_pos)
  refine Compactness.TendstoDisc.tendsto_halfMap (D := fun _ => {z | 0 < z.im})
    (a := fun j => (s j).2.1) (u := fun j => (s j).2.2.toComplex) (b := D.point) (w := D.map)
    (tendstoDisc_of_motion (φ := fun j => D.closedPiece.motion.map (s j).1) hmono.injective
      (fun _ z hz => (le_of_lt hz : 0 ≤ z.im)) nonempty_marks
        (fun x => im_neg_or_eq_of_mem_marks) hbd (fun η hη => ?_) fun ε hε => ?_)
    (fun j z => (HalfMap.toComplex_coe _ _).symm) hu (fun z => ?_)
    fun ε hε => .of_forall fun j z _ _ => z.im_pos
  · have h4 : Tendsto (fun j => l * ‖(s j).1‖) atTop (𝓝 0) := by simpa using hq.norm.const_mul l
    have h5 : Tendsto (fun j => 2 * D.radius * ∑ i, |(s j).1 (.inl i)|) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun i _ =>
        (tendsto_pi_nhds.1 hq (.inl i)).abs).const_mul (2 * D.radius)
    filter_upwards [hs, h4.eventually_le_const hη, h5.eventually_le_const hη] with j hj h6 h7
    refine ⟨fun z z' => (hφl _ z z').trans (mul_le_mul_of_nonneg_right h6 (norm_nonneg _)), ?_,
      hj.2.1⟩
    have h8 := norm_endMotion_map_sub_le (x := D.point) hD.radius_pos (fun i => (s j).1 (.inl i)) 0
    rw [sub_zero] at h8
    refine le_trans (le_of_eq ?_) (h8.trans h7)
    simp only [MarkedDisc.closedPiece, discMotion_map_eq, mul_zero, add_zero]
  · filter_upwards [hs, hpart (show (0 : ℝ) < 1 / 4 by norm_num), hsize (div_pos hε hK0)]
      with j hj hsm ⟨ε', hε', h4, h5⟩ y hy
    obtain ⟨z, hz, rfl⟩ := (hD.isMotion.bijOn _ hsm).surjOn (show 0 ≤ y.im from le_of_lt hy)
    have hz' : z ∉ D.marks := fun h6 => by
      obtain h7 | ⟨i, rfl⟩ := im_neg_or_eq_of_mem_marks h6
      · exact h7.not_ge hz
      · exact hy.ne' (by rw [hj.2.1, Complex.ofReal_im])
    refine ⟨z, ⟨hz, hz'⟩, rfl, ((hj.2.2 ε' hε' h4).2 z ⟨hz, hz'⟩ hy).trans ?_⟩
    exact (mul_le_mul_of_nonneg_left h5 hK0.le).trans_eq (mul_div_cancel₀ _ hK0.ne')
  · rw [hu]
    exact hbd.fibre_ne_zero z ⟨z.im_pos.le, fun h4 => (D.isMarking.2 _ h4).not_gt z.im_pos⟩

/-- The equations of a marked disc in the charts for another structure. -/
private def changedForm (D : MarkedDisc k n) (J : Phase → Phase →L[ℝ] Phase) (i : Fin n) :
    ℂ →₀ (Vec →L[ℝ] ℝ) :=
  .onFinset (D.form i).support (fun z => (D.form i z).comp
    ((complexFrame D.target.acs (D.map z)).inverse.comp (complexFrame J (D.map z)))) fun z hz => by
      rw [Finsupp.mem_support_iff]
      exact fun h => hz (by rw [h, ContinuousLinearMap.zero_comp])

/-- The changed equations at a section. -/
private theorem sum_changedForm (D : MarkedDisc k n) (J : Phase → Phase →L[ℝ] Phase) (i : Fin n)
    (ξ : ℂ → Vec) : ((changedForm D J i).sum fun z ℓ => ℓ (ξ z)) = (D.form i).sum fun z ℓ =>
      ℓ ((complexFrame D.target.acs (D.map z)).inverse (complexFrame J (D.map z) (ξ z))) :=
  Finsupp.onFinset_sum _ fun _ => rfl

/-- The complex frames of structures that converge. -/
private theorem tendsto_frame {T : ℕ → Target} {T₀ : Target} (h𝒯 : IsFamily 𝒯) (hT₀ : T₀ ∈ 𝒯)
    (hlim : TendstoTarget T T₀) {x : Phase} (hx : x.2 ≠ 0) :
    Tendsto (fun j => (complexFrame T₀.acs x).inverse.comp (complexFrame (T j).acs x)) atTop
      (𝓝 (.id ℝ Vec)) := by
  have h1 : Tendsto (fun j => (T j).acs x) atTop (𝓝 (T₀.acs x)) :=
    (hlim.tendsto_acs (h𝒯.contDiffOn_acs T₀ hT₀) hx).comp (tendsto_id.prodMk tendsto_const_nhds)
  have h2 : Continuous fun A : Phase →L[ℝ] Phase =>
      (complexFrame T₀.acs x).inverse.comp (horizontalRe + A.comp horizontalIm) := by fun_prop
  rw [← (isInvertible_complexFrame h𝒯 hT₀ hx).inverse_comp_self]
  exact (h2.tendsto _).comp h1

/-- The changed equations are near. -/
private theorem eventually_changedForm (D : MarkedDisc k n) (h𝒯 : IsFamily 𝒯)
    (hD₀ : D.target ∈ 𝒯) (hlim : TendstoTarget T D.target)
    (hD : ∀ i, ∀ z ∈ (D.form i).support, (D.map z).2 ≠ 0) (w : ℂ → ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, ∀ i,
      ((changedForm D (T j).acs i - D.form i).sum fun z ℓ => ‖ℓ‖ / w z) ≤ η := by
  refine eventually_all.2 fun i => ?_
  have h1 (j) : ((changedForm D (T j).acs i - D.form i).sum fun z ℓ => ‖ℓ‖ / w z) =
      ∑ z ∈ (D.form i).support, ‖changedForm D (T j).acs i z - D.form i z‖ / w z :=
    Finsupp.sum_of_support_subset _ (Finsupp.support_sub.trans
      (Finset.union_subset Finsupp.support_onFinset_subset subset_rfl)) _ (by simp)
  simp only [h1]
  refine Tendsto.eventually_le_const hη ?_
  rw [← Finset.sum_const_zero (s := (D.form i).support)]
  refine tendsto_finsetSum _ fun z hz => ?_
  have h2 : Continuous fun A : Vec →L[ℝ] Vec => ‖(D.form i z).comp A - D.form i z‖ / w z := by
    fun_prop
  have h3 := (h2.tendsto _).comp (tendsto_frame h𝒯 hD₀ hlim (hD i z hz))
  rwa [ContinuousLinearMap.comp_id, sub_self, norm_zero, zero_div] at h3

/-- Maps of the open half plane that converge, as maps of complex numbers. -/
private theorem tendstoLocallyUniformlyOn_toComplex {v : ℕ → HalfMap} (hv : Tendsto v atTop (𝓝 u))
    {w : ℂ → Phase} (hu : ∀ z : ℍ, u z = w z) :
    TendstoLocallyUniformlyOn (fun j => (v j).toComplex) w atTop {z | 0 < z.im} := by
  refine ((tendstoLocallyUniformlyOn_univ.2
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hv)).comp (t := {z : ℂ | 0 < z.im})
      ofComplex (mapsTo_univ _ _) (ofComplex.continuousOn.mono fun z hz =>
        ⟨⟨z, hz⟩, mem_univ _, rfl⟩)).congr_right fun z hz => ?_
  rw [Function.comp_apply, hu, ofComplex_apply_of_im_pos hz]

/-- **Near discs are pairs** over a disc, after small symmetries, with equations that are zero. -/
private theorem exists_normal_pair (D : MarkedDisc k n) (h : IsSetting 𝒯 L R (chordCylinders L))
    (hc : ∀ T ∈ 𝒯, IsCylindrical T.acs ∧ EqOn T.weight (fun x => ‖x.2‖⁻¹) punctured)
    (hN : IsRetraction L N) (hδ₀ : δ < δ₀) (hV : HasRate 𝒯 L R (chordCylinders L) δ₀)
    (hD₀ : D.target ∈ 𝒯) (hD : D.IsSpread) (hmono : StrictMono D.point)
    (hdisc : IsEndDisc D.target L R (chordCylinders L) D.point c e D.map)
    (hu : ∀ z : ℍ, u z = D.map z) (hS : D.IsSlice N (Units.posSubgroup ℝ)) (hT : ∀ j, T j ∈ 𝒯)
    (hlim : TendstoTarget T D.target) {v : ℕ → HalfMap}
    (hv : ∀ j, v j ∈ cylinderMaps (T j) L R (chordCylinders L) c e) (hvu : Tendsto v atTop (𝓝 u))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ j in atTop, ∃ (p : ℝ × ℝ × ℝ) (ξ : ℂ → Vec) (q : Fin k × Fin 2 ⊕ Unit → ℝ),
      IsNearby N (T j).acs D.marks (endWeight D.marks δ δ) D.map D.closedPiece.motion ρ ξ q ∧
      (∀ i, ((changedForm D (T j).acs i).sum fun z ℓ => ℓ (ξ z)) = 0) ∧
      ∀ z : ℂ, 0 < z.im → 0 < (D.closedPiece.motion.map q z).im ∧
        nearby N (T j).acs (D.map z) (ξ z) =
          ((v j).affine p).toComplex (D.closedPiece.motion.map q z) := by
  have hmap := hdisc.contDiffOn
  have hconv := tendstoLocallyUniformlyOn_toComplex hvu hu
  obtain ⟨a, b, c', -, -, -, -, hn⟩ := hS.exists_isNormal h.isFamily hN hD₀
    (hmap.1.of_le (by simp)) hmap.2 (fun j z hz => (hD.form_mem j z hz).1)
    (fun j => (Compactness.contDiffOn_toComplex (hv j)).of_le (by simp)) hconv
    (h.tendstoLocallyUniformlyOn_fderiv hT hv hmap.1.continuousOn hmap.2 hconv)
  have hv' (j) : (v j).affine (a j, b j, c' j) ∈ cylinderMaps (T j) L R (chordCylinders L) c e :=
    (isSame_scale (hc _ (hT j)).1 (hc _ (hT j)).2 (Real.exp_pos _)).cylinderMaps_subset
      (h.affine_mem_cylinderMaps (hT j) (hv j) _)
  have hvu' : Tendsto (fun j => (v j).affine (a j, b j, c' j)) atTop (𝓝 u) :=
    tendsto_iff_isNearMap.2 fun ε hε => (hn 1 one_pos ε hε).mono fun j hj z hz hz' => by
      rw [← HalfMap.toComplex_coe, HalfMap.toComplex_affine _ _ z.im_pos, hu]
      exact hj.1 z hz hz'
  choose x w hx hw hvw using hv'
  have hw' (j) {z : ℂ} (hz : 0 < z.im) : ((v j).affine (a j, b j, c' j)).toComplex z = w j z := by
    rw [HalfMap.toComplex, hvw, ofComplex_apply_of_im_pos hz]
  obtain ⟨C, hC⟩ := hdisc.exists_isBoundedMap h hD₀
  obtain ⟨r, hr, K, -, hchart⟩ := hN.exists_chart h.isFamily h.isLagrangianCone C
  have hframe : ∀ᶠ j in atTop, ∀ i, ∀ z ∈ (D.form i).support,
      ‖(complexFrame D.target.acs (D.map z)).inverse.comp (complexFrame (T j).acs (D.map z))‖ ≤ 2 :=
    eventually_all.2 fun i => (eventually_all_finset _).2 fun z hz => Tendsto.eventually_le_const
      (ContinuousLinearMap.norm_id_le.trans_lt one_lt_two)
        (tendsto_frame h.isFamily hD₀ hlim (hmap.2 z (hD.form_mem i z hz).1)).norm
  filter_upwards [MarkedDisc.eventually_exists_isNearby h hN hδ₀ hV hD₀ hD hmono hdisc hT hlim hx hw
    ((tendstoLocallyUniformlyOn_toComplex hvu' hu).congr fun j z hz => hw' j hz)
      (ρ := min ρ (min (r / 2) (1 / 4))) (by positivity), hframe, hn r hr 1 one_pos]
    with j hj hj' hj''
  obtain ⟨ξ, q, h1, -, h2⟩ := hj
  obtain ⟨-, y, hy, hy'⟩ := hj''
  have hmem {z : ℂ} (hz : 0 < z.im) : z ∈ upperHalf \ D.marks :=
    ⟨hz.le, fun h3 => (D.isMarking.2 _ h3).not_gt hz⟩
  refine ⟨(a j, b j, c' j), ξ, q, h1.mono (min_le_left _ _), fun i => ?_, fun z hz => ?_⟩
  · rw [sum_changedForm, ← hy' i]
    refine Finset.sum_congr rfl fun z hz => congrArg _ ?_
    obtain ⟨hz0, hz1, hz2⟩ := hD.form_mem i z hz
    have h3 := ContinuousLinearMap.le_of_opNorm_le _ (hj' i z hz) (ξ z)
    have h4 := (h1.norm_le z (hmem hz0)).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h5 : nearby N D.target.acs (D.map z) ((complexFrame D.target.acs (D.map z)).inverse
        (complexFrame (T j).acs (D.map z) (ξ z))) = nearby N (T j).acs (D.map z) (ξ z) :=
      congrArg (bend N (D.map z)) (DFunLike.congr_fun
        (isInvertible_complexFrame h.isFamily hD₀ (hmap.2 z hz0)).self_comp_inverse _)
    have h6 := ((hchart D.target hD₀ (D.map z) (hmap.2 z hz0) (hC.norm_le z (hmem hz0))).2.1 _ (y z)
      (h3.trans (by linarith)) (hy i z hz).1).1
    rw [ContinuousLinearMap.comp_apply, h5, h2 z (hmem hz0),
      MarkedDisc.closedPiece_map_of_mem hD q hz1.le fun i => (hz2 i).le, (hy i z hz).2, ← hw' j hz0,
      HalfMap.toComplex_affine _ _ hz0] at h6
    simpa [relDist, sub_eq_zero] using h6
  · have h3 := hD.isMotion.im_map_pos (fun z => (h1.norm_part_le z).trans
      ((min_le_right _ _).trans (min_le_right _ _))) hz
    exact ⟨h3, (h2 z (hmem hz)).trans (hw' j h3).symm⟩

/-- **There is one disc only** near a rigid disc, up to the symmetries. -/
theorem MarkedDisc.eventually_isMoved (D : MarkedDisc k n)
    (h : IsSetting 𝒯 L R (chordCylinders L))
    (hc : ∀ T ∈ 𝒯, IsCylindrical T.acs ∧ EqOn T.weight (fun x => ‖x.2‖⁻¹) punctured)
    (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hV : HasRate 𝒯 L R (chordCylinders L) δ₀)
    (hD₀ : D.target ∈ 𝒯) (hD : D.IsSpread) (hmono : StrictMono D.point)
    (hdisc : IsEndDisc D.target L R (chordCylinders L) D.point c e D.map)
    (hf : D.closedPiece.IsFramed 𝒯 L N m C M (endWeight D.marks δ δ)) (hu : ∀ z : ℍ, u z = D.map z)
    (hS : D.IsSlice N (Units.posSubgroup ℝ)) (hT : ∀ j, T j ∈ 𝒯) (hlim : TendstoTarget T D.target)
    {v v' : ℕ → HalfMap} (hv : ∀ j, v j ∈ cylinderMaps (T j) L R (chordCylinders L) c e)
    (hv' : ∀ j, v' j ∈ cylinderMaps (T j) L R (chordCylinders L) c e) (hvu : Tendsto v atTop (𝓝 u))
    (hvu' : Tendsto v' atTop (𝓝 u)) :
    ∀ᶠ j in atTop, HalfMap.IsMoved (Units.posSubgroup ℝ) (v j) (v' j) := by
  have hmem {z : ℂ} (hz : 0 < z.im) : z ∈ upperHalf \ D.marks :=
    ⟨hz.le, fun h3 => (D.isMarking.2 _ h3).not_gt hz⟩
  obtain ⟨ρ, hρ, M', h1⟩ := exists_pair D h hc hN hδ hδ₀ hV hD₀ hdisc hf hT hlim
    (f := fun j => changedForm D (T j).acs) (fun j i z hz => hmem (hD.form_mem i z
      (Finsupp.support_sub.trans (Finset.union_subset Finsupp.support_onFinset_subset subset_rfl)
        hz)).1) fun η hη => eventually_changedForm D h.isFamily hD₀ hlim
          (fun i z hz => hdisc.contDiffOn.2 z (hD.form_mem i z hz).1) _ hη
  have hρ' : 0 < min ρ (1 / 4) := by positivity
  filter_upwards [h1,
    exists_normal_pair D h hc hN hδ₀ hV hD₀ hD hmono hdisc hu hS hT hlim hv hvu hρ',
    exists_normal_pair D h hc hN hδ₀ hV hD₀ hD hmono hdisc hu hS hT hlim hv' hvu' hρ']
    with j hj hj₁ hj₂
  obtain ⟨ξ, q, -, hq, -⟩ := hj
  obtain ⟨p₁, ξ₁, q₁, h₁, h₁', hp₁⟩ := hj₁
  obtain ⟨p₂, ξ₂, q₂, h₂, h₂', hp₂⟩ := hj₂
  obtain ⟨hξ₁, rfl⟩ := hq ξ₁ q₁ (h₁.mono (min_le_left _ _)) h₁'
  obtain ⟨hξ₂, rfl⟩ := hq ξ₂ q₂ (h₂.mono (min_le_left _ _)) h₂'
  have hsmall : D.closedPiece.motion.IsSmall q₂ := fun z =>
    (h₂.norm_part_le z).trans (min_le_right _ _)
  have heq : (v j).affine p₁ = (v' j).affine p₂ := by
    ext1 y
    obtain ⟨z, hz, hzy⟩ := (hD.isMotion.bijOn q₂ hsmall).surjOn y.im_pos.le
    have hz0 : 0 < z.im := lt_of_le_of_ne hz fun h0 => y.im_pos.ne' (by
      rw [← coe_im, ← hzy, ← show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl h0]
      exact hD.isMotion.im_eq_zero q₂ hsmall z.re)
    rw [← HalfMap.toComplex_coe, ← HalfMap.toComplex_coe, ← hzy, ← (hp₁ z hz0).2, ← (hp₂ z hz0).2,
      hξ₁ (hmem hz0), hξ₂ (hmem hz0)]
  have hmoved (w : HalfMap) (p) : HalfMap.IsMoved (Units.posSubgroup ℝ) w (w.affine p) :=
    ⟨_, Units.mk0 _ (Real.exp_ne_zero p.2.2), Real.exp_pos _, rfl⟩
  exact (HalfMap.isMoved_equivalence _).trans (hmoved _ p₁)
    (heq ▸ (HalfMap.isMoved_equivalence _).symm (hmoved _ p₂))

end KnotContact.Gluing

end
