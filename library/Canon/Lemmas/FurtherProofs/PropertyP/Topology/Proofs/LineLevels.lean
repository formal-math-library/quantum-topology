/-
Connected levels of maps to the circle that turn along lines.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Lines
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SheetCopy

/-!
# Levels along lines

Let `Θ` be the lines along which a map `E` turns outside a side, and let a second map `G` turn along
them.  Through a closed curve on which `G` has a degree the points with `G = -1` climb from the
beginnings of the lines to their ends.  So if the level `-1` of `G` is linked far from the side, and
if the parts of the edge of either sign can be searched from the sutures, it is connected outside
the side.

## Main results

* `FurtherProofs.PropertyP.IsTurnAngle.ladder`
* `FurtherProofs.PropertyP.IsTurnAngle.edge`
* `FurtherProofs.PropertyP.IsLinked.isPreconnected`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] {h : N → ℝ} {E G : N → ℂ} {Θ : ℝ → N → N}
  {J : N → ℝ → ℝ} {U U' : Set N}

/-- Where a map takes a value on a line outside the side, it takes it on all lines nearby. -/
theorem IsTurnAngle.eventually_exists (T : IsTurnAngle h Θ G J) (hh : Continuous h)
    (hG : Continuous G) (hG1 : ∀ x, ‖G x‖ = 1) (hΘ : Continuous fun p : ℝ × N => Θ p.1 p.2)
    (hU : IsOpen U) {x : N} {t : ℝ} (ht : h (Θ t x) < 0) (hx : Θ t x ∈ U) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ y in 𝓝 x, ∃ s ∈ Ioo (t - η) (t + η), G (Θ s y) = G (Θ t x) ∧ h (Θ s y) < 0 ∧ Θ s y ∈ U := by
  have hne : ∀ y, G y ≠ 0 := fun y h0 => by simpa [h0] using hG1 y
  -- next to the point all is outside and in the open set
  have hW : IsOpen {p : ℝ × N | h (Θ p.1 p.2) < 0 ∧ Θ p.1 p.2 ∈ U} :=
    (isOpen_lt (hh.comp hΘ) continuous_const).inter (hU.preimage hΘ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 ((hW.preimage (continuous_id.prodMk
    (continuous_const (y := x)))).mem_nhds (show t ∈ _ from ⟨ht, hx⟩))
  obtain ⟨η', hη', hη1, hη2⟩ : ∃ η' > 0, η' < η ∧ η' < ρ :=
    ⟨min η ρ / 2, by positivity, (half_lt_self (by positivity)).trans_le (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  have hin : ∀ s ∈ Icc (t - η') (t + η'), h (Θ s x) < 0 ∧ Θ s x ∈ U := fun s hs =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have h1 : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc (t - η') (t + η'), h (Θ s y) < 0 ∧ Θ s y ∈ U :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (hW.preimage continuous_swap).mem_nhds (hin s hs)
  -- the angle that is missing
  have hδ : ContinuousAt (fun y => arg (G x / G y)) x :=
    ContinuousAt.comp (g := arg)
      (continuousAt_arg (by rw [div_self (hne x)]; exact one_mem_slitPlane))
      (continuousAt_const.div hG.continuousAt (hne x))
  have hmono := T.strictMonoOn x (t - η') (t + η') fun s hs => (hin s ⟨hs.1.le, hs.2.le⟩).1
  have hJ : ∀ s, Continuous fun y => J y s := fun s =>
    T.continuous.comp (continuous_id.prodMk continuous_const)
  have h2 : ∀ᶠ y in 𝓝 x, J y (t - η') < J x t + arg (G x / G y) := by
    refine (hJ _).continuousAt.eventually_lt (continuousAt_const.add hδ) ?_
    rw [div_self (hne x), arg_one, add_zero]
    exact hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have h3 : ∀ᶠ y in 𝓝 x, J x t + arg (G x / G y) < J y (t + η') := by
    refine (continuousAt_const.add hδ).eventually_lt (hJ _).continuousAt ?_
    change J x t + arg (G x / G x) < J x (t + η')
    rw [div_self (hne x), arg_one, add_zero]
    exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  have hJy : Continuous fun s => J y s := T.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨s, hs, hsJ⟩ := intermediate_value_Icc (by linarith : t - η' ≤ t + η') hJy.continuousOn
    ⟨hy2.le, hy3.le⟩
  replace hsJ : J y s = J x t + arg (G x / G y) := hsJ
  refine ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_, hy1 s hs⟩
  have h4 := norm_mul_exp_arg_mul_I (G x / G y)
  rw [norm_div, hG1, hG1, div_one, ofReal_one, one_mul] at h4
  rw [T.apply_eq, T.apply_eq, hsJ, ofReal_add, add_mul, exp_add, h4, mul_assoc,
    div_mul_cancel₀ _ (hne y)]

/-- The points of a family of lines at which a closed condition holds for some time in an interval
are closed. -/
theorem isClosed_setOf_exists_Icc {Y : Type*} [TopologicalSpace Y] {C : Set (Y × ℝ)}
    (hC : IsClosed C) (a b : ℝ) : IsClosed {y | ∃ t ∈ Icc a b, (y, t) ∈ C} := by
  have h1 := isClosedMap_fst_of_compactSpace (X := Y) (Y := Icc a b) _
    (hC.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  convert h1 using 1
  ext y
  constructor
  · rintro ⟨t, ht, hy⟩
    exact ⟨(y, ⟨t, ht⟩), hy, rfl⟩
  · rintro ⟨⟨y', t⟩, hy, rfl⟩
    exact ⟨t, t.2, hy⟩

/-- **The ladder.** Along a closed curve on which `G` has a degree that is not zero, the points on
the lines through the curve where `G` is `-1` climb to the end of the lines.  So if two open sets
separate these points, and the beginnings lie in the first, the ends do not all lie in the second,
and if they lie in the first as well, all points do. -/
theorem IsTurnAngle.ladder (T : IsTurnAngle h Θ G J) (hΘ : Continuous fun p : ℝ × N => Θ p.1 p.2)
    {a b : ℝ} (hab : a < b) {c : ℝ → N} (hc : Continuous c) (hper : Periodic c 1) {n : ℤ}
    (hn : n ≠ 0) (hdeg : HasDegree G c n) (hout : ∀ τ, ∀ t ∈ Ioo a b, h (Θ t (c τ)) < 0)
    (hU : IsOpen U) (hU' : IsOpen U')
    (hcov : ∀ τ, ∀ t ∈ Icc a b, G (Θ t (c τ)) = -1 → Θ t (c τ) ∈ U ∨ Θ t (c τ) ∈ U')
    (hdis : ∀ τ, ∀ t ∈ Icc a b, G (Θ t (c τ)) = -1 → Θ t (c τ) ∈ U → Θ t (c τ) ∉ U')
    (hbot : ∀ τ, G (Θ a (c τ)) = -1 → Θ a (c τ) ∈ U') :
    (¬ ∀ τ, G (Θ b (c τ)) = -1 → Θ b (c τ) ∈ U) ∧ ((∀ τ, G (Θ b (c τ)) = -1 → Θ b (c τ) ∈ U') →
      ∀ τ, ∀ t ∈ Icc a b, G (Θ t (c τ)) = -1 → Θ t (c τ) ∈ U') := by
  obtain ⟨θ, hθ, hθ1, hθG⟩ := hdeg
  set P : ℝ → ℝ → ℝ := fun τ t => 2 * Real.pi * θ τ + J (c τ) t
  have hP : ∀ τ t, G (Θ t (c τ)) = exp (P τ t * I) := fun τ t => by
    rw [T.apply_eq, hθG, ← exp_add]
    congr 1
    simp only [P]
    push_cast
    ring
  have hPc : Continuous fun p : ℝ × ℝ => P p.1 p.2 :=
    (continuous_const.mul (hθ.comp continuous_fst)).add
      (T.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd))
  have hPt : ∀ t, Continuous fun τ => P τ t := fun t =>
    hPc.comp (continuous_id.prodMk continuous_const)
  have hmono : ∀ τ, StrictMonoOn (P τ) (Icc a b) := fun τ s hs t ht hst =>
    (add_lt_add_iff_left _).2 (T.strictMonoOn (c τ) a b (hout τ) hs ht hst)
  -- the angle grows or falls along the curve
  obtain ⟨M, hM⟩ : ∃ M, ∀ τ, ∀ t ∈ Icc a b, |P τ t - 2 * Real.pi * n * τ| ≤ M := by
    have h1 : Continuous fun p : ℝ × ℝ => P p.1 p.2 - 2 * Real.pi * n * p.1 :=
      hPc.sub (continuous_const.mul continuous_fst)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
      (Icc (0 : ℝ) 1 ×ˢ Icc a b)).exists_bound_of_continuousOn h1.continuousOn
    refine ⟨M, fun τ t ht => ?_⟩
    have h2 : Periodic (fun τ => P τ t - 2 * Real.pi * n * τ) 1 := fun τ => by
      simp only [P]
      rw [hper, hθ1]
      ring
    obtain ⟨σ, hσ, h3⟩ := h2.exists_mem_Ico₀ one_pos τ
    rw [show P τ t - 2 * Real.pi * n * τ = P σ t - 2 * Real.pi * n * σ from h3]
    exact hM (σ, t) ⟨⟨hσ.1, hσ.2.le⟩, ht⟩
  have hn' : (2 * Real.pi * n : ℝ) ≠ 0 := by
    have := Real.pi_pos
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    positivity
  have hlow : ∀ φ, ∃ τ, P τ b ≤ φ := fun φ => by
    refine ⟨(φ - M) / (2 * Real.pi * n), ?_⟩
    have := (abs_le.1 (hM ((φ - M) / (2 * Real.pi * n)) b ⟨hab.le, le_rfl⟩)).2
    rw [mul_div_cancel₀ _ hn'] at this
    linarith
  have hhigh : ∀ φ, ∃ τ, φ ≤ P τ a := fun φ => by
    refine ⟨(φ + M) / (2 * Real.pi * n), ?_⟩
    have := (abs_le.1 (hM ((φ + M) / (2 * Real.pi * n)) a ⟨le_rfl, hab.le⟩)).1
    rw [mul_div_cancel₀ _ hn'] at this
    linarith
  have hK : ∀ {V : Set N}, IsOpen V → ∀ φ : ℝ,
      IsClosed {τ | ∃ t ∈ Icc a b, P τ t = φ ∧ Θ t (c τ) ∉ V} := fun hV φ =>
    isClosed_setOf_exists_Icc (C := {p : ℝ × ℝ | P p.1 p.2 = φ ∧ Θ p.2 (c p.1) ∉ _})
      ((isClosed_eq hPc continuous_const).inter (hV.isClosed_compl.preimage
        (hΘ.comp (continuous_snd.prodMk (hc.comp continuous_fst))))) a b
  have hmid : ∀ {φ τ}, P τ a ≤ φ → φ ≤ P τ b → ∃ t ∈ Icc a b, P τ t = φ := fun h1 h2 =>
    intermediate_value_Icc hab.le (hPc.comp (continuous_const.prodMk continuous_id)).continuousOn
      ⟨h1, h2⟩
  have hma : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hmb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  refine ⟨fun htop => ?_, fun htop τ₀ t₀ ht₀ hG₀ => ?_⟩
  · have hG : ∀ {τ t}, P τ t = Real.pi → G (Θ t (c τ)) = -1 := fun h1 => by
      rw [hP, h1, exp_pi_mul_I]
    obtain ⟨τ, -, h1, h2⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _
      ((isClosed_le (hPt b) continuous_const).union (hK hU' Real.pi))
      ((isClosed_le continuous_const (hPt a)).union (hK hU Real.pi)) (fun τ _ => by
        rcases le_total (P τ b) Real.pi with h1 | h1
        · exact .inl (.inl h1)
        rcases le_total Real.pi (P τ a) with h2 | h2
        · exact .inr (.inl h2)
        obtain ⟨t, ht, h3⟩ := hmid h2 h1
        by_cases h4 : Θ t (c τ) ∈ U'
        · exact .inr (.inr ⟨t, ht, h3, fun h5 => hdis τ t ht (hG h3) h5 h4⟩)
        · exact .inl (.inr ⟨t, ht, h3, h4⟩))
      ((hlow Real.pi).imp fun τ h => ⟨trivial, .inl h⟩)
      ((hhigh Real.pi).imp fun τ h => ⟨trivial, .inl h⟩)
    rcases h1 with h1 | ⟨t, ht, h1, h3⟩ <;> rcases h2 with h2 | ⟨s, hs, h2, h4⟩
    · exact ((hmono τ hma hmb hab).trans_le (le_trans h1 h2)).false
    · have h5 : b ≤ s := (hmono τ).le_iff_le hmb hs |>.1 (h1.trans h2.ge)
      obtain rfl := hs.2.antisymm h5
      exact h4 (htop τ (hG h2))
    · have h5 : t ≤ a := (hmono τ).le_iff_le ht hma |>.1 (h1.le.trans h2)
      obtain rfl := h5.antisymm ht.1
      exact h3 (hbot τ (hG h1))
    · obtain rfl := (hmono τ).injOn ht hs (h1.trans h2.symm)
      exact (hcov τ t ht (hG h1)).elim h4 h3
  · by_contra h0
    have hG : ∀ {τ t}, P τ t = P τ₀ t₀ → G (Θ t (c τ)) = -1 := fun h1 => by rw [hP, h1, ← hP, hG₀]
    obtain ⟨τ, -, ⟨t, ht, h1, h3⟩, h2⟩ := isPreconnected_closed_iff.1 isPreconnected_univ _ _
      (hK hU' (P τ₀ t₀)) (((isClosed_le (hPt b) continuous_const).union
        (isClosed_le continuous_const (hPt a))).union (hK hU (P τ₀ t₀))) (fun τ _ => by
        rcases le_total (P τ b) (P τ₀ t₀) with h1 | h1
        · exact .inr (.inl (.inl h1))
        rcases le_total (P τ₀ t₀) (P τ a) with h2 | h2
        · exact .inr (.inl (.inr h2))
        obtain ⟨t, ht, h3⟩ := hmid h2 h1
        by_cases h4 : Θ t (c τ) ∈ U'
        · exact .inr (.inr ⟨t, ht, h3, fun h5 => hdis τ t ht (hG h3) h5 h4⟩)
        · exact .inl ⟨t, ht, h3, h4⟩)
      ⟨τ₀, trivial, t₀, ht₀, rfl, h0⟩ ((hlow (P τ₀ t₀)).imp fun τ h => ⟨trivial, .inl (.inl h)⟩)
    rcases h2 with (h2 | h2) | ⟨s, hs, h2, h4⟩
    · have h5 : b ≤ t := (hmono τ).le_iff_le hmb ht |>.1 (h2.trans h1.ge)
      obtain rfl := ht.2.antisymm h5
      exact h3 (htop τ (hG h1))
    · have h5 : t ≤ a := (hmono τ).le_iff_le ht hma |>.1 (h1.le.trans h2)
      obtain rfl := h5.antisymm ht.1
      exact h3 (hbot τ (hG h1))
    · obtain rfl := (hmono τ).injOn ht hs (h1.trans h2.symm)
      exact (hcov τ t ht (hG h1)).elim h4 h3

/-- The lines, between the times `a` and `b`, with a point at which `G = -1` off an open set form a
closed set. -/
theorem isClosed_exists_notMem (hG : Continuous G) (hΘ : Continuous fun p : ℝ × N => Θ p.1 p.2)
    {a b : N → ℝ} (ha : Continuous a) (hb : Continuous b) {R : ℝ} (hR : ∀ x, -R ≤ a x ∧ b x ≤ R)
    (hU' : IsOpen U') : IsClosed {y | ∃ t ∈ Icc (a y) (b y), G (Θ t y) = -1 ∧ Θ t y ∉ U'} := by
  have h1 : Continuous fun p : N × ℝ => Θ p.2 p.1 := hΘ.comp continuous_swap
  have h2 := isClosed_setOf_exists_Icc (C := {p : N × ℝ | (a p.1 ≤ p.2 ∧ p.2 ≤ b p.1) ∧
    G (Θ p.2 p.1) = -1 ∧ Θ p.2 p.1 ∉ U'}) (((isClosed_le (ha.comp continuous_fst)
      continuous_snd).inter (isClosed_le continuous_snd (hb.comp continuous_fst))).inter
      ((isClosed_eq (hG.comp h1) continuous_const).inter (hU'.isClosed_compl.preimage h1))) (-R) R
  convert h2 using 1
  ext y
  exact ⟨fun ⟨t, ht, h3⟩ => ⟨t, ⟨(hR y).1.trans ht.1, ht.2.trans (hR y).2⟩, ht, h3⟩,
    fun ⟨t, _, ht, h3⟩ => ⟨t, ht, h3⟩⟩

/-- On lines through a connected set whose ends lie in one of two open sets that separate the points
where `G` is `-1`, all these points do as soon as they do on one line. -/
theorem IsTurnAngle.spread (T : IsTurnAngle h Θ G J) (hh : Continuous h) (hG : Continuous G)
    (hG1 : ∀ x, ‖G x‖ = 1) (hΘ : Continuous fun p : ℝ × N => Θ p.1 p.2) {a b : N → ℝ}
    (ha : Continuous a) (hb : Continuous b) {R : ℝ} (hR : ∀ x, -R ≤ a x ∧ b x ≤ R) {A : Set N}
    (hA : IsPreconnected A) (hout : ∀ x ∈ A, ∀ t ∈ Ioo (a x) (b x), h (Θ t x) < 0)
    (hU : IsOpen U) (hU' : IsOpen U') (hcov : ∀ x, h x < 0 → G x = -1 → x ∈ U ∨ x ∈ U')
    (hdis : ∀ x, h x < 0 → G x = -1 → x ∈ U → x ∉ U')
    (hbot : ∀ x ∈ A, G (Θ (a x) x) = -1 → Θ (a x) x ∈ U')
    (htop : ∀ x ∈ A, G (Θ (b x) x) = -1 → Θ (b x) x ∈ U') {x₀ : N} (hx₀ : x₀ ∈ A)
    (h₀ : ∀ t ∈ Icc (a x₀) (b x₀), G (Θ t x₀) = -1 → Θ t x₀ ∈ U') {x : N} (hx : x ∈ A) {t : ℝ}
    (ht : t ∈ Icc (a x) (b x)) (hGx : G (Θ t x) = -1) : Θ t x ∈ U' := by
  have hS := isClosed_exists_notMem hG hΘ ha hb hR hU'
  set S := {y | ∃ t ∈ Icc (a y) (b y), G (Θ t y) = -1 ∧ Θ t y ∉ U'}
  have hint : ∀ y ∈ A, y ∈ S → y ∈ interior S := fun y hy ⟨s, hs, h1, h2⟩ => by
    have hs' : s ∈ Ioo (a y) (b y) := ⟨hs.1.lt_of_ne fun h3 => h2 (h3 ▸ hbot y hy (h3 ▸ h1)),
      hs.2.lt_of_ne fun h3 => h2 (h3 ▸ htop y hy (h3 ▸ h1))⟩
    have h3 := hout y hy s hs'
    obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, a y < s - η ∧ s + η < b y := by
      refine ⟨min (s - a y) (b y - s) / 2, ?_, ?_, ?_⟩
      · have := lt_min (sub_pos.2 hs'.1) (sub_pos.2 hs'.2)
        positivity
      · have := min_le_left (s - a y) (b y - s)
        have := hs'.1
        linarith
      · have := min_le_right (s - a y) (b y - s)
        have := hs'.2
        linarith
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [T.eventually_exists hh hG hG1 hΘ hU h3 ((hcov _ h3 h1).resolve_right h2) hη,
      ha.continuousAt.eventually_lt_const hη1, hb.continuousAt.eventually_const_lt hη2]
      with z hz hza hzb
    obtain ⟨r, hr, h4, h5, h6⟩ := hz
    exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, h4.trans h1, hdis _ h5 (h4.trans h1) h6⟩
  by_contra h1
  have h2 := hA.subset_left_of_subset_union isOpen_interior hS.isOpen_compl
    (disjoint_left.2 fun y hy hy' => hy' (interior_subset hy))
    (fun y hy => (em (y ∈ S)).imp (hint y hy) id) ⟨x, hx, hint x hx ⟨t, ht, hGx, h1⟩⟩
  obtain ⟨s, hs, h3, h4⟩ := interior_subset (h2 hx₀)
  exact h4 (h₀ s hs h3)

/-- The points on whose lines, up to the time `e`, all points after the first with `G = 1` at which
`G = -1` lie in the set `U`. -/
def laterIn (Θ : ℝ → N → N) (G : N → ℂ) (e : N → ℝ) (U : Set N) : Set N :=
  {z | ∀ s t, 0 ≤ s → s ≤ t → t ≤ e z → G (Θ s z) = 1 → G (Θ t z) = -1 → Θ t z ∈ U}

variable {e : N → ℝ}

/-- These points are an open set. -/
theorem isOpen_laterIn (hG : Continuous G) (hΘ : Continuous fun p : ℝ × N => Θ p.1 p.2)
    (he : Continuous e) {R : ℝ} (heR : ∀ x, e x ≤ R) (hU' : IsOpen U') :
    IsOpen (laterIn Θ G e U') := by
  have h1 : IsClosed {p : (N × ℝ) × ℝ | p.1.2 ≤ p.2 ∧ p.2 ≤ e p.1.1 ∧ G (Θ p.1.2 p.1.1) = 1 ∧
      G (Θ p.2 p.1.1) = -1 ∧ Θ p.2 p.1.1 ∉ U'} := by
    have h2 : Continuous fun p : (N × ℝ) × ℝ => Θ p.1.2 p.1.1 :=
      hΘ.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_fst.comp continuous_fst))
    have h3 : Continuous fun p : (N × ℝ) × ℝ => Θ p.2 p.1.1 :=
      hΘ.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
    exact (isClosed_le (continuous_snd.comp continuous_fst) continuous_snd).inter
      ((isClosed_le continuous_snd (he.comp (continuous_fst.comp continuous_fst))).inter
      ((isClosed_eq (hG.comp h2) continuous_const).inter
      ((isClosed_eq (hG.comp h3) continuous_const).inter (hU'.isClosed_compl.preimage h3))))
  have h2 := isClosed_setOf_exists_Icc (isClosed_setOf_exists_Icc h1 0 R) 0 R
  convert h2.isOpen_compl using 1
  ext z
  simp only [laterIn, mem_ofPred_eq, mem_compl_iff]
  constructor
  · rintro h ⟨s, hs, t, ht, hst, hte, hs1, ht1, hn⟩
    exact hn (h s t hs.1 hst hte hs1 ht1)
  · intro h s t hs hst hte hs1 ht1
    by_contra hn
    exact h ⟨s, ⟨hs, (hst.trans hte).trans (heR z)⟩, t, ⟨hs.trans hst, hte.trans (heR z)⟩, hst, hte,
      hs1, ht1, hn⟩

section Edge

variable (T : IsTurnAngle h Θ G J) (hh : Continuous h) (hG : Continuous G) (hG1 : ∀ x, ‖G x‖ = 1)
  (hΘ : Continuous fun p : ℝ × N => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x) (he : Continuous e)
  (hU : IsOpen U) (hU' : IsOpen U')
  (hcov : ∀ x, h x < 0 → G x = -1 → x ∈ U ∨ x ∈ U')
  (hdis : ∀ x, h x < 0 → G x = -1 → x ∈ U → x ∉ U') {z : N}
  (hout : ∀ t ∈ Ioo 0 (e z), h (Θ t z) < 0) (hend : G (Θ (e z) z) = -1 → Θ (e z) z ∈ U')

include T hh hG hG1 hΘ he hU hcov hdis hout hend in
/-- A line on which the condition fails is next to others on which it fails. -/
theorem eventually_notMem_laterIn (h0 : ∀ x, Θ 0 x = x) (hz : z ∉ laterIn Θ G e U') :
    ∀ᶠ y in 𝓝 z, (G z = 1 → (G y).im < 0) → y ∉ laterIn Θ G e U' := by
  simp only [laterIn, mem_ofPred_eq, not_forall, exists_prop] at hz
  obtain ⟨s, t, hs, hst, hte, hs1, ht1, hn⟩ := hz
  have hst' : s < t := hst.lt_of_ne fun h1 => by
    rw [h1, ht1] at hs1
    norm_num at hs1
  have hte' : t < e z := hte.lt_of_ne fun h1 => hn (h1 ▸ hend (h1 ▸ ht1))
  have ht : h (Θ t z) < 0 := hout t ⟨hs.trans_lt hst', hte'⟩
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η > 0, 2 * η < t - s ∧ t + 2 * η < e z := by
    refine ⟨min (t - s) (e z - t) / 4, ?_, ?_, ?_⟩
    · have := lt_min (sub_pos.2 hst') (sub_pos.2 hte')
      positivity
    · have := min_le_left (t - s) (e z - t)
      linarith
    · have := min_le_right (t - s) (e z - t)
      linarith
  have hlate := T.eventually_exists hh hG hG1 hΘ hU ht ((hcov _ ht ht1).resolve_right hn) hη
  have hearly : ∀ᶠ y in 𝓝 z, (G z = 1 → (G y).im < 0) →
      ∃ r, 0 ≤ r ∧ r < s + η ∧ G (Θ r y) = 1 := by
    rcases hs.eq_or_lt with rfl | hs0
    · have hGz : G z = 1 := by rw [← h0 z, hs1]
      have h1 := T.strictMonoOn z 0 t (fun r hr => hout r ⟨hr.1, hr.2.trans hte'⟩)
        ⟨le_rfl, hst⟩ ⟨by positivity, by linarith⟩ (half_pos hη)
      have hJ : Continuous fun y => J y (η / 2) :=
        T.continuous.comp (continuous_id.prodMk continuous_const)
      have h2 : ContinuousAt (fun y => -arg (G y)) z := (ContinuousAt.comp (g := arg)
        (continuousAt_arg (by rw [hGz]; exact one_mem_slitPlane)) hG.continuousAt).neg
      filter_upwards [h2.eventually_lt hJ.continuousAt (by
        rw [hGz, arg_one, neg_zero]
        rwa [T.zero] at h1)] with y hy hy1
      have h3 : arg (G y) < 0 := arg_neg_iff.2 (hy1 hGz)
      have hJy : Continuous fun r => J y r :=
        T.continuous.comp (continuous_const.prodMk continuous_id)
      obtain ⟨r, hr, hr1⟩ := intermediate_value_Icc (half_pos hη).le hJy.continuousOn
        (show -arg (G y) ∈ Icc (J y 0) (J y (η / 2)) from ⟨by rw [T.zero]; linarith, hy.le⟩)
      refine ⟨r, hr.1, by linarith [hr.2], ?_⟩
      replace hr1 : J y r = -arg (G y) := hr1
      have h4 := norm_mul_exp_arg_mul_I (G y)
      rw [hG1, ofReal_one, one_mul] at h4
      rw [T.apply_eq, hr1]
      nth_rw 2 [← h4]
      rw [← exp_add]
      simp
    · filter_upwards [T.eventually_exists hh hG hG1 hΘ isOpen_univ (hout s ⟨hs0, hst'.trans hte'⟩)
        (mem_univ _) (lt_min hη hs0)] with y hy _
      obtain ⟨r, hr, hr1, -, -⟩ := hy
      have h1 := min_le_left η s
      have h2 := min_le_right η s
      exact ⟨r, by linarith [hr.1], by linarith [hr.2], hr1.trans hs1⟩
  filter_upwards [hlate, hearly, he.continuousAt.eventually_const_lt hη2] with y h1 h2 h3 h4 h5
  obtain ⟨t', ht', h6, h7, h8⟩ := h1
  obtain ⟨r, hr, hr1, hr2⟩ := h2 h4
  exact hdis _ h7 (h6.trans ht1) h8 (h5 r t' hr (by linarith [ht'.1]) (by linarith [ht'.2]) hr2
    (h6.trans ht1))

include T hh hG hG1 hΘ hU hcov hdis hout hend in
/-- Where the condition holds on whole lines as close as one likes, it holds. -/
theorem mem_laterIn_of_frequently {b : ℝ} (hb : e z ≤ b)
    (hz : ∃ᶠ x in 𝓝 z, ∀ t ∈ Icc 0 b, G (Θ t x) = -1 → Θ t x ∈ U') : z ∈ laterIn Θ G e U' := by
  intro s t hs hst hte hs1 ht1
  by_contra hn
  have hst' : s < t := hst.lt_of_ne fun h1 => by
    rw [h1, ht1] at hs1
    norm_num at hs1
  have hte' : t < e z := hte.lt_of_ne fun h1 => hn (h1 ▸ hend (h1 ▸ ht1))
  have ht : h (Θ t z) < 0 := hout t ⟨hs.trans_lt hst', hte'⟩
  obtain ⟨x, h1, r, hr, h2, h3, h4⟩ := (hz.and_eventually (T.eventually_exists hh hG hG1 hΘ hU ht
    ((hcov _ ht ht1).resolve_right hn) (lt_min (hs.trans_lt hst') (sub_pos.2 hte')))).exists
  have h5 := min_le_left t (e z - t)
  have h6 := min_le_right t (e z - t)
  exact hdis _ h3 (h2.trans ht1) h4 (h1 r ⟨by linarith [hr.1], by linarith [hr.2]⟩ (h2.trans ht1))

end Edge

/-- The angle of a number of norm one in the left half plane. -/
theorem eq_neg_exp_arcsin {w : ℂ} (hw : ‖w‖ = 1) (hre : w.re < 0) :
    w = -exp ((-Real.arcsin w.im : ℝ) * I) := by
  have h1 : w.re * w.re + w.im * w.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hw, one_pow]
  have h2 : |w.im| ≤ 1 := hw ▸ abs_im_le_norm w
  apply Complex.ext
  · rw [neg_re, exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_arcsin, eq_neg_iff_add_eq_zero,
      show 1 - w.im ^ 2 = (-w.re) ^ 2 by linear_combination -h1, Real.sqrt_sq (by linarith)]
    ring
  · rw [neg_im, exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_arcsin (abs_le.1 h2).1 (abs_le.1 h2).2,
      neg_neg]

/-- The lines backwards are lines for the conjugate map. -/
theorem HasLines.symm (L : HasLines h E Θ) :
    HasLines h (fun x => conj (E x)) fun t => Θ (-t) := by
  have hback : ∀ x t, Θ t (Θ (-t) x) = x := fun x t => by rw [← L.add, add_neg_cancel, L.zero]
  refine ⟨L.continuous.comp (continuous_fst.neg.prodMk continuous_snd), fun x => by
    rw [neg_zero, L.zero], fun s t x => by rw [neg_add, L.add], fun x t ht hx => ?_,
    fun x hx u t hu ht hut hEx => ?_, fun x hx u t hu ht hut hEx => ?_⟩
  · have h1 := L.turn (Θ (-t) x) t ht fun s hs => by
      rw [← L.add, show s + -t = -(t - s) by ring]
      exact hx _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
    rw [hback] at h1
    rw [h1, map_mul, ← exp_conj, ← mul_assoc, ← exp_add]
    simp
  · have h1 := L.backward x hx u t hu ht hut (by
      rw [← conj_conj (E x), hEx, map_neg, ← exp_conj]
      simp)
    refine ⟨h1.1, ?_⟩
    rw [h1.2, map_neg, ← exp_conj]
    simp
  · have h1 := L.forward x hx u t hu ht hut (by
      rw [← conj_conj (E x), hEx, map_neg, ← exp_conj]
      simp)
    rw [neg_neg]
    refine ⟨h1.1, ?_⟩
    rw [h1.2, map_neg, ← exp_conj]
    simp

/-- The angle by which the conjugate map turns along lines backwards. -/
theorem IsTurnAngle.symm (T : IsTurnAngle h Θ G J) :
    IsTurnAngle h (fun t => Θ (-t)) (fun x => conj (G x)) fun x t => -J x (-t) := by
  refine ⟨(T.continuous.comp (continuous_fst.prodMk continuous_snd.neg)).neg, fun x => by
    rw [neg_zero, T.zero, neg_zero], fun x t => ?_, fun x a b hab s hs t ht hst => ?_⟩
  · rw [T.apply_eq, map_mul, ← exp_conj]
    simp
  · exact neg_lt_neg (T.strictMonoOn x (-b) (-a) (fun r hr => by
      simpa using hab (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (neg_lt_neg hst))

section Forward

variable (L : HasLines h E Θ) (T : IsTurnAngle h Θ G J) (hh : Continuous h)
    (hE : Continuous E) (hE1 : ∀ x, ‖E x‖ = 1) (hre : ∀ x, h x = 0 → (E x).re < 0)
    (hG : Continuous G) (hG1 : ∀ x, ‖G x‖ = 1) {v : ℝ}
    (hv : v ∈ Ioo (Real.pi / 2) (3 * Real.pi / 2)) (hU : IsOpen U) (hU' : IsOpen U')
    (hcov : ∀ x, h x < 0 → G x = -1 → x ∈ U ∨ x ∈ U')
    (hdis : ∀ x, h x < 0 → G x = -1 → x ∈ U → x ∉ U')
    (htop : ∀ x, h x < 0 → E x = -exp (v * I) → G x = -1 → x ∈ U')
    (hA : ∀ x, h x < 0 → E x = -1 → ∀ t ∈ Icc 0 v, G (Θ t x) = -1 → Θ t x ∈ U')
    (hcl : ∀ z, h z = 0 → E z = -1 → z ∈ closure {x | h x < 0 ∧ E x = -1})
    (hZ : ∀ z, h z = 0 → (E z).im ≤ 0 → 0 < (G z).im → ∃ S, IsPreconnected S ∧ z ∈ S ∧
      (∃ w ∈ S, G w = 1) ∧ ∀ y ∈ S, h y = 0 ∧ (E y).im ≤ 0 ∧ (G y = 1 ∨ 0 < (G y).im))
    (hind : HasEdgeInduction h E G)
include T L hh hE hE1 hre hG hG1 hv hU hU' hcov hdis htop hA hcl hZ hind

/-- **Lines from the edge.** -/
theorem IsTurnAngle.edge {z : N} (hz : h z = 0) (hzE : (E z).im ≤ 0) {t : ℝ} (ht : 0 < t)
    (hte : t ≤ v + Real.arcsin (E z).im) (hGt : G (Θ t z) = -1) : Θ t z ∈ U' := by
  set e : N → ℝ := fun z => v + Real.arcsin (E z).im
  have he : Continuous e :=
    continuous_const.add (Real.continuous_arcsin.comp (continuous_im.comp hE))
  have heR : ∀ x, e x ≤ v + Real.pi / 2 := fun x => by
    have := Real.arcsin_le_pi_div_two (E x).im
    simp only [e]
    linarith
  -- lines from this part of the edge
  have hline : ∀ z, h z = 0 → (E z).im ≤ 0 → 0 < e z ∧ (∀ t ∈ Ioo 0 (e z), h (Θ t z) < 0) ∧
      (G (Θ (e z) z) = -1 → Θ (e z) z ∈ U') := fun z hz hzE => by
    have h1 := eq_neg_exp_arcsin (hE1 z) (hre z hz)
    have h2 : 0 ≤ -Real.arcsin (E z).im := neg_nonneg.2 (Real.arcsin_nonpos.2 hzE)
    have h3 := Real.neg_pi_div_two_le_arcsin (E z).im
    have h4 : 0 < e z := by
      simp only [e]
      linarith [hv.1]
    refine ⟨h4, fun t ht => (L.forward z hz.le _ t h2 ht.1 (by
      have := ht.2
      simp only [e] at this
      linarith [hv.2]) h1).1, fun h5 => ?_⟩
    obtain ⟨h6, h7⟩ := L.forward z hz.le _ (e z) h2 h4 (by simp only [e]; linarith [hv.2]) h1
    refine htop _ h6 (h7.trans ?_) h5
    simp [e]
  -- the points after the first with `G = 1`
  have hlater : ∀ z, h z = 0 → (E z).im ≤ 0 → z ∈ laterIn Θ G e U' := by
    refine hind _ (isOpen_laterIn hG L.continuous he heR hU') (fun z hz hzE => ?_)
      fun z hz hzE hzO => ?_
    · have h1 := hline z hz (by rw [hzE]; simp)
      refine mem_laterIn_of_frequently T hh hG hG1 L.continuous hU hcov hdis h1.2.1 h1.2.2
        (b := v) (by simp [e, hzE]) ?_
      exact (mem_closure_iff_frequently.1 (hcl z hz hzE)).mono fun x hx => hA x hx.1 hx.2
    · have h1 := hline z hz hzE
      exact eventually_notMem_laterIn T hh hG hG1 L.continuous he hU hcov hdis h1.2.1 h1.2.2
        L.zero hzO
  by_cases h1 : ∃ s ∈ Icc 0 t, G (Θ s z) = 1
  · obtain ⟨s, hs, h2⟩ := h1
    exact hlater z hz hzE s t hs.1 hs.2 hte h2 hGt
  push Not at h1
  -- otherwise `G` is before `-1` at the beginning
  have hGz := norm_mul_exp_arg_mul_I (G z)
  rw [hG1, ofReal_one, one_mul] at hGz
  have hf : ∀ s, G (Θ s z) = exp ((J z s + arg (G z) : ℝ) * I) := fun s => by
    rw [T.apply_eq, ofReal_add, add_mul, exp_add, hGz]
  have hfc : Continuous fun s => J z s + arg (G z) :=
    (T.continuous.comp (continuous_const.prodMk continuous_id)).add continuous_const
  obtain ⟨n, hn⟩ : ∃ n : ℤ, J z t + arg (G z) = Real.pi + 2 * Real.pi * n := by
    have h2 := (hf t).symm.trans (hGt.trans exp_pi_mul_I.symm)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h2
    refine ⟨n, ?_⟩
    have h3 : ((J z t + arg (G z) : ℝ) : ℂ) = (Real.pi + 2 * Real.pi * n : ℝ) := by
      refine mul_right_cancel₀ I_ne_zero (hn.trans ?_)
      push_cast
      ring
    exact_mod_cast h3
  have hpos : 0 < J z t := by
    have := T.strictMonoOn z 0 t (fun s hs => (hline z hz hzE).2.1 s ⟨hs.1, hs.2.trans_le hte⟩)
      ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
    rwa [T.zero] at this
  have hnot : ∀ m : ℤ, arg (G z) ≤ 2 * Real.pi * m → ¬ 2 * Real.pi * m ≤ J z t + arg (G z) :=
      fun m h2 h3 => by
    obtain ⟨s, hs, h4⟩ := intermediate_value_Icc ht.le hfc.continuousOn
      (show 2 * Real.pi * m ∈ Icc (J z 0 + arg (G z)) (J z t + arg (G z)) from
        ⟨by rw [T.zero, zero_add]; exact h2, h3⟩)
    refine h1 s hs ?_
    rw [hf, show J z s + arg (G z) = 2 * Real.pi * m from h4]
    convert exp_int_mul_two_pi_mul_I m using 2
    push_cast
    ring
  have hpi := Real.pi_pos
  have harg := neg_pi_lt_arg (G z)
  have harg' := arg_le_pi (G z)
  have hGim : 0 < (G z).im := by
    rcases le_or_gt (arg (G z)) 0 with h2 | h2
    · have h3 : (0 : ℤ) ≤ n := by
        have h4 : (-1 : ℝ) < n := by nlinarith
        exact Int.add_one_le_iff.2 (by exact_mod_cast h4)
      have h4 : (0 : ℝ) ≤ n := by exact_mod_cast h3
      exact absurd (by rw [hn]; push_cast; nlinarith) (hnot 0 (by simpa using h2))
    rcases harg'.lt_or_eq with h3 | h3
    · rw [← hGz, exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi h2 h3
    · have h4 : (0 : ℝ) < n := by nlinarith
      have h5 : (1 : ℤ) ≤ n := by exact_mod_cast h4
      have h6 : (1 : ℝ) ≤ n := by exact_mod_cast h5
      exact absurd (by rw [hn]; push_cast; nlinarith) (hnot 1 (by push_cast; linarith))
  obtain ⟨S, hS, hzS, ⟨w, hw, hw1⟩, hSE⟩ := hZ z hz hzE hGim
  refine T.spread hh hG hG1 L.continuous (a := fun _ => 0) (b := e) continuous_const he
    (R := v + Real.pi / 2) (fun x => ⟨by linarith [hv.1], heR x⟩) hS
    (fun x hx => (hline x (hSE x hx).1 (hSE x hx).2.1).2.1) hU hU' hcov hdis (fun x hx h2 => ?_)
    (fun x hx => (hline x (hSE x hx).1 (hSE x hx).2.1).2.2) hw (fun s hs h2 => ?_) hzS ⟨ht.le, hte⟩
    hGt
  · rw [L.zero] at h2
    rcases (hSE x hx).2.2 with h3 | h3 <;> rw [h2] at h3 <;> norm_num at h3
  · exact hlater w (hSE w hw).1 (hSE w hw).2.1 0 s le_rfl hs.1 hs.2 (by rw [L.zero, hw1]) h2

/-- Points reached along lines from `E = -1` or from the edge. -/
theorem IsTurnAngle.mem_of_forward {q : N} (hq : h q < 0) (hGq : G q = -1) {u : ℝ}
    (hu : u ∈ Icc 0 v) (hEq : E q = -exp (u * I)) : q ∈ U' := by
  have hback : ∀ s, Θ s (Θ (-s) q) = q := fun s => by rw [← L.add, add_neg_cancel, L.zero]
  have hcont : Continuous fun s => h (Θ (-s) q) :=
    hh.comp (L.continuous.comp (continuous_neg.prodMk continuous_const))
  -- the map on the way back
  have hturn : ∀ s, 0 ≤ s → (∀ r ∈ Icc 0 s, h (Θ (-r) q) ≤ 0) →
      E (Θ (-s) q) = -exp ((u - s : ℝ) * I) := fun s hs h1 => by
    have h2 := L.turn (Θ (-s) q) s hs fun r hr => by
      rw [← L.add, show r + -s = -(s - r) by ring]
      exact h1 _ ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [hback, hEq] at h2
    refine mul_left_cancel₀ (exp_ne_zero (s * I)) (h2.symm.trans ?_)
    rw [mul_neg, ← exp_add]
    push_cast
    ring_nf
  by_cases hout : ∀ s ∈ Icc 0 u, h (Θ (-s) q) < 0
  · have h1 := hturn u hu.1 fun r hr => (hout r hr).le
    rw [sub_self, ofReal_zero, zero_mul, exp_zero] at h1
    have h2 := hA _ (hout u ⟨hu.1, le_rfl⟩) h1 u hu
    rw [hback] at h2
    exact h2 hGq
  push Not at hout
  obtain ⟨s₁, hs₁, h1⟩ := hout
  have hK : IsCompact (Icc 0 u ∩ {s | 0 ≤ h (Θ (-s) q)}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const hcont)
  obtain ⟨s, ⟨hs, hs0⟩, hmin⟩ := hK.exists_isMinOn ⟨s₁, hs₁, h1⟩ continuousOn_id
  have hbefore : ∀ r ∈ Ico 0 s, h (Θ (-r) q) < 0 := fun r hr => by
    by_contra! h2
    exact (hmin (show r ∈ _ from ⟨⟨hr.1, hr.2.le.trans hs.2⟩, h2⟩)).not_gt hr.2
  have hspos : 0 < s := hs.1.lt_of_ne fun h2 => by
    rw [← h2] at hs0
    simp only [mem_ofPred_eq, neg_zero, L.zero] at hs0
    exact hs0.not_gt hq
  have hz : h (Θ (-s) q) = 0 := by
    refine le_antisymm (le_of_tendsto (hcont.continuousAt.mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[<] s) _) ?_) hs0
    filter_upwards [Ico_mem_nhdsLT hspos] with r hr using (hbefore r hr).le
  have hEz := hturn s hs.1 fun r hr => by
    rcases hr.2.eq_or_lt with rfl | h2
    exacts [hz.le, (hbefore r ⟨hr.1, h2⟩).le]
  have hcos : 0 < Real.cos (u - s) := by
    have := hre _ hz
    rwa [hEz, neg_re, exp_ofReal_mul_I_re, neg_lt_zero] at this
  have hlt : u - s < Real.pi / 2 := by
    by_contra! h2
    exact (Real.cos_nonpos_of_pi_div_two_le_of_le h2 (by linarith [hu.2, hv.2])).not_gt hcos
  have him : (E (Θ (-s) q)).im = Real.sin (-(u - s)) := by
    rw [hEz, neg_im, exp_ofReal_mul_I_im, Real.sin_neg]
  have harc : Real.arcsin (E (Θ (-s) q)).im = -(u - s) := by
    rw [him, Real.arcsin_sin (by linarith) (by linarith [hs.2, Real.pi_pos])]
  have h2 := T.edge L hh hE hE1 hre hG hG1 hv hU hU' hcov hdis htop hA hcl hZ hind hz (by
    rw [him, Real.sin_neg, neg_nonpos]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2]) (by linarith [Real.pi_pos]))
    (t := s) hspos (by rw [harc]; linarith [hu.2])
  rw [hback] at h2
  exact h2 hGq

end Forward

/-- **The level `-1` outside the side is connected** when it is linked, and when both parts of the
edge can be searched from the sutures. -/
theorem IsLinked.isPreconnected {v : ℝ} (K : IsLinked h E G Θ v) (L : HasLines h E Θ)
    (T : IsTurnAngle h Θ G J) (hh : Continuous h) (hE : Continuous E) (hE1 : ∀ x, ‖E x‖ = 1)
    (hre : ∀ x, h x = 0 → (E x).re < 0) (hG : Continuous G) (hG1 : ∀ x, ‖G x‖ = 1)
    (hcl : ∀ z, h z = 0 → E z = -1 → z ∈ closure {x | h x < 0 ∧ E x = -1})
    (hZ : ∀ s : ℝ, s ^ 2 = 1 → ∀ z, h z = 0 → s * (E z).im ≤ 0 → 0 < s * (G z).im →
      ∃ S, IsPreconnected S ∧ z ∈ S ∧ (∃ w ∈ S, G w = 1) ∧
        ∀ y ∈ S, h y = 0 ∧ s * (E y).im ≤ 0 ∧ (G y = 1 ∨ 0 < s * (G y).im))
    (hind : HasEdgeInduction h E G)
    (hind' : HasEdgeInduction h (fun x => conj (E x)) fun x => conj (G x)) :
    IsPreconnected {x | h x < 0 ∧ G x = -1} := by
  have hv := K.mem_Ioo
  have hpi := Real.pi_pos
  obtain ⟨M, M', hM, hM', hMM, c, n, hc, hn, hcn, hcM⟩ := K.exists_level
  have hexp : ∀ x : N, E x = -exp ((v - 2 * Real.pi : ℝ) * I) ↔ E x = -exp (v * I) := fun x => by
    rw [show ((v - 2 * Real.pi : ℝ) : ℂ) * I = v * I - 2 * Real.pi * I by push_cast; ring,
      exp_sub, exp_two_pi_mul_I, div_one]
  -- lines through points outside with `E = -1`
  have hline : ∀ x, h x < 0 → E x = -1 →
      (∀ t ∈ Icc (v - 2 * Real.pi) v, h (Θ t x) < 0) ∧ E (Θ v x) = -exp (v * I) ∧
        E (Θ (v - 2 * Real.pi) x) = -exp (v * I) := fun x hx hxE => by
    have h1 : ∀ t : ℝ, 0 < t → t ≤ v → h (Θ t x) < 0 ∧ E (Θ t x) = -exp (t * I) :=
      fun t ht htv => by
        simpa using L.forward x hx.le 0 t le_rfl ht (by linarith [hv.2]) (by simp [hxE])
    have h2 : ∀ t : ℝ, 0 < t → t ≤ 2 * Real.pi - v → h (Θ (-t) x) < 0 ∧
        E (Θ (-t) x) = -exp (-(t * I)) := fun t ht htv => by
      simpa using L.backward x hx.le 0 t le_rfl ht (by linarith [hv.1]) (by simp [hxE])
    refine ⟨fun t ht => ?_, (h1 v (by linarith [hv.1]) le_rfl).2, (hexp _).1 ?_⟩
    · rcases lt_trichotomy t 0 with h3 | rfl | h3
      · simpa using (h2 (-t) (by linarith) (by linarith [ht.1])).1
      · rwa [L.zero]
      · exact (h1 t h3 ht.2).1
    · have := (h2 (2 * Real.pi - v) (by linarith [hv.2]) le_rfl).2
      rw [neg_sub] at this
      rw [this]
      push_cast
      ring_nf
  -- if the linked level lies in one of two open sets, all does
  have key : ∀ {U U' : Set N}, IsOpen U → IsOpen U' →
      (∀ x, h x < 0 → G x = -1 → x ∈ U ∨ x ∈ U') → (∀ x, h x < 0 → G x = -1 → x ∈ U → x ∉ U') →
      M ∪ M' ⊆ U' → ∀ x, h x < 0 → G x = -1 → x ∈ U' := by
    intro U U' hU hU' hcov hdis hMU q hq hGq
    have htop : ∀ x, h x < 0 → E x = -exp (v * I) → G x = -1 → x ∈ U' := fun x h1 h2 h3 =>
      hMU (hMM ▸ ⟨h1, h2, h3⟩)
    have hA : ∀ x, h x < 0 → E x = -1 → ∀ t ∈ Icc (v - 2 * Real.pi) v, G (Θ t x) = -1 →
        Θ t x ∈ U' := by
      intro x hx hxE
      obtain ⟨A, hAs, hA, hxA, c', n', hc', hn', hcn'⟩ := K.exists_curve x hx hxE
      have hAl := fun y hy => hline y (hAs hy).1 (hAs hy).2
      have hab : v - 2 * Real.pi < v := by linarith
      have h1 := (T.ladder L.continuous hab hc'.continuous hc'.periodic hn' hcn'
        (fun τ t ht => (hAl _ (hc'.mem τ)).1 t ⟨ht.1.le, ht.2.le⟩) hU hU'
        (fun τ t ht => hcov _ ((hAl _ (hc'.mem τ)).1 t ht))
        (fun τ t ht => hdis _ ((hAl _ (hc'.mem τ)).1 t ht)) fun τ =>
          htop _ ((hAl _ (hc'.mem τ)).1 _ ⟨le_rfl, hab.le⟩) (hAl _ (hc'.mem τ)).2.2).2 fun τ =>
          htop _ ((hAl _ (hc'.mem τ)).1 _ ⟨hab.le, le_rfl⟩) (hAl _ (hc'.mem τ)).2.1
      exact fun t ht => T.spread hh hG hG1 L.continuous (a := fun _ => v - 2 * Real.pi)
        (b := fun _ => v) continuous_const continuous_const (R := 2 * Real.pi)
        (fun _ => ⟨by linarith [hv.1], by linarith [hv.2]⟩) hA
        (fun y hy t ht => (hAl y hy).1 t ⟨ht.1.le, ht.2.le⟩) hU hU' hcov hdis
        (fun y hy => htop _ ((hAl y hy).1 _ ⟨le_rfl, hab.le⟩) (hAl y hy).2.2)
        (fun y hy => htop _ ((hAl y hy).1 _ ⟨hab.le, le_rfl⟩) (hAl y hy).2.1) (hc'.mem 0) (h1 0)
        hxA ht
    -- the angle of the point
    have hEq := norm_mul_exp_arg_mul_I (-E q)
    rw [norm_neg, hE1, ofReal_one, one_mul, eq_comm, neg_eq_iff_eq_neg] at hEq
    have harg := neg_pi_lt_arg (-E q)
    have harg' := arg_le_pi (-E q)
    obtain ⟨u, hu, huE⟩ : ∃ u ∈ Icc (v - 2 * Real.pi) v, E q = -exp (u * I) := by
      rcases le_or_gt (arg (-E q)) v with h1 | h1
      · rcases le_or_gt (v - 2 * Real.pi) (arg (-E q)) with h2 | h2
        · exact ⟨_, ⟨h2, h1⟩, hEq⟩
        · refine ⟨arg (-E q) + 2 * Real.pi, ⟨by linarith [hv.2], by linarith⟩, hEq.trans ?_⟩
          rw [ofReal_add, add_mul, exp_add]
          simp
      · refine ⟨arg (-E q) - 2 * Real.pi, ⟨by linarith, by linarith [hv.1]⟩, hEq.trans ?_⟩
        rw [ofReal_sub, sub_mul, exp_sub]
        simp
    rcases le_total 0 u with h1 | h1
    · exact T.mem_of_forward L hh hE hE1 hre hG hG1 hv hU hU' hcov hdis htop
        (fun x hx hxE t ht => hA x hx hxE t ⟨by linarith [ht.1, hv.2], ht.2⟩) hcl
        (by simpa using hZ 1 (one_pow 2)) hind hq hGq ⟨h1, hu.2⟩ huE
    · have hconj : ∀ {z w : ℂ}, conj z = w ↔ z = conj w := fun {z w} =>
        ⟨fun h => by rw [← h, conj_conj], fun h => by rw [h, conj_conj]⟩
      have hG' : ∀ x, conj (G x) = -1 ↔ G x = -1 := fun x => by rw [hconj]; simp
      have hE' : ∀ x, conj (E x) = -1 ↔ E x = -1 := fun x => by rw [hconj]; simp
      have hG'' : ∀ x, conj (G x) = 1 ↔ G x = 1 := fun x => by rw [hconj]; simp
      refine T.symm.mem_of_forward L.symm hh (continuous_conj.comp hE)
        (fun x => by rw [RCLike.norm_conj, hE1]) (fun x hx => by simpa using hre x hx)
        (continuous_conj.comp hG) (fun x => by rw [RCLike.norm_conj, hG1])
        (v := 2 * Real.pi - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩ hU hU'
        (fun x hx h2 => hcov x hx ((hG' x).1 h2)) (fun x hx h2 => hdis x hx ((hG' x).1 h2))
        (fun x hx h2 h3 => htop x hx ((hexp x).1 ?_) ((hG' x).1 h3)) (fun x hx hxE t ht h2 =>
          hA x hx ((hE' x).1 hxE) (-t) ⟨by linarith [ht.2], by linarith [ht.1, hv.1]⟩
            ((hG' _).1 h2)) (fun z hz hzE => by simpa only [hE'] using hcl z hz ((hE' z).1 hzE))
        (fun z hz h2 h3 => ?_) hind' hq ((hG' q).2 hGq) (u := -u) ⟨by linarith, by linarith [hu.1]⟩
        ?_
      · rw [hconj] at h2
        rw [h2, map_neg, ← exp_conj, map_mul, conj_ofReal, conj_I]
        push_cast
        ring_nf
      · obtain ⟨S, hS, hzS, hw, hy⟩ := hZ (-1) (by norm_num) z hz (by simpa using h2)
          (by simpa using h3)
        refine ⟨S, hS, hzS, by simpa only [hG''] using hw, fun y hyS => ?_⟩
        simpa [hG''] using hy y hyS
      · rw [huE, map_neg, ← exp_conj]
        simp
  -- the two parts of the linked level lie in the same open set
  intro U U' hU hU' hsub ⟨x, hx, hxU⟩ ⟨x', hx', hxU'⟩
  by_contra hne
  have hcov : ∀ x, h x < 0 → G x = -1 → x ∈ U ∨ x ∈ U' := fun x h1 h2 => hsub ⟨h1, h2⟩
  have hdis : ∀ x, h x < 0 → G x = -1 → x ∈ U → x ∉ U' := fun x h1 h2 h3 h4 =>
    hne ⟨x, ⟨h1, h2⟩, h3, h4⟩
  have hab : v - 2 * Real.pi < v := by linarith
  have hcl' := fun τ => hline _ (hc.mem τ).1 (hc.mem τ).2
  have hsame : ∀ {U U' : Set N}, IsOpen U → IsOpen U' →
      (∀ x, h x < 0 → G x = -1 → x ∈ U ∨ x ∈ U') → (∀ x, h x < 0 → G x = -1 → x ∈ U → x ∉ U') →
      M' ⊆ U' → ¬ M ⊆ U := fun hU hU' hcov hdis h1 h2 =>
    (T.ladder L.continuous hab hc.continuous hc.periodic hn hcn
      (fun τ t ht => (hcl' τ).1 t ⟨ht.1.le, ht.2.le⟩) hU hU'
      (fun τ t ht => hcov _ ((hcl' τ).1 t ht)) (fun τ t ht => hdis _ ((hcl' τ).1 t ht))
      fun τ h3 => h1 ((hcM τ).2 h3)).1 fun τ h3 => h2 ((hcM τ).1 h3)
  have hMl : ∀ x ∈ M ∪ M', h x < 0 ∧ G x = -1 := fun x hx => by
    rw [← hMM] at hx
    exact ⟨hx.1, hx.2.2⟩
  have hcol : ∀ {B : Set N}, IsPreconnected B → B ⊆ M ∪ M' → B ⊆ U ∨ B ⊆ U' := fun {B} hB hBM =>
    isPreconnected_iff_subset_of_disjoint.1 hB U U' hU hU' (fun x hx => hsub (hMl x (hBM hx)))
      (eq_empty_of_forall_notMem fun x hx => hne ⟨x, hMl x (hBM hx.1), hx.2⟩)
  have hdis' : ∀ x, h x < 0 → G x = -1 → x ∈ U' → x ∉ U := fun x h1 h2 h3 h4 => hdis x h1 h2 h4 h3
  rcases hcol hM subset_union_left with h1 | h1 <;> rcases hcol hM' subset_union_right with h2 | h2
  · exact hne ⟨x', hx', key hU' hU (fun x h3 h4 => (hcov x h3 h4).symm) hdis'
      (union_subset h1 h2) x' hx'.1 hx'.2, hxU'⟩
  · exact hsame hU hU' hcov hdis h2 h1
  · exact hsame hU' hU (fun x h3 h4 => (hcov x h3 h4).symm) hdis' h2 h1
  · exact hne ⟨x, hx, hxU, key hU hU' hcov hdis (union_subset h1 h2) x hx.1 hx.2⟩

end FurtherProofs.PropertyP

end
