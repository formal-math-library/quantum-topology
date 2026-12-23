/-
The generators move with the points of the circle.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Generation

/-!
# Moving the points along the circle

When the points move along the circle without meeting, a homomorphism of the classes carries the
chord generators over the first points to those over the last ones: in small steps it is induced
by homeomorphisms of the disc supported near the points.  Leaving out points is undone by a
homomorphism as well.  So relations between generators need to be known only for few points in
one position.

## Main definitions and results

* `LinkHomotopy.CarriesGen`, `LinkHomotopy.carriesGen_of_path`.
* `LinkHomotopy.exists_embedHom`.
-/

open Set Function Metric
open scoped unitInterval
open DiscStringLink (openDisc centres)
open LinkHomotopy.Plane (straightArc straightArc_apply meridianPath meridianPath_apply)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ}

/-- A homomorphism carries the chord generators over `p` to those over `q`. -/
def CarriesGen (p q : Fin n ↪ openDisc) : Prop :=
  ∃ h : ConfigClass p →* ConfigClass q, ∀ j k, j ≠ k → h (gen p j k) = gen q j k

/-- The carrying homomorphisms compose. -/
theorem CarriesGen.trans {p q r : Fin n ↪ openDisc} (h : CarriesGen p q) (h' : CarriesGen q r) :
    CarriesGen p r := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact ⟨g.comp f, fun j k hjk => by rw [MonoidHom.comp_apply, hf j k hjk, hg j k hjk]⟩

/-- The displacement that is `m i` at `c i` and fades out within the distance `r`. -/
def pinch (c m : Fin n → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  z + ∑ i, max 0 (1 - ‖z - c i‖ / r) • m i

/-- A weight of the displacement is at most one. -/
theorem pinchWeight_mem {r : ℝ} (hr : 0 < r) (x : ℂ) :
    max 0 (1 - ‖x‖ / r) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

/-- Small displacements in all give a map of the closed disc to itself. -/
theorem norm_pinch_le {c m : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hc : ∀ i, ‖c i‖ = 1 / 2) (hm : ∑ i, ‖m i‖ ≤ r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖pinch c m r z‖ ≤ 1 := by
  by_cases h : ∃ i, ‖z - c i‖ < r
  · obtain ⟨i, hi⟩ := h
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_le_norm_add_norm_sub' z (c i)
    have h2 : ‖∑ i, max 0 (1 - ‖z - c i‖ / r) • m i‖ ≤ r := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans hm
      rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pinchWeight_mem hr _).2
    linarith [hc i]
  · push Not at h
    rw [pinch, Finset.sum_eq_zero fun i _ => ?_, add_zero]
    · exact hz
    · rw [max_eq_left (by rw [sub_nonpos, one_le_div hr]; exact h i), zero_smul]

/-- Displacements of total size below `r` give an injective map. -/
theorem pinch_injective {c m : Fin n → ℂ} {r : ℝ} (hr : 0 < r) (hm : ∑ i, ‖m i‖ < r) :
    Injective (pinch c m r) := by
  intro z w e
  have h1 : z - w = ∑ i, (max 0 (1 - ‖w - c i‖ / r) - max 0 (1 - ‖z - c i‖ / r)) • m i := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    simp only [pinch] at e
    linear_combination e
  have h2 : ‖z - w‖ ≤ ‖z - w‖ / r * ∑ i, ‖m i‖ := by
    conv_lhs => rw [h1]
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _),
      show 1 - ‖w - c i‖ / r - (1 - ‖z - c i‖ / r) = (‖z - c i‖ - ‖w - c i‖) / r by ring,
      abs_div, abs_of_pos hr]
    gcongr
    simpa using abs_norm_sub_norm_le (z - c i) (w - c i)
  by_contra hne
  have hpos : 0 < ‖z - w‖ / r := div_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)) hr
  have := mul_lt_mul_of_pos_left hm hpos
  rw [div_mul_cancel₀ _ hr.ne'] at this
  linarith

/-- The displacement at one of the points. -/
theorem pinch_center {c m : Fin n → ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i l, i ≠ l → r ≤ ‖c i - c l‖) (i : Fin n) : pinch c m r (c i) = c i + m i := by
  rw [pinch, Finset.sum_eq_single i (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ i) h]
  · simp
  · rw [max_eq_left (by rw [sub_nonpos, one_le_div hr]; exact hsep i l hl.symm), zero_smul]

/-- Points that all stay near their last positions carry the generators along. -/
theorem carriesGen_of_near {P : I → Fin n ↪ openDisc} (hP : ∀ u, OnCircle (P u))
    (hc : ∀ i, Continuous fun u => centres (P u) i) {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hsep : ∀ u i l, i ≠ l → r ≤ ‖centres (P u) i - centres (P u) l‖)
    (hnear : ∀ u i, ‖centres (P 1) i - centres (P u) i‖ ≤ r / (n + 1)) :
    CarriesGen (P 0) (P 1) := by
  let m : I → Fin n → ℂ := fun u i => centres (P 1) i - centres (P u) i
  have hm : ∀ u, ∑ i, ‖m u i‖ < r := fun u => by
    refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hnear u i) ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      div_lt_iff₀ (by positivity)]
    nlinarith
  let f : I → ℂ → ℂ := fun u => pinch (centres (P u)) (m u) r
  have hfc : Continuous fun w : I × ℂ => f w.1 w.2 := by
    refine continuous_snd.add (continuous_finsetSum _ fun i _ => ?_)
    exact (continuous_const.max (continuous_const.sub
      ((continuous_snd.sub ((hc i).comp continuous_fst)).norm.div_const r))).smul
        (continuous_const.sub ((hc i).comp continuous_fst))
  have hf1 : ∀ u z, ‖z‖ ≤ 1 → ‖f u z‖ ≤ 1 := fun u z =>
    norm_pinch_le hr hr4 (hP u) (hm u).le
  have hfi : ∀ u, Injective (f u) := fun u => pinch_injective hr (hm u)
  have hfp : ∀ u i, f u (centres (P u) i) = centres (P 1) i := fun u i => by
    simp only [f]
    rw [pinch_center hr (hsep u)]
    simp [m]
  let φ : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨f 0 z, mem_closedBall_zero_iff.2 (hf1 0 _ (mem_closedBall_zero_iff.1 z.2))⟩,
      (hfc.comp (Continuous.prodMk_right 0) |>.comp continuous_subtype_val).subtype_mk _⟩
  have hφ : Injective φ := fun z w e => Subtype.ext (hfi 0 (congrArg Subtype.val e :))
  have hpq : ∀ i (z : closedBall (0 : ℂ) 1), (z : ℂ) = centres (P 0) i →
      (φ z : ℂ) = centres (P 1) i := fun i z e => by
    show f 0 z = _
    rw [e, hfp]
  refine ⟨ConfigClass.mapHom φ hφ hpq, fun j k hjk => ?_⟩
  let τ : I := projIcc 0 1 zero_le_one (1 - r / 2)
  have hτv : (τ : ℝ) = 1 - r / 2 := by
    rw [show (τ : ℝ) = (projIcc (0 : ℝ) 1 zero_le_one (1 - r / 2) : ℝ) from rfl,
      projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  have hτ : ∀ u, IsLassoAt (P u) j k τ := fun u => by
    have hle : ‖straightArc (centres (P u) j) (centres (P u) k) τ - centres (P u) k‖ ≤ r / 2 := by
      rw [norm_straightArc_sub, hτv, sub_sub_cancel]
      refine mul_le_of_le_one_right (by linarith) ((norm_sub_le _ _).trans_eq ?_)
      rw [hP u, hP u]
      norm_num
    refine ⟨hjk, fun e => ?_, by linarith, fun l hl => by linarith [hsep u l k hl]⟩
    have := congrArg Subtype.val e
    rw [hτv] at this
    simp at this
    linarith
  let A : I → C(I, ℂ) := fun u => straightArc (centres (P u) j) (centres (P u) k)
  have hA : Continuous fun w : I × I => A w.1 w.2 := by
    simp only [A, straightArc_apply]
    exact ((hc j).comp continuous_fst).add ((continuous_subtype_val.comp continuous_snd).smul
      (((hc k).comp continuous_fst).sub ((hc j).comp continuous_fst)))
  let H : I × I → ℂ := fun w => f w.1 (lassoPath (P w.1) j k τ w.2)
  have hH : Continuous H := by
    refine hfc.comp (continuous_fst.prodMk ?_)
    exact (Plane.continuous_meridianCurve hA (hc k) continuous_const).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hmem : ∀ w : I × I, H w ∈ otherFree (P 1) j := fun w => by
    have h := (hτ w.1).lassoPath_mem (hP w.1) w.2
    refine ⟨mem_closedBall_zero_iff.2 (hf1 _ _ h.1.le), ?_⟩
    rintro ⟨l, hl, e⟩
    exact h.2.2 ⟨l, hl, hfi w.1 ((hfp w.1 l).trans e)⟩
  have hends : ∀ u, H (u, 0) = centres (P 1) j ∧ H (u, 1) = centres (P 1) j := fun u => by
    simp [H, hfp]
  let loopAt : I → Path (centres (P 1) j) (centres (P 1) j) := fun u =>
    { toFun := fun t => H (u, t)
      continuous_toFun := hH.comp (Continuous.prodMk_right u)
      source' := (hends u).1
      target' := (hends u).2 }
  have hhom : (loopAt 0).HomotopicIn (otherFree (P 1) j) (lassoPath (P 1) j k τ) := by
    refine Path.HomotopicIn.of_homotopy
      { toFun := H
        continuous_toFun := hH
        map_zero_left := fun t => rfl
        map_one_left := fun t => ?_
        prop' := fun u t ht => ?_ } fun w => hmem w
    · have hone : ∀ z, f 1 z = z := fun z => by simp [f, m, pinch]
      exact hone _
    · rcases ht with rfl | rfl
      · exact (hends u).1.trans (loopAt 0).source.symm
      · exact (hends u).2.trans (loopAt 0).target.symm
  rw [gen_eq (hP 0) (hτ 0), gen_eq (hP 1) (hτ 1),
    mapHom_loopConfigClass φ hφ hpq (fun t => ((hτ 0).lassoPath_mem (hP 0) t).2)
      (l' := loopAt 0) (fun t => hmem (0, t)) fun t => rfl]
  exact loopConfigClass_congr hhom

/-- **Moving points carry the generators along.** -/
theorem carriesGen_of_path {P : I → Fin n ↪ openDisc} (hP : ∀ u, OnCircle (P u))
    (hc : ∀ i, Continuous fun u => centres (P u) i) : CarriesGen (P 0) (P 1) := by
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ∀ i l : Fin n, i ≠ l →
      ∀ u, r ≤ ‖centres (P u) i - centres (P u) l‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun l => ?_
    rcases eq_or_ne i l with rfl | h
    · exact Filter.Eventually.of_forall fun _ e => absurd rfl e
    · obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (((hc i).sub (hc l)).norm).continuousOn
      have h0 : (0 : ℝ) < ‖centres (P u₀) i - centres (P u₀) l‖ :=
        norm_pos_iff.2 (sub_ne_zero.2 (centres_ne (P u₀) h))
      exact ((eventually_le_nhds h0).filter_mono nhdsWithin_le_nhds).mono fun r hr _ u =>
        hr.trans (hu₀ (mem_univ u))
  obtain ⟨r, ⟨hr, hr4⟩, hsep⟩ := ((eventually_mem_nhdsWithin.and
    ((eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds)).and
      hev).exists
  simp only [mem_Ioi] at hr
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (continuous_pi hc)) (r / (n + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  set M : ℝ := (N : ℝ) + 1
  have hM : 0 < M := by positivity
  let g : ℕ → I → I := fun i u => projIcc 0 1 zero_le_one (((i : ℝ) + u) / M)
  have hdist : ∀ i u, dist (g i 1) (g i u) < δ := fun i u => by
    refine lt_of_le_of_lt ?_ hN
    rw [Subtype.dist_eq, Real.dist_eq]
    refine (abs_projIcc_sub_projIcc zero_le_one).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hM]
    gcongr
    rw [add_sub_add_left_eq_sub, Icc.coe_one, abs_of_nonneg (by linarith [u.2.2])]
    linarith [u.2.1]
  have hstep : ∀ i : ℕ, CarriesGen (P (g i 0)) (P (g i 1)) := fun i => by
    refine carriesGen_of_near (P := fun u => P (g i u)) (fun u => hP _)
      (fun j => (hc j).comp (continuous_projIcc.comp (by fun_prop))) hr hr4
      (fun u a b hab => hsep a b hab _) fun u j => ?_
    have := hu (hdist i u)
    rw [dist_eq_norm] at this
    exact (norm_le_pi_norm (fun k => centres (P (g i 1)) k - centres (P (g i u)) k) j).trans
      this.le
  have hall : ∀ i : ℕ, i ≤ N → CarriesGen (P 0) (P (g i 1)) := by
    intro i hi
    induction i with
    | zero =>
      have e : g 0 0 = 0 := Subtype.ext (by simp [g])
      exact e ▸ hstep 0
    | succ i ih =>
      have e : g (i + 1) 0 = g i 1 := by simp [g]
      exact (ih (by omega)).trans (e ▸ hstep (i + 1))
  have e : g N 1 = 1 := Subtype.ext (by simp [g, M, projIcc_right, div_self hM.ne'])
  exact e ▸ hall N le_rfl

/-- **Leaving out points is undone by a homomorphism.** -/
theorem exists_embedHom : ∀ {n : ℕ} {p : Fin n ↪ openDisc}, OnCircle p →
    ∀ {m : ℕ} (f : Fin m ↪ Fin n), StrictMono f →
      ∃ s : ConfigClass (f.trans p) →* ConfigClass p,
        ∀ a b, a ≠ b → s (gen (f.trans p) a b) = gen p (f a) (f b)
  | 0, p, _, m, f, _ => ⟨1, fun a => (f a).elim0⟩
  | n + 1, p, hp, m, f, hf => by
    by_cases hsur : ∀ i, i ∈ range f
    · have hm : m = n + 1 := by
        simpa using Fintype.card_of_bijective ⟨f.injective, hsur⟩
      subst hm
      have : f = Embedding.refl _ := Embedding.ext fun i => congrFun hf.eq_id i
      subst this
      exact ⟨MonoidHom.id _, fun a b _ => rfl⟩
    · push Not at hsur
      obtain ⟨i, hi⟩ := hsur
      have hne : ∀ a, f a ≠ i := fun a e => hi ⟨a, e⟩
      choose g hg using fun a => Fin.exists_succAbove_eq (hne a)
      have hg' : StrictMono g := fun a b hab => by
        have := hf hab
        rw [← hg a, ← hg b] at this
        exact (Fin.strictMono_succAbove i).lt_iff_lt.1 this
      obtain rfl : f = (⟨g, hg'.injective⟩ : Fin m ↪ Fin n).trans i.succAboveEmb :=
        Embedding.ext fun a => (hg a).symm
      obtain ⟨s, hs⟩ := exists_embedHom (hp.trans i.succAboveEmb) ⟨g, hg'.injective⟩ hg'
      refine ⟨(insertHom (hp.isEscapeArc_radialArc i)).comp s, fun a b hab => ?_⟩
      show insertHom (hp.isEscapeArc_radialArc i) (s _) = _
      exact (congrArg _ (hs a b hab)).trans (insertHom_gen hp i (hg'.injective.ne hab))

end LinkHomotopy

end
