/-
Meridian loops along arcs in a punctured disc.
-/
import Canon.Knot.DiscStringLink.Meridian
import Canon.Lemmas.LinkHomotopy.HomotopicIn
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Meridians along arcs

The meridian of a puncture along an arc is the curve `DiscStringLink.meridianCurve`.  It moves
continuously with the arc, the puncture and the parameter at which the small circle leaves the
arc, so its homotopy class in the punctured disc does not change while it avoids the punctures.
Hence an arc system has exactly one meridian homomorphism.

## Main results

* `LinkHomotopy.Plane.meridianPath`, `LinkHomotopy.Plane.meridianPath_homotopicIn`.
* `LinkHomotopy.Plane.exists_isMeridianAt`, `LinkHomotopy.Plane.IsMeridianAt.homotopicIn`.
* `LinkHomotopy.Plane.exists_isMeridianHom`, `LinkHomotopy.Plane.isMeridianHom_iff`.
-/

open Set unitInterval Metric
open DiscStringLink (puncturedDisc meridianCurve IsArcSystem IsMeridianHom)

noncomputable section

namespace LinkHomotopy.Plane

variable {k : ℕ} {p : Fin k → ℂ} {b : ℂ}

/-- The meridian curve depends continuously on the arc, the centre and the parameter. -/
theorem continuous_meridianCurve {Z : Type*} [TopologicalSpace Z] {A : Z → C(I, ℂ)}
    (hA : Continuous fun w : Z × I => A w.1 w.2) {c : Z → ℂ} (hc : Continuous c) {τ : Z → I}
    (hτ : Continuous τ) :
    Continuous fun w : Z × ℝ => meridianCurve (A w.1) (c w.1) (τ w.1) w.2 := by
  have hτ' : Continuous fun w : Z × ℝ => τ w.1 := hτ.comp continuous_fst
  have hAt : Continuous fun w : Z × ℝ => A w.1 (τ w.1) :=
    hA.comp (continuous_fst.prodMk hτ')
  have h1 : Continuous fun w : Z × ℝ =>
      A w.1 (projIcc 0 1 zero_le_one (3 * w.2 * (τ w.1 : ℝ))) :=
    hA.comp (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)))
  have h3 : Continuous fun w : Z × ℝ =>
      A w.1 (projIcc 0 1 zero_le_one (3 * (1 - w.2) * (τ w.1 : ℝ))) :=
    hA.comp (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp (by fun_prop)))
  have h2 : Continuous fun w : Z × ℝ =>
      c w.1 + (A w.1 (τ w.1) - c w.1) * Circle.exp (2 * Real.pi * (3 * w.2 - 1)) := by
    fun_prop
  unfold meridianCurve
  refine Continuous.if_le h1 ?_ continuous_snd continuous_const fun w hw => ?_
  · refine Continuous.if_le h2 h3 continuous_snd continuous_const fun w hw => ?_
    rw [hw]
    norm_num [projIcc_of_mem, (τ w.1).2]
  · rw [hw, if_pos (by norm_num)]
    norm_num [projIcc_of_mem, (τ w.1).2]

/-- The meridian curve starts and ends at the start of the arc. -/
theorem meridianCurve_ends (a : C(I, ℂ)) (c : ℂ) (τ : I) :
    meridianCurve a c τ 0 = a 0 ∧ meridianCurve a c τ 1 = a 0 := by
  unfold meridianCurve
  norm_num [projIcc_left]

/-- The meridian of a centre along an arc, as a loop at the start of the arc. -/
def meridianPath (a : C(I, ℂ)) (c : ℂ) (τ : I) (ha : a 0 = b) : Path b b where
  toFun t := meridianCurve a c τ t
  continuous_toFun := (continuous_meridianCurve (Z := Unit) (A := fun _ => a) (c := fun _ => c)
    (τ := fun _ => τ) (a.continuous.comp continuous_snd) continuous_const continuous_const).comp
      (continuous_const.prodMk continuous_subtype_val : Continuous fun t : I => ((), (t : ℝ)))
  source' := (meridianCurve_ends a c τ).1.trans ha
  target' := (meridianCurve_ends a c τ).2.trans ha

/-- The values of the meridian loop. -/
theorem meridianPath_apply (a : C(I, ℂ)) (c : ℂ) (τ : I) (ha : a 0 = b) (t : I) :
    meridianPath a c τ ha t = meridianCurve a c τ t :=
  rfl

/-- The meridian curve stays in a set that contains the arc up to the parameter and the circle. -/
theorem meridianCurve_mem {S : Set ℂ} {a : C(I, ℂ)} {c : ℂ} {τ : I}
    (harc : ∀ s, s ≤ τ → a s ∈ S) (hcirc : sphere c ‖a τ - c‖ ⊆ S) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : meridianCurve a c τ t ∈ S := by
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → projIcc (0 : ℝ) 1 zero_le_one (x * τ) ≤ τ := by
    intro x hx0 hx1
    rw [projIcc_of_mem _ ⟨mul_nonneg hx0 τ.2.1, mul_le_one₀ hx1 τ.2.1 τ.2.2⟩]
    exact Subtype.coe_le_coe.1 (mul_le_of_le_one_left τ.2.1 hx1)
  unfold meridianCurve
  split_ifs with h1 h2
  · exact harc _ (key _ (by linarith [ht.1]) (by linarith))
  · exact hcirc (by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one])
  · exact harc _ (key _ (by linarith [ht.2]) (by linarith))

/-- A family of meridian loops that stays in a set joins its ends inside the set. -/
theorem meridianPath_homotopicIn {S : Set ℂ} (A : I → C(I, ℂ))
    (hA : Continuous fun w : I × I => A w.1 w.2) (c : C(I, ℂ)) (τ : C(I, I))
    (hb : ∀ u, A u 0 = b) (hS : ∀ u t : I, meridianCurve (A u) (c u) (τ u) t ∈ S) :
    (meridianPath (A 0) (c 0) (τ 0) (hb 0)).HomotopicIn S
      (meridianPath (A 1) (c 1) (τ 1) (hb 1)) := by
  refine Path.HomotopicIn.of_homotopy
    { toFun := fun w => meridianCurve (A w.1) (c w.1) (τ w.1) w.2
      continuous_toFun :=
        (continuous_meridianCurve hA c.continuous τ.continuous).comp
          (by fun_prop : Continuous fun w : I × I => (w.1, (w.2 : ℝ)))
      map_zero_left := fun t => rfl
      map_one_left := fun t => rfl
      prop' := fun u t ht => ?_ } fun w => hS w.1 w.2
  rcases ht with rfl | rfl
  · exact ((meridianCurve_ends _ _ _).1.trans (hb u)).trans
      ((meridianPath (A 0) (c 0) (τ 0) (hb 0)).source.symm)
  · exact ((meridianCurve_ends _ _ _).2.trans (hb u)).trans
      ((meridianPath (A 0) (c 0) (τ 0) (hb 0)).target.symm)

/-- The parameter `τ` is admissible for the meridian of the `j`-th puncture along `a`: the circle
through `a τ` bounds a disc in the unit disc that holds no other puncture, and the rest of the arc
stays in this disc. -/
def IsMeridianAt (p : Fin k → ℂ) (a : C(I, ℂ)) (j : Fin k) (τ : I) : Prop :=
  0 < ‖a τ - p j‖ ∧ closedBall (p j) ‖a τ - p j‖ ⊆ closedBall 0 1 ∧
    (∀ l, l ≠ j → p l ∉ closedBall (p j) ‖a τ - p j‖) ∧
    ∀ t, τ ≤ t → a t ∈ closedBall (p j) ‖a τ - p j‖

variable {a : Fin k → C(I, ℂ)}

/-- An arc of a system avoids the punctures before its end. -/
theorem arc_mem_puncturedDisc (ha : IsArcSystem p b a) (j : Fin k) {t : I} (ht : t ≠ 1) :
    a j t ∈ puncturedDisc p := by
  obtain ⟨hb, he, hinj, hnorm, -, hend⟩ := ha
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne t 0 with rfl | h0
    · rw [(he j).1]; exact hb
    · exact mem_closedBall_zero_iff.2 (hnorm j t h0).le
  · rintro ⟨l, hl⟩
    obtain rfl := hend j l t hl.symm
    exact ht (hinj l (hl.symm.trans (he l).2.symm))

namespace IsMeridianAt

variable {j : Fin k} {τ τ' : I}

/-- An admissible parameter is not the end of the arc. -/
theorem ne_one (ha : IsArcSystem p b a) (h : IsMeridianAt p (a j) j τ) : τ ≠ 1 := by
  rintro rfl
  simpa [(ha.2.1 j).2] using h.1

/-- The circle of an admissible parameter lies in the punctured disc. -/
theorem sphere_subset (h : IsMeridianAt p (a j) j τ) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ ‖a j τ - p j‖) : sphere (p j) r ⊆ puncturedDisc p := by
  intro z hz
  have hz' : z ∈ closedBall (p j) ‖a j τ - p j‖ :=
    closedBall_subset_closedBall hle (sphere_subset_closedBall hz)
  refine ⟨h.2.1 hz', ?_⟩
  rintro ⟨l, rfl⟩
  rcases eq_or_ne l j with rfl | hl
  · rw [mem_sphere, dist_self] at hz
    exact hr.ne hz
  · exact h.2.2.1 l hl hz'

/-- The meridian of an admissible parameter stays in the punctured disc. -/
theorem mem (ha : IsArcSystem p b a) (h : IsMeridianAt p (a j) j τ) (t : I) :
    meridianPath (a j) (p j) τ (ha.2.1 j).1 t ∈ puncturedDisc p :=
  meridianCurve_mem (fun _ hs => arc_mem_puncturedDisc ha j
      fun e => h.ne_one ha (le_antisymm le_top (e ▸ hs)))
    (h.sphere_subset h.1 le_rfl) t.2

/-- The meridian does not change when the parameter moves on towards the end of the arc. -/
theorem homotopicIn_of_le (ha : IsArcSystem p b a) (h : IsMeridianAt p (a j) j τ) (hle : τ ≤ τ')
    (hne' : τ' ≠ 1) :
    (meridianPath (a j) (p j) τ (ha.2.1 j).1).HomotopicIn (puncturedDisc p)
      (meridianPath (a j) (p j) τ' (ha.2.1 j).1) := by
  let ρ : C(I, I) := ⟨fun u => Icc.convexComb τ τ' u, by fun_prop⟩
  have e0 : ρ 0 = τ := Icc.convexComb_zero τ τ'
  have e1 : ρ 1 = τ' := Icc.convexComb_one τ τ'
  have hρ : ∀ u, τ ≤ ρ u ∧ ρ u ≤ τ' := fun u => by
    have h0 : 0 ≤ (u : ℝ) := u.2.1
    have h1 : (u : ℝ) ≤ 1 := u.2.2
    have hl : (τ : ℝ) ≤ τ' := hle
    constructor <;> rw [← Subtype.coe_le_coe] <;>
      simp only [ρ, ContinuousMap.coe_mk, Icc.coe_convexComb] <;> nlinarith
  have hne : ∀ u, ρ u ≠ 1 := fun u e => hne' (le_antisymm le_top (e ▸ (hρ u).2))
  have := meridianPath_homotopicIn (S := puncturedDisc p) (fun _ => a j)
    ((a j).continuous.comp continuous_snd) (ContinuousMap.const I (p j)) ρ
    (fun _ => (ha.2.1 j).1) fun u t => by
      refine meridianCurve_mem (fun s hs => arc_mem_puncturedDisc ha j
        fun e => hne u (le_antisymm le_top (e ▸ hs))) ?_ t.2
      refine h.sphere_subset (norm_pos_iff.2 (sub_ne_zero.2 fun e => hne u ?_))
        (mem_closedBall_iff_norm.1 (h.2.2.2 _ (hρ u).1))
      exact ha.2.2.1 j ((e : a j (ρ u) = p j).trans (ha.2.1 j).2.symm)
  simpa only [e0, e1, ContinuousMap.const_apply] using this

/-- Two admissible parameters give homotopic meridians. -/
theorem homotopicIn (ha : IsArcSystem p b a) (h : IsMeridianAt p (a j) j τ)
    (h' : IsMeridianAt p (a j) j τ') :
    (meridianPath (a j) (p j) τ (ha.2.1 j).1).HomotopicIn (puncturedDisc p)
      (meridianPath (a j) (p j) τ' (ha.2.1 j).1) := by
  rcases le_total τ τ' with hle | hle
  · exact h.homotopicIn_of_le ha hle (h'.ne_one ha)
  · exact (h'.homotopicIn_of_le ha hle (h.ne_one ha)).symm

end IsMeridianAt

/-- A last exit from a closed ball: an admissible parameter at the radius `r`. -/
theorem exists_isMeridianAt_norm (ha : IsArcSystem p b a) (j : Fin k) {r : ℝ} (hr : 0 < r)
    (hD : closedBall (p j) r ⊆ closedBall 0 1) (hsep : ∀ l, l ≠ j → p l ∉ closedBall (p j) r)
    (hb : r ≤ ‖b - p j‖) : ∃ τ, IsMeridianAt p (a j) j τ ∧ ‖a j τ - p j‖ = r := by
  let K : Set I := {t | r ≤ ‖a j t - p j‖}
  have hK : IsCompact K :=
    (isClosed_le continuous_const (by fun_prop)).isCompact
  obtain ⟨τ, hτ, hmax⟩ := hK.exists_isGreatest
    ⟨0, show r ≤ ‖a j 0 - p j‖ by rwa [(ha.2.1 j).1]⟩
  have hlt : ∀ t, τ < t → ‖a j t - p j‖ < r := fun t ht =>
    not_le.1 fun hle => (hmax hle).not_gt ht
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne le_top fun e => ?_
    have h1 : r ≤ ‖a j 1 - p j‖ := e ▸ hτ
    rw [(ha.2.1 j).2, sub_self, norm_zero] at h1
    linarith
  have heq : ‖a j τ - p j‖ = r := by
    refine le_antisymm ?_ hτ
    by_contra hgt
    push Not at hgt
    have hopen : IsOpen {t : I | r < ‖a j t - p j‖} := isOpen_lt continuous_const (by fun_prop)
    obtain ⟨u, hu⟩ := exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hgt) ⟨1, hτ1⟩
    obtain ⟨t, ht⟩ := exists_between hu.1
    exact (hlt t ht.1).not_gt (hu.2 ⟨ht.1.le, ht.2⟩)
  refine ⟨τ, ⟨?_, ?_, ?_, fun t ht => ?_⟩, heq⟩
  · rwa [heq]
  · rwa [heq]
  · rwa [heq]
  · rw [heq, mem_closedBall_iff_norm]
    rcases eq_or_lt_of_le ht with rfl | h
    · exact heq.le
    · exact (hlt t h).le

/-- Every arc of a system has admissible parameters. -/
theorem exists_isMeridianAt (ha : IsArcSystem p b a) (j : Fin k) :
    ∃ τ, IsMeridianAt p (a j) j τ := by
  classical
  have hpj : ‖p j‖ < 1 := (ha.2.1 j).2 ▸ ha.2.2.2.1 j 1 one_ne_zero
  have hbj : 0 < ‖b - p j‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => by
    have := ha.2.2.1 j ((ha.2.1 j).1.trans (e.trans (ha.2.1 j).2.symm))
    exact zero_ne_one this)
  have hp : ∀ l, l ≠ j → 0 < ‖p l - p j‖ := fun l hl => norm_pos_iff.2 (sub_ne_zero.2 fun e => by
    exact hl (ha.2.2.2.2.2 j l 1 ((ha.2.1 j).2.trans e.symm)))
  have ev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), r < 1 - ‖p j‖ ∧ r < ‖b - p j‖ ∧
      ∀ l, l ≠ j → r < ‖p l - p j‖ := by
    refine Filter.Eventually.and ?_
      (Filter.Eventually.and ?_ (Filter.eventually_all.2 fun l => ?_))
    · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds hbj)
    · rcases eq_or_ne l j with rfl | hl
      · exact Filter.Eventually.of_forall fun r h => absurd rfl h
      · exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (eventually_lt_nhds (hp l hl))).mono fun r h _ => h
  obtain ⟨r, ⟨h1, h2, h3⟩, hr⟩ := (ev.and eventually_mem_nhdsWithin).exists
  obtain ⟨τ, hτ, -⟩ := exists_isMeridianAt_norm ha j hr
    (closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith))
    (fun l hl h => (h3 l hl).not_ge (mem_closedBall_iff_norm.1 h)) h2.le
  exact ⟨τ, hτ⟩

/-- The class of a loop in the punctured disc, a product running along its first factor first. -/
def loopClass {bs : puncturedDisc p} (l : Path (bs : ℂ) bs) (hl : ∀ t, l t ∈ puncturedDisc p) :
    (FundamentalGroup (puncturedDisc p) bs)ᵐᵒᵖ :=
  MulOpposite.op (VanKampen.loopClass bs.2 l hl)

/-- Homotopic loops have the same class. -/
theorem loopClass_eq {bs : puncturedDisc p} {l l' : Path (bs : ℂ) bs}
    (h : l.HomotopicIn (puncturedDisc p) l') :
    loopClass l h.mem_left = loopClass l' h.mem_right :=
  congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.2 h.2.2))

/-- A homomorphism is the meridian homomorphism of an arc system exactly when it has the value
of the meridian at given admissible parameters. -/
theorem isMeridianHom_iff {bs : puncturedDisc p} (ha : IsArcSystem p bs a) {τ : Fin k → I}
    (hτ : ∀ j, IsMeridianAt p (a j) j (τ j))
    {e : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc p) bs)ᵐᵒᵖ} :
    IsMeridianHom a e ↔ ∀ j, e (FreeGroup.of j) =
      loopClass (meridianPath (a j) (p j) (τ j) (ha.2.1 j).1) ((hτ j).mem ha) := by
  constructor
  · intro he j
    obtain ⟨r, ρ, c, hr, hD, hsep, hn, hin, hc, hec⟩ := he j
    have hρ : IsMeridianAt p (a j) j ρ := ⟨hn ▸ hr, hn ▸ hD, hn ▸ hsep, hn ▸ hin⟩
    rw [hec, ← loopClass_eq (hρ.homotopicIn ha (hτ j))]
    refine congrArg MulOpposite.op ?_
    refine congrArg (fun l => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
      (Path.ext (funext fun t => Subtype.ext ?_))
    exact hc t
  · intro he j
    exact ⟨_, τ j, (meridianPath (a j) (p j) (τ j) (ha.2.1 j).1).subtypeMk ((hτ j).mem ha),
      (hτ j).1, (hτ j).2.1, (hτ j).2.2.1, rfl, (hτ j).2.2.2, fun t => rfl, he j⟩

/-- An arc system has a meridian homomorphism. -/
theorem exists_isMeridianHom {bs : puncturedDisc p} (ha : IsArcSystem p bs a) :
    ∃ e : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc p) bs)ᵐᵒᵖ, IsMeridianHom a e := by
  choose τ hτ using exists_isMeridianAt ha
  exact ⟨FreeGroup.lift fun j =>
      loopClass (meridianPath (a j) (p j) (τ j) (ha.2.1 j).1) ((hτ j).mem ha),
    (isMeridianHom_iff ha hτ).2 fun j => FreeGroup.lift_apply_of⟩

/-- An arc system has one meridian homomorphism only. -/
theorem isMeridianHom_unique {bs : puncturedDisc p} (ha : IsArcSystem p bs a)
    {e e' : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc p) bs)ᵐᵒᵖ}
    (he : IsMeridianHom a e) (he' : IsMeridianHom a e') : e = e' := by
  choose τ hτ using exists_isMeridianAt ha
  exact FreeGroup.ext_hom _ _ fun j =>
    ((isMeridianHom_iff ha hτ).1 he j).trans ((isMeridianHom_iff ha hτ).1 he' j).symm

end LinkHomotopy.Plane

end
