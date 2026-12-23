import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontLoop
import Canon.Published2.SurfaceBraid

/-!
# The loop of the first point of a family round a handle

On the surface of a gluing pattern the points `1, …, r` stand in the half plane to the right of the
point `0`, which goes round a handle. The loop of the proofs moves the others out of the way and
back. It is homotopic to the braid in which they stand still and the first point goes below them.
The framings do not turn.

## Main results

* `Published2.Links.FactorizationHomology.map_frontLoop`: without the framings, the loop of the
  first point round a handle is the braid in which only this point moves.
* `Published2.Links.FactorizationHomology.frontLoop_eq`: with the framings, it is this braid with
  the framing one at every point.
-/

open Set Topology Complex
open Canon (GluingPattern)
open Canon.GluingPattern
open scoped unitInterval

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The first point is at `q.1`, in the half plane or above `z`, and the others are moved by `q.2`
in the half plane; the first is below the others or to the left of them. -/
def lowStates (z : ℂ) : Set (ℂ × ℂ) :=
  {q | (0 < q.1.im ∨ q.1.re = z.re ∧ z.im ≤ q.1.im) ∧ 0 < q.2.im ∧
    (q.1.im < q.2.im ∨ q.1.im = q.2.im ∧ q.1.re < q.2.re + 1)}

theorem starConvex_lowStates {z : ℂ} (hz : z.im ≤ 0) :
    StarConvex ℝ ((z.re + Complex.I, 2 * Complex.I) : ℂ × ℂ) (lowStates z) := by
  rintro ⟨w, c⟩ ⟨h₁, h₂, h₃⟩ a b ha hb hab
  simp only at h₁ h₂ h₃
  simp only [lowStates, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, add_im, add_re, real_smul,
    im_ofReal_mul, re_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im, zero_add, add_zero, mul_one]
  have e : (2 * Complex.I).im = 2 := by simp
  have e' : (2 * Complex.I).re = 0 := by simp
  rw [e, e']
  refine ⟨?_, ?_, ?_⟩
  · rcases h₁ with h | ⟨h, h'⟩
    · left
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        linarith
      · nlinarith [mul_nonneg hb h.le]
    · right
      constructor
      · rw [h, ← add_mul, hab, one_mul]
      · nlinarith
  · rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      linarith
    · nlinarith [mul_nonneg hb h₂.le]
  · rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      simpa using h₃
    · left
      rcases h₃ with h | ⟨h, -⟩ <;> nlinarith

/-- The configuration of a state. -/
def ofState (r : ℕ) (x : P.Surface) :
    C(lowStates (P.position x), TopCat.configurationSpace (Fin (r + 1)) P.Surface) := by
  have h (q : lowStates (P.position x)) (i : Fin (r + 1)) :
      (if i = 0 then q.1.1 else (i : ℕ) + q.1.2) ∈ range P.position := by
    split_ifs
    · rcases q.2.1 with h | ⟨h, h'⟩
      · exact P.mem_range_position_of_im_pos h
      · convert P.add_mul_I_mem_range_position x (sub_nonneg.2 h') using 1
        apply Complex.ext <;> simp [h]
    · exact P.mem_range_position_of_im_pos (by simpa using q.2.2.1)
  exact {
    toFun q := ⟨fun i => P.unfold (if i = 0 then q.1.1 else (i : ℕ) + q.1.2), fun i j e => by
      have e := congrArg P.position e
      simp only at e
      rw [P.position_unfold (h q i), P.position_unfold (h q j)] at e
      have key (k : Fin (r + 1)) (hk : k ≠ 0) : q.1.1 ≠ (k : ℕ) + q.1.2 := fun e => by
        have hk' : (1 : ℝ) ≤ (k : ℕ) := by
          exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 hk)
        have := q.2.2.2
        rw [e] at this
        simp at this
        linarith
      split_ifs at e with hi hj hj
      · exact hi.trans hj.symm
      · exact absurd e (key j hj)
      · exact absurd e.symm (key i hi)
      · exact Fin.ext (by exact_mod_cast add_right_cancel e)⟩
    continuous_toFun := continuous_induced_rng.2 (continuous_pi fun i =>
      P.continuousOn_unfold.comp_continuous (by split_ifs <;> fun_prop) fun q => h q i) }

theorem ofState_apply (x : P.Surface) (q : lowStates (P.position x)) (i : Fin (r + 1)) :
    (ofState P r x q).1 i = P.unfold (if i = 0 then q.1.1 else (i : ℕ) + q.1.2) :=
  rfl

/-- The points of a family, without their framings. -/
def points (r : ℕ) : C(P.PointFamily r, TopCat.configurationSpace (Fin r) P.Surface) where
  toFun c := ⟨c.point, c.2.1⟩
  continuous_toFun := continuous_induced_rng.2 (continuous_pi PointFamily.continuous_point)

/-- The way in the plane from the first point down and then below the others to `z`. -/
def descent (z : ℂ) : Path Complex.I z :=
  (Path.segment Complex.I (z.re + Complex.I / 2)).trans (Path.segment _ z)

theorem descent_mem {z : ℂ} (hz : z.im ≤ 0) (t : unitInterval) :
    (descent z t, Complex.I) ∈ lowStates z := by
  obtain ⟨h₀, h₁⟩ := t.2
  rw [descent, Path.trans_apply]
  split_ifs with h
  · simp only [Path.segment_apply]
    rcases h₀.eq_or_lt with h' | h'
    · simp [lowStates, AffineMap.lineMap_apply, ← h']
    · simp [lowStates, AffineMap.lineMap_apply]
      constructor <;> left <;> linarith
  · have := mul_nonneg (show 0 ≤ 1 - (2 * (t : ℝ) - 1) by linarith)
      (show 0 ≤ 2⁻¹ - z.im by linarith)
    simp [lowStates, AffineMap.lineMap_apply]
    exact ⟨.inr (by linarith), .inl (by nlinarith)⟩

variable {x : P.Surface} (hx : (P.position x).im ≤ 0)

include hx in
/-- Paths of states with the same ends are homotopic. -/
theorem homotopic_lowStates {u v : lowStates (P.position x)} (p q : Path u v) : p.Homotopic q := by
  have := (starConvex_lowStates hx).contractibleSpace ⟨u, u.2⟩
  exact SimplyConnectedSpace.paths_homotopic p q

variable (a : Fin n) (e : unitInterval)

/-- The canonical path of the family at an end of the crossing is a path of low states. -/
theorem exists_path_canonicalPath (r : ℕ) :
    ∃ (u v : lowStates (P.position (P.bandMap (a, bandMiddle e)))) (κ : Path u v),
      u.1 = (P.position (P.bandMap (a, bandMiddle e)), 4 * n + Complex.I) ∧
      v.1 = (Complex.I, Complex.I) ∧
      ∀ t, points P _ (P.canonicalPath (P.crossingFamily a (isBystander_frontBystanders n r) e) t) =
        ofState P r _ (κ t) := by
  have hx := P.im_position_bandMiddle a e
  have hx' := P.neg_two_le_im_position (P.bandMap (a, bandMiddle e))
  have h0 := P.point_crossingFamily_self a (isBystander_frontBystanders n r) e
  have h1 {i : Fin (r + 1)} := P.position_crossingFamily_of_ne a (isBystander_frontBystanders n r) e
    (i := i)
  have ho := P.order_crossingFamily_front (r := r) a e
  set z := P.position (P.bandMap (a, bandMiddle e))
  set c := P.crossingFamily a (isBystander_frontBystanders n r) e
  have m1 (t : unitInterval) : (z + (3 * (t : ℝ) : ℝ) * Complex.I,
      4 * n + Complex.I + (3 * (t : ℝ) : ℝ) * Complex.I) ∈ lowStates z := by
    have := t.2.1
    simp [lowStates]
    exact ⟨.inr this, by linarith, .inl (by linarith)⟩
  have m2 (t : unitInterval) : (lineMapPoint (z + 3 * Complex.I) Complex.I t,
      lineMapPoint (4 * n + Complex.I + 3 * Complex.I) Complex.I t) ∈ lowStates z := by
    obtain ⟨h₀, h₁⟩ := t.2
    simp [lowStates, lineMapPoint]
    refine ⟨.inl (by nlinarith), by nlinarith, ?_⟩
    rcases h₁.eq_or_lt with h | h
    · simp [h]
    · left
      nlinarith
  let κ₁ : Path (X := lowStates z) ⟨_, m1 0⟩ ⟨_, m1 1⟩ := {
    toFun t := ⟨_, m1 t⟩
    continuous_toFun := by fun_prop
    source' := rfl
    target' := rfl }
  let κ₂ : Path (X := lowStates z) ⟨_, m2 0⟩ ⟨_, m2 1⟩ := {
    toFun t := ⟨_, m2 t⟩
    continuous_toFun := by
      simp only [lineMapPoint]
      fun_prop
    source' := rfl
    target' := rfl }
  have hj : (⟨_, m1 1⟩ : lowStates z) = ⟨_, m2 0⟩ := by
    refine Subtype.ext (Prod.ext ?_ ?_) <;> simp [lineMapPoint]
  refine ⟨_, _, κ₁.trans (κ₂.cast hj rfl), Prod.ext ?_ ?_, ?_, fun t => ?_⟩
  · change z + _ = z
    simp
  · simp
  · simp [lineMapPoint]
  · rw [canonicalPath, Path.trans_apply, Path.trans_apply]
    have hp (i : Fin (r + 1)) :
        P.position (c.point i) = if i = 0 then z else i + (4 * n + Complex.I) := by
      split_ifs with hi
      · rw [hi, h0]
      · rw [h1 hi, frontBystanders]
        push_cast
        ring
    split_ifs with h
    · refine Subtype.ext (funext fun i => congrArg P.unfold ?_)
      rw [hp]
      split_ifs
      · rfl
      · exact add_assoc _ _ _
    · refine Subtype.ext (funext fun i => congrArg P.unfold ?_)
      rw [position_raise, hp, position_standardFamily, ho]
      change lineMapPoint _ ((i : ℕ) + Complex.I) _ =
        if i = 0 then lineMapPoint _ _ _ else (i : ℕ) + lineMapPoint _ _ _
      split_ifs with hi
      · simp [hi]
      · simp only [lineMapPoint, Icc.coe_one]
        push_cast
        ring

/-- Places beside the first point, to which the others move. -/
def toStandard (n r : ℕ) : Path (frontBystanders n r) (fun i => (i : ℕ) + Complex.I) where
  toFun t i := lineMapPoint (4 * n + Complex.I) Complex.I t + (i : ℕ)
  continuous_toFun := by
    simp only [lineMapPoint]
    fun_prop
  source' := funext fun i => by simp [lineMapPoint, frontBystanders]; ring
  target' := funext fun i => by simp [lineMapPoint, add_comm]

theorem im_lineMapPoint_I (t : unitInterval) :
    (lineMapPoint (4 * n + Complex.I) Complex.I t).im = 1 := by
  simp [lineMapPoint]

theorem isBystander_toStandard (n r : ℕ) (t : unitInterval) :
    IsBystander (0 : Fin (r + 1)) (toStandard n r t) := by
  refine ⟨fun i _ j _ h => Fin.ext ?_, fun i _ => ?_⟩
  · exact_mod_cast add_left_cancel h
  · change 0 < (lineMapPoint _ _ t + ((i : ℕ) : ℂ)).im
    simp [im_lineMapPoint_I]

/-- The surface without the points of a standard family but the first. -/
abbrev Complement (r : ℕ) : Type :=
  {p : P.Surface // ∀ j ≠ (0 : Fin (r + 1)), p ≠ (points P _ (P.standardFamily 1)).1 j}

theorem point_standardFamily (i : Fin (r + 1)) :
    (points P _ (P.standardFamily 1)).1 i = P.unfold ((i : ℕ) + Complex.I) :=
  rfl

theorem bandMap_ne_standardFamily (e : unitInterval) (j : Fin (r + 1)) :
    P.bandMap (a, bandMiddle e) ≠ (points P _ (P.standardFamily 1)).1 j := fun h => by
  have h := congrArg P.position h
  rw [point_standardFamily, P.position_unfold_of_im_pos (by simp)] at h
  have := P.im_position_bandMiddle a e
  simp [h] at this
  linarith

/-- In the complement of the others, the way of the first point of a standard family down to the
middle of the handle `a` at the height `e / 2`. -/
def descentPath (r : ℕ) :
    Path (X := Complement P r)
      ⟨(points P _ (P.standardFamily 1)).1 0, fun _ hj h => hj ((points P _ _).2 h.symm)⟩
      ⟨P.bandMap (a, bandMiddle e), fun j _ => bandMap_ne_standardFamily P a e j⟩ where
  toFun t := ⟨P.unfold (descent (P.position (P.bandMap (a, bandMiddle e))) t), fun j hj h => hj <|
    (ofState P r _ ⟨_, descent_mem (P.im_position_bandMiddle a e) t⟩).2 <| by
      rw [ofState_apply, ofState_apply, if_neg hj, if_pos rfl]
      exact h.symm⟩
  continuous_toFun := by
    have (t : unitInterval) := descent_mem (P.im_position_bandMiddle a e) t
    refine Continuous.subtype_mk ?_ _
    exact (continuous_apply (0 : Fin (r + 1))).comp <| continuous_subtype_val.comp <|
      (ofState P r _).continuous.comp <|
        ((descent _).continuous.prodMk continuous_const).subtype_mk this
  source' := Subtype.ext <| (congrArg P.unfold (descent _).source).trans <| by
    simp [point_standardFamily]
  target' := Subtype.ext <| (congrArg P.unfold (descent _).target).trans (P.unfold_position _)

/-- In the complement of the others, the way through the handle `a`. -/
def climbPath (r : ℕ) :
    Path (X := Complement P r)
      ⟨P.bandMap (a, bandMiddle 0), fun j _ => bandMap_ne_standardFamily P a 0 j⟩
      ⟨P.bandMap (a, bandMiddle 1), fun j _ => bandMap_ne_standardFamily P a 1 j⟩ where
  toFun s := ⟨P.bandMap (a, bandMiddle s), fun j _ => bandMap_ne_standardFamily P a s j⟩
  continuous_toFun :=
    (P.bandMap.continuous.comp (continuous_const.prodMk continuous_bandMiddle)).subtype_mk _
  source' := rfl
  target' := rfl

/-- The loop round the handle `a` of the first point of a standard family: below the others it goes
to the bottom of the handle, climbs through it and comes back. -/
def handleLoop (r : ℕ) :
    Path (X := Complement P r)
      ⟨(points P _ (P.standardFamily 1)).1 0, fun _ hj h => hj ((points P _ _).2 h.symm)⟩
      ⟨(points P _ (P.standardFamily 1)).1 0, fun _ hj h => hj ((points P _ _).2 h.symm)⟩ :=
  ((descentPath P a 0 r).trans (climbPath P a r)).trans (descentPath P a 1 r).symm

include hx in
/-- Paths of families of points which come from low states with the same ends are homotopic. -/
theorem homotopic_of_lowStates {c d : TopCat.configurationSpace (Fin (r + 1)) P.Surface}
    (p q : Path c d) {u v : lowStates (P.position x)} (p' q' : Path u v)
    (hp : ∀ t, p t = ofState P r x (p' t)) (hq : ∀ t, q t = ofState P r x (q' t)) :
    p.Homotopic q := by
  obtain rfl : c = ofState P r x u := by simpa using hp 0
  obtain rfl : d = ofState P r x v := by simpa using hp 1
  obtain rfl : p = p'.map (ofState P r x).continuous := Path.ext (funext hp)
  obtain rfl : q = q'.map (ofState P r x).continuous := Path.ext (funext hq)
  exact (homotopic_lowStates P hx p' q').map _

/-- The braid of a loop, point by point. -/
theorem pushStrand_mk {ι X : Type*} [DecidableEq ι] [TopologicalSpace X]
    (x : TopCat.configurationSpace ι X) (i : ι)
    (γ : Path (X := {p : X // ∀ j ≠ i, p ≠ x.1 j}) ⟨x.1 i, fun _ hj h => hj (x.2 h.symm)⟩
      ⟨x.1 i, fun _ hj h => hj (x.2 h.symm)⟩) (δ : Path x x)
    (h : ∀ t, (δ t).1 = Function.update x.1 i (γ t)) :
    SurfaceBraid.pushStrand x i (.fromPath (.mk γ)) = .fromPath (.mk δ) :=
  (FundamentalGroup.mapOfEq_apply _ _ _).trans <|
    congrArg Path.Homotopic.Quotient.mk <| Path.ext <| funext fun t => Subtype.ext (h t).symm

/-- A loop which begins with the reverse of a path and ends with a path, moved across a square. -/
theorem trans_trans_eq {X : Type*} [TopologicalSpace X] {y c₀ c₁ d₀ d₁ : X}
    {K₀ : Path.Homotopic.Quotient c₀ y} {K₁ : Path.Homotopic.Quotient c₁ y}
    {C : Path.Homotopic.Quotient c₀ c₁} {B₀ : Path.Homotopic.Quotient c₀ d₀}
    {B₁ : Path.Homotopic.Quotient c₁ d₁} {C' : Path.Homotopic.Quotient d₀ d₁}
    (h : C.trans B₁ = B₀.trans C') :
    (K₀.symm.trans C).trans K₁ = ((K₀.symm.trans B₀).trans C').trans (K₁.symm.trans B₁).symm := by
  have e : ((K₀.symm.trans C).trans K₁).trans (K₁.symm.trans B₁) = (K₀.symm.trans B₀).trans C' := by
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc K₁,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_assoc, h, Path.Homotopic.Quotient.trans_assoc]
  rw [← e, Path.Homotopic.Quotient.trans_assoc _ (K₁.symm.trans B₁),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]

/-- The loop `frontLoop a r` of the proofs agrees with a pure braid in which one strand moves: when
the framings are forgotten, it is the braid at the standard family of `r + 1` points in which the
first point runs round the handle `a`, below the others, and the others stand still. -/
theorem map_frontLoop (r : ℕ) :
    FundamentalGroup.map (points P (r + 1)) (P.standardFamily 1)
        (.fromPath (.mk (P.frontLoop a r))) =
      SurfaceBraid.pushStrand (points P (r + 1) (P.standardFamily 1)) 0
        (.fromPath (.mk (handleLoop P a r))) := by
  have hβ := isBystander_toStandard n r
  have hw := isBystander_frontBystanders n r
  have hv : IsBystander 0 fun i : Fin (r + 1) => (i : ℕ) + Complex.I :=
    (toStandard n r).target ▸ hβ 1
  let y := points P (r + 1) (P.standardFamily 1)
  let K (e : unitInterval) : Path (points P _ (P.crossingFamily a hw e)) y :=
    ((P.canonicalPath _).map (points P _).continuous).cast rfl
      (congrArg (points P _ <| P.standardFamily ·) (P.order_crossingFamily_front a e)).symm
  have near (s : unitInterval) : (points P _ (P.crossingFamily a hv s)).1 =
      Function.update y.1 0 (P.bandMap (a, bandMiddle s)) := by
    funext i
    rcases eq_or_ne i 0 with rfl | hi
    · exact (P.point_crossingFamily_self a hv s).trans (Function.update_self 0 _ y.1).symm
    · exact (if_neg hi).trans (Function.update_of_ne hi _ y.1).symm
  have low (e t : unitInterval) :
      (ofState P r _ ⟨_, descent_mem (P.im_position_bandMiddle a e) t⟩).1 =
        Function.update y.1 0 (descentPath P a e r t) := by
    funext i
    rw [ofState_apply]
    rcases eq_or_ne i 0 with rfl | hi
    · exact (Function.update_self 0 _ y.1).symm
    · rw [if_neg hi]
      exact (Function.update_of_ne hi _ y.1).symm
  let d (e : unitInterval) : Path (X := lowStates (P.position (P.bandMap (a, bandMiddle e))))
      ⟨_, descent_mem (P.im_position_bandMiddle a e) 0⟩
      ⟨_, descent_mem (P.im_position_bandMiddle a e) 1⟩ := {
    toFun t := ⟨_, descent_mem (P.im_position_bandMiddle a e) t⟩
    continuous_toFun := by fun_prop
    source' := rfl
    target' := rfl }
  let D (e : unitInterval) : Path y (points P _ (P.crossingFamily a hv e)) :=
    ((d e).map (ofState P r _).continuous).cast
      (Subtype.ext <| by
        refine Eq.trans ?_ (low e 0).symm
        rw [Path.source]
        exact (Function.update_eq_self ..).symm)
      (Subtype.ext <| by
        refine (near e).trans (Eq.trans ?_ (low e 1).symm)
        rw [Path.target])
  let δ := ((D 0).trans ((P.crossingPath a hv).map (points P _).continuous)).trans (D 1).symm
  have hδ (t : unitInterval) : (δ t).1 = Function.update y.1 0 (handleLoop P a r t).1 := by
    simp only [δ, handleLoop, Path.trans_apply]
    split_ifs
    · exact low 0 _
    · exact near _
    · exact low 1 _
  have hK (e : unitInterval) : ((K e).symm.trans
      ((P.bystanderPath a (toStandard n r) hβ e).map (points P _).continuous)).Homotopic (D e) := by
    obtain ⟨u, v, κ, hu, hv, hκ⟩ := exists_path_canonicalPath P a e r
    have hx := P.im_position_bandMiddle a e
    have m (t : unitInterval) : (P.position (P.bandMap (a, bandMiddle e)),
        lineMapPoint (4 * n + Complex.I) Complex.I t) ∈
          lowStates (P.position (P.bandMap (a, bandMiddle e))) := by
      rw [lowStates, mem_ofPred_eq, im_lineMapPoint_I]
      exact ⟨.inr ⟨rfl, le_rfl⟩, one_pos, .inl (hx.trans_lt one_pos)⟩
    let b : Path (X := lowStates (P.position (P.bandMap (a, bandMiddle e)))) ⟨_, m 0⟩ ⟨_, m 1⟩ := {
      toFun t := ⟨_, m t⟩
      continuous_toFun := by
        simp only [lineMapPoint]
        fun_prop
      source' := rfl
      target' := rfl }
    have hb (t : unitInterval) :
        points P _ (P.crossingFamily a (hβ t) e) = ofState P r _ (b t) := by
      refine Subtype.ext (funext fun i => ?_)
      rw [ofState_apply]
      rcases eq_or_ne i 0 with rfl | hi
      · exact (P.point_crossingFamily_self a (hβ t) e).trans (P.unfold_position _).symm
      · exact (if_neg hi).trans (congrArg P.unfold ((add_comm _ _).trans (if_neg hi).symm))
    have hu' : u = ⟨_, m 0⟩ := Subtype.ext (hu.trans (Prod.ext rfl (by simp [lineMapPoint])))
    refine homotopic_of_lowStates P hx _ _
      ((κ.symm.trans (b.cast hu' rfl)).cast (Subtype.ext (hv ▸ Prod.ext (descent _).source rfl))
        (Subtype.ext (Prod.ext (descent _).target (by simp [lineMapPoint]))))
      (d e) (fun t => ?_) fun t => rfl
    rw [Path.cast_coe, Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hκ _
    · exact hb _
  have hC := (P.homotopic_crossingPath a (toStandard n r) hβ).map (points P _)
  refine Eq.trans ?_ (pushStrand_mk _ _ _ δ hδ).symm
  have e₁ : (P.frontLoop a r).map (points P _).continuous =
      ((K 0).symm.trans ((P.crossingPath a hw).map (points P _).continuous)).trans (K 1) := by
    ext t
    simp only [frontLoop, Path.map_coe, Path.cast_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> rfl
  refine (congrArg Path.Homotopic.Quotient.mk e₁).trans ?_
  rw [Path.map_trans, Path.map_trans] at hC
  have hC := Path.Homotopic.Quotient.eq.2 hC
  have h₀ := Path.Homotopic.Quotient.eq.2 (hK 0)
  have h₁ := Path.Homotopic.Quotient.eq.2 (hK 1)
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, δ] at hC h₀ h₁ ⊢
  rw [← h₀, ← h₁]
  exact trans_trans_eq hC

/-- A family of points with the framing one at each of them. -/
def unitFramed (r : ℕ) : C(TopCat.configurationSpace (Fin r) P.Surface, P.PointFamily r) where
  toFun c := ⟨fun i => (c.1 i, 1), c.2, fun _ => one_ne_zero⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).prodMk continuous_const) _

/-- The framings stay equal to one on the canonical path of a family in which they are one. -/
theorem framing_canonicalPath {c : P.PointFamily r} (hc : ∀ i, c.framing i = 1) (t : unitInterval)
    (i : Fin r) : PointFamily.framing (P.canonicalPath c t) i = 1 := by
  rw [canonicalPath, Path.trans_apply]
  split_ifs
  · exact hc i
  · change Complex.exp (lineMapPoint (log (c.framing i)) (log 1) _) = 1
    simp [lineMapPoint, hc i]

/-- **The loop with its framings** is the same braid with the framing one at every point. -/
theorem frontLoop_eq (r : ℕ) : (.fromPath (.mk (P.frontLoop a r)) :
    FundamentalGroup (P.PointFamily (r + 1)) (P.standardFamily 1)) =
      FundamentalGroup.map (unitFramed P (r + 1)) (points P (r + 1) (P.standardFamily 1))
        (SurfaceBraid.pushStrand (points P (r + 1) (P.standardFamily 1)) 0
          (.fromPath (.mk (handleLoop P a r)))) := by
  rw [← map_frontLoop]
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext (funext fun i =>
    Prod.ext rfl ?_)))
  simp only [frontLoop, Path.cast_coe, Path.trans_apply]
  split_ifs
  · exact framing_canonicalPath P (fun _ => rfl) _ i
  · rfl
  · exact framing_canonicalPath P (fun _ => rfl) _ i

end Published2.Links.FactorizationHomology
