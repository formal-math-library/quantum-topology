/-
Configurations of disjoint strands in the cylinder, for Habegger–Lin link homotopy.
-/
import Canon.Knot.DiscStringLink.HomotopyClass
import Canon.Lemmas.LinkHomotopy.HomotopicIn

/-!
# Configurations of strands up to link homotopy

A configuration over points `p` is a family of paths in the cylinder `D² × [0, 1]`, the `i`-th from
`(p i, 0)` to `(p i, 1)` and strictly between the faces at interior times, different paths having
disjoint images.  Nothing is smooth and a path may meet itself.  Link homotopy of configurations
is the relation of `DiscStringLink.LinkHomotopic`; it is the same as being joined by a continuous
family of configurations.

## Main definitions and results

* `LinkHomotopy.Config`, `LinkHomotopy.Config.Homotopic`, `LinkHomotopy.Config.ofDisc`.
* `LinkHomotopy.Config.homotopic_of_family`, `LinkHomotopy.Config.Homotopic.exists_family`.
* `LinkHomotopy.Config.stack`, `LinkHomotopy.Config.reflect`, `LinkHomotopy.Config.straight`.
* `LinkHomotopy.Config.homotopic_update`: moving one strand in the complement of the others.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

open DiscStringLink (cylinder)

/-- The closed cylinder is convex. -/
theorem convex_cylinder : Convex ℝ cylinder :=
  (convex_closedBall (0 : ℂ) 1).prod (convex_Icc 0 1)

/-- The open cylinder. -/
def innerCylinder : Set (ℂ × ℝ) := Metric.ball 0 1 ×ˢ Ioo 0 1

/-- The open cylinder is open. -/
theorem isOpen_innerCylinder : IsOpen innerCylinder :=
  Metric.isOpen_ball.prod isOpen_Ioo

/-- The open cylinder is convex. -/
theorem convex_innerCylinder : Convex ℝ innerCylinder :=
  (convex_ball (0 : ℂ) 1).prod (convex_Ioo 0 1)

/-- The open cylinder lies in the closed one. -/
theorem innerCylinder_subset : innerCylinder ⊆ cylinder :=
  prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self

/-- A configuration of strands over the points `p`: disjoint paths in the cylinder from `(p i, 0)`
to `(p i, 1)` with strictly intermediate heights at interior times. -/
structure Config {n : ℕ} (p : Fin n → ℂ) where
  /-- The strands. -/
  path : ∀ i, Path ((p i, 0) : ℂ × ℝ) (p i, 1)
  mem : ∀ i t, path i t ∈ cylinder
  height_mem : ∀ i t, t ≠ 0 → t ≠ 1 → (path i t).2 ∈ Ioo (0 : ℝ) 1
  path_ne : ∀ i j, i ≠ j → ∀ s t, path i s ≠ path j t

namespace Config

variable {n : ℕ} {p : Fin n → ℂ}

/-- The strands as functions of a real parameter. -/
def curve (c : Config p) (i : Fin n) (s : ℝ) : ℂ × ℝ :=
  (c.path i).extend s

/-- The curve on the unit interval is the path. -/
theorem curve_coe (c : Config p) (i : Fin n) (t : I) : c.curve i t = c.path i t :=
  Path.extend_apply _ t.2

/-- Configurations with the same strands are equal. -/
@[ext]
theorem ext {c c' : Config p} (h : ∀ i t, c.path i t = c'.path i t) : c = c' := by
  cases c; cases c'
  congr
  exact funext fun i => Path.ext (funext (h i))

/-- Link homotopy of configurations. -/
def Homotopic (c c' : Config p) : Prop :=
  DiscStringLink.LinkHomotopic p c.curve c'.curve

/-- A continuous family of configurations joins link-homotopic configurations. -/
theorem homotopic_of_family (C : I → Config p)
    (hC : ∀ i, Continuous fun z : I × I => (C z.1).path i z.2) : (C 0).Homotopic (C 1) := by
  let P : ℝ → I := projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  refine ⟨fun i w => (C (P w.1)).path i (P w.2), fun i => ?_, fun i t ht s hs => (C _).mem i _,
    fun i t ht => ⟨?_, ?_⟩, fun i s hs => ⟨?_, ?_⟩, fun t ht i j hij s hs s' hs' => ?_⟩
  · exact ((hC i).comp ((hP.comp continuous_fst).prodMk (hP.comp continuous_snd))).continuousOn
  · simp [P]
  · simp [P]
  · simp only [P, projIcc_left, projIcc_of_mem _ hs]
    exact (Path.extend_apply _ hs).symm
  · simp only [P, projIcc_right, projIcc_of_mem _ hs]
    exact (Path.extend_apply _ hs).symm
  · exact (C _).path_ne i j hij _ _

/-- Link homotopy of configurations is reflexive. -/
theorem Homotopic.refl (c : Config p) : c.Homotopic c :=
  homotopic_of_family (fun _ => c) fun i => (c.path i).continuous.comp continuous_snd

/-- Link homotopy of configurations is symmetric. -/
theorem Homotopic.symm {c c' : Config p} (h : c.Homotopic c') : c'.Homotopic c :=
  DiscStringLink.LinkHomotopic.symm h

/-- Link homotopy of configurations is transitive. -/
theorem Homotopic.trans {c c' c'' : Config p} (h : c.Homotopic c') (h' : c'.Homotopic c'') :
    c.Homotopic c'' :=
  DiscStringLink.LinkHomotopic.trans h h'

/-- Link-homotopic configurations are joined by a continuous family of configurations. -/
theorem Homotopic.exists_family {c c' : Config p} (h : c.Homotopic c') :
    ∃ C : I → Config p, (∀ i, Continuous fun z : I × I => (C z.1).path i z.2) ∧
      C 0 = c ∧ C 1 = c' := by
  have hh : ∀ c : Config p, ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, (c.curve i s).2 ∈ Ioo (0 : ℝ) 1 :=
    fun c i s hs => by
      rw [curve, Path.extend_apply _ (Ioo_subset_Icc_self hs)]
      exact c.height_mem i _ (fun e => hs.1.ne' (congrArg Subtype.val e))
        (fun e => hs.2.ne (congrArg Subtype.val e))
  obtain ⟨H, hc, hm, he, hs, hd, hH⟩ := DiscStringLink.LinkHomotopic.exists_strict h (hh c) (hh c')
  have hcont : ∀ i, Continuous fun z : I × I => H i (z.1, z.2) := fun i =>
    (hc i).comp_continuous (by fun_prop) fun z => ⟨z.1.2, z.2.2⟩
  refine ⟨fun t =>
    { path := fun i =>
        { toFun := fun s => H i (t, s)
          continuous_toFun := (hcont i).comp (Continuous.prodMk_right t)
          source' := (he i t t.2).1
          target' := (he i t t.2).2 }
      mem := fun i s => hm i t t.2 s s.2
      height_mem := fun i s h0 h1 => hH i t t.2 s
        ⟨lt_of_le_of_ne s.2.1 fun e => h0 (Subtype.ext e.symm),
          lt_of_le_of_ne s.2.2 fun e => h1 (Subtype.ext e)⟩
      path_ne := fun i j hij s s' => hd t t.2 i j hij s s.2 s' s'.2 }, hcont, ?_, ?_⟩
  · ext1 i s
    exact ((hs i s s.2).1).trans (curve_coe c i s)
  · ext1 i s
    exact ((hs i s s.2).2).trans (curve_coe c' i s)

/-- The configuration of a string link. -/
def ofDisc {p : Fin n ↪ DiscStringLink.openDisc} (γ : DiscStringLink p) :
    Config (DiscStringLink.centres p) where
  path i :=
    { toFun := fun t => γ.curve i t
      continuous_toFun := (γ.continuous_curve i).comp continuous_subtype_val
      source' := γ.curve_zero i
      target' := γ.curve_one i }
  mem i t := γ.curve_mem_cylinder i t.2
  height_mem i t h0 h1 := γ.height_mem_Ioo i
    (lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm))
    (lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e))
  path_ne _ _ hij s t := γ.curve_ne hij s t

/-- String links are link-homotopic exactly when their configurations are. -/
theorem homotopic_ofDisc_iff {p : Fin n ↪ DiscStringLink.openDisc} {γ γ' : DiscStringLink p} :
    (ofDisc γ).Homotopic (ofDisc γ') ↔
      DiscStringLink.LinkHomotopic (DiscStringLink.centres p) γ.curve γ'.curve := by
  have e : ∀ γ : DiscStringLink p, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (ofDisc γ).curve i s = γ.curve i s :=
    fun γ i s hs => Path.extend_apply _ hs
  constructor <;> rintro ⟨H, hc, hm, he, hs, hd⟩ <;>
    refine ⟨H, hc, hm, he, fun i s hs' => ?_, hd⟩
  · rw [← e γ i s hs', ← e γ' i s hs']; exact hs i s hs'
  · rw [e γ i s hs', e γ' i s hs']; exact hs i s hs'

/-- The straight configuration over points of the disc. -/
def straight (p : Fin n → ℂ) (hp : ∀ i, p i ∈ Metric.closedBall (0 : ℂ) 1)
    (hinj : Injective p) : Config p where
  path i :=
    { toFun := fun t => (p i, (t : ℝ))
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  mem i t := ⟨hp i, t.2⟩
  height_mem i t h0 h1 := ⟨lt_of_le_of_ne t.2.1 fun e => h0 (Subtype.ext e.symm),
    lt_of_le_of_ne t.2.2 fun e => h1 (Subtype.ext e)⟩
  path_ne i j hij s t h := hij (hinj (congrArg Prod.fst h))

/-! ### Stacking and reflection -/

/-- The squeeze of the cylinder onto its lower half. -/
def lower : C(ℂ × ℝ, ℂ × ℝ) := ⟨fun x => (x.1, x.2 / 2), by fun_prop⟩

/-- The squeeze of the cylinder onto its upper half. -/
def upper : C(ℂ × ℝ, ℂ × ℝ) := ⟨fun x => (x.1, 1 / 2 + x.2 / 2), by fun_prop⟩

/-- The reflection of the cylinder in its middle level. -/
def flip : C(ℂ × ℝ, ℂ × ℝ) := ⟨fun x => (x.1, 1 - x.2), by fun_prop⟩

/-- The `i`-th strand of the stack of two configurations. -/
def stackPath (c d : Config p) (i : Fin n) : Path ((p i, 0) : ℂ × ℝ) (p i, 1) :=
  (((c.path i).map lower.continuous).cast (by simp [lower]) (y' := ((p i, 1 / 2) : ℂ × ℝ))
      (by simp [lower])).trans
    (((d.path i).map upper.continuous).cast (by simp [upper]) (by simp [upper]; norm_num))

/-- The points of the strands of a stack. -/
theorem stackPath_apply (c d : Config p) (i : Fin n) (t : I) :
    stackPath c d i t = if h : (t : ℝ) ≤ 1 / 2 then
      lower (c.path i ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩)
    else upper (d.path i ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 h).le, t.2.2⟩⟩) := by
  rw [stackPath, Path.trans_apply]
  split_ifs <;> rfl

/-- The stack of two configurations, the first below the second. -/
def stack (c d : Config p) : Config p where
  path := stackPath c d
  mem i t := by
    rw [stackPath_apply]
    split_ifs
    · obtain ⟨h1, h2, h3⟩ := c.mem i _
      exact ⟨h1, div_nonneg h2 (by norm_num), (half_le_self h2).trans h3⟩
    · obtain ⟨h1, h2, h3⟩ := d.mem i _
      exact ⟨h1, by simp [upper]; linarith, by simp [upper]; linarith⟩
  height_mem i t h0 h1 := by
    rw [stackPath_apply]
    split_ifs with h
    · rcases eq_or_lt_of_le h with e | e
      · rw [show (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩ : I) = 1
          from Subtype.ext (show 2 * (t : ℝ) = 1 by linarith), Path.target]
        simp [lower]; norm_num
      · have := c.height_mem i ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, h⟩⟩
          (fun e' => h0 (Subtype.ext (by simpa using congrArg Subtype.val e')))
          (fun e' => e.ne (by have := congrArg Subtype.val e'; simp at this; linarith))
        exact ⟨by simp [lower]; linarith [this.1], by simp [lower]; linarith [this.2]⟩
    · rw [not_le] at h
      have := d.height_mem i ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨h.le, t.2.2⟩⟩
        (fun e' => h.ne' (by have := congrArg Subtype.val e'; simp at this; linarith))
        (fun e' => h1 (Subtype.ext (show (t : ℝ) = 1 by
          have := congrArg Subtype.val e'; simp at this; linarith)))
      exact ⟨by simp [upper]; linarith [this.1], by simp [upper]; linarith [this.2]⟩
  path_ne i j hij s t := by
    have cross : ∀ (i j : Fin n), i ≠ j → ∀ s t : I, (s : ℝ) ≤ 1 / 2 → ¬ (t : ℝ) ≤ 1 / 2 →
        stackPath c d i s ≠ stackPath c d j t := fun i j _ s t hs ht e => by
      rw [stackPath_apply, stackPath_apply, dif_pos hs, dif_neg ht] at e
      have e2 := congrArg Prod.snd e
      simp [lower, upper] at e2
      have h1 := (c.mem i ⟨2 * s, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩).2.2
      rw [not_le] at ht
      set u : I := ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht.le, t.2.2⟩⟩ with hu
      have h0 : u ≠ 0 := fun e' => ht.ne' (by
        have := congrArg Subtype.val e'; simp [hu] at this; linarith)
      rcases eq_or_ne u 1 with h | h
      · rw [h, Path.target] at e2; simp at e2; linarith
      · linarith [(d.height_mem j u h0 h).1]
    by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [stackPath_apply, stackPath_apply, dif_pos hs, dif_pos ht]
      intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact c.path_ne i j hij _ _ (Prod.ext e1 (by linarith))
    · exact cross i j hij s t hs ht
    · exact (cross j i hij.symm t s ht hs).symm
    · rw [stackPath_apply, stackPath_apply, dif_neg hs, dif_neg ht]
      intro e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact d.path_ne i j hij _ _ (Prod.ext e1 (by linarith))

/-- Stacking respects link homotopy. -/
theorem Homotopic.stack {c c' d d' : Config p} (h : c.Homotopic c') (h' : d.Homotopic d') :
    (c.stack d).Homotopic (c'.stack d') := by
  obtain ⟨C, hC, rfl, rfl⟩ := h.exists_family
  obtain ⟨D, hD, rfl, rfl⟩ := h'.exists_family
  exact homotopic_of_family (fun t => (C t).stack (D t)) fun i =>
    Path.trans_continuous_family (a := fun _ : I => ((p i, 0) : ℂ × ℝ))
      (b := fun _ => (p i, 1 / 2)) (c := fun _ => (p i, 1))
      (fun t => (((C t).path i).map lower.continuous).cast (by simp [lower]) (by simp [lower]))
      (lower.continuous.comp (hC i))
      (fun t => (((D t).path i).map upper.continuous).cast (by simp [upper])
        (by simp [upper]; norm_num))
      (upper.continuous.comp (hD i))

/-- The reflection of a configuration in the middle level of the cylinder. -/
def reflect (c : Config p) : Config p where
  path i := (((c.path i).symm.map flip.continuous).cast (by simp [flip]) (by simp [flip]))
  mem i t := by
    obtain ⟨h1, h2, h3⟩ := c.mem i (unitInterval.symm t)
    exact ⟨h1, show 0 ≤ 1 - (c.path i (unitInterval.symm t)).2 by linarith,
      show 1 - (c.path i (unitInterval.symm t)).2 ≤ 1 by linarith⟩
  height_mem i t h0 h1 := by
    have := c.height_mem i (unitInterval.symm t) (fun e => h1 (by simpa using congrArg unitInterval.symm e))
      (fun e => h0 (by simpa using congrArg unitInterval.symm e))
    exact ⟨show 0 < 1 - (c.path i (unitInterval.symm t)).2 by linarith [this.2],
      show 1 - (c.path i (unitInterval.symm t)).2 < 1 by linarith [this.1]⟩
  path_ne i j hij s t h := by
    have h2 : 1 - (c.path i (unitInterval.symm s)).2 = 1 - (c.path j (unitInterval.symm t)).2 :=
      congrArg Prod.snd h
    exact c.path_ne i j hij _ _ (Prod.ext (congrArg Prod.fst h :) (by linarith))

/-- Reflection respects link homotopy. -/
theorem Homotopic.reflect {c c' : Config p} (h : c.Homotopic c') :
    c.reflect.Homotopic c'.reflect := by
  obtain ⟨C, hC, rfl, rfl⟩ := h.exists_family
  exact homotopic_of_family (fun t => (C t).reflect) fun i =>
    flip.continuous.comp ((hC i).comp
      (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd)))

/-! ### Moving one strand -/

/-- The union of the strands other than the `i`-th. -/
def others (c : Config p) (i : Fin n) : Set (ℂ × ℝ) :=
  ⋃ j ∈ {j : Fin n | j ≠ i}, range (c.path j)

/-- A point of another strand. -/
theorem mem_others {c : Config p} {i : Fin n} {x : ℂ × ℝ} :
    x ∈ c.others i ↔ ∃ j, j ≠ i ∧ ∃ t, c.path j t = x := by
  simp [others]

/-- The other strands form a compact set. -/
theorem isCompact_others (c : Config p) (i : Fin n) : IsCompact (c.others i) :=
  (Set.toFinite _).isCompact_biUnion fun j _ => isCompact_range (c.path j).continuous

/-- The configuration with the `i`-th strand replaced. -/
def update (c : Config p) (i : Fin n) (q : Path ((p i, 0) : ℂ × ℝ) (p i, 1))
    (hq : ∀ t, q t ∈ cylinder \ c.others i)
    (hh : ∀ t, t ≠ 0 → t ≠ 1 → (q t).2 ∈ Ioo (0 : ℝ) 1) : Config p where
  path := Function.update c.path i q
  mem j t := by
    rcases eq_or_ne j i with rfl | h
    · rw [update_self]; exact (hq t).1
    · rw [update_of_ne h]; exact c.mem j t
  height_mem j t h0 h1 := by
    rcases eq_or_ne j i with rfl | h
    · rw [update_self]; exact hh t h0 h1
    · rw [update_of_ne h]; exact c.height_mem j t h0 h1
  path_ne j k hjk s t := by
    rcases eq_or_ne j i with rfl | h
    · rw [update_self, update_of_ne hjk.symm]
      exact fun e => (hq s).2 (mem_others.2 ⟨k, hjk.symm, t, e.symm⟩)
    rcases eq_or_ne k i with rfl | h'
    · rw [update_self, update_of_ne h]
      exact fun e => (hq t).2 (mem_others.2 ⟨j, h, s, e⟩)
    · rw [update_of_ne h, update_of_ne h']
      exact c.path_ne j k hjk s t

/-- Moving one strand in the cylinder off the other strands is a link homotopy. -/
theorem homotopic_update {c c' : Config p} {i : Fin n}
    (h : (c.path i).HomotopicIn (cylinder \ c.others i) (c'.path i))
    (hc : ∀ j, j ≠ i → c'.path j = c.path j) : c.Homotopic c' := by
  obtain ⟨F, hF⟩ := h.exists_homotopy
  refine ⟨fun j w => if j = i then F (projIcc 0 1 zero_le_one w.1, projIcc 0 1 zero_le_one w.2)
      else c.path j (projIcc 0 1 zero_le_one w.2), fun j => ?_, fun j t ht s hs => ?_,
    fun j t ht => ?_, fun j s hs => ?_, fun t ht j k hjk s hs s' hs' => ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp only [↓reduceIte]
      exact (F.continuous.comp (by fun_prop)).continuousOn
    · simp only [if_neg hj]
      exact ((c.path j).continuous.comp (by fun_prop)).continuousOn
  · dsimp only
    split_ifs
    · exact (hF _).1
    · exact c.mem j _
  · by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  · have e : ∀ d : Config p, d.curve j s = d.path j (projIcc 0 1 zero_le_one s) := fun d => by
      rw [curve, Path.extend_apply _ hs, projIcc_of_mem _ hs]
    rw [e, e]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, hc j hj]
  · have key : ∀ k, k ≠ i → ∀ z : I × I, ∀ u, F z ≠ c.path k u :=
      fun k hk z u e => (hF z).2 (mem_others.2 ⟨k, hk, u, e.symm⟩)
    dsimp only
    split_ifs with h1 h2 h3
    · exact absurd (h1.trans h2.symm) hjk
    · exact key k h2 _ _
    · exact (key j h1 _ _).symm
    · exact c.path_ne j k hjk _ _

end Config

end LinkHomotopy
