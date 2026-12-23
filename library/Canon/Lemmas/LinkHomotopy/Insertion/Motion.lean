/-
Braids inside an open subset of the disc: pushing into it and smoothing.
-/
import Canon.Lemmas.LinkHomotopy.Braid
import Canon.Lemmas.LinkHomotopy.Monotone
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Braids inside an open subset of the disc

Distinct points of a connected open subset of the plane move to any other such points without
meeting.  Hence every configuration over points of a connected open subset `W` of the open disc is
link-homotopic to a monotone one all of whose strands lie over `W`: squeeze the disc towards a
small disc inside `W`.  Such a configuration is link-homotopic to one whose strands are smooth and
rest near their ends.

## Main results

* `LinkHomotopy.exists_motion`: moving points without collisions.
* `LinkHomotopy.Config.exists_ofPlanar_mem`: a monotone representative over the open set.
* `LinkHomotopy.Config.exists_smooth_planar`: a smooth representative over the open set.
-/

open Set Function
open scoped unitInterval ContDiff

noncomputable section

namespace LinkHomotopy

/-- Distinct points of a connected open set of the plane move inside it to distinct other points,
none of which is a starting point, without meeting. -/
theorem exists_motion_of_disjoint : ∀ {n : ℕ} {W : Set ℂ}, IsOpen W → IsPreconnected W →
    ∀ a b : Fin n → ℂ, (∀ j, a j ∈ W) → (∀ j, b j ∈ W) → Injective a → Injective b →
      (∀ j k, a j ≠ b k) →
      ∃ P : ∀ j, Path (a j) (b j), (∀ j t, P j t ∈ W) ∧ ∀ j k, j ≠ k → ∀ t, P j t ≠ P k t
  | 0, _, _, _, _, _, _, _, _, _, _ => ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | n + 1, W, hW, hWc, a, b, ha, hb, hai, hbi, hab => by
    set l := Fin.last n
    obtain ⟨P, hP, hPne⟩ := exists_motion_of_disjoint (hW.sdiff isClosed_singleton)
      (SurfaceHomogeneous.isPreconnected_diff_singleton hW hWc (a l))
      (fun j => a j.castSucc) (fun j => b j.castSucc)
      (fun j => ⟨ha _, fun e => Fin.castSucc_ne_last j (hai e)⟩)
      (fun j => ⟨hb _, fun e => hab l _ (mem_singleton_iff.1 e).symm⟩)
      (hai.comp (Fin.castSucc_injective n)) (hbi.comp (Fin.castSucc_injective n))
      fun j k => hab _ _
    set S : Set ℂ := range fun j : Fin n => b j.castSucc
    have hal : a l ∈ W \ S := ⟨ha l, by rintro ⟨j, e⟩; exact hab l _ e.symm⟩
    have hbl : b l ∈ W \ S := ⟨hb l, by rintro ⟨j, e⟩; exact Fin.castSucc_ne_last j (hbi e)⟩
    have hjo : JoinedIn (W \ S) (a l) (b l) :=
      (((hW.sdiff (finite_range _).isClosed).isConnected_iff_isPathConnected).1
        ⟨⟨_, hal⟩, SurfaceHomogeneous.isPreconnected_diff_finite hW hWc
          (finite_range _)⟩).joinedIn _ hal _ hbl
    let Q : ∀ j, Path (a j) (b j) :=
      Fin.lastCases ((Path.refl (a l)).trans hjo.somePath)
        fun j => (P j).trans (Path.refl (b j.castSucc))
    have hQl : Q l = (Path.refl (a l)).trans hjo.somePath := by simp [Q, l]
    have hQj : ∀ j, Q j.castSucc = (P j).trans (Path.refl (b j.castSucc)) := fun j => by simp [Q]
    have hcase : ∀ {motive : Fin (n + 1) → Prop}, motive l →
        (∀ j : Fin n, motive j.castSucc) → ∀ j, motive j := fun h h' j => Fin.lastCases h h' j
    have hlj : ∀ (j : Fin n) t, Q l t ≠ Q j.castSucc t := fun j t => by
      simp only [hQl, hQj, Path.trans_apply]
      split_ifs
      · exact fun e => (hP j _).2 e.symm
      · exact fun e => (hjo.somePath_mem _).2 ⟨j, e.symm⟩
    refine ⟨Q, hcase (fun t => ?_) (fun j t => ?_), hcase (hcase (fun h => absurd rfl h) ?_)
      fun j => hcase ?_ fun k hjk t => ?_⟩
    · simp only [hQl, Path.trans_apply]
      split_ifs
      exacts [ha l, (hjo.somePath_mem _).1]
    · simp only [hQj, Path.trans_apply]
      split_ifs
      exacts [(hP j _).1, hb _]
    · exact fun j _ t => hlj j t
    · exact fun _ t => (hlj j t).symm
    · simp only [hQj, Path.trans_apply]
      split_ifs
      exacts [hPne j k (fun e => hjk (congrArg _ e)) _,
        fun e => hjk (hbi e)]

/-- Distinct points of a connected open set of the plane move inside it to any distinct points
without meeting. -/
theorem exists_motion {n : ℕ} {W : Set ℂ} (hW : IsOpen W) (hWc : IsPreconnected W)
    {a b : Fin n → ℂ} (ha : ∀ j, a j ∈ W) (hb : ∀ j, b j ∈ W) (hai : Injective a)
    (hbi : Injective b) :
    ∃ P : ∀ j, Path (a j) (b j), (∀ j t, P j t ∈ W) ∧ ∀ j k, j ≠ k → ∀ t, P j t ≠ P k t := by
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨j₀⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hinf : (W \ (range a ∪ range b)).Infinite :=
    (infinite_of_mem_nhds _ (hW.mem_nhds (ha j₀))).sdiff
      ((finite_range a).union (finite_range b))
  let d : Fin n → ℂ := fun j => hinf.natEmbedding _ j
  have hd : ∀ j, d j ∈ W \ (range a ∪ range b) := fun j => Subtype.prop _
  have hdi : Injective d := fun j k e =>
    Fin.val_injective ((hinf.natEmbedding _).injective (Subtype.ext e))
  obtain ⟨P, hP, hPne⟩ := exists_motion_of_disjoint hW hWc a d ha (fun j => (hd j).1) hai hdi
    fun j k e => (hd k).2 (Or.inl ⟨j, e⟩)
  obtain ⟨Q, hQ, hQne⟩ := exists_motion_of_disjoint hW hWc d b (fun j => (hd j).1) hb hdi hbi
    fun j k e => (hd j).2 (Or.inr ⟨k, e.symm⟩)
  refine ⟨fun j => (P j).trans (Q j), fun j t => ?_, fun j k hjk t => ?_⟩
  · rw [Path.trans_apply]
    split_ifs
    exacts [hP j _, hQ j _]
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [hPne j k hjk _, hQne j k hjk _]

namespace Config

variable {n : ℕ} {p : Fin n → ℂ}

/-- The horizontal part of a stack. -/
theorem horizontal_stack (c d : Config p) (j : Fin n) :
    (c.stack d).horizontal j = (c.horizontal j).trans (d.horizontal j) := by
  ext t
  show (stackPath c d j t).1 = _
  rw [stackPath_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- Monotone configurations with the same horizontal parts are equal. -/
theorem IsMonotone.ext_horizontal {c d : Config p} (hc : c.IsMonotone) (hd : d.IsMonotone)
    (h : ∀ j, c.horizontal j = d.horizontal j) : c = d :=
  Config.ext fun j t => Prod.ext (DFunLike.congr_fun (h j) t :) ((hc j t).trans (hd j t).symm)

/-- A configuration over points of a connected open subset of the open disc is link-homotopic to a
monotone one whose strands lie over this subset. -/
theorem exists_ofPlanar_mem {W : Set ℂ} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hWb : W ⊆ Metric.ball 0 1) (hp : ∀ j, p j ∈ W) (hinj : Injective p) (c : Config p) :
    ∃ (x : Fin n → C(I, ℂ)) (h0 : ∀ j, x j 0 = p j) (h1 : ∀ j, x j 1 = p j)
      (hm : ∀ j t, x j t ∈ Metric.closedBall (0 : ℂ) 1) (hne : ∀ j k, j ≠ k → ∀ t, x j t ≠ x k t),
      (∀ j t, x j t ∈ W) ∧ c.Homotopic (ofPlanar x h0 h1 hm hne) := by
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨j₀⟩⟩
  · refine ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, ?_⟩
    convert Homotopic.refl c
    exact Config.ext isEmptyElim
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds (hp j₀))
  let r : ℝ := min δ (1 / 2)
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hWm : ∀ z ∈ W, z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz =>
    Metric.ball_subset_closedBall (hWb hz)
  -- the squeeze of the disc
  let f : I → ℂ → ℂ := fun v z => (1 - (v : ℝ)) • z + (v : ℝ) • (p j₀ + r • z)
  have hf1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, p j₀ + r • z ∈ W := fun z hz => hball <| by
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)).trans (min_le_left _ _)
  have hfm : ∀ v z, z ∈ Metric.closedBall (0 : ℂ) 1 → f v z ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun v z hz => convex_closedBall (0 : ℂ) 1 hz (hWm _ (hf1 z hz))
      (by linarith [v.2.2]) v.2.1 (by ring)
  have hfinj : ∀ v, Injective (f v) := fun v z w e => by
    have h : (0 : ℝ) < 1 - v + v * r := by
      rcases eq_or_lt_of_le v.2.1 with h | h
      · simp [← h]
      · nlinarith [mul_pos h hr, v.2.2]
    refine smul_right_injective ℂ h.ne' ?_
    have e' : (1 - (v : ℝ)) • z + (v : ℝ) • (p j₀ + r • z) =
        (1 - (v : ℝ)) • w + (v : ℝ) • (p j₀ + r • w) := e
    simp only [add_smul, mul_smul, smul_add, sub_smul, one_smul] at e' ⊢
    linear_combination e'
  have hf0 : ∀ z, f 0 z = z := fun z => by simp [f]
  have hfc : Continuous fun w : I × ℂ => f w.1 w.2 := by fun_prop
  have hpc : ∀ j, p j ∈ Metric.closedBall (0 : ℂ) 1 := fun j => hWm _ (hp j)
  obtain ⟨P, hP, hPne⟩ := exists_motion hW hWc hp (fun j => show f 1 (p j) ∈ W by
    simpa [f] using hf1 _ (hpc j)) hinj ((hfinj 1).comp hinj)
  -- from each point out along the motion and back along the squeeze
  let S : ∀ (v : I) (j : Fin n), Path (f 1 (p j)) (f v (p j)) := fun v j =>
    { toFun := fun t => f (max (unitInterval.symm t) v) (p j)
      continuous_toFun := by fun_prop
      source' := by simp [max_eq_left unitInterval.le_one']
      target' := by simp }
  let L : ∀ (v : I) (j : Fin n), Path (p j) (f v (p j)) := fun v j => (P j).trans (S v j)
  have hLc : ∀ j, Continuous fun w : I × I => L w.1 j w.2 := fun j =>
    Path.trans_continuous_family (a := fun _ : I => p j) (b := fun _ => f 1 (p j))
      (c := fun v => f v (p j)) (fun _ => P j) ((P j).continuous.comp continuous_snd)
      (fun v => S v j) (show Continuous fun w : I × I =>
        f (max (unitInterval.symm w.2) w.1) (p j) by fun_prop)
  have trans_ne : ∀ {a b e a' b' e' : ℂ} {u : Path a b} {v : Path b e} {u' : Path a' b'}
      {v' : Path b' e'}, (∀ t, u t ≠ u' t) → (∀ t, v t ≠ v' t) →
      ∀ t, u.trans v t ≠ u'.trans v' t := fun h h' t => by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [h _, h' _]
  have trans_mem : ∀ {S : Set ℂ} {a b e : ℂ} {u : Path a b} {v : Path b e},
      (∀ t, u t ∈ S) → (∀ t, v t ∈ S) → ∀ t, u.trans v t ∈ S := fun h h' t => by
    rw [Path.trans_apply]
    split_ifs
    exacts [h _, h' _]
  have hLne : ∀ v j k, j ≠ k → ∀ t, L v j t ≠ L v k t := fun v j k hjk =>
    trans_ne (hPne j k hjk) fun t => (hfinj _).ne (hinj.ne hjk)
  have hLm : ∀ v j t, L v j t ∈ Metric.closedBall (0 : ℂ) 1 := fun v j =>
    trans_mem (fun t => hWm _ (hP j t)) fun t => hfm _ _ (hpc j)
  let Lc : Config p := ofPlanar (fun j => (L 0 j).toContinuousMap) (fun j => (L 0 j).source)
    (fun j => (L 0 j).target.trans (hf0 _)) (hLm 0) (hLne 0)
  have hpb : ∀ j, p j ∈ Metric.ball (0 : ℂ) 1 := fun j => hWb (hp j)
  obtain ⟨b, hb, hcb⟩ := exists_isMonotone_homotopic hpb hinj ((Lc.reflect.stack c).stack Lc)
  let X : ∀ (v : I) (j : Fin n), Path (p j) (p j) := fun v j =>
    ((L v j).trans ((b.horizontal j).map (hfc.comp (Continuous.prodMk_right v)))).trans
      (L v j).symm
  have hXne : ∀ v j k, j ≠ k → ∀ t, X v j t ≠ X v k t := fun v j k hjk =>
    trans_ne (trans_ne (hLne v j k hjk) fun t => (hfinj v).ne (hb.fst_ne hjk t))
      fun t => hLne v j k hjk _
  have hXm : ∀ v j t, X v j t ∈ Metric.closedBall (0 : ℂ) 1 := fun v j =>
    trans_mem (trans_mem (hLm v j) fun t => hfm v _ (b.mem j t).1) fun t => hLm v j _
  have hf1' : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, f 1 z ∈ W := fun z hz => by
    simpa [f] using hf1 z hz
  have hL1 : ∀ j t, L 1 j t ∈ W := fun j =>
    trans_mem (hP j) fun t => by
      show f (max (unitInterval.symm t) 1) (p j) ∈ W
      rw [max_eq_right unitInterval.le_one']
      exact hf1' _ (hpc j)
  let Y : I → Config p := fun v =>
    ofPlanar (fun j => (X v j).toContinuousMap) (fun j => (X v j).source) (fun j => (X v j).target)
      (hXm v) (hXne v)
  refine ⟨fun j => (X 1 j).toContinuousMap, fun j => (X 1 j).source, fun j => (X 1 j).target,
    hXm 1, hXne 1,
    fun j => trans_mem (trans_mem (hL1 j) fun t => hf1' _ (b.mem j t).1) fun t => hL1 j _, ?_⟩
  have hY0 : Y 0 = (Lc.stack b).stack Lc.reflect := by
    have hLm' : Lc.IsMonotone := fun _ _ => rfl
    refine IsMonotone.ext_horizontal (fun _ _ => rfl)
      (IsMonotone.stack (IsMonotone.stack hLm' hb) hLm'.reflect) fun j => ?_
    rw [horizontal_stack, horizontal_stack]
    ext t
    show X 0 j t = _
    simp only [X, Path.trans_apply]
    split_ifs
    · rfl
    · exact hf0 _
    · rfl
  have hhom : (Y 0).Homotopic (Y 1) := homotopic_of_family Y fun j =>
    (Path.trans_continuous_family (a := fun _ : I => p j) (b := fun v => f v (p j))
      (c := fun _ => p j)
      (fun v => (L v j).trans ((b.horizontal j).map (hfc.comp (Continuous.prodMk_right v))))
      (Path.trans_continuous_family (a := fun _ : I => p j) (b := fun v => f v (p j))
        (c := fun v => f v (p j)) (fun v => L v j) (hLc j)
        (fun v => (b.horizontal j).map (hfc.comp (Continuous.prodMk_right v)))
        (show Continuous fun w : I × I => f w.1 (b.horizontal j w.2) by fun_prop))
      (fun v => (L v j).symm) (Path.symm_continuous_family _ (hLc j))).prodMk
        (continuous_subtype_val.comp continuous_snd)
  refine Homotopic.trans ?_ (hY0 ▸ hhom)
  have hR := stack_reflect_homotopic_straight hpb hinj Lc
  refine Homotopic.trans ?_ (((Homotopic.refl Lc).stack hcb).stack (Homotopic.refl Lc.reflect))
  refine Homotopic.symm (((?_ : (Lc.stack ((Lc.reflect.stack c).stack Lc)).Homotopic
    (c.stack Lc)).stack (Homotopic.refl _)).trans ((stack_assoc c Lc Lc.reflect).trans
      (((Homotopic.refl c).stack hR).trans (stack_straight c _ hinj))))
  exact (stack_assoc Lc _ Lc).symm.trans ((((stack_assoc Lc Lc.reflect c).symm.trans
    ((hR.stack (Homotopic.refl c)).trans (straight_stack c _ hinj)))).stack (Homotopic.refl Lc))

/-- A monotone configuration over an open subset of the open disc is link-homotopic to a smooth one
over this subset that rests near both ends. -/
theorem exists_smooth_planar {W : Set ℂ} (hW : IsOpen W) (hWb : W ⊆ Metric.ball 0 1)
    (x : Fin n → C(I, ℂ)) (h0 : ∀ j, x j 0 = p j) (h1 : ∀ j, x j 1 = p j)
    (hm : ∀ j t, x j t ∈ Metric.closedBall (0 : ℂ) 1)
    (hne : ∀ j k, j ≠ k → ∀ t, x j t ≠ x k t) (hx : ∀ j t, x j t ∈ W) :
    ∃ g : Fin n → ℝ → ℂ, (∀ j, ContDiff ℝ ∞ (g j)) ∧
      (∀ j t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → g j t = p j) ∧ (∀ j t, g j t ∈ W) ∧
      (∀ j k, j ≠ k → ∀ t, g j t ≠ g k t) ∧
      ∀ d : Config p, (∀ j (t : I), d.path j t = (g j t, (t : ℝ))) →
        (ofPlanar x h0 h1 hm hne).Homotopic d := by
  let O : Set (Fin n → ℂ) := {z | (∀ j, z j ∈ W) ∧ ∀ j k, j ≠ k → z j ≠ z k}
  have hO : IsOpen O := by
    simp only [O, ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite fun j => hW.preimage (continuous_apply j)).inter
      (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun k =>
        isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply j) (continuous_apply k))
  let z : I → Fin n → ℂ := fun t j => x j t
  have hz : Continuous z := continuous_pi fun j => (x j).continuous
  have hzO : ∀ t, z t ∈ O := fun t => ⟨fun j => hx j t, fun j k h => hne j k h t⟩
  obtain ⟨ε, hε, hεO⟩ := (isCompact_range hz).exists_cthickening_subset_open hO
    (range_subset_iff.2 hzO)
  let q : ℝ → I := fun t => projIcc 0 1 zero_le_one (3 * t - 1)
  have hq : Continuous q := continuous_projIcc.comp (by fun_prop)
  have hq0 : ∀ t, t ≤ 1 / 3 → q t = 0 := fun t ht => projIcc_of_le_left _ (by linarith)
  have hq1 : ∀ t, 2 / 3 ≤ t → q t = 1 := fun t ht => projIcc_of_right_le _ (by linarith)
  obtain ⟨g, hg, hga, hgb, hgd⟩ := exists_contDiff_near (hz.comp hq) (a := p) (b := p)
    (fun t ht => funext fun j => by simp [z, hq0 t ht, h0])
    (fun t ht => funext fun j => by simp [z, hq1 t ht, h1]) hε
  have hgO : ∀ t, g t ∈ O := fun t =>
    hεO (Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_range_self (q t)) (hgd t))
  refine ⟨fun j t => g t j, fun j => contDiff_pi.1 hg j, fun j t ht => ?_,
    fun j t => (hgO t).1 j, fun j k hjk t => (hgO t).2 j k hjk, fun d hd => ?_⟩
  · rcases ht with ht | ht
    exacts [congrFun (hga t ht) j, congrFun (hgb t ht) j]
  let C : ∀ w : I → Fin n → ℂ, Continuous w → (∀ t, w t ∈ O) → w 0 = p → w 1 = p → Config p :=
    fun w hc hw e e' => ofPlanar (fun j => ⟨fun t => w t j, by fun_prop⟩) (congrFun e) (congrFun e')
      (fun j t => Metric.ball_subset_closedBall (hWb ((hw t).1 j)))
      fun j k hjk t => (hw t).2 j k hjk
  have hC : ∀ (w : I → I → Fin n → ℂ) (hc : Continuous (uncurry w)) (hw : ∀ s t, w s t ∈ O)
      (e : ∀ s, w s 0 = p) (e' : ∀ s, w s 1 = p),
      (C (w 0) (hc.comp (Continuous.prodMk_right 0)) (hw 0) (e 0) (e' 0)).Homotopic
        (C (w 1) (hc.comp (Continuous.prodMk_right 1)) (hw 1) (e 1) (e' 1)) :=
    fun w hc hw e e' => homotopic_of_family
      (fun s => C (w s) (hc.comp (Continuous.prodMk_right s)) (hw s) (e s) (e' s)) fun j =>
      ((continuous_apply j).comp hc).prodMk (continuous_subtype_val.comp continuous_snd)
  let φ : I → I → I := fun s t => ⟨(1 - (s : ℝ)) * t + s * q t,
    convex_Icc (0 : ℝ) 1 t.2 (q t).2 (by linarith [s.2.2]) s.2.1 (by ring)⟩
  have a := hC (fun s t => z (φ s t)) (by fun_prop) (fun s t => hzO _)
    (fun s => funext fun j => by
      have e : φ s 0 = 0 := Subtype.ext (by simp [φ, hq0 0 (by norm_num)])
      simp [z, e, h0])
    (fun s => funext fun j => by
      have e : φ s 1 = 1 := Subtype.ext (by simp [φ, hq1 1 (by norm_num)])
      simp [z, e, h1])
  have b := hC (fun s t => (1 - (s : ℝ)) • z (q t) + (s : ℝ) • g t) (by fun_prop)
    (fun s t => hεO (Metric.closedBall_subset_cthickening (mem_range_self (q t)) ε
      (convex_closedBall _ ε (Metric.mem_closedBall_self hε.le) (Metric.mem_closedBall.2 (hgd t))
        (by linarith [s.2.2]) s.2.1 (by ring))))
    (fun s => by
      have e : z 0 = p := funext h0
      simp only [Icc.coe_zero, hq0 0 (by norm_num), hga 0 (by norm_num), e]
      rw [← add_smul, sub_add_cancel, one_smul])
    (fun s => by
      have e : z 1 = p := funext h1
      simp only [Icc.coe_one, hq1 1 (by norm_num), hgb 1 (by norm_num), e]
      rw [← add_smul, sub_add_cancel, one_smul])
  convert a.trans ?_ using 1
  · exact Config.ext fun j t => by simp [C, ofPlanar, z, φ]
  · convert b using 1
    · exact Config.ext fun j t => by simp [C, ofPlanar, z, φ]
    · exact Config.ext fun j t => by rw [hd]; simp [C, ofPlanar]

end Config

end LinkHomotopy

end
