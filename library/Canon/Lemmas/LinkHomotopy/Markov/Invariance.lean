/-
Moves keep the closure up to link homotopy.
-/
import Canon.Lemmas.LinkHomotopy.Markov.Based
import Canon.Lemmas.LinkHomotopy.Markov.Change

/-!
# Moves keep the closure

The two stacks of two configurations have link-homotopic closures, so a conjugation keeps the
closure.  A partial conjugation becomes, after a conjugation, the conjugation of the loop of one
strand by a loop low down beside the others; the closed strand is freely homotopic to its loop off
the others, and a free homotopy forgets the conjugation.

## Main results

* `LinkHomotopy.linkHomotopic_closure_loopInsert_conj`: conjugating the loop keeps the closure.
* `LinkHomotopy.linkHomotopic_closure_conj`: conjugation keeps the closure.
* `LinkHomotopy.linkHomotopic_closure_of_isMove`: moves keep the closure.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres cylinder toSphere IsEscapeArc HomotopyClass)

noncomputable section

namespace LinkHomotopy

open LinkHomotopy.Star (base basePath column mem_column convex_column)

variable {n : ℕ} {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)}
  {O : Config (centres (i.succAboveEmb.trans p))}

/-- Conjugation keeps the closure. -/
theorem linkHomotopic_closure_conj {g x : ConfigClass p} {c d : Config (centres p)}
    (hc : ConfigClass.mk c = x) (hd : ConfigClass.mk d = g * x * g⁻¹) :
    Knot.LinkHomotopic c.closure d.closure := by
  obtain ⟨e, rfl⟩ := g.exists_mk_eq
  obtain ⟨f, hf⟩ := (x * (ConfigClass.mk e)⁻¹).exists_mk_eq
  have h1 : (f.stack e).Homotopic c := ConfigClass.mk_eq_mk_iff.1 (by
    rw [← ConfigClass.mk_mul_mk, hf, inv_mul_cancel_right, hc])
  have h2 : (e.stack f).Homotopic d := ConfigClass.mk_eq_mk_iff.1 (by
    rw [← ConfigClass.mk_mul_mk, hf, hd, mul_assoc])
  exact ((Config.linkHomotopic_closure h1).symm.trans
    (Config.linkHomotopic_closure_stack f e)).trans
    (Config.linkHomotopic_closure h2)

/-- Conjugating the loop beside fixed strands keeps the closure. -/
theorem linkHomotopic_closure_loopInsert_conj {w : ℂ} (hw : ‖w‖ = 1)
    (hO : ∀ j t, ‖(O.path j t).1‖ < 1 ∧ (O.path j t).1 ∉ segment ℝ (centres p i) w)
    {η a : Path (base p i) (base p i)} (hη : ∀ t, η t ∈ innerCylinder ∩ O.free)
    (ha : ∀ t, a t ∈ innerCylinder ∩ O.free) {c d : Config (centres p)} {h h'}
    (hc : ConfigClass.mk c = loopInsert O a h)
    (hd : ConfigClass.mk d = loopInsert O ((η.trans a).trans η.symm) h') :
    Knot.LinkHomotopic c.closure d.closure := by
  classical
  have hb : ∀ t, (η.trans a).trans η.symm t ∈ innerCylinder ∩ O.free :=
    Path.trans_mem (Path.trans_mem hη ha) (Path.symm_mem hη)
  have mkc : ∀ (x : Path (base p i) (base p i)), (∀ t, x t ∈ innerCylinder ∩ O.free) → ∀ hx,
      ∃ e : Config (centres p), e.path i = basePath i x ∧
        (∀ j, e.path (i.succAbove j) = O.path j) ∧ ConfigClass.mk e = loopInsert O x hx :=
    fun x hm hx => by
      have hh : ∀ t, t ≠ 0 → t ≠ 1 → (basePath i x t).2 ∈ Ioo (0 : ℝ) 1 :=
        upPath_height (a := x) fun t => (hm t).1.2
      refine ⟨Config.insertFree (basePath i x) O hx hh, Config.insertFree_path_self hx hh,
        Config.insertFree_path hx hh, ?_⟩
      exact Config.mk_eq_insertClass _ (fun t => by rw [Config.insertFree_path_self])
        (fun j t => by rw [Config.insertFree_path]; rfl) hx
  obtain ⟨c₀, hci, hcj, hc₀⟩ := mkc a ha h
  obtain ⟨d₀, hdi, hdj, hd₀⟩ := mkc _ hb h'
  refine ((Config.linkHomotopic_closure (ConfigClass.mk_eq_mk_iff.1 (hc.trans hc₀.symm))).trans
    ?_).trans (Config.linkHomotopic_closure (ConfigClass.mk_eq_mk_iff.1 (hd₀.trans hd.symm)))
  let U : Set ThreeSphere := {y | ∀ j t, toSphere (O.path j t).1 (O.path j t).2 ≠ y}
  have hval : ∀ j θ, ∃ t : I,
      c₀.closure (i.succAbove j) θ = toSphere (O.path j t).1 (O.path j t).2 := fun j θ => by
    refine ⟨⟨_, unitInterval.fract_mem (θ / (2 * Real.pi))⟩, ?_⟩
    rw [Config.closure_apply, Config.curve, Path.extend_apply _ (unitInterval.fract_mem _), hcj]
    rfl
  have hin : ∀ x ∈ innerCylinder ∩ O.free, toSphere x.1 x.2 ∈ U := fun x hx j t e => by
    obtain ⟨hz, m, hm⟩ := toSphere_eq_iff.1 e
    obtain ⟨-, h1, h2⟩ := O.mem j t
    obtain ⟨-, h3, h4⟩ := hx.1
    have hm0 : m = 0 := by
      have h5 : (m : ℝ) < 1 := by linarith
      have h6 : (-1 : ℝ) < m := by linarith
      have h7 : m < 1 := by exact_mod_cast h5
      have h8 : -1 < m := by exact_mod_cast h6
      omega
    exact hx.2.2 j t (Prod.ext hz (by simp [hm, hm0]))
  let α : C(I, ℂ) := (Path.segment (centres p i) w).toContinuousMap
  have hαr : range α = segment ℝ (centres p i) w := Path.range_segment _ _
  have hα0 : α 0 = centres p i := (Path.segment (centres p i) w).source
  have hα1 : ‖α 1‖ = 1 := by
    show ‖Path.segment (centres p i) w 1‖ = 1
    rw [Path.target, hw]
  have hαn : ∀ s, ‖α s‖ ≤ 1 := fun s => mem_closedBall_zero_iff.1
    (Merge.segment_subset_disc hw (hαr ▸ mem_range_self s))
  have hwall : ∀ y, shadow y ∈ range α → y ∈ U := fun y hy j t e => (hO j t).2 <| by
    rw [← hαr, ← shadow_toSphere (hO j t).1.le (O.path j t).2, e]
    exact hy
  let T : Fin (n + 1) → Set ThreeSphere := fun k => if k = i then U else range (c₀.closure k)
  have hTi : T i = U := if_pos rfl
  have hTj : ∀ j, T (i.succAbove j) = range (c₀.closure (i.succAbove j)) :=
    fun j => if_neg (Fin.succAbove_ne i j)
  have hUd : ∀ j, Disjoint U (T (i.succAbove j)) := fun j => by
    rw [hTj, disjoint_left]
    rintro _ hy ⟨θ, rfl⟩
    obtain ⟨t, ht⟩ := hval j θ
    exact hy j t ht.symm
  refine LoopHomotopic.linkHomotopic T (fun j k hjk => ?_) ?_
  · rcases Fin.eq_self_or_eq_succAbove i j with hj | ⟨j, rfl⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove i k with hk | ⟨k, rfl⟩
    · exact absurd (hj.trans hk.symm) hjk
    · exact hj.symm ▸ hTi.symm ▸ hUd k
    · exact hk.symm ▸ hTi.symm ▸ (hUd j).symm
    · rw [hTj, hTj, disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact c₀.closure_props.2.2 _ _ hjk.symm t s ht
  refine Fin.forall_iff_succAbove i |>.2 ⟨?_, fun j => ?_⟩
  · rw [hTi]
    have hm : ∀ {x : Path (base p i) (base p i)}, (∀ t, x t ∈ innerCylinder ∩ O.free) →
        ∀ t, x.map continuous_toSphere t ∈ U := fun hx t => hin _ (hx t)
    have hd' := Star.loopHomotopic_closure hdi hα0 hα1 hαn (hm hb) hwall
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at hd'
    exact (Star.loopHomotopic_closure hci hα0 hα1 hαn (hm ha) hwall).trans
      ((LoopHomotopic.conj (hm hη) (hm ha)).symm.trans hd'.symm)
  · rw [hTj]
    have e : d₀.closure (i.succAbove j) = c₀.closure (i.succAbove j) := by
      funext θ
      rw [Config.closure_apply, Config.closure_apply, Config.curve, Config.curve, hdj, hcj]
    rw [e]
    exact .refl (c₀.closure_props.1 _) (c₀.closure_props.2.1 _) mem_range_self

/-- A class killed by deleting a strand is that of a loop in the open disc. -/
theorem exists_eq_loopConfigClass {y : ConfigClass p} (hy : restrictHom i.succAboveEmb y = 1) :
    ∃ (μ : Path (centres p i) (centres p i)) (hμ : ∀ t, μ t ∈ otherFree p i),
      (∀ t, ‖μ t‖ < 1) ∧ y = loopConfigClass i μ hμ := by
  obtain ⟨x, rfl⟩ := (classEquiv p).surjective y
  rw [restrictHom_classEquiv, MulEquiv.map_eq_one_iff] at hy
  obtain ⟨L, hL, rfl⟩ := exists_isStraight_mk_eq_of_sublinkHom_eq_one i hy
  have hs : ∀ j, j ≠ i → ∀ t, ((Config.ofDisc L).path j t).1 = centres p j :=
    fun j hj t => hL j hj t
  refine ⟨(Config.ofDisc L).horizontal i, _, fun t => ?_, mk_eq_loopConfigClass hs
    (Path.HomotopicIn.refl fun t => ?_)⟩
  · exact mem_ball_zero_iff.1 (L.strand i t).2
  · have h := (Config.ofDisc L).horizontal_mem hs t
    exact ⟨h.1, fun ⟨k, hk, e⟩ => h.2 ⟨k, hk, e⟩⟩

/-- A kernel class before the straight strand is a loop low down beside the others pushed up. -/
theorem exists_lowLoop {μ : Path (centres p i) (centres p i)} (hμ : ∀ t, μ t ∈ otherFree p i)
    (hμ1 : ∀ t, ‖μ t‖ < 1) (hOP : ∀ j t, (O.path j t).1 ≠ centres p i)
    (h0 : ∀ t, basePath i (Path.refl (base p i)) t ∈ O.free) :
    ∃ (η : Path (base p i) (base p i)),
      (∀ t, η t ∈ innerCylinder ∩ ((straightConfig (i.succAboveEmb.trans p)).stack O).free) ∧
      ∀ h, loopInsert ((straightConfig (i.succAboveEmb.trans p)).stack O) η h =
        loopConfigClass i μ hμ * loopInsert O (Path.refl (base p i)) h0 := by
  let P := centres p i
  set O' := (straightConfig (i.succAboveEmb.trans p)).stack O with hO'
  have hO'P : ∀ j t, (O'.path j t).1 ≠ P := fun j t => by
    show (Config.stackPath _ _ j t).1 ≠ P
    rw [Config.stackPath_apply]
    split_ifs
    · exact fun e => Fin.succAbove_ne i j (centres_injective p e)
    · exact hOP j _
  have hlow : ∀ x : ℂ × ℝ, x.1 ∈ otherFree p i → x.2 ∈ Icc (0 : ℝ) (1 / 2) → x ∈ O'.free := by
    refine fun x hx hh => ⟨⟨hx.1, hh.1, hh.2.trans (by norm_num)⟩, fun j t e => ?_⟩
    have e : Config.stackPath _ _ j t = x := e
    rw [Config.stackPath_apply] at e
    split_ifs at e with ht
    · exact hx.2 ⟨_, Fin.succAbove_ne i j, congrArg Prod.fst e⟩
    · rcases eq_or_ne (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
          ⟨(not_le.1 ht).le, t.2.2⟩⟩ : I) 1 with h' | h'
      · rw [h', Path.target] at e
        exact hx.2 ⟨_, Fin.succAbove_ne i j, congrArg Prod.fst e⟩
      · obtain ⟨u, -⟩ := O.height_mem j _ (fun h'' => ht (by
          have : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val h''
          linarith)) h'
        have hu := congrArg Prod.snd e
        simp only [Config.upper, ContinuousMap.coe_mk] at hu
        linarith [hh.2]
  let s₀ := Path.segment ((P, 0) : ℂ × ℝ) (base p i)
  let dn := Path.segment (base p i) ((P, 1 / 4) : ℂ × ℝ)
  let η : Path (base p i) (base p i) := (dn.trans (atHeight μ (1 / 4))).trans dn.symm
  have hdn : ∀ t, (dn t).1 = P ∧ (dn t).2 ∈ Icc (1 / 4 : ℝ) (1 / 2) := fun t => by
    obtain ⟨h1, h2⟩ := Path.segment_mem_of_convex ((convex_singleton P).prod
      (convex_Icc (1 / 4 : ℝ) (1 / 2))) (show base p i ∈ _ from ⟨rfl, by norm_num [base]⟩)
      (show ((P, 1 / 4) : ℂ × ℝ) ∈ ({P} : Set ℂ) ×ˢ Icc (1 / 4 : ℝ) (1 / 2) from
        ⟨rfl, by norm_num⟩) t
    exact ⟨h1, h2⟩
  let μ' := ((Path.refl P).trans μ).trans (Path.refl P)
  have hη : ∀ t, (η t).1 = μ' t ∧ (η t).2 ∈ Icc (1 / 4 : ℝ) (1 / 2) := fun t => by
    simp only [η, μ', Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hdn _
    · exact ⟨rfl, by simp [atHeight_apply]; norm_num⟩
    · exact hdn _
  have hP : P ∈ otherFree p i := by simpa [P] using hμ 0
  have hμ' : ∀ t, μ' t ∈ otherFree p i :=
    Path.trans_mem (Path.trans_mem (fun _ => hP) hμ) fun _ => hP
  have hμ'1 : ∀ t, μ' t ∈ Metric.ball (0 : ℂ) 1 := Path.trans_mem
    (Path.trans_mem (fun _ => centres_mem_ball p i) fun t => mem_ball_zero_iff.2 (hμ1 t))
    fun _ => centres_mem_ball p i
  have hηf : ∀ t, η t ∈ innerCylinder ∩ O'.free := fun t =>
    ⟨⟨(hη t).1.symm ▸ hμ'1 t, by linarith [(hη t).2.1], by linarith [(hη t).2.2]⟩,
      hlow _ ((hη t).1.symm ▸ hμ' t) ⟨by linarith [(hη t).2.1], (hη t).2.2⟩⟩
  refine ⟨η, hηf, fun h => ?_⟩
  let s₁ := Path.segment (base p i) ((P, 1) : ℂ × ℝ)
  have hdh : ∀ t, t ≠ 0 → t ≠ 1 →
      (basePath i (Path.refl (base p i)) t).2 ∈ Ioo (0 : ℝ) 1 :=
    upPath_height (z := P) (a := Path.refl (base p i)) fun _ =>
      show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num
  set d := Config.insertFree (basePath i (Path.refl (base p i))) O h0 hdh with hd
  have hdi : d.path i = basePath i (Path.refl _) := Config.insertFree_path_self h0 hdh
  have hdj : ∀ j, d.path (i.succAbove j) = O.path j := Config.insertFree_path h0 hdh
  rw [loopConfigClass, show loopInsert O (Path.refl (base p i)) h0 = ConfigClass.mk d from
      (Config.mk_eq_insertClass d (fun t => by rw [hdi]) (fun j t => by rw [hdj]; rfl) h0).symm,
    ConfigClass.mk_mul_mk,
    Config.mk_eq_insertClass ((loopConfig i μ hμ).stack d) (D := O') (fun t => rfl) (fun j t => by
      show Config.stackPath _ _ (i.succAbove j) t = Config.stackPath _ _ j t
      rw [Config.stackPath_apply, Config.stackPath_apply, hdj]
      split_ifs
      · rw [loopConfig_path_of_ne μ hμ (Fin.succAbove_ne i j)]; rfl
      · rfl)
      (fun t => by
        have hr : ((loopConfig i μ hμ).stack d).restrict i.succAbove
            Fin.succAbove_right_injective = O' := Config.ext fun j s => by
          show Config.stackPath _ _ (i.succAbove j) s = Config.stackPath _ _ j s
          rw [Config.stackPath_apply, Config.stackPath_apply, hdj]
          split_ifs
          · rw [loopConfig_path_of_ne μ hμ (Fin.succAbove_ne i j)]; rfl
          · rfl
        exact hr ▸ Config.path_mem_free ((loopConfig i μ hμ).stack d) i.succAbove
          Fin.succAbove_right_injective (fun j => Fin.succAbove_ne i j) t)]
  refine Config.insertClass_congr (Path.HomotopicIn.symm ?_)
  -- the stack is the lift of the loop below and the line above
  let lo : Path ((P, 0) : ℂ × ℝ) (base p i) :=
    (((loopConfig i μ hμ).path i).map Config.lower.continuous).cast
      (by simp [P, Config.lower]) (by simp [base, Config.lower])
  let up : Path (base p i) ((P, 1) : ℂ × ℝ) :=
    ((d.path i).map Config.upper.continuous).cast
      (by simp [base, Config.upper]) (by simp [P, Config.upper]; norm_num)
  have hstack : Config.stackPath (loopConfig i μ hμ) d i = lo.trans up := rfl
  have hlo : ∀ t, (lo t).1 = μ t ∧ (lo t).2 ∈ Icc (0 : ℝ) (1 / 2) := fun t => by
    show (Config.lower ((loopConfig i μ hμ).path i t)).1 = μ t ∧
      (Config.lower ((loopConfig i μ hμ).path i t)).2 ∈ _
    rw [loopConfig_path_self]
    exact ⟨rfl, by simp only [Config.lower, ContinuousMap.coe_mk]; constructor <;>
      linarith [t.2.1, t.2.2]⟩
  have hs₀ : ∀ t, (s₀ t).1 = P ∧ (s₀ t).2 ∈ Icc (0 : ℝ) (1 / 2) :=
    fun t => vertical_mem (by norm_num) t
  have hη0 : ∀ t, (η t).2 ∈ Icc (0 : ℝ) (1 / 2) := fun t =>
    ⟨le_trans (by norm_num) (hη t).2.1, (hη t).2.2⟩
  have hlow' : ∀ t, ((s₀.trans η) t).1 = ((Path.refl P).trans μ') t ∧
      ((s₀.trans η) t).2 ∈ Icc (0 : ℝ) (1 / 2) := fun t => by
    simp only [Path.trans_apply]
    split_ifs
    · exact hs₀ _
    · exact ⟨(hη _).1, hη0 _⟩
  have hcol : column p i ⊆ O'.free := fun x hx =>
    ⟨Star.column_subset i hx, fun j t e => hO'P j t (e ▸ hx.1)⟩
  have hl : lo.HomotopicIn O'.free (s₀.trans η) :=
    (homotopicIn_of_fst (convex_Icc 0 (1 / 2)) (fun t => (hlo t).2) (fun t => (hlow' t).2)
      (fun t => (hlo t).1) (fun t => (hlow' t).1)
      (((Path.HomotopicIn.refl_trans hμ').trans
        ((Path.HomotopicIn.trans_refl (Path.trans_mem (fun _ => hP) hμ)).trans
          (Path.HomotopicIn.refl_trans hμ))).symm)).mono fun x hx => hlow x hx.1 hx.2
  obtain ⟨m0, mb, m1⟩ := mem_column (p := p) i
  have hu : up.HomotopicIn O'.free s₁ := Path.HomotopicIn.of_convex (convex_column i) hcol
    (fun t => by
      show Config.upper (d.path i t) ∈ column p i
      obtain ⟨h1, h2, h3⟩ : d.path i t ∈ column p i := by
        rw [hdi]
        exact upPath_mem (a := Path.refl (base p i)) (fun _ => mb) subset_rfl t
      exact ⟨h1, by simp only [Config.upper, ContinuousMap.coe_mk]; constructor <;> linarith⟩)
    (Path.segment_mem_of_convex (convex_column i) mb m1)
  show (Config.stackPath (loopConfig i μ hμ) d i).HomotopicIn O'.free (s₀.trans (η.trans s₁))
  rw [hstack]
  obtain ⟨hs₀f, hηf'⟩ := Path.mem_of_trans hl.mem_right
  exact (hl.hcomp hu).trans (Path.HomotopicIn.assoc hs₀f hηf' hu.mem_right)

/-- A loop pushed into the upper half, beside the others pushed up, has the same class. -/
theorem exists_highLoop (hOP : ∀ j t, (O.path j t).1 ≠ centres p i)
    {a : Path (base p i) (base p i)} (ha : ∀ t, a t ∈ innerCylinder ∩ O.free)
    (h : ∀ t, basePath i a t ∈ O.free) :
    ∃ b : Path (base p i) (base p i),
      (∀ t, b t ∈ innerCylinder ∩ ((straightConfig (i.succAboveEmb.trans p)).stack O).free) ∧
      ∀ h', loopInsert ((straightConfig (i.succAboveEmb.trans p)).stack O) b h' =
        loopInsert O a h := by
  set O' := (straightConfig (i.succAboveEmb.trans p)).stack O with hO'
  have hh : ∀ t, t ≠ 0 → t ≠ 1 → (basePath i a t).2 ∈ Ioo (0 : ℝ) 1 :=
    upPath_height (z := centres p i) (a := a) fun t => (ha t).1.2
  set c := Config.insertFree (basePath i a) O h hh with hc
  have hci : c.path i = basePath i a := Config.insertFree_path_self h hh
  have hcj : ∀ j, c.path (i.succAbove j) = O.path j := Config.insertFree_path h hh
  set e := (straightConfig p).stack c with he
  have hej : ∀ j t, e.path (i.succAbove j) t = O'.path j t := fun j t => by
    show Config.stackPath _ _ (i.succAbove j) t = Config.stackPath _ _ j t
    rw [Config.stackPath_apply, Config.stackPath_apply, hcj]
    split_ifs <;> rfl
  have hef : ∀ t, e.path i t ∈ O'.free := fun t => by
    have hr : e.restrict i.succAbove Fin.succAbove_right_injective = O' := Config.ext hej
    exact hr ▸ Config.path_mem_free e i.succAbove Fin.succAbove_right_injective
      (fun j => Fin.succAbove_ne i j) t
  let low : Path ((centres p i, 0) : ℂ × ℝ) (base p i) :=
    (((straightConfig p).path i).map Config.lower.continuous).cast
      (by simp [Config.lower]) (by simp [base, Config.lower])
  let up : ∀ {x y : ℂ × ℝ}, Path x y → Path (Config.upper x) (Config.upper y) :=
    fun γ => γ.map Config.upper.continuous
  let M : Path (base p i) (Config.upper (base p i)) :=
    (up (Path.segment ((centres p i, 0) : ℂ × ℝ) (base p i))).cast
      (by simp [base, Config.upper]) rfl
  let H : Path (Config.upper (base p i)) ((centres p i, 1) : ℂ × ℝ) :=
    (up (Path.segment (base p i) ((centres p i, 1) : ℂ × ℝ))).cast rfl
      (by simp [Config.upper]; norm_num)
  let s₀ := Path.segment ((centres p i, 0) : ℂ × ℝ) (base p i)
  let s₁ := Path.segment (base p i) ((centres p i, 1) : ℂ × ℝ)
  let b : Path (base p i) (base p i) := (M.trans (up a)).trans M.symm
  have hstack : e.path i = low.trans (M.trans ((up a).trans H)) := by
    show Config.stackPath (straightConfig p) c i = _
    ext1; funext t
    rw [Config.stackPath_apply, Path.trans_apply, hci]
    split_ifs
    · rfl
    · simp only [basePath, M, H, up, Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply]
      split_ifs <;> rfl
  obtain ⟨hlowf, hrest⟩ := Path.mem_of_trans (hstack ▸ hef)
  obtain ⟨hMf, hrest⟩ := Path.mem_of_trans hrest
  obtain ⟨haf, hHf⟩ := Path.mem_of_trans hrest
  have hO'P : ∀ j t, (O'.path j t).1 ≠ centres p i := fun j t => by
    show (Config.stackPath _ _ j t).1 ≠ centres p i
    rw [Config.stackPath_apply]
    split_ifs
    · exact fun e => Fin.succAbove_ne i j (centres_injective p e)
    · exact hOP j _
  have hcol : column p i ⊆ O'.free := fun x hx =>
    ⟨Star.column_subset i hx, fun j t e => hO'P j t (e ▸ hx.1)⟩
  have hup : ∀ x : ℂ × ℝ, x ∈ innerCylinder → Config.upper x ∈ innerCylinder := fun x hx => by
    refine ⟨hx.1, ?_⟩
    simp only [Config.upper, ContinuousMap.coe_mk]
    constructor <;> linarith [hx.2.1, hx.2.2]
  have hMc : ∀ t, M t ∈ column p i ∧ M t ∈ innerCylinder := fun t => by
    show Config.upper (Path.segment ((centres p i, 0) : ℂ × ℝ) (base p i) t) ∈ column p i ∧
      Config.upper (Path.segment ((centres p i, 0) : ℂ × ℝ) (base p i) t) ∈ innerCylinder
    obtain ⟨h1, h2, h3⟩ : (Path.segment ((centres p i, 0) : ℂ × ℝ) (base p i) t).1 = centres p i ∧
        (Path.segment ((centres p i, 0) : ℂ × ℝ) (base p i) t).2 ∈ Icc (0 : ℝ) (1 / 2) :=
      vertical_mem (by norm_num) t
    refine ⟨⟨h1, ?_⟩, h1.symm ▸ centres_mem_ball p i, ?_⟩ <;>
      simp only [Config.upper, ContinuousMap.coe_mk] <;> constructor <;> linarith
  have hb : ∀ t, b t ∈ innerCylinder ∩ O'.free := Path.trans_mem
    (Path.trans_mem (fun t => ⟨(hMc t).2, hMf t⟩) fun t => ⟨hup _ (ha t).1, haf t⟩)
    (Path.symm_mem fun t => ⟨(hMc t).2, hMf t⟩)
  refine ⟨b, hb, fun h' => ?_⟩
  have e1 : ConfigClass.mk c = loopInsert O a h :=
    Config.mk_eq_insertClass c (fun t => by rw [hci]) (fun j t => by rw [hcj]; rfl) h
  have e2 : ConfigClass.mk e = loopInsert O a h := by
    rw [he, ← ConfigClass.mk_mul_mk, ← ConfigClass.one_def, one_mul, e1]
  rw [← e2, Config.mk_eq_insertClass e (D := O') (fun t => rfl) hej hef]
  refine Config.insertClass_congr ?_
  show (s₀.trans (b.trans s₁)).HomotopicIn O'.free (e.path i)
  rw [hstack]
  obtain ⟨m0, mb, m1⟩ := mem_column (p := p) i
  have hs₀ : s₀.HomotopicIn O'.free low := Path.HomotopicIn.of_convex (convex_column i) hcol
    (Path.segment_mem_of_convex (convex_column i) m0 mb) fun t => by
      show Config.lower ((straightConfig p).path i t) ∈ column p i
      simp [straightConfig, Config.straight, Config.lower, column]
      constructor <;> linarith [t.2.1, t.2.2]
  have hMs : (M.symm.trans s₁).HomotopicIn O'.free H := Path.HomotopicIn.of_convex
    (convex_column i) hcol (Path.trans_mem (Path.symm_mem fun t => (hMc t).1)
      (Path.segment_mem_of_convex (convex_column i) mb m1)) fun t => by
      show Config.upper (Path.segment (base p i) ((centres p i, 1) : ℂ × ℝ) t) ∈ column p i
      obtain ⟨h1, h2, h3⟩ : (Path.segment (base p i) ((centres p i, 1) : ℂ × ℝ) t).1 = centres p i ∧
          (Path.segment (base p i) ((centres p i, 1) : ℂ × ℝ) t).2 ∈ Icc (1 / 2 : ℝ) 1 :=
        vertical_mem (by norm_num) t
      refine ⟨h1, ?_⟩
      simp only [Config.upper, ContinuousMap.coe_mk]
      constructor <;> linarith
  obtain ⟨hM', hs₁f⟩ := Path.mem_of_trans hMs.mem_left
  exact hs₀.hcomp (((Path.HomotopicIn.assoc (Path.trans_mem hMf haf) hM' hs₁f).trans
    ((Path.HomotopicIn.assoc hMf haf hMs.mem_left).trans
      ((Path.HomotopicIn.refl hMf).hcomp ((Path.HomotopicIn.refl haf).hcomp hMs)))))

/-- A partial conjugation keeps the closure. -/
theorem linkHomotopic_closure_partialConj {α : C(I, ℂ)} (hα : IsEscapeArc p i α)
    {k y : ConfigClass p} (hk : restrictHom i.succAboveEmb k = 1)
    (hy : restrictHom i.succAboveEmb y = 1) (τ : ConfigClass (i.succAboveEmb.trans p))
    {c d : Config (centres p)} (hc : ConfigClass.mk c = k * insertHom hα τ)
    (hd : ConfigClass.mk d = y * k * y⁻¹ * insertHom hα τ) :
    Knot.LinkHomotopic c.closure d.closure := by
  obtain ⟨S⟩ := exists_star p
  obtain ⟨w, g, hw, hwr, hg, hC⟩ := S.exists_rayConj hα
  obtain ⟨c₁, hc₁⟩ := (g * ConfigClass.mk c * g⁻¹).exists_mk_eq
  obtain ⟨d₁, hd₁⟩ := (g * ConfigClass.mk d * g⁻¹).exists_mk_eq
  refine ((linkHomotopic_closure_conj rfl hc₁).trans ?_).trans
    (linkHomotopic_closure_conj rfl hd₁).symm
  obtain ⟨a, ha, hca⟩ := Star.exists_baseConfig S c₁
  set O : Config (centres (i.succAboveEmb.trans p)) :=
    (Star.baseConfig a ha).restrict i.succAbove Fin.succAbove_right_injective with hOdef
  have hO : ∀ j t, ‖(O.path j t).1‖ < 1 ∧ (O.path j t).1 ∉ segment ℝ (centres p i) w :=
    fun j t => (ha.basePath_notMem_ray (Fin.succAbove_ne i j) (fun t => mem_range_self t) t
      ).imp_right fun h e => h (hwr e)
  have hOP : ∀ j t, (O.path j t).1 ≠ centres p i := fun j t e =>
    (hO j t).2 (e.symm ▸ left_mem_segment ℝ _ _)
  set O' := (straightConfig (i.succAboveEmb.trans p)).stack O with hO'def
  have hO' : ∀ j t, ‖(O'.path j t).1‖ < 1 ∧ (O'.path j t).1 ∉ segment ℝ (centres p i) w :=
    fun j t => by
    show ‖(Config.stackPath _ _ j t).1‖ < 1 ∧ (Config.stackPath _ _ j t).1 ∉ _
    rw [Config.stackPath_apply]
    split_ifs
    · have h := hO j 0
      rwa [Path.source] at h
    · exact hO j _
  have hai : ∀ t, a i t ∈ innerCylinder ∩ O.free := fun t => by
    refine ⟨ha.subset i (mem_range_self t), innerCylinder_subset (ha.subset i (mem_range_self t)),
      fun j s e => ?_⟩
    rcases Star.basePath_mem (A := range (a (i.succAbove j))) (fun u => mem_range_self u) s with
      hy | hy
    · exact (ha.disjoint _ i (Fin.succAbove_ne i j)).ne_of_mem hy (mem_range_self t) e
    · exact ha.notMem_ray i _ (Fin.succAbove_ne i j).symm _ (mem_range_self t)
        (e ▸ (mem_singleton_iff.1 hy.1).symm ▸ S.centre_mem_ray _)
  have hrf : ∀ t, Path.refl (base p i) t ∈ O.free := fun _ => by simpa using (hai 0).2
  have h0 := basePath_mem_free hOP hrf
  have hX : ConfigClass.mk c₁ = loopInsert O (a i) (basePath_mem_free hOP fun t => (hai t).2) :=
    (ConfigClass.mk_eq_mk_iff.2 hca).trans
      (Config.mk_eq_insertClass _ (fun t => rfl) (fun j t => rfl) _)
  -- the class of the others
  have hτ : ConfigClass.mk O = τ := by
    have h := congrArg (restrictHom i.succAboveEmb) (hX.symm.trans hc₁)
    rw [loopInsert, restrictHom_insertClass, map_mul, map_mul, hg, hc, map_mul, hk,
      restrictHom_insertHom]
      at h
    simpa [hg] using h
  have hC₁ := hC O hO h0
  rw [hτ] at hC₁
  have hy' : restrictHom i.succAboveEmb (g * y * g⁻¹) = 1 := by simp [hg, hy]
  obtain ⟨μ, hμ, hμ1, hyμ⟩ := exists_eq_loopConfigClass hy'
  obtain ⟨η, hη, hηc⟩ := exists_lowLoop hμ hμ1 hOP h0
  obtain ⟨b, hb, hbc⟩ := exists_highLoop hOP hai (basePath_mem_free hOP fun t => (hai t).2)
  have hO'P : ∀ j t, (O'.path j t).1 ≠ centres p i := fun j t e =>
    (hO' j t).2 (e.symm ▸ left_mem_segment ℝ _ _)
  have m : ∀ {x : Path (base p i) (base p i)}, (∀ t, x t ∈ innerCylinder ∩ O'.free) →
      ∀ t, basePath i x t ∈ O'.free := fun hx => basePath_mem_free hO'P fun t => (hx t).2
  have hrf' : ∀ t, Path.refl (base p i) t ∈ O'.free := fun _ => by simpa using (hb 0).2
  have h0' := basePath_mem_free hO'P hrf'
  -- the constant loop beside either configuration
  have hτ' : ConfigClass.mk O' = τ := by
    rw [hO'def, ← ConfigClass.mk_mul_mk, ← ConfigClass.one_def, one_mul, hτ]
  have hC₁' : loopInsert O' (Path.refl (base p i)) h0' =
      loopInsert O (Path.refl (base p i)) h0 := by
    rw [hC O' hO' h0', hτ', hC₁]
  have hη' := Path.symm_mem hη
  have hηinv : loopInsert O' η (m hη) * (loopInsert O' (Path.refl _) h0')⁻¹ *
      loopInsert O' η.symm (m hη') = loopInsert O' (Path.refl _) h0' := by
    rw [← loopInsert_trans hw hO' hη hη' (m (Path.trans_mem hη hη'))]
    exact loopInsert_congr hO'P (Path.HomotopicIn.trans_symm fun t => (hη t).2)
  refine linkHomotopic_closure_loopInsert_conj hw hO' hη hb
    (h := m hb) (h' := m (Path.trans_mem (Path.trans_mem hη hb) hη')) (hX.trans (hbc _).symm) ?_
  rw [loopInsert_trans hw hO' (Path.trans_mem hη hb) hη' _ (m (Path.trans_mem hη hb)) (m hη') h0',
    loopInsert_trans hw hO' hη hb _ (m hη) (m hb) h0']
  rw [← eq_inv_mul_iff_mul_eq] at hηinv
  rw [hηinv, hbc, hηc, hC₁', hC₁, ← hX, hc₁, hc, hd₁, hd, ← hyμ]
  group

/-- **Moves keep the closure up to link homotopy.** -/
theorem linkHomotopic_closure_of_isMove {α : Fin (n + 1) → C(I, ℂ)}
    (hα : ∀ j, IsEscapeArc p j (α j)) {γ γ' : DiscStringLink p}
    (h : HomotopyClass.IsMove α (.mk γ) (.mk γ')) :
    Knot.LinkHomotopic γ.closure γ'.closure := by
  rw [← Config.closure_ofDisc, ← Config.closure_ofDisc]
  rcases h with ⟨-, ⟨g, hg⟩ | ⟨i, -, k, u, y, hk, hy, hu, hx, hx'⟩⟩
  · refine linkHomotopic_closure_conj (g := classEquiv p g) rfl ?_
    rw [← classEquiv_mk γ', hg, map_mul, map_mul, classEquiv_mk]
    exact congrArg _ (map_units_inv (classEquiv p) g)
  · have hr : ∀ a, HomotopyClass.sublinkHom i.succAboveEmb a = 1 →
        restrictHom i.succAboveEmb (classEquiv p a) = 1 := fun a ha => by
      rw [restrictHom_classEquiv, ha, map_one]
    refine linkHomotopic_closure_partialConj (hα i) (hr k hk) (hr y hy)
      (classEquiv _ (HomotopyClass.sublinkHom i.succAboveEmb (HomotopyClass.mk γ)))
      (c := Config.ofDisc γ) (d := Config.ofDisc γ') ?_ ?_ <;>
      rw [← classEquiv_mk, insertHom_classEquiv (hα i) hu]
    · rw [hx, map_mul]
    · rw [hx', map_mul, map_mul, map_mul]
      exact congrArg (fun z => _ * _ * z * _) (map_units_inv (classEquiv p) y)

end LinkHomotopy

end
