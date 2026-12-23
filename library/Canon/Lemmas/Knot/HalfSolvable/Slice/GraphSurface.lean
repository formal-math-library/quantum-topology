/-
Disjoint framed push-ins of surfaces of the 3-sphere into the 4-ball.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.BentPush
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Tactic.Rify

/-!
# Push-ins at increasing depths

Let `S i` be collared surfaces in a space `X`, with product neighbourhoods, such that the boundary
circles are pairwise disjoint and `S i` misses the circle of `S j` for `i < j`.  Pushed into a
collar `X × [0, 1)` along bent lines, the `i`-th one at a depth that increases with `i`, they get
pairwise disjoint framed embeddings that meet depth zero only in the boundary circles.

## Main results

* `Knot.BentPush.exists_disjoint_pushes`: in a collar.
* `Knot.BentPush.exists_disjoint_pushes_ball`: in the 4-ball.
-/

open Set Topology Filter Metric

noncomputable section

namespace Knot.BentPush

/-- The homeomorphism `u ↦ u / (1 + |u|)` of the line with the interval. -/
def squash : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph

theorem abs_squash_lt (u : ℝ) : |(squash u : ℝ)| < 1 := abs_lt.2 (squash u).2

theorem coe_squash (u : ℝ) : (squash u : ℝ) = u / (1 + |u|) := by
  simp [squash, orderIsoIooNegOneOne, StrictMono.orderIsoOfRightInverse]
  rfl

/-- The squashed line, scaled by `e`. -/
def shrink (e u : ℝ) : ℝ := e * squash u

theorem abs_shrink_lt {e : ℝ} (he : 0 < e) (u : ℝ) : |shrink e u| < e := by
  rw [shrink, abs_mul, abs_of_pos he]
  exact mul_lt_of_lt_one_right he (abs_squash_lt u)

theorem isOpenEmbedding_shrink {e : ℝ} (he : 0 < e) : IsOpenEmbedding (shrink e) :=
  (Homeomorph.mulLeft₀ e he.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp squash.isOpenEmbedding)

theorem shrink_mem {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (u : ℝ) : shrink e u ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.1 ((abs_shrink_lt he u).trans_le he1)

/-- The line embedded in itself so that `squash ∘ widen` is `shrink`. -/
def widen (e : ℝ) (u : ℝ) : ℝ :=
  if h : shrink e u ∈ Ioo (-1 : ℝ) 1 then squash.symm ⟨shrink e u, h⟩ else 0

theorem squash_widen {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (u : ℝ) :
    (squash (widen e u) : ℝ) = shrink e u := by
  rw [widen, dif_pos (shrink_mem he he1 u), Homeomorph.apply_symm_apply]

theorem isOpenEmbedding_widen {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    IsOpenEmbedding (widen e) := by
  have h : widen e = squash.symm ∘ fun u => ⟨shrink e u, shrink_mem he he1 u⟩ :=
    funext fun u => dif_pos _
  rw [h]
  refine squash.symm.isOpenEmbedding.comp ?_
  exact .of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal (isOpenEmbedding_shrink he)

theorem abs_widen_lt {e : ℝ} (he : 0 < e) (he1 : e ≤ 1 / 2) (u : ℝ) : |widen e u| < 2 * e := by
  have h := squash_widen he (by linarith) u
  have h2 := abs_shrink_lt he u
  rw [coe_squash] at h
  rw [← h, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |widen e u|),
    div_lt_iff₀ (by positivity)] at h2
  nlinarith [abs_nonneg (widen e u)]

variable {g : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] {S' : Fin g → Type*}
  [∀ i, TopologicalSpace (S' i)] [∀ i, T2Space (S' i)] (C : ∀ i, Collared (S' i))
  (Ψ : ∀ i, C(S' i × ℝ, X))

/-- A point near the boundary circle of a collared surface in its product neighbourhood. -/
def nearPoint (i : Fin g) (z : Circle) (q : Ioo (-1 : ℝ) 1 × ℝ) : X :=
  Ψ i ((C i).collar (z, q.1), q.2)

/-- The centre of the interval. -/
def mid : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

omit [∀ i, T2Space (S' i)] in
/-- For all small parameters the neighbourhoods of the circles are disjoint from one another and
from the earlier surfaces. -/
theorem exists_separation
    (hdisj : ∀ i j, i ≠ j → ∀ z z', nearPoint C Ψ i z (mid, 0) ≠ nearPoint C Ψ j z' (mid, 0))
    (havoid : ∀ i j, i < j → ∀ z, ∀ p ∈ (C i).surface, nearPoint C Ψ j z (mid, 0) ≠ Ψ i (p, 0)) :
    ∃ δ > 0, ∀ (y y' : Ioo (-1 : ℝ) 1) (x x' : ℝ),
      |(y : ℝ)| < δ → |x| < δ → |(y' : ℝ)| < δ → |x'| < δ →
      (∀ i j, i ≠ j → ∀ z z', nearPoint C Ψ i z (y, x) ≠ nearPoint C Ψ j z' (y', x')) ∧
        ∀ i j, i < j → ∀ z, ∀ p ∈ (C i).surface, nearPoint C Ψ j z (y, x) ≠ Ψ i (p, x') := by
  have hc : ∀ i, Continuous fun w : Circle × (Ioo (-1 : ℝ) 1 × ℝ) => nearPoint C Ψ i w.1 w.2 :=
    fun i => (Ψ i).continuous.comp (by
      have := (C i).collar.continuous
      fun_prop)
  have h : ∀ᶠ q : (Ioo (-1 : ℝ) 1 × ℝ) × (Ioo (-1 : ℝ) 1 × ℝ) in 𝓝 ((mid, 0), (mid, 0)),
      (∀ i j, i ≠ j → ∀ w : Circle × Circle,
        nearPoint C Ψ i w.1 q.1 ≠ nearPoint C Ψ j w.2 q.2) ∧
      ∀ i j, i < j → ∀ w ∈ (univ : Set Circle) ×ˢ (C i).surface,
        nearPoint C Ψ j w.1 q.1 ≠ Ψ i (w.2, q.2.2) := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    · by_cases hij : i = j
      · exact Eventually.of_forall fun q h => absurd hij h
      · refine Eventually.mono (p := fun q : (Ioo (-1 : ℝ) 1 × ℝ) × (Ioo (-1 : ℝ) 1 × ℝ) =>
          ∀ w ∈ (univ : Set (Circle × Circle)),
            nearPoint C Ψ i w.1 q.1 ≠ nearPoint C Ψ j w.2 q.2) ?_
          fun q hq _ => fun w => hq w (mem_univ w)
        refine isCompact_univ.eventually_forall_of_forall_eventually fun w _ => ?_
        refine (isOpen_ne_fun ?_ ?_).mem_nhds (hdisj i j hij w.1 w.2)
        · exact (hc i).comp (by fun_prop :
            Continuous fun z : ((Ioo (-1 : ℝ) 1 × ℝ) × (Ioo (-1 : ℝ) 1 × ℝ)) × (Circle × Circle) =>
              (z.2.1, z.1.1))
        · exact (hc j).comp (by fun_prop :
            Continuous fun z : ((Ioo (-1 : ℝ) 1 × ℝ) × (Ioo (-1 : ℝ) 1 × ℝ)) × (Circle × Circle) =>
              (z.2.2, z.1.2))
    · by_cases hij : i < j
      · refine Eventually.mono ?_ fun q hq _ => hq
        refine (isCompact_univ.prod (C i).isCompact_surface).eventually_forall_of_forall_eventually
          fun w hw => ?_
        refine (isOpen_ne_fun ?_ ?_).mem_nhds (havoid i j hij w.1 w.2 hw.2)
        · exact (hc j).comp (by fun_prop :
            Continuous fun z : ((Ioo (-1 : ℝ) 1 × ℝ) × (Ioo (-1 : ℝ) 1 × ℝ)) × (Circle × S' i) =>
              (z.2.1, z.1.1))
        · exact (Ψ i).continuous.comp (by fun_prop)
      · exact Eventually.of_forall fun q h => absurd h hij
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨δ, hδ, fun y y' x x' hy hx hy' hx' => ?_⟩
  have hd : dist ((y, x), (y', x')) (((mid, 0), (mid, 0)) :
      (Ioo (-1 : ℝ) 1 × ℝ) × (Ioo (-1 : ℝ) 1 × ℝ)) < δ := by
    simp only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, mid, sub_zero, max_lt_iff]
    exact ⟨⟨hy, hx⟩, hy', hx'⟩
  obtain ⟨h1, h2⟩ := hball hd
  exact ⟨fun i j hij z z' => h1 i j hij (z, z'),
    fun i j hij z p hp => h2 i j hij (z, p) ⟨mem_univ z, hp⟩⟩

variable {Y : Type*} [TopologicalSpace Y]

/-- **Disjoint push-ins.**  For some small `e` there are pairwise disjoint open embeddings of
`S i × ℝ²` into a space with an open collar `Φ` of `X`, meeting depth zero exactly over the
boundary circles, where `(collar (z, 0), (u, w))` goes to the point of the collar height
`e ρ w` and the product coordinate whose `ρ` is `e ρ u`, `ρ` the squashing `u / (1 + |u|)`. -/
theorem exists_disjoint_pushes (hΨ : ∀ i, IsOpenEmbedding (Ψ i))
    (Φ : C(X × Ico (0 : ℝ) 1, Y)) (hΦ : IsOpenEmbedding Φ)
    (hdisj : ∀ i j, i ≠ j → ∀ z z', nearPoint C Ψ i z (mid, 0) ≠ nearPoint C Ψ j z' (mid, 0))
    (havoid : ∀ i j, i < j → ∀ z, ∀ p ∈ (C i).surface, nearPoint C Ψ j z (mid, 0) ≠ Ψ i (p, 0))
    (e₀ : ℝ) (he₀ : 0 < e₀) :
    ∃ e : ℝ, 0 < e ∧ e ≤ e₀ ∧ e ≤ 1 / 2 ∧
      ∃ Γ : ∀ i, C((C i).surface × (ℝ × ℝ), Y),
        (∀ i, IsOpenEmbedding (Γ i)) ∧
        (∀ i q, Γ i q ∈ Φ '' {r | (r.2 : ℝ) = 0} ↔
          (q.1 : S' i) ∈ (C i).collar '' {r | (r.2 : ℝ) = 0}) ∧
        (∀ i q z, (q.1 : S' i) = (C i).collar (z, mid) →
          ∀ (w : Ioo (-1 : ℝ) 1) (x : ℝ), (w : ℝ) = e * squash q.2.2 →
            (squash x : ℝ) = e * squash q.2.1 →
            Γ i q = Φ (nearPoint C Ψ i z (w, x), ⟨0, le_rfl, one_pos⟩)) ∧
        ∀ i j, i ≠ j → Disjoint (range (Γ i)) (range (Γ j)) := by
  obtain ⟨δ, hδ, hsep⟩ := exists_separation C Ψ hdisj havoid
  set d := min δ (1 / 4) / (4 * (g + 1)) with hd_def
  have hmin : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  have hd : 0 < d := div_pos hmin (by positivity)
  have hdle : ∀ i : Fin g, ((i : ℕ) + 1 : ℝ) * d ≤ min δ (1 / 4) / 4 := by
    intro i
    have hi : ((i : ℕ) + 1 : ℝ) ≤ g := by exact_mod_cast i.2
    rw [hd_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hd1 : d ≤ min δ (1 / 4) / 4 := by
    refine div_le_div_of_nonneg_left hmin.le (by norm_num) ?_
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    linarith
  set e := min (d / 4) e₀ with he_def
  have he : 0 < e := lt_min (by linarith) he₀
  have hed : e ≤ d / 4 := min_le_left _ _
  have hmδ := min_le_left δ (1 / 4)
  have hm4 := min_le_right δ (1 / 4)
  have he2 : e ≤ 1 / 2 := by linarith
  let ε : Fin g → ℝ := fun i => ((i : ℕ) + 1 : ℝ) * d
  have hdε : ∀ i, d ≤ ε i := fun i => le_mul_of_one_le_left hd.le (by simp)
  have hεpos : ∀ i, 0 < ε i := fun i => hd.trans_le (hdε i)
  have hε4 : ∀ i, ε i ≤ 1 / 4 := fun i => by linarith [hdle i]
  choose K hK hKzero hKbdry hKdepth hKcases using fun i =>
    (C i).exists_push (hεpos i) (hε4 i)
  have hv : ∀ i u, shrink e u ∈ Ioo (-(ε i / 2)) (ε i / 2) := fun i u =>
    abs_lt.1 ((abs_shrink_lt he u).trans_le (by linarith [hdε i]))
  have hVopen : ∀ i, IsOpenEmbedding fun u => (⟨shrink e u, hv i u⟩ : Ioo (-(ε i / 2)) (ε i / 2)) :=
    fun i => .of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal (isOpenEmbedding_shrink he)
  let swap : ∀ i, (C i).surface × (ℝ × ℝ) ≃ₜ ((C i).surface × ℝ) × ℝ := fun i =>
    ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm ℝ ℝ)).trans
      (Homeomorph.prodAssoc _ _ _).symm
  let F : ∀ i, (C i).surface × (ℝ × ℝ) → Y := fun i q =>
    Φ (Ψ i ((K i (q.1, ⟨shrink e q.2.2, hv i q.2.2⟩)).1, widen e q.2.1),
      (K i (q.1, ⟨shrink e q.2.2, hv i q.2.2⟩)).2)
  have hF : ∀ i, IsOpenEmbedding (F i) := by
    intro i
    have h1 : IsOpenEmbedding fun q : ((C i).surface × ℝ) × ℝ =>
        (K i (q.1.1, ⟨shrink e q.1.2, hv i q.1.2⟩), widen e q.2) :=
      ((hK i).comp (IsOpenEmbedding.id.prodMap (hVopen i))).prodMap
        (isOpenEmbedding_widen he (by linarith))
    have h2 : IsOpenEmbedding fun r : (S' i × Ico (0 : ℝ) 1) × ℝ =>
        Φ (Ψ i (r.1.1, r.2), r.1.2) := by
      let sw : (S' i × Ico (0 : ℝ) 1) × ℝ ≃ₜ (S' i × ℝ) × Ico (0 : ℝ) 1 :=
        { toFun := fun r => ((r.1.1, r.2), r.1.2)
          invFun := fun r => ((r.1.1, r.2), r.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact hΦ.comp (((hΨ i).prodMap IsOpenEmbedding.id).comp sw.isOpenEmbedding)
    exact (h2.comp h1).comp (swap i).isOpenEmbedding
  have hdepth0 : ∀ i q, F i q ∈ Φ '' {r | (r.2 : ℝ) = 0} ↔
      (q.1 : S' i) ∈ (C i).collar '' {r | (r.2 : ℝ) = 0} := by
    intro i q
    rw [← hKzero i (q.1, ⟨shrink e q.2.2, hv i q.2.2⟩)]
    constructor
    · rintro ⟨r, hr, h⟩
      rw [hΦ.injective h] at hr
      exact hr
    · intro h
      exact ⟨_, h, rfl⟩
  refine ⟨e, he, min_le_right _ _, he2, fun i => ⟨F i, (hF i).continuous⟩, hF, hdepth0, ?_, ?_⟩
  · intro i q z hq w x hw hx
    have h1 : (K i (q.1, ⟨shrink e q.2.2, hv i q.2.2⟩)).1 = (C i).collar (z, w) :=
      hKbdry i _ z mid hq rfl w hw
    have h2 : widen e q.2.1 = x := squash.injective (Subtype.ext
      ((squash_widen he (by linarith) _).trans hx.symm))
    have h3 : (K i (q.1, ⟨shrink e q.2.2, hv i q.2.2⟩)).2 = ⟨0, le_rfl, one_pos⟩ :=
      Subtype.ext ((hKzero i _).2 ⟨_, rfl, hq.symm⟩)
    change Φ _ = Φ _
    rw [h1, h2, h3]
    rfl
  · have key : ∀ i j, i < j → ∀ a b, F i a ≠ F j b := by
      intro i j hij a b hab
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hΦ.injective hab)
      dsimp only at h1 h2
      set va : Ioo (-(ε i / 2)) (ε i / 2) := ⟨shrink e a.2.2, hv i a.2.2⟩
      set vb : Ioo (-(ε j / 2)) (ε j / 2) := ⟨shrink e b.2.2, hv j b.2.2⟩
      have hxa : |widen e a.2.1| < δ :=
        (abs_widen_lt he he2 _).trans_le (by linarith)
      have hxb : |widen e b.2.1| < δ :=
        (abs_widen_lt he he2 _).trans_le (by linarith)
      have hsmall : ∀ (k : Fin g) (y : Ioo (-1 : ℝ) 1), |(y : ℝ)| ≤ 2 * ε k → |(y : ℝ)| < δ :=
        fun k y hy => hy.trans_lt (by linarith [hdle k])
      rcases hKcases j (b.1, vb) with ⟨z, y, hy, hyb⟩ | ⟨hb, hdb⟩
      · rw [hy] at h1
        rcases hKcases i (a.1, va) with ⟨z', y', hy', hya⟩ | ⟨ha, -⟩
        · rw [hy'] at h1
          exact (hsep y' y _ _ (hsmall i y' hya) hxa (hsmall j y hyb) hxb).1 i j hij.ne z' z h1
        · rw [ha] at h1
          exact (hsep y mid _ _ (hsmall j y hyb) hxb (by simpa [mid] using hδ) hxa).2 i j hij z
            a.1 a.1.2 h1.symm
      · have hda := hKdepth i (a.1, va)
        rw [h2, hdb] at hda
        simp only [va, vb] at hda
        have h3 := abs_lt.1 (abs_shrink_lt he a.2.2)
        have h4 := abs_lt.1 (abs_shrink_lt he b.2.2)
        have h5 : ((i : ℕ) + 1 + 1 : ℝ) * d ≤ ε j :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hij) hd.le
        have h6 : ε j = ε i + (ε j - ε i) := by ring
        have h7 : ε i + d ≤ ε j := by simp only [ε] at h5 ⊢; linarith
        linarith
    intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨a, rfl⟩ ⟨b, hb⟩
    rcases hij.lt_or_gt with h | h
    · exact key i j h a b hb.symm
    · exact key j i h b a hb

/-- The radial collar of the unit sphere in the closed unit ball. -/
def ballCollar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(sphere (0 : E) 1 × Ico (0 : ℝ) 1, closedBall (0 : E) 1) :=
  ⟨fun r => ⟨(1 - (r.2 : ℝ)) • (r.1 : E), by
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 r.1.2, mul_one,
      Real.norm_of_nonneg (by linarith [r.2.2.2])]
    linarith [r.2.2.1]⟩, by fun_prop⟩

theorem norm_ballCollar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : sphere (0 : E) 1 × Ico (0 : ℝ) 1) : ‖(ballCollar E r : E)‖ = 1 - r.2 := by
  change ‖(1 - (r.2 : ℝ)) • (r.1 : E)‖ = _
  rw [norm_smul, mem_sphere_zero_iff_norm.1 r.1.2, mul_one,
    Real.norm_of_nonneg (by linarith [r.2.2.2])]

/-- **The radial collar is an open embedding**, onto the punctured ball. -/
theorem isOpenEmbedding_ballCollar (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsOpenEmbedding (ballCollar E) := by
  let U : Set (closedBall (0 : E) 1) := {x | ‖(x : E)‖ ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (by fun_prop) continuous_const
  let h : sphere (0 : E) 1 × Ico (0 : ℝ) 1 ≃ₜ U :=
    { toFun := fun r => ⟨ballCollar E r, by
        change ‖(ballCollar E r : E)‖ ≠ 0
        rw [norm_ballCollar]
        exact (sub_pos.2 r.2.2.2).ne'⟩
      invFun := fun x => (⟨‖(x : E)‖⁻¹ • (x : E), mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ x.2])⟩,
        ⟨1 - ‖(x : E)‖, sub_nonneg.2 (mem_closedBall_zero_iff.1 x.1.2),
          sub_lt_self 1 (lt_of_le_of_ne (norm_nonneg _) x.2.symm)⟩)
      left_inv := fun r => by
        have hn : ‖(ballCollar E r : E)‖ = 1 - r.2 := norm_ballCollar r
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change ‖(ballCollar E r : E)‖⁻¹ • ((1 - (r.2 : ℝ)) • (r.1 : E)) = _
          rw [hn, smul_smul, inv_mul_cancel₀ (sub_pos.2 r.2.2.2).ne', one_smul]
        · change 1 - ‖(ballCollar E r : E)‖ = _
          rw [hn, sub_sub_cancel]
      right_inv := fun x => by
        refine Subtype.ext (Subtype.ext ?_)
        change (1 - (1 - ‖(x : E)‖)) • (‖(x : E)‖⁻¹ • (x : E)) = _
        rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ x.2, one_smul]
      continuous_toFun := (ballCollar E).continuous.subtype_mk fun r => show ‖(ballCollar E r : E)‖ ≠ 0 by
        rw [norm_ballCollar]
        exact (sub_pos.2 r.2.2.2).ne'
      continuous_invFun := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
        exact Continuous.smul (Continuous.inv₀ (by fun_prop) fun x => x.2) (by fun_prop) }
  exact hU.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding

/-- **Disjoint push-ins into the ball.**  As `exists_disjoint_pushes`, for surfaces of the unit
sphere: the points of the sphere among the images are those of the boundary circles. -/
theorem exists_disjoint_pushes_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℕ} {S' : Fin g → Type*} [∀ i, TopologicalSpace (S' i)] [∀ i, T2Space (S' i)]
    (C : ∀ i, Collared (S' i)) (Ψ : ∀ i, C(S' i × ℝ, sphere (0 : E) 1))
    (hΨ : ∀ i, IsOpenEmbedding (Ψ i))
    (hdisj : ∀ i j, i ≠ j → ∀ z z', nearPoint C Ψ i z (mid, 0) ≠ nearPoint C Ψ j z' (mid, 0))
    (havoid : ∀ i j, i < j → ∀ z, ∀ p ∈ (C i).surface, nearPoint C Ψ j z (mid, 0) ≠ Ψ i (p, 0))
    (e₀ : ℝ) (he₀ : 0 < e₀) :
    ∃ e : ℝ, 0 < e ∧ e ≤ e₀ ∧ e ≤ 1 / 2 ∧
      ∃ Γ : ∀ i, C((C i).surface × (ℝ × ℝ), closedBall (0 : E) 1),
        (∀ i, IsOpenEmbedding (Γ i)) ∧
        (∀ i q, ‖(Γ i q : E)‖ = 1 ↔
          (q.1 : S' i) ∈ (C i).collar '' {r | (r.2 : ℝ) = 0}) ∧
        (∀ i q z, (q.1 : S' i) = (C i).collar (z, mid) →
          ∀ (w : Ioo (-1 : ℝ) 1) (x : ℝ), (w : ℝ) = e * squash q.2.2 →
            (squash x : ℝ) = e * squash q.2.1 →
            (Γ i q : E) = nearPoint C Ψ i z (w, x)) ∧
        ∀ i j, i ≠ j → Disjoint (range (Γ i)) (range (Γ j)) := by
  obtain ⟨e, he, he0, he2, Γ, h1, h2, h3, h4⟩ := exists_disjoint_pushes C Ψ hΨ (ballCollar E)
    (isOpenEmbedding_ballCollar E) hdisj havoid e₀ he₀
  refine ⟨e, he, he0, he2, Γ, h1, fun i q => ?_, fun i q z hq w x hw hx => ?_, h4⟩
  · rw [← h2 i q]
    constructor
    · intro hn
      have hne : (Γ i q : E) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
      refine ⟨(⟨(Γ i q : E), mem_sphere_zero_iff_norm.2 hn⟩, ⟨0, le_rfl, one_pos⟩), rfl,
        Subtype.ext ?_⟩
      change (1 - (0 : ℝ)) • (Γ i q : E) = _
      rw [sub_zero, one_smul]
    · rintro ⟨r, hr, h⟩
      rw [← h, norm_ballCollar, show (r.2 : ℝ) = 0 from hr, sub_zero]
  · rw [h3 i q z hq w x hw hx]
    change (1 - (0 : ℝ)) • _ = _
    rw [sub_zero, one_smul]

end Knot.BentPush
