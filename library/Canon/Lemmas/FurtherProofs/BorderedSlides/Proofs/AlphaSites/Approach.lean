/-
Fingers that open the way between two lower circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.FullStages
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.RoomFingers

/-!
# Opening the way between two lower circles

An open connected set between two lower circles is cut by the free circles.  The rooms that they
leave form a chain from one lower circle to the other, and a finger across the second one removes
its last link.  So after finitely many fingers one room reaches both.

## Main definitions

* `FurtherProofs.BorderedSlides.Reaches`: the number of steps to a lower circle.

## Main results

* `FurtherProofs.BorderedSlides.IsFull.exists_reaches`: fingers open the way.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open Canon.Floer.Heegaard.Examples (E2)
open FurtherProofs.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedSlides

section Steps

variable {S : Type*} [TopologicalSpace S] {m k : ℕ}

/-- The alpha circle `j` is reached from the room of a point in `n` steps, at an uncrossed point. -/
inductive Reaches (H : CurveSystem S m k) (Z : Set S) (j : Fin m) : ℕ → S → Prop
  /-- The room reaches the circle. -/
  | zero {x z} (hx : x ∈ H.alpha j) (hxb : x ∉ H.betaUnion) (hxZ : x ∉ Z)
      (h : x ∈ closure (room H Z z)) : Reaches H Z j 0 z
  /-- A room next to it does in one step less. -/
  | succ {n y z} (h : RoomAdj H Z y z) (hz : Reaches H Z j n z) : Reaches H Z j (n + 1) y

variable {H : CurveSystem S m k} {Z : Set S} {j : Fin m}

/-- A chain of rooms has a length. -/
theorem Reaches.exists_of_reflTransGen {y z : S} (h : Relation.ReflTransGen (RoomAdj H Z) y z)
    (hz : Reaches H Z j 0 z) : ∃ n, Reaches H Z j n y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hz⟩
  | head h _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .succ h hn⟩

/-- Reaching a circle at once depends only on the room. -/
theorem Reaches.mono {y z : S} (h : Reaches H Z j 0 y)
    (hsub : room H Z y ⊆ room H Z z) : Reaches H Z j 0 z := by
  cases h with
  | zero hx hxb hxZ h => exact .zero hx hxb hxZ (closure_mono hsub h)

/-- **The last link** of a shortest chain: if it is removed and the other rooms are kept, the chain
gets shorter. -/
theorem Reaches.exists_last {n : ℕ} {z : S} (h : Reaches H Z j (n + 1) z)
    (hmin : ∀ l ≤ n, ¬ Reaches H Z j l z) :
    ∃ y y', RoomAdj H Z y y' ∧ ¬ Reaches H Z j 0 y ∧ Reaches H Z j 0 y' ∧
      ∀ H' : CurveSystem S m k, H'.alpha = H.alpha →
        (∀ q, ¬ Reaches H Z j 0 q → room H Z q ⊆ room H' Z q) →
        Reaches H' Z j 0 y → Reaches H' Z j n z := by
  induction n generalizing z with
  | zero =>
    cases h with
    | succ h hz => exact ⟨z, _, h, hmin 0 le_rfl, hz, fun H' _ _ h' => h'⟩
  | succ n ih =>
    cases h with
    | succ h hz =>
      rename_i z'
      have hmin' : ∀ l ≤ n, ¬ Reaches H Z j l z' := fun l hl hl' =>
        hmin (l + 1) (by omega) (.succ h hl')
      obtain ⟨y, y', hyy', hy, hy', key⟩ := ih hz hmin'
      refine ⟨y, y', hyy', hy, hy', fun H' ha hH' h0 => .succ ?_ (key H' ha hH' h0)⟩
      obtain ⟨x, hxZ, hxa, h1, h2⟩ := h
      refine ⟨x, hxZ, ?_, closure_mono (hH' _ (hmin 0 (by omega))) h1,
        closure_mono (hH' _ (hmin' 0 (by omega))) h2⟩
      rwa [alphaUnion, ha]

/-- **A finger of the last link** removes it: the rooms that do not reach the circle are kept, and
the one behind the line that is pushed reaches it now. -/
theorem Reaches.of_fingered [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Canon.ManifoldOrientation (𝓡 2) S} {c : H.FingerChart o} {H' : CurveSystem S m k}
    (hf : c.IsFingered H') (hcZ : Disjoint c.chart.source Z) {y y' : S}
    (hy : ¬ Reaches H Z j 0 y) (hy' : Reaches H Z j 0 y')
    (hneg : c.chart.symm !₂[0, -1] ∈ room H Z y)
    (hstrip : c.chart.symm !₂[0, 1 / 2] ∈ room H Z y') (hα : c.chart.symm !₂[0, 1] ∈ H.alpha j) :
    (∀ q, ¬ Reaches H Z j 0 q → room H Z q ⊆ room H' Z q) ∧ Reaches H' Z j 0 y := by
  have hZ1 : c.chart.symm !₂[0, 1] ∉ Z := Set.disjoint_left.1 hcZ (c.symm_mem_source _)
  have key : ∀ q, ¬ Reaches H Z j 0 q → room H Z q ⊆ room H' Z q := fun q hq =>
    room_subset_of_fingered hf fun p hp hps => by
      rw [← c.chart.left_inv hps] at hp
      obtain ⟨h0, h1⟩ := (c.mem_complement_iff' hps).1 (by simpa [c.chart.left_inv hps] using
        (room_subset hp).1)
      rcases lt_or_gt_of_ne h0 with h | h
      · exact h
      refine absurd ?_ hq
      rcases lt_or_gt_of_ne h1 with h' | h'
      · have := symm_mem_room hcZ (convex_Ioo (0 : ℝ) 1) (by simp) (by simp) ⟨h, h'⟩
          (w := !₂[0, 1 / 2]) (by norm_num) hp
        exact hy'.mono ((room_eq hstrip).symm.trans (room_eq this)).subset
      · refine .zero hα (fun hb => ?_) hZ1 (mem_closure_of_tendsto (b := 𝓝[>] (1 : ℝ))
          (f := fun r : ℝ => c.chart.symm !₂[0, r]) ?_ ?_)
        · simpa [c.apply_symm] using (c.beta_iff _ (c.symm_mem_source _)).1 hb
        · exact ((c.continuous_symm.comp (by fun_prop)).tendsto 1).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact symm_mem_room hcZ (convex_Ioi (1 : ℝ)) (by simp) (by simp) h' (by simpa using hr) hp
  refine ⟨key, .zero (hf.alpha_eq ▸ hα) (fun hb => ?_) hZ1
    (mem_closure_room_of_fingered hf hcZ (by norm_num) (key y hy hneg))⟩
  have h := (hf.beta_iff _ (c.symm_mem_source _)).1 hb
  rw [c.apply_symm] at h
  exact (one_lt_fingerProfile_iff.2 (show (0 : ℝ) ^ 2 < 1 by norm_num)).ne (by simpa using h)

end Steps

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H}

/-- **A finger in a room** of a full stage, between edges next to the room, off a closed set, with
its feet close to given ones. -/
theorem IsFull.exists_finger (h : IsFull γ w b₀ b)
    (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation) {E : Set (Capped C H)}
    (hE : IsClosed E) (hEo : Eᶜ ⊆ outer C H) {i j : Fin (curveCount C H)} {u u' : ℝ}
    {v v' : Bool} {z : Capped C H} (hu : u ∉ G.times false i) (hu' : u' ∉ G.times true j)
    (huE : G.core false i u ∉ E) (huE' : G.core true j u' ∉ E)
    (hv : ∀ᶠ s in 𝓝[>] 0, G.band false i (u, sgn v * s) ∈ room (stageSystem γ b w) E z)
    (hv' : ∀ᶠ s in 𝓝[>] 0, G.band true j (u', sgn v' * s) ∈ room (stageSystem γ b w) E z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (b' : Fin H.genus → Circle → Capped C H)
      (c : (stageSystem γ b w).FingerChart (cappedFrame C H).orientation) (u₁ u₂ : ℝ),
      IsFull γ w b₀ b' ∧ c.IsFingered (stageSystem γ b' w) ∧ |u₁ - u| < δ ∧ |u₂ - u'| < δ ∧
      Disjoint c.chart.source E ∧
      (∀ x : E2, x 1 ∈ Ioo 0 1 → c.chart.symm x ∈ room (stageSystem γ b w) E z) ∧
      (∀ x ∈ uIcc u u₁, x ∉ G.times false i) ∧ (∀ x ∈ uIcc u' u₂, x ∉ G.times true j) ∧
      c.chart.symm !₂[0, 0] = G.core false i u₁ ∧ c.chart.symm !₂[0, 1] = G.core true j u₂ ∧
      Nonempty (c.FingerFrame G (stageSystem γ b' w) i j u₁ u₂ v v') := by
  obtain ⟨c, u₁, u₂, hu₁, hu₂, hcE, hstrip, hf₁, hf₂, h0, h1, hv₁, hv₂⟩ :=
    exists_fingerChart_avoiding G hE (fun l => by_contra fun hl =>
      (h.isCapBase.mem l).1 (.inl (hEo hl))) hu hu' huE huE' hv hv' hδ
  have hco : c.chart.source ⊆ outer C H := fun x hx => hEo (Set.disjoint_left.1 hcE hx)
  obtain ⟨Φ, K, hK, hKc, hΦ, hΦ0, hout, himg⟩ := c.exists_push
  obtain ⟨hb', hf⟩ := h.isFreeSystem.of_push Φ G hco hK hKc hΦ hΦ0 hout himg
  obtain ⟨F₀⟩ := hb'.exists_frame w
  exact ⟨_, c, u₁, u₂, h.of_fingered G hb' hf hco F₀, hf, hu₁, hu₂, hcE, hstrip, hf₁, hf₂, h0, h1,
    hf.nonempty_fingerFrame G F₀ h0 h1 hv₁ hv₂⟩

/-- **The last link of a chain of rooms can be removed** by a finger. -/
theorem IsFull.exists_push (h : IsFull γ w b₀ b) {E : Set (Capped C H)} (hE : IsClosed E)
    (hEo : Eᶜ ⊆ outer C H) {j : Fin (curveCount C H)} {y y' : Capped C H}
    (hadj : RoomAdj (stageSystem γ b w) E y y') (hy : ¬ Reaches (stageSystem γ b w) E j 0 y)
    (hy' : Reaches (stageSystem γ b w) E j 0 y') :
    ∃ b', IsFull γ w b₀ b' ∧
      (stageSystem γ b w).crossings ⊆ (stageSystem γ b' w).crossings ∧
      (∀ q, ¬ Reaches (stageSystem γ b w) E j 0 q →
        room (stageSystem γ b w) E q ⊆ room (stageSystem γ b' w) E q) ∧
      Reaches (stageSystem γ b' w) E j 0 y := by
  obtain ⟨G⟩ := h.isFreeSystem.exists_frame w
  have hne : ∀ {q}, q ∈ room (stageSystem γ b w) E y → q ∉ room (stageSystem γ b w) E y' :=
    fun hq hq' => hy (hy'.mono ((room_eq hq').symm.trans (room_eq hq)).subset)
  obtain ⟨x, hxE, hxa, hxy, hxy'⟩ := hadj
  have hxc : x ∉ (stageSystem γ b w).complement := fun hx =>
    hne (mem_room_of_mem_closure G hE hx hxE hxy) (mem_room_of_mem_closure G hE hx hxE hxy')
  obtain ⟨i, u, rfl⟩ := G.exists_core_eq (a := false)
    (by_contra fun hx => hxc ((mem_complement_iff false).2 ⟨hx, hxa⟩))
  have hu : u ∉ G.times false i := fun hu => hxa hu.1
  obtain ⟨v, hv⟩ := exists_side_room G hE hu hxE hxy'
  obtain ⟨v₁, hv₁⟩ := exists_side_room G hE hu hxE hxy
  obtain rfl : v₁ = !v := by
    by_contra hvv
    obtain rfl : v₁ = v := by cases v <;> cases v₁ <;> simp_all
    obtain ⟨s, hs, hs'⟩ := (hv.and hv₁).exists
    exact hne hs' hs
  obtain ⟨x', u', hx', hx'b, hx'E, hx'y, rfl⟩ : ∃ (x' : Capped C H) (u' : ℝ),
      x' ∈ (stageSystem γ b w).alpha j ∧ x' ∉ (stageSystem γ b w).betaUnion ∧ x' ∉ E ∧
      x' ∈ closure (room (stageSystem γ b w) E y') ∧ G.core true j u' = x' := by
    cases hy' with
    | zero hx hxb hxZ hcl =>
      have hr : (range fun t => G.band true j (t, 0)) = (stageSystem γ b w).alpha j :=
        G.range_core true j
      obtain ⟨u', hu'⟩ := hr.symm ▸ hx
      exact ⟨_, u', hx, hxb, hxZ, hcl, hu'⟩
  have hu' : u' ∉ G.times true j := fun hu' => hx'b hu'.2
  obtain ⟨v', hv'⟩ := exists_side_room G hE hu' hx'E hx'y
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_side_room G hE hu hxE hv₁)
  obtain ⟨b', c, u₁, u₂, hb', hf, hu₁, -, hcE, hstrip, -, -, h0, h1, -⟩ :=
    h.exists_finger G hE hEo hu hu' hxE hx'E hv hv' hδ
  have hneg : c.chart.symm !₂[0, -1] ∈ room (stageSystem γ b w) E y := by
    have ht : Tendsto (fun s : ℝ => G.band false i (u₁, sgn (!v) * s)) (𝓝[>] 0)
        (𝓝 (c.chart.symm !₂[0, 0])) :=
      h0 ▸ tendsto_nhdsWithin_of_tendsto_nhds (((G.continuous_band false i).comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
    have hlt : ∀ᶠ q in 𝓝 (c.chart.symm !₂[0, 0]), q ∈ c.chart.source ∧ c.chart q 1 < 1 := by
      have hc := ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).continuousAt.comp
        (c.chart.continuousAt (c.symm_mem_source !₂[0, 0])))
      refine (c.chart.open_source.eventually_mem (c.symm_mem_source _)).and
        (hc.eventually_lt continuousAt_const ?_)
      simp [c.apply_symm]
    obtain ⟨s, hs, hs', hs1⟩ := ((hball u₁ (by simpa [Real.dist_eq] using hu₁)).and
      (ht.eventually hlt)).exists
    obtain ⟨hn0, -⟩ := (c.mem_complement_iff' hs').1 (room_subset hs).1
    rcases lt_or_gt_of_ne hn0 with hlt | hgt
    · exact symm_mem_room hcE (convex_Iio (0 : ℝ)) (by simp) (by simp) hlt (by simp)
        (by rwa [c.chart.left_inv hs'])
    · exact absurd (by simpa [c.chart.left_inv hs'] using hstrip (c.chart _) ⟨hgt, hs1⟩) (hne hs)
  obtain ⟨h2, h3⟩ := Reaches.of_fingered hf hcE hy hy' hneg (hstrip _ (by norm_num))
    (h1 ▸ G.core_mem_circle true j u₂)
  exact ⟨b', hb', hf.crossings_eq ▸ subset_union_left, h2, h3⟩

/-- **Fingers open the way** from a room to a lower circle to which a chain of rooms leads. -/
theorem IsFull.exists_reaches (h : IsFull γ w b₀ b) {E : Set (Capped C H)} (hE : IsClosed E)
    (hEo : Eᶜ ⊆ outer C H) {j : Fin (curveCount C H)} {z : Capped C H} {l : ℕ}
    (hz : Reaches (stageSystem γ b w) E j l z) :
    ∃ b', IsFull γ w b₀ b' ∧
      (stageSystem γ b w).crossings ⊆ (stageSystem γ b' w).crossings ∧
      room (stageSystem γ b w) E z ⊆ room (stageSystem γ b' w) E z ∧
      Reaches (stageSystem γ b' w) E j 0 z := by
  induction l using Nat.strong_induction_on generalizing b with
  | _ l ih =>
  by_cases hlt : ∃ l' < l, Reaches (stageSystem γ b w) E j l' z
  · obtain ⟨l', hl', hz'⟩ := hlt
    exact ih l' hl' h hz'
  push Not at hlt
  rcases l with _ | l
  · exact ⟨b, h, subset_rfl, subset_rfl, hz⟩
  obtain ⟨y, y', hadj, hy, hy', key⟩ := hz.exists_last fun l' hl' => hlt l' (by omega)
  obtain ⟨b', hb', hc, hr, h0⟩ := h.exists_push hE hEo hadj hy hy'
  obtain ⟨b'', hb'', hc', hr', h0'⟩ := ih l (by omega) hb' (key _ rfl hr h0)
  exact ⟨b'', hb'', hc.trans hc', (hr z (hlt 0 (by omega))).trans hr', h0'⟩

end FurtherProofs.BorderedSlides
