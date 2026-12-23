/-
Every disc has classes of its boundary arcs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.DiscFrames

/-!
# Every disc has classes

The points of the torus over a knot, with the frames over them, have three coordinates up to whole
turns, so the boundary of a disc has continuous coordinates with limits at the punctures.  On each
arc they are turned so that they begin at the right end of the chord to the left.  At the other end
they differ from those of the left end of the next chord by whole turns, the class of the arc.

## Main definitions

* `KnotContact.LinkCoordinates.framedPoint`: the point and the frame with given coordinates.
* `KnotContact.LinkCoordinates.IsFramedLimit`: limits of boundary points with frames.

## Main results

* `KnotContact.LinkCoordinates.isAngleMap`: the coordinates are unique up to whole turns.
* `KnotContact.LinkCoordinates.exists_arcClasses`: the boundary arcs have classes.
* `KnotContact.LinkCoordinates.IsFramedDisc.exists_hasClasses`: every disc has classes.
-/

open Set Filter Topology Metric Quaternion Function
open scoped Finset Quaternion

noncomputable section

namespace KnotContact

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The whole turns of three angles. -/
def wholeTurns : AddSubgroup (Fin 3 → ℝ) where
  carrier := range turns
  zero_mem' := ⟨0, by ext; simp [turns]⟩
  add_mem' := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
    exact ⟨m + n, by ext; simp [turns]; ring⟩
  neg_mem' := by
    rintro _ ⟨n, rfl⟩
    exact ⟨-n, by ext; simp [turns]⟩

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} (S : LinkCoordinates K p)

/-- The point of the torus with given coordinates, with the frame over it. -/
def framedPoint (v : Fin 3 → ℝ) : Phase × sphere (0 : ℍ[ℝ]) 1 :=
  (torusPoint K S.normal (v 0) (v 1), S.frameAt v)

/-- **Coordinates of frames over the torus.** -/
theorem isAngleMap : IsAngleMap S.framedPoint wholeTurns where
  continuous := (S.isSeifertNormal.continuous_torusPoint.comp (f := fun v : Fin 3 → ℝ ↦ (v 0, v 1))
    (by fun_prop)).prodMk ((S.isTorusFrame.continuous.comp (by fun_prop)).mul
      (continuous_halfTurn.comp (by fun_prop)))
  eq_iff {v w} := by
    constructor
    · intro h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      have h₃ : star (S.frameAt v : ℍ[ℝ]) * S.frameAt v = 1 := star_mul_sphere _
      obtain ⟨n, rfl⟩ := exists_turns_of_torusPoint_eq (S := S) (g := S.frameAt v) h₁.symm
        (by simp [h₃]) (by simp [← h₂, h₃])
      exact ⟨n, by simp⟩
    · rintro ⟨n, hn⟩
      obtain rfl : w = v + turns n := by rw [hn, add_sub_cancel]
      refine Prod.ext (S.isSeifertNormal.torusPoint_eq_iff.2 ⟨n 0, n 1, ?_, ?_⟩)
        (frameAt_add_turns v n).symm <;> simp [turns] <;> ring
  exists_int := by
    rintro _ ⟨n, rfl⟩ j
    exact ⟨n j, by simp [turns]; ring⟩
  mem m := ⟨fun j => 2 * m j, by ext; simp [turns]; ring⟩

open Classical in
/-- The unit covector `y` on the torus, with the frame over it nearest to `g`.  On the fibre sphere
it is replaced by the point with the coordinates zero. -/
def nearestPoint (y : Phase) (g : sphere (0 : ℍ[ℝ]) 1) : Phase × sphere (0 : ℍ[ℝ]) 1 :=
  if y.1 = p then S.framedPoint 0 else (y, nearestFrame (imQuat y.2) g)

/-- The boundary points `u t` with frames `G t` tend to the unit covector `y` with the frame `g`. -/
structure IsFramedLimit (K : SpaceKnot) (p : Space) (u : ℝ → Phase) (G : ℝ → sphere (0 : ℍ[ℝ]) 1)
    (F : Filter ℝ) (y : Phase) (g : sphere (0 : ℍ[ℝ]) 1) : Prop where
  /-- They are on the cone over the link. -/
  mem : ∀ᶠ t in F, u t ∈ conormalCone K ∪ fibreCone p
  /-- They tend to the covector. -/
  tendsto : Tendsto (fun t => unitCovector (u t)) F (𝓝 y)
  /-- The frames tend to the frame. -/
  frame : Tendsto G F (𝓝 g)
  /-- It is not opposite to the covector. -/
  ne : (adPair g).1 ≠ -imQuat y.2
  /-- This is a unit covector. -/
  norm_eq_one : ‖y.2‖ = 1

include S in
/-- Near a point of the link all its points are on one component. -/
theorem eventually_iff (y : Space) : ∀ᶠ q in 𝓝 y, ∀ x ∈ conormalCone K ∪ fibreCone p, x.1 = q →
    (x.1 = p ↔ y = p) := by
  by_cases hy : y = p
  · have hK : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous (by positivity)
      (K.contDiff 0).continuous).isClosed
    filter_upwards [hK.isOpen_compl.mem_nhds (x := y) (by
      rintro ⟨s, hs⟩
      exact S.ne s (hs.trans hy))] with q hq x hx hxq
    refine iff_of_true ?_ hy
    obtain ⟨-, s, hs, -⟩ | ⟨hx, -⟩ := hx
    exacts [(hq ⟨s, hs.trans hxq⟩).elim, hx]
  · filter_upwards [eventually_ne_nhds hy] with q hq x hx hxq
    exact iff_of_false (hxq ▸ hq) hy

namespace IsFramedLimit

variable {u : ℝ → Phase} {G : ℝ → sphere (0 : ℍ[ℝ]) 1} {F : Filter ℝ} {y : Phase}
  {g : sphere (0 : ℍ[ℝ]) 1} (h : IsFramedLimit K p u G F y g)
include h

include S in
/-- The points are on the component of the link of their limit. -/
theorem eventually_iff : ∀ᶠ t in F, (u t).1 = p ↔ y.1 = p := by
  filter_upwards [h.mem, h.tendsto.fst_nhds.eventually (S.eventually_iff y.1)] with t ht ht'
  exact ht' _ ht rfl

/-- The nearest frames have a limit. -/
theorem tendsto_nearestPoint : Tendsto (fun t => S.nearestPoint (unitCovector (u t)) (G t)) F
    (𝓝 (S.nearestPoint y g)) := by
  by_cases hy : y.1 = p
  · rw [nearestPoint, if_pos hy]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually_iff S] with t ht
    exact (if_pos (ht.2 hy)).symm
  · rw [nearestPoint, if_neg hy]
    refine Tendsto.congr' ?_ (h.tendsto.prodMk_nhds (tendsto_nearestFrame
      ((continuous_imQuat.tendsto _).comp h.tendsto.snd_nhds) h.frame h.ne))
    filter_upwards [h.eventually_iff S] with t ht
    exact (if_neg (mt ht.1 hy)).symm

end IsFramedLimit

/-- **Coordinates of boundary points** off the fibre, by the frames nearest to the given ones. -/
theorem hasCoordinates_iff_nearestPoint {x : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v : Fin 3 → ℝ}
    (hx : x.1 ≠ p) (h : (adPair g).1 ≠ -imQuat (direction x)) :
    S.HasCoordinates x g v ↔ S.framedPoint v = S.nearestPoint (unitCovector x) g := by
  rw [hasCoordinates_iff hx h, nearestPoint, if_neg (show (unitCovector x).1 ≠ p from hx)]
  exact Prod.mk_inj.symm

variable {S}

/-- **The boundary arcs have classes**: the boundary has continuous coordinates that begin, on each
arc, at the right end of the framed chord to its left. -/
theorem exists_arcClasses {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x) {e : Fin k → S.FramedChord}
    {c : S.FramedChord} {u : ℝ → Phase} {G : ℝ → sphere (0 : ℍ[ℝ]) 1}
    (hs : ∀ s, (∀ i, s ≠ x i) → IsFramedLimit K p u G (𝓝 s) (unitCovector (u s)) (G s))
    (hbot : IsFramedLimit K p u G atBot (c.curve Real.pi) c.frame)
    (htop : IsFramedLimit K p u G atTop (c.curve 0) c.frame)
    (hlr : ∀ i, IsFramedLimit K p u G (𝓝[<] x i) ((e i).curve Real.pi) (e i).frame ∧
      IsFramedLimit K p u G (𝓝[>] x i) ((e i).curve 0) (e i).frame) :
    ∃ (A : Fin (k + 1) → Fin 3 → ℤ) (lift : ℝ → Fin 3 → ℝ),
      (∀ t : ℝ, (∀ i, t ≠ x i) → ContinuousAt lift t ∧ S.HasCoordinates (u t) (G t) (lift t)) ∧
      Tendsto lift atBot (𝓝 c.left) ∧ Tendsto lift atTop (𝓝 (c.right + turns (A (Fin.last k)))) ∧
      ∀ i, Tendsto lift (𝓝[<] x i) (𝓝 ((e i).left + turns (A i.castSucc))) ∧
        Tendsto lift (𝓝[>] x i) (𝓝 (e i).right) := by
  classical
  have hrange (s : ℝ) (h : ∀ i, s ≠ x i) :
      S.nearestPoint (unitCovector (u s)) (G s) ∈ range S.framedPoint := by
    by_cases hp : (u s).1 = p
    · exact ⟨0, (if_pos hp).symm⟩
    · obtain ⟨v, hv⟩ := exists_hasCoordinates (S := S) (hs s h).mem.self_of_nhds (hs s h).ne
      exact ⟨v, (S.hasCoordinates_iff_nearestPoint hp (hs s h).ne).1 hv⟩
  obtain ⟨L, top, bot, left, right, hL, hL₁, hL₀, hLx⟩ := S.isAngleMap.exists_lifts hx
    (f := fun s => S.nearestPoint (unitCovector (u s)) (G s))
    (fun s h => ⟨(hs s h).tendsto_nearestPoint S, hrange s h⟩) (hbot.tendsto_nearestPoint S)
    (htop.tendsto_nearestPoint S) fun i => ⟨(hlr i).1.tendsto_nearestPoint S,
      (hlr i).2.tendsto_nearestPoint S⟩
  -- the limits are coordinates
  have hlim {F : Filter ℝ} [F.NeBot] {y : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v : Fin 3 → ℝ}
      (hF : IsFramedLimit K p u G F y g) (hv : Tendsto L F (𝓝 v)) (hFx : ∀ᶠ s in F, ∀ i, s ≠ x i)
      (hy : y.1 ≠ p) : S.HasCoordinates y g v := by
    have e : unitCovector y = y := Prod.ext rfl (by simp [unitCovector, hF.norm_eq_one])
    refine (S.hasCoordinates_iff_nearestPoint hy (by
      change _ ≠ -imQuat (unitCovector y).2
      rw [e]
      exact hF.ne)).2 ?_
    rw [e]
    exact tendsto_nhds_unique ((S.isAngleMap.continuous.tendsto v).comp hv)
      ((hF.tendsto_nearestPoint S).congr' (hFx.mono fun s hs => (hL s hs).2.symm))
  -- the number of the arc
  let a : ℝ → Fin (k + 1) := fun s => ⟨#{i | x i < s}, Nat.lt_succ_of_le
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))⟩
  have ha {F : Filter ℝ} {m : Fin (k + 1)}
      (h : ∀ i : Fin k, ((i : ℕ) < m → ∀ᶠ s in F, x i < s) ∧ (m ≤ (i : ℕ) → ∀ᶠ s in F, s < x i)) :
      (∀ᶠ s in F, ∀ i, s ≠ x i) ∧ ∀ᶠ s in F, a s = m := by
    have h' : ∀ᶠ s in F, ∀ i, (x i < s ↔ (i : ℕ) < m) ∧ s ≠ x i := eventually_all.2 fun i => by
      obtain hi | hi := lt_or_ge (i : ℕ) m
      · exact ((h i).1 hi).mono fun s hs => ⟨iff_of_true hs hi, hs.ne'⟩
      · exact ((h i).2 hi).mono fun s hs => ⟨iff_of_false hs.not_gt hi.not_gt, hs.ne⟩
    refine ⟨h'.mono fun s hs i => (hs i).2, h'.mono fun s hs => Fin.ext ?_⟩
    simp [a, hs, Fin.card_filter_val_lt, Nat.le_of_lt_succ m.2]
  obtain ⟨hb, hb'⟩ := ha (F := atBot) (m := 0) fun i => ⟨fun h => (Nat.not_lt_zero _ h).elim,
    fun _ => eventually_lt_atBot _⟩
  obtain ⟨ht, ht'⟩ := ha (F := atTop) (m := Fin.last k) fun i => ⟨fun _ => eventually_gt_atTop _,
    fun h => (i.2.not_ge h).elim⟩
  have hl (i : Fin k) := ha (F := 𝓝[<] x i) (m := i.castSucc) fun j => ⟨fun h =>
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hx h)), fun h => by
      filter_upwards [self_mem_nhdsWithin] with s hs using hs.trans_le (hx.monotone h)⟩
  have hr (i : Fin k) := ha (F := 𝓝[>] x i) (m := i.succ) fun j => ⟨fun h => by
      filter_upwards [self_mem_nhdsWithin] with s hs using
        (hx.monotone (Nat.le_of_lt_succ h)).trans_lt hs,
    fun h => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hx h))⟩
  -- the turns that correct the beginnings of the arcs
  have h₀ : ∃ n, (c.curve Real.pi).1 ≠ p → c.left = bot + turns n := by
    by_cases hp : (c.curve Real.pi).1 = p
    · exact ⟨0, fun h => (h hp).elim⟩
    · obtain ⟨n, hn⟩ := (hlim hbot hL₀ hb hp).exists_turns c.left_mem
      exact ⟨n, fun _ => hn⟩
  have h₁ (i : Fin k) : ∃ n, ((e i).curve 0).1 ≠ p → (e i).right = right i + turns n := by
    by_cases hp : ((e i).curve 0).1 = p
    · exact ⟨0, fun h => (h hp).elim⟩
    · obtain ⟨n, hn⟩ := (hlim (hlr i).2 (hLx i).2 (hr i).1 hp).exists_turns (e i).right_mem
      exact ⟨n, fun _ => hn⟩
  obtain ⟨n₀, hn₀⟩ := h₀
  choose n hn using h₁
  let N : Fin (k + 1) → Fin 3 → ℤ := Fin.cons n₀ n
  let lift : ℝ → Fin 3 → ℝ := fun s => if (u s).1 = p then 0 else L s + turns (N (a s))
  have key {F : Filter ℝ} {y : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v : Fin 3 → ℝ} {m : Fin (k + 1)}
      (hF : IsFramedLimit K p u G F y g) (hv : Tendsto L F (𝓝 v)) (hm : ∀ᶠ s in F, a s = m) :
      Tendsto lift F (𝓝 (if y.1 = p then 0 else v + turns (N m))) := by
    by_cases hy : y.1 = p
    · rw [if_pos hy]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hF.eventually_iff S] with s hs using (if_pos (hs.2 hy)).symm
    · rw [if_neg hy]
      refine (hv.add_const _).congr' ?_
      filter_upwards [hF.eventually_iff S, hm] with s hs hs'
      simp [lift, hs, hy, hs']
  have hend {F : Filter ℝ} [F.NeBot] {y : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v w : Fin 3 → ℝ}
      {m : Fin (k + 1)} (hF : IsFramedLimit K p u G F y g) (hv : Tendsto L F (𝓝 v))
      (hFx : ∀ᶠ s in F, ∀ i, s ≠ x i) (hm : ∀ᶠ s in F, a s = m) (hw : S.HasCoordinates y g w) :
      ∃ A, Tendsto lift F (𝓝 (w + turns A)) := by
    have h := key hF hv hm
    obtain ⟨A, hA⟩ := hw.exists_turns (v' := if y.1 = p then 0 else v + turns (N m)) (by
      split_ifs with hy
      exacts [Or.inl ⟨hy, rfl⟩, (hlim hF hv hFx hy).add_turns hy _])
    exact ⟨A, hA ▸ h⟩
  obtain ⟨A₁, hA₁⟩ := hend htop hL₁ ht ht' c.right_mem
  choose A hA using fun i => hend (hlr i).1 (hLx i).1 (hl i).1 (hl i).2 (e i).left_mem
  refine ⟨Fin.snoc A A₁, lift, fun t ht => ⟨?_, ?_⟩, ?_, by simpa using hA₁,
    fun i => ⟨by simpa using hA i, ?_⟩⟩
  · have h : ∀ᶠ s in 𝓝 t, ∀ i, x i < s ↔ x i < t := eventually_all.2 fun i => by
      obtain h | h := (ht i).lt_or_gt
      · filter_upwards [Iio_mem_nhds h] with s hs using iff_of_false (not_lt_of_gt hs) h.not_gt
      · filter_upwards [Ioi_mem_nhds h] with s hs using iff_of_true hs h
    have h' := key (m := a t) (hs t ht) (hL t ht).1 (h.mono fun s hs => Fin.ext (by simp [a, hs]))
    exact h'
  · by_cases hp : (u t).1 = p
    · exact Or.inl ⟨hp, if_pos hp⟩
    · rw [show lift t = L t + turns (N (a t)) from if_neg hp]
      exact ((S.hasCoordinates_iff_nearestPoint hp (hs t ht).ne).2 (hL t ht).2).add_turns hp _
  · convert key hbot hL₀ hb' using 2
    split_ifs with hp
    exacts [c.left_mem.eq_zero hp, hn₀ hp]
  · convert key (hlr i).2 (hLx i).2 (hr i).2 using 2
    split_ifs with hp
    exacts [(e i).right_mem.eq_zero hp, hn i hp]

/-- **Every disc has classes.** -/
theorem IsFramedDisc.exists_hasClasses {u : ℂ → Phase} {k : ℕ} {x : Fin k → ℝ}
    {e : Fin k → S.FramedChord} {c : S.FramedChord} (hx : StrictMono x)
    (h : S.IsFramedDisc u x e c) : ∃ A, S.HasClasses u x e c A := by
  obtain ⟨G, hG, hGu, hGc, hGe⟩ := h.exists_frame hx
  -- the ends of the boundary
  have hlim {F : Filter ℝ} {l : Filter ℂ} {e : S.FramedChord} {m : ℝ} (hF : F ≤ cofinite)
      (hl : Tendsto (↑) F l) (hG' : ∀ᶠ z in l, G z = e.frame)
      (h' : Tendsto (fun z : ℂ => dist (unitCovector (u z)) (e.curve (z - m).arg)) l (𝓝 0)) {θ : ℝ}
      (hθ : θ ∈ Icc 0 Real.pi) (hm : ∀ᶠ t : ℝ in F, ((t - m : ℝ) : ℂ).arg = θ) :
      IsFramedLimit K p (fun t => u t) (fun t => G t) F (e.curve θ) e.frame :=
    { mem := (eventually_all.2 fun i => hF (finite_singleton (x i)).compl_mem_cofinite).mono
        h.boundary
      tendsto := tendsto_iff_dist_tendsto_zero.2 ((h'.comp hl).congr' (hm.mono fun t ht => by
        rw [comp_apply, ← Complex.ofReal_sub, ht]))
      frame := tendsto_const_nhds.congr' ((hl.eventually hG').mono fun _ h => h.symm)
      ne := e.ne θ hθ
      norm_eq_one := e.norm_eq_one θ hθ }
  have h₀ : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have hpi : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hc : Tendsto (fun z : ℂ => dist (unitCovector (u z)) (c.curve (z - (0 : ℝ)).arg)) farEnd
      (𝓝 0) := by
    simp only [Complex.ofReal_zero, sub_zero]
    exact h.tendsto_top
  have hU (t : ℝ) : (t : ℂ) ∈ upperHalf := (Complex.ofReal_im t).ge
  have hx' (i : Fin k) : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] x i) (𝓝[upperHalf \ {(x i : ℂ)}] x i) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht =>
      ⟨hU t, Complex.ofReal_injective.ne ht⟩
  have hneg {t m : ℝ} (h : t < m) : ((t - m : ℝ) : ℂ).arg = Real.pi :=
    Complex.arg_ofReal_of_neg (sub_neg.2 h)
  have hpos {t m : ℝ} (h : m < t) : ((t - m : ℝ) : ℂ).arg = 0 :=
    Complex.arg_ofReal_of_nonneg (sub_nonneg.2 h.le)
  have hs (t : ℝ) (ht : ∀ i, t ≠ x i) :
      IsFramedLimit K p (fun t => u t) (fun t => G t) (𝓝 t) (unitCovector (u t)) (G t) := by
    have ht' (i : Fin k) : (t : ℂ) ≠ x i := Complex.ofReal_injective.ne (ht i)
    have h₁ : ∀ᶠ s in 𝓝 t, ∀ i, s ≠ x i := eventually_all.2 fun i => isOpen_ne.mem_nhds (ht i)
    exact
    { mem := h₁.mono h.boundary
      tendsto := ((continuousAt_unitCovector (h.fibre_ne_zero t (hU t) ht')).tendsto.comp
        (h.continuousOn t ⟨hU t, ht'⟩)).comp (tendsto_nhdsWithin_iff.2
          ⟨Complex.continuous_ofReal.tendsto t, h₁.mono fun s hs =>
            ⟨hU s, fun i => Complex.ofReal_injective.ne (hs i)⟩⟩)
      frame := (hG.comp Complex.continuous_ofReal).tendsto t
      ne := hGu t (hU t) ht'
      norm_eq_one := by simp [unitCovector, norm_smul, h.fibre_ne_zero t (hU t) ht'] }
  obtain ⟨A, lift, h₁, h₂, h₃, h₄⟩ := exists_arcClasses hx (e := e) (c := c) (u := fun t => u t)
    (G := fun t => G t) hs
    (hlim atBot_le_cofinite tendsto_ofReal_farEnd.2 (hGc.filter_mono inf_le_left) hc hpi
      ((eventually_lt_atBot 0).mono fun t => hneg))
    (hlim atTop_le_cofinite tendsto_ofReal_farEnd.1 (hGc.filter_mono inf_le_left) hc h₀
      ((eventually_gt_atTop 0).mono fun t => hpos))
    fun i => ⟨hlim ((nhdsLT_le_nhdsNE _).trans (nhdsNE_le_cofinite _)) ((hx' i).mono_left
        (nhdsLT_le_nhdsNE _)) ((hGe i).filter_mono nhdsWithin_le_nhds) (h.tendsto i) hpi
        (eventually_mem_nhdsWithin.mono fun t => hneg),
      hlim ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _)) ((hx' i).mono_left
        (nhdsGT_le_nhdsNE _)) ((hGe i).filter_mono nhdsWithin_le_nhds) (h.tendsto i) h₀
        (eventually_mem_nhdsWithin.mono fun t => hpos)⟩
  exact ⟨A, G, lift, hG, hGu, hGc, hGe, h₁, h₂, h₃, h₄⟩

end LinkCoordinates

end KnotContact
