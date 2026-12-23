/-
Strands and colourings of a drawing.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Official
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.PlaneColouring
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.VertexMap

/-!
# Strands and colourings of a drawing

The strands of a picture are seen in its drawing. So a homeomorphism between the drawings of two
pictures carries colourings of one picture to colourings of the other.

## Main definitions

* `FurtherNotions.PlanarIsotopy.IsPlace`: the strands of a list of slices.
* `FurtherNotions.PlanarIsotopy.IsFullColouring`: a colouring of the gaps and strands.
* `FurtherNotions.PlanarIsotopy.Carries`: the colourings of a list of slices give those of another one,
  strand by strand.

## Main results

* `FurtherNotions.PlanarIsotopy.IsDrawing.runs_take`: the numbers of strands of a drawing.
* `FurtherNotions.PlanarIsotopy.IsDrawing.exists_place`: every strand is seen in the drawing.
* `FurtherNotions.PlanarIsotopy.IsDrawing.sideValues_eq`: the colours on the sides of a strand.
* `FurtherNotions.PlanarIsotopy.IsDrawing.runs`: the numbers of strands of a drawing.
* `FurtherNotions.PlanarIsotopy.IsDrawing.exists_picture`: the picture of a drawing.
* `FurtherNotions.PlanarIsotopy.IsPictureMap.exists_carries`: colourings are carried along.
-/

open Set Metric Filter Topology ShadedPlanar

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Strands in a drawing

Every strand of a list of slices is seen at infinitely many points of a drawing, and the colours of
the gaps on its sides are the values of the colouring near such a point. -/

section Places

variable {ι : Type} {K : Type*} {X : ι → Colour} {v : ι → ℂ} {w : List (Slice ι)} {S : Set ℂ}
  {d e : ι → ℕ → K} {F : ℕ → ℕ → Prop → K} {z : ℕ → ℂ} {q : ℂ} {r s t : ℝ} {A B : Set ℝ}

/-- Every storey has a height. -/
theorem HasEvents.exists_storey_eq_nat (hz : HasEvents X v w S z) {k : ℕ} (hk : k ≤ w.length)
    (y₀ : ℝ) :
    ∃ y, (∀ i < w.length, (z i).im ≠ y) ∧ storey z w.length y = k ∧ (k = 0 → y < y₀) := by
  cases k with
  | zero =>
    have h1 : ∀ᶠ y in atBot, ∀ i ∈ {i | i < w.length}, y < (z i).im := by
      rw [eventually_all_finite (finite_lt_nat _)]
      exact fun i _ => eventually_lt_atBot _
    obtain ⟨y, hy, hy'⟩ := (h1.and (eventually_lt_atBot y₀)).exists
    exact ⟨y, fun i hi => (hy i hi).ne', storey_eq hz.im_lt (Nat.zero_le _) fun i hi =>
      iff_of_false (hy i hi).not_gt (Nat.not_lt_zero i), fun _ => hy'⟩
  | succ k =>
    obtain ⟨y, hy, hy'⟩ := (((eventually_storey_near hz.im_lt hk).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (z k).im))).and self_mem_nhdsWithin).exists
    exact ⟨y, (hy.2 hy').1, (hy.2 hy').2, fun h => absurd h k.succ_ne_zero⟩

/-- The number of points of a row is the number of strands of the list of slices. -/
theorem IsDrawing.runs_take (hD : IsDrawing X v s t r A w B S) (hz : HasEvents X v w S z) {y : ℝ}
    (hy : ∀ i < w.length, (z i).im ≠ y) :
    Runs X A.ncard (w.take (storey z w.length y)) (row S y).ncard := by
  have hS := hD.isClosed
  have hr := hD.abs_re_lt
  have hfin : ∀ y, (row S y).Finite := hD.finite_level
  obtain ⟨N, hN⟩ := exists_storey_eq hz.im_lt (C := fun y => (row S y).ncard) fun y₀ hy₀ =>
    eventually_ncard_row_of_regular hS hr (hfin y₀) fun a ha => hz.regular _ ha fun k hk h1 =>
      hy₀ k hk (by rw [← h1])
  have key : ∀ k ≤ w.length, Runs X A.ncard (w.take k) (N k) := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨y, h1, h2, h3⟩ := hz.exists_storey_eq_nat (Nat.zero_le _) s
      rw [← h2, ← hN y h1]
      have h4 : row S y = A := ext fun a => hD.below ⟨a, y⟩ (h3 rfl).le
      rw [h2, h4]
      rfl
    | succ k ih =>
      intro hk
      have hev := hz.event k hk
      obtain ⟨x, hx⟩ := hev.hasLegs_below
      obtain ⟨x', hx'⟩ := hev.hasLegs_above
      have hst := eventually_storey_near hz.im_lt hk
      obtain ⟨y₁, ⟨h1, h2⟩, h3⟩ := (((eventually_ncard_row hS hr nhdsWithin_le_nhds (hfin _) hx
        (hz.regular_row hk) hev.1).and (hst.filter_mono nhdsWithin_le_nhds)).and
        self_mem_nhdsWithin).exists
      obtain ⟨y₂, ⟨h4, h5⟩, h6⟩ := (((eventually_ncard_row hS hr nhdsWithin_le_nhds (hfin _) hx'
        (hz.regular_row hk) hev.1).and (hst.filter_mono nhdsWithin_le_nhds)).and
        self_mem_nhdsWithin).exists
      have h7 := hN y₁ (h2.1 h3).1
      have h8 := hN y₂ (h5.2 h6).1
      rw [(h2.1 h3).2] at h7
      rw [(h5.2 h6).2] at h8
      have h9 : leftCount S (z k) < (row S (z k).im).ncard := leftCount_lt_ncard (hfin _) hev.1
      rw [hev.2.1] at h9
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
      refine (ih (by omega)).append ⟨by omega, ?_⟩
      show N k - w[k].inp + w[k].out X = N (k + 1)
      omega
  have h1 := key _ (storey_le (z := z) (n := w.length) (y := y))
  rwa [← hN y hy] at h1

/-- The values of `h` on the sides of a string at the point `q`. -/
def sideValues (S : Set ℂ) (h : ℂ → K) (q : ℂ) : Set K :=
  {κ | ∃ᶠ q' in 𝓝 q, q' ∉ S ∧ h q' = κ}

/-- The values on the sides of a strand at the height of no event. -/
theorem IsDrawing.sideValues_eq (hD : IsDrawing X v s t r A w B S) (hz : HasEvents X v w S z)
    {h : ℂ → K} (hh : ∀ q : ℂ, (∀ k < w.length, (z k).im ≠ q.im) → h q = rowColour F z w.length S q)
    (hq : q ∈ S) (hne : ∀ k < w.length, (z k).im ≠ q.im) :
    sideValues S h q = {F (storey z w.length q.im) (leftCount S q) False,
      F (storey z w.length q.im) (leftCount S q + 1) False} := by
  have hS := hD.isClosed
  have hr := hD.abs_re_lt
  have hfin : ∀ y, (row S y).Finite := hD.finite_level
  have hreg : ∀ a ∈ row S q.im, IsRegularAt S ⟨a, q.im⟩ := fun a ha =>
    hz.regular _ ha fun k hk h1 => hne k hk (by rw [← h1])
  obtain ⟨x, hx⟩ := (hreg q.re hq).hasLegs hq
  have ht : Tendsto (fun q' : ℂ => (q'.re, q'.im)) (𝓝 q) (𝓝 q.re ×ˢ 𝓝 q.im) :=
    (Complex.continuous_re.tendsto q).prodMk (Complex.continuous_im.tendsto q)
  have hcount := ht.eventually (eventually_leftCount_event hS hr le_rfl (hfin _) hx
    (fun a ha _ => hreg a ha) hq)
  have hst := (Complex.continuous_im.tendsto q).eventually (eventually_storey_of_ne hz.im_lt hne)
  -- the colour of a nearby point on the left or right of the strand
  have hval : ∀ᶠ q' in 𝓝 q, q' ∉ S → ∀ t, leftCount S q' = t →
      h q' = F (storey z w.length q.im) t False := by
    filter_upwards [hst] with q' h1 h2 t h3
    rw [hh q' h1.1]
    exact rowColour_eq h1.2 h3 (iff_of_false h2 not_false)
  have hpt : ∀ q' : ℂ, (⟨(q'.re, q'.im).1, (q'.re, q'.im).2⟩ : ℂ) = q' := fun _ => rfl
  ext κ
  constructor
  · intro hκ
    obtain ⟨q', ⟨h1, rfl⟩, h2, h3⟩ := (hκ.and_eventually (hcount.and hval)).exists
    rw [hpt] at h2
    have h4 : {j | j < 1 ∧ x j (q'.re, q'.im).2 < (q'.re, q'.im).1}.ncard ≤ 1 := by
      refine (ncard_le_ncard (fun j hj => hj.1) (finite_lt_nat 1)).trans (ncard_lt 1).le
    change leftCount S q' = leftCount S q + _ at h2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h4 with h5 | h5
    · exact Or.inl (h3 h1 _ (by rw [h2, h5, add_zero]))
    · exact Or.inr (h3 h1 _ (by rw [h2, h5]))
  · have hxq : x 0 q.im = q.re := by
      have h1 := hx.mem_iff
      rw [← nhds_prod_eq] at h1
      obtain ⟨j, hj, h2⟩ := h1.self_of_nhds.1 hq
      obtain rfl : j = 0 := by omega
      exact h2.symm
    have hiso : ∀ᶠ u in 𝓝 q.re, (⟨u, q.im⟩ : ℂ) ∈ S → u = q.re := (hreg q.re hq).isolated hq
    have hc : Continuous fun u : ℝ => (⟨u, q.im⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
    have hcq : Tendsto (fun u : ℝ => (⟨u, q.im⟩ : ℂ)) (𝓝 q.re) (𝓝 q) := hc.tendsto' _ _ rfl
    have key : ∀ (l : Filter ℝ) [NeBot l] (m : ℕ), l ≤ 𝓝[≠] q.re →
        (∀ᶠ u in l, {j | j < 1 ∧ x j q.im < u}.ncard = m) →
        ∃ᶠ q' in 𝓝 q, q' ∉ S ∧ h q' = F (storey z w.length q.im) (leftCount S q + m) False := by
      intro l _ m hl hm
      have hl' := hl.trans nhdsWithin_le_nhds
      refine (hcq.mono_left hl').frequently (Eventually.frequently ?_)
      filter_upwards [(hcq.mono_left hl').eventually hcount, (hcq.mono_left hl').eventually hval,
        hl' hiso, hl self_mem_nhdsWithin, hm] with u h1 h2 h3 h4 h5
      have h6 : (⟨u, q.im⟩ : ℂ) ∉ S := fun h => h4 (h3 h)
      refine ⟨h6, h2 h6 _ ?_⟩
      rw [← h5]
      exact h1
    have hx1 : ∀ u, {j | j < 1 ∧ x j q.im < u} = {j | j < 1 ∧ q.re < u} := fun u => by
      ext j
      refine and_congr_right fun hj => ?_
      obtain rfl : j = 0 := by omega
      rw [hxq]
    rintro (rfl | rfl)
    · refine key (𝓝[<] q.re) 0 (nhdsWithin_mono _ fun u hu => ne_of_lt hu) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hx1, ncard_eq_zero ((finite_lt_nat 1).subset fun j hj => hj.1),
        eq_empty_iff_forall_notMem]
      exact fun j hj => lt_asymm hj.2 hu
    · refine key (𝓝[>] q.re) 1 (nhdsWithin_mono _ fun u hu => ne_of_gt hu) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      have h1 : {j | j < 1 ∧ q.re < u} = {j | j < 1} := ext fun j => and_iff_left hu
      rw [hx1, h1, ncard_lt]

/-- `x.2` is the number of a strand in the row number `x.1` of the list of slices `w`, which starts
from no strand. -/
def IsPlace (X : ι → Colour) (w : List (Slice ι)) (x : ℕ × ℕ) : Prop :=
  x.1 ≤ w.length ∧ ∃ a, Runs X 0 (w.take x.1) a ∧ x.2 < a

/-- Every strand of the list of slices is seen in the drawing, away from finitely many points. -/
theorem IsDrawing.exists_place (hD : IsDrawing X v s t r ∅ w B S) (hz : HasEvents X v w S z)
    {x : ℕ × ℕ} (hx : IsPlace X w x) {E : Set ℂ} (hE : E.Finite) :
    ∃ q ∈ S, q ∉ E ∧ (∀ k < w.length, (z k).im ≠ q.im) ∧ storey z w.length q.im = x.1 ∧
      leftCount S q = x.2 := by
  obtain ⟨hx1, a, ha, hxa⟩ := hx
  obtain ⟨y₀, h1, h2, -⟩ := hz.exists_storey_eq_nat hx1 0
  have hinf := infinite_of_mem_nhds y₀ (eventually_storey_of_ne hz.im_lt h1)
  obtain ⟨y, ⟨h3, h4⟩, h5⟩ := (hinf.sdiff (hE.image Complex.im)).nonempty
  have h6 := hD.runs_take hz h3
  rw [h4, h2, ncard_empty] at h6
  rw [← h6.eq ha] at hxa
  obtain ⟨b, hb, hbx⟩ := exists_mem_ncard_eq (hD.finite_level y) hxa
  refine ⟨⟨b, y⟩, hb, fun h => h5 ⟨_, h, rfl⟩, h3, h4.trans h2, ?_⟩
  rw [leftCount_eq]
  exact hbx

/-- The point of a drawing at the height of no event lies on a strand of the list of slices. -/
theorem IsDrawing.isPlace (hD : IsDrawing X v s t r ∅ w B S) (hz : HasEvents X v w S z)
    (hq : q ∈ S) (hne : ∀ k < w.length, (z k).im ≠ q.im) :
    IsPlace X w (storey z w.length q.im, leftCount S q) := by
  refine ⟨storey_le, (row S q.im).ncard, ?_, leftCount_lt_ncard (hD.finite_level _) hq⟩
  have h1 := hD.runs_take hz hne
  rwa [ncard_empty] at h1

/-- The colours of a strand and of the gaps on its sides. -/
def view (F : ℕ → ℕ → Prop → K) (x : ℕ × ℕ) : K × Set K :=
  (F x.1 x.2 True, {F x.1 x.2 False, F x.1 (x.2 + 1) False})

/-- A colouring of the gaps, `F k t False`, and of the strands, `F k t True`, of a list of
slices. -/
structure IsFullColouring (X : ι → Colour) (w : List (Slice ι)) (d e : ι → ℕ → K)
    (F : ℕ → ℕ → Prop → K) : Prop where
  gap : IsGapColouring X w d fun k t => F k t False
  strand : IsStrandColouring X w e fun k t => F k t True

/-- Every colouring of `w` gives a colouring of `w'` with the same colours at the discs and at the
top, such that strands related by `R` and their sides have the same colours, and every strand of
`w'` is related to one of `w`. -/
structure Carries (X : ι → Colour) (w w' : List (Slice ι)) (R : ℕ × ℕ → ℕ × ℕ → Prop) : Prop where
  exists_place : ∀ x', IsPlace X w' x' → ∃ x, IsPlace X w x ∧ R x x'
  exists_colouring : ∀ {K : Type} {d e : ι → ℕ → K} {F : ℕ → ℕ → Prop → K},
    IsFullColouring X w d e F → ∃ F', IsFullColouring X w' d e F' ∧ F' w'.length = F w.length ∧
      ∀ x x', R x x' → view F' x' = view F x

end Places

/-! ### The picture of a drawing

A drawing without lower ends, in which every disc occurs once, is a drawing of a picture. The region
on the left may be white or black, and the shadings of the discs are then those of the regions about
them. -/

section Reading

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {w : List (Slice ι)} {S : Set ℂ} {r s t : ℝ}
  {A B : Set ℝ}

/-- The slices of a drawing lead from its lower ends to its upper ends. -/
theorem IsDrawing.runs (h : IsDrawing X v s t r A w B S) : Runs X A.ncard w B.ncard := by
  obtain ⟨z, hz⟩ := h.exists_hasEvents
  have h1 : ∀ᶠ y in atTop, ∀ i ∈ {i | i < w.length}, (z i).im < y := by
    rw [eventually_all_finite (finite_lt_nat _)]
    exact fun i _ => eventually_gt_atTop _
  obtain ⟨y, hy, hty⟩ := (h1.and (eventually_ge_atTop t)).exists
  have h2 := h.runs_take hz fun i hi => (hy i hi).ne
  have h3 : row S y = B := ext fun a => h.above ⟨a, y⟩ hty
  rwa [storey_eq hz.im_lt le_rfl fun i hi => iff_of_true (hy i hi) hi, List.take_length, h3] at h2

/-- **Every drawing is a drawing of a picture.** The region on the left may have any shading. -/
theorem IsDrawing.exists_picture {k : ℕ} (h : IsDrawing X v s t r ∅ w B S) (hB : B.ncard = 2 * k)
    (hw : (discs w).Nodup) (hi : ∀ i, i ∈ discs w) (σ : Bool) :
    ∃ T : Picture (fun i => (shade σ (leftCount S (v i)), (X i).2)) (σ, k), T.word = w ∧
      IsDrawing (fun i => (shade σ (leftCount S (v i)), (X i).2)) v s t r ∅ w B S := by
  have h1 : IsDrawing (fun i => (shade σ (leftCount S (v i)), (X i).2)) v s t r ∅ w B S :=
    ⟨h.isClosed, h.abs_re_lt, h.below, h.above, h.events⟩
  refine ⟨⟨w, valid_iff.2 ⟨?_, fun g hg i hgi => ?_⟩, hw, hi⟩, rfl, h1⟩
  · have h2 := h1.runs
    rwa [hB, ncard_empty] at h2
  · obtain ⟨z, hz⟩ := h.exists_hasEvents
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    obtain ⟨-, h2, h3⟩ := hz.event j hj
    generalize w[j] = g at hgi h2 h3
    cases g with
    | min p => cases hgi
    | max p => cases hgi
    | disc p k =>
      cases hgi
      have h4 : v i = z j := h3.1
      exact congrArg (shade σ) (h4 ▸ h2.symm)

end Reading

/-! ### Colourings of pictures with diffeomorphic tangles

A homeomorphism that identifies the drawings of two pictures in the unit disc carries the colourings
of the first picture to colourings of the second one. -/

section PictureColours

variable {ι : Type} {K : Type*} {X : ι → Colour} {Y : Colour} {T T' : Picture X Y} {v v' : ι → ℂ}
  {ρ ρ' : ι → ℝ} {S S' : Set ℂ} {ψ : ℂ ≃ₜ ℂ} {I : Set ι} {d e : ι → ℕ → K} {c : ℕ → Prop → K}
  {h : ℂ → K} {p q : ℂ}

/-- The function of a colouring has one value on a connected set without vertices which is part of
the drawing or does not meet it. -/
theorem IsPlaneColouring.eq_of_isPreconnected (hh : IsPlaneColouring X v I S d e c h) {C : Set ℂ}
    (hC : IsPreconnected C) (hCS : C ⊆ S ∨ C ⊆ Sᶜ) (hv : ∀ i ∈ I, v i ∉ C) (hp : p ∈ C)
    (hq : q ∈ C) : h p = h q := by
  let _ : TopologicalSpace K := ⊥
  have _ : DiscreteTopology K := ⟨rfl⟩
  refine hC.constant (f := h) (fun x hx => ?_) hp hq
  refine tendsto_nhds_of_eventually_eq (x := h x) ?_
  filter_upwards [nhdsWithin_le_nhds (hh.eventually_eq x fun i hi h1 => hv i hi (h1 ▸ hx)),
    self_mem_nhdsWithin] with y h1 hy
  refine h1 ?_
  rcases hCS with hCS | hCS
  · exact iff_of_true (hCS hy) (hCS hx)
  · exact iff_of_false (hCS hy) (hCS hx)

/-- A colouring of the plane has the same value at two linked points. -/
theorem IsPlaneColouring.eq_of_areLinked (hh : IsPlaneColouring X v I S d e c h)
    (hpq : AreLinked v S p q) : h p = h q := by
  obtain ⟨C, -, h2, h3, h4, h5, h6⟩ := hpq
  exact hh.eq_of_isPreconnected h2 h3 (fun i _ => h4 i) h5 h6

/-- The strand `x` of the first drawing is seen at a point `q` outside `E` which the bijection `θ`
carries to a point at which the strand `x'` of the second drawing is seen. -/
def matchedPlace (w w' : List (Slice ι)) (S S' : Set ℂ) (z z' : ℕ → ℂ) (E : Set ℂ) (θ : ℂ ≃ ℂ)
    (x x' : ℕ × ℕ) : Prop :=
  ∃ q ∈ S \ E, (∀ k < w.length, (z k).im ≠ q.im) ∧ (∀ k < w'.length, (z' k).im ≠ (θ q).im) ∧
    x = (storey z w.length q.im, leftCount S q) ∧
    x' = (storey z' w'.length (θ q).im, leftCount S' (θ q))

/-- If the two drawings change places, so do the matched strands, for the inverse bijection. -/
theorem flip_matchedPlace {w w' : List (Slice ι)} {z z' : ℕ → ℂ} {E : Set ℂ} {θ : ℂ ≃ ℂ}
    (hmem : ∀ q, θ q ∈ S' ↔ q ∈ S) (hE : ∀ q, θ q ∈ E ↔ q ∈ E) :
    flip (matchedPlace w w' S S' z z' E θ) = matchedPlace w' w S' S z' z E θ.symm := by
  funext x' x
  refine propext ⟨?_, ?_⟩
  · rintro ⟨q, hq, h1, h2, h3, h4⟩
    refine ⟨θ q, ⟨(hmem q).2 hq.1, (hE q).not.2 hq.2⟩, h2, ?_, h4, ?_⟩
    · rwa [θ.symm_apply_apply]
    · rwa [θ.symm_apply_apply]
  · rintro ⟨q, hq, h1, h2, h3, h4⟩
    obtain ⟨q, rfl⟩ := θ.surjective q
    rw [θ.symm_apply_apply] at h2 h4
    exact ⟨q, ⟨(hmem q).1 hq.1, (hE q).not.1 hq.2⟩, h2, h1, h4, h3⟩

/-- **A bijection of the plane that carries the functions of colourings carries colourings**, if it
is a homeomorphism near all but finitely many points of the strings. -/
theorem carries_of_equiv {s t r : ℝ} {B B' : Set ℝ} {w w' : List (Slice ι)} {z z' : ℕ → ℂ}
    {E : Set ℂ} {θ : ℂ ≃ ℂ} (hD : IsDrawing X v s t r ∅ w B S) (hz : HasEvents X v w S z)
    (hD' : IsDrawing X v' s t r ∅ w' B' S') (hz' : HasEvents X v' w' S' z')
    (hmem : ∀ q, θ q ∈ S' ↔ q ∈ S) (hE : (S ∩ E).Finite) (hθ : ∀ q ∈ S \ E, map θ (𝓝 q) = 𝓝 (θ q))
    (hcol : ∀ {K : Type} {d e : ι → ℕ → K} {c : ℕ → Prop → K} {h : ℂ → K},
      IsPlaneColouring X v {i | i ∈ discs w} S d e c h →
      IsPlaneColouring X v' {i | i ∈ discs w'} S' d e c (h ∘ θ.symm)) :
    Carries X w w' (matchedPlace w w' S S' z z' E θ) where
  exists_place x' hx' := by
    have hE' : {q ∈ S | ∃ k < w.length, (z k).im = q.im}.Finite := by
      refine ((finite_lt_nat w.length).biUnion fun k _ => (hD.finite_level (z k).im).image
        fun a => (⟨a, (z k).im⟩ : ℂ)).subset ?_
      rintro q ⟨hq, k, hk, hkq⟩
      refine mem_biUnion hk ⟨q.re, ?_, Complex.ext rfl hkq⟩
      rw [mem_ofPred_eq, hkq]
      exact hq
    obtain ⟨q', hq', h1, h2, h3, h4⟩ := hD'.exists_place hz' hx' ((hE.union hE').image θ)
    obtain ⟨q, rfl⟩ := θ.surjective q'
    have hq := (hmem q).1 hq'
    have h5 : ∀ k < w.length, (z k).im ≠ q.im := fun k hk h => h1 ⟨q, Or.inr ⟨hq, k, hk, h⟩, rfl⟩
    exact ⟨_, hD.isPlace hz hq h5, q, ⟨hq, fun h => h1 ⟨q, Or.inl ⟨hq, h⟩, rfl⟩⟩, h5, h2, rfl,
      Prod.ext h3.symm h4.symm⟩
  exists_colouring {K d e F} hF := by
    obtain ⟨h, hh, hhF⟩ := exists_isPlaneColouring hD hz hF.gap hF.strand
    obtain ⟨F', hG, hT, htop', hF'⟩ := (hcol hh).exists_colouring hD' hz'
    refine ⟨F', ⟨hG, hT⟩, htop', ?_⟩
    rintro _ _ ⟨q, hq, hq1, hq2, rfl, rfl⟩
    have hq' : θ q ∈ S' := (hmem q).2 hq.1
    have h1 : rowColour F' z' w'.length S' (θ q) = rowColour F z w.length S q := by
      rw [hF' _ hq2, ← hhF q hq1, Function.comp_apply, θ.symm_apply_apply]
    rw [rowColour_eq rfl rfl (iff_of_true hq' trivial),
      rowColour_eq rfl rfl (iff_of_true hq.1 trivial)] at h1
    refine Prod.ext h1 ?_
    have h2 := hD'.sideValues_eq hz' (fun q hq => (hF' q hq).symm) hq' hq2
    rw [view, ← h2, view, ← hD.sideValues_eq hz hhF hq.1 hq1]
    ext κ
    rw [sideValues, mem_ofPred, ← hθ q hq, frequently_map]
    simp only [Function.comp_apply, θ.symm_apply_apply, hmem]
    rfl

/-- The bijection of the plane which is `ψ` on the unit disc and fixes the other points. -/
def discEquiv (ψ : ℂ ≃ₜ ℂ) (hψ : ∀ z, ψ z ∈ closedBall (0 : ℂ) 1 ↔ z ∈ closedBall (0 : ℂ) 1) :
    ℂ ≃ ℂ where
  toFun z := if ‖z‖ ≤ 1 then ψ z else z
  invFun z := if ‖z‖ ≤ 1 then ψ.symm z else z
  left_inv z := by
    simp only [mem_closedBall_zero_iff] at hψ ⊢
    by_cases hz : ‖z‖ ≤ 1
    · rw [if_pos hz, if_pos ((hψ z).2 hz), ψ.symm_apply_apply]
    · rw [if_neg hz, if_neg hz]
  right_inv z := by
    simp only [mem_closedBall_zero_iff] at hψ ⊢
    by_cases hz : ‖z‖ ≤ 1
    · rw [if_pos hz, if_pos ((hψ _).1 (by rwa [ψ.apply_symm_apply])), ψ.apply_symm_apply]
    · rw [if_neg hz, if_neg hz]

/-- Outside the open unit disc the drawings of all pictures agree. -/
theorem IsRoundDrawing.mem_iff_of_one_le (h : IsRoundDrawing T v ρ S)
    (h' : IsRoundDrawing T' v' ρ' S') {z : ℂ} (hz : 1 ≤ ‖z‖) : z ∈ S ↔ z ∈ S' := by
  have hsq : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h1 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h1
    nlinarith
  by_cases h1 : 1 / 2 ≤ z.im
  · rw [h.isDrawing.above z h1, h'.isDrawing.above z h1]
  by_cases h2 : z.im ≤ -1 / 2
  · rw [h.isDrawing.below z h2, h'.isDrawing.below z h2]
  refine iff_of_false (fun h3 => ?_) fun h3 => ?_
  · have h4 := abs_lt.1 (h.isDrawing.abs_re_lt z h3)
    nlinarith
  · have h4 := abs_lt.1 (h'.isDrawing.abs_re_lt z h3)
    nlinarith

namespace IsVertexMap

variable (hψ : IsVertexMap v S v' S' ψ) (h₀ : IsRoundDrawing T v ρ S)
  (h₁ : IsRoundDrawing T' v' ρ' S')
include hψ h₀ h₁

/-- The functions of colourings are carried along. -/
theorem isPlaneColouring (hh : IsPlaneColouring X v I S d e c h) :
    IsPlaneColouring X v' I S' d e c (h ∘ (discEquiv ψ hψ.mem_closedBall_iff).symm) := by
  have hin : ∀ z : ℂ, ‖z‖ ≤ 1 →
      (h ∘ (discEquiv ψ hψ.mem_closedBall_iff).symm) z = h (ψ.symm z) := fun z hz =>
    congrArg h (if_pos hz)
  have hout : ∀ z : ℂ, 1 ≤ ‖z‖ → (h ∘ (discEquiv ψ hψ.mem_closedBall_iff).symm) z = h z := by
    intro z hz
    rcases hz.eq_or_lt with hz1 | hz1
    · rw [hin z hz1.ge]
      exact hh.eq_of_areLinked (hψ.symm.outer z (mem_sphere_zero_iff_norm.2 hz1.symm))
    · exact congrArg h (if_neg hz1.not_ge)
  have hball : ∀ i, ‖v i‖ < 1 := fun i => mem_ball_zero_iff.1 (h₀.subset_ball i
    (mem_closedBall_self (by linarith [h₀.pos i])))
  have hball' : ∀ i, ‖v' i‖ < 1 := fun i => mem_ball_zero_iff.1 (h₁.subset_ball i
    (mem_closedBall_self (by linarith [h₁.pos i])))
  -- the values near a vertex
  have hray : ∀ i, ∀ u ∈ sphere (0 : ℂ) 1, ∀ᶠ a : ℝ in 𝓝[>] 0,
      (h ∘ (discEquiv ψ hψ.mem_closedBall_iff).symm) (v' i + a * u) = h (v i + a * u) := by
    intro i u hu
    have h1 : Tendsto (fun a : ℝ => ‖v' i + a * u‖) (𝓝[>] 0) (𝓝 ‖v' i‖) := by
      have h2 : Continuous fun a : ℝ => ‖v' i + a * u‖ := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [hψ.symm.ray i u hu, h1.eventually (eventually_le_nhds (hball' i))] with a h2 h3
    rw [hin _ h3]
    exact hh.eq_of_areLinked h2
  refine ⟨fun q hq => ?_, fun i hi => ?_, fun i hi m hm => ?_, fun i hi m hm => ?_, ?_⟩
  · have hA : ∀ᶠ z in 𝓝 q, ‖z‖ ≤ 1 → (z ∈ S' ↔ q ∈ S') → h (ψ.symm z) =
        (h ∘ (discEquiv ψ hψ.mem_closedBall_iff).symm) q := by
      rcases le_or_gt ‖q‖ 1 with h1 | h1
      · rw [hin q h1]
        have h2 : ∀ i ∈ I, v i ≠ ψ.symm q := fun i hi h3 => hq i hi (by
          rw [← hψ.vertex, h3, ψ.apply_symm_apply])
        filter_upwards [(ψ.symm.continuous.tendsto q).eventually (hh.eventually_eq _ h2)]
          with z h3 h4 h5
        refine h3 ?_
        rwa [← hψ.symm.mem_iff z (mem_closedBall_zero_iff.2 h4),
          ← hψ.symm.mem_iff q (mem_closedBall_zero_iff.2 h1)]
      · filter_upwards [continuous_norm.continuousAt.eventually (eventually_gt_nhds h1)]
          with z h2 h3
        exact absurd h3 h2.not_ge
    have hB : ∀ᶠ z in 𝓝 q, 1 ≤ ‖z‖ → (z ∈ S' ↔ q ∈ S') → h z =
        (h ∘ (discEquiv ψ hψ.mem_closedBall_iff).symm) q := by
      rcases le_or_gt 1 ‖q‖ with h1 | h1
      · rw [hout q h1]
        filter_upwards [hh.eventually_eq q fun i hi h2 => (hball i).not_ge (h2 ▸ h1)]
          with z h2 h3 h4
        refine h2 ?_
        rwa [h₀.mem_iff_of_one_le h₁ h3, h₀.mem_iff_of_one_le h₁ h1]
      · filter_upwards [continuous_norm.continuousAt.eventually (eventually_lt_nhds h1)]
          with z h2 h3
        exact absurd h3 h2.not_ge
    filter_upwards [hA, hB] with z h1 h2 h3
    rcases le_total ‖z‖ 1 with h4 | h4
    · rw [hin z h4, h1 h4 h3]
    · rw [hout z h4, h2 h4 h3]
  · filter_upwards [hray i (-Complex.I) (by simp), hh.below i hi] with a h1 h2
    rwa [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, h2] at h1
  · filter_upwards [hray i (gapDir (2 * (X i).2) m) (mem_sphere_zero_iff_norm.2
      (Complex.norm_exp_ofReal_mul_I _)), hh.gap i hi m hm] with a h1 h2
    rw [h1, h2]
  · filter_upwards [hray i (markDir (2 * (X i).2) m) (mem_sphere_zero_iff_norm.2
      (Complex.norm_exp_ofReal_mul_I _)), hh.mark i hi m hm] with a h1 h2
    rw [h1, h2]
  · filter_upwards [hh.top, eventually_ge_atTop 1] with y h1 h2 a
    have h3 : ∀ a : ℝ, 1 ≤ ‖(⟨a, y⟩ : ℂ)‖ := fun a =>
      h2.trans ((le_abs_self y).trans (Complex.abs_im_le_norm ⟨a, y⟩))
    have h4 : row S y = row S' y := ext fun a => h₀.mem_iff_of_one_le h₁ (h3 a)
    have h5 : leftCount S ⟨a, y⟩ = leftCount S' ⟨a, y⟩ := by
      rw [leftCount_eq, leftCount_eq]
      exact congrArg (fun R => (R ∩ Iio a).ncard) h4
    have h6 : ((⟨a, y⟩ : ℂ) ∈ S) = ((⟨a, y⟩ : ℂ) ∈ S') := congrArg (a ∈ ·) h4
    rw [hout _ (h3 a), h1, h5, h6]

omit h₀ h₁ in
/-- The bijection `discEquiv` is the homeomorphism `ψ` on the closed unit disc. -/
theorem discEquiv_of_le {q : ℂ} (hq : ‖q‖ ≤ 1) : discEquiv ψ hψ.mem_closedBall_iff q = ψ q :=
  if_pos hq

omit h₀ h₁ in
/-- The bijection `discEquiv` fixes every point outside the closed unit disc. -/
theorem discEquiv_of_lt {q : ℂ} (hq : 1 < ‖q‖) : discEquiv ψ hψ.mem_closedBall_iff q = q :=
  if_neg hq.not_ge

/-- The bijection `discEquiv` carries the first drawing onto the second one. -/
theorem discEquiv_mem_iff (q : ℂ) : discEquiv ψ hψ.mem_closedBall_iff q ∈ S' ↔ q ∈ S := by
  rcases le_or_gt ‖q‖ 1 with hq | hq
  · rw [hψ.discEquiv_of_le hq, hψ.mem_iff q (mem_closedBall_zero_iff.2 hq)]
  · rw [hψ.discEquiv_of_lt hq, h₀.mem_iff_of_one_le h₁ hq.le]

/-- Colourings are carried along. -/
theorem carries {z z' : ℕ → ℂ} (hz : HasEvents X v T.word S z)
    (hz' : HasEvents X v' T'.word S' z') :
    Carries X T.word T'.word (matchedPlace T.word T'.word S S' z z' (sphere (0 : ℂ) 1)
      (discEquiv ψ hψ.mem_closedBall_iff)) := by
  refine carries_of_equiv h₀.isDrawing hz h₁.isDrawing hz' (hψ.discEquiv_mem_iff h₀ h₁) ?_
    (fun q hq => ?_) fun hh => ?_
  · -- a drawing meets the unit circle in finitely many points
    refine Finite.of_finite_image (f := Complex.re) ((finite_ends (2 * Y.2)).subset ?_)
      fun a ha b hb hab => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ((h₀.mem_iff_of_mem_sphere hq.2).1 hq.1).2
    · have h1 := ((h₀.mem_iff_of_mem_sphere ha.2).1 ha.1).1
      have h2 := ((h₀.mem_iff_of_mem_sphere hb.2).1 hb.1).1
      have h3 := Complex.sq_norm a
      have h4 := Complex.sq_norm b
      rw [mem_sphere_zero_iff_norm.1 ha.2, Complex.normSq_apply, hab] at h3
      rw [mem_sphere_zero_iff_norm.1 hb.2, Complex.normSq_apply] at h4
      refine Complex.ext hab ?_
      nlinarith
  · rcases lt_or_gt_of_ne fun h => hq.2 (mem_sphere_zero_iff_norm.2 h) with h1 | h1
    · rw [hψ.discEquiv_of_le h1.le, ← ψ.map_nhds_eq]
      exact map_congr ((continuous_norm.continuousAt.eventually (eventually_lt_nhds h1)).mono
        fun p hp => hψ.discEquiv_of_le (le_of_lt hp))
    · rw [hψ.discEquiv_of_lt h1]
      exact (map_congr ((continuous_norm.continuousAt.eventually (eventually_gt_nhds h1)).mono
        fun p hp => hψ.discEquiv_of_lt hp)).trans map_id
  · have h1 : {i | i ∈ discs T.word} = {i | i ∈ discs T'.word} :=
      ext fun i => iff_of_true (T.mem i) (T'.mem i)
    rw [← h1]
    exact hψ.isPlaneColouring h₀ h₁ hh

end IsVertexMap

/-- **Colourings of pictures with diffeomorphic tangles** correspond to each other, strand by
strand. -/
theorem IsPictureMap.exists_carries {φ : ℂ ≃ₜ ℂ} (hφ : IsPictureMap v ρ S v' ρ' S' φ)
    (h₀ : IsRoundDrawing T v ρ S) (h₁ : IsRoundDrawing T' v' ρ' S') :
    ∃ R, Carries X T.word T'.word R ∧ Carries X T'.word T.word (flip R) := by
  obtain ⟨ψ, hψ⟩ := hφ.exists_isVertexMap h₀ h₁
  obtain ⟨z, hz⟩ := h₀.isDrawing.exists_hasEvents
  obtain ⟨z', hz'⟩ := h₁.isDrawing.exists_hasEvents
  refine ⟨_, hψ.carries h₀ h₁ hz hz', ?_⟩
  rw [flip_matchedPlace (hψ.discEquiv_mem_iff h₀ h₁) fun q => ?_]
  · exact hψ.symm.carries h₁ h₀ hz' hz
  · rcases le_or_gt ‖q‖ 1 with hq | hq
    · rw [hψ.discEquiv_of_le hq, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
        norm_eq_one_iff]
      ext p
      rw [ψ.image_eq_preimage_symm, mem_preimage, ← hψ.mem_closedBall_iff, ψ.apply_symm_apply]
    · rw [hψ.discEquiv_of_lt hq]

end PictureColours

end FurtherNotions.PlanarIsotopy
