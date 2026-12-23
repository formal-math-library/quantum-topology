import Canon.Lemmas.Bordism.Higher.BoxImage
import Canon.Lemmas.HigherFusion.Ribbon.Examples.SliceInvariance

/-!
# The count at all heights in intervals and at all parameters

The weighted count of the strands over a point of a gap, at a height in an interval of the last
direction, is constant along preconnected families of points, heights and parameters, and so it
depends only on the gap.

## Main definitions

* `HigherFusion.Cell.InGap`, `HigherFusion.Cell.gapCentre`: the gaps and their centres.
* `HigherFusion.Cell.InRect`, `HigherFusion.Cell.rectWeight`: the rectangles between intervals.
* `HigherFusion.TubeMap.flux`: the count over the centre of a gap in a rectangle.

## Main results

* `HigherFusion.TubeMap.sliceCount_eq_centre`: with a weight that is constant near the heights in
  the intervals, the count depends only on the gap and the interval.
* `HigherFusion.TubeMap.sliceCount_rectWeight_eq_flux`: it is the count over every point of the
  gap, at every height in an interval and every parameter.
-/

open Set Filter Topology HigherBord

noncomputable section

namespace HigherFusion

namespace Cell

variable (J : Cell)

/-- The indices of a point of the grid of the intervals of the first two directions. -/
abbrev GridPoint : Type := ∀ i : Fin 2, Fin (J.len i.castSucc + 1)

/-- The indices of a gap between the intervals of the first two directions. -/
abbrev GapIndex : Type := ∀ i : Fin 2, Fin (J.len i.castSucc)

/-- The horizontal point lies in the gap with index `q`. -/
def InGap (q : J.GapIndex) (c : Fin 2 → ℝ) (s : ExtSimplex J.dim) : Prop :=
  ∀ i : Fin 2, (J.I i.castSucc).b (q i).castSucc s < c i ∧ c i < (J.I i.castSucc).a (q i).succ s

/-- The centre of a gap. -/
def gapCentre (q : J.GapIndex) (s : ExtSimplex J.dim) : Fin 2 → ℝ := fun i =>
  ((J.I i.castSucc).b (q i).castSucc s + (J.I i.castSucc).a (q i).succ s) / 2

/-- The middle of an interval of the last direction. -/
def slabHeight (j : Fin (J.len 2 + 1)) (s : ExtSimplex J.dim) : ℝ :=
  ((J.I 2).a j s + (J.I 2).b j s) / 2

/-- The point lies in the rectangle between two points of the grid. -/
def InRect (P Q : J.GridPoint) (y : SpacePoint J.dim) : Prop :=
  ∀ i : Fin 2, (J.I i.castSucc).b (P i) y.2 < y.1 i.castSucc ∧
    y.1 i.castSucc < (J.I i.castSucc).a (Q i) y.2

/-- The weight one in the rectangle between two points of the grid and zero elsewhere. -/
def rectWeight (P Q : J.GridPoint) : SpacePoint J.dim → ℤ :=
  {y | J.InRect P Q y}.indicator 1

variable {J}

/-- The centre of a gap lies in it. -/
theorem inGap_gapCentre (q : J.GapIndex) (s : ExtSimplex J.dim) :
    J.InGap q (J.gapCentre q s) s := fun i => by
  have := J.separated i.castSucc (Fin.castSucc_lt_succ (i := q i)) s
  constructor <;> (simp only [gapCentre]; linarith)

/-- A gap avoids the intervals. -/
theorem InGap.gapFree {q : J.GapIndex} {c : Fin 2 → ℝ} {s : ExtSimplex J.dim}
    (h : J.InGap q c s) : J.GapFree c s := fun i j => by
  rcases le_or_gt j (q i).castSucc with hj | hj
  · exact Or.inr (((J.I i.castSucc).b_mono _ _ hj s).trans_lt (h i).1)
  · exact Or.inl ((h i).2.trans_le
      ((J.I i.castSucc).a_mono _ _ (Fin.castSucc_lt_iff_succ_le.1 hj) s))

/-- The middle of an interval is an inner height in an interval. -/
theorem innerHeight_slabHeight (j : Fin (J.len 2 + 1)) (s : ExtSimplex J.dim) :
    J.InnerHeight (J.slabHeight j s) s := by
  have h := (J.I 2).lt j s
  exact ⟨((J.I 2).a_mono _ _ (Fin.zero_le j) s).trans_lt (by simp only [slabHeight]; linarith),
    lt_of_lt_of_le (by simp only [slabHeight]; linarith) ((J.I 2).b_mono _ _ (Fin.le_last j) s)⟩

/-- The middle of an interval lies in it. -/
theorem inSlab_slabHeight (j : Fin (J.len 2 + 1)) (s : ExtSimplex J.dim) :
    (J.I 2).a j s ≤ J.slabHeight j s ∧ J.slabHeight j s ≤ (J.I 2).b j s := by
  have h := (J.I 2).lt j s
  constructor <;> (simp only [slabHeight]; linarith)

/-- The middles of the intervals increase. -/
theorem slabHeight_mono {j j' : Fin (J.len 2 + 1)} (h : j ≤ j') (s : ExtSimplex J.dim) :
    J.slabHeight j s ≤ J.slabHeight j' s := by
  have h1 := (J.I 2).a_mono _ _ h s
  have h2 := (J.I 2).b_mono _ _ h s
  simp only [slabHeight]
  linarith

/-- On the strand region membership in a rectangle is locally constant. -/
theorem rectWeight_eventuallyEq (P Q : J.GridPoint) {y : SpacePoint J.dim}
    (hy : y ∈ J.tubeSpace) : J.rectWeight P Q =ᶠ[𝓝 y] fun _ => J.rectWeight P Q y := by
  have hnot : ∀ i : Fin 2, ¬ J.InSlab i.castSucc y := fun i => by
    fin_cases i
    · exact hy.2.1
    · exact hy.2.2
  have hb : ∀ (i : Fin 2) j, Continuous fun z : SpacePoint J.dim => (J.I i.castSucc).b j z.2 :=
    fun i j => (continuous_of_isSmooth ((J.I i.castSucc).smooth_b j)).comp continuous_snd
  have ha : ∀ (i : Fin 2) j, Continuous fun z : SpacePoint J.dim => (J.I i.castSucc).a j z.2 :=
    fun i j => (continuous_of_isSmooth ((J.I i.castSucc).smooth_a j)).comp continuous_snd
  have hc : ∀ i : Fin 2, Continuous fun z : SpacePoint J.dim => z.1 i.castSucc := fun i =>
    (continuous_apply _).comp continuous_fst
  by_cases hR : J.InRect P Q y
  · have : ∀ᶠ z in 𝓝 y, J.InRect P Q z := eventually_all.2 fun i =>
      ((hb i _).continuousAt.eventually_lt (hc i).continuousAt (hR i).1).and
        ((hc i).continuousAt.eventually_lt (ha i _).continuousAt (hR i).2)
    exact this.mono fun z hz => by simp [rectWeight, Set.indicator, hz, hR]
  · have : ∀ᶠ z in 𝓝 y, ¬ J.InRect P Q z := by
      obtain ⟨i, hi⟩ := not_forall.1 hR
      rcases not_and_or.1 hi with h | h
      · have hlt : y.1 i.castSucc < (J.I i.castSucc).a (P i) y.2 :=
          not_le.1 fun h' => hnot i ⟨P i, h', not_lt.1 h⟩
        exact ((hc i).continuousAt.eventually_lt (ha i _).continuousAt hlt).mono fun z hz hzR =>
          lt_irrefl _ (((hzR i).1.trans hz).trans ((J.I i.castSucc).lt (P i) z.2))
      · have hlt : (J.I i.castSucc).b (Q i) y.2 < y.1 i.castSucc :=
          not_le.1 fun h' => hnot i ⟨Q i, not_lt.1 h, h'⟩
        exact ((hb i _).continuousAt.eventually_lt (hc i).continuousAt hlt).mono fun z hz hzR =>
          lt_irrefl _ (((hzR i).2.trans ((J.I i.castSucc).lt (Q i) z.2)).trans hz)
    exact this.mono fun z hz => by simp [rectWeight, Set.indicator, hz, hR]

/-- The weight of a rectangle cut in two is the sum of the weights of the parts. -/
theorem rectWeight_split (P Q : J.GridPoint) (i : Fin 2) (k : Fin (J.len i.castSucc + 1))
    (hP : P i ≤ k) (hQ : k ≤ Q i) {y : SpacePoint J.dim} (hy : y ∈ J.tubeSpace) :
    J.rectWeight P Q y =
      J.rectWeight P (Function.update Q i k) y + J.rectWeight (Function.update P i k) Q y := by
  classical
  have hnot : ¬ J.InSlab i.castSucc y := by
    fin_cases i
    · exact hy.2.1
    · exact hy.2.2
  have hk : y.1 i.castSucc < (J.I i.castSucc).a k y.2 ∨
      (J.I i.castSucc).b k y.2 < y.1 i.castSucc := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact hnot ⟨k, h⟩
  have hlt := (J.I i.castSucc).lt k y.2
  have hleft : J.InRect P (Function.update Q i k) y ↔
      J.InRect P Q y ∧ y.1 i.castSucc < (J.I i.castSucc).a k y.2 := by
    refine ⟨fun h => ⟨fun j => ?_, by simpa using (h i).2⟩, fun h j => ?_⟩
    · refine ⟨(h j).1, ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · exact (h j).2.trans_le (by simpa using (J.I j.castSucc).a_mono _ _ hQ y.2)
      · simpa [Function.update_of_ne hj] using (h j).2
    · rcases eq_or_ne j i with rfl | hj
      · exact ⟨(h.1 j).1, by simpa using h.2⟩
      · simpa [Function.update_of_ne hj] using h.1 j
  have hright : J.InRect (Function.update P i k) Q y ↔
      J.InRect P Q y ∧ (J.I i.castSucc).b k y.2 < y.1 i.castSucc := by
    refine ⟨fun h => ⟨fun j => ?_, by simpa using (h i).1⟩, fun h j => ?_⟩
    · refine ⟨?_, (h j).2⟩
      rcases eq_or_ne j i with rfl | hj
      · exact lt_of_le_of_lt (by simpa using (J.I j.castSucc).b_mono _ _ hP y.2) (h j).1
      · simpa [Function.update_of_ne hj] using (h j).1
    · rcases eq_or_ne j i with rfl | hj
      · exact ⟨by simpa using h.2, (h.1 j).2⟩
      · simpa [Function.update_of_ne hj] using h.1 j
  simp only [rectWeight, Set.indicator, Set.mem_ofPred_eq, hleft, hright, Pi.one_apply]
  rcases hk with hk | hk
  · have : ¬ (J.I i.castSucc).b k y.2 < y.1 i.castSucc := not_lt.2 (hk.trans hlt).le
    simp [hk, this]
  · have : ¬ y.1 i.castSucc < (J.I i.castSucc).a k y.2 := not_lt.2 (hlt.trans hk).le
    simp [hk, this]

/-- A degenerate rectangle is empty. -/
theorem rectWeight_eq_zero (P Q : J.GridPoint) (i : Fin 2) (h : Q i ≤ P i)
    (y : SpacePoint J.dim) : J.rectWeight P Q y = 0 :=
  Set.indicator_of_notMem (fun hR : J.InRect P Q y => lt_irrefl _
    (((hR i).1.trans (hR i).2).trans_le
      (((J.I i.castSucc).a_mono _ _ h y.2).trans ((J.I i.castSucc).lt _ y.2).le))) _

end Cell

namespace TubeMap

variable {J K : Cell} (f : TubeMap J K) {W : SpacePoint J.dim → ℤ}

/-- The strands at a height in an interval lie at heights in intervals. -/
theorem inSlab_of_mem_fibre {c : Fin 2 → ℝ} {z : ℝ} {s : ExtSimplex J.dim} (j : Fin (J.len 2 + 1))
    (hj : (J.I 2).a j s ≤ z ∧ z ≤ (J.I 2).b j s)
    {v : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)}
    (hv : v ∈ fibreIn f.sliceMap f.sliceSet (c, z, s.1)) : J.InSlab 2 (slicePoint v) := by
  refine ⟨j, ?_⟩
  have h2 : v.2 = (z, s.1) := congrArg Prod.snd hv.2
  rw [show v = (v.1, z, s.1) from Prod.ext rfl h2, slicePoint_val]
  simpa only [show (2 : Fin 3) = Fin.last 2 from rfl, Fin.snoc_last] using hj

/-- At a height in an interval all strands cross. -/
theorem regular_of_inSlab {c : Fin 2 → ℝ} {z : ℝ} {s : ExtSimplex J.dim} (j : Fin (J.len 2 + 1))
    (hj : (J.I 2).a j s ≤ z ∧ z ≤ (J.I 2).b j s)
    {v : (Fin 2 → ℝ) × ℝ × (Fin (J.dim + 1) → ℝ)}
    (hv : v ∈ fibreIn f.sliceMap f.sliceSet (c, z, s.1)) :
    (f.horizontalJac (slicePoint v)).det ≠ 0 :=
  f.det_horizontalJac_ne_zero hv.1 (f.inSlab_of_mem_fibre j hj hv)

/-- Along a preconnected family of points of gaps and inner heights in intervals the count is
constant. -/
theorem sliceCount_eq_of_isPreconnected {S : Set ((Fin 2 → ℝ) × ℝ × ExtSimplex J.dim)}
    (hS : IsPreconnected S)
    (hc : ∀ q ∈ S, K.GapFree q.1 (ExtSimplex.map f.param q.2.2))
    (hz : ∀ q ∈ S, J.InnerHeight q.2.1 q.2.2)
    (hs : ∀ q ∈ S, ∃ j, (J.I 2).a j q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ (J.I 2).b j q.2.2)
    (hW : ∀ x ∈ f.U, J.InSlab 2 x → W =ᶠ[𝓝 x] fun _ => W x) {q q'} (hq : q ∈ S) (hq' : q' ∈ S) :
    f.sliceCount W (q.1, q.2.1, q.2.2.1) = f.sliceCount W (q'.1, q'.2.1, q'.2.2.1) := by
  refine hS.induction₂
    (fun a b => f.sliceCount W (a.1, a.2.1, a.2.2.1) = f.sliceCount W (b.1, b.2.1, b.2.2.1))
    (fun a ha => ?_) (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hq hq'
  obtain ⟨j, hj⟩ := hs a ha
  have hcont : Continuous fun b : (Fin 2 → ℝ) × ℝ × ExtSimplex J.dim => (b.1, b.2.1, b.2.2.1) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact ((hcont.continuousAt.eventually (f.eventually_sliceCount_eq (hc a ha) (hz a ha)
    (fun v hv => f.regular_of_inSlab j hj hv)
    fun v hv => hW _ hv.1 (f.inSlab_of_mem_fibre j hj hv))).filter_mono nhdsWithin_le_nhds).mono
      fun _ hb => hb.symm

/-- The signed count of the strands over the centre of a gap of `K` in a rectangle of `J`. -/
def flux (q : K.GapIndex) (P Q : J.GridPoint) : ℤ :=
  f.sliceCount (J.rectWeight P Q)
    (K.gapCentre q (ExtSimplex.map f.param (ExtSimplex.vertex 0)),
      J.slabHeight 0 (ExtSimplex.vertex 0), (ExtSimplex.vertex 0 : ExtSimplex J.dim).1)

/-- With a weight that is locally constant at the heights in the intervals, the count over any
point of a gap, at any inner height in an interval and at any parameter, is the count over the
centre at the middle of the interval at the first vertex. -/
theorem sliceCount_eq_centre (q : K.GapIndex)
    (hW : ∀ x ∈ f.U, J.InSlab 2 x → W =ᶠ[𝓝 x] fun _ => W x) {c : Fin 2 → ℝ}
    {z : ℝ} {s : ExtSimplex J.dim} (hc : K.InGap q c (ExtSimplex.map f.param s))
    (hz : J.InnerHeight z s) {j : Fin (J.len 2 + 1)}
    (hj : (J.I 2).a j s ≤ z ∧ z ≤ (J.I 2).b j s) :
    f.sliceCount W (c, z, s.1) = f.sliceCount W
      (K.gapCentre q (ExtSimplex.map f.param (ExtSimplex.vertex 0)),
        J.slabHeight j (ExtSimplex.vertex 0), (ExtSimplex.vertex 0 : ExtSimplex J.dim).1) := by
  set c₀ : ExtSimplex J.dim → Fin 2 → ℝ := fun t => K.gapCentre q (ExtSimplex.map f.param t)
  -- to the centre of the gap
  have h1 : f.sliceCount W (c, z, s.1) = f.sliceCount W (c₀ s, z, s.1) := by
    refine f.sliceCount_eq_of_isPreconnected (S := (fun c' => (c', z, s)) ''
      {c' | K.InGap q c' (ExtSimplex.map f.param s)})
      ((Convex.isPreconnected ?_).image _ (by fun_prop)) ?_ ?_ ?_ hW ⟨c, hc, rfl⟩
        ⟨c₀ s, Cell.inGap_gapCentre q _, rfl⟩
    · refine fun a ha b hb u v hu hv huv i => ?_
      have := (convex_Ioo ((K.I i.castSucc).b (q i).castSucc (ExtSimplex.map f.param s))
        ((K.I i.castSucc).a (q i).succ (ExtSimplex.map f.param s))) (ha i) (hb i) hu hv huv
      exact this
    all_goals rintro _ ⟨c', hc', rfl⟩
    · exact Cell.InGap.gapFree hc'
    · exact hz
    · exact ⟨j, hj⟩
  -- to the middle of the interval
  have h2 : f.sliceCount W (c₀ s, z, s.1) = f.sliceCount W (c₀ s, J.slabHeight j s, s.1) := by
    refine f.sliceCount_eq_of_isPreconnected (S := (fun w => (c₀ s, w, s)) ''
      uIcc z (J.slabHeight j s)) (isPreconnected_uIcc.image _ (by fun_prop)) ?_ ?_ ?_ hW
        ⟨z, left_mem_uIcc, rfl⟩ ⟨_, right_mem_uIcc, rfl⟩
    all_goals rintro _ ⟨w, hw, rfl⟩
    · exact (Cell.inGap_gapCentre q _).gapFree
    · exact (ordConnected_Ioo (a := (J.I 2).a 0 s) (b := (J.I 2).b (Fin.last _) s)).uIcc_subset
        hz (Cell.innerHeight_slabHeight j s) hw
    · exact ⟨j, (ordConnected_Icc (a := (J.I 2).a j s) (b := (J.I 2).b j s)).uIcc_subset
        hj (Cell.inSlab_slabHeight j s) hw⟩
  -- to the first vertex
  have := ExtSimplex.preconnectedSpace J.dim
  have hcen : Continuous fun t : ExtSimplex J.dim => (c₀ t, J.slabHeight j t, t) := by
    refine (continuous_pi fun i => ?_).prodMk (Continuous.prodMk ?_ continuous_id)
    · exact (((Cell.continuous_of_isSmooth ((K.I i.castSucc).smooth_b _)).comp
        (ExtSimplex.continuous_map _)).add ((Cell.continuous_of_isSmooth
          ((K.I i.castSucc).smooth_a _)).comp (ExtSimplex.continuous_map _))).div_const _
    · exact ((Cell.continuous_of_isSmooth ((J.I 2).smooth_a _)).add
        (Cell.continuous_of_isSmooth ((J.I 2).smooth_b _))).div_const _
  rw [h1, h2]
  refine f.sliceCount_eq_of_isPreconnected (S := range fun t => (c₀ t, J.slabHeight j t, t))
    (isPreconnected_range hcen) ?_ ?_ ?_ hW ⟨s, rfl⟩ ⟨ExtSimplex.vertex 0, rfl⟩
  all_goals rintro _ ⟨t, rfl⟩
  · exact (Cell.inGap_gapCentre q _).gapFree
  · exact Cell.innerHeight_slabHeight j t
  · exact ⟨j, Cell.inSlab_slabHeight j t⟩

/-- The count over any point of a gap, at any inner height in an interval and at any parameter,
is the flux. -/
theorem sliceCount_rectWeight_eq_flux (q : K.GapIndex) (P Q : J.GridPoint) {c : Fin 2 → ℝ}
    {z : ℝ} {s : ExtSimplex J.dim} (hc : K.InGap q c (ExtSimplex.map f.param s))
    (hz : J.InnerHeight z s) {j : Fin (J.len 2 + 1)}
    (hj : (J.I 2).a j s ≤ z ∧ z ≤ (J.I 2).b j s) :
    f.sliceCount (J.rectWeight P Q) (c, z, s.1) = f.flux q P Q := by
  have hW : ∀ x ∈ f.U, J.rectWeight P Q =ᶠ[𝓝 x] fun _ => J.rectWeight P Q x := fun x hx =>
    Cell.rectWeight_eventuallyEq P Q (f.subset hx)
  rw [f.sliceCount_eq_centre q (fun x hx _ => hW x hx) hc hz hj]
  exact (f.sliceCount_eq_of_le (Cell.inGap_gapCentre q _).gapFree
    (Cell.innerHeight_slabHeight 0 _) (Cell.innerHeight_slabHeight j _)
    (Cell.slabHeight_mono (Fin.zero_le j) _)
    (fun v hv => f.regular_of_inSlab 0 (Cell.inSlab_slabHeight 0 _) hv)
    (fun v hv => f.regular_of_inSlab j (Cell.inSlab_slabHeight j _) hv) hW).symm

end TubeMap

end HigherFusion
