/-
The lattice subdivision of a finite complex and its secant maps.
-/
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Secant
import Canon.Published2.SecantMap

/-!
# Secant maps and the lattice subdivision

`Canon.secantMap K e n u` is the mean of the values of `u` at the lattice points to which a point of
the complex `K` rounds.  The sets of lattice points to which one point rounds are the faces of a
subdivision of `K`, and the mean is the secant map of `u` on this subdivision.

## Main definition

* `Published2.Links.SecantMap.latticeSubdivision`: the lattice subdivision.

## Main results

* `Published2.Links.SecantMap.isSubdivision_latticeSubdivision`
* `Published2.Links.SecantMap.secantMap_eq`: the secant maps agree on the complex.
* `Published2.Links.SecantMap.secantMap_of_notMem`: off the complex the mean is `u 0`.
-/

open Set Geometry Canon

namespace Published2.Links.SecantMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {N n : ℕ} {e : Fin N → E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Barycentric coordinates -/

/-- On a face the barycentric coordinates are affine. -/
theorem bary_sum {s : Finset E} (hs : s ∈ K.faces) {ι : Type*} {r : Finset ι} {g : ι → E}
    (hr : ∀ j ∈ r, g j ∈ convexHull ℝ (s : Set E)) {w : ι → ℝ} (h0 : ∀ j ∈ r, 0 ≤ w j)
    (h1 : ∑ j ∈ r, w j = 1) (y : E) :
    bary K y (∑ j ∈ r, w j • g j) = ∑ j ∈ r, w j * bary K y (g j) := by
  classical
  have hx : ∑ j ∈ r, w j • g j = ∑ v ∈ s, (∑ j ∈ r, w j * bary K v (g j)) • v := by
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.smul_sum, (bary_spec hs (hr j hj)).2.2.2]
  rw [hx, bary_eq hs (fun v _ => Finset.sum_nonneg fun j hj =>
    mul_nonneg (h0 j hj) ((bary_spec hs (hr j hj)).1 v))]
  · split_ifs with hy
    · rfl
    · exact (Finset.sum_eq_zero fun j hj => by
        rw [(bary_spec hs (hr j hj)).2.1 y hy, mul_zero]).symm
  · rw [Finset.sum_comm, ← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum, (bary_spec hs (hr j hj)).2.2.1, mul_one]

/-- On a face the cumulative coordinates are affine. -/
theorem cumulativeBary_sum {s : Finset E} (hs : s ∈ K.faces) {ι : Type*} {r : Finset ι} {g : ι → E}
    (hr : ∀ j ∈ r, g j ∈ convexHull ℝ (s : Set E)) {w : ι → ℝ} (h0 : ∀ j ∈ r, 0 ≤ w j)
    (h1 : ∑ j ∈ r, w j = 1) (k : ℕ) :
    cumulativeBary K e k (∑ j ∈ r, w j • g j) = ∑ j ∈ r, w j * cumulativeBary K e k (g j) := by
  simp only [cumulativeBary, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact bary_sum hs hr h0 h1 _
  · simp

/-- The barycentric coordinates of a vertex. -/
theorem bary_vertex [DecidableEq E] {v : E} (hv : {v} ∈ K.faces) (y : E) :
    bary K y v = if y = v then 1 else 0 := by
  have h := bary_eq hv (w := fun _ => 1) (fun _ _ => zero_le_one) (Finset.sum_singleton _ _) y
  simp only [Finset.sum_singleton, one_smul, Finset.mem_singleton] at h
  convert h

variable (he : IsVertexNumbering K e) (hn : 0 < n)

include he hn in
/-- The barycentric coordinates of a rounded point are the rounded weights. -/
theorem bary_roundedPoint {x : E} (hx : x ∈ K.space) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (i : Fin N) :
    bary K (e i) (roundedPoint K e n x t) = roundedWeight K e n x t i := by
  classical
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  have hz : ∀ j ∈ Finset.univ, j ∉ Finset.univ.filter (fun j => e j ∈ s) →
      roundedWeight K e n x t j = 0 := fun j _ hj =>
    roundedWeight_eq_zero hs hxs fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
  have hmem : ∀ j ∈ Finset.univ.filter (fun j => e j ∈ s), e j ∈ s := fun j hj =>
    (Finset.mem_filter.1 hj).2
  rw [roundedPoint, ← Finset.sum_subset (Finset.filter_subset (fun j => e j ∈ s) _) fun j hj hj' =>
    by rw [hz j hj hj', zero_smul], bary_sum hs (fun j hj => subset_convexHull ℝ _ (hmem j hj))
      (fun j _ => roundedWeight_nonneg hx j)
      (by rw [Finset.sum_subset (Finset.filter_subset _ _) hz, sum_roundedWeight he hn hx ht])]
  rw [Finset.sum_congr rfl fun j hj => by
    rw [bary_vertex (K.down_closed hs (Finset.singleton_subset_iff.2 (hmem j hj))
      (Finset.singleton_nonempty _)), he.injective.eq_iff], Finset.sum_subset
        (Finset.filter_subset _ _) fun j hj hj' => by rw [hz j hj hj', zero_mul]]
  simp

include he hn in
/-- The cumulative coordinates of a rounded point are rounded. -/
theorem cumulativeBary_roundedPoint {x : E} (hx : x ∈ K.space) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    {k : ℕ} (hk : k ≤ N) :
    n * cumulativeBary K e k (roundedPoint K e n x t) = ⌊n * cumulativeBary K e k x + t⌋ := by
  induction hk using Nat.decreasingInduction with
  | self => simp [cumulativeBary_eq_zero, Int.floor_eq_zero_iff.2 ht]
  | of_succ k hk ih =>
    have h1 := cumulativeBary_eq_add (K := K) (e := e) (x := roundedPoint K e n x t) ⟨k, hk⟩
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only at h1
    rw [h1, mul_add, ih, bary_roundedPoint he hn hx ht, roundedWeight, mul_div_cancel₀ _ hn']
    ring

/-- Off the space the barycentric coordinates vanish. -/
theorem bary_of_notMem {x : E} (hx : x ∉ K.space) (v : E) : bary K v x = 0 :=
  dif_neg fun ⟨p, hp, h0, h1, h⟩ => hx (K.convexHull_subset_space hp
    (Finset.mem_convexHull'.2 ⟨p.2, fun y hy => (h0 y hy).le, h1, h⟩))

/-- The map which is affine on every face and has given values at the vertices is the secant map of
the complex. -/
theorem vertexMap_eq_secantMap (u : E → F) : vertexMap K u = Published2.secantMap K u := by
  classical
  funext x
  by_cases hx : ∃ s ∈ K.faces, ∃ w : E → ℝ,
    (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x
  · obtain ⟨h0, h1, h⟩ := hx.choose_spec.2.choose_spec
    rw [Published2.secantMap, dif_pos hx, vertexMap_eq_sum hx.choose_spec.1
      (Finset.mem_convexHull'.2 ⟨_, h0, h1, h⟩)]
    refine Finset.sum_congr rfl fun v hv => ?_
    conv_lhs => rw [← h, bary_eq hx.choose_spec.1 h0 h1, if_pos hv]
  · rw [Published2.secantMap, dif_neg hx, vertexMap]
    have hx' : x ∉ K.space := fun h => by
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 h
      exact hx ⟨s, hs, Finset.mem_convexHull'.1 hxs⟩
    simp [bary_of_notMem hx']

/-! ### Convex combinations of rounded points -/

/-- A mean of the roundings of one number under several shifts, itself shifted and rounded. -/
theorem floor_sum_add_eq {ι : Type*} {r : Finset ι} {w τ : ι → ℝ} (h0 : ∀ v ∈ r, 0 ≤ w v)
    (h1 : ∑ v ∈ r, w v = 1) (hτ : ∀ v ∈ r, τ v ∈ Ico (0 : ℝ) 1) {v₀ : ι} (hv₀ : v₀ ∈ r) (a : ℝ)
    {t : ℝ} (ht : t ∈ Ico (∑ v ∈ r with τ v < τ v₀, w v) (∑ v ∈ r with τ v < τ v₀, w v + w v₀)) :
    ⌊∑ v ∈ r, w v * (⌊a + τ v⌋ : ℝ) + t⌋ = ⌊a + τ v₀⌋ := by
  classical
  have hmono : ∀ v v', τ v ≤ τ v' → (⌊a + τ v⌋ : ℝ) ≤ ⌊a + τ v'⌋ := fun v v' h =>
    Int.cast_le.2 (Int.floor_le_floor (by linarith))
  have hstep : ∀ v ∈ r, ∀ v' ∈ r, (⌊a + τ v⌋ : ℝ) ≤ ⌊a + τ v'⌋ + 1 := fun v hv v' hv' => by
    have : ⌊a + τ v⌋ ≤ ⌊a + τ v' + 1⌋ :=
      Int.floor_le_floor (by linarith [(hτ v hv).2, (hτ v' hv').1])
    rw [Int.floor_add_one] at this
    exact_mod_cast this
  have hlow : ∑ v ∈ r, w v * ((⌊a + τ v₀⌋ : ℝ) - if τ v < τ v₀ then 1 else 0) ≤
      ∑ v ∈ r, w v * (⌊a + τ v⌋ : ℝ) := Finset.sum_le_sum fun v hv => by
    refine mul_le_mul_of_nonneg_left ?_ (h0 v hv)
    split_ifs with h
    · linarith [hstep v₀ hv₀ v hv]
    · linarith [hmono v₀ v (not_lt.1 h)]
  have hupp : ∑ v ∈ r, w v * (⌊a + τ v⌋ : ℝ) ≤ ∑ v ∈ r,
      w v * ((⌊a + τ v₀⌋ : ℝ) + (1 - (if τ v < τ v₀ then 1 else 0) - if v = v₀ then 1 else 0)) :=
    Finset.sum_le_sum fun v hv => by
      refine mul_le_mul_of_nonneg_left ?_ (h0 v hv)
      split_ifs with h h' h'
      · exact absurd (h' ▸ h) (lt_irrefl _)
      · linarith [hmono v v₀ h.le]
      · linarith [hmono v v₀ (h' ▸ le_rfl)]
      · linarith [hstep v hv v₀ hv₀]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    h1, mul_ite, mul_one, mul_zero, one_mul] at hlow hupp
  rw [Finset.sum_eq_single_of_mem v₀ hv₀ fun v _ h => if_neg h, if_pos rfl] at hupp
  rw [← Finset.sum_filter] at hlow hupp
  exact Int.floor_eq_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The points to which one point rounds. -/
structure IsRounding (K : SimplicialComplex ℝ E) (e : Fin N → E) (n : ℕ) (x : E) (r : Finset E)
    (τ : E → ℝ) : Prop where
  mem : ∀ v ∈ r, τ v ∈ Ico (0 : ℝ) 1
  eq : ∀ v ∈ r, roundedPoint K e n x (τ v) = v

include he hn in
/-- The rounded points of a convex combination. -/
theorem latticeCoords_sum {x : E} (hx : x ∈ K.space) {r : Finset E} {τ : E → ℝ}
    (hr : IsRounding K e n x r τ) {w : E → ℝ} (h0 : ∀ v ∈ r, 0 ≤ w v) (h1 : ∑ v ∈ r, w v = 1)
    {v₀ : E} (hv₀ : v₀ ∈ r) {t : ℝ}
    (ht : t ∈ Ico (∑ v ∈ r with τ v < τ v₀, w v) (∑ v ∈ r with τ v < τ v₀, w v + w v₀)) :
    latticeCoords K e n (∑ v ∈ r, w v • v) t = latticeCoords K e n x (τ v₀) := by
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  funext k
  rw [latticeCoords, latticeCoords, ← floor_sum_add_eq h0 h1 hr.mem hv₀ _ ht,
    cumulativeBary_sum hs (fun v hv => hr.eq v hv ▸ roundedPoint_mem he hn hs hxs (hr.mem v hv))
      h0 h1, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [← cumulativeBary_roundedPoint he hn hx (hr.mem v hv) (Nat.lt_succ_iff.1 k.2), hr.eq v hv]
  ring

include he hn in
/-- A convex combination rounds to its members for intervals of shifts that are at least as long as
their weights. -/
theorem le_shiftLength {x : E} (hx : x ∈ K.space) {r : Finset E} {τ : E → ℝ}
    (hr : IsRounding K e n x r τ) {w : E → ℝ} (h0 : ∀ v ∈ r, 0 ≤ w v) (h1 : ∑ v ∈ r, w v = 1)
    {v₀ : E} (hv₀ : v₀ ∈ r) :
    w v₀ ≤ shiftLength K e n (∑ v ∈ r, w v • v) (latticeCoords K e n x (τ v₀)) := by
  classical
  rcases (h0 v₀ hv₀).eq_or_lt with h | h
  · exact h ▸ le_max_left _ _
  have hA : 0 ≤ ∑ v ∈ r with τ v < τ v₀, w v :=
    Finset.sum_nonneg fun v hv => h0 v (Finset.filter_subset _ _ hv)
  have hA' : ∑ v ∈ r with τ v < τ v₀, w v + w v₀ ≤ 1 := by
    rw [← h1, add_comm, ← Finset.sum_insert (by simp)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.insert_subset hv₀ (Finset.filter_subset _ _)) fun v hv _ => h0 v hv
  have := (Ico_subset_Ico_iff (lt_add_of_pos_right _ h)).1 fun t ht =>
    (mem_shift_iff _).1 ⟨⟨hA.trans ht.1, ht.2.trans_le hA'⟩,
      latticeCoords_sum he hn hx hr h0 h1 hv₀ ht⟩
  exact le_max_of_le_right (by linarith)

include he hn in
/-- **The secant map is affine on sets of rounded points.** -/
theorem secantMap_sum [CompleteSpace F] {x : E} (hx : x ∈ K.space) {r : Finset E} {τ : E → ℝ}
    (hr : IsRounding K e n x r τ) {w : E → ℝ} (h0 : ∀ v ∈ r, 0 ≤ w v) (h1 : ∑ v ∈ r, w v = 1)
    (u : E → F) : Canon.secantMap K e n u (∑ v ∈ r, w v • v) = ∑ v ∈ r, w v • u v := by
  classical
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  have hz : ∑ v ∈ r, w v • v ∈ K.space := K.convexHull_subset_space hs
    ((convex_convexHull ℝ _).sum_mem h0 h1 fun v hv =>
      hr.eq v hv ▸ roundedPoint_mem he hn hs hxs (hr.mem v hv))
  have hp : ∀ v ∈ r, roundingLatticePoint e n (latticeCoords K e n x (τ v)) = v := hr.eq
  have hbox : ∀ v ∈ r, latticeCoords K e n x (τ v) ∈ latticeBox N n := fun v hv =>
    latticeCoords_mem_box he hx (hr.mem v hv)
  let f : (Fin (N + 1) → ℤ) → ℝ := fun L =>
    ∑ v ∈ r, if latticeCoords K e n x (τ v) = L then w v else 0
  have hle : ∀ L ∈ latticeBox N n, f L ≤ shiftLength K e n (∑ v ∈ r, w v • v) L := fun L _ => by
    by_cases h : ∃ v₀ ∈ r, latticeCoords K e n x (τ v₀) = L
    · obtain ⟨v₀, hv₀, rfl⟩ := h
      refine le_of_eq_of_le ?_ (le_shiftLength he hn hx hr h0 h1 hv₀)
      exact (Finset.sum_eq_single_of_mem v₀ hv₀ fun v hv hne => if_neg fun h =>
        hne (by rw [← hp v hv, h, hp v₀ hv₀])).trans (if_pos rfl)
    · exact (Finset.sum_eq_zero fun v hv => if_neg fun h' => h ⟨v, hv, h'⟩).trans_le
        (le_max_left _ _)
  have hf : ∑ L ∈ latticeBox N n, f L = 1 := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun v hv => by rw [Finset.sum_ite_eq, if_pos (hbox v hv)]
  have hlen := secantMap_eq_sum (n := n) he (fun _ => (1 : ℝ)) hz
  rw [Canon.secantMap, intervalIntegral.integral_const, sub_zero, one_smul] at hlen
  simp only [smul_eq_mul, mul_one] at hlen
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (hf.trans hlen)
  rw [secantMap_eq_sum he u hz]
  refine (Finset.sum_congr rfl fun L hL => congrArg (· • u (roundingLatticePoint e n L))
    (heq L hL).symm).trans ?_
  simp only [f, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v hv => by
    rw [Finset.sum_ite_eq, if_pos (hbox v hv), hp v hv]

/-! ### The lattice subdivision -/

include he hn in
/-- The weights of a convex combination of rounded points are unique. -/
theorem weight_eq {x y : E} (hx : x ∈ K.space) (hy : y ∈ K.space) {r r' : Finset E} {τ τ' : E → ℝ}
    (hr : IsRounding K e n x r τ) (hr' : IsRounding K e n y r' τ') {w w' : E → ℝ}
    (h0 : ∀ v ∈ r, 0 ≤ w v) (h1 : ∑ v ∈ r, w v = 1) (h0' : ∀ v ∈ r', 0 ≤ w' v)
    (h1' : ∑ v ∈ r', w' v = 1) (h : ∑ v ∈ r, w v • v = ∑ v ∈ r', w' v • v) {v : E} (hv : v ∈ r) :
    w v = by classical exact if v ∈ r' then w' v else 0 := by
  classical
  have h2 := secantMap_sum he hn hx hr h0 h1 fun z => if z = v then (1 : ℝ) else 0
  rw [h, secantMap_sum he hn hy hr' h0' h1'] at h2
  simpa [hv] using h2.symm

/-- Points are affinely independent if their convex combinations have unique weights. -/
theorem affineIndependent_of_weights {V : Type*} [AddCommGroup V] [Module ℝ V] {r : Finset V}
    (h : ∀ w w' : V → ℝ, (∀ v ∈ r, 0 ≤ w v) → ∑ v ∈ r, w v = 1 → (∀ v ∈ r, 0 ≤ w' v) →
      ∑ v ∈ r, w' v = 1 → ∑ v ∈ r, w v • v = ∑ v ∈ r, w' v • v → ∀ v ∈ r, w v = w' v) :
    AffineIndependent ℝ ((↑) : r → V) := by
  classical
  refine (affineIndependent_iff_of_fintype ℝ _).2 fun c hc hcv i => ?_
  rw [Finset.weightedVSub_eq_linear_combination _ hc] at hcv
  let a : V → ℝ := fun v => if hv : v ∈ r then c ⟨v, hv⟩ else 0
  have ha : ∀ v : r, a v = c v := fun v => dif_pos v.2
  have ha1 : ∑ v ∈ r, a v = 0 := by
    rw [← Finset.sum_coe_sort, ← hc]
    exact Finset.sum_congr rfl fun v _ => ha v
  have hav : ∑ v ∈ r, a v • v = 0 := by
    rw [← Finset.sum_coe_sort, ← hcv]
    exact Finset.sum_congr rfl fun v _ => by rw [ha v]
  have hpm : ∀ v, max (a v) 0 - max (-a v) 0 = a v := fun v => max_zero_sub_max_neg_zero_eq_self _
  have h0 : ∀ b : V → ℝ, ∀ v ∈ r, 0 ≤ max (b v) 0 := fun _ _ _ => le_max_right _ _
  have hM : ∑ v ∈ r, max (a v) 0 = ∑ v ∈ r, max (-a v) 0 := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun v _ => hpm v).trans ha1
  have hV : ∑ v ∈ r, max (a v) 0 • v = ∑ v ∈ r, max (-a v) 0 • v := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun v _ => by rw [← sub_smul, hpm v]).trans hav
  have key : max (a i) 0 = max (-a i) 0 := by
    rcases eq_or_ne (∑ v ∈ r, max (a v) 0) 0 with hz | hz
    · rw [(Finset.sum_eq_zero_iff_of_nonneg (h0 a)).1 hz i i.2,
        (Finset.sum_eq_zero_iff_of_nonneg (h0 fun v => -a v)).1 (hM.symm.trans hz) i i.2]
    · have hpos := Finset.sum_nonneg (h0 a)
      refine (div_left_inj' hz).1 (h (fun v => max (a v) 0 / ∑ v ∈ r, max (a v) 0)
        (fun v => max (-a v) 0 / ∑ v ∈ r, max (a v) 0) (fun v hv => div_nonneg (h0 a v hv) hpos) ?_
        (fun v hv => div_nonneg (h0 (fun v => -a v) v hv) hpos) ?_ ?_ i i.2)
      · rw [← Finset.sum_div, div_self hz]
      · rw [← Finset.sum_div, ← hM, div_self hz]
      · simp only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, hV]
  rw [← ha, ← hpm, key, sub_self]

/-- The **lattice subdivision** of a finite complex: the vertices of a face are among the lattice
points to which one point rounds. -/
def latticeSubdivision : SimplicialComplex ℝ E where
  faces := {r | r.Nonempty ∧ ∃ x ∈ K.space, ∃ τ, IsRounding K e n x r τ}
  isRelLowerSet_faces := by
    rintro r ⟨hr, x, hx, τ, hτ⟩
    exact ⟨hr, fun r' hr' hne => ⟨hne, x, hx, τ, fun v hv => hτ.mem v (hr' hv),
      fun v hv => hτ.eq v (hr' hv)⟩⟩
  indep := by
    classical
    rintro r ⟨-, x, hx, τ, hτ⟩
    refine affineIndependent_of_weights fun w w' h0 h1 h0' h1' h v hv => ?_
    rw [weight_eq he hn hx hx hτ hτ h0 h1 h0' h1' h hv, if_pos hv]
  inter_subset_convexHull := by
    classical
    rintro r r' ⟨-, x, hx, τ, hτ⟩ ⟨-, x', hx', τ', hτ'⟩ z ⟨hz, hz'⟩
    obtain ⟨w, h0, h1, rfl⟩ := Finset.mem_convexHull'.1 hz
    obtain ⟨w', h0', h1', h⟩ := Finset.mem_convexHull'.1 hz'
    have hw : ∀ v ∈ r, v ∉ r ∩ r' → w v = 0 := fun v hv hv' => by
      rw [weight_eq he hn hx hx' hτ hτ' h0 h1 h0' h1' h.symm hv,
        if_neg fun h => hv' (Finset.mem_inter.2 ⟨hv, h⟩)]
    rw [← Finset.coe_inter]
    refine Finset.mem_convexHull'.2 ⟨w, fun v hv => h0 v (Finset.mem_inter.1 hv).1, ?_, ?_⟩
    · rw [Finset.sum_subset Finset.inter_subset_left hw, h1]
    · exact Finset.sum_subset Finset.inter_subset_left fun v hv hv' => by
        rw [hw v hv hv', zero_smul]

include he hn in
/-- A barycentric coordinate of a point is the mean of those of its rounded points. -/
theorem sum_shiftLength_mul_bary {x : E} (hx : x ∈ K.space) (i : Fin N) :
    ∑ L ∈ latticeBox N n, shiftLength K e n x L * bary K (e i) (roundingLatticePoint e n L) =
      bary K (e i) x := by
  refine (secantMap_eq_sum he (bary K (e i)) hx).symm.trans ?_
  rw [← integral_roundedWeight (e := e) (x := x) hn i, Canon.secantMap]
  refine intervalIntegral.integral_congr_uIoo fun t ht => bary_roundedPoint he hn hx ?_ i
  exact Ioo_subset_Ico_self (uIoo_of_le (zero_le_one (α := ℝ)) ▸ ht)

include he hn in
/-- A point is a convex combination of the points to which it rounds. -/
theorem exists_isRounding {x : E} (hx : x ∈ K.space) : ∃ (r : Finset E) (τ : E → ℝ),
    IsRounding K e n x r τ ∧ x ∈ convexHull ℝ (r : Set E) := by
  classical
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  have hsum : ∀ y ∈ convexHull ℝ (s : Set E), ∑ i, bary K (e i) y • e i = y := fun y hy =>
    (sum_bary_smul_eq he hs hy id).trans (bary_spec hs hy).2.2.2
  let B := (latticeBox N n).filter fun L => 0 < shiftLength K e n x L
  have hB : ∀ L ∈ B, ∃ t ∈ Ico (0 : ℝ) 1, roundedPoint K e n x t = roundingLatticePoint e n L :=
    fun L hL => by
      obtain h | h := lt_max_iff.1 (Finset.mem_filter.1 hL).2
      · exact absurd h (lt_irrefl _)
      · obtain ⟨ht, htL⟩ := (mem_shift_iff L).2 (left_mem_Ico.2 (sub_pos.1 h))
        exact ⟨_, ht, congrArg (roundingLatticePoint e n) htL⟩
  have hzero : ∀ L ∈ latticeBox N n, L ∉ B → shiftLength K e n x L = 0 := fun L hL hL' =>
    le_antisymm (not_lt.1 fun h => hL' (Finset.mem_filter.2 ⟨hL, h⟩)) (le_max_left _ _)
  have hmem : ∀ L ∈ B, roundingLatticePoint e n L ∈ convexHull ℝ (s : Set E) := fun L hL => by
    obtain ⟨t, ht, h⟩ := hB L hL
    exact h ▸ roundedPoint_mem he hn hs hxs ht
  have hx' : ∑ L ∈ B, shiftLength K e n x L • roundingLatticePoint e n L = x := by
    refine Eq.trans ?_ (hsum x hxs)
    rw [Finset.sum_congr rfl fun L hL => by rw [← hsum _ (hmem L hL)]]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul, ← sum_shiftLength_mul_bary he hn hx i,
      Finset.sum_subset (Finset.filter_subset _ _) fun L hL hL' => by rw [hzero L hL hL', zero_mul]]
  have h1 : ∑ L ∈ B, shiftLength K e n x L = 1 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _) hzero]
    have := secantMap_eq_sum (n := n) he (fun _ => (1 : ℝ)) hx
    rw [Canon.secantMap, intervalIntegral.integral_const, sub_zero, one_smul] at this
    simpa using this.symm
  have hτ : ∀ v : E, ∃ t, v ∈ B.image (roundingLatticePoint e n) →
      t ∈ Ico (0 : ℝ) 1 ∧ roundedPoint K e n x t = v := fun v => by
    by_cases hv : v ∈ B.image (roundingLatticePoint e n)
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨t, ht⟩ := hB L hL
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose τ hτ using hτ
  refine ⟨B.image (roundingLatticePoint e n), τ, ⟨fun v hv => (hτ v hv).1, fun v hv => (hτ v hv).2⟩,
    ?_⟩
  nth_rw 1 [← hx']
  exact (convex_convexHull ℝ _).sum_mem (fun L _ => le_max_left _ _) h1 fun L hL =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hL))

/-- The lattice subdivision is a subdivision. -/
theorem isSubdivision_latticeSubdivision : IsSubdivision (latticeSubdivision he hn) K := by
  have hface : ∀ r ∈ (latticeSubdivision he hn).faces, ∃ s ∈ K.faces,
      (r : Set E) ⊆ convexHull ℝ (s : Set E) := by
    rintro r ⟨-, x, hx, τ, hτ⟩
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact ⟨s, hs, fun v hv => hτ.eq v hv ▸ roundedPoint_mem he hn hs hxs (hτ.mem v hv)⟩
  refine ⟨Subset.antisymm (fun x hx => ?_) fun x hx => ?_, hface⟩
  · obtain ⟨r, hr, hxr⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨s, hs, hrs⟩ := hface r hr
    exact K.convexHull_subset_space hs (convexHull_min hrs (convex_convexHull ℝ _) hxr)
  · obtain ⟨r, τ, hr, hxr⟩ := exists_isRounding he hn hx
    exact SimplicialComplex.mem_space_iff.2 ⟨r, ⟨Finset.coe_nonempty.1
      (convexHull_nonempty_iff.1 ⟨x, hxr⟩), x, hx, τ, hr⟩, hxr⟩

/-- **The secant map.** On the space of a finite complex it is the secant map of the lattice
subdivision. -/
theorem secantMap_eq [CompleteSpace F] (u : E → F) {x : E} (hx : x ∈ K.space) :
    Canon.secantMap K e n u x = Published2.secantMap (latticeSubdivision he hn) u x := by
  obtain ⟨r, τ, hr, hxr⟩ := exists_isRounding he hn hx
  obtain ⟨w, h0, h1, hw⟩ := Finset.mem_convexHull'.1 hxr
  rw [← hw, secantMap_sum he hn hx hr h0 h1]
  have hr' : r ∈ (latticeSubdivision he hn).faces := ⟨Finset.coe_nonempty.1
    (convexHull_nonempty_iff.1 ⟨x, hxr⟩), x, hx, τ, hr⟩
  rw [← vertexMap_eq_secantMap, vertexMap_eq_sum hr' (hw ▸ hxr)]
  exact Finset.sum_congr rfl fun v hv => by rw [bary_eq hr' h0 h1, if_pos hv]

/-- Off the space the mean is the value at the origin. -/
theorem secantMap_of_notMem [CompleteSpace F] (u : E → F) {x : E} (hx : x ∉ K.space) :
    Canon.secantMap K e n u x = u 0 := by
  have h : ∀ t, roundedPoint K e n x t = 0 := fun t => by
    simp [roundedPoint, roundedWeight, cumulativeBary, bary_of_notMem hx]
  simp [Canon.secantMap, h]

end Published2.Links.SecantMap
