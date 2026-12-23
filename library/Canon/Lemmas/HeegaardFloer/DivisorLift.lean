/-
A function cutting out the divisor of a point along a map into a symmetric product of a surface.
-/
import Canon.Lemmas.HeegaardFloer.MultiplicityUnique

/-!
# The divisor of a point of a surface

Let `S` be a Riemann surface, `q : S^d → X` a quotient map whose fibres are the orbits of the
permutations of the entries, and `w` a point of `S`.  The divisor of `w` consists of the classes
of the tuples that contain `w`.  On a closed surface it is the zero set of no continuous
function on `X`, but it is the zero set of a section of a line bundle: send a point `p` of `S`
to a line in `ℂ²` which is the first axis outside a small disc around `w` and the second axis
only at `w`; the products of coordinates of the lines of the entries of a tuple give a line in
`ℂ^(d+1)`, whose first coordinate vanishes exactly on the divisor.

Along a continuous map from a compact star-shaped subset of a normed space these lines have a
nowhere vanishing continuous section, obtained by projecting along the rays.  Its first
coordinate is a function whose zeros are the points that the map sends into the divisor.

## Main results

* `HeegaardFloer.DivisorLift.continuous_divisorProj`: the orthogonal projection onto the line of
  an unordered tuple depends continuously on the tuple and the vector.
* `HeegaardFloer.DivisorLift.exists_lift`: a nowhere vanishing section along a map from a compact
  star-shaped set.
-/

noncomputable section

namespace HeegaardFloer

namespace DivisorLift

open Complex Metric Set Filter Function
open scoped Topology ComplexConjugate

/-! ### Lines -/

section Line

variable {n : ℕ}

/-- The inner product of two vectors, conjugate linear in the first. -/
def pairing (c u : Fin n → ℂ) : ℂ := ∑ i, conj (c i) * u i

/-- The orthogonal projection of `u` onto the line of `c`. -/
def lineProj (c u : Fin n → ℂ) : Fin n → ℂ := (pairing c u / pairing c c) • c

/-- A vector pairs with itself to the sum of the squared moduli of its coordinates. -/
theorem pairing_self (c : Fin n → ℂ) : pairing c c = (∑ i, normSq (c i) : ℝ) := by
  simp only [pairing, ofReal_sum, normSq_eq_conj_mul_self]

/-- A non-zero vector does not pair to zero with itself. -/
theorem pairing_self_ne_zero {c : Fin n → ℂ} (hc : c ≠ 0) : pairing c c ≠ 0 := by
  rw [pairing_self, ofReal_ne_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  exact (Finset.sum_pos' (fun j _ => normSq_nonneg _)
    ⟨i, Finset.mem_univ i, normSq_pos.2 hi⟩).ne'

/-- The projection depends only on the line of the vector. -/
theorem lineProj_smul_left {a : ℂ} (ha : a ≠ 0) (c u : Fin n → ℂ) :
    lineProj (a • c) u = lineProj c u := by
  have h1 : ∀ v, pairing (a • c) v = conj a * pairing c v := fun v => by
    simp only [pairing, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
  have h2 : pairing c (a • c) = a * pairing c c := by
    simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hca : conj a ≠ 0 := (map_ne_zero _).2 ha
  unfold lineProj
  rw [h1, h1, h2, mul_div_mul_left _ _ hca, smul_smul]
  congr 1
  field_simp

end Line

/-! ### The line of a point -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (w : S)

/-- Some closed disc about `w` lies in the target of the chart at `w`. -/
theorem exists_radius :
    ∃ r > 0, closedBall (chartAt ℂ w w) r ⊆ (chartAt ℂ w).target :=
  nhds_basis_closedBall.mem_iff.1
    ((chartAt ℂ w).open_target.mem_nhds (mem_chart_target ℂ w))

/-- The radius of a disc in the chart at `w`. -/
def radius : ℝ := (exists_radius w).choose

/-- The radius is positive. -/
theorem radius_pos : 0 < radius w := (exists_radius w).choose_spec.1

/-- The closed disc around `w`. -/
def core : Set S := (chartAt ℂ w).symm '' closedBall (chartAt ℂ w w) (radius w)

/-- The disc lies in the domain of the chart at `w`. -/
theorem core_subset : core w ⊆ (chartAt ℂ w).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (chartAt ℂ w).map_target ((exists_radius w).choose_spec.2 hz)

/-- The disc is closed. -/
theorem isClosed_core [T2Space S] : IsClosed (core w) :=
  (((isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt ℂ w).continuousOn_symm.mono (exists_radius w).choose_spec.2))).isClosed

/-- Outside the disc the coordinate about `w` is larger than the radius. -/
theorem radius_lt_of_notMem_core {p : S} (hp : p ∈ (chartAt ℂ w).source) (h : p ∉ core w) :
    radius w < ‖chartAt ℂ w p - chartAt ℂ w w‖ := by
  by_contra hle
  exact h ⟨chartAt ℂ w p, by rw [mem_closedBall, dist_eq_norm]; exact not_lt.1 hle,
    (chartAt ℂ w).left_inv hp⟩

open Classical in
/-- A vector on the line of the point `p`: the coordinate of `p` about `w` and the distance to
the boundary of the disc, cut off at zero; the first axis outside the chart. -/
def pointPair (p : S) : ℂ × ℂ :=
  if p ∈ (chartAt ℂ w).source then
    (chartAt ℂ w p - chartAt ℂ w w,
      ((max (radius w - ‖chartAt ℂ w p - chartAt ℂ w w‖) 0 : ℝ) : ℂ))
  else (1, 0)

/-- The first coordinate vanishes only at `w`. -/
theorem pointPair_fst_eq_zero_iff {p : S} : (pointPair w p).1 = 0 ↔ p = w := by
  unfold pointPair
  split_ifs with hp
  · rw [sub_eq_zero]
    exact ⟨fun h => (chartAt ℂ w).injOn hp (mem_chart_source ℂ w) h, fun h => by rw [h]⟩
  · simp only [one_ne_zero, false_iff]
    exact fun h => hp (h ▸ mem_chart_source ℂ w)

/-- At `w` the line is the second axis. -/
theorem pointPair_self : pointPair w w = (0, (radius w : ℂ)) := by
  simp [pointPair, (radius_pos w).le]

/-- The vector of a point is never zero. -/
theorem pointPair_ne_zero (p : S) : pointPair w p ≠ 0 := by
  intro h
  obtain rfl := (pointPair_fst_eq_zero_iff w).1 (congrArg Prod.fst h)
  rw [pointPair_self, Prod.mk_eq_zero, ofReal_eq_zero] at h
  exact (radius_pos p).ne' h.2

/-- The vector of a point is continuous on the chart at `w`. -/
theorem continuousOn_pointPair : ContinuousOn (pointPair w) (chartAt ℂ w).source := by
  refine ContinuousOn.congr (f := fun p => (chartAt ℂ w p - chartAt ℂ w w,
    ((max (radius w - ‖chartAt ℂ w p - chartAt ℂ w w‖) 0 : ℝ) : ℂ))) ?_ fun p hp => ?_
  · have h := (chartAt ℂ w).continuousOn.sub
      (continuousOn_const (c := chartAt ℂ w w))
    exact h.prodMk (continuous_ofReal.comp_continuousOn
      ((continuous_id.max continuous_const).comp_continuousOn
        (continuousOn_const.sub h.norm)))
  · simp only [pointPair, if_pos hp]

/-- Near every point the lines have a continuous non-vanishing vector, equal to `pointPair` on
the chart at `w`. -/
theorem exists_pointPair_local [T2Space S] (p : S) :
    ∃ (U : Set S) (L : S → ℂ × ℂ), IsOpen U ∧ p ∈ U ∧ ContinuousOn L U ∧
      (∀ y ∈ U, L y ≠ 0 ∧ ∃ a : ℂ, a ≠ 0 ∧ pointPair w y = a • L y) ∧
      (p = w → L = pointPair w) := by
  by_cases hp : p ∈ (chartAt ℂ w).source
  · exact ⟨_, pointPair w, (chartAt ℂ w).open_source, hp, continuousOn_pointPair w,
      fun y _ => ⟨pointPair_ne_zero w y, 1, one_ne_zero, (one_smul _ _).symm⟩, fun _ => rfl⟩
  · refine ⟨(core w)ᶜ, fun _ => (1, 0), (isClosed_core w).isOpen_compl,
      fun h => hp (core_subset w h), continuousOn_const, fun y hy => ⟨?_, ?_⟩,
      fun h => absurd (h ▸ mem_chart_source ℂ w) hp⟩
    · simp
    · by_cases hys : y ∈ (chartAt ℂ w).source
      · have hr := radius_lt_of_notMem_core w hys hy
        refine ⟨chartAt ℂ w y - chartAt ℂ w w, ?_, ?_⟩
        · exact norm_pos_iff.1 ((radius_pos w).trans hr)
        · have : max (radius w - ‖chartAt ℂ w y - chartAt ℂ w w‖) 0 = 0 :=
            max_eq_right (by linarith)
          simp [pointPair, hys, this]
      · exact ⟨1, one_ne_zero, by simp [pointPair, hys]⟩

/-! ### The line of a tuple -/

variable {d : ℕ}

/-- The vector of a tuple of vectors of `ℂ²`: the values at `0, …, d` of the product of the
linear polynomials that they give. -/
def tupleVec (v : Fin d → ℂ × ℂ) (i : Fin (d + 1)) : ℂ :=
  ∏ k, ((v k).1 + ((i : ℕ) : ℂ) * (v k).2)

/-- The first coordinate is the product of the first coordinates. -/
theorem tupleVec_zero (v : Fin d → ℂ × ℂ) : tupleVec v 0 = ∏ k, (v k).1 := by
  simp [tupleVec]

/-- A product of non-zero linear polynomials has no `d + 1` zeros. -/
theorem tupleVec_ne_zero {v : Fin d → ℂ × ℂ} (hv : ∀ k, v k ≠ 0) : tupleVec v ≠ 0 := by
  intro h
  have h' : ∀ i : Fin (d + 1), ∃ k, (v k).1 + ((i : ℕ) : ℂ) * (v k).2 = 0 := fun i => by
    simpa [tupleVec, Finset.prod_eq_zero_iff] using congrFun h i
  choose k hk using h'
  obtain ⟨i, j, hij, hkij⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by simp)
  have hi := hk i
  rw [hkij] at hi
  have h2 : (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) * (v (k j)).2 = 0 := by
    linear_combination hi - hk j
  have hne : (((i : ℕ) : ℂ) - ((j : ℕ) : ℂ)) ≠ 0 := by
    rw [sub_ne_zero, Ne, Nat.cast_inj]
    exact fun h => hij (Fin.ext h)
  have hb := (mul_eq_zero.1 h2).resolve_left hne
  have hj := hk j
  rw [hb, mul_zero, add_zero] at hj
  exact hv (k j) (Prod.ext hj hb)

/-- Scaling the vectors scales the vector of the tuple. -/
theorem tupleVec_smul (a : Fin d → ℂ) (v : Fin d → ℂ × ℂ) :
    tupleVec (fun k => a k • v k) = (∏ k, a k) • tupleVec v := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, tupleVec, tupleVec, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The vector of a tuple does not depend on the order. -/
theorem tupleVec_comp_perm (v : Fin d → ℂ × ℂ) (σ : Equiv.Perm (Fin d)) :
    tupleVec (v ∘ σ) = tupleVec v :=
  funext fun i => Equiv.prod_comp σ fun k => (v k).1 + ((i : ℕ) : ℂ) * (v k).2

/-- A vector on the line of a tuple of points. -/
def coordVec (p : Fin d → S) : Fin (d + 1) → ℂ := tupleVec fun k => pointPair w (p k)

/-- The vector of a tuple of points is not zero. -/
theorem coordVec_ne_zero (p : Fin d → S) : coordVec w p ≠ 0 :=
  tupleVec_ne_zero fun k => pointPair_ne_zero w (p k)

/-- Its first coordinate vanishes exactly when an entry is `w`. -/
theorem coordVec_zero_eq_zero_iff {p : Fin d → S} : coordVec w p 0 = 0 ↔ ∃ k, p k = w := by
  simp [coordVec, tupleVec_zero, Finset.prod_eq_zero_iff, pointPair_fst_eq_zero_iff]

/-- Near every tuple the lines have a continuous non-vanishing vector, whose first coordinate
is the product of first coordinates of vectors of the entries. -/
theorem exists_coordVec_local [T2Space S] (p₀ : Fin d → S) :
    ∃ (N : Set (Fin d → S)) (L : Fin d → S → ℂ × ℂ), IsOpen N ∧ p₀ ∈ N ∧
      (∀ k, p₀ k = w → L k = pointPair w) ∧
      (∀ k, ContinuousOn (fun p => L k (p k)) N) ∧
      ∀ p ∈ N, (∀ k, L k (p k) ≠ 0 ∧ ((L k (p k)).1 = 0 → p k = w)) ∧
        ∃ a : ℂ, a ≠ 0 ∧ coordVec w p = a • tupleVec fun k => L k (p k) := by
  choose U L hU hmem hc hL hw using fun k => exists_pointPair_local w (p₀ k)
  refine ⟨univ.pi U, L, isOpen_set_pi finite_univ fun k _ => hU k, fun k _ => hmem k, hw,
    fun k => (hc k).comp (continuous_apply k).continuousOn fun p hp => hp k trivial,
    fun p hp => ?_⟩
  choose a ha hLa using fun k => (hL k (p k) (hp k trivial)).2
  refine ⟨fun k => ⟨(hL k (p k) (hp k trivial)).1, fun h => ?_⟩, ∏ k, a k,
    Finset.prod_ne_zero_iff.2 fun k _ => ha k, ?_⟩
  · rw [← pointPair_fst_eq_zero_iff, hLa k, Prod.smul_fst, h, smul_zero]
  · rw [coordVec, ← tupleVec_smul]
    exact congrArg tupleVec (funext hLa)

/-- The vector of a tuple is continuous in the tuple of vectors. -/
theorem continuous_tupleVec : Continuous (tupleVec (d := d)) :=
  continuous_pi fun _ => continuous_finsetProd _ fun k _ =>
    ((continuous_fst.comp (continuous_apply k)).add
      (continuous_const.mul (continuous_snd.comp (continuous_apply k))))

/-- The projection onto the line of a tuple is continuous in the tuple and the vector. -/
theorem continuous_lineProj_coordVec [T2Space S] :
    Continuous fun a : (Fin d → S) × (Fin (d + 1) → ℂ) => lineProj (coordVec w a.1) a.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀, u₀⟩
  obtain ⟨N, L, hN, hp₀, -, hLc, hL⟩ := exists_coordVec_local w p₀
  have hv : ContinuousOn (fun a : (Fin d → S) × (Fin (d + 1) → ℂ) =>
      tupleVec fun k => L k (a.1 k)) (N ×ˢ univ) :=
    continuous_tupleVec.comp_continuousOn (continuousOn_pi.2 fun k =>
      (hLc k).comp continuous_fst.continuousOn fun a ha => ha.1)
  have hp : ∀ i, ContinuousOn (fun a : (Fin d → S) × (Fin (d + 1) → ℂ) =>
      tupleVec (fun k => L k (a.1 k)) i) (N ×ˢ univ) := fun i =>
    (continuous_apply i).comp_continuousOn hv
  have hu : ∀ i, Continuous fun a : (Fin d → S) × (Fin (d + 1) → ℂ) => a.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  have hproj : ContinuousOn (fun a : (Fin d → S) × (Fin (d + 1) → ℂ) =>
      lineProj (tupleVec fun k => L k (a.1 k)) a.2) (N ×ˢ univ) := by
    refine ContinuousOn.smul (ContinuousOn.div ?_ ?_ fun a ha => pairing_self_ne_zero ?_) hv
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hp i)).mul (hu i).continuousOn
    · exact continuousOn_finsetSum _ fun i _ =>
        (continuous_conj.comp_continuousOn (hp i)).mul (hp i)
    · exact tupleVec_ne_zero fun k => ((hL a.1 ha.1).1 k).1
  have hmem : N ×ˢ univ ∈ 𝓝 (p₀, u₀) :=
    (hN.prod isOpen_univ).mem_nhds ⟨hp₀, trivial⟩
  refine (hproj.continuousAt hmem).congr ?_
  filter_upwards [hmem] with a ha
  obtain ⟨c, hc, hca⟩ := (hL a.1 ha.1).2
  rw [hca, lineProj_smul_left hc]

/-! ### The line of an unordered tuple -/

variable {X : Type*} [TopologicalSpace X] (q : (Fin d → S) → X)

open Classical in
/-- The orthogonal projection onto the line of an unordered tuple. -/
def divisorProj (x : X) (u : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  if h : ∃ p, q p = x then lineProj (coordVec w h.choose) u else u

variable {q}

omit [TopologicalSpace X] in
/-- Two tuples with the same class give the same vector. -/
theorem coordVec_eq_of_eq
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {p p' : Fin d → S} (h : q p = q p') : coordVec w p' = coordVec w p := by
  obtain ⟨σ, rfl⟩ := (hfib p p').1 h
  exact tupleVec_comp_perm (fun k => pointPair w (p k)) σ

omit [TopologicalSpace X] in
/-- On the class of a tuple it is the projection onto the line of the tuple. -/
theorem divisorProj_apply
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (p : Fin d → S) (u : Fin (d + 1) → ℂ) :
    divisorProj w q (q p) u = lineProj (coordVec w p) u := by
  have h : ∃ p', q p' = q p := ⟨p, rfl⟩
  rw [divisorProj, dif_pos h, ← coordVec_eq_of_eq w hfib h.choose_spec]

theorem continuous_divisorProj [T2Space S] (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ) :
    Continuous fun a : X × (Fin (d + 1) → ℂ) => divisorProj w q a.1 a.2 := by
  have ho : IsOpenQuotientMap q :=
    ⟨hq.surjective, hq.continuous, MultiplicityUnique.isOpenMap_of_fibres hq hfib⟩
  rw [← (ho.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
  exact (continuous_lineProj_coordVec w).congr fun a => (divisorProj_apply w hfib a.1 a.2).symm

variable (q) in
/-- The squared cosine of the angle between the lines of two unordered tuples. -/
def overlap (x x' : X) : ℂ :=
  ∑ i, divisorProj w q x' (divisorProj w q x (Pi.single i 1)) i

omit [TopologicalSpace X] in
/-- The overlap of the classes of two tuples, by their vectors. -/
theorem overlap_apply
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (p p' : Fin d → S) :
    overlap w q (q p) (q p') =
      pairing (coordVec w p') (coordVec w p) * pairing (coordVec w p) (coordVec w p') /
        (pairing (coordVec w p) (coordVec w p) * pairing (coordVec w p') (coordVec w p')) := by
  set c := coordVec w p
  set c' := coordVec w p'
  have h1 : ∀ i : Fin (d + 1), pairing c (Pi.single i 1) = conj (c i) := fun i => by
    simp [pairing, Pi.single_apply]
  have h2 : ∀ (a : ℂ), pairing c' (a • c) = a * pairing c' c := fun a => by
    simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : pairing c c' = ∑ i, conj (c i) * c' i := rfl
  simp only [overlap, divisorProj_apply w hfib]
  rw [hsum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lineProj, h1, Pi.smul_apply, smul_eq_mul, c, c'] at h2 ⊢
  rw [h2]
  field_simp [pairing_self_ne_zero (coordVec_ne_zero w p),
    pairing_self_ne_zero (coordVec_ne_zero w p')]

/-- The overlap is continuous. -/
theorem continuous_overlap [T2Space S] (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ) :
    Continuous fun a : X × X => overlap w q a.1 a.2 := by
  have h := continuous_divisorProj w hq hfib
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp
    (h.comp (continuous_snd.prodMk (h.comp (continuous_fst.prodMk continuous_const))))

/-! ### A section along a map -/

/-- The section obtained by projecting `N` times along the ray to `z`. -/
def rayLift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : (Fin d → S) → X)
    (f : E → X) (v₀ : Fin (d + 1) → ℂ) (N : ℕ) : ℕ → E → Fin (d + 1) → ℂ
  | 0, _ => v₀
  | m + 1, z => divisorProj w q (f ((((m : ℝ) + 1) / N) • z)) (rayLift q f v₀ N m z)

/-- Along a continuous map on a compact star-shaped set there is a nowhere vanishing continuous
section of the lines of the unordered tuples. -/
theorem exists_lift [T2Space S] (hq : Topology.IsQuotientMap q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : IsCompact K)
    (hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K) {f : E → X}
    (hf : ContinuousOn f K) :
    ∃ G : E → Fin (d + 1) → ℂ, ContinuousOn G K ∧
      ∀ z ∈ K, ∀ p, q p = f z → ∃ a : ℂ, a ≠ 0 ∧ G z = a • coordVec w p := by
  obtain ⟨p₀, hp₀⟩ := hq.surjective (f 0)
  -- a step below which consecutive lines are never orthogonal
  have hO : ContinuousOn (fun a : E × E => overlap w q (f a.1) (f a.2)) (K ×ˢ K) :=
    (continuous_overlap w hq hfib).comp_continuousOn
      ((hf.comp continuous_fst.continuousOn fun _ ha => ha.1).prodMk
        (hf.comp continuous_snd.continuousOn fun _ ha => ha.2))
  obtain ⟨δ, hδ, hδO⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod hK).uniformContinuousOn_of_continuous hO) 1 one_pos
  have hdiag : ∀ z ∈ K, overlap w q (f z) (f z) = 1 := fun z _ => by
    obtain ⟨p, hp⟩ := hq.surjective (f z)
    have := pairing_self_ne_zero (coordVec_ne_zero w p)
    rw [← hp, overlap_apply w hfib]
    field_simp
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt (max R 0 / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (le_max_right R 0) hδ.le) hN
  have hmem : ∀ z ∈ K, ∀ m : ℕ, m ≤ N → ((m : ℝ) / N) • z ∈ K := fun z hz m hm =>
    hray z hz _ ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast hm)⟩
  have key : ∀ m : ℕ, m ≤ N → ContinuousOn (rayLift w q f (coordVec w p₀) N m) K ∧
      ∀ z ∈ K, ∀ p, q p = f (((m : ℝ) / N) • z) →
        ∃ a : ℂ, a ≠ 0 ∧ rayLift w q f (coordVec w p₀) N m z = a • coordVec w p := by
    intro m
    induction m with
    | zero =>
      refine fun _ => ⟨continuousOn_const, fun z _ p hp => ⟨1, one_ne_zero, ?_⟩⟩
      rw [Nat.cast_zero, zero_div, zero_smul, ← hp₀] at hp
      rw [one_smul, rayLift, coordVec_eq_of_eq w hfib hp]
    | succ m ih =>
      intro hm
      obtain ⟨ihc, ihv⟩ := ih (Nat.le_of_succ_le hm)
      have hm1 : ∀ z ∈ K, (((m : ℝ) + 1) / N) • z ∈ K := fun z hz => by
        simpa using hmem z hz (m + 1) hm
      refine ⟨?_, fun z hz p hp => ?_⟩
      · exact (continuous_divisorProj w hq hfib).comp_continuousOn
          ((hf.comp (f := fun z : E => (((m : ℝ) + 1) / N) • z) (by fun_prop) hm1).prodMk ihc)
      · rw [Nat.cast_add, Nat.cast_one] at hp
        obtain ⟨p', hp'⟩ := hq.surjective (f (((m : ℝ) / N) • z))
        obtain ⟨a, ha, hG⟩ := ihv z hz p' hp'
        have hdist : dist (((m : ℝ) / N) • z) ((((m : ℝ) + 1) / N) • z) < δ := by
          rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
            show (m : ℝ) / N - ((m : ℝ) + 1) / N = -(1 / N) by ring, abs_neg,
            abs_of_pos (by positivity)]
          calc 1 / (N : ℝ) * ‖z‖ ≤ 1 / N * max R 0 :=
                mul_le_mul_of_nonneg_left ((hR z hz).trans (le_max_left _ _)) (by positivity)
            _ < δ := by
                rw [div_lt_iff₀ hδ] at hN
                rw [one_div_mul_eq_div, div_lt_iff₀ hN0]
                linarith
        have hmm := hmem z hz m (Nat.le_of_succ_le hm)
        have hd := hδO (((m : ℝ) / N) • z, ((m : ℝ) / N) • z) ⟨hmm, hmm⟩
          (((m : ℝ) / N) • z, (((m : ℝ) + 1) / N) • z) ⟨hmm, hm1 z hz⟩
          (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hdist)
        rw [hdiag _ hmm, ← hp', ← hp, overlap_apply w hfib] at hd
        have hne : pairing (coordVec w p) (coordVec w p') ≠ 0 := fun h => by
          rw [h, zero_mul, zero_div, dist_zero_right, norm_one] at hd
          exact lt_irrefl _ hd
        have hne' : pairing (coordVec w p) (a • coordVec w p') ≠ 0 := by
          have : pairing (coordVec w p) (a • coordVec w p') =
              a * pairing (coordVec w p) (coordVec w p') := by
            simp only [pairing, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]
          exact mul_ne_zero ha hne
        refine ⟨_, ?_, show rayLift w q f (coordVec w p₀) N (m + 1) z = _ by
          rw [rayLift, ← hp, divisorProj_apply w hfib, hG]; rfl⟩
        exact div_ne_zero hne' (pairing_self_ne_zero (coordVec_ne_zero w p))
  obtain ⟨hc, hv⟩ := key N le_rfl
  refine ⟨rayLift w q f (coordVec w p₀) N N, hc, fun z hz p hp => hv z hz p ?_⟩
  rwa [div_self hN0.ne', one_smul]

omit [TopologicalSpace X] in
/-- The first coordinate of a section vanishes exactly over the divisor of `w`. -/
theorem apply_zero_eq_zero_iff (hq : Function.Surjective q)
    {x : X} {v : Fin (d + 1) → ℂ}
    (hv : ∀ p, q p = x → ∃ a : ℂ, a ≠ 0 ∧ v = a • coordVec w p) :
    v 0 = 0 ↔ ∃ p, q p = x ∧ ∃ k, p k = w := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hq x
    obtain ⟨a, ha, rfl⟩ := hv p hp
    rw [Pi.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right ha,
      coordVec_zero_eq_zero_iff] at h
    exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, hk⟩
    obtain ⟨a, -, rfl⟩ := hv p hp
    rw [Pi.smul_apply, smul_eq_mul, (coordVec_zero_eq_zero_iff w).2 hk, mul_zero]

end DivisorLift

end HeegaardFloer
