/-
The model of an embedded polygon with the corners of a domain.
-/
import Canon.Lemmas.FloerAnalysis.NICE.PolygonModel
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Domain

/-!
# The model of an embedded polygon

Let a function with the corners of a domain from `x` to `y` be one on a closed disc and zero
outside, with `2 * n` corners and no point of `x` or `y` inside.  The corners cut the circle into
sides on curves of the two families in turn, and the ends of a side are one point of `x` and one of
`y`.  So the disc is a polygon from `x` to `y` or from `y` to `x`; the latter would give a domain
with the opposite corners.

## Main results

* `FurtherProofs.TautFoliation.exists_polygonModel`: the model of the polygon.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Complex Filter SymmetricProductSpace
open HeegaardFloer FloerAnalysis FloerAnalysis.Cells
open FloerAnalysis.NICE FloerAnalysis.Cells.CurvePair
open scoped Manifold ContDiff Topology Real

variable {n : ℕ}

/-- Increasing angles over one turn are the corners of a polygon. -/
theorem exists_polygonAngles (hn : 0 < n) {φ : ℕ → ℝ} (hφ : ∀ k < 2 * n, φ k < φ (k + 1))
    (hturn : φ (2 * n) = φ 0 + 2 * π) : ∃ K : PolygonAngles n, ∀ k < 2 * n, K.θ k = φ k := by
  have hn2 : 0 < 2 * n := by omega
  refine ⟨⟨fun k => φ (k % (2 * n)) + 2 * π * (k / (2 * n) : ℕ), strictMono_nat_of_lt_succ
    fun k => ?_, fun k => ?_⟩, fun k hk => ?_⟩
  · have hlt := hφ (k % (2 * n)) (Nat.mod_lt k hn2)
    have h1 := Nat.succ_div (a := k) (b := 2 * n)
    have h2 := Nat.div_add_mod k (2 * n)
    have h3 := Nat.div_add_mod (k + 1) (2 * n)
    have h4 := Nat.mod_lt (k + 1) hn2
    split_ifs at h1 with hdvd
    · have h5 : (k + 1) % (2 * n) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have h6 : k % (2 * n) + 1 = 2 * n := by
        rw [h1, h5] at h3
        nlinarith
      rw [h5, h1]
      rw [h6, hturn] at hlt
      push_cast
      linarith
    · have h6 : (k + 1) % (2 * n) = k % (2 * n) + 1 := by
        rw [h1, add_zero] at h3
        omega
      rw [h6, h1]
      simpa using hlt
  · rw [Nat.add_mod_right, Nat.add_div_right _ hn2]
    push_cast
    ring
  · simp [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {P : CurvePair S d} {f : S → ℤ} {e : ℂ → S} {x y : SymmetricProductSpace S d}

/-- The angles `θ` are all the corners after the first one. -/
structure IsCornerAngles (P : CurvePair S d) (f : S → ℤ) (e : ℂ → S) (K : PolygonAngles n) :
    Prop where
  isCornerAt : ∀ k, P.IsCornerAt f e (K.θ k)
  exists_eq : ∀ t, K.θ 0 ≤ t → P.IsCornerAt f e t → ∃ k, t = K.θ k

/-- The corners read from the next one on. -/
theorem IsCornerAngles.rotate {K : PolygonAngles n} (h : IsCornerAngles P f e K) :
    IsCornerAngles P f e K.rotate where
  isCornerAt k := h.isCornerAt (k + 1)
  exists_eq t ht hc := by
    have h01 : K.θ 0 < K.rotate.θ 0 := K.strictMono (Nat.lt_succ_self 0)
    obtain ⟨k, rfl⟩ := h.exists_eq t (h01.le.trans ht) hc
    rcases k with _ | k
    · exact absurd ht (not_le.2 h01)
    · exact ⟨k, rfl⟩

/-- A polygon disc with `2 * n` corners has their angles. -/
theorem exists_isCornerAngles (h : P.IsPolygonDisc f e) (hn : 0 < n)
    (hm : {p : P.Crossing | P.IsCorner f p}.ncard = 2 * n) :
    ∃ K : PolygonAngles n, IsCornerAngles P f e K := by
  have hper : ∀ t, P.IsCornerAt f e (t + 2 * π) ↔ P.IsCornerAt f e t := fun t => by
    simp only [IsCornerAt, circlePoint_add_two_pi]
  obtain ⟨θ, hθ, hrange⟩ := h.exists_angles hm 0
  have hmem : ∀ k, θ k ∈ Ico (0 : ℝ) (0 + 2 * π) ∧ P.IsCornerAt f e (θ k) := fun k => by
    have hk : θ k ∈ range θ := mem_range_self k
    rwa [hrange] at hk
  have h0 : 0 < 2 * n := by omega
  set φ : ℕ → ℝ := fun k => if hk : k < 2 * n then θ ⟨k, hk⟩ else θ ⟨0, h0⟩ + 2 * π with hφ
  have hφk : ∀ k (hk : k < 2 * n), φ k = θ ⟨k, hk⟩ := fun k hk => dif_pos hk
  obtain ⟨K, hK⟩ := exists_polygonAngles hn (φ := φ) (fun k hk => by
    rw [hφk k hk]
    by_cases hk' : k + 1 < 2 * n
    · rw [hφk _ hk']
      exact hθ (Fin.lt_def.2 (Nat.lt_succ_self k))
    · rw [hφ]
      simp only [hk', dite_false]
      linarith [(hmem ⟨k, hk⟩).1.2, (hmem ⟨0, h0⟩).1.1]) (by simp [hφ, h0])
  have hind : ∀ q : ℕ, ∀ t, P.IsCornerAt f e (t + 2 * π * q) ↔ P.IsCornerAt f e t := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      intro t
      rw [← ih t, ← hper (t + 2 * π * q)]
      push_cast
      ring_nf
  have hθq : ∀ q k : ℕ, K.θ (k + 2 * n * q) = K.θ k + 2 * π * q := fun q k => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show k + 2 * n * (q + 1) = k + 2 * n * q + 2 * n by ring, K.add_turn, ih]
      push_cast
      ring
  refine ⟨K, fun k => ?_, fun t ht hc => ?_⟩
  · have hk := Nat.mod_lt k h0
    rw [← Nat.mod_add_div k (2 * n), hθq, hind, hK _ hk, hφk _ hk]
    exact (hmem _).2
  · have ht0 : 0 ≤ t := (hmem ⟨0, h0⟩).1.1.trans (by rwa [← hφk 0 h0, ← hK 0 h0])
    set q := ⌊t / (2 * π)⌋₊
    have hπ := Real.two_pi_pos
    have h1 : (q : ℝ) ≤ t / (2 * π) := Nat.floor_le (by positivity)
    have h2 : t / (2 * π) < q + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hπ] at h1
    rw [div_lt_iff₀ hπ] at h2
    have hc' : P.IsCornerAt f e (t - 2 * π * q) := by
      rw [← hind q]
      simpa using hc
    obtain ⟨k, hk⟩ : t - 2 * π * q ∈ range θ := hrange ▸ ⟨⟨by linarith, by linarith⟩, hc'⟩
    exact ⟨k + 2 * n * q, by rw [hθq, hK _ k.2, hφk _ k.2, hk]; ring⟩

/-- The sides between the corners `θ` lie on the curves `i`, alternately of the first and of the
second family, are open in them, and have one end in each of the tuples `x`, `y`. -/
structure IsAlternating (P : CurvePair S d) (e : ℂ → S) (x y : SymmetricProductSpace S d)
    (K : PolygonAngles n) (i : ℕ → Fin d) : Prop where
  side : ∀ k, ∀ ζ ∈ arc (K.θ k) (K.θ (k + 1)), e ζ ∈ P.circles k.bodd (i k)
  side_open : ∀ k, ∀ ζ ∈ arc (K.θ k) (K.θ (k + 1)), ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ,
    e ξ ∈ P.circles k.bodd (i k) → ξ ∈ arc (K.θ k) (K.θ (k + 1))
  mem_iff : ∀ k, e (circlePoint (K.θ k)) ∈ points x ↔ e (circlePoint (K.θ (k + 1))) ∈ points y
  mem_iff' : ∀ k, e (circlePoint (K.θ k)) ∈ points y ↔ e (circlePoint (K.θ (k + 1))) ∈ points x

/-- **The sides of a polygon disc**, read from a corner where a side on the first family starts. -/
theorem exists_isAlternating (h : P.IsPolygonDisc f e) (hn : 0 < n)
    (hm : {p : P.Crossing | P.IsCorner f p}.ncard = 2 * n)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) (hdef : P.HasDefect x y f) :
    ∃ (K : PolygonAngles n) (i : ℕ → Fin d),
      IsCornerAngles P f e K ∧ IsAlternating P e x y K i := by
  obtain ⟨K, hK⟩ := exists_isCornerAngles h hn hm
  have hlt : ∀ k, K.θ k < K.θ (k + 1) := fun k => K.strictMono (Nat.lt_succ_self k)
  choose c i hi hi' hxy hyx using fun k => h.exists_side_ends hxT hyT hdef (hlt k)
    (K.lt_add_turn (by omega)) (hK.isCornerAt k) (hK.isCornerAt (k + 1)) fun t ht htc => by
      obtain ⟨l, rfl⟩ := hK.exists_eq t ((K.strictMono.monotone (Nat.zero_le k)).trans ht.1.le) htc
      have h1 := K.strictMono.lt_iff_lt.1 ht.1
      have h2 := K.strictMono.lt_iff_lt.1 ht.2
      omega
  have hu : ∀ k, ∀ ζ ∈ arc (K.θ k) (K.θ (k + 1)), e ζ ∈ P.union (c k) := fun k ζ hζ =>
    mem_iUnion.2 ⟨i k, hi k ζ hζ⟩
  have hc : ∀ k, c (k + 1) = !c k := fun k =>
    h.family_ne (hlt k) (hlt (k + 1)) (hK.isCornerAt (k + 1)) (hu k) (hu (k + 1))
  by_cases h0 : c 0 = false
  · have hck : ∀ k, c k = k.bodd := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => rw [hc, ih, Nat.bodd_succ]
    exact ⟨K, i, hK, fun k => hck k ▸ hi k, fun k => hck k ▸ hi' k, hxy, hyx⟩
  · have hck : ∀ k, c (k + 1) = k.bodd := fun k => by
      induction k with
      | zero => rw [hc, Bool.eq_true_of_not_eq_false h0]; rfl
      | succ k ih => rw [hc, ih, Nat.bodd_succ]
    exact ⟨K.rotate, fun k => i (k + 1), hK.rotate, fun k => hck k ▸ hi (k + 1),
      fun k => hck k ▸ hi' (k + 1), fun k => hxy (k + 1), fun k => hyx (k + 1)⟩

omit [RiemannSurface S] in
/-- Sides that start at the points of one tuple are on different curves. -/
theorem hasSides_of_mem_points {K : PolygonAngles n} {c : Bool} {i : Fin n → Fin d}
    (he : InjOn e (closedBall 0 1))
    (hside : ∀ k : Fin n, ∀ ζ ∈ arc (K.θ (2 * k)) (K.θ (2 * k + 1)), e ζ ∈ P.circles c (i k))
    (hopen : ∀ k : Fin n, ∀ ζ ∈ arc (K.θ (2 * k)) (K.θ (2 * k + 1)),
      ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ, e ξ ∈ P.circles c (i k) →
        ξ ∈ arc (K.θ (2 * k)) (K.θ (2 * k + 1)))
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hx : ∀ k : Fin n, e (circlePoint (K.θ (2 * k))) ∈ points x) :
    HasSides e K (P.circles c) i := by
  have hle : ∀ k : Fin n, K.θ (2 * k) ∈ Icc (K.θ (2 * k)) (K.θ (2 * k + 1)) := fun k =>
    left_mem_Icc.2 (K.strictMono (Nat.lt_succ_self _)).le
  have hcb : ∀ t, circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_circlePoint t).le
  refine ⟨fun k l hkl => K.injective_circlePoint hle (he (hcb _) (hcb _) ?_), hside, hopen⟩
  exact eq_of_mem_points_circle hxT (hx k) (hx l) (hside k _ ⟨_, hle k, rfl⟩)
    (hkl ▸ hside l _ ⟨_, hle l, rfl⟩)

open Classical in
/-- The points of the tuple of the even corners. -/
theorem points_eq_roots (h : P.IsPolygonDisc f e)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) (hdef : P.HasDefect x y f)
    (hne : ∀ q, q ∈ points x ∨ q ∈ points y → q ∉ interior (P.polygonSet f))
    {K : PolygonAngles n} (hK : IsCornerAngles P f e K) {z : SymmetricProductSpace S d}
    (hz : z = x ∨ z = y) (hzT : z ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hmem : ∀ k, e (circlePoint (K.θ k)) ∈ points z ↔ k.bodd = false) :
    points z = K.poly.roots.map e + (points z).filter (· ∉ P.polygonSet f) := by
  have hcb : ∀ t, circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_circlePoint t).le
  set L : List S := List.ofFn fun k : Fin n => e (circlePoint (K.θ (2 * k)))
  have hL : (L : Multiset S) = K.poly.roots.map e := by
    rw [K.roots_poly, Multiset.map_map, ← Fin.univ_val_map]
    rfl
  have hLmem : ∀ q, q ∈ L ↔ ∃ k : Fin n, e (circlePoint (K.θ (2 * k))) = q := fun q => by
    simp [L, List.mem_ofFn]
  obtain ⟨p₀, hp₀, -⟩ := hK.isCornerAt 0
  rw [← hL]
  refine h.points_eq hxT hyT hdef hne ⟨p₀, hp₀⟩ hz hzT (List.nodup_ofFn.2 fun k l hkl =>
    K.injective_circlePoint (s := fun k => K.θ (2 * k))
      (fun k => left_mem_Icc.2 (K.strictMono (Nat.lt_succ_self _)).le)
      (h.injOn (hcb _) (hcb _) hkl)) (fun q hq => ?_) (fun p hp => ?_) fun q hq => ?_
  · obtain ⟨k, rfl⟩ := (hLmem q).1 hq
    exact h.mem_polygonSet_of_isCornerAt _
  · obtain ⟨t, ht, he⟩ := h.exists_angle_of_isCorner (K.θ 0) hp
    obtain ⟨m, rfl⟩ := hK.exists_eq t ht.1 ⟨p, hp, he⟩
    have hm : m < 2 * n := by
      refine K.strictMono.lt_iff_lt.1 ?_
      have := K.add_turn 0
      rw [zero_add] at this
      exact this ▸ ht.2
    rw [← he, hmem m, hLmem]
    constructor
    · intro hb
      obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m.div2, by
        have := Nat.bodd_add_div2 m
        rw [hb] at this
        simpa using this.symm⟩
      exact ⟨⟨k, by omega⟩, rfl⟩
    · rintro ⟨k, hk⟩
      rw [← hmem m, ← hk, hmem]
      simp
  · obtain ⟨k, rfl⟩ := (hLmem q).1 hq
    exact hK.isCornerAt _

/-- **The model of an embedded polygon.** A chart whose closed disc is the polygon of a function
with the corners of a domain from `x` to `y`, without a point of the tuples inside, is the chart of
a model from `x` to `y`. -/
theorem exists_polygonModel [Nonempty S] {C : DiscChart S} (h : P.IsPolygonDisc f C.param)
    (hn : 0 < n) (hm : {p : P.Crossing | P.IsCorner f p}.ncard = 2 * n)
    (hxT : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hyT : y ∈ torus (P.circles false) ∩ torus (P.circles true)) (hdef : P.HasDefect x y f)
    (hne : ∀ q, q ∈ points x ∨ q ∈ points y → q ∉ interior (P.polygonSet f)) :
    ∃ M : PolygonModel n (P.circles false) (P.circles true) x y, M.chart = C := by
  classical
  obtain ⟨K, i, hK, hi⟩ := exists_isAlternating h hn hm hxT hyT hdef
  have hone : ∀ k, C.param (circlePoint (K.θ k)) ∈ points x ↔
      C.param (circlePoint (K.θ k)) ∉ points y := fun k => by
    obtain ⟨p, hp, he⟩ := hK.isCornerAt k
    rw [he]
    exact h.mem_iff_of_isCorner hxT.1 hyT.1 hdef hp
  have hb0 : ∀ k : ℕ, (2 * k).bodd = false := fun k => by simp
  have hb1 : ∀ k : ℕ, (2 * k + 1).bodd = true := fun k => by simp
  have hfilter := h.filter_points_eq hxT hyT hdef
  set R := (points x).filter (· ∉ P.polygonSet f) with hR
  have key : ∀ x' y' : SymmetricProductSpace S d, x' = x ∧ y' = y ∨ x' = y ∧ y' = x →
      C.param (circlePoint (K.θ 0)) ∈ points x' →
      ∃ M : PolygonModel n (P.circles false) (P.circles true) x' y', M.chart = C := by
    intro x' y' hxy h0
    have hx'T : x' ∈ torus (P.circles false) ∩ torus (P.circles true) := by
      rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    have hy'T : y' ∈ torus (P.circles false) ∩ torus (P.circles true) := by
      rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
    have hone' : ∀ k, C.param (circlePoint (K.θ k)) ∈ points y' ↔
        C.param (circlePoint (K.θ k)) ∉ points x' := fun k => by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hone k, not_not]
      · exact hone k
    have hnext : ∀ k, C.param (circlePoint (K.θ (k + 1))) ∈ points x' ↔
        C.param (circlePoint (K.θ k)) ∈ points y' := fun k => by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [(hi.mem_iff' k).symm, (hi.mem_iff k).symm]
    have hx' : ∀ k, C.param (circlePoint (K.θ k)) ∈ points x' ↔ k.bodd = false := fun k => by
      induction k with
      | zero => simpa using h0
      | succ k ih => rw [hnext, hone', ih, Nat.bodd_succ]; simp
    have hy' : ∀ k, C.param (circlePoint (K.rotate.θ k)) ∈ points y' ↔ k.bodd = false := fun k => by
      rw [show K.rotate.θ k = K.θ (k + 1) from rfl, hone', hx', Nat.bodd_succ]
      simp
    have hfx : (points x').filter (· ∉ P.polygonSet f) = R := by
      rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [rfl, hfilter]
    have hfy : (points y').filter (· ∉ P.polygonSet f) = R := by
      rcases hxy with ⟨-, rfl⟩ | ⟨-, rfl⟩
      exacts [hfilter, rfl]
    exact ⟨{
      chart := C
      angles := K
      mem_torus := hx'T.1
      mem_torus' := hx'T.2
      rest := R
      rest_notMem := fun q hq => h.image_closedBall ▸ (Multiset.mem_filter.1 hq).2
      points_eq := hfx ▸ points_eq_roots h hxT hyT hdef hne hK (hxy.imp And.left And.left) hx'T hx'
      points_eq' := hfy ▸ points_eq_roots h hxT hyT hdef hne hK.rotate
        (hxy.elim (fun h => Or.inr h.2) fun h => Or.inl h.2) hy'T hy'
      i := fun k => i (2 * k)
      j := fun k => i (2 * k + 1)
      sides := hasSides_of_mem_points C.injOn (fun k => hb0 k ▸ hi.side (2 * k))
        (fun k => hb0 k ▸ hi.side_open (2 * k)) hx'T fun k => (hx' _).2 (hb0 k)
      sides' := hasSides_of_mem_points C.injOn (fun k => hb1 k ▸ hi.side (2 * k + 1))
        (fun k => hb1 k ▸ hi.side_open (2 * k + 1)) hy'T fun k => (hy' _).2 (hb0 k) },
      rfl⟩
  by_cases h0 : C.param (circlePoint (K.θ 0)) ∈ points x
  · exact key x y (Or.inl ⟨rfl, rfl⟩) h0
  · exfalso
    obtain ⟨M, rfl⟩ := key y x (Or.inr ⟨rfl, rfl⟩) (by_contra fun h1 => h0 ((hone 0).2 h1))
    obtain ⟨u, hW, -, hdom, -⟩ := M.exists_singleton (isClosed_circles P false)
      (isClosed_circles P true) (pairwise_disjoint_circles P false)
      (pairwise_disjoint_circles P true) P.dense_off (f := f)
      (fun q hq => h.eq_one_of_mem_image_ball hq) (fun q hq => h.eq_zero_of_notMem_image hq)
    obtain ⟨p, hp, he⟩ := hK.isCornerAt 0
    have hcount := P.count_eq_of_hasDefect_swap hdef (P.hasDefect_of_isDomain hdom) p
    have h1 := hone 0
    rw [he, ← Multiset.count_pos, ← Multiset.count_pos, hcount] at h1
    exact iff_not_self h1

end FurtherProofs.TautFoliation
