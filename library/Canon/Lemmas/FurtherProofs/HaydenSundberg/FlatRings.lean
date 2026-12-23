/-
A knot near a polygon with its flat rings as a link near polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.RealisationHomotopy
import Canon.Lemmas.Kirby.DualHandles.RoundSquare
import Canon.Lemmas.Knot.Polygon.SmoothParts
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FlatSite
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingLink

/-!
# A polygon and flat rings

A polygon passes the discs of flat sites near their centres.  Then its smooth roundings form, with
the circles of the sites, links in the class of the polygon together with the squares inscribed in
the circles.

## Main definitions

* `FurtherProofs.HaydenSundberg.ringSquare`: the square inscribed in the circle of a flat site.

## Main results

* `FurtherProofs.HaydenSundberg.exists_isRoundedBy_ringLink`
-/

noncomputable section

open Set Metric Topology Function Knot PolyLink Kirby.DualHandles Diagram
open scoped Manifold ContDiff InnerProductSpace

namespace FurtherProofs.HaydenSundberg

/-! ### Points placed by flat sites -/

/-- The point of space with the coordinates of `x` in a flat site. -/
def ringPlace (c a : Fin 3 → ℝ) (x : R3) : R3 :=
  flatSite c a (⟨x 0, x 1⟩, x 2)

variable {c a : Fin 3 → ℝ}

theorem ringPlace_apply (x : R3) (j : Fin 3) : ringPlace c a x j = c j + a j * x j := by
  fin_cases j <;> simp [ringPlace, flatSite]

theorem ringPlace_comb (s : ℝ) (x y : R3) :
    (1 - s) • ringPlace c a x + s • ringPlace c a y = ringPlace c a ((1 - s) • x + s • y) := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, ringPlace_apply, smul_eq_mul]
  ring

theorem injective_ringPlace (ha : ∀ j, a j ≠ 0) : Injective (ringPlace c a) := fun x y h => by
  ext j
  have := congrArg (· j) h
  simp only [ringPlace_apply] at this
  exact mul_left_cancel₀ (ha j) (by linarith)

theorem contDiff_ringPlace : ContDiff ℝ ∞ (ringPlace c a) := by
  refine contDiff_euclidean.2 fun j => ?_
  simp only [ringPlace_apply]
  exact contDiff_const.add (contDiff_const.mul (contDiff_euclidean.1 contDiff_id j))

/-- A placed path advances as the path does. -/
theorem locDir_ringPlace (ha : ∀ j, a j ≠ 0) {q : ℝ → R3} {δ δ' : ℝ} (h : LocDir q δ)
    (hδ : δ' ≤ δ) : LocDir (fun t => ringPlace c a (q t)) δ' := fun s => by
  obtain ⟨w, m, hm, hq⟩ := h s
  refine ⟨!₂[w 0 / a 0, w 1 / a 1, w 2 / a 2], m, hm, fun x y hx hxy hy =>
    (hq x y hx hxy (hy.trans (by linarith))).trans_eq ?_⟩
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  simp [PiLp.inner_apply, Fin.sum_univ_three, ringPlace_apply]
  field_simp

/-- The path around a placed polygon. -/
theorem polygonLoop_ringPlace {n : ℕ} (w : Fin (n + 1) → R3) (t : ℝ) :
    polygonLoop (fun j => ringPlace c a (w j)) t = ringPlace c a (polygonLoop w t) := by
  simp only [polygonLoop, polygonRun_eq, AffineMap.lineMap_apply_module, ringPlace_comb]

/-- The square inscribed in the circle of a flat site. -/
def ringSquare (c a : Fin 3 → ℝ) : List R3 :=
  [flatSite c a (1, 0), flatSite c a (Complex.I, 0), flatSite c a (-1, 0),
    flatSite c a (-Complex.I, 0)]

/-! ### The unit square and the circle -/

/-- The vertices of the square inscribed in the unit circle. -/
def unitSquare : Fin 4 → R3 :=
  ![circlePt 0, circlePt (Real.pi / 2), circlePt Real.pi, circlePt (3 * Real.pi / 2)]

private theorem cos_sin_three_pi_div_two :
    Real.cos (3 * Real.pi / 2) = 0 ∧ Real.sin (3 * Real.pi / 2) = -1 := by
  rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi]
  simp

theorem ringSquare_eq (c a : Fin 3 → ℝ) :
    ringSquare c a = List.ofFn fun j => ringPlace c a (unitSquare j) := by
  simp [ringSquare, List.ofFn_succ, ringPlace, unitSquare, flatSite, cos_sin_three_pi_div_two]

theorem norm_circlePt (t : ℝ) : ‖circlePt t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [circlePt, Fin.sum_univ_three]

theorem contDiff_circlePt : ContDiff ℝ ∞ circlePt :=
  contDiff_euclidean.2 fun j => by
    fin_cases j
    · simpa using Real.contDiff_cos
    · simpa using Real.contDiff_sin
    · simpa using contDiff_const

theorem norm_unitSquare (j : Fin 4) : ‖unitSquare j‖ = 1 := by
  fin_cases j <;> exact norm_circlePt _

theorem norm_polygonLoop_unitSquare_le (t : ℝ) : ‖polygonLoop unitSquare t‖ ≤ 1 := by
  rw [← mem_closedBall_zero_iff]
  simp only [polygonLoop, polygonRun_eq]
  refine (convex_closedBall _ _).lineMap_mem ?_ ?_ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ <;>
    exact mem_closedBall_zero_iff.2 (norm_unitSquare _).le

theorem injective_unitSquare : Injective unitSquare := by
  intro i j h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  fin_cases i <;> fin_cases j <;>
    simp [unitSquare, circlePt, cos_sin_three_pi_div_two] at h0 h1 ⊢ <;> linarith

/-- **The unit square is pushed out to the circle** through curves in the closed disc that stay away
from its middle. -/
theorem exists_round_unitSquare : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
    (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧ ∃ δ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      LocDir (fun t => (1 - u) • polygonLoop unitSquare t + u • circlePt (θ t)) δ ∧
      (∀ t, ∃ w : ℂ, ‖w‖ ≤ 1 ∧ 9 / 20 ≤ ‖w‖ ^ 2 ∧ ∀ c a,
        ringPlace c a ((1 - u) • polygonLoop unitSquare t + u • circlePt (θ t)) =
          flatSite c a (w, 0)) ∧
      ∀ s t, (1 - u) • polygonLoop unitSquare s + u • circlePt (θ s) =
        (1 - u) • polygonLoop unitSquare t + u • circlePt (θ t) →
          ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨γ, h⟩ := FarFloer.HaydenSundberg.realises_polygonLoop (m := fun _ : Fin 1 => 3)
    (v := fun _ => unitSquare) fun _ => injective_unitSquare
  obtain ⟨θ, h1, h2, h3, δ, hδ, H⟩ := h.exists_round_square (i := 0) rfl
  refine ⟨θ, h1, h2, h3, δ, hδ, fun u hu => ⟨(H u hu).1, fun t => ?_, (H u hu).2.2⟩⟩
  obtain ⟨hz, hn⟩ := (H u hu).2.1 t
  have hle : ‖(1 - u) • polygonLoop unitSquare t + u • circlePt (θ t)‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 ((convex_closedBall (0 : R3) 1)
      (mem_closedBall_zero_iff.2 (norm_polygonLoop_unitSquare_le t))
      (mem_closedBall_zero_iff.2 (norm_circlePt _).le) (sub_nonneg.2 hu.2) hu.1 (by ring))
  set y := (1 - u) • polygonLoop unitSquare t + u • circlePt (θ t)
  have hsq : ‖(⟨y 0, y 1⟩ : ℂ)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
    ring
  refine ⟨⟨y 0, y 1⟩, ?_, hsq ▸ hn, fun c a => by rw [ringPlace, hz]⟩
  have : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith [norm_nonneg y])

/-! ### Mollified paths -/

/-- **The class of a path with smooth components.**  Mollify some components of a base path, by a
bump of small radius, and let the others be as they are, which are smooth.  The links near the path
are isotopic to the link that arises. -/
theorem exists_nearIso_mollify {n : ℕ} {p : Fin n → ℝ → R3} (hc : ∀ i, Continuous (p i))
    (hp : ∀ i, Function.Periodic (p i) (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ)
    (hinj : ∀ i j s t, p i s = p j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hl : ∀ i, LocDir (p i) δ) {S : Set (Fin n)} (hS : ∀ i ∈ S, ContDiff ℝ ∞ (p i)) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ η → ∃ L : Link 𝓘(ℝ, R3) R3 n,
      NearIso p L ∧ (∀ i ∈ S, ∀ t, L i t = p i t) ∧ ∀ i ∉ S, ∀ t, L i t = mollify φ (p i) t := by
  obtain ⟨d, hd, hfar⟩ := exists_farSep (K := Unit) (fun _ => p)
    (fun i => (hc i).comp continuous_snd) (fun _ => hp) (fun _ => hinj) (half_pos hδ)
  obtain ⟨η, hη, H⟩ := Link.exists_isNear_eqOn hc hp hδ hinj hl
    (A := fun i => {_t | i ∈ S}) (fun _ => isOpen_const) (fun _ _ => Iff.rfl)
    (fun i t ht => (hS i ht).contDiffWithinAt) one_pos (fun i => by
      by_cases h : i ∈ S <;> simp [h]) (ρ := δ / 4) (ε := d / 3) (by linarith) (by linarith)
  refine ⟨η, hη, fun φ hφ => ?_⟩
  obtain ⟨L, hL, h1, h0⟩ := H φ hφ
  exact ⟨L, ⟨δ / 4, by linarith, d / 3, by linarith, fun L' hL' =>
    Link.isotopic_of_isNear (half_pos hδ) (by linarith) (hfar ()) hl (by linarith) L' L hL' hL⟩,
    fun i hi t => h1 i t hi, fun i hi t => h0 i t hi⟩

/-! ### The class of the knot with its rings -/

variable {r m : ℕ} {c a : Fin r → Fin 3 → ℝ} {v : Fin (m + 1) → R3}

/-- A polygon with curves between the inscribed squares and the circles of flat sites. -/
def ringStage (c a : Fin r → Fin 3 → ℝ) (v : Fin (m + 1) → R3) (θ : ℝ → ℝ) (u : ℝ) :
    Fin (r + 1) → ℝ → R3 :=
  Fin.cons (polygonLoop v) fun i t =>
    ringPlace (c i) (a i) ((1 - u) • polygonLoop unitSquare t + u • circlePt (θ t))

/-- **The squares are pushed out to the rings** off the polygon, which passes the discs near their
centres. -/
theorem exists_ringStage (ha : ∀ i j, 0 < a i j)
    (hκ : IsTwistSites (𝓡 3) fun i => flatSite (c i) (a i))
    (hv : InjOn (polygonPoint fun _ : Fin 1 => v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hfree : ∀ i t w, ‖w‖ ≤ 1 → polygonLoop v t = flatSite (c i) (a i) (w, 0) → ‖w‖ ^ 2 < 9 / 20) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧
      (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧ ∃ δ, 0 < δ ∧ ∀ u ∈ Icc (0 : ℝ) 1,
        (∀ i, LocDir (ringStage c a v θ u i) δ) ∧
        ∀ i j s t, ringStage c a v θ u i s = ringStage c a v θ u j t →
          i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨θ, h1, h2, h3, δ, hδ, H⟩ := exists_round_unitSquare
  obtain ⟨δ', hδ', hl⟩ := exists_locDir_polygonLoop hv
  refine ⟨θ, h1, h2, h3, min δ δ', lt_min hδ hδ', fun u hu => ?_⟩
  obtain ⟨hd, hw, hi⟩ := H u hu
  have h0 : LocDir (polygonLoop v) (min δ δ') := fun s => by
    obtain ⟨w, μ, hμ, h⟩ := hl 0 s
    exact ⟨w, μ, hμ, h.mono le_rfl (by linarith [min_le_right δ δ'])⟩
  refine ⟨Fin.cases h0 fun i => locDir_ringPlace (fun j => (ha i j).ne') hd (min_le_left _ _), ?_⟩
  have hk : ∀ i s t, polygonLoop v s ≠
      ringPlace (c i) (a i) ((1 - u) • polygonLoop unitSquare t + u • circlePt (θ t)) :=
    fun i s t h => by
      obtain ⟨w, hw1, hw2, hw3⟩ := hw t
      exact (hfree i s w hw1 (h.trans (hw3 _ _))).not_ge hw2
  refine Fin.cases (Fin.cases (fun s t h => ⟨rfl, (polygonLoop_injective hv 0 0 s t h).2⟩)
    fun j s t h => absurd h (hk j s t)) fun i => Fin.cases (fun s t h => absurd h.symm (hk i t s))
      fun j s t h => ?_
  obtain rfl : i = j := by
    by_contra hij
    obtain ⟨w, hw1, -, hw3⟩ := hw s
    obtain ⟨w', hw1', -, hw3'⟩ := hw t
    have h' : flatSite (c i) (a i) (w, 0) = flatSite (c j) (a j) (w', 0) :=
      (hw3 _ _).symm.trans (h.trans (hw3' _ _))
    exact disjoint_left.1 (hκ.disjoint hij) ⟨_, ⟨mem_closedBall_zero_iff.2 hw1, by simp⟩, rfl⟩
      ⟨_, ⟨mem_closedBall_zero_iff.2 hw1', by simp⟩, h'.symm⟩
  exact ⟨rfl, hi s t (injective_ringPlace (fun j => (ha i j).ne') h)⟩

theorem ringStage_comb (θ : ℝ → ℝ) (s : ℝ) (i : Fin (r + 1)) (t : ℝ) :
    (1 - s) • ringStage c a v θ 1 i t + s • ringStage c a v θ 0 i t =
      ringStage c a v θ (1 - s) i t := by
  cases i using Fin.cases with
  | zero => show (1 - s) • polygonLoop v t + s • polygonLoop v t = polygonLoop v t; module
  | succ i =>
    refine (ringPlace_comb _ _ _).trans (congrArg (ringPlace (c i) (a i)) ?_)
    module

theorem continuous_ringStage {θ : ℝ → ℝ} (hθ : Continuous θ) (u : ℝ) (i : Fin (r + 1)) :
    Continuous (ringStage c a v θ u i) := by
  cases i using Fin.cases with
  | zero => exact continuous_polygonLoop v
  | succ i =>
    have h : Continuous fun t => circlePt (θ t) := contDiff_circlePt.continuous.comp hθ
    exact contDiff_ringPlace.continuous.comp (((continuous_polygonLoop unitSquare).const_smul
      (1 - u)).add (h.const_smul u))

theorem periodic_ringStage {θ : ℝ → ℝ} (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) (u : ℝ)
    (i : Fin (r + 1)) : Function.Periodic (ringStage c a v θ u i) (2 * Real.pi) := by
  cases i using Fin.cases with
  | zero => exact polygonLoop_periodic v
  | succ i =>
    refine fun t => congrArg (ringPlace (c i) (a i)) ?_
    rw [polygonLoop_periodic, hθ]
    simp [circlePt]

/-- A lift of a map of the circle to itself of degree one is onto. -/
theorem surjective_of_add_two_pi {θ : ℝ → ℝ} (hc : Continuous θ)
    (h : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) : Surjective θ := fun τ => by
  have hk := Link.add_int_mul_two_pi_of_add_two_pi h 0
  have hπ := Real.two_pi_pos
  have h1 := Int.floor_le ((τ - θ 0) / (2 * Real.pi))
  have h2 := (Int.lt_floor_add_one ((τ - θ 0) / (2 * Real.pi))).le
  rw [le_div_iff₀ hπ] at h1
  rw [div_le_iff₀ hπ] at h2
  refine mem_range_of_exists_le_of_exists_ge hc ⟨_, (hk ⌊(τ - θ 0) / (2 * Real.pi)⌋).trans_le ?_⟩
    ⟨_, le_of_le_of_eq ?_ (hk (⌊(τ - θ 0) / (2 * Real.pi)⌋ + 1)).symm⟩
  · linarith
  · push_cast
    linarith

/-- **A polygon with its flat rings.**  A polygon passes the discs of flat sites near their centres.
Then its mollifications by bumps of small radius form, with the circles of the sites, links in the
class of the polygon together with the inscribed squares. -/
theorem exists_isRoundedBy_ringLink (ha : ∀ i j, 0 < a i j)
    (hκ : IsTwistSites (𝓡 3) fun i => flatSite (c i) (a i))
    (hv : InjOn (polygonPoint fun _ : Fin 1 => v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hfree : ∀ i t w, ‖w‖ ≤ 1 → polygonLoop v t = flatSite (c i) (a i) (w, 0) → ‖w‖ ^ 2 < 9 / 20) :
    ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ η →
      ∃ (K : Link (𝓡 3) R3 1)
        (hK : Disjoint K.carrier (twistCircles fun i => flatSite (c i) (a i))),
        (∀ t, K 0 t = mollify φ (polygonLoop v) t) ∧ IsRoundedBy
          (Fin.cons (List.ofFn v) fun i => ringSquare (c i) (a i)) (ringLink hκ hK) := by
  obtain ⟨θ, h1, h2, h3, δ, hδ, H⟩ := exists_ringStage ha hκ hv hfree
  have hc := fun u => continuous_ringStage (c := c) (a := a) (v := v) h1.continuous u
  have hp := fun u => periodic_ringStage (c := c) (a := a) (v := v) h3 u
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨η, hη, Hη⟩ := exists_nearIso_mollify (hc 1) (hp 1) hδ (H 1 h11).2 (H 1 h11).1
    (S := range Fin.succ) (by
      rintro _ ⟨i, rfl⟩
      have h : ContDiff ℝ ∞ fun t => ringPlace (c i) (a i) (circlePt (θ t)) :=
        contDiff_ringPlace.comp (contDiff_circlePt.comp h1)
      convert h using 2 with t
      simp [ringStage])
  refine ⟨η, hη, fun φ hφ => ?_⟩
  obtain ⟨L, hL, hs, h0⟩ := Hη φ hφ
  have hs' : ∀ i t, L i.succ t = flatSite (c i) (a i) (Circle.exp (θ t), 0) := fun i t => by
    rw [hs _ ⟨i, rfl⟩]
    simp [ringStage, ringPlace, flatSite, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hK : Disjoint (L.sublink ⟨fun _ : Fin 1 => 0, fun _ _ _ => Subsingleton.elim _ _⟩).carrier
      (twistCircles fun i => flatSite (c i) (a i)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨_, rfl⟩, s, rfl⟩ hx
    obtain ⟨i, ⟨w, _⟩, ⟨hw, rfl⟩, hx⟩ := mem_iUnion.1 hx
    obtain ⟨τ, hτ⟩ := Circle.exp_surjective ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    obtain ⟨t, rfl⟩ := surjective_of_add_two_pi h1.continuous h3 τ
    have h := (hs' i t).trans
      ((congrArg (fun z : Circle => flatSite (c i) (a i) (z, 0)) hτ).trans hx)
    exact (Fin.succ_ne_zero i) (L.injective h).1
  refine ⟨_, hK, fun t => h0 0 (by simp) t, ?_⟩
  have hiso : (ringLink hκ hK).IsotopicB L := by
    refine Link.isotopic_of_reparam (Fin.cons id fun _ => θ) ?_ ?_ ?_ ?_
    · exact Fin.cases contDiff_id fun _ => h1
    · exact Fin.cases (fun t => by simp) fun _ => h2
    · exact Fin.cases (fun t => rfl) fun _ => h3
    · exact Fin.cases (fun t => rfl) hs'
  have hsq : NearIso (ringStage c a v θ 0) L := by
    refine NearIso.of_segment (hc 1) (hc 0) (hp 1) (hp 0) hδ (fun s hs => ?_) (fun s hs => ?_) hL
    · simp only [ringStage_comb]
      exact (H (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2
    · simp only [ringStage_comb]
      exact (H (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1
  let n : Fin (r + 1) → ℕ := Fin.cons m fun _ => 3
  let w : (i : Fin (r + 1)) → Fin (n i + 1) → R3 := Fin.cases v fun i j =>
    ringPlace (c i) (a i) (unitSquare j)
  have hw : (fun i => polygonLoop (w i)) = ringStage c a v θ 0 := by
    refine funext (Fin.cases rfl fun i => funext fun t => ?_)
    refine (polygonLoop_ringPlace unitSquare t).trans ?_
    simp [ringStage]
  have hwl : (fun i => List.ofFn (w i)) =
      Fin.cons (List.ofFn v) fun i => ringSquare (c i) (a i) :=
    funext (Fin.cases rfl fun i => (ringSquare_eq _ _).symm)
  rw [← hwl]
  refine (isRoundedBy_ofFn (Fin.cases (fun i j h => ?_) fun i => ?_) (hw ▸ hsq)).trans_isotopic
    hiso.symm
  · exact congrArg (·.1.2) (@hv (⟨0, i⟩, 0) ⟨mem_univ _, by simp⟩ (⟨0, j⟩, 0) ⟨mem_univ _, by simp⟩
      ((polygonPath_zero v i).trans (h.trans (polygonPath_zero v j).symm)))
  · exact (injective_ringPlace fun j => (ha i j).ne').comp injective_unitSquare

end FurtherProofs.HaydenSundberg

end
