/-
Pieces of straight lanes along the bands as data outside boxes.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Outer
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Spanning.Band

/-!
# Pieces of lanes as data outside boxes

Pieces of straight lanes along the bands that do not meet each other, and meet given boxes only
at their ends, are data outside the boxes as soon as each of their ends continues a vertical line
of a box through a point of a boundary, and every point of a boundary is such an end.

## Main results

* `LatticeConjectures.Skein.exists_pieceLength`: lengths with given germs at both ends.
* `LatticeConjectures.Skein.ThickGraph.exists_laneOuter`: pieces of lanes are data outside boxes.
-/

open CombinatorialMapB Set Function RibbonGraphB Filter
open CategoryTheory MonoidalCategory
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

/-- Lengths along a piece of a lane with given germs at its two ends. -/
theorem exists_pieceLength {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf' : ∀ s, 0 < deriv f s) (hg' : ∀ s, 0 < deriv g s)
    (hf0 : f 0 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) (hg1 : g 1 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4))
    (hfg : f 0 < g 1) :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ (∀ s, L s ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv L s) ∧ L =ᶠ[𝓝 0] f ∧ L =ᶠ[𝓝 1] g := by
  obtain ⟨δ, ⟨h1, h2, h3, h4⟩, hδ, hδ'⟩ : ∃ δ : ℝ,
      (f δ < g (1 - δ) ∧ -(1 / 4) < f (-(2 * δ)) ∧ f δ < 5 / 4 ∧
        (-(1 / 4) < g (1 - δ) ∧ g (1 + 2 * δ) < 5 / 4)) ∧ 0 < δ ∧ δ < 1 / 4 := by
    have hfc := hf.continuous
    have hgc := hg.continuous
    have hc1 : Tendsto (fun δ => g (1 - δ) - f δ) (𝓝 0) (𝓝 (g 1 - f 0)) :=
      (by fun_prop : Continuous fun δ => g (1 - δ) - f δ).tendsto' 0 _ (by simp)
    have hc2 : Tendsto (fun δ => f (-(2 * δ))) (𝓝 0) (𝓝 (f 0)) :=
      (by fun_prop : Continuous fun δ => f (-(2 * δ))).tendsto' 0 _ (by simp)
    have hc3 : Tendsto (fun δ => g (1 - δ)) (𝓝 0) (𝓝 (g 1)) :=
      (by fun_prop : Continuous fun δ => g (1 - δ)).tendsto' 0 _ (by simp)
    have hc4 : Tendsto (fun δ => g (1 + 2 * δ)) (𝓝 0) (𝓝 (g 1)) :=
      (by fun_prop : Continuous fun δ => g (1 + 2 * δ)).tendsto' 0 _ (by simp)
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), (f δ < g (1 - δ) ∧ -(1 / 4) < f (-(2 * δ)) ∧ f δ < 5 / 4 ∧
        (-(1 / 4) < g (1 - δ) ∧ g (1 + 2 * δ) < 5 / 4)) ∧ δ < 1 / 4 := by
      filter_upwards [hc1.eventually (Ioi_mem_nhds (sub_pos.2 hfg)),
        hc2.eventually (Ioi_mem_nhds hf0.1), hf.continuous.continuousAt.eventually
          (Iio_mem_nhds hf0.2), hc3.eventually (Ioi_mem_nhds hg1.1),
        hc4.eventually (Iio_mem_nhds hg1.2), Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)]
        with δ a b c d e k
      exact ⟨⟨sub_pos.1 a, b, c, d, e⟩, k⟩
    obtain ⟨δ, ⟨hδP, hδ'⟩, hδ⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Ioi 0))).exists
    exact ⟨δ, hδP, hδ, hδ'⟩
  obtain ⟨h, hh, hh', hhf, hhg⟩ := exists_smooth_glue_of_deriv_pos hf hg (a := δ)
    (a₀ := 2 * δ) (b₀ := 1 - 2 * δ) (b := 1 - δ) (by linarith) (by linarith) (by linarith)
    (fun t _ => hf' t) (fun t _ => hg' t) h1
  have hfm := (strictMono_of_deriv_pos hf').monotone
  have hgm := (strictMono_of_deriv_pos hg').monotone
  have hbound : ∀ s ∈ Icc (-(2 * δ)) (1 + 2 * δ), h s ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) := by
    intro s hs
    rcases le_total s δ with a | a
    · rw [hhf s a]
      exact ⟨h2.trans_le (hfm hs.1), (hfm a).trans_lt h3⟩
    rcases le_total (1 - δ) s with b | b
    · rw [hhg s b]
      exact ⟨h4.1.trans_le (hgm b), (hgm hs.2).trans_lt h4.2⟩
    have hm : MonotoneOn h (Icc δ (1 - δ)) :=
      (strictMonoOn_of_deriv_pos (convex_Icc _ _) hh.continuous.continuousOn
        fun x hx => hh' x (interior_subset hx)).monotoneOn
    have ha := hm (left_mem_Icc.2 (by linarith)) ⟨a, b⟩ a
    have hb := hm ⟨a, b⟩ (right_mem_Icc.2 (by linarith)) b
    rw [hhf _ le_rfl] at ha
    rw [hhg _ le_rfl] at hb
    exact ⟨(h2.trans_le (hfm (by linarith))).trans_le ha,
      hb.trans_lt ((hgm (by linarith)).trans_lt h4.2)⟩
  set k := fun s => smoothStep (-(2 * δ)) (-δ) s * (1 - smoothStep (1 + δ) (1 + 2 * δ) s)
  have hk : ∀ s ∈ Ioo (-δ) (1 + δ), k s = 1 := fun s hs => by
    simp only [k]
    rw [smoothStep_of_ge (by linarith) hs.1.le, smoothStep_of_le (by linarith) hs.2.le]
    ring
  have hev : ∀ s ∈ Ioo (-δ) (1 + δ),
      (fun s => 1 / 2 + k s * (h s - 1 / 2)) =ᶠ[𝓝 s] h := fun s hs => by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    rw [hk t ht]; ring
  refine ⟨fun s => 1 / 2 + k s * (h s - 1 / 2),
    contDiff_const.add (((contDiff_smoothStep _ _).mul
      (contDiff_const.sub (contDiff_smoothStep _ _))).mul (hh.sub contDiff_const)),
    fun s => ?_, fun s hs => ?_,
    (hev 0 ⟨by linarith, by linarith⟩).trans (eventually_of_mem (Iic_mem_nhds hδ) hhf),
    (hev 1 ⟨by linarith, by linarith⟩).trans
      (eventually_of_mem (Ici_mem_nhds (show 1 - δ < 1 by linarith)) hhg)⟩
  · rcases lt_or_ge s (-(2 * δ)) with a | a
    · norm_num [k, smoothStep_of_le (show -(2 * δ) < -δ by linarith) a.le]
    rcases lt_or_ge (1 + 2 * δ) s with b | b
    · norm_num [k, smoothStep_of_ge (show 1 + δ < 1 + 2 * δ by linarith) b.le]
    obtain ⟨ha, hb⟩ := hbound s ⟨a, b⟩
    have hu0 := smoothStep_nonneg (-(2 * δ)) (-δ) s
    have hu1 := smoothStep_le_one (-(2 * δ)) (-δ) s
    have hv0 := smoothStep_nonneg (1 + δ) (1 + 2 * δ) s
    have hv1 := smoothStep_le_one (1 + δ) (1 + 2 * δ) s
    have hk0 : 0 ≤ k s := mul_nonneg hu0 (by linarith)
    have hk1 : k s ≤ 1 := mul_le_one₀ hu1 (by linarith) (by linarith)
    constructor <;> nlinarith
  · rw [(hev s ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv_eq]
    rcases lt_or_ge s δ with a | a
    · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Iic_mem_nhds a) hhf)]
      exact hf' s
    rcases lt_or_ge (1 - δ) s with b | b
    · rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ici_mem_nhds b) hhg)]
      exact hg' s
    exact hh' s ⟨a, b⟩

/-- A positive factor with given values near the two ends of the unit interval. -/
theorem exists_pieceFactor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ s, 0 < c s) ∧
      (∀ᶠ s in 𝓝 0, c s = a) ∧ ∀ᶠ s in 𝓝 1, c s = b := by
  refine ⟨fun s => a + smoothStep (1 / 3) (2 / 3) s * (b - a),
    contDiff_const.add ((contDiff_smoothStep _ _).mul contDiff_const), fun s => ?_, ?_, ?_⟩
  · have h3 := smoothStep_nonneg (1 / 3) (2 / 3) s
    have h4 := smoothStep_le_one (1 / 3) (2 / 3) s
    simp only
    rcases eq_or_lt_of_le h3 with h5 | h5
    · rw [← h5]; linarith
    · nlinarith [mul_pos h5 hb, mul_nonneg (sub_nonneg.2 h4) ha.le]
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with s hs
    simp only [smoothStep_of_le (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (le_of_lt hs)]
    ring
  · filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with s hs
    simp only [smoothStep_of_ge (show (1 / 3 : ℝ) < 2 / 3 by norm_num) (le_of_lt hs)]
    ring

/-- Data that agree near an end with data leaving a box vertically leave it vertically. -/
theorem IsOuterEnd.congr {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ ν γ' ν' : ℝ → ℝ × ℝ × ℝ} {b top : Bool}
    {p v : ℝ × ℝ} (h : IsOuterEnd τ γ ν b top p v) (hγ : γ' =ᶠ[𝓝 (level b)] γ)
    (hν : ν' =ᶠ[𝓝 (level b)] ν) : IsOuterEnd τ γ' ν' b top p v := by
  have ht : Tendsto (fromEnd b) (𝓝 0) (𝓝 (level b)) := by
    have := (continuous_fromEnd b).continuousAt (x := 0)
    rwa [ContinuousAt, fromEnd_zero] at this
  filter_upwards [h, ht.eventually (hγ.and hν)] with t h hs
  rw [hs.1, hs.2]
  exact h

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F}

namespace ThickGraph

variable (G : ThickGraph Γ) {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {ι : Type} {κ : Type*} [Finite κ]

/-- The velocity along a piece of a lane. -/
theorem deriv_lanePoint_comp (e : E) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {L : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (s : ℝ) (hs : L s ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) :
    deriv (fun s => G.lanePoint e u (L s)) s = deriv L s • deriv (G.lanePoint e u) (L s) :=
  (((G.contDiffAt_lane e hu hs).1.differentiableAt (by simp)).hasDerivAt.scomp s
    (hL.differentiable (by simp) s).hasDerivAt).deriv

/-- A piece of a lane run through by a length is smooth, and so is its framing. -/
theorem contDiff_lane_comp (e : E) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {L : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (hLmem : ∀ s, L s ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) :
    ContDiff ℝ ∞ (fun s => G.lanePoint e u (L s)) ∧
      ContDiff ℝ ∞ fun s => G.laneFraming e u (L s) :=
  ⟨contDiff_iff_contDiffAt.2 fun s =>
    (G.contDiffAt_lane e hu (hLmem s)).1.comp s hL.contDiffAt,
  contDiff_iff_contDiffAt.2 fun s =>
    (G.contDiffAt_lane e hu (hLmem s)).2.comp s hL.contDiffAt⟩

/-- A piece of a lane run through by a length has independent velocity and framing. -/
theorem linearIndependent_lane_comp (e : E) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {L : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) {s : ℝ} (hs : L s ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) (hs' : deriv L s ≠ 0)
    {c : ℝ} (hc : c ≠ 0) :
    LinearIndependent ℝ
      ![deriv (fun s => G.lanePoint e u (L s)) s, c • G.laneFraming e u (L s)] := by
  rw [G.deriv_lanePoint_comp e hu hL s hs]
  refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
  obtain ⟨hx, hy⟩ := LinearIndependent.pair_iff.1
    (G.independent_lane e hu hs hs') x (y * c) (by rwa [← smul_smul])
  exact ⟨hx, (mul_eq_zero.1 hy).resolve_right hc⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A piece of a lane run through by a length is the piece between the ends of the length. -/
theorem curveFigureOn_lane_comp (e : E) {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) {L : ℝ → ℝ}
    (hL : ContDiff ℝ ∞ L) (hLmem : ∀ s, L s ∈ Ioo (-(1 / 4) : ℝ) (5 / 4))
    (hLpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv L s) {c : ℝ → ℝ} (hc : ∀ s, 0 < c s) (dir : Bool)
    (X : C) :
    curveFigureOn (Icc (0 : ℝ) 1) (fun s => G.lanePoint e u (L s))
        (fun s => c s • G.laneFraming e u (L s)) (outward dir) X =
      curveFigureOn (Icc (L 0) (L 1)) (G.lanePoint e u) (G.laneFraming e u) (outward dir) X := by
  refine curveFigureOn_eq_of_change ?_ _ fun s hs =>
    ⟨rfl, ⟨deriv L s, ?_, G.deriv_lanePoint_comp e hu hL s (hLmem s)⟩, c s, hc s, rfl⟩
  · exact hL.continuous.continuousOn.image_Icc_of_monotoneOn zero_le_one
      (strictMonoOn_of_deriv_pos (convex_Icc _ _) hL.continuous.continuousOn fun x hx =>
        hLpos x (interior_subset hx)).monotoneOn
  · have := hLpos s hs
    cases dir <;> simpa [outward] using this

/-- **Pieces of lanes are data outside boxes.** Pieces of lanes along the bands that do not meet
each other and meet the boxes only at their ends are data outside the boxes, when each end goes
on vertically in a box from a point of a boundary and every point of a boundary is an end. -/
theorem exists_laneOuter {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A B : ι → Boundary C}
    (e : κ → E) (u : κ → ℝ) (hu : ∀ i, u i ∈ Ioo (-(3 / 4) : ℝ) (3 / 4))
    (dir : κ → Bool) (col : κ → C) (lim : κ → Bool → ℝ)
    (hlim : ∀ i, 0 < lim i false ∧ lim i false < lim i true ∧ lim i true < 1)
    (hapart : ∀ i i', e i = e i' → u i = u i' → ∀ t, t ∈ Icc (lim i false) (lim i true) →
      t ∈ Icc (lim i' false) (lim i' true) → i = i')
    (hend : ∀ i b, ∃ (j : ι) (top : Bool) (p : ℝ × ℝ) (φ : ℝ → ℝ) (c : ℝ),
      (p, (1, 0), col i, (b == dir i) == !top) ∈ (if top then B j else A j).pts ∧
        ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧ φ (level b) = lim i b ∧ 0 < c ∧
        IsOuterEnd (σ j) (fun s => G.lanePoint (e i) (u i) (φ s))
          (fun s => c • G.laneFraming (e i) (u i) (φ s)) b top p (1, 0))
    (hcov : ∀ j top, ∀ a ∈ (if top then B j else A j).pts, ∃ i b,
      G.lanePoint (e i) (u i) (lim i b) = σ j (facePoint top a.1))
    (hbox : ∀ i j, ∀ t ∈ Icc (lim i false) (lim i true),
      G.lanePoint (e i) (u i) t ∈ σ j '' Icc 0 1 → t = lim i false ∨ t = lim i true) :
    ∃ S₀ : Shape C, IsOuter σ A B S₀ ∧ shapePoints S₀ ⊆ G.core ∧
      shapeFigure S₀ = ⨆ i, curveFigureOn (Icc (lim i false) (lim i true))
        (G.lanePoint (e i) (u i)) (G.laneFraming (e i) (u i)) (outward (dir i)) (col i) := by
  have := Fintype.ofFinite κ
  have hu1 : ∀ i, u i ∈ Ioo (-1 : ℝ) 1 := fun i =>
    ⟨by linarith [(hu i).1], by linarith [(hu i).2]⟩
  choose j top p φ d hpts hφ hφ' hφl hd houter using hend
  have hl0 : ∀ i, φ i false 0 = lim i false := fun i => by simpa [level] using hφl i false
  have hl1 : ∀ i, φ i true 1 = lim i true := fun i => by simpa [level] using hφl i true
  choose L hL hLmem hLpos hLa hLb using fun i =>
    exists_pieceLength (hφ i false) (hφ i true) (hφ' i false) (hφ' i true)
      (by rw [hl0]; constructor <;> linarith [(hlim i).1, (hlim i).2.1, (hlim i).2.2])
      (by rw [hl1]; constructor <;> linarith [(hlim i).1, (hlim i).2.1, (hlim i).2.2])
      (by rw [hl0, hl1]; exact (hlim i).2.1)
  choose c hcd hc hca hcb using fun i => exists_pieceFactor (hd i false) (hd i true)
  set E' := (Fintype.equivFin κ).symm
  let graph : RibbonGraphB :=
    { ribbons := Fintype.card κ
      coupons := 0
      dir := fun r => dir (E' r)
      annular := fun _ => false
      legs := fun c => c.elim0
      legs_nodup := fun c => c.elim0
      legs_disjoint := fun c => c.elim0
      annular_not_leg := fun _ _ c => c.elim0 }
  let S₀ : Shape C := Shape.mk graph
    ⟨fun r => col (E' r), fun c => c.elim0⟩
    (fun r s => G.lanePoint (e (E' r)) (u (E' r)) (L (E' r) s))
    (fun r s => c (E' r) s • G.laneFraming (e (E' r)) (u (E' r)) (L (E' r) s))
    fun c => c.elim0
  have hmono : ∀ i, StrictMonoOn (L i) (Icc 0 1) := fun i =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hL i).continuous.continuousOn fun x hx =>
      hLpos i x (interior_subset hx)
  have hlevel : ∀ i b, L i (level b) = lim i b := fun i b => by
    cases b <;> simp [level, (hLa i).eq_of_nhds, (hLb i).eq_of_nhds, hl0, hl1]
  have h0 : ∀ i, L i 0 = lim i false := fun i => by simpa [level] using hlevel i false
  have h1 : ∀ i, L i 1 = lim i true := fun i => by simpa [level] using hlevel i true
  have hrange : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, L i s ∈ Icc (lim i false) (lim i true) := fun i s hs =>
    ⟨(h0 i).symm.trans_le ((hmono i).monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1),
      ((hmono i).monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2).trans_eq (h1 i)⟩
  have hband : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ((L i s, u i, 0) : ℝ × ℝ × ℝ) ∈ bandCoreDom ∧
      G.lanePoint (e i) (u i) (L i s) = G.bandMap (e i) (L i s, u i, 0) := fun i s hs => by
    obtain ⟨a, b⟩ := hrange i s hs
    obtain ⟨k0, -, k1⟩ := hlim i
    refine ⟨⟨⟨by linarith, by linarith⟩, hu i, by norm_num⟩, ?_⟩
    rw [lanePoint, if_neg (by linarith), if_pos (by linarith)]
  have hlane := fun i => G.contDiff_lane_comp (e i) (hu1 i) (hL i) (hLmem i)
  -- the behaviour at the two ends
  have hout : ∀ i b, IsOuterEnd (σ (j i b)) (fun s => G.lanePoint (e i) (u i) (L i s))
      (fun s => c i s • G.laneFraming (e i) (u i) (L i s)) b (top i b) (p i b) (1, 0) := by
    intro i b
    refine (houter i b).congr ?_ ?_ <;> cases b <;> simp only [level, Bool.false_eq_true, if_false,
      if_true]
    exacts [(hLa i).mono fun s h => congrArg (G.lanePoint (e i) (u i)) h,
      (hLb i).mono fun s h => congrArg (G.lanePoint (e i) (u i)) h,
      ((hLa i).and (hca i)).mono fun s h => by simp only [h.1, h.2],
      ((hLb i).and (hcb i)).mono fun s h => by simp only [h.1, h.2]]
  refine ⟨S₀, ⟨fun r => (hlane _).1, fun r => (hcd _).smul (hlane _).2, fun c => c.elim0,
    fun r s hs => ?_, fun c => c.elim0, fun r h => absurd h Bool.false_ne_true,
    fun r r' s hs s' hs' h => ?_, fun c => c.elim0, fun r c => c.elim0, fun c => c.elim0,
    fun b _ => ?_, fun j' t a ha => ?_, fun j' r s hs h => ?_, fun j c => c.elim0⟩, ?_, ?_⟩
  · exact G.linearIndependent_lane_comp (e (E' r)) (hu1 _) (hL _) (hLmem _ s)
      (hLpos _ s hs).ne' (hc _ s).ne'
  · obtain ⟨hm, he⟩ := hband (E' r) s hs
    obtain ⟨hm', he'⟩ := hband (E' r') s' hs'
    change G.lanePoint _ _ _ = G.lanePoint _ _ _ at h
    rw [he, he'] at h
    obtain ⟨hee, hq⟩ := G.bandMap_inj (bandCoreDom_subset hm) (bandCoreDom_subset hm') h
    obtain ⟨ht, hu', -⟩ : L (E' r) s = L (E' r') s' ∧ u (E' r) = u (E' r') ∧ (0 : ℝ) = 0 := by
      simpa only [Prod.mk.injEq] using hq
    obtain rfl := E'.injective
      (hapart _ _ hee hu' _ (hrange _ s hs) (ht ▸ hrange _ s' hs'))
    exact ⟨rfl, Or.inl ((hmono _).injOn hs hs' ht)⟩
  · exact ⟨j (E' b.1) b.2, top (E' b.1) b.2, (p (E' b.1) b.2, (1, 0), col (E' b.1),
      (b.2 == dir (E' b.1)) == !top (E' b.1) b.2), hpts _ _, rfl, rfl, hout _ _⟩
  · obtain ⟨i, b, hi⟩ := hcov j' t a ha
    refine ⟨(Fintype.equivFin κ i, b), ⟨rfl, fun c => c.elim0⟩, ?_⟩
    change G.lanePoint (e (E' _)) (u (E' _)) (L (E' _) _) = _
    rw [show E' (Fintype.equivFin κ i) = i from Equiv.symm_apply_apply _ _, hlevel, hi]
  · obtain ⟨b, hb⟩ : ∃ b, L (E' r) s = lim (E' r) b := by
      rcases hbox (E' r) j' _ (hrange _ s hs) h with a | a
      exacts [⟨false, a⟩, ⟨true, a⟩]
    exact ⟨b, ⟨rfl, fun c => c.elim0⟩,
      (hmono _).injOn hs (by cases b <;> simp [level]) (hb.trans (hlevel _ b).symm)⟩
  · rintro q (hq | hq) <;> simp only [mem_iUnion, mem_image] at hq
    · obtain ⟨r, s, hs, rfl⟩ := hq
      obtain ⟨hm, he⟩ := hband (E' r) s hs
      change G.lanePoint _ _ _ ∈ G.core
      rw [he]
      exact G.bandMap_mem_core hm
    · obtain ⟨c, -⟩ := hq
      exact c.elim0
  · have hcurve := fun i => G.curveFigureOn_lane_comp (e i) (hu1 i) (hL i) (hLmem i) (hLpos i)
      (hc i) (dir i) (col i)
    simp only [h0, h1] at hcurve
    simp only [← hcurve]
    refine Prod.ext ?_ ?_
    · ext z
      simp only [shapeFigure, curveFigureOn, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion,
        mem_ofPred_eq]
      exact E'.exists_congr fun r => Iff.rfl
    · simp only [shapeFigure, curveFigureOn, Prod.snd_iSup, iSup_eq_iUnion, iUnion_empty]
      exact range_eq_empty _

end ThickGraph

end LatticeConjectures.Skein
