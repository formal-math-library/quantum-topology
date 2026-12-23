/-
Boxes along a closed curve, between the windows that it crosses.
-/
import Canon.Lemmas.Kirby.DiskValue.Core
import Canon.Lemmas.Kirby.DiskValue.Tube
import Canon.Lemmas.FurtherNotions.KirbyCable.Ends
import Canon.Lemmas.RibbonGraph.OpenCube

/-!
# Chains of boxes

A closed curve runs through windows.  Between two windows a long thin box lies along the curve, and
its ends fit into the windows.

## Main definitions

* `Kirby.DiskValue.sideChart`: the highest or the lowest third of a window.
* `Kirby.DiskValue.IsPassage`: a tube passes through a window.
* `Kirby.DiskValue.IsCrossing`: a band passes through a window.

## Main results

* `Kirby.DiskValue.exists_tubeChain`: the boxes between the windows, inside a tube.
* `Kirby.DiskValue.exists_chain`: the boxes between the windows, along a band.
-/

open Set Filter RibbonGraphB FurtherNotions.KirbyCable
open scoped ContDiff Topology

noncomputable section

namespace Kirby.DiskValue

/-- The highest or the lowest third of a window. -/
def sideChart {ι : Type*} (Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (s : ι × Bool) (q : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  Ω s.1 (q.1, q.2.1, (q.2.2 + 2 * level s.2) / 3)

/-- **A passage**: the tube `D` passes through the window `Ω i`.  Against the time it runs upwards
for `dir = true` and downwards otherwise, over the place `y`. -/
structure IsPassage {ι : Type*} (D : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (i : ι)
    (dir : Bool) (y μ β : ℝ) (ψ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ψ
  deriv_pos : ∀ v ∈ Icc (-7 / 12 : ℝ) (7 / 12), 0 < deriv ψ v
  pos : 0 < μ ∧ 0 < β
  mem : y ∈ Ioo (0 : ℝ) 1
  eq : ∃ τ > 0, ∀ v ∈ Icc (-7 / 12 : ℝ) (7 / 12), ∀ u w : ℝ, |u| < τ → |w| < τ →
    D (ψ v, u, w) = Ω i (1 / 2 + β * w, y - outward dir * (μ * u), 1 / 2 - outward dir * v)

/-- **A crossing**: the band `a`, moved a little in the direction of the depth and drawn by `G`,
passes through the window `Ω i`. -/
abbrev IsCrossing {ι : Type*} (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (a : ℝ × ℝ → ℝ × ℝ × ℝ) : ι → Bool → ℝ → ℝ → ℝ → (ℝ → ℝ) → Prop :=
  IsPassage (fun q => G (a (q.1, q.2.1) + (0, -q.2.2, 0))) Ω

/-- The time at which a crossing reaches the height `z` of the end `e` of a box. -/
theorem exists_time {f : Bool → ℝ → ℝ} (hf : ∀ e, ContDiff ℝ ∞ (f e))
    (hf' : ∀ e, ∀ v ∈ Icc (-7 / 12 : ℝ) (7 / 12), 0 < deriv (f e) v)
    (h : f true (7 / 12) < f false (-7 / 12)) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z ∈ Icc (0 : ℝ) 1, deriv θ z < 0) ∧
      ∀ e z, outward (!e) * (z - level e) ≤ 7 / 20 →
        θ z = f e (outward e * (2 / 9 + 5 / 6 * (outward (!e) * (z - level e)))) := by
  have hm : ∀ e, StrictMonoOn (f e) (Icc (-7 / 12) (7 / 12)) := fun e =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hf e).continuous.continuousOn
      fun v hv => hf' e v (interior_subset hv)
  have hd : ∀ e (c d t : ℝ), c + d * t ∈ Icc (-7 / 12 : ℝ) (7 / 12) → 0 < d →
      0 < deriv (fun t => f e (c + d * t)) t := fun e c d t ht h0 => by
    have h1 : HasDerivAt (fun t => f e (c + d * t)) (deriv (f e) (c + d * t) * (d * 1)) t :=
      ((hf e).differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul d).const_add c)
    rw [h1.deriv, mul_one]
    exact mul_pos (hf' e _ ht) h0
  obtain ⟨g, hg, hg', hg0, hg1⟩ := exists_smooth_glue_of_deriv_pos
    (f := fun t => f true (2 / 9 + 5 / 6 * t)) (g := fun t => f false (-19 / 18 + 5 / 6 * t))
    (a := 7 / 20) (a₀ := 2 / 5) (b₀ := 3 / 5) (b := 13 / 20) ((hf true).comp (by fun_prop))
    ((hf false).comp (by fun_prop)) (by norm_num) (by norm_num) (by norm_num)
    (fun t ht => hd _ _ _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by norm_num))
    (fun t ht => hd _ _ _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by norm_num))
    (((hm true).monotoneOn (by norm_num) (by norm_num) (by norm_num)).trans_lt
      (h.trans_le ((hm false).monotoneOn (by norm_num) (by norm_num) (by norm_num))))
  refine ⟨fun z => g (1 - z), hg.comp (by fun_prop), fun z hz => ?_, fun e z hz => ?_⟩
  · have h1 : HasDerivAt (fun z => g (1 - z)) (deriv g (1 - z) * -1) z :=
      (hg.differentiable (by simp) _).hasDerivAt.comp z ((hasDerivAt_id z).const_sub 1)
    rw [h1.deriv, mul_neg_one, neg_lt_zero]
    rcases lt_or_ge (1 - z) (7 / 20) with h2 | h2
    · rw [EventuallyEq.deriv_eq ((gt_mem_nhds h2).mono fun t ht => hg0 t (le_of_lt ht))]
      exact hd _ _ _ _ ⟨by linarith [hz.2], by linarith⟩ (by norm_num)
    rcases lt_or_ge (13 / 20) (1 - z) with h3 | h3
    · rw [EventuallyEq.deriv_eq ((lt_mem_nhds h3).mono fun t ht => hg1 t (le_of_lt ht))]
      exact hd _ _ _ _ ⟨by linarith, by linarith [hz.1]⟩ (by norm_num)
    · exact hg' _ ⟨h2, h3⟩
  · cases e <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true] at hz ⊢
    · rw [hg1 _ (by linarith)]
      congr 1
      ring
    · rw [hg0 _ (by linarith)]
      congr 1
      ring

/-- The coordinates in a tube of a box over the times `θ`. -/
def tubeCoord (θ : ℝ → ℝ) (ε : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (θ q.2.2, 2 * ε * (3 / 4 - q.2.1), ε * (q.1 - 1 / 2))

/-- The end `e` of a box in the window that it reaches. -/
theorem sideChart_endMap {ι : Type*} (Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (i : ι) (e dir : Bool)
    (y μ β ε : ℝ) (q : ℝ × ℝ × ℝ) :
    sideChart Ω (i, xor e dir) (endMap e (xor e dir) y (2 * ε * μ) (ε * β) q) =
      Ω i (1 / 2 + β * (ε * (q.1 - 1 / 2)), y - outward dir * (μ * (2 * ε * (3 / 4 - q.2.1))),
        1 / 2 - outward dir * (outward e *
          (2 / 9 + 5 / 6 * (outward (!e) * (q.2.2 - level e))))) := by
  refine congrArg (Ω i) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> cases e <;> cases dir <;>
    simp only [endMap, outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true, Bool.xor_false, Bool.xor_true] <;> ring

/-- The coordinates of a point of the cube. -/
theorem coord_mem_Icc {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :
    q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨hq.1.1, hq.2.1⟩, ⟨hq.1.2.1, hq.2.2.1⟩, hq.1.2.2, hq.2.2.2⟩

/-- The end `e` of the box over the times `θ`, at a crossing. -/
theorem IsPassage.eventuallyEq {ι : Type*} {D : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {i : ι} {dir : Bool} {y μ β : ℝ} {ψ θ : ℝ → ℝ}
    (h : IsPassage D Ω i dir y μ β ψ) {e : Bool}
    (hθ : ∀ z, outward (!e) * (z - level e) ≤ 7 / 20 →
      θ z = ψ (outward e * (2 / 9 + 5 / 6 * (outward (!e) * (z - level e))))) :
    ∃ τ > 0, ∀ ε > 0, 2 * ε ≤ τ → ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      outward (!e) * (q.2.2 - level e) < 7 / 20 →
      D ∘ tubeCoord θ ε =ᶠ[𝓝 q]
        sideChart Ω (i, xor e dir) ∘ endMap e (xor e dir) y (2 * ε * μ) (ε * β) := by
  obtain ⟨τ, hτ, h⟩ := h.eq
  refine ⟨τ, hτ, fun ε hε hετ q hq hz => ?_⟩
  obtain ⟨hq1, hq2, hq3⟩ := coord_mem_Icc hq
  have h1 : ∀ᶠ q' : ℝ × ℝ × ℝ in 𝓝 q, |3 / 4 - q'.2.1| < 1 ∧ |q'.1 - 1 / 2| < 1 ∧
      outward (!e) * (q'.2.2 - level e) ∈ Ioo (-1 / 2 : ℝ) (7 / 20) := by
    refine .and ?_ (.and ?_ ?_)
    · refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      exact abs_lt.2 ⟨by linarith [hq2.2], by linarith [hq2.1]⟩
    · refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
      exact abs_lt.2 ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
    · refine ContinuousAt.eventually_mem (by fun_prop) (Ioo_mem_nhds ?_ hz)
      cases e <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
        Bool.false_eq_true] <;> linarith [hq3.1, hq3.2]
  filter_upwards [h1] with q' ⟨h2, h3, h4⟩
  rw [Function.comp_apply, tubeCoord, hθ _ h4.2.le, h _ ?_ _ _ ?_ ?_, Function.comp_apply,
    sideChart_endMap]
  · generalize outward (!e) * (q'.2.2 - level e) = t at h4
    cases e <;> simp only [outward, if_true, if_false, Bool.false_eq_true] <;> constructor <;>
      linarith [h4.1, h4.2]
  · rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith
  · rw [abs_mul, abs_of_pos hε]
    nlinarith

variable {A G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {ι : Type*} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

theorem contDiff_tubeCoord {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (ε : ℝ) :
    ContDiff ℝ ∞ (tubeCoord θ ε) := by
  unfold tubeCoord
  fun_prop

/-- A box whose time decreases has the other orientation than its tube. -/
theorem det3_fderiv_tubeCoord {θ : ℝ → ℝ} (ε : ℝ) {q : ℝ × ℝ × ℝ}
    (hθ : DifferentiableAt ℝ θ q.2.2) :
    det3 (fderiv ℝ (tubeCoord θ ε) q (1, 0, 0)) (fderiv ℝ (tubeCoord θ ε) q (0, 1, 0))
      (fderiv ℝ (tubeCoord θ ε) q (0, 0, 1)) = 2 * ε ^ 2 * deriv θ q.2.2 := by
  have h := hasFDerivAt_id (𝕜 := ℝ) q
  have h' : HasFDerivAt (tubeCoord θ ε) _ q :=
    (hθ.hasDerivAt.comp_hasFDerivAt q h.snd.snd).prodMk
      (((h.snd.fst.const_sub (3 / 4)).const_mul (2 * ε)).prodMk
        ((h.fst.sub_const (1 / 2)).const_mul ε))
  rw [h'.fderiv]
  simp [det3]
  ring

/-- The crossing at the end `e` of the box `k`. -/
def endCrossing {n : ℕ} (e : Bool) (k : Fin (n + 1)) : Fin (n + 2) :=
  if e then k.castSucc else k.succ

/-- Boxes inside a tube, between the windows through which it passes one after the other. -/
theorem exists_openChain (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hGi : Function.Injective G)
    (hGd : ∀ q, 0 < det3 (fderiv ℝ G q (1, 0, 0)) (fderiv ℝ G q (0, 1, 0)) (fderiv ℝ G q (0, 0, 1)))
    [Finite ι] (hΩ : IsCubes Ω) (hlevel : ∀ i, ∃ h r : ℝ, 0 < r ∧ ∀ x, (Ω i x).2.2 = h + r * x.2.2)
    {n : ℕ} {i : Fin (n + 2) → ι} {dir : Fin (n + 2) → Bool} {y μ : Fin (n + 2) → ℝ} {β : ι → ℝ}
    {ψ : Fin (n + 2) → ℝ → ℝ}
    (hψ : ∀ j, IsPassage (G ∘ A) Ω (i j) (dir j) (y j) (μ j) (β (i j)) (ψ j))
    (hord : ∀ j : Fin (n + 1), ψ j.castSucc (7 / 12) < ψ j.succ (-7 / 12))
    (hinj : InjOn (fun s => A (s, 0, 0)) (Ioo (ψ 0 0) (ψ (Fin.last _) 0)))
    (hdet : ∀ s, det3 (fderiv ℝ A (s, 0, 0) (1, 0, 0)) (fderiv ℝ A (s, 0, 0) (0, 1, 0))
      (fderiv ℝ A (s, 0, 0) (0, 0, 1)) < 0)
    (hcube : ∀ s, G (A (s, 0, 0)) ∈ openCube)
    (hout : ∀ s ∈ Icc (ψ 0 0) (ψ (Fin.last _) 0), ∀ l, G (A (s, 0, 0)) ∈ Ω l '' Icc 0 1 →
      ∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ j v)
    {L : Set (ℝ × ℝ × ℝ)} (hL : IsClosed L) (hAL : ∀ s, A (s, 0, 0) ∉ L) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ θ : Fin (n + 1) → ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ (θ k) ∧ ∀ z ∈ Icc (0 : ℝ) 1, deriv (θ k) z < 0) ∧
      IsCubes (fun k => G ∘ A ∘ tubeCoord (θ k) ε) ∧
      (∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, A (tubeCoord (θ k) ε q) ∉ L) ∧
      (∀ k e, ∀ q ∈ endPart e, G ∘ A ∘ tubeCoord (θ k) ε =ᶠ[𝓝 q]
        sideChart Ω (i (endCrossing e k), xor e (dir (endCrossing e k))) ∘
          endMap e (xor e (dir (endCrossing e k))) (y (endCrossing e k))
            (2 * ε * μ (endCrossing e k)) (ε * β (i (endCrossing e k)))) ∧
      (∀ k l, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, G (A (tubeCoord (θ k) ε q)) ∈ Ω l '' Icc 0 1 →
        ∃ e, q ∈ endPart e ∧ i (endCrossing e k) = l) ∧
      ∀ s ∈ Icc (ψ 0 0) (ψ (Fin.last _) 0), (∃ k, ∃ z ∈ Icc (0 : ℝ) 1, s = θ k z) ∨
        ∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ j v := by
  -- the order of the crossings
  have hm : ∀ j, StrictMonoOn (ψ j) (Icc (-7 / 12) (7 / 12)) := fun j =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hψ j).contDiff.continuous.continuousOn
      fun v hv => (hψ j).deriv_pos v (interior_subset hv)
  have hlt : ∀ j' j : Fin (n + 2), j < j' → ψ j (7 / 12) < ψ j' (-7 / 12) := by
    refine Fin.induction (fun j hj => absurd hj (Fin.not_lt_zero j)) fun j' h j hj => ?_
    obtain hj | rfl := (Fin.le_castSucc_iff.2 hj).lt_or_eq
    · exact (h j hj).trans (((hm _) (by norm_num) (by norm_num) (by norm_num)).trans (hord j'))
    · exact hord j'
  have hlt' : ∀ {j j' : Fin (n + 2)} {v v' : ℝ}, j < j' → v ∈ Icc (-7 / 12 : ℝ) (7 / 12) →
      v' ∈ Icc (-7 / 12 : ℝ) (7 / 12) → ψ j v < ψ j' v' := fun {j j' v v'} hj hv hv' =>
    ((hm j).monotoneOn hv (by norm_num) hv.2).trans_lt
      ((hlt j' j hj).trans_le ((hm j').monotoneOn (by norm_num) hv' hv'.1))
  have hle : ∀ {j j' : Fin (n + 2)} {v : ℝ}, j ≤ j' → v ∈ Icc (-7 / 12 : ℝ) (7 / 12) →
      ψ j v ≤ ψ j' v := fun {j j' v} hj hv =>
    hj.eq_or_lt.elim (fun e => e ▸ le_rfl) fun hj => (hlt' hj hv hv).le
  -- the times
  choose θ hθ hθ' hθe using fun k : Fin (n + 1) => exists_time (f := fun e => ψ (endCrossing e k))
    (fun e => (hψ _).contDiff) (fun e => (hψ _).deriv_pos) (hord k)
  have hθa : ∀ k, StrictAntiOn (θ k) (Icc 0 1) := fun k =>
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (hθ k).continuous.continuousOn
      fun z hz => hθ' k z (interior_subset hz)
  have hθ1 : ∀ k, θ k 1 = ψ k.castSucc (2 / 9) := fun k => by
    rw [hθe k true 1 (by norm_num [outward, level])]
    norm_num [endCrossing, outward, level]
  have hθ0 : ∀ k, θ k 0 = ψ k.succ (-(2 / 9)) := fun k => by
    rw [hθe k false 0 (by norm_num [outward, level])]
    norm_num [endCrossing, outward, level]
  have hmem : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1,
      θ k z ∈ Icc (ψ k.castSucc (2 / 9)) (ψ k.succ (-(2 / 9))) := fun k z hz =>
    ⟨hθ1 k ▸ (hθa k).antitoneOn hz (by simp) hz.2, hθ0 k ▸ (hθa k).antitoneOn (by simp) hz hz.1⟩
  let I : Set ℝ := Icc (ψ 0 (2 / 9)) (ψ (Fin.last _) (-(2 / 9)))
  have hI : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1, θ k z ∈ I := fun k z hz =>
    ⟨(hle (Fin.zero_le _) (by norm_num)).trans (hmem k z hz).1,
      (hmem k z hz).2.trans (hle (Fin.le_last _) (by norm_num))⟩
  have hI' : I ⊆ Ioo (ψ 0 0) (ψ (Fin.last _) 0) := fun s hs =>
    ⟨(hm 0 (by norm_num) (by norm_num) (by norm_num)).trans_le hs.1,
      hs.2.trans_lt (hm _ (by norm_num) (by norm_num) (by norm_num))⟩
  -- the tube
  obtain ⟨ε₁, hε₁, hinj₁, hU⟩ := exists_smoothTube hA (isCompact_Icc : IsCompact I)
    (hinj.mono hI') (fun s _ => hdet s) (U := G ⁻¹' openCube ∩ Lᶜ)
    ((isOpen_openCube.preimage hG.continuous).inter hL.isOpen_compl) fun s _ => ⟨hcube s, hAL s⟩
  -- the windows
  let Z (k : Fin (n + 1)) (l : ι) : Set ℝ := Icc 0 1 ∩
    {z | ∀ e, i (endCrossing e k) = l → 7 / 20 ≤ outward (!e) * (z - level e)}
  have hZ : ∀ k l, IsCompact (Z k l) := fun k l => isCompact_Icc.inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun e => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop))
  have hZΩ : ∀ k l, ∀ z ∈ Z k l, G (A (θ k z, 0, 0)) ∉ Ω l '' Icc 0 1 := by
    rintro k l z ⟨hz, hzl⟩ hl
    obtain ⟨j, v, hv, e⟩ := hout _ (Ioo_subset_Icc_self (hI' (hI k z hz))) l hl
    have hv' : v ∈ Icc (-7 / 12 : ℝ) (7 / 12) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have hk := hmem k z hz
    rw [e] at hk hl
    obtain ⟨d, rfl⟩ : ∃ d, j = endCrossing d k := by
      rcases lt_or_ge j k.castSucc with h | h
      · exact absurd hk.1 (hlt' h hv' (by norm_num)).not_ge
      rcases lt_or_ge k.succ j with h' | h'
      · exact absurd hk.2 (hlt' h' (by norm_num) hv').not_ge
      obtain h | h := h.eq_or_lt
      · exact ⟨true, h.symm⟩
      · exact ⟨false, h'.antisymm (Fin.castSucc_lt_iff_succ_le.1 h)⟩
    obtain ⟨τ, hτ, h⟩ := (hψ (endCrossing d k)).eq
    have h1 := h v hv' 0 0 (by simpa) (by simpa)
    rw [mul_zero, add_zero, mul_zero, mul_zero, sub_zero] at h1
    have hy := (hψ (endCrossing d k)).mem
    have hil : i (endCrossing d k) = l := by
      by_contra h2
      refine disjoint_left.1 (hΩ.disjoint h2) ⟨_, ?_, h1.symm⟩ hl
      have h3 : 1 / 2 - outward (dir (endCrossing d k)) * v ∈ Icc (0 : ℝ) 1 := by
        cases dir (endCrossing d k) <;>
          simp only [outward, if_true, if_false, Bool.false_eq_true] <;>
          constructor <;> linarith [hv.1, hv.2]
      exact ⟨⟨by norm_num, hy.1.le, h3.1⟩, by norm_num, hy.2.le, h3.2⟩
    have h2 := hzl d hil
    cases d
    · have h3 := hθe k false (7 / 20) (by norm_num [outward, level])
      have h4 := (hθa k).antitoneOn (a := 7 / 20) (b := z) (by norm_num) hz (by
        simpa [outward, level] using h2)
      rw [e, h3] at h4
      exact h4.not_gt (hm _ (by norm_num [outward, level]) hv' (by
        norm_num [outward, level]; linarith [hv.1]))
    · have h3 := hθe k true (13 / 20) (by norm_num [outward, level])
      have h4 := (hθa k).antitoneOn (a := z) (b := 13 / 20) hz (by norm_num) (by
        simp [outward, level] at h2; linarith)
      rw [e, h3] at h4
      exact h4.not_gt (hm _ hv' (by norm_num [outward, level]) (by
        norm_num [outward, level]; linarith [hv.2]))
  choose ε₂ hε₂ _ h₂ using fun k l => exists_smoothTube hA ((hZ k l).image (hθ k).continuous)
    (hinj.mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact hI' (hI k z hz.1))) (fun s _ => hdet s)
    (U := G ⁻¹' (Ω l '' Icc 0 1)ᶜ) ((isCompact_Icc.image
      (hΩ.contDiff l).continuous).isClosed.isOpen_compl.preimage hG.continuous)
    (forall_mem_image.2 (hZΩ k l))
  choose τ hτ hend using fun k e => (hψ (endCrossing e k)).eventuallyEq (hθe k e)
  have hev : ∀ {δ : ℝ}, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε ≤ δ := fun {δ} hδ => by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with ε hε
    linarith [hε.2]
  obtain ⟨ε₀, hε₀, hε⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((hev hε₁).and
    ((eventually_all.2 fun k => eventually_all.2 fun l => hev (hε₂ k l)).and
      (eventually_all.2 fun k => eventually_all.2 fun e => hev (hτ k e))))
  refine ⟨ε₀, hε₀, fun ε hε' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hε hε'
  have hε := hε'.1
  have hbox : ∀ {δ : ℝ} {I : Set ℝ} {k : Fin (n + 1)}, 2 * ε ≤ δ → ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      θ k q.2.2 ∈ I → tubeCoord (θ k) ε q ∈ I ×ˢ Icc (-δ) δ ×ˢ Icc (-δ) δ := by
    intro δ I k hδ q hq hI
    obtain ⟨h4, h5, -⟩ := coord_mem_Icc hq
    refine ⟨hI, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [tubeCoord] <;>
      nlinarith [h4.1, h4.2, h5.1, h5.2]
  have hgU : ∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      tubeCoord (θ k) ε q ∈ I ×ˢ Icc (-ε₁) ε₁ ×ˢ Icc (-ε₁) ε₁ := fun k q hq =>
    hbox h1 q hq (hI k _ (coord_mem_Icc hq).2.2)
  have key : ∀ {k k' : Fin (n + 1)} {q q' : ℝ × ℝ × ℝ}, q ∈ Icc 0 1 → q' ∈ Icc 0 1 →
      G (A (tubeCoord (θ k) ε q)) = G (A (tubeCoord (θ k') ε q')) → k = k' ∧ q = q' := by
    intro k k' q q' hq hq' h
    have h4 := hinj₁ (hgU k q hq) (hgU k' q' hq') (hGi h)
    simp only [tubeCoord, Prod.mk.injEq] at h4
    obtain ⟨h5, h6, h7⟩ := h4
    have hne : ∀ {k k' : Fin (n + 1)} {q q' : ℝ × ℝ × ℝ}, q ∈ Icc 0 1 → q' ∈ Icc 0 1 → k < k' →
        θ k q.2.2 < θ k' q'.2.2 := fun {k k' q q'} hq hq' hk =>
      (hmem k _ (coord_mem_Icc hq).2.2).2.trans_lt (((hm _) (by norm_num) (by norm_num)
        (by norm_num)).trans_le ((hle (Fin.succ_le_castSucc_iff.2 hk) (by norm_num)).trans
          (hmem k' _ (coord_mem_Icc hq').2.2).1))
    obtain rfl : k = k' := by
      by_contra hk
      obtain hk | hk := lt_or_gt_of_ne hk
      exacts [(hne hq hq' hk).ne h5, (hne hq' hq hk).ne' h5]
    refine ⟨rfl, Prod.ext ?_ (Prod.ext ?_ ((hθa k).injOn (coord_mem_Icc hq).2.2
      (coord_mem_Icc hq').2.2 h5))⟩
    · linarith [mul_left_cancel₀ hε.ne' h7]
    · linarith [mul_left_cancel₀ (by positivity) h6]
  have hg : ∀ k, ContDiff ℝ ∞ (A ∘ tubeCoord (θ k) ε) := fun k =>
    hA.comp (contDiff_tubeCoord (hθ k) ε)
  refine ⟨θ, fun k => ⟨hθ k, hθ' k⟩, ⟨fun k => hG.comp (hg k),
    fun k q hq q' hq' h => (key hq hq' h).2, fun k q hq => (hU _ (hgU k q hq)).1.1,
    fun k q hq => ?_, fun k k' hk => disjoint_left.2 ?_⟩, fun k q hq => (hU _ (hgU k q hq)).1.2,
    fun k e q hq => hend k e ε hε (h3 k e) q hq.1 (hq.2.trans_lt (by norm_num)),
    fun k l q hq hl => ?_, fun s hs => ?_⟩
  · refine det3_comp_pos ((hg k).differentiable (by simp) q) (hG.differentiable (by simp) _) ?_
      (hGd _)
    simp only [fderiv_comp q (hA.differentiable (by simp) _)
      ((contDiff_tubeCoord (hθ k) ε).differentiable (by simp) q), ContinuousLinearMap.comp_apply]
    rw [det3_map, det3_fderiv_tubeCoord ε ((hθ k).differentiable (by simp) _)]
    exact mul_pos_of_neg_of_neg (hU _ (hgU k q hq)).2
      (mul_neg_of_pos_of_neg (by positivity) (hθ' k _ (coord_mem_Icc hq).2.2))
  · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h⟩
    exact hk (key hq' hq h).1.symm
  · have h4 : ¬ q.2.2 ∈ Z k l := fun h =>
      (h₂ k l _ (hbox (h2 k l) q hq (mem_image_of_mem _ h))).1 hl
    obtain ⟨e, he, h5⟩ : ∃ e, i (endCrossing e k) = l ∧
        outward (!e) * (q.2.2 - level e) < 7 / 20 := by
      by_contra! h5
      exact h4 ⟨(coord_mem_Icc hq).2.2, h5⟩
    refine ⟨e, ⟨hq, ?_⟩, he⟩
    have h6 := (hend k e ε hε (h3 k e) q hq h5).self_of_nhds
    obtain ⟨x, hx, h7⟩ := hl
    obtain ⟨h, r, hr, h8⟩ := hlevel l
    have h9 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (h7.trans h6)
    rw [Function.comp_apply, sideChart_endMap, he] at h9
    simp only [h8, add_right_inj, mul_right_inj' hr.ne'] at h9
    have h10 := (coord_mem_Icc hx).2.2
    rw [h9] at h10
    obtain ⟨h11, h12⟩ := h10
    generalize outward (!e) * (q.2.2 - level e) = t at h11 h12 ⊢
    generalize dir (endCrossing e k) = d at h11 h12
    cases e <;> cases d <;>
      simp only [outward, if_true, if_false, Bool.false_eq_true] at h11 h12 <;> linarith
  · have h4 : ∀ j, s ≤ ψ j 0 → (∃ k, ∃ z ∈ Icc (0 : ℝ) 1, s = θ k z) ∨
        ∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ j v := by
      refine Fin.induction (fun h => .inr ⟨0, 0, by norm_num, h.antisymm hs.1⟩) fun j ih h => ?_
      rcases le_or_gt s (ψ j.castSucc 0) with h5 | h5
      · exact ih h5
      rcases le_or_gt s (ψ j.castSucc (2 / 9)) with h6 | h6
      · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc (by norm_num)
          (hψ j.castSucc).contDiff.continuous.continuousOn ⟨h5.le, h6⟩
        exact .inr ⟨_, v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
      rcases le_or_gt (ψ j.succ (-(2 / 9))) s with h7 | h7
      · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc (by norm_num)
          (hψ j.succ).contDiff.continuous.continuousOn ⟨h7, h⟩
        exact .inr ⟨_, v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc' zero_le_one (hθ j).continuous.continuousOn
          ⟨(hθ1 j).trans_le h6.le, h7.le.trans (hθ0 j).ge⟩
        exact .inl ⟨j, z, hz, rfl⟩
    exact h4 _ hs.2

/-- **Chains of boxes.**  A closed curve, the middle line of a tube, runs through windows.  Between
two windows a long thin box lies along the curve, against the time.  Its ends are affine in the
windows, and it meets no other windows. -/
theorem exists_tubeChain (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hGi : Function.Injective G)
    (hGd : ∀ q, 0 < det3 (fderiv ℝ G q (1, 0, 0)) (fderiv ℝ G q (0, 1, 0)) (fderiv ℝ G q (0, 0, 1)))
    [Finite ι] (hΩ : IsCubes Ω) (hlevel : ∀ i, ∃ h r : ℝ, 0 < r ∧ ∀ x, (Ω i x).2.2 = h + r * x.2.2)
    {n : ℕ} {i : Fin (n + 1) → ι} {dir : Fin (n + 1) → Bool} {y μ : Fin (n + 1) → ℝ} {β : ι → ℝ}
    {ψ : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hψ : ∀ j, IsPassage (G ∘ A) Ω (i j) (dir j) (y j) (μ j) (β (i j)) (ψ j))
    (hψ' : IsPassage (G ∘ A) Ω (i 0) (dir 0) (y 0) (μ 0) (β (i 0)) fun v => ψ 0 v + T)
    (hord : ∀ j : Fin n, ψ j.castSucc (7 / 12) < ψ j.succ (-7 / 12))
    (hlast : ψ (Fin.last n) (7 / 12) < ψ 0 (-7 / 12) + T)
    (hinj : InjOn (fun s => A (s, 0, 0)) (Ico (ψ 0 0) (ψ 0 0 + T)))
    (hdet : ∀ s, det3 (fderiv ℝ A (s, 0, 0) (1, 0, 0)) (fderiv ℝ A (s, 0, 0) (0, 1, 0))
      (fderiv ℝ A (s, 0, 0) (0, 0, 1)) < 0)
    (hcube : ∀ s, G (A (s, 0, 0)) ∈ openCube)
    (hout : ∀ s ∈ Icc (ψ 0 0) (ψ 0 0 + T), ∀ l, G (A (s, 0, 0)) ∈ Ω l '' Icc 0 1 →
      (∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ j v) ∨
        ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ 0 v + T)
    {L : Set (ℝ × ℝ × ℝ)} (hL : IsClosed L) (hAL : ∀ s, A (s, 0, 0) ∉ L) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ θ : Fin (n + 1) → ℝ → ℝ,
      (∀ k, ContDiff ℝ ∞ (θ k) ∧ ∀ z ∈ Icc (0 : ℝ) 1, deriv (θ k) z < 0) ∧
      IsCubes (fun k => G ∘ A ∘ tubeCoord (θ k) ε) ∧
      (∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, A (tubeCoord (θ k) ε q) ∉ L) ∧
      (∀ k, ∀ q ∈ endPart true, G ∘ A ∘ tubeCoord (θ k) ε =ᶠ[𝓝 q] sideChart Ω (i k, !dir k) ∘
        endMap true (!dir k) (y k) (2 * ε * μ k) (ε * β (i k))) ∧
      (∀ k, ∀ q ∈ endPart false, G ∘ A ∘ tubeCoord (θ k) ε =ᶠ[𝓝 q]
        sideChart Ω (i (k + 1), dir (k + 1)) ∘
          endMap false (dir (k + 1)) (y (k + 1)) (2 * ε * μ (k + 1)) (ε * β (i (k + 1)))) ∧
      (∀ k l, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, G (A (tubeCoord (θ k) ε q)) ∈ Ω l '' Icc 0 1 →
        q ∈ endPart true ∧ i k = l ∨ q ∈ endPart false ∧ i (k + 1) = l) ∧
      ∀ s ∈ Icc (ψ 0 0) (ψ 0 0 + T), (∃ k, ∃ z ∈ Icc (0 : ℝ) 1, s = θ k z) ∨
        (∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ j v) ∨
          ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ 0 v + T := by
  let c : Fin (n + 2) → Fin (n + 1) := Fin.snoc (α := fun _ => Fin (n + 1)) id 0
  let χ : Fin (n + 2) → ℝ → ℝ := Fin.snoc (α := fun _ => ℝ → ℝ) ψ fun v => ψ 0 v + T
  have hc : ∀ k : Fin (n + 1), c k.castSucc = k := fun k => Fin.snoc_castSucc ..
  have hc' : ∀ k : Fin (n + 1), c k.succ = k + 1 := by
    refine Fin.lastCases ?_ fun k => ?_
    · rw [Fin.succ_last, Fin.last_add_one]
      exact Fin.snoc_last ..
    · rw [← Fin.castSucc_succ, hc, Fin.coeSucc_eq_succ]
  have hχ : ∀ k : Fin (n + 1), χ k.castSucc = ψ k := fun k => Fin.snoc_castSucc ..
  have hχ' : χ (Fin.last (n + 1)) = fun v => ψ 0 v + T := Fin.snoc_last ..
  have h0 : χ 0 = ψ 0 := hχ 0
  obtain ⟨ε₀, hε₀, h⟩ := exists_openChain hA hG hGi hGd hΩ hlevel (i := i ∘ c) (dir := dir ∘ c)
    (y := y ∘ c) (μ := μ ∘ c) (β := β) (ψ := χ)
    (Fin.lastCases (by simpa only [hχ', c, Fin.snoc_last, Function.comp_apply] using hψ')
      fun j => by simpa only [hχ, hc, Function.comp_apply] using hψ j)
    (Fin.lastCases (by simpa only [hχ, Fin.succ_last, hχ'] using hlast)
      fun j => by simpa only [hχ, Fin.succ_castSucc] using hord j)
    (by simpa only [h0, hχ'] using hinj.mono Ioo_subset_Ico_self) hdet hcube
    (fun s hs l hl => by
      rw [h0, hχ'] at hs
      obtain ⟨j, h⟩ | h := hout s hs l hl
      exacts [⟨j.castSucc, by rwa [hχ]⟩, ⟨Fin.last _, by rwa [hχ']⟩]) hL hAL
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨θ, h2, h3, h4, h5, h6, h7⟩ := h ε hε
  refine ⟨θ, h2, h3, h4, fun k q hq => ?_, fun k q hq => ?_, fun k l q hq hl => ?_, fun s hs => ?_⟩
  · simpa [endCrossing, hc] using h5 k true q hq
  · simpa [endCrossing, hc'] using h5 k false q hq
  · obtain ⟨_ | _, h8, h9⟩ := h6 k l q hq hl
    · exact .inr ⟨h8, by simpa [endCrossing, hc'] using h9⟩
    · exact .inl ⟨h8, by simpa [endCrossing, hc] using h9⟩
  · obtain h8 | ⟨j, h8⟩ := h7 s (by rwa [h0, hχ'])
    · exact .inl h8
    · refine .inr (Fin.lastCases (fun h8 => .inr ?_) (fun j h8 => .inl ⟨j, ?_⟩) j h8)
      exacts [by rwa [hχ'] at h8, by rwa [hχ] at h8]

/-- **Chains of boxes along a band**, which is moved a little in the direction of the depth. -/
theorem exists_chain {a : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a) (hG : ContDiff ℝ ∞ G)
    (hGi : Function.Injective G)
    (hGd : ∀ q, 0 < det3 (fderiv ℝ G q (1, 0, 0)) (fderiv ℝ G q (0, 1, 0)) (fderiv ℝ G q (0, 0, 1)))
    [Finite ι] (hΩ : IsCubes Ω) (hlevel : ∀ i, ∃ h r : ℝ, 0 < r ∧ ∀ x, (Ω i x).2.2 = h + r * x.2.2)
    {n : ℕ} {i : Fin (n + 1) → ι} {dir : Fin (n + 1) → Bool} {y μ : Fin (n + 1) → ℝ} {β : ι → ℝ}
    {ψ : Fin (n + 1) → ℝ → ℝ} {T : ℝ}
    (hψ : ∀ j, IsCrossing G Ω a (i j) (dir j) (y j) (μ j) (β (i j)) (ψ j))
    (hψ' : IsCrossing G Ω a (i 0) (dir 0) (y 0) (μ 0) (β (i 0)) fun v => ψ 0 v + T)
    (hord : ∀ j : Fin n, ψ j.castSucc (7 / 12) < ψ j.succ (-7 / 12))
    (hlast : ψ (Fin.last n) (7 / 12) < ψ 0 (-7 / 12) + T)
    (hinj : InjOn (fun s => a (s, 0)) (Ico (ψ 0 0) (ψ 0 0 + T)))
    (hdet : ∀ s, det3 (0, 1, 0) (fderiv ℝ a (s, 0) (0, 1)) (fderiv ℝ a (s, 0) (1, 0)) < 0)
    (hcube : ∀ s, G (a (s, 0)) ∈ openCube)
    (hout : ∀ s ∈ Icc (ψ 0 0) (ψ 0 0 + T), ∀ l, G (a (s, 0)) ∈ Ω l '' Icc 0 1 →
      (∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ j v) ∨
        ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ 0 v + T)
    {L : Set (ℝ × ℝ × ℝ)} (hL : IsClosed L) (haL : ∀ s, a (s, 0) ∉ L) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∃ (θ : Fin (n + 1) → ℝ → ℝ)
      (Ψ : Fin (n + 1) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      (∀ k q, Ψ k q = G (a (θ k q.2.2, 2 * ε * (3 / 4 - q.2.1)) + (0, -(ε * (q.1 - 1 / 2)), 0))) ∧
      (∀ k, ContDiff ℝ ∞ (θ k) ∧ ∀ z ∈ Icc (0 : ℝ) 1, deriv (θ k) z < 0) ∧ IsCubes Ψ ∧
      (∀ k, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k q ∉ G '' L) ∧
      (∀ k, ∀ q ∈ endPart true, Ψ k =ᶠ[𝓝 q] sideChart Ω (i k, !dir k) ∘
        endMap true (!dir k) (y k) (2 * ε * μ k) (ε * β (i k))) ∧
      (∀ k, ∀ q ∈ endPart false, Ψ k =ᶠ[𝓝 q] sideChart Ω (i (k + 1), dir (k + 1)) ∘
        endMap false (dir (k + 1)) (y (k + 1)) (2 * ε * μ (k + 1)) (ε * β (i (k + 1)))) ∧
      (∀ k l, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k q ∈ Ω l '' Icc 0 1 →
        q ∈ endPart true ∧ i k = l ∨ q ∈ endPart false ∧ i (k + 1) = l) ∧
      ∀ s ∈ Icc (ψ 0 0) (ψ 0 0 + T), (∃ k, ∃ z ∈ Icc (0 : ℝ) 1, s = θ k z) ∨
        (∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ j v) ∨
          ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ 0 v + T := by
  have h0 : ∀ s, a (s, 0) + (0, -0, 0) = a (s, 0) := fun s => by
    rw [neg_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, add_zero]
  obtain ⟨ε₀, hε₀, h⟩ := exists_tubeChain (A := fun q => a (q.1, q.2.1) + (0, -q.2.2, 0))
    (by fun_prop) hG hGi hGd hΩ hlevel hψ hψ' hord hlast (by simpa only [h0] using hinj)
    (fun s => (det3_fderiv_band ha _).trans_lt (hdet s)) (by simpa only [h0] using hcube)
    (by simpa only [h0] using hout) hL (by simpa only [h0] using haL)
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨θ, h2, h3, h4, h5, h6, h7, h8⟩ := h ε hε
  refine ⟨θ, _, fun _ _ => rfl, h2, h3, fun k q hq => ?_, h5, h6, h7, h8⟩
  rintro ⟨p, hp, e⟩
  exact h4 k q hq (hGi e ▸ hp)

end Kirby.DiskValue

end
