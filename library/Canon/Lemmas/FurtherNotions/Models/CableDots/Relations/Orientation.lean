/-
Directed curves, renamed curves and pictures turned upside down.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Relations.Planar

/-!
# Directions in plane pictures

A parallel with an odd number runs down, so its curve is a graph over the levels run backwards.
Pictures may have their curves renamed, and turned upside down they go from the upper cable to the
lower.

## Main definitions and results

* `FoamCat.KirbyColour.orient j`, `FoamCat.KirbyColour.orientMap`: directed parameters.
* `FoamCat.KirbyColour.flipCurve d c`: a curve upside down, `IsPlanar.flip`, `PlanarHomotopic.flip`.
* `FoamCat.KirbyColour.IsPlanar.reindex`: renamed curves.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m m' : Fin n → ℕ}
  {κ κ' : Type} {comp : κ → Fin n} {d : ℝ} {c c' : κ → ℝ → ℝ × ℝ}

/-- The parameter run with the direction of the parallel `j`. -/
def orient (j : ℕ) (u : ℝ) : ℝ := 1 / 2 + parallelSign j * (u - 1 / 2)

theorem parallelSign_succ (j : ℕ) : parallelSign (j + 1) = -parallelSign j := by
  rw [parallelSign, parallelSign, pow_succ]; ring

theorem parallelSign_eq_one_or (j : ℕ) : parallelSign j = 1 ∨ parallelSign j = -1 :=
  neg_one_pow_eq_or ℝ j

theorem orient_orient (j : ℕ) (u : ℝ) : orient j (orient j u) = u := by
  rw [orient, orient, add_sub_cancel_left, ← mul_assoc, parallelSign_mul_self]; ring

theorem orient_succ (j : ℕ) (u : ℝ) : orient (j + 1) u = orient j (1 - u) := by
  rw [orient, orient, parallelSign_succ]; ring

theorem orient_mem (j : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : orient j u ∈ Icc (0 : ℝ) 1 := by
  rcases parallelSign_eq_one_or j with h | h <;> simp only [orient, h, mem_Icc] <;>
    constructor <;> linarith [hu.1, hu.2]

theorem orient_mem_Ioo (j : ℕ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    orient j u ∈ Ioo (0 : ℝ) 1 := by
  rcases parallelSign_eq_one_or j with h | h <;> simp only [orient, h, mem_Ioo] <;>
    constructor <;> linarith [hu.1, hu.2]

theorem orient_end (j : ℕ) {u : ℝ} (hu : u = 0 ∨ u = 1) : orient j u = 0 ∨ orient j u = 1 := by
  rcases parallelSign_eq_one_or j with h | h <;> rcases hu with rfl | rfl <;>
    norm_num [orient, h]

theorem hasDerivAt_orient (j : ℕ) (u : ℝ) : HasDerivAt (orient j) (parallelSign j) u := by
  have h := (((hasDerivAt_id u).sub_const (1 / 2)).const_mul (parallelSign j)).const_add
    (1 / 2 : ℝ)
  simpa only [mul_one] using! h

theorem contDiff_orient (j : ℕ) : ContDiff ℝ ∞ (orient j) :=
  contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- A change `a + b v` of the parameter between parallels with the directions `j` and `k`. -/
def orientMap (j k : ℕ) (a b v : ℝ) : ℝ := orient k (a + b * orient j v)

theorem hasDerivAt_orientMap (j k : ℕ) (a b v : ℝ) :
    HasDerivAt (orientMap j k a b) (parallelSign k * (b * parallelSign j)) v :=
  (hasDerivAt_orient k _).comp v (((hasDerivAt_orient j v).const_mul b).const_add a)

theorem deriv_orientMap_pos {j k : ℕ} {a b : ℝ}
    (h : 0 < parallelSign k * (b * parallelSign j)) (v : ℝ) : 0 < deriv (orientMap j k a b) v := by
  rwa [(hasDerivAt_orientMap j k a b v).deriv]

theorem orientMap_mem {j k : ℕ} {a b : ℝ} (h₀ : a ∈ Icc (0 : ℝ) 1)
    (h₁ : a + b ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    orientMap j k a b v ∈ Icc (0 : ℝ) 1 := by
  refine orient_mem k ⟨?_, ?_⟩ <;>
    nlinarith [mul_nonneg (orient_mem j hv).1 h₁.1, mul_nonneg (sub_nonneg.2 (orient_mem j hv).2)
      h₀.1, mul_le_mul_of_nonneg_left h₁.2 (orient_mem j hv).1,
      mul_le_mul_of_nonneg_left h₀.2 (sub_nonneg.2 (orient_mem j hv).2)]

/-- A curve turned upside down, run the other way. -/
def flipCurve (d : ℝ) (e : ℝ → ℝ × ℝ) (u : ℝ) : ℝ × ℝ := (d - (e (1 - u)).1, (e (1 - u)).2)

theorem flipCurve_flipCurve (d : ℝ) (e : ℝ → ℝ × ℝ) : flipCurve d (flipCurve d e) = e := by
  funext u; simp [flipCurve]

theorem deriv_flipCurve {e : ℝ → ℝ × ℝ} (he : Differentiable ℝ e) (u : ℝ) :
    deriv (flipCurve d e) u = ((deriv e (1 - u)).1, -(deriv e (1 - u)).2) := by
  have h1 : HasDerivAt (fun v => e (1 - v)) (-deriv e (1 - u)) u := by
    simpa [Function.comp_def] using! (he _).hasDerivAt.scomp u ((hasDerivAt_id u).const_sub 1)
  have := ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt u h1).const_sub d |>.prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt u h1)
  simpa [flipCurve] using! this.deriv

theorem contDiff_flipCurve {e : ℝ → ℝ × ℝ} (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ (flipCurve d e) :=
  (contDiff_const.sub (he.fst.comp (contDiff_const.sub contDiff_id))).prodMk
    (he.snd.comp (contDiff_const.sub contDiff_id))

theorem one_sub_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 1 - u ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- A path upside down. -/
theorem IsPlanarPath.flip (h : IsPlanarPath d m m' comp c) :
    IsPlanarPath d m' m comp fun α => flipCurve d (c α) := by
  have hd : ∀ α, Differentiable ℝ (c α) := fun α => (h.contDiff α).differentiable (by simp)
  refine ⟨fun α => contDiff_flipCurve (h.contDiff α), fun α u hu => ?_, fun α u hu => ?_,
    fun α u hu e => ?_, fun α u hu => ?_, fun a => ?_, fun a => ?_⟩
  · obtain ⟨h1, h2⟩ := h.mem_Icc α _ (one_sub_mem hu)
    exact ⟨by simp only [flipCurve]; linarith, by simp only [flipCurve]; linarith⟩
  · obtain ⟨h1, h2⟩ := h.mem_Ioo α (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ⟨by simp only [flipCurve]; linarith, by simp only [flipCurve]; linarith⟩
  · rw [deriv_flipCurve (hd α), Prod.mk_eq_zero, neg_eq_zero] at e
    exact h.deriv_ne_zero α _ (one_sub_mem hu) (Prod.ext e.1 e.2)
  · have hu' : 1 - u = 0 ∨ 1 - u = 1 := by rcases hu with rfl | rfl <;> simp
    rw [deriv_flipCurve (hd α)]
    rcases h.exists_end α _ hu' with ⟨a, ha, e, hs⟩ | ⟨a, ha, e, hs⟩
    · exact .inr ⟨a, ha, by simp [flipCurve, e], hs⟩
    · exact .inl ⟨a, ha, by simp [flipCurve, e], hs⟩
  · obtain ⟨α, u, hu, ha, e⟩ := h.exists_outer a
    exact ⟨α, 1 - u, by rcases hu with rfl | rfl <;> simp, ha, by simp [flipCurve, e]⟩
  · obtain ⟨α, u, hu, ha, e⟩ := h.exists_inner a
    exact ⟨α, 1 - u, by rcases hu with rfl | rfl <;> simp, ha, by simp [flipCurve, e]⟩

/-- A picture upside down. -/
theorem IsPlanar.flip (h : IsPlanar d m m' comp c) :
    IsPlanar d m' m comp fun α => flipCurve d (c α) := by
  refine ⟨h.toIsPlanarPath.flip, fun α β u hu v hv hc e => ?_⟩
  simp only [flipCurve, Prod.mk.injEq, sub_right_inj] at e
  obtain ⟨rfl, e'⟩ := h.injective α β _ (one_sub_mem hu) _ (one_sub_mem hv) hc (Prod.ext e.1 e.2)
  exact ⟨rfl, by linarith⟩

/-- Homotopic paths upside down are homotopic. -/
theorem PlanarHomotopic.flip (h : PlanarHomotopic d m m' comp c c') :
    PlanarHomotopic d m' m comp (fun α => flipCurve d (c α)) fun α => flipCurve d (c' α) := by
  obtain ⟨η, p, hη, hp, hs, hf, h0, h1⟩ := h
  refine ⟨η, fun α s => flipCurve d (p α s), hη, fun α => ?_, fun s => (hs s).flip,
    fun α u hu hu' s s' => ?_, fun α s h => ?_, fun α s h => ?_⟩
  · have : ContDiff ℝ ∞ fun q : ℝ × ℝ => p α q.1 (1 - q.2) :=
      (hp α).comp (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd))
    exact (contDiff_const.sub this.fst).prodMk this.snd
  · simp only [flipCurve, hf α _ (one_sub_mem hu)
      (fun h => hu' ⟨by linarith [h.2], by linarith [h.1]⟩) s s']
  · simp only [h0 α s h]
  · simp only [h1 α s h]

/-- A picture with renamed curves. -/
theorem IsPlanar.reindex (h : IsPlanar d m m' comp c) (e : κ' ≃ κ) :
    IsPlanar d m m' (comp ∘ e) (c ∘ e) := by
  refine ⟨⟨fun α => h.contDiff _, fun α => h.mem_Icc _, fun α => h.mem_Ioo _,
    fun α => h.deriv_ne_zero _, fun α => h.exists_end _, fun a => ?_, fun a => ?_⟩,
    fun α β u hu v hv hc he => ?_⟩
  · obtain ⟨α, h'⟩ := h.exists_inner a
    exact ⟨e.symm α, by simpa using h'⟩
  · obtain ⟨α, h'⟩ := h.exists_outer a
    exact ⟨e.symm α, by simpa using h'⟩
  · obtain ⟨ha, hu'⟩ := h.injective _ _ u hu v hv hc he
    exact ⟨e.injective ha, hu'⟩

/-- Renamed curves give the same map. -/
theorem IsPlanar.map_reindex [Finite κ] [Finite κ'] {R : Type} [CommRing R] {N : ℕ}
    (A : Lasagna.Theory.{0} R N) (T : Knot.Tube L) (h : IsPlanar d m m' comp c) (e : κ' ≃ κ)
    (hd : 0 < d) : (h.reindex e).map A T hd = h.map A T hd := by
  refine h.map_congr A T _ hd (Set.ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨α, h'⟩; exact ⟨e α, h'⟩
  · rintro ⟨α, h'⟩
    obtain ⟨β, rfl⟩ := e.surjective α
    exact ⟨β, h'⟩

end FoamCat.KirbyColour

end
