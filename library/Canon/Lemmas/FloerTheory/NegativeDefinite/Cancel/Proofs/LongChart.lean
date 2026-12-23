/-
A linear chart carried along by the flow.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.Cancel
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# A linear chart carried along by the flow

A chart in which a field is linear reaches further when it is composed with the linear flow and
with the flow of the field: the new map takes the linear flow to the flow on all of its domain,
which is long in the directions that the time used contracts.

## Main definitions

* `FloerTheory.NegativeDefinite.openBox r`, `FloerTheory.NegativeDefinite.longChart χ φ i T`: the open
  cube and the carried chart.

## Main results

* `FloerTheory.NegativeDefinite.longChart_linFlow`: it commutes with the flows.
* `FloerTheory.NegativeDefinite.linFlow_eq_of_longChart_eq`: on the discs of the zero it tells the
  times along an orbit.
-/

noncomputable section

open Set Filter Real Canon
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The open cube of radius `r` about the origin. -/
def openBox (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {y | ∀ l, |y l| < r}

/-- The inverse chart after the linear flow for time `T`, flown back by as much. -/
def longChart (χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (φ : ℝ → M → M) (i : ℕ)
    (T : ℝ) (z : EuclideanSpace ℝ (Fin n)) : M :=
  φ (-T) (χ.symm (linFlow i T z))

/-- An open cube lies in the closed one. -/
theorem openBox_subset {r : ℝ} : openBox (n := n) r ⊆ coordBox r := fun _ hy l => (hy l).le

/-- An open cube is open. -/
theorem isOpen_openBox {r : ℝ} : IsOpen (openBox (n := n) r) := by
  simp only [openBox, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun l => isOpen_lt (by fun_prop) continuous_const

/-- The linear flow of a time is a diffeomorphism. -/
theorem isLocalDiffeomorph_linFlow (i : ℕ) (T : ℝ) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (linFlow (n := n) i T) := by
  have hc : ∀ u, ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin n) => linFlow i u w := fun u =>
    (contDiff_linFlow (i := i)).comp (contDiff_const.prodMk contDiff_id)
  let L : EuclideanSpace ℝ (Fin n) ≃ₘ⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n) :=
    { toFun := linFlow i T
      invFun := linFlow i (-T)
      left_inv := fun u => by simp [← linFlow_add]
      right_inv := fun u => by simp [← linFlow_add]
      contMDiff_toFun := (hc _).contMDiff
      contMDiff_invFun := (hc _).contMDiff }
  exact L.isLocalDiffeomorph

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {X : M → EuclideanSpace ℝ (Fin n)}
  {φ : ℝ → M → M} {p : M} {i : ℕ} {χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
  {r T t : ℝ} {z z' : EuclideanSpace ℝ (Fin n)} (hc : IsLinearChart X p i χ) (hF : IsFlowOf φ X)
  (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
  (hr : coordBox r ⊆ χ.target)

include hc hF hX hr

/-- The carried chart takes the linear flow to the flow. -/
theorem longChart_linFlow (hz : linFlow i T z ∈ openBox r)
    (hzt : linFlow i T (linFlow i t z) ∈ openBox r) :
    longChart χ φ i T (linFlow i t z) = φ t (longChart χ φ i T z) := by
  have e : linFlow i T (linFlow i t z) = linFlow i t (linFlow i T z) := by
    rw [← linFlow_add, ← linFlow_add, add_comm]
  simp only [longChart]
  rw [e, ← hc.flow_symm hF hX hr (openBox_subset hz) (e ▸ openBox_subset hzt), ← hF.map_add,
    ← hF.map_add, add_comm]

/-- In the cube the carried chart is the chart. -/
theorem longChart_eq_symm (hz : z ∈ coordBox r) (hzT : linFlow i T z ∈ openBox r) :
    longChart χ φ i T z = χ.symm z := by
  simp only [longChart]
  rw [← hc.flow_symm hF hX hr hz (openBox_subset hzT), ← hF.map_add, neg_add_cancel, hF.map_zero]

omit [T2Space M] hX in
/-- The carried chart is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_longChart (hz : linFlow i T z ∈ openBox r) :
    IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (longChart χ φ i T) z :=
  ((isLocalDiffeomorph_linFlow i T z).comp (𝓡 n) M (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas
    hc.mem_atlas (hr (openBox_subset hz)))).comp (𝓡 n) M (hF.isLocalDiffeomorph_time (-T) _)

omit [T2Space M] hX hc in
/-- The carried chart is injective. -/
theorem eq_of_longChart_eq (hz : linFlow i T z ∈ openBox r) (hz' : linFlow i T z' ∈ openBox r)
    (h : longChart χ φ i T z = longChart χ φ i T z') : z = z' := by
  have h1 := χ.symm.injOn (hr (openBox_subset hz)) (hr (openBox_subset hz'))
    ((hF.timeDiffeo (-T)).injective h)
  simpa [← linFlow_add] using congrArg (linFlow i (-T)) h1

/-- Points without falling coordinates come from the zero. -/
theorem tendsto_atBot_longChart (hr0 : 0 < r) (hz : linFlow i T z ∈ openBox r)
    (h0 : ∀ l, morseSign i l = -1 → z l = 0) :
    Tendsto (fun t => φ t (longChart χ φ i T z)) atBot (𝓝 p) := by
  have ht := hr (openBox_subset hz)
  refine (hc.tendsto_atBot_iff hF hX hr0 hr).2 ⟨T, ?_⟩
  rw [longChart, hF.apply_neg, χ.right_inv ht]
  exact ⟨χ.map_target ht, openBox_subset hz, fun l hl => by simp [h0 l hl]⟩

/-- Points without rising coordinates tend to the zero. -/
theorem tendsto_atTop_longChart (hr0 : 0 < r) (hz : linFlow i T z ∈ openBox r)
    (h0 : ∀ l, morseSign i l = 1 → z l = 0) :
    Tendsto (fun t => φ t (longChart χ φ i T z)) atTop (𝓝 p) := by
  have ht := hr (openBox_subset hz)
  refine (hc.tendsto_atTop_iff hF hX hr0 hr).2 ⟨T, ?_⟩
  rw [longChart, hF.apply_neg, χ.right_inv ht]
  exact ⟨χ.map_target ht, openBox_subset hz, fun l hl => by simp [h0 l hl]⟩

/-- On a disc of the zero, `d` being the sign of its coordinates, the carried chart tells the
time between two points of an orbit. -/
theorem linFlow_eq_of_longChart_eq {d : ℝ} (hd : d = 1 ∨ d = -1)
    (hz : linFlow i T z ∈ openBox r) (hz' : linFlow i T z' ∈ openBox r)
    (h0 : ∀ l, morseSign i l ≠ d → z l = 0) (h0' : ∀ l, morseSign i l ≠ d → z' l = 0)
    (h : longChart χ φ i T z' = φ t (longChart χ φ i T z)) : z' = linFlow i t z := by
  have hdd : d * d = 1 := by rcases hd with e | e <;> simp [e]
  -- in the direction that shrinks the disc both points stay in the domain
  have hstay : ∀ (w : EuclideanSpace ℝ (Fin n)) (u : ℝ), linFlow i T w ∈ openBox r →
      (∀ l, morseSign i l ≠ d → w l = 0) → d * u ≤ 0 →
      linFlow i T (linFlow i u w) ∈ openBox r := fun w u hw hw0 hu l => by
    refine lt_of_le_of_lt ?_ (hw l)
    simp only [linFlow_apply]
    by_cases hl : morseSign i l = d
    · rw [hl, ← mul_assoc, mul_comm (exp _) (exp _), mul_assoc, abs_mul (exp (d * u)), abs_exp]
      exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 hu)
    · simp [hw0 l hl]
  set u := -d * |t|
  have hu : d * u ≤ 0 := by
    have : d * u = -(d * d) * |t| := by simp only [u]; ring
    rw [this, hdd]
    linarith [abs_nonneg t]
  have hut : d * (t + u) ≤ 0 := by
    have e : d * (t + u) = d * t - (d * d) * |t| := by simp only [u]; ring
    rw [e, hdd, one_mul, sub_nonpos]
    rcases hd with rfl | rfl
    · simpa using le_abs_self t
    · simpa using neg_le_abs t
  have h1 := longChart_linFlow hc hF hX hr hz' (hstay z' u hz' h0' hu)
  have h2 := longChart_linFlow hc hF hX hr hz (hstay z (t + u) hz h0 hut)
  rw [h, ← hF.map_add, add_comm] at h1
  have h3 := eq_of_longChart_eq hF hr (hstay z' u hz' h0' hu) (hstay z (t + u) hz h0 hut)
    (h1.trans h2.symm)
  simpa [← linFlow_add, neg_add_cancel_left, add_comm t u] using congrArg (linFlow i (-u)) h3

end FloerTheory.NegativeDefinite
