import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.UnitInterval

/-!
# Continuous families of homeomorphisms of the line

Finitely many points of the line move continuously, for every value of a parameter. If they keep
their order, then an isotopy of the line carries them along that depends continuously on the
parameter. The points may coincide for some values of the parameter.

## Main results

* `KLR.StendhalPicture.continuous_of_monotone`: in increasing order, the values of finitely many
  continuous functions are continuous.
* `KLR.StendhalPicture.exists_horizontal_isotopy`
-/

open Filter Set Topology

namespace KLR.StendhalPicture

/-! ### The order of finitely many functions -/

section Order

variable {Y ι : Type*} {n : ℕ} {f : ι → Y → ℝ} {σ : Y → Fin n ≃ ι}

/-- The `j`-th smallest of finitely many values lies in a lower set if more than `j` values do. -/
theorem mem_iff_exists_of_monotone {y : Y} (hσ : Monotone fun j => f (σ y j) y) (j : Fin n)
    {D : Set ℝ} (hD : IsLowerSet D) :
    f (σ y j) y ∈ D ↔ ∃ A : Finset ι, j < A.card ∧ ∀ i ∈ A, f i y ∈ D := by
  have key {i : ι} {k : Fin n} (h : (σ y).symm i ≤ k) : f i y ≤ f (σ y k) y := by
    simpa using hσ h
  refine ⟨fun h => ⟨(Finset.Iic j).map (σ y).toEmbedding, by simp, fun i hi => ?_⟩,
    fun ⟨A, hA, h⟩ => ?_⟩
  · exact hD (key (by simpa using hi)) h
  · obtain ⟨i, hi, hij⟩ : ∃ i ∈ A, j ≤ (σ y).symm i := by
      by_contra! h
      have : A ⊆ (Finset.Iio j).map (σ y).toEmbedding := fun i hi => by simpa using h i hi
      simpa using hA.trans_le (Finset.card_le_card this)
    exact hD (by simpa using hσ hij) (h i hi)

/-- In increasing order, the values of finitely many continuous functions are continuous. -/
theorem continuous_of_monotone [TopologicalSpace Y] [Finite ι] (hf : ∀ i, Continuous (f i))
    (hσ : ∀ y, Monotone fun j => f (σ y j) y) (j : Fin n) : Continuous fun y => f (σ y j) y := by
  have := Fintype.ofFinite ι
  have h (D : Set ℝ) (hD : IsLowerSet D) : (fun y => f (σ y j) y) ⁻¹' D =
      ⋃ A : Finset ι, ⋃ _ : j < A.card, ⋂ i ∈ A, f i ⁻¹' D := by
    ext y
    simpa using mem_iff_exists_of_monotone (hσ y) j hD
  refine continuous_iff_lower_upperSemicontinuous.2
    ⟨lowerSemicontinuous_iff_isClosed_preimage.2 fun a => ?_,
      upperSemicontinuous_iff_isOpen_preimage.2 fun a => ?_⟩
  · rw [h _ (isLowerSet_Iic a)]
    exact isClosed_iUnion_of_finite fun A => isClosed_iUnion_of_finite fun _ =>
      isClosed_biInter fun i _ => isClosed_Iic.preimage (hf i)
  · rw [h _ (isLowerSet_Iio a)]
    exact isOpen_iUnion fun A => isOpen_iUnion fun _ =>
      isOpen_biInter_finset fun i _ => isOpen_Iio.preimage (hf i)

end Order

/-! ### Piecewise linear maps -/

/-- The piecewise linear map of the line that takes the interval of length `d` above `a` to the one
of length `e`, and is a translation outside. -/
noncomputable def stretch (a d e x : ℝ) : ℝ := x + max 0 (min (x - a) d) / d * (e - d)

section Stretch

variable {a d e x : ℝ}

theorem stretch_of_le (h : x ≤ a) : stretch a d e x = x := by
  have : max 0 (min (x - a) d) = 0 := max_eq_left (min_le_of_left_le (sub_nonpos.2 h))
  simp [stretch, this]

theorem stretch_of_ge (hd : 0 ≤ d) (h : d = 0 ↔ e = 0) (hx : a + d ≤ x) :
    stretch a d e x = x + (e - d) := by
  have : max 0 (min (x - a) d) = d := by
    rw [min_eq_right (by linarith), max_eq_right hd]
  obtain rfl | hd := hd.eq_or_lt
  · simp [stretch, h.1 rfl]
  · simp [stretch, this, hd.ne']

theorem stretch_stretch (hd : 0 ≤ d) (he : 0 ≤ e) (h : d = 0 ↔ e = 0) :
    stretch a e d (stretch a d e x) = x := by
  obtain hx | hx := le_total x a
  · rw [stretch_of_le hx, stretch_of_le hx]
  obtain hx' | hx' := le_total (a + d) x
  · rw [stretch_of_ge hd h hx', stretch_of_ge he h.symm (by linarith)]
    ring
  obtain rfl | hd := hd.eq_or_lt
  · simp [stretch, h.1 rfl]
  have he' : 0 < e := he.lt_of_ne fun he => hd.ne' (h.2 he.symm)
  have h₁ : max 0 (min (x - a) d) = x - a := by
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have h₂ : stretch a d e x - a = e * ((x - a) / d) := by
    rw [stretch, h₁]
    field_simp
    ring
  have h₃ : (x - a) / d ≤ 1 := (div_le_one hd).2 (by linarith)
  have h₄ : 0 ≤ (x - a) / d := div_nonneg (by linarith) hd.le
  rw [stretch, h₂, min_eq_left (mul_le_of_le_one_right he h₃), max_eq_right (by positivity),
    mul_div_cancel_left₀ _ he'.ne', stretch, h₁]
  ring

end Stretch

/-- The piecewise linear maps depend continuously on the intervals. -/
theorem continuous_stretch {Z : Type*} [TopologicalSpace Z] {a d e x : Z → ℝ} (ha : Continuous a)
    (hd : Continuous d) (he : Continuous e) (hx : Continuous x) (hd₀ : ∀ z, 0 ≤ d z)
    (h : ∀ z, d z = 0 ↔ e z = 0) : Continuous fun z => stretch (a z) (d z) (e z) (x z) := by
  refine hx.add (continuous_iff_continuousAt.2 fun z => ?_)
  by_cases hz : d z = 0
  · have h₀ : Tendsto (fun z => e z - d z) (𝓝 z) (𝓝 0) := by
      simpa [hz, (h z).1 hz] using (he.tendsto z).sub (hd.tendsto z)
    have h₁ := bdd_le_mul_tendsto_zero (f := fun z => max 0 (min (x z - a z) (d z)) / d z)
      (b := 0) (B := 1) (.of_forall fun z => div_nonneg (le_max_left _ _) (hd₀ z))
      (.of_forall fun z => div_le_one_of_le₀ (max_le (hd₀ z) (min_le_right _ _)) (hd₀ z)) h₀
    simpa [ContinuousAt, hz] using h₁
  · exact (ContinuousAt.div₀ (by fun_prop) hd.continuousAt hz).mul (he.sub hd).continuousAt

/-- **Horizontal motions.** Let `P 0, …, P n` and `Q 0, …, Q n` be increasing sequences of functions
that are equal at the same places. Then homeomorphisms of the line that depend continuously on the
parameter take one sequence to the other. -/
theorem exists_homeomorph_of_monotone {Z : Type*} [TopologicalSpace Z] {P Q : ℕ → Z → ℝ}
    (hP : ∀ i, Continuous (P i)) (hQ : ∀ i, Continuous (Q i)) (n : ℕ)
    (hP' : ∀ z, MonotoneOn (P · z) (Iic n)) (hQ' : ∀ z, MonotoneOn (Q · z) (Iic n))
    (h : ∀ i < n, ∀ z, P i z = P (i + 1) z ↔ Q i z = Q (i + 1) z) :
    ∃ F G : Z → ℝ → ℝ, (Continuous fun p : Z × ℝ => F p.1 p.2) ∧
      (Continuous fun p : Z × ℝ => G p.1 p.2) ∧ (∀ z x, G z (F z x) = x ∧ F z (G z x) = x) ∧
      (∀ i ≤ n, ∀ z, F z (P i z) = Q i z) ∧
      (∀ z x, P n z ≤ x → F z x = x - P n z + Q n z) ∧
      ∀ z, (∀ i ≤ n, P i z = Q i z) → ∀ x, F z x = x := by
  induction n with
  | zero =>
    exact ⟨fun z x => x - P 0 z + Q 0 z, fun z x => x - Q 0 z + P 0 z, by fun_prop, by fun_prop,
      fun z x => by constructor <;> ring, fun i hi z => by simp [Nat.le_zero.1 hi],
      fun _ _ _ => rfl, fun z hz x => by simp [hz 0 le_rfl]⟩
  | succ n ih =>
    obtain ⟨F, G, hF, hG, hFG, h₁, h₂, h₃⟩ := ih
      (fun z => (hP' z).mono (Iic_subset_Iic.2 n.le_succ))
      (fun z => (hQ' z).mono (Iic_subset_Iic.2 n.le_succ)) fun i hi => h i (by lia)
    have hn : n ∈ Iic (n + 1) := n.le_succ
    have hd (z) : 0 ≤ P (n + 1) z - P n z := sub_nonneg.2 (hP' z hn self_mem_Iic n.le_succ)
    have he (z) : 0 ≤ Q (n + 1) z - Q n z := sub_nonneg.2 (hQ' z hn self_mem_Iic n.le_succ)
    have hde (z) : P (n + 1) z - P n z = 0 ↔ Q (n + 1) z - Q n z = 0 := by
      rw [sub_eq_zero, sub_eq_zero, eq_comm, h n (by lia), eq_comm]
    refine ⟨fun z x => stretch (Q n z) (P (n + 1) z - P n z) (Q (n + 1) z - Q n z) (F z x),
      fun z x => G z (stretch (Q n z) (Q (n + 1) z - Q n z) (P (n + 1) z - P n z) x), ?_, ?_,
      fun z x => ⟨?_, ?_⟩, fun i hi z => ?_, fun z x hx => ?_, fun z hz x => ?_⟩ <;> dsimp only
    · exact continuous_stretch (by fun_prop) (by fun_prop) (by fun_prop) hF (fun _ => hd _)
        fun _ => hde _
    · exact hG.comp (continuous_fst.prodMk (continuous_stretch (by fun_prop) (by fun_prop)
        (by fun_prop) continuous_snd (fun _ => he _) fun _ => (hde _).symm))
    · rw [stretch_stretch (hd z) (he z) (hde z), (hFG z x).1]
    · rw [(hFG z _).2, stretch_stretch (he z) (hd z) (hde z).symm]
    · obtain hi | rfl := hi.lt_or_eq
      · rw [h₁ i (by lia), stretch_of_le (hQ' z hi.le hn (by lia))]
      · have h₄ := h₂ z (P (n + 1) z) (by linarith [hd z])
        rw [h₄, stretch_of_ge (hd z) (hde z) (by linarith)]
        ring
    · have h₄ := h₂ z x (by linarith [hd z])
      rw [h₄, stretch_of_ge (hd z) (hde z) (by linarith)]
      ring
    · rw [h₃ z (fun i hi => hz i (by lia)), stretch, hz n (by lia), hz (n + 1) le_rfl, sub_self,
        mul_zero, add_zero]

/-- **Horizontal isotopies.** Finitely many points of the line that move continuously and keep their
order are carried along by an isotopy that depends continuously on the parameter. -/
theorem exists_horizontal_isotopy {Y ι : Type*} [TopologicalSpace Y] [Finite ι]
    {c : ι → unitInterval × Y → ℝ} (hc : ∀ s, Continuous (c s))
    (h : ∀ s s' t y, c s (t, y) < c s' (t, y) ↔ c s (0, y) < c s' (0, y)) :
    ∃ φ : unitInterval → ℝ × Y ≃ₜ ℝ × Y, Continuous (fun p : unitInterval × ℝ × Y => φ p.1 p.2) ∧
      φ 0 = Homeomorph.refl _ ∧ (∀ t x, (φ t x).2 = x.2) ∧
        ∀ s t y, φ t (c s (0, y), y) = (c s (t, y), y) := by
  have := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  let σ (y : Y) : Fin (Fintype.card ι) ≃ ι := (Tuple.sort fun j => c (e j) (0, y)).trans e
  have hσ (z : unitInterval × Y) : Monotone fun j => c (σ z.2 j) z := fun i j hij =>
    not_lt.1 fun h' => not_lt.2 (Tuple.monotone_sort (fun j => c (e j) (0, z.2)) hij)
      ((h _ _ z.1 z.2).1 h')
  let C (i : ℕ) (z : unitInterval × Y) : ℝ :=
    if hi : i < Fintype.card ι then c (σ z.2 ⟨i, hi⟩) z else 0
  have hC₀ {i : ℕ} (hi : i < Fintype.card ι) (z) : C i z = c (σ z.2 ⟨i, hi⟩) z := dif_pos hi
  have hC (i : ℕ) : Continuous (C i) := by
    by_cases hi : i < Fintype.card ι
    · exact (continuous_of_monotone hc hσ ⟨i, hi⟩).congr fun z => (hC₀ hi z).symm
    · exact continuous_const.congr fun z => (dif_neg hi).symm
  have hC' (z : unitInterval × Y) : MonotoneOn (C · z) (Iic (Fintype.card ι - 1)) := by
    intro i hi j hj hij
    obtain hN | hN := Nat.eq_zero_or_pos (Fintype.card ι)
    · simp [C, hN]
    · simp only [mem_Iic] at hi hj
      simpa only [hC₀ (show i < Fintype.card ι by lia), hC₀ (show j < Fintype.card ι by lia)] using
        hσ z hij
  obtain ⟨F, G, hF, hG, hFG, h₁, -, h₂⟩ := exists_homeomorph_of_monotone
    (P := fun i z => C i (0, z.2)) (Q := C) (fun i => (hC i).comp (by fun_prop)) hC
    (Fintype.card ι - 1) (fun z => hC' (0, z.2)) hC' fun i hi z => by
      rw [hC₀ (by lia), hC₀ (by lia), hC₀ (by lia), hC₀ (by lia)]
      simp only [le_antisymm_iff, ← not_lt, h _ _ z.1 z.2]
  refine ⟨fun t =>
    { toFun := fun x => (F (t, x.2) x.1, x.2)
      invFun := fun x => (G (t, x.2) x.1, x.2)
      left_inv := fun x => Prod.ext (hFG _ _).1 rfl
      right_inv := fun x => Prod.ext (hFG _ _).2 rfl
      continuous_toFun := (hF.comp (by fun_prop :
        Continuous fun x : ℝ × Y => ((t, x.2), x.1))).prodMk continuous_snd
      continuous_invFun := (hG.comp (by fun_prop :
        Continuous fun x : ℝ × Y => ((t, x.2), x.1))).prodMk continuous_snd },
    (hF.comp (by fun_prop :
      Continuous fun p : unitInterval × ℝ × Y => ((p.1, p.2.2), p.2.1))).prodMk (by fun_prop),
    Homeomorph.ext fun x => Prod.ext (h₂ (0, x.2) (fun _ _ => rfl) x.1) rfl,
    fun _ _ => rfl, fun s t y => Prod.ext ?_ rfl⟩
  have hs := ((σ y).symm s).2
  have := h₁ ((σ y).symm s) (by lia) (t, y)
  rw [hC₀ hs, hC₀ hs] at this
  simpa using this

end KLR.StendhalPicture
