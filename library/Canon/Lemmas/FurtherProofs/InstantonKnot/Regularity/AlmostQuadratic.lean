/-
Bounds of all derivatives for sections which almost solve quadratic equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.TermDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Powers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SupBound

/-!
# Almost quadratic equations

Let `D` be an operator of Dirac type on a closed four-manifold.  Sections `u` which tend to zero
with their first derivatives in the mean have bounded derivatives of all orders if the derivatives
of `D u` are bounded by products of two derivatives of `u`, up to a small multiple of the highest
one and up to a term of order zero.  This applies to equations whose leading part is near an
operator of Dirac type.

## Main results

* `FurtherProofs.InstantonKnot.exists_eLpNorm_le_of_tendsto`: the bounds in the mean, for the
  sizes of the derivatives.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_orderSize_le_of_tendsto`: the theorem.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (IsDiracSymbol eLpNorm_mul_le_two)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A term with a small coefficient is absorbed. -/
private theorem le_of_le_add_mul {x y z c C G Q S B δ ε n : ℝ≥0}
    (h : x ≤ c * (y + (C * (G + n * (y + S * (y * y + z * x))) + ε * x + Q))) (hy : y ≤ B)
    (hz : z ≤ δ) (h1 : c * C * n * S * δ ≤ 1 / 4) (h2 : c * ε ≤ 1 / 4) :
    x ≤ 2 * (c * (B + C * (G + n * (B + S * (B * B))) + Q)) := by
  have h3 : x ≤ c * (B + (C * (G + n * (B + S * (B * B + δ * x))) + ε * x + Q)) :=
    h.trans (by gcongr)
  have h4 := mul_le_mul_left h1 x
  have h5 := mul_le_mul_left h2 x
  rw [← NNReal.coe_le_coe] at h3 h4 h5 ⊢
  push_cast at h3 h4 h5 ⊢
  linarith

/-- A factor which makes a number small. -/
private theorem exists_pos_mul_le (c : ℝ≥0) : ∃ δ : ℝ≥0, 0 < δ ∧ c * δ ≤ 1 / 4 := by
  refine ⟨(4 * (c + 1))⁻¹, by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Sums in the mean. -/
private theorem eLpNorm_le_of_le_add {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {f a b : X → ℝ≥0∞} {s : Finset ι} {g : ι → X → ℝ≥0∞} (hg : ∀ j, Measurable (g j))
    (ha : Measurable a) (hb : Measurable b) {C ε : ℝ≥0}
    (h : ∀ x, f x ≤ C * (1 + ∑ j ∈ s, g j x) + ε * a x + b x) :
    eLpNorm f 2 μ ≤ C * (eLpNorm (fun _ => (1 : ℝ≥0∞)) 2 μ + ∑ j ∈ s, eLpNorm (g j) 2 μ) +
      ε * eLpNorm a 2 μ + eLpNorm b 2 μ := by
  have hm : Measurable fun x => 1 + ∑ j ∈ s, g j x :=
    measurable_const.add (Finset.measurable_sum s fun j _ => hg j)
  have h1 : eLpNorm (fun x => 1 + ∑ j ∈ s, g j x) 2 μ ≤
      eLpNorm (fun _ => (1 : ℝ≥0∞)) 2 μ + ∑ j ∈ s, eLpNorm (g j) 2 μ := by
    have h2 : (fun x => 1 + ∑ j ∈ s, g j x) = (fun _ => (1 : ℝ≥0∞)) + ∑ j ∈ s, g j :=
      funext fun x => by simp
    have h3 : Measurable (∑ j ∈ s, g j) := by
      convert! Finset.measurable_sum s fun j _ => hg j
      simp
    rw [h2]
    exact (eLpNorm_add_le aestronglyMeasurable_const h3.aestronglyMeasurable one_le_two).trans
      (add_le_add le_rfl (eLpNorm_sum_le (fun j _ => (hg j).aestronglyMeasurable) one_le_two))
  have h2 (c : ℝ≥0) (f : X → ℝ≥0∞) : eLpNorm (fun x => c * f x) 2 μ ≤ c * eLpNorm f 2 μ :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun x => by simp) 2
  have h3 := eLpNorm_add_le (μ := μ) (hm.const_mul (C : ℝ≥0∞)).aestronglyMeasurable
    (ha.const_mul (ε : ℝ≥0∞)).aestronglyMeasurable one_le_two
  exact (eLpNorm_mono_enorm h).trans ((eLpNorm_add_le ((hm.const_mul (C : ℝ≥0∞)).add
    (ha.const_mul (ε : ℝ≥0∞))).aestronglyMeasurable hb.aestronglyMeasurable one_le_two).trans
      (add_le_add (h3.trans (add_le_add ((h2 _ _).trans (mul_le_mul' le_rfl h1)) (h2 _ _))) le_rfl))

section Sizes

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} {N N' g : ℕ → ι → X → ℝ≥0∞}

/-- Products of two sizes whose orders add up to `m`, in the mean. -/
private theorem exists_eLpNorm_mul_le (hN : ∀ m i, Measurable (N m i))
    (hmono : ∀ {j m}, j ≤ m → ∀ i x, N j i x ≤ N m i x)
    (h4 : ∀ m, ∃ D : ℝ≥0, ∀ i, eLpNorm (N m i) 4 μ ≤ D * eLpNorm (N (m + 1) i) 2 μ) {m : ℕ}
    (hm : m ≠ 0) : ∃ S : ℝ≥0, ∀ i, ∀ j ≤ m, eLpNorm (fun x => N j i x * N (m - j) i x) 2 μ ≤
      S * (eLpNorm (N m i) 2 μ * eLpNorm (N m i) 2 μ +
        eLpNorm (N 1 i) 2 μ * eLpNorm (N (m + 1) i) 2 μ) := by
  choose D hD using h4
  set S := ∑ i ∈ Finset.range (m + 1), D i
  refine ⟨S * S, fun i j hj => ?_⟩
  have h (k : ℕ) (hk : k ≤ m) : eLpNorm (N k i) 4 μ ≤ S * eLpNorm (N (k + 1) i) 2 μ :=
    (hD k i).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (Finset.single_le_sum
      (f := D) (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))) le_rfl)
  have hN' {j k : ℕ} (hjk : j ≤ k) : eLpNorm (N j i) 2 μ ≤ eLpNorm (N k i) 2 μ :=
    eLpNorm_mono_enorm fun x => hmono hjk i x
  refine (eLpNorm_mul_le_two (hN j i).aemeasurable (hN (m - j) i).aemeasurable).trans
    ((mul_le_mul' (h j hj) (h (m - j) (Nat.sub_le m j))).trans ?_)
  rw [mul_mul_mul_comm, ENNReal.coe_mul]
  refine mul_le_mul' le_rfl ?_
  obtain rfl | hj0 := j.eq_zero_or_pos
  · exact le_add_self
  obtain rfl | hjm := hj.eq_or_lt
  · rw [mul_comm, Nat.sub_self]
    exact le_add_self
  · exact (mul_le_mul' (hN' hjm) (hN' (by omega))).trans le_self_add

/-- **Almost quadratic inequalities.**  The sizes `N m i` of the derivatives up to the order `m` of
sections which tend to zero with their first derivatives in the mean are bounded in the mean, if an
operator which gains one derivative carries the sections to products of two derivatives, up to a
small multiple of the highest derivative and up to a term `g` of order zero. -/
theorem exists_eLpNorm_le_of_tendsto [IsFiniteMeasure μ] {l : Filter ι}
    (hN : ∀ m i, Measurable (N m i)) (hmono : ∀ {j m}, j ≤ m → ∀ i x, N j i x ≤ N m i x)
    (hfin : ∀ m i, ∃ a : ℝ≥0, eLpNorm (N m i) 2 μ = a)
    (h4 : ∀ m, ∃ D : ℝ≥0, ∀ i, eLpNorm (N m i) 4 μ ≤ D * eLpNorm (N (m + 1) i) 2 μ)
    (hN' : ∀ m, ∃ c : ℝ≥0, ∀ i, eLpNorm (N (m + 1) i) 2 μ ≤
      c * (eLpNorm (N m i) 2 μ + eLpNorm (N' m i) 2 μ))
    (h1 : Tendsto (fun i => eLpNorm (N 1 i) 2 μ) l (𝓝 0)) (hg : ∀ m i, Measurable (g m i))
    (hg' : ∀ (m : ℕ) (B : ℝ≥0), ∃ D : ℝ≥0, ∀ᶠ i in l,
      eLpNorm (N m i) 2 μ ≤ B → eLpNorm (g m i) 2 μ ≤ D)
    (hD : ∀ m, ∃ C : ℝ≥0, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ i in l, ∀ x, N' m i x ≤
      C * (1 + ∑ j ∈ Finset.range (m + 1), (1 + N j i x) * N (m - j) i x) +
        ε * N (m + 1) i x + g m i x) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, eLpNorm (N (m + 1) i) 2 μ ≤ C := by
  induction m with
  | zero => exact ⟨1, h1.eventually_le_const (by simp)⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨c, hc⟩ := hN' (m + 1)
    obtain ⟨C, hC⟩ := hD (m + 1)
    obtain ⟨S, hS⟩ := exists_eLpNorm_mul_le hN hmono h4 m.succ_ne_zero
    obtain ⟨G, hG⟩ : ∃ G : ℝ≥0, eLpNorm (fun _ => (1 : ℝ≥0∞)) 2 μ = G :=
      ⟨_, (ENNReal.coe_toNNReal (memLp_const_enorm (by simp)).2.ne).symm⟩
    obtain ⟨Q, hQ⟩ := hg' (m + 1) B
    set n : ℝ≥0 := ((m + 2 : ℕ) : ℝ≥0)
    obtain ⟨ε, hε, hε'⟩ := exists_pos_mul_le c
    obtain ⟨δ, hδ, hδ'⟩ := exists_pos_mul_le (c * C * n * S)
    refine ⟨2 * (c * (B + C * (G + n * (B + S * (B * B))) + Q)), ?_⟩
    filter_upwards [hB, hC ε hε, h1.eventually_le_const (ENNReal.coe_pos.2 hδ), hQ]
      with i h2 h3 h4 h9
    have h5 := eLpNorm_le_of_le_add (μ := μ) (fun j => ((measurable_const (a := 1)).add
      (hN j i)).mul (hN (m + 1 - j) i)) (hN (m + 1 + 1) i) (hg (m + 1) i) h3
    have h6 (j : ℕ) (hj : j ≤ m + 1) : eLpNorm (fun x => (1 + N j i x) * N (m + 1 - j) i x) 2 μ ≤
        eLpNorm (N (m + 1) i) 2 μ + S * (eLpNorm (N (m + 1) i) 2 μ * eLpNorm (N (m + 1) i) 2 μ +
          eLpNorm (N 1 i) 2 μ * eLpNorm (N (m + 1 + 1) i) 2 μ) := by
      have h7 := hN (m + 1 - j) i
      simp only [add_mul, one_mul]
      exact (eLpNorm_add_le h7.aestronglyMeasurable ((hN j i).mul h7).aestronglyMeasurable
        one_le_two).trans (add_le_add (eLpNorm_mono_enorm fun x => hmono (Nat.sub_le _ j) i x)
          (hS i j hj))
    have h7 := hc i
    have h8 := Finset.sum_le_card_nsmul (Finset.range (m + 1 + 1)) _ _ fun j hj =>
      h6 j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [Finset.card_range, nsmul_eq_mul] at h8
    replace h5 := h5.trans (add_le_add (add_le_add (mul_le_mul' le_rfl (add_le_add hG.le h8))
      le_rfl) (h9 h2))
    replace h7 := h7.trans (mul_le_mul' le_rfl (add_le_add le_rfl h5))
    obtain ⟨x, hx⟩ := hfin (m + 1 + 1) i
    obtain ⟨y, hy⟩ := hfin (m + 1) i
    obtain ⟨z, hz⟩ := hfin 1 i
    rw [hz] at h4
    rw [hy] at h2
    rw [hx, hy, hz] at h7
    rw [hx]
    exact ENNReal.coe_le_coe.2 (le_of_le_add_mul (by exact_mod_cast h7) (by exact_mod_cast h2)
      (by exact_mod_cast h4) hδ' hε')

end Sizes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

variable {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin 4 → V →L[ℝ] W} {ι : Type*}
  {l : Filter ι} {u : ι → M → V}

/-- **Almost quadratic equations.**  Sections which tend to zero in `L²_1` have bounded derivatives
of all orders if an operator of Dirac type carries them to products of two of their derivatives, up
to a small multiple of the highest derivative and up to a term `g` of order zero. -/
theorem IsParallelSymbol.exists_orderSize_le_of_tendsto (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) (hu : ∀ i, F.IsSmooth (u i))
    (h1 : Tendsto (fun i => eLpNorm (F.orderSize 1 (u i)) 2 T.volume) l (𝓝 0))
    {g : ℕ → ι → M → ℝ≥0∞} (hg : ∀ m i, Measurable (g m i))
    (hg' : ∀ (m : ℕ) (B : ℝ≥0), ∃ D : ℝ≥0, ∀ᶠ i in l,
      eLpNorm (F.orderSize m (u i)) 2 T.volume ≤ B → eLpNorm (g m i) 2 T.volume ≤ D)
    (hD : ∀ m, ∃ C : ℝ≥0, ∀ ε : ℝ≥0, 0 < ε → ∀ᶠ i in l, ∀ x,
      F'.orderSize m (fun x => ∑ k, γ k (F.deriv k (u i) x)) x ≤
        C * (1 + ∑ j ∈ Finset.range (m + 1), (1 + F.orderSize j (u i) x) *
          F.orderSize (m - j) (u i) x) + ε * F.orderSize (m + 1) (u i) x + g m i x) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ x, F.orderSize m (u i) x ≤ C := by
  obtain hM | hM := isEmpty_or_nonempty M
  · exact ⟨0, .of_forall fun i x => isEmptyElim x⟩
  have hE := T.finrank_eq
  have hf := CompactSpace.isFiniteMeasure (μ := T.volume)
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_tendsto (μ := T.volume)
    (N := fun m i => F.orderSize m (u i))
    (N' := fun m i => F'.orderSize m fun x => ∑ k, γ k (F.deriv k (u i) x))
    (fun m i => MetricBundle.measurable_orderSize m (hu i))
    (fun h i x => MetricBundle.orderSize_le_orderSize h) (fun m i => by
      obtain ⟨C, hC⟩ := (hu i).exists_orderSize_le m
      exact ⟨_, (ENNReal.coe_toNNReal ((eLpNorm_mono_enorm (g := fun _ => (C : ℝ≥0∞)) hC).trans_lt
        (memLp_const_enorm (by simp)).2).ne).symm⟩) (fun m => by
      obtain ⟨D, hD⟩ := F.exists_eLpNorm_orderSize_le_four hE isCompact_univ m
      exact ⟨D, fun i => hD _ (hu i) (subset_univ _)⟩) (fun m => by
      obtain ⟨c, hc⟩ := h.exists_eLpNorm_orderSize_succ_le hγ isCompact_univ isCompact_univ
        interior_univ.ge m
      exact ⟨c, fun i => by simpa using hc _ (hu i)⟩) h1 hg hg' hD (m + 3)
  obtain ⟨D, hD'⟩ := F.exists_orderSize_le_eLpNorm isCompact_univ interior_univ.ge m
  refine ⟨D * C, hC.mono fun i hi x => ?_⟩
  have h2 := hD' _ (hu i) x (mem_univ x)
  rw [Measure.restrict_univ, hE] at h2
  exact h2.trans ((mul_le_mul' le_rfl hi).trans_eq (ENNReal.coe_mul D C).symm)

end FurtherProofs.InstantonKnot
