/-
Families of functions on a closed framed three-manifold which are bounded with all derivatives.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetProduct
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Limit
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Volume

/-!
# Families bounded with all derivatives

A family of smooth functions on a closed framed three-manifold is bounded with all derivatives if
each jet norm is bounded on it.  Such families are closed under products and under division by
functions bounded below.  Unit functions that carry one bounded family of connections to another
are bounded.

## Main definitions

* `FurtherProofs.PropertyP.IsJetBounded e f`: the notion.

## Main results

* `FurtherProofs.PropertyP.IsJetBounded.bilin`, `FurtherProofs.PropertyP.IsJetBounded.of_smul`:
  products and quotients.
* `FurtherProofs.PropertyP.IsJetBounded.of_frameDeriv`: gauge transformations between bounded
  connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {α : Type*} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The functions `f a` are smooth and bounded with all derivatives along the frame, each in square
mean. -/
structure IsJetBounded (e : ι → (x : M) → TangentSpace I x) (f : α → M → V) : Prop where
  contMDiff (a : α) : ContMDiff I 𝓘(ℝ, V) ∞ (f a)
  exists_le (k : ℕ) : ∃ R, ∀ a, jetNorm e k (f a) ≤ R

namespace IsJetBounded

variable {f g : α → M → V}

/-- One function. -/
theorem const {u : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) :
    IsJetBounded e fun _ : α => u :=
  ⟨fun _ => hu, fun k => ⟨jetNorm e k u, fun _ => le_rfl⟩⟩

/-- A part of the family. -/
theorem comp {β : Type*} (hf : IsJetBounded e f) (φ : β → α) : IsJetBounded e fun b => f (φ b) :=
  ⟨fun b => hf.contMDiff (φ b), fun k => (hf.exists_le k).imp fun _ h b => h (φ b)⟩

variable (he : IsLocalFrameOn I E ∞ e univ)

include he

/-- Derivatives along the frame. -/
theorem frameDeriv (hf : IsJetBounded e f) (i : ι) :
    IsJetBounded e fun a => frameDeriv e i (f a) :=
  ⟨fun a => contMDiff_frameDeriv' he i (hf.contMDiff a), fun k => by
    obtain ⟨R, hR⟩ := hf.exists_le (k + 1)
    exact ⟨R, fun a => (jetNorm_frameDeriv_le k (f a) i).trans (hR a)⟩⟩

variable [CompactSpace M]

/-- Sums. -/
theorem add (hf : IsJetBounded e f) (hg : IsJetBounded e g) : IsJetBounded e fun a => f a + g a :=
  ⟨fun a => (hf.contMDiff a).add (hg.contMDiff a), fun k => by
    obtain ⟨R, hR⟩ := hf.exists_le k
    obtain ⟨S, hS⟩ := hg.exists_le k
    exact ⟨R + S, fun a => (jetNorm_add_le he k (hf.contMDiff a) (hg.contMDiff a)).trans
      (add_le_add (hR a) (hS a))⟩⟩

/-- Images under a linear map. -/
theorem clm (L : V →L[ℝ] W) (hf : IsJetBounded e f) : IsJetBounded e fun a x => L (f a x) :=
  ⟨fun a => L.contMDiff.comp (hf.contMDiff a), fun k => by
    obtain ⟨R, hR⟩ := hf.exists_le k
    exact ⟨‖L‖ * R, fun a => (jetNorm_clm_le he L k (hf.contMDiff a)).trans
      (mul_le_mul_of_nonneg_left (hR a) (norm_nonneg L))⟩⟩

/-- Finite sums. -/
theorem sum {κ : Type*} {s : Finset κ} {f : κ → α → M → V} (hf : ∀ k ∈ s, IsJetBounded e (f k)) :
    IsJetBounded e fun a => ∑ k ∈ s, f k a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact const (contMDiff_const (c := (0 : V)))
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add he
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable [BoundarylessManifold I M] [T2Space M] [ConnectedSpace M] (hE : finrank ℝ E = 3)

include hE

/-- **Products.** -/
theorem bilin [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (β : V →L[ℝ] W →L[ℝ] U)
    {h : α → M → W} (hf : IsJetBounded e f) (hh : IsJetBounded e h) :
    IsJetBounded e fun a x => β (f a x) (h a x) :=
  ⟨fun a => contMDiff_bilin β (hf.contMDiff a) (hh.contMDiff a), fun k => by
    obtain ⟨R, hR⟩ := hf.exists_le (k + 2)
    obtain ⟨S, hS⟩ := hh.exists_le (k + 2)
    obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le he hE β (k + 2) (by omega)
    refine ⟨C * (R * S), fun a => (jetNorm_mono (by omega : k ≤ k + 2) _).trans
      ((hC _ (hf.contMDiff a) _ (hh.contMDiff a)).trans (mul_le_mul_of_nonneg_left ?_ hC0))⟩
    exact mul_le_mul (hR a) (hS a) (jetNorm_nonneg _ _) ((jetNorm_nonneg _ _).trans (hR a))⟩

/-- **Products of quaternions.** -/
theorem mul {u v : α → M → ℍ[ℝ]} (hu : IsJetBounded e u) (hv : IsJetBounded e v) :
    IsJetBounded e fun a x => u a x * v a x :=
  hu.bilin he hE (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hv

/-- **Division** by functions bounded below. -/
theorem of_smul [FiniteDimensional ℝ V] {ρ : α → M → ℝ} (hρ : IsJetBounded e ρ)
    (hρ' : ∀ a x, 1 / 2 ≤ ρ a x) (hf : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (f a))
    (h : IsJetBounded e fun a x => ρ a x • f a x) : IsJetBounded e f :=
  ⟨hf, fun k => by
    obtain ⟨R, hR⟩ := hρ.exists_le (k + 1)
    obtain ⟨S, hS⟩ := h.exists_le k
    obtain ⟨c, hc0, hc⟩ := exists_jetNorm_le_smul (V := V) he hE k R
    exact ⟨c * S, fun a => (hc _ (hρ.contMDiff a) (hρ' a) (hR a) _ (hf a)).trans
      (mul_le_mul_of_nonneg_left (hS a) hc0)⟩⟩

omit [BoundarylessManifold I M] [T2Space M] [ConnectedSpace M] hE in
/-- **Inverses of unit functions.** -/
theorem inv {u : α → M → ℍ[ℝ]} (hu : IsJetBounded e u) (h1 : ∀ a x, ‖u a x‖ = 1) :
    IsJetBounded e fun a x => (u a x)⁻¹ := by
  have h : (fun a x => (u a x)⁻¹) = fun a x => conjugation (u a x) := funext₂ fun a x =>
    inv_eq_of_mul_eq_one_left (by
      rw [conjugation_apply, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h1 a x]
      simp)
  rw [h]
  exact hu.clm he conjugation

/-- **Gauge transformations between bounded connections** are bounded. -/
theorem of_frameDeriv {u : α → M → ℍ[ℝ]} (hu : ∀ a, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (u a))
    (h1 : ∀ a x, ‖u a x‖ ≤ 1) {A B : ι → α → M → ℍ[ℝ]} (hA : ∀ i, IsJetBounded e (A i))
    (hB : ∀ i, IsJetBounded e (B i))
    (h : ∀ i a x, Manifold.frameDeriv e i (u a) x = u a x * B i a x - A i a x * u a x) :
    IsJetBounded e u := by
  have h0 : ∀ a, meanNorm e (u a) ≤ meanNorm e fun _ : M => (1 : ℝ) := fun a => by
    simpa using meanNorm_le_mul he (continuous_const (y := (1 : ℝ))) zero_le_one (f := u a)
      fun x => by simpa using h1 a x
  -- the derivative is bounded by the lower order of `u`
  have hsplit : ∀ k S T, (∀ a i, jetNorm e k (fun x => u a x * B i a x) ≤ S) →
      (∀ a i, jetNorm e k (fun x => A i a x * u a x) ≤ T) →
        ∃ R, ∀ a, jetNorm e (k + 1) (u a) ≤ R := fun k S T hS hT => by
    refine ⟨meanNorm e (fun _ : M => (1 : ℝ)) + ∑ _i : ι, (S + T), fun a => add_le_add (h0 a)
      (Finset.sum_le_sum fun i _ => ?_)⟩
    have h2 : Manifold.frameDeriv e i (u a) = (fun x => u a x * B i a x) - fun x =>
      A i a x * u a x := funext fun x => h i a x
    rw [h2]
    exact (jetNorm_sub_le he k
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hu a) ((hB i).contMDiff a))
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) ((hA i).contMDiff a) (hu a))).trans
        (add_le_add (hS a i) (hT a i))
  have hsum : ∀ {f : ι → ℝ} {g : ι → ℝ}, (∀ i, f i ≤ g i) → ∀ i, f i ≤ ∑ j, |g j| :=
    fun h i => ((h i).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |_|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  refine ⟨hu, fun k => ?_⟩
  induction k with
  | zero => exact ⟨_, h0⟩
  | succ k ih =>
    obtain ⟨R, hR⟩ := ih
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · choose S hS using fun i => (hB i).exists_le 0
      choose T hT using fun i => (hA i).exists_le 0
      refine hsplit 0 (∑ i, |S i|) (∑ i, |T i|) (fun a => hsum fun i => ?_)
        fun a => hsum fun i => ?_
      · refine le_trans ?_ (hS i a)
        refine (meanNorm_le_mul he ((hB i).contMDiff a).continuous zero_le_one fun x => ?_).trans_eq
          (one_mul _)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (h1 a x) (norm_nonneg _)
      · refine le_trans ?_ (hT i a)
        refine (meanNorm_le_mul he ((hA i).contMDiff a).continuous zero_le_one fun x => ?_).trans_eq
          (one_mul _)
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (h1 a x) (norm_nonneg _)
    · choose S hS using fun i => (hB i).exists_le (k + 1)
      choose T hT using fun i => (hA i).exists_le (k + 1)
      obtain ⟨C, hC0, hC⟩ :=
        exists_jetNorm_bilin_le_succ he hE (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hk
      obtain ⟨D, hD0, hD⟩ :=
        exists_jetNorm_bilin_le_succ he hE (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip hk
      refine hsplit k (∑ i, |C * (R * S i)|) (∑ i, |D * (R * T i)|) (fun a => hsum fun i => ?_)
        fun a => hsum fun i => ?_
      · exact (hC _ (hu a) _ ((hB i).contMDiff a)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (hR a) (hS i a) (jetNorm_nonneg _ _) ((jetNorm_nonneg _ _).trans (hR a))) hC0)
      · exact (hD _ (hu a) _ ((hA i).contMDiff a)).trans (mul_le_mul_of_nonneg_left
          (mul_le_mul (hR a) (hT i a) (jetNorm_nonneg _ _) ((jetNorm_nonneg _ _).trans (hR a))) hD0)

end IsJetBounded

/-- **Compactness.**  Finitely many sequences which are bounded with all derivatives converge with
all derivatives along a common subsequence. -/
theorem exists_subseq_tendsto {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    (he : IsLocalFrameOn I E ∞ e univ) {κ : Type*} [Finite κ] {f : κ → ℕ → M → V}
    (hf : ∀ k, IsJetBounded e (f k)) :
    ∃ (φ : ℕ → ℕ) (F : κ → M → V), StrictMono φ ∧ (∀ k, ContMDiff I 𝓘(ℝ, V) ∞ (F k)) ∧
      ∀ k j, Tendsto (fun n => jetNorm e j (f k (φ n) - F k)) atTop (𝓝 0) := by
  classical
  have := Fintype.ofFinite κ
  have h : ∀ s : Finset κ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k ∈ s, ∃ F : M → V,
      ContMDiff I 𝓘(ℝ, V) ∞ F ∧
        ∀ j, Tendsto (fun n => jetNorm e j (f k (φ n) - F)) atTop (𝓝 0) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun k hk => absurd hk (Finset.notMem_empty k)⟩
    | insert k s hk ih =>
      obtain ⟨φ, hφ, h⟩ := ih
      obtain ⟨ψ, F, hψ, hF, hlim⟩ := exists_subseq_tendsto_jetNorm he
        (fun n => (hf k).contMDiff (φ n)) fun j => ((hf k).exists_le j).imp fun R hR n => hR (φ n)
      refine ⟨φ ∘ ψ, hφ.comp hψ, fun l hl => ?_⟩
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact ⟨F, hF, hlim⟩
      · obtain ⟨F', hF', h'⟩ := h l hl
        exact ⟨F', hF', fun j => (h' j).comp hψ.tendsto_atTop⟩
  obtain ⟨φ, hφ, h⟩ := h Finset.univ
  choose F hF hlim using fun k => h k (Finset.mem_univ k)
  exact ⟨φ, F, hφ, hF, hlim⟩

end FurtherProofs.PropertyP
