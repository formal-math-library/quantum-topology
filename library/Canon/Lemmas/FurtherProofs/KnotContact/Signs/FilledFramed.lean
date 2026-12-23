/-
Problems with pieces of families put in at small scales are framed.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FamilyPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PieceValues
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Pieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarFraming

/-!
# Filled problems are framed

When pieces that belong to families of framed problems are put in at the punctures of a framed
problem, the result is framed at all small scales, near every time at once.

## Main results

* `KnotContact.DiscProblem.exists_isFramed_filled`: filled problems are framed.
* `KnotContact.DiscProblem.exists_isComparable_filled`: they have a sign.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A framed operator as a problem over itself. -/
theorem EndOperator.IsFramed.isComparable {C : EndOperator} {r : Vec} (h : C.IsFramed r) :
    C.toProblem.IsComparable C r where
  isOver := ⟨h.1, h.2.1, h.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩
  isFramed := h.2.2.2
  exists_gauge := ⟨fun _ => .id ℂ Vec, contDiffOn_const, fun _ _ => Function.bijective_id,
    ⟨0, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  image_far := ⟨0, fun j => j.elim0⟩

namespace DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}

/-- **Filled problems are framed** at small scales, near every time at once. -/
theorem exists_isFramed_filled (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (Z : ∀ i, EndFamily (C i)) {K : Set ℝ}
    (hZ : ∀ i, ∀ t ∈ K, ((Z i).at t).IsComparable (C i) (r i)) {t₀ : ℝ} (ht₀ : t₀ ∈ K) :
    ∃ ε₀ > 0, ∀ᶠ t in 𝓝[K] t₀, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      let R := P.filled top Q (fun i => (Z i).at t) ε
      R.IsOver top ∧ R.IsFramed P.radial ∧
        ∃ ρ : ℝ, ∀ j, ∀ z ∈ upperHalf, ρ ≤ ‖z‖ → R.image j z = 0 := by
  obtain ⟨X, hX⟩ := P.exists_isMarkedBy
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_isPiece_of_isStar hP hends hQ hX
  obtain ⟨δ₂, hδ₂, h₂⟩ := htop.exists_isFramed_iff
  choose δ₃ hδ₃ h₃ using fun i => (Z i).exists_isPiece (hC i) (hZ i t₀ ht₀)
  have hδ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 δ₁ ∧ δ ∈ Ioo 0 δ₂ ∧ ∀ i, δ ∈ Ioo 0 (δ₃ i) := by
    filter_upwards [Ioo_mem_nhdsGT hδ₁, Ioo_mem_nhdsGT hδ₂,
      eventually_all.2 fun i => Ioo_mem_nhdsGT (hδ₃ i)] with δ h h' h'' using ⟨h, h', h''⟩
  obtain ⟨δ, hδ1, hδ2, hδ3⟩ := hδ.exists
  choose N A M hp using fun i => h₃ i δ (hδ3 i)
  obtain ⟨N', hN'⟩ := (Set.finite_range N).bddAbove
  obtain ⟨A', hA'⟩ := (Set.finite_range A).bddAbove
  obtain ⟨M', hM'⟩ := (Set.finite_range M).bddAbove
  obtain ⟨ρ, hρ⟩ := (Set.finite_range fun i => (Z i).radius).bddAbove
  obtain ⟨Λ, η, N₁, A₁, M₁, hη, h₄⟩ := h₁ δ hδ1 N' A' M'
  obtain ⟨ε₀, hε₀, h₅⟩ := exists_isStar_filled hP hends htop.isFramed
    (fun i => (hC i).isFramed) hX Q ρ Λ hη
  refine ⟨ε₀, hε₀, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 hp)] with t ht hp ε hε
  obtain ⟨hover, him, eU, eQ, hstar⟩ := h₅ ε hε (fun i => (Z i).at t) fun i =>
    ⟨(hZ i t ht).isOver, (hZ i t ht).isFramed.1,
      fun s hs => (Z i).frame_far t s ((hρ ⟨i, rfl⟩).trans hs),
      fun z hz h => (Z i).potential_far t z hz ((hρ ⟨i, rfl⟩).trans h)⟩
  have hpiece := h₄ _ _ _ _ _ eU eQ (fun i => ⟨(hZ i t ht).isOver,
    (hp i).mono (hN' ⟨i, rfl⟩) (hA' ⟨i, rfl⟩) (hM' ⟨i, rfl⟩)⟩) hover him hstar
  have hfar : ∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ →
      (P.filled top Q (fun i => (Z i).at t) ε).image j z = 0 := by
    obtain ⟨-, -, X, f, a, b, -, -, -, -, h, -⟩ := hpiece
    exact ⟨A₁, h⟩
  exact ⟨hover, (h₂ δ hδ2 _ hover him hfar hpiece.form_mem).2 ⟨_, _, _, hpiece⟩, hfar⟩

/-- **Filled problems are comparable** to the end at small scales, if there are as many equations as
the indices demand. -/
theorem exists_isComparable_filled (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (hn : n + ∑ i, (C i).index = P.unknowns + top.index) (Z : ∀ i, EndFamily (C i)) {K : Set ℝ}
    (hZ : ∀ i, ∀ t ∈ K, ((Z i).at t).IsComparable (C i) (r i)) {t₀ : ℝ} (ht₀ : t₀ ∈ K) :
    ∃ ε₀ > 0, ∀ᶠ t in 𝓝[K] t₀, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      (P.filled top Q (fun i => (Z i).at t) ε).IsComparable top P.radial := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_isFramed_filled hP htop hC hends hQ Z hZ ht₀
  refine ⟨ε₀, hε₀, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h] with t ht h ε hε
  obtain ⟨hover, hf, hfar⟩ := h ε hε
  refine ⟨hover, hf, (htop.exists_isGauge_iff hover hf).2 ?_, hfar⟩
  have h₆ i : ((Z i).at t).equations = ((Z i).at t).unknowns + (C i).index :=
    ((hC i).exists_isGauge_iff (hZ i t ht).isOver (hZ i t ht).isFramed).1 (hZ i t ht).exists_gauge
  change n + ∑ i, ((Z i).at t).equations = P.unknowns + ∑ i, ((Z i).at t).unknowns + top.index
  rw [Finset.sum_congr rfl fun i _ => h₆ i, Finset.sum_add_distrib]
  omega

/-- A problem with a sign has as many equations as the indices demand. -/
theorem HasSign.add_eq (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q) {σ : ℤˣ}
    (h : P.HasSign top C Q σ) : n + ∑ i, (C i).index = P.unknowns + top.index := by
  have hZ i : (C i).toProblem.IsComparable (C i) (r i) := (hC i).isFramed.isComparable
  obtain ⟨ε₀, hε₀, h₀⟩ := exists_isFramed_filled hP htop hC hends hQ
    (fun i => .const (C i).toProblem (hZ i).isOver (hZ i).isFramed.1 (hZ i).image_far
      (hZ i).isFramed.2.1) (fun i t _ => hZ i) (mem_univ 0)
  obtain ⟨ε₁, hε₁, h₁⟩ := (hasSign_iff_filled Q σ).1 h
  obtain ⟨ε, hε⟩ := nonempty_Ioo.2 (lt_min hε₀ hε₁)
  obtain ⟨hover, hf, -⟩ := h₀.self_of_nhdsWithin (mem_univ 0) ε
    ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h₂ := (htop.exists_isGauge_iff hover hf).1
    (h₁ ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩).1
  change n + ∑ i, (C i).index = P.unknowns + ∑ i : Fin P.arity, 0 + top.index at h₂
  simpa using h₂

end DiscProblem

end KnotContact

end
