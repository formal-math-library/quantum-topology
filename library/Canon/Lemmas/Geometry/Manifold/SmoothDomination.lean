/-
Smooth singular homology of manifolds dominated by open sets of normed spaces.
-/
import Canon.Lemmas.Geometry.Manifold.ChainPrism
import Canon.Lemmas.Geometry.Manifold.OpenRestrict
import Canon.Lemmas.SingularHomology.HomotopyBoundary
import Canon.Lemmas.StatementNotions.CurveArea.NullChain

/-!
# Smooth and singular cycles of dominated manifolds

Near a compact set the inclusion into a manifold, possibly of infinite dimension, may be smoothly
homotopic to a map through an open set of a normed space.  If this holds near every compact set,
then every singular cycle is homologous to a smooth one, and a smooth cycle that bounds a singular
chain bounds a smooth one.

## Main definitions and results

* `Manifold.IsDominatedNear`: the homotopy near a set.
* `Manifold.exists_smooth_cycle_of_isDominatedNear`: smooth representatives.
* `Manifold.exists_chainBoundary_eq_of_isDominatedNear`: smooth from singular boundaries.
-/

open Set TopologicalSpace SingularSubdivision
open scoped Manifold ContDiff

universe u

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Near the set `K` the identity of `M` is smoothly homotopic to a map through an open set `O` of
a normed space. -/
def IsDominatedNear (K : Set M) : Prop :=
  ∃ (V : Opens M) (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (O : Opens F)
    (ι : V → O) (ρ : O → M) (h : ℝ × V → M), K ⊆ V ∧ ContMDiff I 𝓘(ℝ, F) ∞ ι ∧
      ContMDiff 𝓘(ℝ, F) I ∞ ρ ∧ ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ h ∧ (∀ x, h (0, x) = x) ∧
      ∀ x, h (1, x) = ρ (ι x)

variable {I}

section Open

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (O : Opens F) {n : ℕ}

/-- A nonempty open set of a normed space is a smooth retract of itself. -/
theorem exists_retraction_opens [Nonempty O] :
    ∃ r : F → O, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ r O ∧ ∀ x : O, r x = x := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty O›
  refine ⟨fun x => if h : x ∈ O then ⟨x, h⟩ else x₀, fun x hx => ?_, fun x => dif_pos x.2⟩
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  exact contMDiffWithinAt_id.congr (fun y hy => congrArg Subtype.val (dif_pos hy))
    (congrArg Subtype.val (dif_pos hx))

end Open

variable [IsManifold I ∞ M] (hM : ∀ K : Set M, IsCompact K → IsDominatedNear I K) {n : ℕ}
include hM

/-- Every singular cycle of positive degree is homologous to a smooth one. -/
theorem exists_smooth_cycle_of_isDominatedNear {z : SChain M (n + 1)} (hz : sbdry M n z = 0) :
    ∃ c : SmoothSimplex I M (n + 1) →₀ ℤ, chainBoundary n c = 0 ∧
      ∃ w, sbdry M (n + 1) w = toSChain (n + 1) c - z := by
  obtain ⟨V, F, _, _, O, ι, ρ, h, hV, hι, hρ, hh, h₀, h₁⟩ := hM (⋃ σ ∈ z.support, range σ)
    (z.support.isCompact_biUnion fun σ _ => isCompact_range σ.continuous)
  obtain ⟨d, hd⟩ : ∃ d : SChain V (n + 1), push ⟨(↑), continuous_subtype_val⟩ (n + 1) d = z :=
    exists_push_val_eq (S := (V : Set M)) fun σ hσ =>
      (subset_biUnion_of_mem (u := fun σ : C(Splx (n + 1), M) => range σ) hσ).trans hV
  have hd₀ : sbdry V n d = 0 := push_injective (φ := ⟨_, continuous_subtype_val⟩)
    Subtype.val_injective (by rw [push_sbdry, hd, hz, map_zero])
  rcases isEmpty_or_nonempty O with hO | hO
  · have : IsEmpty V := ⟨fun x => hO.false (ι x)⟩
    have : IsEmpty C(Splx (n + 1), V) := ⟨fun σ => isEmptyElim (σ (stdSimplex.vertex 0))⟩
    rw [Subsingleton.elim d 0, map_zero] at hd
    exact ⟨0, map_zero _, 0, by rw [map_zero, map_zero, ← hd, sub_zero]⟩
  obtain ⟨r, hr, hrO⟩ := exists_retraction_opens O
  obtain ⟨c, hc, w, hw⟩ := exists_smooth_cycle_of_retraction (I := 𝓘(ℝ, F))
    (contMDiff_subtype_val (U := O)) O.isOpen hr (fun x => x.2) hrO
    (z := push ⟨ι, hι.continuous⟩ (n + 1) d) (by rw [← push_sbdry, hd₀, map_zero])
  obtain ⟨w', hw'⟩ := exists_sbdry_eq_push_sub_push ⟨h, hh.continuous⟩ hd₀
  refine ⟨pushChain hρ (n + 1) c, by rw [chainBoundary_pushChain, hc, map_zero],
    push ⟨ρ, hρ.continuous⟩ (n + 2) w + w', ?_⟩
  have e₀ : (⟨h, hh.continuous⟩ : C(ℝ × V, M)).comp ((ContinuousMap.const V 0).prodMk (.id V)) =
      ⟨(↑), continuous_subtype_val⟩ := ContinuousMap.ext h₀
  have e₁ : (⟨h, hh.continuous⟩ : C(ℝ × V, M)).comp ((ContinuousMap.const V 1).prodMk (.id V)) =
      (⟨ρ, hρ.continuous⟩ : C(O, M)).comp ⟨ι, hι.continuous⟩ := ContinuousMap.ext h₁
  rw [map_add, ← push_sbdry, hw, hw', map_sub, push_push, e₀, e₁, hd,
    StatementNotions.CurveArea.toSChain_pushChain]
  abel

/-- A smooth cycle of positive degree that bounds a singular chain bounds a smooth chain. -/
theorem exists_chainBoundary_eq_of_isDominatedNear {c : SmoothSimplex I M (n + 1) →₀ ℤ}
    {w : SChain M (n + 2)} (hw : sbdry M (n + 1) w = toSChain (n + 1) c) :
    ∃ v : SmoothSimplex I M (n + 2) →₀ ℤ, chainBoundary (n + 1) v = c := by
  obtain ⟨V, F, _, _, O, ι, ρ, h, hV, hι, hρ, hh, h₀, h₁⟩ :=
    hM ((⋃ σ ∈ w.support, range σ) ∪ ⋃ σ ∈ c.support, range σ.1)
    ((w.support.isCompact_biUnion fun σ _ => isCompact_range σ.continuous).union
      (c.support.isCompact_biUnion fun σ _ => isCompact_range σ.continuous))
  obtain ⟨w', hw'⟩ : ∃ d : SChain V (n + 2), push ⟨(↑), continuous_subtype_val⟩ (n + 2) d = w :=
    exists_push_val_eq (S := (V : Set M)) fun σ hσ =>
      (subset_biUnion_of_mem (u := fun σ : C(Splx (n + 2), M) => range σ) hσ).trans
        (subset_union_left.trans hV)
  obtain ⟨d, hd, -⟩ := exists_pushChain_subtypeVal_eq (W := V) (c := c) fun σ hσ t =>
    hV (Or.inr (mem_biUnion hσ (mem_range_self t)))
  have hwd : sbdry V (n + 1) w' = toSChain (n + 1) d := push_injective
    (φ := ⟨_, continuous_subtype_val⟩) Subtype.val_injective (by
      rw [push_sbdry, hw', hw, ← hd, StatementNotions.CurveArea.toSChain_pushChain])
  have hdc : chainBoundary n d = 0 := toSChain_injective (by
    rw [← sbdry_toSChain, ← hwd, sbdry_sbdry, map_zero])
  rcases isEmpty_or_nonempty O with hO | hO
  · have : IsEmpty V := ⟨fun x => hO.false (ι x)⟩
    have : IsEmpty (SmoothSimplex I V (n + 1)) :=
      ⟨fun σ => isEmptyElim (σ.1 (stdSimplex.vertex 0))⟩
    exact ⟨0, by rw [map_zero, ← hd, Subsingleton.elim d 0, map_zero]⟩
  obtain ⟨r, hr, hrO⟩ := exists_retraction_opens O
  obtain ⟨v, hv⟩ := exists_chainBoundary_eq_of_retraction (I := 𝓘(ℝ, F))
    (contMDiff_subtype_val (U := O)) O.isOpen hr (fun x => x.2) hrO
    (c := pushChain hι (n + 1) d) (w := push ⟨ι, hι.continuous⟩ (n + 2) w') (by
      rw [← push_sbdry, hwd, StatementNotions.CurveArea.toSChain_pushChain])
  obtain ⟨B, hB⟩ := exists_chainBoundary_eq_of_homotopy hh (contMDiff_subtype_val (U := V))
    (hρ.comp hι) h₀ h₁ hdc
  refine ⟨pushChain hρ (n + 2) v - B, ?_⟩
  rw [map_sub, chainBoundary_pushChain, hv, hB, pushChain_pushChain, hd]
  abel

end Manifold
