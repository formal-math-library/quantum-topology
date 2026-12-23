/-
The parameters of a category labelled by a completed orthogonal label set.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedLabels
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.LabelledParameters

/-!
# The parameters on a completed orthogonal label set

The label that completes `orthogonalLabels N M` contains the box `(1, 1)`, so it is none of the
columns, rows and hooks along which the parameters of a labelled category are read off.

* `TubaWenzl.threeBoxes_completedLabels`: the hypotheses of `TubaWenzl.exists_parameters`.
* `TubaWenzl.exists_isFusionTriple_of_completedLabels`: a category labelled by the completed set
  has the eigenvalues of a fusion triple of the printed one.
-/

open CategoryTheory MonoidalCategory YoungDiagram KazhdanWenzl TensorCat

namespace TubaWenzl

universe w v u

/-- Data along a column only see which columns and hooks are labels. -/
theorem HasChain.congr {k : Type*} [Field k] {S L : Set YoungDiagram} {P : Param k}
    {c h : ℕ → YoungDiagram} (hc : ∀ n, c n ∈ L ↔ c n ∈ S) (hh : ∀ n, h n ∈ L ↔ h n ∈ S)
    (H : HasChain L P c h) : HasChain S P c h := fun N hN hcN hP =>
  let ⟨C, h1, h2, h3⟩ := H N hN ((hc N).2 hcN) hP
  ⟨C, fun e => h1 (mt (hh _).1 e), fun e => h2 ((hh _).2 e), fun e => h3 (mt (hc _).1 e)⟩

variable {N M : ℕ}

/-- The completed label set contains `[2]`, `[1, 1]` and the diagrams of three boxes that
`exists_parameters` needs. -/
theorem threeBoxes_completedLabels
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ orthogonalLabels N M) :
    twoRow ∈ completedLabels N M ∧ twoCol ∈ completedLabels N M ∧
      threeRow ∈ completedLabels N M ∧ hookThree ∈ completedLabels N M ∧
        threeCol ∈ completedLabels N M :=
  have h := orthogonalLabels_subset_completedLabels N M
  have h₂ := threeBoxes_fusionLabels (Or.inl rfl) h3
  ⟨h h₂.1, h h₂.2.1, h (h3 _ (by decide)), h (h3 _ (by decide)), h (h3 _ (by decide))⟩

variable {A : Type w} [Ring A] {B : Set A}

/-- A category labelled by the completed orthogonal label set, with all diagrams of three boxes
in the printed one, has the eigenvalues of one of its fusion triples. -/
theorem exists_isFusionTriple_of_completedLabels
    (h3 : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ labelSet true true N M)
    (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C)
    (hX : IsBoxRuleLabelling (completedLabels N M) X) :
    ∃ q r γ : ℂ, IsFusionTriple (labelSet true true N M) q r γ ∧
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) (γ * q) (-γ * q⁻¹) (γ * r⁻¹) := by
  have := 𝒞.isTensor.toIsMultitensor
  obtain ⟨hN, hM⟩ := three_le_of_forall_card_three h3
  rw [labelSet_true_true] at h3 ⊢
  obtain ⟨h₂, h₁₁, h3s⟩ := threeBoxes_completedLabels h3
  obtain ⟨P, γ, p, T, hγ, hq, hT, -, -, he, -⟩ :=
    exists_parameters (k := ℂ) hX h₂ h₁₁ (Or.inr (Or.inr h3s))
  have hlab : T.IsLabelled p γ (completedLabels N M) :=
    ⟨hX, isConnectedBelow_completedLabels hN hM, hT, fun h => by simp [h] at hγ, hq, he⟩
  have hc : ∀ n, colDiagram n ∈ completedLabels N M ↔ colDiagram n ∈ orthogonalLabels N M :=
    fun n => mem_completedLabels_iff_of_notMem (by simp [mem_colDiagram])
  have hr : ∀ n, rowDiagram n ∈ completedLabels N M ↔ rowDiagram n ∈ orthogonalLabels N M :=
    fun n => mem_completedLabels_iff_of_notMem (by simp [mem_rowDiagram])
  have hh : ∀ n, colHook n ∈ completedLabels N M ↔ colHook n ∈ orthogonalLabels N M :=
    fun n => mem_completedLabels_iff_of_notMem (by simp [mem_colHook])
  have hk : ∀ n, rowHook n ∈ completedLabels N M ↔ rowHook n ∈ orthogonalLabels N M :=
    fun n => mem_completedLabels_iff_of_notMem (by simp [mem_rowHook])
  obtain ⟨hcol, hrow⟩ := hlab.hasChain h₂ h₁₁ (Or.inr (Or.inr h3s))
    (fun j hj => by
      obtain ⟨x, y, z, w⟩ := lengths_colDiagram (j + 2)
      obtain ⟨x', y', z', w'⟩ := lengths_colHook j
      rw [hc] at hj
      rw [hh]
      simp only [orthogonalLabels, Set.mem_ofPred_eq, x, y, z, w, x', y', z', w'] at hj ⊢
      omega)
    (fun j hj => by
      obtain ⟨x, y, z, w⟩ := lengths_rowDiagram (j + 2)
      obtain ⟨x', y', z', w'⟩ := lengths_rowHook j
      rw [hr] at hj
      rw [hk]
      simp only [orthogonalLabels, Set.mem_ofPred_eq, x, y, z, w, x', y', z', w'] at hj ⊢
      omega)
  exact exists_isFusionTriple (Or.inl rfl) h3 (hcol.congr hc hh) (hrow.congr hr hk) hγ hq he

end TubaWenzl
