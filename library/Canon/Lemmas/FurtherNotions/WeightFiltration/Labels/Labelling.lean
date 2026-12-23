/-
Labels for the simplices of a total cycle.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Chains

/-!
# Labelling total cycles

The simplices of a total cycle that are small for given neighbourhoods of the points of the levels
can be labelled: the complex of labels is acyclic.
-/

open AlgebraicTopology CategoryTheory Finsupp Simplicial Set

noncomputable section

namespace FurtherNotions.WeightFiltration

section

variable {S : Type} [TopologicalSpace S] {q : ℕ}

/-- The labelled simplices that lie in the neighbourhoods of their labels. -/
def near (N : S → Set S) (b q : ℕ) : Set (LabelledSimplex S b q) :=
  {u | ∀ t j, SingularSimplex.toMap u.2 t ∈ N (u.1 j)}

variable (l : (TopCat.toSSet.obj (TopCat.of S)) _⦋q⦌ → S)

/-- A simplex `σ` with the label `l σ`. -/
def label (σ : (TopCat.toSSet.obj (TopCat.of S)) _⦋q⦌) : LabelledSimplex S 0 q :=
  (fun _ => l σ, σ)

/-- A labelled simplex `σ` with the further label `l σ`. -/
def addLabel (b : ℕ) (u : LabelledSimplex S b q) : LabelledSimplex S (b + 1) q :=
  (Fin.cons (l u.2) u.1, u.2)

/-- Leaving out a label after adding one to the simplices with one label. -/
theorem labelBoundary_addLabel_zero (z : LabelledChain S 0 q) :
    labelBoundary S 0 q (lmapDomain ℤ ℤ (addLabel l 0) z) =
      z - lmapDomain ℤ ℤ (label l) (lmapDomain ℤ ℤ Prod.snd z) := by
  unfold labelBoundary
  rw [alternatingSum_lmapDomain (g := id) (t' := label l) (f' := fun _ : Fin 1 => Prod.snd)]
  · simp [alternatingSum, lmapDomain_id]
  · exact fun u => Prod.ext (funext fun k => by simp [addLabel]) rfl
  · exact fun j u => Prod.ext (funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      simp [addLabel, label]) rfl

/-- Leaving out a label after adding one to the simplices with several labels. -/
theorem labelBoundary_addLabel_succ (b : ℕ) (z : LabelledChain S (b + 1) q) :
    labelBoundary S (b + 1) q (lmapDomain ℤ ℤ (addLabel l (b + 1)) z) =
      z - lmapDomain ℤ ℤ (addLabel l b) (labelBoundary S b q z) := by
  unfold labelBoundary
  rw [alternatingSum_lmapDomain (g := id) (t' := addLabel l b)
    (f' := fun j : Fin (b + 2) => Prod.map (· ∘ j.succAbove) id)]
  · simp [lmapDomain_id]
  · exact fun u => Prod.ext (funext fun k => by simp [addLabel]) rfl
  · exact fun j u => Prod.ext (Fin.cons_comp_succ_succAbove _ _ _) rfl

/-- The faces of simplices in the neighbourhoods of their labels are such simplices. -/
theorem simplexBoundary_mem_near {N : S → Set S} {b : ℕ} {z : LabelledChain S b (q + 1)}
    (hz : z ∈ supported ℤ ℤ (near N b (q + 1))) :
    simplexBoundary S b q z ∈ supported ℤ ℤ (near N b q) := by
  unfold simplexBoundary
  refine alternatingSum_mem_supported ?_ hz
  intro i u hu t j
  rw [Prod.map_snd, SingularSimplex.toMap_δ_apply]
  exact hu _ j

/-- Leaving out labels keeps simplices in the neighbourhoods of their labels. -/
theorem labelBoundary_mem_near {N : S → Set S} {b : ℕ} {z : LabelledChain S (b + 1) q}
    (hz : z ∈ supported ℤ ℤ (near N (b + 1) q)) :
    labelBoundary S b q z ∈ supported ℤ ℤ (near N b q) := by
  unfold labelBoundary
  refine alternatingSum_mem_supported ?_ hz
  exact fun _ _ hu t _ => hu t _

/-- The images of simplices in the neighbourhoods of their labels, if the maps respect the
neighbourhoods. -/
theorem faceBoundary_mem_near {T : Type} [TopologicalSpace T] {n b : ℕ} {e : Fin n → C(S, T)}
    {N : S → Set S} {M : T → Set T} (h : ∀ j x, MapsTo (e j) (N x) (M (e j x)))
    {z : LabelledChain S b q} (hz : z ∈ supported ℤ ℤ (near N b q)) :
    faceBoundary e z ∈ supported ℤ ℤ (near M b q) := by
  unfold faceBoundary
  refine alternatingSum_mem_supported ?_ hz
  exact fun i _ hu t j => h i _ (hu t j)

end

variable {Y : ℕ → Type} [∀ p, TopologicalSpace (Y p)] {d : ∀ p, Fin (p + 1) → C(Y (p + 1), Y p)}

/-- **Labels.**  If the simplices of a total cycle are small for neighbourhoods of the points of the
levels that the faces respect, the cycle comes from a labelled one. -/
theorem exists_isLabelledCycle
    (hd : ∀ (p : ℕ) (i j : Fin (p + 1)), i ≤ j → ∀ x,
      d p i (d (p + 1) j.succ x) = d p j (d (p + 1) i.castSucc x))
    {w : ∀ p q, singularChain (Y (p + 1)) q} (hw : IsTotalCycle d w)
    {N : ∀ p, Y (p + 1) → Set (Y (p + 1))}
    (hN : ∀ p j x, MapsTo (d (p + 1) j) (N (p + 1) x) (N p (d (p + 1) j x)))
    (hs : ∀ p q, ∀ σ ∈ (w p q).support, ∃ x, ∀ t, SingularSimplex.toMap σ t ∈ N p x) {r i : ℕ}
    (hr : ∀ p q, w p q ≠ 0 → p < r ∧ p + q = i) :
    ∃ z, IsLabelledCycle d z ∧ (∀ p b q, z p b q ∈ supported ℤ ℤ (near (N p) b q)) ∧
      (∀ p b q, z p b q ≠ 0 → p < r ∧ p + b + q = i) ∧
        ∀ p q, lmapDomain ℤ ℤ Prod.snd (z p 0 q) = w p q := by
  -- the labels of the simplices
  have hl (p q : ℕ) (σ : (TopCat.toSSet.obj (TopCat.of (Y (p + 1)))) _⦋q⦌) :
      ∃ x, (∃ x, ∀ t, SingularSimplex.toMap σ t ∈ N p x) →
        ∀ t, SingularSimplex.toMap σ t ∈ N p x := by
    by_cases h : ∃ x, ∀ t, SingularSimplex.toMap σ t ∈ N p x
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨SingularSimplex.toMap σ (stdSimplex.vertex 0), fun h' => absurd h' h⟩
  choose l hl using hl
  -- the labelled cycle
  let Z : ∀ b p q, LabelledChain (Y (p + 1)) b q := fun b =>
    Nat.rec (fun p q => lmapDomain ℤ ℤ (label (l p q)) (w p q))
      (fun b z p q => lmapDomain ℤ ℤ (addLabel (l p q) b) (simplexBoundary _ b q (z p (q + 1)) -
        (-1 : ℤ) ^ b • faceBoundary (d (p + 1)) (z (p + 1) q))) b
  have hZ₀ (p q) : Z 0 p q = lmapDomain ℤ ℤ (label (l p q)) (w p q) := rfl
  have hZ (b p q) : Z (b + 1) p q = lmapDomain ℤ ℤ (addLabel (l p q) b)
    (simplexBoundary _ b q (Z b p (q + 1)) -
      (-1 : ℤ) ^ b • faceBoundary (d (p + 1)) (Z b (p + 1) q)) := rfl
  have hZw (p q) : lmapDomain ℤ ℤ Prod.snd (Z 0 p q) = w p q := by
    rw [hZ₀, lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp]
    exact mapDomain_id
  have key : ∀ b p q, labelBoundary _ b q (Z (b + 1) p q) = simplexBoundary _ b q (Z b p (q + 1)) -
      (-1 : ℤ) ^ b • faceBoundary (d (p + 1)) (Z b (p + 1) q) := by
    intro b
    induction b with
    | zero =>
      intro p q
      rw [hZ, labelBoundary_addLabel_zero, map_sub, pow_zero, one_smul,
        lmapDomain_snd_simplexBoundary, lmapDomain_snd_faceBoundary, hZw, hZw, hw, sub_self,
        map_zero, sub_zero]
    | succ b ih =>
      intro p q
      rw [hZ, labelBoundary_addLabel_succ, sub_eq_self]
      refine (congrArg _ ?_).trans (map_zero _)
      simp only [map_sub, map_zsmul, ← simplexBoundary_labelBoundary, labelBoundary_faceBoundary,
        ih, simplexBoundary_simplexBoundary, simplexBoundary_faceBoundary,
        faceBoundary_faceBoundary (hd (p + 1)), pow_succ]
      module
  refine ⟨fun p b q => Z b p q, fun p b q => ?_, fun p b q => ?_, fun p b q => ?_, hZw⟩
  · rw [key, sub_add_cancel]
  · induction b generalizing p q with
    | zero =>
      refine lmapDomain_mem_supported (s := {σ | σ ∈ (w p q).support}) ?_ ?_
      · exact fun σ hσ t _ => hl p q σ (hs p q σ hσ) t
      · exact (mem_supported ℤ _).2 subset_rfl
    | succ b ih =>
      refine lmapDomain_mem_supported (s := near (N p) b q) ?_ ?_
      · exact fun u hu t j => Fin.cases (hl p q u.2 ⟨u.1 0, fun t => hu t 0⟩ t) (hu t) j
      · exact Submodule.sub_mem _ (simplexBoundary_mem_near (ih p (q + 1)))
          (Submodule.smul_mem _ _ (faceBoundary_mem_near (hN p) (ih (p + 1) q)))
  · dsimp only
    induction b generalizing p q with
    | zero => exact fun h => hr p q fun h' => h (by rw [hZ₀, h', map_zero])
    | succ b ih =>
      refine fun h => by_contra fun h' => h ?_
      have h1 : Z b p (q + 1) = 0 := by_contra fun h1 => by
        have := ih p (q + 1) h1
        omega
      have h2 : Z b (p + 1) q = 0 := by_contra fun h2 => by
        have := ih (p + 1) q h2
        omega
      rw [hZ, h1, h2]
      simp

end FurtherNotions.WeightFiltration
