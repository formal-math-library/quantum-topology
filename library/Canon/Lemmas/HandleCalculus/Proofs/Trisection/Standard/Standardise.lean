/-
Stabilisations standardise the splitting of the boundary of a middle piece.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Bends
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Faces
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Halves
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.StableEquivalence
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Standard.BendStep
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Sum

/-!
# Standardising the middle piece

After stabilisations which keep the parameter of the middle piece, the side of the first piece,
read on the boundary of the model by a piece map of the middle piece, is a bend of the standard
half up to moves by flows.

## Main results

* `HandleCalculus.IsTrisection.exists_pieceMap`, `HandleCalculus.IsTrisection.update_parameter`.
* `HandleCalculus.IsTrisection.exists_standard_side`: the standardisation.
-/

noncomputable section

open Set Function Relation Canon Bridge.Stable HandleCalculus.PieceSplitting
open scoped Manifold ContDiff

namespace HandleCalculus.IsTrisection

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}
  {o : Manifold.Orientation (𝓡 4) M}

omit [T2Space M] in
/-- A trisection has a piece map of each piece. -/
theorem exists_pieceMap (hT : IsTrisection g k T) (c : Fin 3) :
    ∃ f, IsPieceMap T c (k c) f :=
  let ⟨f, h₁, h₂, h₃, h₄, h₅⟩ := hT.piece c
  ⟨f, h₁, h₂, h₃, h₄, h₅⟩

omit [T2Space M] in
/-- A piece map gives the parameter of its piece. -/
theorem update_parameter (hT : IsTrisection g k T) {c : Fin 3} {m : ℕ}
    {f : EuclideanSpace ℝ (Fin 4) → M} (hf : IsPieceMap T c m f) :
    IsTrisection g (update k c m) T where
  iUnion_eq := hT.iUnion_eq
  piece d := by
    rcases eq_or_ne d c with rfl | h
    · rw [update_self]
      exact ⟨f, hf.1, hf.2, hf.3, hf.4, hf.5⟩
    · rw [update_of_ne h]
      exact hT.piece d
  inter := hT.inter

/-- **Standardisation of the middle piece.** -/
theorem exists_standard_side
    (hT : IsTrisection g k T) :
    ∃ (T' : Fin 3 → Set M) (g' : ℕ) (k' : Fin 3 → ℕ) (f : EuclideanSpace ℝ (Fin 4) → M)
      (W : Set (boundary (k' 1)).carrier),
      ReflTransGen (IsStabilisation o) T T' ∧ IsTrisection g' k' T' ∧ k' 1 = k 1 ∧
        IsPieceMap T' 1 (k' 1) f ∧ ReflTransGen IsBend (interior (side (k' 1) 1)) W ∧
        IsFlowMovable 3 W (interior ((f ∘ incl (k := k' 1)) ⁻¹' T' 0)) := by
  obtain ⟨f, hf⟩ := hT.exists_pieceMap 1
  have hsplit := hT.isSmoothHeegaardSplitting_faces (c := 1) hf.continuousOn hf.injOn hf.image_eq
    hf.isLocalDiffeomorphOn hf.corner
  obtain ⟨W₁, W, hW₁, hW, hm⟩ :=
    exists_bends_of_splittings hsplit (isSmoothHeegaardSplitting_halves (k 1))
  -- follow the bends of the side of `f`
  obtain ⟨T', g', k', f', hs, hT', hf', hmove⟩ : ∃ (T' : Fin 3 → Set M) (g' : ℕ)
      (k' : Fin 3 → ℕ) (f' : EuclideanSpace ℝ (Fin 4) → M),
      ReflTransGen (IsStabilisation o) T T' ∧ IsTrisection g' (update k' 1 (k 1)) T' ∧
        IsPieceMap T' 1 (k 1) f' ∧
        IsFlowMovable 3 W₁ (interior ((f' ∘ incl (k := k 1)) ⁻¹' T' 0)) := by
    clear hm
    induction hW₁ with
    | refl => exact ⟨T, g, k, f, .refl, hT.update_parameter hf, hf, .refl⟩
    | tail _ hb ih =>
      obtain ⟨T', g', k', f', hs, hT', hf', hm⟩ := ih
      obtain ⟨V, hbV, hmV⟩ := hb.exists_of_isFlowMovable hm
      have hk : update k' 1 (k 1) 1 = k 1 := update_self ..
      obtain ⟨T'', f'', hst, hf'', hside⟩ : ∃ T'' f'', IsStabilisation o T' T'' ∧
          IsPieceMap T'' 1 (k 1) f'' ∧
          IsFlowMovable 3 V (interior ((f'' ∘ incl (k := k 1)) ⁻¹' T'' 0)) := by
        have key : ∀ (m : ℕ) (hm : update k' 1 (k 1) 1 = m) (W : Set (boundary m).carrier),
            IsPieceMap T' 1 m f' → IsBend (interior ((f' ∘ incl (k := m)) ⁻¹' T' 0)) W →
            ∃ T'' f'', IsStabilisation o T' T'' ∧ IsPieceMap T'' 1 m f'' ∧
              IsFlowMovable 3 W (interior ((f'' ∘ incl (k := m)) ⁻¹' T'' 0)) := by
          rintro m rfl W hf hb
          exact IsPieceMap.exists_bendStep hT' hf hb
        exact key _ hk V hf' hbV
      obtain ⟨i, hi⟩ := hst.exists_isTrisection hT'
      refine ⟨T'', g' + 1, update k' 1 (k 1) + Pi.single i 1, f'', hs.tail hst,
        hi.update_parameter hf'', hf'', hmV.trans hside⟩
  refine ⟨T', g', update k' 1 (k 1), f', ?_⟩
  rw [update_self]
  exact ⟨W, hs, hT', rfl, hf', hW, hm.symm.trans hmove⟩

end HandleCalculus.IsTrisection

end
