import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.FurtherNotions.FilledBordism.CylinderBasis
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabBoundary

/-!
# The coloured boundary of a slab

The coloured boundary of a filling of a closed manifold `S` times an interval is the cylinder over
`S`.

## Main results

* `FurtherNotions.IsSlab.range_cylinderMap`: the part of the coloured boundary between two heights is
  the image of the cylinder.
* `FurtherNotions.IsSlab.exists_frame_cylinderMap`: it has the orientation of the cylinder, after a
  vector that points out of the half-space.
-/

open Bundle Module Set Function BordismB HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {m : ℕ} {M S : ClosedOrientedManifold m} {W : BordismB M S} {r : ℕ}
  {u : W.carrier → Fin r → ℝ} {c d : ℝ}

/-- The cylinder over the outgoing end of a bordism `W`, between the heights `c` and `d`, in the
boundary of the product of `W` and an interval. -/
def cylinderMap (W : BordismB M S) (u : W.carrier → Fin r → ℝ) (c d : ℝ)
    (z : (cylinder S).carrier) : (Fin r → ℝ) × (Fin (m + 1 + 1) → ℝ) :=
  slabMap (m + 1) (u ∘ W.outEnd) (cylinderIncl S c d z)

theorem contMDiff_cylinderMap (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) ∞ u) :
    ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1 + 1) → ℝ)) ∞ (cylinderMap W u c d) :=
  (contMDiff_slabMap (hu.comp W.contMDiff_outEnd)).comp (contMDiff_cylinderIncl S c d)

theorem injective_cylinderMap (hu : Injective u) (hcd : c < d) : Injective (cylinderMap W u c d) :=
  fun z z' h => by
  have h1 := W.isClosedEmbedding_outCollar_zero.injective (hu (congrArg Prod.fst h))
  have h2 := Pi.single_injective (M := fun _ : Fin (m + 1 + 1) => ℝ) _ (congrArg Prod.snd h)
  exact (cylinderDiffeomorph S).injective (Prod.ext (Subtype.ext
    (mul_left_cancel₀ (sub_pos.2 hcd).ne' (add_left_cancel h2))) h1)

theorem mfderiv_cylinderMap (hu : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, Fin r → ℝ) ∞ u)
    (z : (cylinder S).carrier) (v : TangentSpace (𝓡∂ (m + 1)) z) :
    mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1 + 1) → ℝ)) (cylinderMap W u c d) z v =
      (mfderiv (𝓡 m) 𝓘(ℝ, Fin r → ℝ) (u ∘ W.outEnd) (cylinderIncl S c d z).2
        (mfderiv (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) (cylinderIncl S c d) z v).2,
        Pi.single (Fin.last (m + 1))
          (mfderiv (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) (cylinderIncl S c d) z v).1) :=
  (mfderiv_comp_apply z ((contMDiff_slabMap (hu.comp W.contMDiff_outEnd)).mdifferentiableAt
    (by simp)) ((contMDiff_cylinderIncl S c d).mdifferentiableAt (by simp)) v).trans
      (mfderiv_slabMap (hu.comp W.contMDiff_outEnd) _ _)

variable {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {φ : Q → OrthonormalFrameB (m + 1 + 1) E}
  {G : Set (GraphInf (EuclideanSpace ℝ (Fin (m + 1 + 1))) E (m + 1 + 1) 0)} {a b : ℝ}
  (h : IsSlab φ G W.orientation u a b) (hac : a < c) (hcd : c < d) (hdb : d < b)

include h hac hcd hdb

/-- The coloured boundary of a filling of `S` times an interval is the cylinder over `S`. -/
theorem IsSlab.range_cylinderMap [IsEmpty M.carrier] :
    (range fun z => Total.toInf ((cylinderMap W u c d z).1, (cylinderMap W u c d z).2,
      ExtSimplex.vertex 0)) =
      {y | (y ∈ GraphInf.support (EuclideanSpace ℝ (Fin (m + 1 + 1))) E G ∧
        y.2.1 (Fin.last (m + 1)) ∈ Icc c d) ∧ y.1 0 = 0} := by
  have hlast : ∀ t : ℝ, (Pi.single (Fin.last (m + 1)) t : Fin (m + 1 + 1) → ℝ)
      (Fin.last (m + 1)) = t := fun t => Pi.single_eq_same (M := fun _ => ℝ) _ _
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    have ht := ((Supplements.range_segmentIncl hcd).subset ⟨cylinderDiffeomorph S z, rfl⟩).1
    exact ⟨⟨h.support_eq.ge ⟨(_, W.outEnd (cylinderDiffeomorph S z).2),
      ⟨⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩, mem_univ _⟩, rfl⟩,
      (congrArg (· ∈ Icc c d) (hlast _)).mpr ht⟩,
      (h.isBoundaryPoint_iff _).1 (W.isBoundaryPoint_outEnd _)⟩
  · rintro y ⟨⟨hy, ht⟩, h0⟩
    obtain ⟨⟨t, x⟩, -, rfl⟩ := h.support_eq.subset hy
    have htcd : t ∈ Icc c d := (congrArg (· ∈ Icc c d) (hlast t)).mp ht
    obtain ⟨s | s, rfl⟩ := W.range_sumElim_ends.ge ((h.isBoundaryPoint_iff x).2 h0)
    · exact isEmptyElim s
    · obtain ⟨q, hq⟩ : (t, s) ∈ range (Supplements.segmentIncl c d) :=
        (Supplements.range_segmentIncl hcd).ge ⟨htcd, trivial⟩
      refine ⟨(cylinderDiffeomorph S).symm q, ?_⟩
      have e : cylinderIncl S c d ((cylinderDiffeomorph S).symm q) = (t, s) :=
        (congrArg (Supplements.segmentIncl c d)
          ((cylinderDiffeomorph S).apply_symm_apply q)).trans hq
      exact congrArg (fun z => Total.toInf ((slabMap (m + 1) (u ∘ W.outEnd) z).1,
        (slabMap (m + 1) (u ∘ W.outEnd) z).2, ExtSimplex.vertex 0)) e

/-- A vector that points out of the half-space and a positive basis of the cylinder over `S` are a
frame. -/
theorem IsSlab.exists_frame_cylinderMap [NeZero m] (z : (cylinder S).carrier) :
    ∃ (e : Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡∂ (m + 1)) z)) (v : Fin r → ℝ),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
        (cylinder S).orientation.toFun z ∧ extendZero r v 0 < 0 ∧
      ∃ q : Q, ∀ i, ((Total.toInf ((cylinderMap W u c d z).1, (cylinderMap W u c d z).2,
          ExtSimplex.vertex 0),
        Fin.cons (α := fun _ => (ℕ → ℝ) × (Fin (m + 1 + 1) → ℝ)) (extendZero r v, 0)
          (fun k => extendZeroProd r (m + 1 + 1) (mfderiv (𝓡∂ (m + 1))
            𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1 + 1) → ℝ)) (cylinderMap W u c d) z (e k))) i),
        (⟨(φ q).proj, (φ q).basis i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) E)) ∈ G := by
  have hz := ((Supplements.range_segmentIncl hcd).subset ⟨cylinderDiffeomorph S z, rfl⟩).1
  have ht : (cylinderIncl S c d z).1 ∈ Ioo a b := ⟨hac.trans_le hz.1, hz.2.trans_lt hdb⟩
  obtain ⟨e, v, he, hv, q, hq⟩ := h.exists_frame_outEnd ht (cylinderIncl S c d z).2
  obtain ⟨B, hB, hB0, hBs⟩ := exists_basis_cylinder S hcd z e he
  refine ⟨B, v, hB, hv, q, fun i => (congrArg (fun v : (ℕ → ℝ) × (Fin (m + 1 + 1) → ℝ) =>
    ((Total.toInf ((cylinderMap W u c d z).1, (cylinderMap W u c d z).2, ExtSimplex.vertex 0), v),
      (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1 + 1))) E)) ∈ G)
      ?_).mp (hq i)⟩
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    let k : ℝ × EuclideanSpace ℝ (Fin m) → (ℕ → ℝ) × (Fin (m + 1 + 1) → ℝ) := fun w =>
      (extendZero r (mfderiv (𝓡 m) 𝓘(ℝ, Fin r → ℝ) (u ∘ W.outEnd) (cylinderIncl S c d z).2 w.2),
        Pi.single (Fin.last (m + 1)) w.1)
    refine Eq.trans ?_ (congrArg (extendZeroProd r (m + 1 + 1))
      (mfderiv_cylinderMap h.contMDiff z (B i))).symm
    induction i using Fin.cases with
    | zero =>
      refine Eq.trans (b := k (1, 0)) (Prod.ext ?_ rfl) (congrArg k hB0).symm
      exact ((congrArg (extendZero r) (map_zero _)).trans (extendZero_zero r)).symm
    | succ i =>
      exact Eq.trans (b := k (0, e i)) (Prod.ext rfl (Pi.single_zero _).symm)
        (congrArg k (hBs i)).symm

end FurtherNotions
