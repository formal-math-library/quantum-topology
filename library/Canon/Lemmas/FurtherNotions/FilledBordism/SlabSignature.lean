import Canon.Bordism.CornerMorphism
import Canon.Lemmas.Manifold.SegmentSignature
import Canon.Lemmas.FurtherNotions.FilledBordism.Slab
import Canon.Manifold.Orientation.Interval

/-!
# The signature of a slab

The part of a slab between two heights is the product of a segment and a compact manifold with
boundary.  It has corners, and its signature is zero.

## Main definitions and results

* `FurtherNotions.segmentPiece`: the product of a segment and a compact oriented manifold.
* `FurtherNotions.IsSlab.exists_cornerPiece`: the part of a slab between two heights.
-/

open Bundle Module Set Topology HigherBord
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherNotions

/-- A basis of a line followed by a basis of `V`, as a basis of their product. -/
theorem exists_basis_line_prod {L V : Type*} [AddCommGroup L] [Module ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (hL : finrank ℝ L = 1)
    (hV : finrank ℝ V = n) (w : Basis (Fin (finrank ℝ L)) ℝ L) (b : Basis (Fin n) ℝ V) :
    ∃ (B : Basis (Fin (finrank ℝ (L × V))) ℝ (L × V)) (h : finrank ℝ (L × V) = n + 1),
      B.orientation = Orientation.prod w.orientation (b.reindex (finCongr hV.symm)).orientation ∧
      B (Fin.cast h.symm 0) = (w (Fin.cast hL.symm 0), 0) ∧
      ∀ i : Fin n, B (Fin.cast h.symm i.succ) = (0, b i) := by
  let e := Orientation.finSumFinrankEquiv ℝ L V
  refine ⟨(w.prod (b.reindex (finCongr hV.symm))).reindex e,
    by rw [finrank_prod, hL, hV, add_comm], (Orientation.prod_basis_orientation _ _).symm, ?_,
    fun i => ?_⟩
  · rw [Basis.reindex_apply, show Fin.cast _ 0 = e (Sum.inl (Fin.cast hL.symm 0)) from
      Fin.ext (by simp [e, Orientation.finSumFinrankEquiv]), Equiv.symm_apply_apply]
    exact Prod.ext (Basis.prod_apply_inl_fst _ _ _) (Basis.prod_apply_inl_snd _ _ _)
  · rw [Basis.reindex_apply, show Fin.cast _ i.succ = e (Sum.inr (Fin.cast hV.symm i)) from
      Fin.ext (by simp [e, Orientation.finSumFinrankEquiv, hL, add_comm]), Equiv.symm_apply_apply]
    exact Prod.ext (Basis.prod_apply_inr_fst _ _ _)
      ((Basis.prod_apply_inr_snd _ _ _).trans (Basis.reindex_apply _ _ _))

section Segment

variable (c d : ℝ) [hcd : Fact (c < d)]

/-- At every point of a segment some vector is sent to `-1` by the differential of the inclusion in
the line, and it is a negative basis. -/
theorem exists_basis_icc (t : Icc c d) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡∂ 1) t),
      b.orientation = (-Manifold.Orientation.icc c d).toFun t ∧
      ∀ i, mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc c d → ℝ) t (b i) = (-1 : ℝ) := by
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
  have he : ∀ i, e i 0 = 1 := fun i => by
    simp [e, Subsingleton.elim (Fin.cast finrank_euclideanSpace_fin i) 0]
  by_cases ht : (t : ℝ) < d
  · refine ⟨e.map (LinearEquiv.neg ℝ), (Basis.orientation_map e (LinearEquiv.neg ℝ)).trans
      (Manifold.Orientation.map_neg_line.trans (congrArg Neg.neg (if_pos ht).symm)), fun i => ?_⟩
    rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt c d ht).mfderiv]
    exact congrArg Neg.neg (he i)
  · refine ⟨e, (neg_neg Manifold.Orientation.line).symm.trans (congrArg Neg.neg (if_neg ht).symm),
      fun i => ?_⟩
    rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_le c d (not_lt.1 ht)).mfderiv]
    exact congrArg Neg.neg (he i)

end Segment

variable {n : ℕ} [NeZero n] {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]

/-- The product of the segment from `c` to `d`, oriented downwards, and a compact oriented
manifold. -/
def segmentPiece (c d : ℝ) [Fact (c < d)] (o : Manifold.Orientation (𝓡∂ n) N) :
    Bordism.CornerPiece where
  vectorSpace := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n)
  model := ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace n)
  modelWithCorners := (𝓡∂ 1).prod (𝓡∂ n)
  manifold :=
    have : SecondCountableTopology (EuclideanHalfSpace n) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) N
    { carrier := Icc c d × N
      orientation := (-Manifold.Orientation.icc c d).prod o }

/-- The inclusion of the part of a slab between two heights. -/
def segmentMap {r : ℕ} (n : ℕ) (u : N → Fin r → ℝ) {c d : ℝ} (p : Icc c d × N) :
    (Fin r → ℝ) × (Fin (n + 1) → ℝ) :=
  slabMap n u (p.1, p.2)

section Map

variable {r : ℕ} {u : N → Fin r → ℝ} {c d : ℝ} [Fact (c < d)]

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ n) ∞ N] in
theorem contMDiff_segmentMap (hu : ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) ∞ u) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ n)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) ∞
      (segmentMap n u : Icc c d × N → _) :=
  (contMDiff_slabMap hu).comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ n) ∞ N] in
theorem mfderiv_segmentMap (hu : ContMDiff (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) ∞ u) (p : Icc c d × N)
    (v : TangentSpace ((𝓡∂ 1).prod (𝓡∂ n)) p) :
    mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (segmentMap n u) p v =
      (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) u p.2 v.2, Pi.single (Fin.last n)
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc c d → ℝ) p.1 v.1)) := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc c d → ℝ) p.1 :=
    (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero
  have hd := mfderiv_comp p ((contMDiff_slabMap (n := n) hu).mdifferentiableAt (by simp))
    (hval.prodMap (mdifferentiableAt_id (I := 𝓡∂ n) (x := p.2)))
  have hm := mfderiv_prodMap hval (mdifferentiableAt_id (I := 𝓡∂ n) (x := p.2))
  refine (congrArg (fun A => A v) hd).trans ((mfderiv_slabMap hu _ _).trans ?_)
  rw [hm, mfderiv_id]
  rfl

end Map

/-- **The part of a slab between two heights** is a manifold with corners, oriented as the slab, and
it has signature zero. -/
theorem IsSlab.exists_cornerPiece {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] {φ : Q → OrthonormalFrameB (n + 1) E}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0)}
    {o : Manifold.Orientation (𝓡∂ n) N} {r : ℕ} {u : N → Fin r → ℝ} {a b c d : ℝ}
    (h : IsSlab φ G o u a b) (hac : a < c) (hcd : c < d) (hdb : d < b) :
    ∃ (W : Bordism.CornerPiece) (j : W.carrier → (Fin r → ℝ) × (Fin (n + 1) → ℝ)),
      CompactSpace W.carrier ∧
      ContMDiff W.modelWithCorners 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) ∞ j ∧
      Function.Injective j ∧
      (range fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)) =
        {y | y ∈ GraphInf.support (EuclideanSpace ℝ (Fin (n + 1))) E G ∧
          y.2.1 (Fin.last n) ∈ Icc c d} ∧
      (∀ x, ∃ (e : Basis (Fin (finrank ℝ W.vectorSpace)) ℝ (TangentSpace W.modelWithCorners x))
        (hW : finrank ℝ W.vectorSpace = n + 1), e.orientation = W.orientation.toFun x ∧
        ∃ q : Q, ∀ i, ((Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0),
          extendZeroProd r (n + 1) (mfderiv W.modelWithCorners
            𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) j x (e (Fin.cast hW.symm i)))),
          (⟨(φ q).proj, (φ q).basis i⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) ∈ G) ∧
      ∀ k, 1 + n = 2 * k + 2 * k → Manifold.IsSignature k W.orientation 0 := by
  have : Fact (c < d) := ⟨hcd⟩
  have hlast : ∀ t : ℝ, (Pi.single (Fin.last n) t : Fin (n + 1) → ℝ) (Fin.last n) = t := fun t =>
    Pi.single_eq_same (M := fun _ => ℝ) _ _
  refine ⟨segmentPiece c d o, segmentMap n u, inferInstanceAs (CompactSpace (Icc c d × N)),
    contMDiff_segmentMap h.contMDiff, ?_, ?_, ?_,
    fun k hk => Manifold.isSignature_icc_prod _ o hk⟩
  · rintro ⟨t, x⟩ ⟨t', x'⟩ htx
    exact Prod.ext (Subtype.ext (Pi.single_injective (M := fun _ : Fin (n + 1) => ℝ) _
      (congrArg Prod.snd htx))) (h.injective (congrArg Prod.fst htx))
  · ext y
    constructor
    · rintro ⟨⟨t, x⟩, rfl⟩
      exact ⟨h.support_eq.ge ⟨(t, x), ⟨⟨hac.trans_le t.2.1, t.2.2.trans_lt hdb⟩, mem_univ _⟩, rfl⟩,
        (congrArg (· ∈ Icc c d) (hlast t)).mpr t.2⟩
    · rintro ⟨hy, ht⟩
      obtain ⟨⟨t, x⟩, -, rfl⟩ := h.support_eq.subset hy
      exact ⟨(⟨t, (congrArg (· ∈ Icc c d) (hlast t)).mp ht⟩, x), rfl⟩
  · rintro ⟨t, x⟩
    obtain ⟨w, hw, hwt⟩ := exists_basis_icc c d t
    obtain ⟨e, he, q, hq⟩ := h.exists_frame_cons ⟨hac.trans_le t.2.1, t.2.2.trans_lt hdb⟩ x
    obtain ⟨B, hW, hB, hB0, hBs⟩ := exists_basis_line_prod finrank_euclideanSpace_fin
      finrank_euclideanSpace_fin (L := EuclideanSpace ℝ (Fin 1)) w
      (e : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    refine ⟨B, hW, hB.trans (congrArg₂ Orientation.prod hw he), q, fun i =>
      (congrArg (fun v : (ℕ → ℝ) × (Fin (n + 1) → ℝ) =>
        ((Total.toInf (u x, Pi.single (Fin.last n) (t : ℝ), ExtSimplex.vertex 0), v),
          (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) ∈ G)
            ?_).mp (hq i)⟩
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin n) → (ℕ → ℝ) × (Fin (n + 1) → ℝ) :=
      fun v => extendZeroProd r (n + 1) (mfderiv ((𝓡∂ 1).prod (𝓡∂ n))
        𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (segmentMap n u) ((t, x) : Icc c d × N) v)
    have hD : ∀ v, D v = (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, Fin r → ℝ) u x v.2),
        Pi.single (Fin.last n) (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc c d → ℝ) t v.1)) :=
      fun v => congrArg (extendZeroProd r (n + 1)) (mfderiv_segmentMap h.contMDiff (t, x) v)
    induction i using Fin.cases with
    | zero =>
      refine Eq.trans ?_ ((hD _).symm.trans (congrArg D hB0.symm))
      refine Prod.ext ?_ (congrArg (Pi.single (M := fun _ => ℝ) (Fin.last n)) (hwt _).symm)
      exact ((congrArg (extendZero r) (map_zero _)).trans
        (funext fun i => by simp [extendZero])).symm
    | succ k =>
      refine Eq.trans ?_ ((hD _).symm.trans (congrArg D (hBs k).symm))
      exact Prod.ext rfl ((congrArg (Pi.single (M := fun _ => ℝ) (Fin.last n)) (map_zero _)).trans
        (Pi.single_zero _)).symm

end FurtherNotions
