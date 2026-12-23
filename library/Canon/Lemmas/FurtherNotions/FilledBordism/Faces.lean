import Canon.Lemmas.FurtherNotions.ClosedCells
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabCylinder
import Canon.FurtherNotions.FilledBordism

/-!
# The faces of a slab

## Main results

* `FurtherNotions.IsSlab.isFace_slice`: a slice of a slab is the manifold.
* `FurtherNotions.IsSlab.isFace_cylinderMap`: the coloured boundary between two slices is a cylinder.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  {K : Fin 1 → SimplexCategory}
  {C : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 K))) _⦋0⦌} {r : ℕ} {a b c d s t : ℝ}
  (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
    K).app (op ⦋0⦌) C = p)

/-- The height that divides the interval `i` of a bordism in the ratio `t` to `1 - t`. -/
def height (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 K))) _⦋0⦌) (i : Fin ((loopIndex 3 K 3).len + 1)) (t : ℝ) : ℝ :=
  (1 - t) * (p.1.1 3).a i (ExtSimplex.vertex 0) + t * (p.1.1 3).b i (ExtSimplex.vertex 0)

/-- A height past the start of an interval. -/
theorem le_height (ht : 0 ≤ t) (i : Fin ((loopIndex 3 K 3).len + 1)) :
    (p.1.1 3).a i (ExtSimplex.vertex 0) ≤ height p i t := by
  unfold height
  nlinarith [(p.1.1 3).lt i (ExtSimplex.vertex 0)]

/-- A height before the end of an interval. -/
theorem height_le (ht : t ≤ 1) (i : Fin ((loopIndex 3 K 3).len + 1)) :
    height p i t ≤ (p.1.1 3).b i (ExtSimplex.vertex 0) := by
  unfold height
  nlinarith [(p.1.1 3).lt i (ExtSimplex.vertex 0)]

/-- The middle of an interval. -/
theorem height_half (i : Fin ((loopIndex 3 K 3).len + 1)) : height p i (1 / 2) =
    ((p.1.1 3).a i (ExtSimplex.vertex 0) + (p.1.1 3).b i (ExtSimplex.vertex 0)) / 2 := by
  unfold height
  ring

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

include hC

/-- The positive frames in terms of the cell. -/
theorem mem_positiveFrames_iff {w : Ambient × (Fin 4 → Ambient)} :
    w ∈ positiveFrames hφ C s t ↔ w.1.2 3 ∈ Icc (height p 0 s) (height p (Fin.last _) t) ∧
      ∃ q : P, ∀ i, (((w.1.1, w.1.2, ExtSimplex.vertex 0), w.2 i),
        (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0 := by
  subst hC
  rfl

section Slice

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {o : Manifold.Orientation (𝓡∂ 3) N} {u : N → Fin r → ℝ}

/-- The points of the oriented manifold of a slab are those of the slab between the two heights. -/
theorem IsSlab.fst_image_positiveFrames (h : IsSlab (n := 3) φ (p.1.2 0) o u a b) :
    Prod.fst '' positiveFrames hφ C s t = (fun y : TotalInf 4 0 => (y.1, y.2.1)) ''
      {y | y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 4)) E (p.1.2 0) ∧
        y.2.1 3 ∈ Icc (height p 0 s) (height p (Fin.last _) t)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw, q, hq⟩ := (mem_positiveFrames_iff hC).1 hw
    exact ⟨_, ⟨⟨_, hq 0, rfl⟩, hw⟩, rfl⟩
  · rintro _ ⟨y, ⟨hy, ht⟩, rfl⟩
    obtain ⟨⟨t, x⟩, ⟨hab, -⟩, rfl⟩ := h.support_eq.subset hy
    obtain ⟨e, -, q, hq⟩ := h.exists_frame_cons hab x
    exact ⟨(_, _), (mem_positiveFrames_iff hC).2 ⟨ht, q, hq⟩, rfl⟩

/-- A slice of a slab is the manifold. -/
theorem IsSlab.isFace_slice (h : IsSlab (n := 3) φ (p.1.2 0) o u a b) (hs : height p 0 s = c)
    (ht : height p (Fin.last _) t = c) (hac : a < c) (hcb : c < b) :
    IsFace (positiveFrames hφ C s t) univ (fun v => v.2 3) o fun x => (u x, Pi.single 3 c) := by
  have hlast : (Pi.single 3 c : Fin 4 → ℝ) 3 = c := Pi.single_eq_same (M := fun _ => ℝ) _ _
  have hder : ∀ x w, mfderiv (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ))
      (fun x => (u x, (Pi.single 3 c : Fin 4 → ℝ))) x w =
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin r → ℝ) u x w, (0 : Fin 4 → ℝ)) := fun x w => by
    have h1 := (h.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    have h2 := hasMFDerivAt_const (I := 𝓡∂ 3) (I' := 𝓘(ℝ, Fin 4 → ℝ))
      (Pi.single 3 c : Fin 4 → ℝ) x
    exact congrArg (fun A => A w) (HasMFDerivAt.mfderiv (I := 𝓡∂ 3)
      (I' := 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ))) ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩)
  refine ⟨h.contMDiff.prodMk_space contMDiff_const,
    fun x y hxy => h.injective (congrArg Prod.fst hxy), ?_, fun x => ?_⟩
  · rw [univ_inter, h.fst_image_positiveFrames hC, hs, ht]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨h.support_eq.ge ⟨(c, x), ⟨⟨hac, hcb⟩, mem_univ _⟩, rfl⟩, hlast.ge,
        hlast.le⟩, rfl⟩
    · rintro _ ⟨y, ⟨hy, ht⟩, rfl⟩
      obtain ⟨⟨t, x⟩, -, rfl⟩ := h.support_eq.subset hy
      obtain rfl : t = c := (Pi.single_eq_same (M := fun _ => ℝ) (3 : Fin 4) t).symm.trans
        (le_antisymm ht.2 ht.1)
      exact ⟨x, rfl⟩
  · obtain ⟨e, he, q, hq⟩ := h.exists_frame_cons ⟨hac, hcb⟩ x
    refine ⟨e.reindex (finCongr finrank_euclideanSpace_fin.symm), (0, Pi.single 3 (-1)), he, ?_,
      (mem_positiveFrames_iff hC).2 ⟨⟨hs.trans_le hlast.ge, hlast.trans_le ht.ge⟩, q, fun i => ?_⟩⟩
    · exact (Pi.single_eq_same (M := fun _ => ℝ) (3 : Fin 4) (-1)).trans_lt neg_one_lt_zero
    · refine (congrArg (fun v : Fin 4 → (ℕ → ℝ) × (Fin 4 → ℝ) =>
        ((Total.toInf (u x, Pi.single 3 c, ExtSimplex.vertex 0), v i),
          (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0)
        (congrArg (Fin.cons (α := fun _ => (ℕ → ℝ) × (Fin 4 → ℝ)) (0, Pi.single 3 (-1)))
          (funext fun k => ?_))).mp (hq i)
      refine Eq.trans ?_ (congrArg extend (hder x _)).symm
      exact congrArg (fun w => (extendZero r (mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin r → ℝ) u x w),
        (0 : Fin 4 → ℝ))) (Basis.reindex_apply e (finCongr finrank_euclideanSpace_fin.symm)
          (Fin.cast finrank_euclideanSpace_fin.symm k)).symm

end Slice

/-- The coloured boundary of a filling of `S` times an interval, between two slices, is the cylinder
over `S`. -/
theorem IsSlab.isFace_cylinderMap {M S : ClosedOrientedManifold 2} [IsEmpty M.carrier]
    {W : BordismB M S} {u : W.carrier → Fin r → ℝ}
    (h : IsSlab (n := 3) φ (p.1.2 0) W.orientation u a b) (hs : height p 0 s = c)
    (ht : height p (Fin.last _) t = d) (hac : a < c) (hcd : c < d) (hdb : d < b) :
    IsFace (positiveFrames hφ C s t) {y | y.1 0 = 0} (fun v => v.1 0) (cylinder S).orientation
      (cylinderMap W u c d) := by
  have hrange := h.range_cylinderMap hac hcd hdb
  refine ⟨contMDiff_cylinderMap h.contMDiff, injective_cylinderMap h.injective hcd, ?_,
    fun z => ?_⟩
  · rw [h.fst_image_positiveFrames hC, hs, ht]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have hz := hrange.subset ⟨z, rfl⟩
      exact ⟨hz.2, _, hz.1, rfl⟩
    · rintro _ ⟨h0, y, hy, rfl⟩
      obtain ⟨z, rfl⟩ := hrange.ge ⟨hy, h0⟩
      exact ⟨z, rfl⟩
  · obtain ⟨e, v, he, hv, q, hq⟩ := h.exists_frame_cylinderMap hac hcd hdb z
    have hz := (hrange.subset ⟨z, rfl⟩).1.2
    refine ⟨e.reindex (finCongr finrank_euclideanSpace_fin.symm), (extendZero r v, 0), he, hv,
      (mem_positiveFrames_iff hC).2 ⟨by rwa [hs, ht], q, fun i => ?_⟩⟩
    exact (congrArg (fun w : Fin 4 → Ambient => ((Total.toInf ((cylinderMap W u _ _ z).1,
      (cylinderMap W u _ _ z).2, ExtSimplex.vertex 0), w i),
        (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0)
      (congrArg (Fin.cons (α := fun _ => Ambient) (extendZero r v, 0))
        (funext fun k => congrArg (fun w => extend (mfderiv (𝓡∂ 3)
          𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (cylinderMap W u _ _) z w)) (Basis.reindex_apply e
            (finCongr finrank_euclideanSpace_fin.symm)
              (Fin.cast finrank_euclideanSpace_fin.symm k)).symm))).mp (hq i)

end FurtherNotions
