import Canon.Lemmas.Manifold.InequalityDomain
import Canon.Lemmas.FurtherNotions.FilledBordism.Compact
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabTangent

/-!
# The 4-manifold between two heights of a cell

The part of a bordism with coloured boundary between two heights is a compact oriented 4-manifold
with corners.  Its boundary consists of the coloured boundary and the slices at the two heights.

## Main result

* `FurtherNotions.exists_cornerManifold`: the 4-manifold, and its boundary.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
  {K : Fin 1 → SimplexCategory} {c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {s t : ℝ}

/-- **The part of a cell between two heights is a compact oriented 4-manifold with corners.**  Its
boundary consists of the coloured boundary and the slices at the two heights. -/
theorem exists_cornerManifold
    {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 K))) _⦋0⦌}
    (hp : (@closedCells.toCell 1 3 (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) K).app
      (op ⦋0⦌) c = p)
    (hs : 0 < s) (hs' : s < 1) (ht' : 0 < t) (ht : t < 1) {a b : ℝ} (ha : height p 0 s = a)
    (hb : height p (Fin.last _) t = b) (hab : a < b) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanQuadrant 4) W)
      (_ : IsManifold (modelWithCornersEuclideanQuadrant 4) ∞ W) (_ : CompactSpace W)
      (_ : T2Space W) (_ : SecondCountableTopology W)
      (oW : Manifold.Orientation (modelWithCornersEuclideanQuadrant 4) W) (r : ℕ)
      (j : W → (Fin r → ℝ) × (Fin 4 → ℝ)),
      IsWhole (positiveFrames hφ c s t) ⟨_, _, modelWithCornersEuclideanQuadrant 4, ⟨W, oW⟩⟩ j ∧
      (modelWithCornersEuclideanQuadrant 4).boundary W =
        {w | (extend (j w)).1 0 = 0 ∨ (j w).2 3 = a ∨ (j w).2 3 = b} := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hσI, hσG⟩ := hr 0
  have htr : GraphInf.IsTransverse σ.I σ.graphInf := by
    rw [hσI, hI, hσG]
    exact htr 0
  have hG : p.1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0 := by rw [hG, hσG]
  have haI : a ∈ Icc ((σ.I 3).a 0 (ExtSimplex.vertex 0)) ((σ.I 3).b 0 (ExtSimplex.vertex 0)) := by
    rw [hσI, hI, ← ha]
    exact ⟨le_height hs.le 0, height_le hs'.le 0⟩
  have hbI : b ∈ Icc ((σ.I 3).a (Fin.last _) (ExtSimplex.vertex 0))
      ((σ.I 3).b (Fin.last _) (ExtSimplex.vertex 0)) := by
    rw [hσI, hI, ← hb]
    exact ⟨le_height ht'.le _, height_le ht.le _⟩
  let V := (Fin r → ℝ) × (Fin 4 → ℝ)
  let B : Set V := bordismPoints σ.toPBordSimplex
  let ℓ : Fin 3 → V →L[ℝ] ℝ := ![wallCoord r 4, heightCoord r 3, -heightCoord r 3]
  let τ : Fin 3 → ℝ := ![0, a, -b]
  have hreg : ∀ y ∈ B, (∀ l, τ l ≤ ℓ l y) → InjOn Fin.castSucc {l | ℓ l y = τ l} ∧
      ∀ u : Fin 3 → ℝ, ∃ v ∈ tangentSpace B y, ∀ l, ℓ l y = τ l → ℓ l v = u l := fun y hy _ =>
    ⟨(Fin.castSucc_injective 3).injOn, fun u => by
      obtain ⟨v, hv, h0, h1, h2⟩ :=
        exists_mem_tangentSpace_of_heights htr hab haI hbI hy ![u 0, u 1, -u 2]
      refine ⟨v, hv, Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, fun h => ?_⟩⟩⟩
      exact neg_eq_iff_eq_neg.2 (h2 (neg_inj.1 h))⟩
  have hI : range (modelWithCornersEuclideanQuadrant 4) = {z | ∀ j ∈ univ, 0 ≤ z j} :=
    (range_euclideanQuadrant 4).trans (by simp)
  have hW := fun x => (Manifold.exists_domainChart_of_inequalities hI (fun _ => trivial)
    σ.isSubmanifold_base hreg x).imp fun _ h => h.1
  let W : Set V := {y | y ∈ B ∧ ∀ l, τ l ≤ ℓ l y}
  have hWmem : ∀ y, (∀ l, τ l ≤ ℓ l y) ↔
      0 ≤ extendZero r y.1 0 ∧ a ≤ y.2 3 ∧ y.2 3 ≤ b := fun y => by
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact and_congr (by rw [← firstCoord_apply]; rfl) (and_congr Iff.rfl neg_le_neg_iff)
  let _ := Manifold.DomainChart.chartedSpace hW
  have := Manifold.DomainChart.isManifold hW
  have hval := Manifold.DomainChart.contMDiff_val hW
  obtain ⟨oW, hoW⟩ := σ.exists_orientation_of_forall_mem hφ (J := (Subtype.val : W → V)) hval
    (Manifold.DomainChart.injective_mfderiv_val hW) fun w => w.2.1
  have hframe : ∀ w : W, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
      (TangentSpace (modelWithCornersEuclideanQuadrant 4) w))
      (h : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4), b.orientation = oW.toFun w ∧
      (extend (w : V), fun i => extend (mfderiv (modelWithCornersEuclideanQuadrant 4) 𝓘(ℝ, V)
        (Subtype.val : W → V) w (b (Fin.cast h.symm i)))) ∈ positiveFrames hφ c s t := fun w => by
    obtain ⟨e, q', he, hq'⟩ := hoW w
    have hw := (hWmem w).1 w.2.2
    exact ⟨e, finrank_euclideanSpace_fin, he, (mem_positiveFrames_iff hp).2
      ⟨⟨ha.trans_le hw.2.1, hw.2.2.trans_eq hb.symm⟩, q', fun i => hG.ge ⟨hq' _, hw.1⟩⟩⟩
  have hrange : (range fun w : W => extend (w : V)) = Prod.fst '' positiveFrames hφ c s t := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      obtain ⟨e, _, -, h⟩ := hframe w
      exact ⟨_, h, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨hw3, q', hq'⟩ := (mem_positiveFrames_iff hp).1 hw
      obtain ⟨⟨⟨⟨y, v⟩, hy, hv⟩, h1⟩, hpos⟩ := hG.le (hq' 0)
      have hy1 : extendZero r y.1 = w.1.1 := congrArg (fun z => z.1.1.1) h1
      have hy2 : y.2.1 = w.1.2 := congrArg (fun z => z.1.1.2.1) h1
      refine ⟨⟨(y.1, y.2.1), ?_, (hWmem _).2 ⟨?_, ?_, ?_⟩⟩, Prod.ext hy1 hy2⟩
      · exact (congrArg (fun s => (y.1, y.2.1, s) ∈ σ.M) (ExtSimplex.eq_vertex_zero y.2.2)).mp hy
      · exact hpos.trans_eq (congrFun hy1 0).symm
      · exact ha.symm.trans_le (hw3.1.trans_eq (congrFun hy2 3).symm)
      · exact (congrFun hy2 3).trans_le (hw3.2.trans_eq hb)
  have : CompactSpace W := by
    have hc := isCompact_image_positiveFrames hφ c hs ht
    rw [← hrange, ← image_univ] at hc
    exact isCompact_univ_iff.1 (((LinearMap.isClosedEmbedding_of_injective
      (f := extendZeroProd r 4) (LinearMap.ker_eq_bot.2
        (extendZeroProd_injective r 4))).isEmbedding.comp .subtypeVal).isCompact_iff.2 hc)
  have hWhole : IsWhole (positiveFrames hφ c s t)
      ⟨_, _, modelWithCornersEuclideanQuadrant 4, ⟨W, oW⟩⟩ (Subtype.val : W → V) :=
    ⟨this, hval, Subtype.val_injective, hrange, hframe⟩
  refine ⟨W, _, _, inferInstance, inferInstance, inferInstance, inferInstance, oW, r, Subtype.val,
    hWhole, ?_⟩
  ext w
  have h1 := Manifold.isInteriorPoint_iff_of_inequalities hI (fun _ => trivial)
    σ.isSubmanifold_base hreg (by rw [hI]; simpa using interior_euclideanQuadrant 4 2 0) w
  have hw := (hWmem w).1 w.2.2
  rw [← ModelWithCorners.compl_interior, mem_compl_iff]
  refine (not_congr h1).trans ?_
  rw [not_forall, Fin.exists_fin_succ, Fin.exists_fin_two]
  refine or_congr (not_lt.trans ?_) (or_congr (not_lt.trans hw.2.1.ge_iff_eq') (not_lt.trans ?_))
  · exact (firstCoord_apply _).symm ▸ hw.1.ge_iff_eq'
  · exact neg_le_neg_iff.trans hw.2.2.ge_iff_eq

end FurtherNotions
