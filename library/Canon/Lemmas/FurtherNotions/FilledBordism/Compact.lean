import Canon.Lemmas.Bordism.Higher.ColouredClosedCells
import Canon.Lemmas.FurtherNotions.FilledBordism.Faces

/-!
# The manifolds of closed 3-morphisms are compact

## Main results

* `FurtherNotions.isCompact_image_positiveFrames`: the manifold of an object or an arrow of the bordisms
  between closed 3-morphisms is compact.
-/

open Bundle Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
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
  {K : Fin 1 → SimplexCategory}

include hφ in
/-- The manifold of an object or an arrow is compact. -/
theorem isCompact_image_positiveFrames (c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    {s t : ℝ} (hs : 0 < s) (ht : t < 1) : IsCompact (Prod.fst '' positiveFrames hφ c s t) := by
  obtain ⟨p, hp⟩ : ∃ p, (closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) K).app (op ⦋0⦌) c = p := ⟨_, rfl⟩
  have ha : (p.1.1 3).a 0 (ExtSimplex.vertex 0) < height p 0 s := by
    unfold height
    nlinarith [(p.1.1 3).lt 0 (ExtSimplex.vertex 0)]
  have hb : height p (Fin.last _) t < (p.1.1 3).b (Fin.last _) (ExtSimplex.vertex 0) := by
    unfold height
    nlinarith [(p.1.1 3).lt (Fin.last _) (ExtSimplex.vertex 0)]
  set a := height p 0 s
  set b := height p (Fin.last _) t
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hσI, hσG⟩ := hr 0
  rw [hI] at hσI
  let e : ExtSimplex 0 := ExtSimplex.vertex 0
  let C : Set ((Fin 4 → ℝ) × ExtSimplex 0) := {x | upperCoords 3 x ∈
      (univ.pi fun _ => Icc a b) ×ˢ {e} ∧
    ∀ i < 3, (σ.I i).b 0 x.2 ≤ x.1 i ∧ x.1 i ≤ (σ.I i).a (Fin.last _) x.2}
  have hC : IsCompact C := isCompact_setOf_between σ.I 3
    ((isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_singleton)
  have hCbox : C ⊆ boxFamily σ.I := by
    rintro x ⟨⟨hx3, hxs⟩, hx⟩ i
    by_cases hi : i < 3
    · exact ⟨((σ.I i).lt 0 _).trans_le (hx i hi).1, (hx i hi).2.trans_lt ((σ.I i).lt _ _)⟩
    · obtain rfl : i = 3 := le_antisymm (Fin.le_last i) (not_lt.1 hi)
      have h3 := hx3 ⟨3, le_rfl⟩ (mem_univ _)
      have he : x.2 = e := hxs
      rw [hσI, he]
      exact ⟨ha.trans_le h3.1, h3.2.trans_lt hb⟩
  have hg : Continuous fun x : Total r 4 0 => extend (x.1, x.2.1) :=
    (LinearMap.continuous_of_finiteDimensional (extendZeroProd r 4)).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  convert ((σ.proper C hCbox hC).inter_right Total.isClosed_halfSpace).image hg using 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw3, q', hq'⟩ := (mem_positiveFrames_iff hp).1 hw
    have h0 := hq' 0
    rw [hG, ← hσG] at h0
    obtain ⟨⟨⟨⟨x, v⟩, hx, hv⟩, h1⟩, hpos⟩ := h0
    have hxw : x.toInf = (w.1.1, w.1.2, e) := congrArg (fun y => y.1.1) h1
    have hx1 : extendZero r x.1 = w.1.1 := congrArg (fun y => y.1) hxw
    have hx2 : x.2 = (w.1.2, e) := congrArg (fun y => y.2) hxw
    refine ⟨x, ⟨⟨hx, ⟨fun j _ => ?_, congrArg Prod.snd hx2⟩, fun i hi => ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨j, hj⟩ := j
      obtain rfl : j = 3 := le_antisymm (Fin.le_last j) hj
      exact (congrArg (fun y => y.1 3 ∈ Icc a b) hx2).mpr hw3
    · have hb := p.subset_box 0 (hq' 0) i
      have hn := PBordStrBdryGamma.not_mem_interval_of_closedCells c hp (hq' 0) hi
      rw [hσI, hx2]
      exact ⟨not_lt.1 fun h => hn 0 ⟨hb.1, h⟩, not_lt.1 fun h => hn (Fin.last _) ⟨h, hb.2⟩⟩
    · exact hpos.trans_eq (congrFun hx1 0).symm
    · exact Prod.ext hx1 (congrArg Prod.fst hx2)
  · rintro _ ⟨x, ⟨⟨hx, hxC⟩, hx0⟩, rfl⟩
    obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
    obtain ⟨y, V, T, hT⟩ := σ.exists_linearEquiv_graphInf ⟨z, hz, hzx⟩
    obtain ⟨q', hq'⟩ := hφ.1.surjective y
    obtain rfl : (φ q').proj = y := (hφ.2.2.2.1 q').trans hq'
    refine ⟨(extend (x.1, x.2.1), fun i => (T.symm ((φ q').basis i)).1),
      (mem_positiveFrames_iff hp).2 ⟨?_, q', fun i => ?_⟩, rfl⟩
    · exact hxC.1.1 ⟨3, le_rfl⟩ (mem_univ _)
    · rw [hG, ← hσG]
      have hxs : x.toInf = (extendZero r x.1, x.2.1, e) := Prod.ext rfl (Prod.ext rfl hxC.1.2)
      refine ⟨(congrArg (fun y => ((y, (T.symm ((φ q').basis i)).1),
        (⟨(φ q').proj, (φ q').basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈
          σ.graphInf) hxs).mp ((hT _ _).2
          ⟨(T.symm ((φ q').basis i)).2, ?_⟩), hx0⟩
      exact congrArg (TotalSpace.mk _) (T.apply_symm_apply _).symm

end FurtherNotions
