import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.FurtherNotions.FilledBordism.ClosedSlab
import Canon.Lemmas.FurtherNotions.FilledBordism.FacePad
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabPair
import Canon.Lemmas.FurtherNotions.FilledBordism.Union
import Canon.Published3.Bordism.NullBordismSum

/-!
# Disjoint unions of filled surfaces

Two filled surfaces side by side in the category of filled cobordisms have the disjoint union of the
two fillings as their tensor product, and every two fillings have places side by side.

## Main results

* `FurtherNotions.exists_filledSurface_fold`: the tensor product of two filled surfaces is the disjoint
  union of the surfaces with the disjoint union of the fillings.
* `FurtherNotions.exists_filledSurface_pair`: every two fillings have a tensor product.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Face

variable {F F' : Set (Ambient × (Fin 4 → Ambient))} {A : Set Ambient} {f : Ambient → ℝ}
  {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  [TopologicalSpace N'] [ChartedSpace (EuclideanHalfSpace 3) N'] [IsManifold (𝓡∂ 3) ∞ N']
  {o : Manifold.Orientation (𝓡∂ 3) N} {o' : Manifold.Orientation (𝓡∂ 3) N'} {r r' : ℕ}
  {j : N → (Fin r → ℝ) × (Fin 4 → ℝ)} {j' : N' → (Fin r → ℝ) × (Fin 4 → ℝ)}

/-- The disjoint union of two faces is a face. -/
theorem IsFace.sum (h : IsFace F A f o j) (h' : IsFace F' A f o' j')
    (hd : Disjoint (Prod.fst '' F) (Prod.fst '' F')) :
    IsFace (F ∪ F') A f (o.sum o') (Sum.elim j j') := by
  obtain ⟨hj, hinj, hr, hf⟩ := h
  obtain ⟨hj', hinj', hr', hf'⟩ := h'
  have hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞ (Sum.elim j j') := hj.sumElim hj'
  refine ⟨hs, hinj.sumElim hinj' fun x y hxy => ?_, ?_, ?_⟩
  · exact Set.disjoint_left.1 hd (hr.subset ⟨x, rfl⟩).2
      ((congrArg (fun v => extend v ∈ Prod.fst '' F') hxy).mpr (hr'.subset ⟨y, rfl⟩).2)
  · rw [image_union, inter_union_distrib_left, ← hr, ← hr']
    ext y
    simp
  · rintro (x | x)
    · obtain ⟨b, ν, hb, hν, hF⟩ := hf x
      have e := mfderiv_comp (I' := 𝓡∂ 3) x (hs.mdifferentiableAt (x := Sum.inl x) (by simp))
        ((ContMDiff.inl (n := ∞)).mdifferentiableAt (by simp))
      rw [mfderiv_sumInl (p := Sum.inl x)] at e
      refine ⟨b, ν, hb, hν, .inl ?_⟩
      exact (congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin r → ℝ) × (Fin 4 → ℝ) =>
        (extend (j x), Fin.cons (α := fun _ => Ambient) ν fun i => extend
          (D (b (Fin.cast finrank_euclideanSpace_fin.symm i)))) ∈ F) e).mp hF
    · obtain ⟨b, ν, hb, hν, hF⟩ := hf' x
      have e := mfderiv_comp (I' := 𝓡∂ 3) x (hs.mdifferentiableAt (x := Sum.inr x) (by simp))
        ((ContMDiff.inr (n := ∞)).mdifferentiableAt (by simp))
      rw [mfderiv_sumInr] at e
      refine ⟨b, ν, hb, hν, .inr ?_⟩
      exact (congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin r → ℝ) × (Fin 4 → ℝ) =>
        (extend (j' x), Fin.cons (α := fun _ => Ambient) ν fun i => extend
          (D (b (Fin.cast finrank_euclideanSpace_fin.symm i)))) ∈ F') e).mp hF

end Face

/-- A cell over `⟨a⟩` with the same faces as a cell of the unit part is the cell under a closed
one. -/
theorem exists_gammaCell_eq {n i : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + i)}
    {a : SegalGamma} {K : Fin n → SimplexCategory} {p : ((A.obj a).obj (op (loopIndex i K))) _⦋0⦌}
    {e : ((A.obj (0 : ℕ)).obj (op (loopIndex i K))) _⦋0⦌}
    (h : HaveSameFaces i (A.obj a) K p
      (((A.map (SegalGamma.unitHom a)).app (op (loopIndex i K))).app (op ⦋0⦌) e)) :
    ∃ T, gammaCell A (K := K) T = p :=
  ⟨_, relLooping.toCell_ofParallel i _ K p e h⟩

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E] {m : ℕ}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (m : ℕ)).obj
    (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}

/-- A tuple of bordisms whose faces in the first three directions have no points has there the
faces of the empty tuple. -/
theorem haveSameFaces_empty
    (hp : ∀ (L : Fin 4 → SimplexCategory) (ψ : L ⟶ loopIndex 3 (zeroIndex 1)) (i : Fin 4),
      (i : ℕ) < 3 → (∀ a b, (ψ i).toOrderHom a = (ψ i).toOrderHom b) → ∀ β,
        ((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (m : ℕ)).map ψ.op).app
          (op ⦋0⦌) p).1.2 β = ∅) :
    HaveSameFaces 3 (n := 1) ((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (m : ℕ))
      (zeroIndex 1) p
      ((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).map (SegalGamma.unitHom (m : ℕ))).app
        (op (loopIndex 3 (zeroIndex 1)))).app (op ⦋0⦌)
          (StableStrTuple.empty (EuclideanSpace ℝ (Fin 4)) E 4 0 p.1.1).toBdry) :=
  fun L ψ i hi hψ => Subtype.ext (Prod.ext rfl (funext fun β => (hp L ψ i hi hψ β).trans
    (eq_empty_of_forall_notMem fun _ hz => (mem_iUnion.1 hz.1).choose.elim0).symm))

variable {P : Type} [TopologicalSpace P] [MulAction (Matrix.rotationGroup 4) P]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

/-- An entry of a tuple of slabs is the slice of the corresponding part. -/
theorem IsSlab.isFace_segalMorphism {T : ((filledBord E).obj (m : ℕ)).Obj} {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    {o : Manifold.Orientation (𝓡∂ 3) N} {r : ℕ} {u : N → Fin r → ℝ} {a b c : ℝ} {β : Fin m}
    (h : IsSlab (n := 3) φ (p.1.2 β) o u a b)
    (hT : gammaCell (n := 1) (i := 3) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) T = p)
    (hc : ((p.1.1 3).a 0 (ExtSimplex.vertex 0) + (p.1.1 3).b 0 (ExtSimplex.vertex 0)) / 2 = c)
    (hac : a < c) (hcb : c < b) :
    IsFace (positiveFrames hφ (objMap ((filledBord E).map (SegalGamma.segalMorphism m β)) T) (1 / 2)
      (1 / 2)) univ (fun v => v.2 3) o fun x => (u x, Pi.single 3 c) := by
  let q := (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).map
    (SegalGamma.segalMorphism m β)).app (op (loopIndex 3 (zeroIndex 1)))).app (op ⦋0⦌) p
  have hq : q.1.2 0 = p.1.2 β := by
    refine Subset.antisymm (iUnion₂_subset fun β' hβ' => ?_) fun z hz =>
      mem_iUnion₂.2 ⟨β, segalMorphism_succ_eq_one.2 rfl, hz⟩
    obtain rfl := segalMorphism_succ_eq_one.1 hβ'
    rfl
  exact (hq ▸ h : IsSlab (n := 3) φ (q.1.2 0) o u a b).isFace_slice
    ((gammaCell_map (n := 1) (i := 3) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) T
      (SegalGamma.segalMorphism m β)).trans (congrArg _ hT)) ((height_half 0).trans hc)
        ((height_half 0).trans hc) hac hcb

/-- **The tensor product of two filled surfaces is their disjoint union**: if the parts of an object
over `⟨2⟩` are filled surfaces, then its fold is the filled surface with the disjoint union of the
two fillings. -/
theorem exists_filledSurface_fold {N N' : FilledSurface hφ} {T : ((filledBord E).obj (2 : ℕ)).Obj}
    (h : objMap ((filledBord E).map (SegalGamma.segalMorphism 2 0)) T = N.cell)
    (h' : objMap ((filledBord E).map (SegalGamma.segalMorphism 2 1)) T = N'.cell) :
    ∃ U : FilledSurface hφ, objMap ((filledBord E).map (SegalGamma.ofFun ![1, 1])) T = U.cell ∧
      (⟨U.surface, U.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) =
        ⟨N.surface.sum N'.surface, Published3.nullBordismSum N.filling N'.filling⟩ := by
  let f := SegalGamma.ofFun (m := 2) (m' := 1) ![1, 1]
  have hfold : ∀ i : Fin 2, f.hom.toFun i.succ = (1 : Fin 2) := by decide
  have hF : positiveFrames hφ (objMap ((filledBord E).map f) T) (1 / 2) (1 / 2) =
      positiveFrames hφ N.cell (1 / 2) (1 / 2) ∪ positiveFrames hφ N'.cell (1 / 2) (1 / 2) := by
    refine (positiveFrames_map hφ T _).trans (Set.ext fun w => mem_iUnion₂.trans
      ((exists_congr fun i => exists_prop_of_true (hfold i)).trans ?_))
    rw [Fin.exists_fin_two, ← h, ← h']
    rfl
  have hd : Disjoint (Prod.fst '' positiveFrames hφ N.cell (1 / 2) (1 / 2))
      (Prod.fst '' positiveFrames hφ N'.cell (1 / 2) (1 / 2)) :=
    h ▸ h' ▸ disjoint_positiveFrames hφ T Fin.zero_ne_one
  exact ⟨{
    surface := N.surface.sum N'.surface
    filling := Published3.nullBordismSum N.filling N'.filling
    cell := objMap ((filledBord E).map f) T
    dim := max N.dim N'.dim
    embedding := Sum.elim (pad N.dim _ ∘ N.embedding) (pad N'.dim _ ∘ N'.embedding)
    isFace := by
      rw [hF]
      exact (N.isFace.pad (le_max_left _ _)).sum (N'.isFace.pad (le_max_right _ _)) hd }, rfl, rfl⟩

variable (hφ) in
/-- **Every two fillings have places side by side**, so that they have a tensor product. -/
theorem exists_filledSurface_pair {S S' : ClosedOrientedManifold 2}
    (H : BordismB (ClosedOrientedManifold.empty 2) S)
    (H' : BordismB (ClosedOrientedManifold.empty 2) S') :
    ∃ (N N' : FilledSurface hφ) (T : ((filledBord E).obj (2 : ℕ)).Obj),
      (⟨N.surface, N.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S, H⟩ ∧
      (⟨N'.surface, N'.filling⟩ : Σ S, BordismB (ClosedOrientedManifold.empty 2) S) = ⟨S', H'⟩ ∧
      objMap ((filledBord E).map (SegalGamma.segalMorphism 2 0)) T = N.cell ∧
      objMap ((filledBord E).map (SegalGamma.segalMorphism 2 1)) T = N'.cell := by
  have hcut := fun (i : Fin 3) t =>
    slabIntervals_not_le (k := fun i => (loopIndex 3 (zeroIndex 1) i).len) i t (ExtSimplex.vertex 0)
  obtain ⟨p, r, u, u', hp, h, h'⟩ := exists_isSlab_pair (n := 3) (K := loopIndex 3 (zeroIndex 1)) hφ
    H.orientation H'.orientation (slabIntervals fun i => (loopIndex 3 (zeroIndex 1) i).len)
    (fun i => slabIntervals_lt_zero i (by fin_cases i <;> exact one_ne_zero) _) hcut
    (fun s => (slabIntervals_last_ends s).1) fun s => (slabIntervals_last_ends s).2
  have hfaces := haveSameFaces_empty (p := p) fun L ψ i hi hψ => Fin.forall_fin_two.2
    ⟨h.face_eq_empty (fun i t => hp ▸ hcut i t) (fun i => (ψ i).toOrderHom) hi hψ,
      h'.face_eq_empty (fun i t => hp ▸ hcut i t) (fun i => (ψ i).toOrderHom) hi hψ⟩
  obtain ⟨T, hT⟩ := exists_gammaCell_eq (n := 1) hfaces
  have h1 := slabIntervals_last_ends (k := fun i => (loopIndex 3 (zeroIndex 1) i).len)
    (ExtSimplex.vertex 0)
  have hc : ((p.1.1 3).a 0 (ExtSimplex.vertex 0) + (p.1.1 3).b 0 (ExtSimplex.vertex 0)) / 2 =
      (1 / 2 : ℝ) :=
    hp ▸ (congrArg₂ (fun a b : ℝ => (a + b) / 2) h1.1 h1.2).trans (by norm_num)
  exact ⟨{
    surface := S
    filling := H
    cell := objMap ((filledBord E).map (SegalGamma.segalMorphism 2 0)) T
    dim := r
    embedding := fun x => (u x, Pi.single 3 (1 / 2))
    isFace := h.isFace_segalMorphism hT hc (by norm_num) (by norm_num) }, {
    surface := S'
    filling := H'
    cell := objMap ((filledBord E).map (SegalGamma.segalMorphism 2 1)) T
    dim := r
    embedding := fun x => (u' x, Pi.single 3 (1 / 2))
    isFace := h'.isFace_segalMorphism hT hc (by norm_num) (by norm_num) }, T, rfl, rfl, rfl, rfl⟩

end FurtherNotions
