import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.PositiveFrame
import Canon.Lemmas.FurtherNotions.FilledBordism.Determined
import Canon.Lemmas.FurtherNotions.FilledBordism.FacePad
import Canon.Lemmas.FurtherNotions.FilledBordism.SliceManifold

/-!
# The 4-manifold of a cell in a bordism

A cell of the bordisms with coloured boundary is the half of a bordism in a space of finite
dimension.  The 4-manifold of the cell is a part of this bordism.

## Main results

* `FurtherNotions.IsWhole.comp_diffeomorph`: the 4-manifold of a cell, after a diffeomorphism.
* `FurtherNotions.exists_strSimplex`: the bordism.
* `FurtherNotions.IsWhole.range_eq`, `FurtherNotions.IsWhole.hasPositiveFrameAt`: the 4-manifold of a cell
  in the bordism, and its orientation.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Diffeomorph

variable {F : Set (Ambient × (Fin 4 → Ambient))} {W W' : Bordism.CornerPiece} {r r' : ℕ}
  {j : W'.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)}

/-- A basis carried back by a linear equivalence that keeps the orientation. -/
theorem orientation_map_symm_reindex {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (A : V ≃ₗ[ℝ] V') {n n' : ℕ} (h : n = n') {o : Orientation ℝ V (Fin n)}
    {b : Basis (Fin n') ℝ V'}
    (hb : Orientation.reindex ℝ V' (finCongr h) (Orientation.map _ A o) = b.orientation) :
    ((b.map A.symm).reindex (finCongr h.symm)).orientation = o := by
  subst h
  rw [finCongr_refl, Orientation.reindex_refl, Equiv.refl_apply] at hb
  rw [finCongr_refl, Basis.reindex_refl, Basis.orientation_map, ← hb]
  exact (Orientation.map _ A).symm_apply_apply _

/-- The 4-manifold of an arrow, after a diffeomorphism that keeps the orientation, and in a space
with more free coordinates. -/
theorem IsWhole.comp_diffeomorph (h : IsWhole F W' j) (hr : r ≤ r')
    (e : W.carrier ≃ₘ^∞⟮W.modelWithCorners, W'.modelWithCorners⟯ W'.carrier)
    (he : W.orientation.Preserves W'.orientation e) : IsWhole F W (pad r r' ∘ j ∘ e) := by
  obtain ⟨_, hj, hinj, hrange, hf⟩ := h
  have hpad : Function.Injective (pad r r') := fun x y hxy => by
    have h1 := congrArg extend hxy
    rw [extend_pad hr, extend_pad hr] at h1
    exact extend_injective h1
  refine ⟨e.toHomeomorph.symm.compactSpace, (pad r r').contMDiff.comp (hj.comp e.contMDiff),
    hpad.comp (hinj.comp e.injective), ?_, fun x => ?_⟩
  · rw [← hrange]
    simp only [Function.comp_apply, extend_pad hr]
    exact e.surjective.range_comp fun y => extend (j y)
  · obtain ⟨b, hd, hb, hF⟩ := hf (e x)
    obtain ⟨A, hA, hAo⟩ := he x
    refine ⟨(b.map A.symm).reindex (finCongr A.finrank_eq.symm), A.finrank_eq.trans hd,
      orientation_map_symm_reindex A A.finrank_eq (hAo.trans hb.symm), ?_⟩
    refine (congrArg₂ (fun (y : Ambient) (w : Fin 4 → Ambient) => (y, w) ∈ F) (extend_pad hr _)
      (funext fun i => ?_)).mpr hF
    refine Eq.trans (congrArg extend ?_) (extend_pad hr _)
    have h1 := mfderiv_comp_apply x (pad r r').differentiableAt.mdifferentiableAt
      ((hj.comp e.contMDiff).mdifferentiableAt (x := x) (by simp))
    have h2 := mfderiv_comp_apply x (hj.mdifferentiableAt (x := e x) (by simp))
      (e.contMDiff.mdifferentiableAt (x := x) (by simp))
    refine (h1 _).trans (Eq.trans ?_ (congrArg (pad r r') (h2 (A.symm (b (Fin.cast hd.symm i))))
      |>.trans (congrArg _ ?_)))
    · rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, Basis.reindex_apply, Basis.map_apply]
      rfl
    · rw [← hA, A.apply_symm_apply]

/-- More free coordinates do not change the 4-manifold of an arrow. -/
theorem IsWhole.comp_pad (h : IsWhole F W' j) (hr : r ≤ r') : IsWhole F W' (pad r r' ∘ j) :=
  h.comp_diffeomorph hr (.refl W'.modelWithCorners W'.carrier ∞)
    W'.orientation.preserves_diffeomorph_refl

end Diffeomorph

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

/-- A bordism with coloured boundary is the half of a bordism in a space with any large number of
free coordinates. -/
theorem exists_strSimplex {K : Fin 4 → SimplexCategory}
    (p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    ∃ r, ∀ R ≥ r, ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin 4)) E R 4 4 (fun i => (K i).len) 0,
      σ.I = p.1.1 ∧ GraphInf.IsTransverse σ.I σ.graphInf ∧
        p.1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0 := by
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ₀, hσI₀, hσG₀⟩ := hr 0
  refine ⟨r, fun R hR => ?_⟩
  obtain ⟨σ, hσI, hσG⟩ := σ₀.exists_graphInf_eq hR
  replace hσI : σ.I = p.1.1 := hσI.trans (hσI₀.trans hI)
  replace hσG : σ.graphInf = q.1.2 0 := hσG.trans hσG₀
  exact ⟨σ, hσI, by rw [hσI, hσG]; exact htr 0, (hG 0).trans (by rw [hσG])⟩

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {K : Fin 1 → SimplexCategory} {c : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 K))) _⦋0⦌} {s t : ℝ} {r : ℕ}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin 4)) E r 4 4 (fun i => (loopIndex 3 K i).len) 0}

/-- The points of the 4-manifold of a cell between two heights, in the bordism whose half is the
cell. -/
theorem IsWhole.range_eq {W : Bordism.CornerPiece} {j : W.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)}
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      K).app (op ⦋0⦌) c = p) (h : IsWhole (positiveFrames hφ c s t) W j)
    (hσ : p.1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0) :
    range j = {y | y ∈ bordismPoints σ.toPBordSimplex ∧ 0 ≤ wallCoord r 4 y ∧
      heightCoord r 3 y ∈ Icc (height p 0 s) (height p (Fin.last _) t)} := by
  have hr := h.2.2.2.1
  have hpt {y : (Fin r → ℝ) × (Fin 4 → ℝ)} {x : HigherBord.Total r 4 0}
      (h : x.toInf = ((extend y).1, (extend y).2, ExtSimplex.vertex 0)) :
      x = (y.1, y.2, ExtSimplex.vertex 0) := Total.toInf_injective h
  refine Set.ext fun y => ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨w, hw, hwx⟩ := hr.subset ⟨x, rfl⟩
    obtain ⟨h3, q, hq⟩ := (mem_positiveFrames_iff hp).1 hw
    rw [hwx] at h3 hq
    obtain ⟨⟨⟨⟨y, v⟩, hy, hv⟩, h1⟩, hpos⟩ := hσ.subset (hq 0)
    obtain rfl := hpt (congrArg (fun z => z.1.1) h1)
    exact ⟨hy, hpos.trans_eq (firstCoord_apply (j x).1).symm, h3⟩
  · rintro ⟨hy, hy0, hy3⟩
    obtain ⟨y₀, V, T, hT⟩ := σ.exists_linearEquiv_graphInf
      ⟨_, ⟨⟨((y.1, y.2, ExtSimplex.vertex 0), 0), hy, Submodule.zero_mem _⟩, rfl⟩, rfl⟩
    obtain ⟨q, hq⟩ := hφ.1.surjective y₀
    obtain rfl : (φ q).proj = y₀ := (hφ.2.2.2.1 q).trans hq
    obtain ⟨x, hx⟩ := hr.ge (show extend y ∈ _ from
      ⟨(extend y, fun i => (T.symm ((φ q).basis i)).1), (mem_positiveFrames_iff hp).2
        ⟨hy3, q, fun i => hσ.ge ⟨(hT _ _).2 ⟨(T.symm ((φ q).basis i)).2,
          congrArg (TotalSpace.mk _) (T.apply_symm_apply _).symm⟩,
            hy0.trans_eq (firstCoord_apply y.1)⟩⟩, rfl⟩)
    exact ⟨x, extend_injective hx⟩

/-- The 4-manifold of a cell is oriented by the frames of the bordism whose half is the cell. -/
theorem IsWhole.hasPositiveFrameAt {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} {W : Manifold.OrientedManifold.{0} I}
    {j : W.carrier → (Fin r → ℝ) × (Fin 4 → ℝ)}
    (hp : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      K).app (op ⦋0⦌) c = p) (h : IsWhole (positiveFrames hφ c s t) ⟨_, _, I, W⟩ j)
    (hσ : p.1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0) (w : W.carrier) :
    HasPositiveFrameAt φ σ.graphInf W.orientation j w := by
  obtain ⟨b, hd, hb, hF⟩ := h.2.2.2.2 w
  obtain ⟨-, q, hq⟩ := (mem_positiveFrames_iff hp).1 hF
  exact ⟨b, q, hb, fun i => (hσ.subset (hq (Fin.cast finrank_euclideanSpace_fin i))).1⟩

end FurtherNotions
