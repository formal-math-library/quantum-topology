import Canon.Lemmas.FurtherNotions.FilledBordism.ArrowFillings
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.SameClass
import Canon.Lemmas.FurtherNotions.FilledBordism.CornerManifold
import Canon.Lemmas.FurtherNotions.FilledBordism.WholeBordism

/-!
# Filled cobordisms with the same 4-manifold have the same class

A filled cobordism is a bordism between two filled surfaces with a bounding 4-manifold, with a place
of this 4-manifold among the bordisms with coloured boundary.  The place does not matter: the
morphism of a filled cobordism depends only on the 4-manifold, up to diffeomorphisms that fix the
two fillings.

## Main result

* `FurtherNotions.FilledCobordism.eq_of_diffeomorph`: the statement.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
open HigherCat.NUpleSimplicialSpace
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
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {N₀ N₁ : FilledSurface hφ} {f f' : N₀ ⟶ N₁}

/-- **The place of a bounding 4-manifold does not matter**: the morphism of a filled cobordism
depends only on the 4-manifold, up to diffeomorphisms that keep the orientation and fix the points
of the two fillings. -/
theorem FilledCobordism.eq_of_diffeomorph (W : FilledCobordism f) (W' : FilledCobordism f')
    (e : W.bounding.carrier ≃ₘ^∞⟮W.bounding.modelWithCorners, W'.bounding.modelWithCorners⟯
      W'.bounding.carrier)
    (he : W.bounding.orientation.Preserves W'.bounding.orientation e)
    (h₀ : ∀ x y, extend (W.boundingEmbedding x) = extend (N₀.embedding y) →
      extend (W'.boundingEmbedding (e x)) = extend (N₀.embedding y))
    (h₁ : ∀ x y, extend (W.boundingEmbedding x) = extend (N₁.embedding y) →
      extend (W'.boundingEmbedding (e x)) = extend (N₁.embedding y)) : f = f' := by
  obtain ⟨p, hp⟩ : ∃ p, (closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) W.cell = p := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p, (closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))).app (op ⦋0⦌) W'.cell = p := ⟨_, rfl⟩
  obtain ⟨hI, hends⟩ := eq_of_same_ends hp hp' (W'.source.trans W.source.symm)
    (W'.target.trans W.target.symm)
  refine W.homOfEdge_eq.symm.trans (Eq.trans ?_ W'.homOfEdge_eq)
  by_cases hle : (p.1.1 3).b (0 : Fin 2) (ExtSimplex.vertex 0) ≤
    (p.1.1 3).a (1 : Fin 2) (ExtSimplex.vertex 0)
  · refine homOfEdge_eq_of_hom_eq hp hp' (isClosed_of_toCell_eq hp) (isClosed_of_toCell_eq hp')
      (fun hs ht hs' ht' => ?_) _ _ _ _
    have hheight (v : Fin 2) : height (K := (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) p v (1 / 2) ∈
        Ioo ((p.1.1 3).a v (ExtSimplex.vertex 0)) ((p.1.1 3).b v (ExtSimplex.vertex 0)) := by
      have := (p.1.1 3).lt v (ExtSimplex.vertex 0)
      unfold height
      constructor <;> linarith
    obtain ⟨W₀, _, _, _, _, _, _, o, r₀, j₀, h, -⟩ := exists_cornerManifold hφ hp
      (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl
        ((hheight 0).2.trans_le (hle.trans (hheight 1).1.le))
    obtain ⟨d, hd, hdj⟩ := h.exists_diffeomorph W.isWhole
    obtain ⟨r₁, hr₁⟩ := exists_strSimplex p
    obtain ⟨r₂, hr₂⟩ := exists_strSimplex p'
    let R := max (max r₀ W'.dim) (max r₁ r₂)
    obtain ⟨σ, hσI, htr, hG⟩ := hr₁ (R + 1) (by omega)
    obtain ⟨σ', hσI', htr', hG'⟩ := hr₂ (R + 1) (by omega)
    have hj := h.comp_diffeomorph (r' := R + 1) (by omega) (Diffeomorph.refl _ _ _) (.id _)
    have hj' := W'.isWhole.comp_diffeomorph (r' := R + 1) (by omega) (d.trans e) fun x =>
      (he (d x)).comp (hd x) (e.mdifferentiable (by simp) _) (d.mdifferentiable (by simp) x)
    have := h.1
    refine hom_eq_of_same_manifold hφ (isClosed_of_toCell_eq hp) (isClosed_of_toCell_eq hp') hI hends
      hσI (hσI'.trans hI) htr htr' hG hG' hj.2.1 hj.2.2.1 hj.injective_mfderiv hj'.2.1 hj'.2.2.1
      hj'.injective_mfderiv (hheight 0) (hheight 1) hle (hj.range_eq hp hG) ?_ (fun w hw => ?_)
      (hj.hasPositiveFrameAt hp hG) (hj'.hasPositiveFrameAt hp' hG') hs ht hs' ht'
    · refine (hj'.range_eq hp' hG').trans (Set.ext fun y => and_congr_right fun _ => and_congr_right fun _ => ?_)
      unfold height
      rw [hI]
      rfl
    · obtain ⟨b, _, -, hF⟩ := h.2.2.2.2 w
      refine extend_injective ((extend_pad (by omega) _).trans (Eq.trans ?_
        (extend_pad (by omega) (j₀ w)).symm))
      obtain hw | hw := hw
      · obtain ⟨y, hy⟩ := (N₀.isFace_end hp 0 W.source).2.2.1.ge ⟨hw, _, hF, rfl⟩
        exact (h₀ _ y ((hdj w).trans hy.symm)).trans hy
      · obtain ⟨y, hy⟩ := (N₁.isFace_end hp 1 W.target).2.2.1.ge ⟨hw, _, hF, rfl⟩
        exact (h₁ _ y ((hdj w).trans hy.symm)).trans hy
  · have hbox {q : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
          (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌} (hq : q.1.1 = p.1.1)
        {z : GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0} (hz : z ∈ q.1.2 0) :
        ∃ v : Fin 2, z.1.1.2.1 3 ∈ Ioo ((p.1.1 3).a v (ExtSimplex.vertex 0))
          ((p.1.1 3).b v (ExtSimplex.vertex 0)) := by
      have h := q.subset_box 0 hz 3
      rw [hq, Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at h
      obtain h' | h' := lt_or_ge (z.1.1.2.1 3) ((p.1.1 3).b (0 : Fin 2) (ExtSimplex.vertex 0))
      · exact ⟨0, h.1, h'⟩
      · exact ⟨1, (not_le.1 hle).trans_le h', h.2⟩
    have hpp : p' = p := by
      refine Subtype.ext (Prod.ext hI (funext fun β => Set.ext fun z => ?_))
      rw [Subsingleton.elim (α := Fin 1) β 0]
      exact ⟨fun hz => (hbox hI hz).elim fun v hv => (hends v z hv).1 hz,
        fun hz => (hbox rfl hz).elim fun v hv => (hends v z hv).2 hz⟩
    exact homOfEdge_eq_of_toCell_eq (d := W.cell) (d' := W.cell) _ _ _ _ W.source W.target W.source
      W.target rfl (hp'.trans (hpp.trans hp.symm)) rfl

end FurtherNotions
