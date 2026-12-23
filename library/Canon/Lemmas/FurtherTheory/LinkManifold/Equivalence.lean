/-
Equivalences of framed manifolds over the link.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.Direction
import Canon.Lemmas.FurtherTheory.LinkManifold.Edges

/-!
# Equivalences of framed manifolds over the link

A morphism of framed manifolds over the link whose embedding has an inverse is an equivalence,
whatever its homotopy: an inverse runs through the homotopy backwards.  So every framed manifold
over the link of `ℝ^d` is equivalent to one off `ℝ^d` with its direction from `ℝ^d`.

## Main results

* `FurtherTheory.LinkManifold.isInvertibleEdge_of_inverse`: invertible embeddings.
* `FurtherTheory.LinkManifold.exists_isInvertibleEdge_offLinear`: framed manifolds off `ℝ^d`.
-/

open CategoryTheory Simplicial InfinityCat FactorizationHomology FurtherNotions
open scoped NNReal unitInterval

noncomputable section

namespace FurtherTheory.LinkManifold

variable {d n : ℕ} {M N : LinkManifold d n}

/-- The homotopy of a morphism run through backwards, over an inverse of its embedding. -/
def reverse (f : M ⟶ N) (e : Emb1 N.piece M.piece) (h : (Hom.emb f).comp e = Emb1.id _) : N ⟶ M :=
  ⟨(e, (Hom.length f).comp e.map, (Hom.path f).comp
    ⟨fun q => (Hom.length f (e.map q.2) - q.1, e.map q.2), by fun_prop⟩), fun q => by
      refine (congrArg (fun t => Hom.path f (t, e.map q)) (tsub_zero _)).trans
        ((Hom.path_of_le f _ _ le_rfl).trans (congrArg N.toLink ?_))
      exact DFunLike.congr_fun (congrArg Emb1.map h) q, fun t q ht =>
        (congrArg (fun t => Hom.path f (t, e.map q)) (tsub_eq_zero_of_le ht)).trans
          (Hom.path_zero f _)⟩

/-- The beginning of the homotopy of a morphism, run through forwards and backwards. -/
def loop (f : M ⟶ N) (s : I) : M ⟶ M :=
  ⟨(Emb1.id _, .const _ (unitInterval.toNNReal (unitInterval.symm s)) *
      (Hom.length f + Hom.length f), (Hom.path f).comp
    ⟨fun q => (min q.1 (unitInterval.toNNReal (unitInterval.symm s) *
      (Hom.length f q.2 + Hom.length f q.2) - q.1), q.2), by fun_prop⟩), fun p =>
      (congrArg (fun t => Hom.path f (t, p)) (min_eq_left zero_le)).trans (Hom.path_zero f p),
    fun t p ht => (congrArg (fun t => Hom.path f (t, p))
      ((congrArg (min t) (tsub_eq_zero_of_le ht)).trans (min_eq_right zero_le))).trans
        (Hom.path_zero f p)⟩

theorem continuous_loop (f : M ⟶ N) : Continuous (loop f) := by
  refine Continuous.subtype_mk (continuous_const.prodMk (Continuous.prodMk ?_ ?_)) _
  · exact ContinuousMap.continuous_of_continuous_uncurry _ (by fun_prop)
  · exact ContinuousMap.continuous_of_continuous_uncurry _ ((Hom.path f).continuous.comp
      (g := Hom.path f) (f := fun q : I × (ℝ≥0 × M.piece.pts) => (min q.2.1 (unitInterval.toNNReal
        (unitInterval.symm q.1) * (Hom.length f q.2.2 + Hom.length f q.2.2) - q.2.1), q.2.2))
          (by fun_prop))

/-- A morphism followed by its reverse is homotopic to the identity. -/
theorem joined_comp_reverse (f : M ⟶ N) (e : Emb1 N.piece M.piece)
    (h : (Hom.emb f).comp e = Emb1.id _) (h' : e.comp (Hom.emb f) = Emb1.id _) :
    Joined (f ≫ reverse f e h) (𝟙 M) := by
  have he : ∀ p, e.map ((Hom.emb f).map p) = p := DFunLike.congr_fun (congrArg Emb1.map h')
  refine ⟨⟨⟨loop f, continuous_loop f⟩, ?_, ?_⟩⟩
  · refine Hom.ext h'.symm (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
    · change unitInterval.toNNReal (unitInterval.symm 0) * (Hom.length f p + Hom.length f p) =
        Hom.length f p + Hom.length f (e.map ((Hom.emb f).map p))
      rw [he, unitInterval.symm_zero, unitInterval.toNNReal_one, one_mul]
    · change Hom.path f (min t (unitInterval.toNNReal (unitInterval.symm 0) *
        (Hom.length f p + Hom.length f p) - t), p) = Hom.compFun f (reverse f e h) (t, p)
      rw [unitInterval.symm_zero, unitInterval.toNNReal_one, one_mul]
      rcases le_total t (Hom.length f p) with ht | ht
      · rw [min_eq_left (le_tsub_of_add_le_left (add_le_add ht ht))]
        exact (if_pos ht).symm
      · obtain ⟨s, rfl⟩ := exists_add_of_le ht
        rw [Hom.compFun_of_le f _ ht, add_tsub_cancel_left, add_tsub_add_eq_tsub_left,
          min_eq_right (tsub_le_self.trans ht)]
        change _ = Hom.path f (Hom.length f (e.map ((Hom.emb f).map p)) - s, _)
        rw [he]
  · refine Hom.ext rfl (ContinuousMap.ext fun p => ?_) (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
    · change unitInterval.toNNReal (unitInterval.symm 1) * (Hom.length f p + Hom.length f p) = 0
      rw [unitInterval.symm_one, unitInterval.toNNReal_zero, zero_mul]
    · change Hom.path f (min t (unitInterval.toNNReal (unitInterval.symm 1) *
        (Hom.length f p + Hom.length f p) - t), p) = M.toLink p
      rw [unitInterval.symm_one, unitInterval.toNNReal_zero, zero_mul, zero_tsub,
        min_eq_right zero_le, Hom.path_zero]

/-- The reverse of the reverse of a morphism is the morphism. -/
theorem reverse_reverse (f : M ⟶ N) (e : Emb1 N.piece M.piece)
    (h : (Hom.emb f).comp e = Emb1.id _) (h' : e.comp (Hom.emb f) = Emb1.id _) :
    reverse (reverse f e h) (Hom.emb f) h' = f := by
  have he : ∀ p, e.map ((Hom.emb f).map p) = p := DFunLike.congr_fun (congrArg Emb1.map h')
  refine Hom.ext rfl (ContinuousMap.ext fun p => congrArg (Hom.length f) (he p))
    (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  change Hom.path f (Hom.length f (e.map ((Hom.emb f).map p)) -
    (Hom.length f (e.map ((Hom.emb f).map p)) - t), e.map ((Hom.emb f).map p)) = _
  rw [he]
  rcases le_total t (Hom.length f p) with ht | ht
  · rw [tsub_tsub_cancel_of_le ht]
  · rw [tsub_eq_zero_of_le ht, tsub_zero, Hom.path_of_le f _ p le_rfl, Hom.path_of_le f t p ht]

/-- A morphism of families with one member depends continuously on the member. -/
theorem continuous_singleHom : Continuous fun f : M ⟶ N => singleHom f := by
  refine Continuous.subtype_mk (continuous_pi fun _ => ?_) _
  exact continuous_inr.comp (@continuous_sigmaMk (Fin 1) (fun _ => M ⟶ N) _ 0)

/-- The identity of a framed manifold over the link as a morphism of families. -/
theorem singleHom_id (M : LinkManifold d n) : singleHom (𝟙 M) = 𝟙 _ :=
  Subtype.ext (funext fun i => congrArg (fun j => (Sum.inr ⟨j, 𝟙 M⟩ :
    OperadicNerve.Fam.Component (OperadicNerve.Fam.singleObj (points d n) continuous_comp M)
      (OperadicNerve.Fam.singleObj _ _ M) i)) (Subsingleton.elim 0 i))

/-- A morphism whose embedding has an inverse is an equivalence. -/
theorem isInvertibleEdge_of_inverse (f : M ⟶ N) (e : Emb1 N.piece M.piece)
    (h : (Hom.emb f).comp e = Emb1.id _) (h' : e.comp (Hom.emb f) = Emb1.id _) :
    IsInvertibleEdge (SSet.Edge.mk (OperadicNerve.edge (singleHom f))
      (OperadicNerve.δ_one_edge _) (OperadicNerve.δ_zero_edge _)) := by
  refine OperadicNerve.isInvertibleEdge_of_joined _ (singleHom (reverse f e h)) ?_ ?_
  · exact singleHom_id M ▸ (joined_comp_reverse f e h h').map continuous_singleHom
  · have h₁ := joined_comp_reverse (reverse f e h) (Hom.emb f) h' h
    rw [reverse_reverse f e h h'] at h₁
    exact singleHom_id N ▸ h₁.map continuous_singleHom

/-- Every framed manifold over the link of `ℝ^d` is equivalent to one off `ℝ^d` with the direction
from `ℝ^d`. -/
theorem exists_isInvertibleEdge_offLinear (M : LinkManifold d n) :
    ∃ (P : Piece n) (hP : ∀ p, ChainFactorization.SliceExtension.rest d n (P.incl p).2 ≠ 0)
      (ε : SSet.Edge (OperadicNerve.pt (points d n) continuous_comp (offLinear P hP))
        (OperadicNerve.pt _ _ M)), IsInvertibleEdge ε := by
  obtain ⟨M', hM', i, i', h, h', H⟩ := exists_copy_homotopic M
  obtain ⟨f, rfl⟩ := (exists_hom_iff_homotopic (M := offLinear _ hM') i).2 H
  exact ⟨_, hM', _, isInvertibleEdge_of_inverse f i' h' h⟩

end FurtherTheory.LinkManifold
