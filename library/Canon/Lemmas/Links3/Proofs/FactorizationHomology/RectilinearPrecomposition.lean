import Canon.Lemmas.Links3.Proofs.FactorizationHomology.FramedDiscComposition
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.RectilinearFamily
import Canon.Published3.FactorizationHomology.RectilinearDiscs

/-!
# Framed embeddings of discs after rectilinear embeddings

The proofs compose a family of framed embeddings of discs with an active family of rectilinear
embeddings of discs in discs.  At every point of the simplex this is the official composition of
framed embeddings, where rectilinear embeddings are framed embeddings by the official functor.

## Main results

* `Published3.Links.RectilinearPrecomposition.embedding_precomp`: the compositions agree.
-/

noncomputable section

namespace Published3.Links.RectilinearPrecomposition

open CategoryTheory FactorizationHomology
open Canon (FramedEmbeddingFamily FramedSubmanifold SegalGamma TopologicalSimplex)
open FramedDiscComposition (embedding exists_embedding_eq exists_eq_ofLp)

variable {n r l : ℕ} {X Y : SegalGamma}

/-- What the official functor does with a disc of an active family of rectilinear embeddings. -/
theorem rectilinearToFramed_apply (f : Canon.RectilinearFamily n X Y l) (hf : f.IsActive)
    (s : TopologicalSimplex l) (i : Fin X.card) :
    ((rectilinearToFramed.{0} n).map (RectilinearFamily.rectilinearEquiv f s)).1 i =
      Sum.inr ⟨f.target hf i, framedRectilinear (X := PUnit.unit) (Y := PUnit.unit)
        (RectilinearFamily.disc f i s)⟩ := by
  have h : (RectilinearFamily.rectilinearEquiv f s).1 i =
      Sum.inr ⟨f.target hf i, RectilinearFamily.disc f i s⟩ := by
    change (f.map.toFun i).elim _ _ = _
    rw [f.map_eq_target hf]
    rfl
  exact congrArg framedSlot.{0} h

/-- The official framed embeddings of discs in discs that an active family of rectilinear embeddings
gives at a point of the simplex. -/
def rectilinear (f : Canon.RectilinearFamily n X Y l) (hf : f.IsActive)
    (s : TopologicalSimplex l) : FramedEmbeddings.{0} (discFamily n X.card) (discFamily n Y.card) :=
  ⟨(rectilinearToFramed n).map (RectilinearFamily.rectilinearEquiv f s), fun i h =>
    Option.some_ne_none (f.target hf i) (.trans (.symm
      (congrArg (Sum.elim _ _) (rectilinearToFramed_apply f hf s i))) h)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- **Framed embeddings after rectilinear ones.**  At every point of the simplex the composite of a
family of framed embeddings with an active family of rectilinear embeddings is the official one. -/
theorem embedding_precomp (j : FramedEmbeddingFamily M Y.card l)
    (f : Canon.RectilinearFamily n X Y l) (hf : f.IsActive) (s : TopologicalSimplex l) :
    embedding L hL (j.precomp f hf) s =
      FramedEmbeddings.comp _ _ _ (rectilinear f hf s, embedding L hL j s) := by
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  have hd : ∀ (p : (openDisc n).support) (x : Canon.Disc n), p.1.2 = x.1.ofLp →
      ((framedRectilinear (X := PUnit.unit) (Y := PUnit.unit)
        (RectilinearFamily.disc f i s)).map p).1.2 = (f.embed hf i x s).1.ofLp := fun p x hx =>
    (congrArg (fun y => f.radius i s • y + (f.centre i s).ofLp) hx).trans (add_comm _ _)
  obtain ⟨e, he, h⟩ := exists_embedding_eq L hL (j.precomp f hf) s i
  obtain ⟨e₂, he₂, h₂⟩ := exists_embedding_eq L hL j s (f.target hf i)
  refine he.trans (Eq.trans ?_ (((congrArg _ (rectilinearToFramed_apply f hf s i)).trans
    (FrFam.Slot.comp_inr_inr (embedding L hL j s).1.1 _ _ he₂)).symm))
  refine congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 1)) (Emb1.ext (ContinuousMap.ext fun p => ?_)
    (ContinuousMap.ext fun ⟨p, t⟩ => Units.ext (ContinuousLinearMap.ext fun v => ?_)))) <;>
    obtain ⟨x, hx⟩ := exists_eq_ofLp p
  · exact Subtype.ext ((h p x hx).1.trans (h₂ _ _ (hd p x hx)).1.symm)
  · refine ((h p x hx).2 t v).trans ((Matrix.smul_mulVec _ _ v).trans ?_)
    refine (congrArg (_ • ·) ((h₂ _ _ (hd p x hx)).2 t v).symm).trans ?_
    exact (map_smul _ _ _).symm

end Published3.Links.RectilinearPrecomposition

end
