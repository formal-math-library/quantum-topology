import Canon.Lemmas.Links3.Proofs.FactorizationHomology.FramedDiscFamilies
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.FramedDiscSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscsInDiscs

/-!
# Images and composition of framed embeddings of discs

The families of framed embeddings of discs of the proofs are weakly equivalent to the official space
of framed embeddings (`Published3.Links.FramedDiscSpace`).  Under this map the families with all
discs in a subset are those with official images in it, and discs inside the discs of a framed
embedding are official composites.

## Main results

* `Published3.Links.FramedDiscComposition.landing_eq_preimage`: discs in a subset.
* `Published3.Links.FramedDiscComposition.embedding_compose`: discs inside discs.
-/

noncomputable section

namespace Published3.Links.FramedDiscComposition

open CategoryTheory Canon Opposite
open FactorizationHomology (FrFam Emb1 GLn ballHomeomorph matrixUnit_apply toInf)
open FramedEmbeddingFamily (compose composeTarget innerPoint base map_eq_composeTarget)

variable {n r c k l : ℕ}

theorem exists_eq_ofLp (p : (openDisc n).support) : ∃ x : Disc n, p.1.2 = x.1.ofLp := by
  obtain ⟨_, _, -, h⟩ := p.2
  exact ⟨⟨_, mem_ball_zero_iff.2 h⟩, rfl⟩

theorem exists_ofLp_eq (x : Disc n) : ∃ p : (openDisc n).support, p.1.2 = x.1.ofLp := by
  rw [← FramedDiscSpace.ball_eq_openDisc]
  exact ⟨ballHomeomorph n x, rfl⟩

section Discs

variable (d : BallDiscs.Family n (SegalGamma.mk k) (SegalGamma.mk c) l)
  (hd : ∀ i, d.map.toFun i ≠ none) (s : TopologicalSimplex l)

theorem exists_discsInDiscs : ∃ g : FramedEmbeddings.{0} (discFamily n k) (discFamily n c),
    ∀ i, ∃ e, g.1.1 i = Sum.inr ⟨composeTarget d hd i, e⟩ ∧
      ∀ (p : (openDisc n).support) (x : Disc n), p.1.2 = x.1.ofLp →
        (e.map p).1.2 = (innerPoint d hd i x s).1.ofLp ∧
          ∀ t v, (e.path (p, t)).1 v =
            ((d.disc i (hd i)).homotopy ((((0 : Fin 1), x), s), t)).mulVec v := by
  unfold discFamily
  rw [← FramedDiscSpace.ball_eq_openDisc]
  refine ⟨FramedDiscFamilies.continuousHomOver (P := fun m => ∀ i, m.toFun i ≠ none)
    ⟨d.toContinuous, hd⟩ s, fun i => ⟨_, (congrArg _ (d.toContinuous.homAt_eq_inr (ballCoord n)
      ballCoord_injective i s _ (map_eq_composeTarget d hd i))).trans
        (FrFam.Slot.comp_inr_inr (tupleBallsHom n (SegalGamma.mk c)).1 _ _ rfl), fun p x h => ?_⟩⟩
  obtain rfl : (ballHomeomorph n).symm p = x := Subtype.ext (by
    rw [FactorizationHomology.ballHomeomorph_symm_coe, h]
    rfl)
  refine ⟨congrArg Prod.snd (toInf_ballCoord _), fun t v => ?_⟩
  exact (congrArg (fun u : GLn n => (u : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v) (one_mul _)).trans
    (matrixUnit_apply _ (FramedDisc.det_ne_zero _ _) v)

/-- The official framed embeddings of discs in discs of a family, at a point of the simplex. -/
def discsInDiscs : FramedEmbeddings.{0} (discFamily n k) (discFamily n c) :=
  (exists_discsInDiscs d hd s).choose

end Discs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (M : FramedSubmanifold n E) (L : E →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ)) (hL : Function.Injective L)

/-- The families of framed embeddings of discs as simplices of the official space: the weak
equivalence of `FramedDiscSpace.exists_isWeakEquivalence`. -/
def toFramedDiscSpace (k : ℕ) :
    FramedEmbeddingFamily.space M k ⟶ framedDiscSpace (M.toFramedManifold L hL) k :=
  (FramedDiscSpace.exists_isWeakEquivalence k M L hL).choose

variable {M}

/-- The official framed embeddings of the discs of a family, at a point of the simplex. -/
def embedding (j : FramedEmbeddingFamily M k l) (s : TopologicalSimplex l) :
    FramedEmbeddings.{0} (discFamily n k) (FrFam.single (Sum.inr (M.toFramedManifold L hL))) :=
  TopCat.toSSetObjEquiv _ _ ((toFramedDiscSpace M L hL k).app (op (.mk l)) j) s

theorem exists_embedding_eq (j : FramedEmbeddingFamily M k l) (s : TopologicalSimplex l)
    (i : Fin k) : ∃ e, (embedding L hL j s).1.1 i = Sum.inr ⟨0, e⟩ ∧
      ∀ (p : (openDisc n).support) (x : Disc n), p.1.2 = x.1.ofLp →
        (e.map p).1 = toInf r n (L (j.toFun i x s)) ∧
          ∀ t v, (e.path (p, t)).1 v = (j.homotopy (((i, x), s), t)).mulVec v :=
  (FramedDiscSpace.exists_isWeakEquivalence k M L hL).choose_spec.2.2 l j s i

/-- **Discs in a subset.**  The families with all discs in a subset are those whose official
embeddings have their images in that subset. -/
theorem landing_eq_preimage (V : Set M.carrier) :
    FramedEmbeddingFamily.landing M k V = (framedDiscsIn (M.toFramedManifold L hL) k
      (M.carrierHomeomorph L hL '' V)).preimage (toFramedDiscSpace M L hL k) := by
  refine Subfunctor.ext (funext fun K => Set.ext fun j => ?_)
  refine ⟨fun hj s i a e he p => ?_, fun hj i x s => ?_⟩ <;>
    obtain ⟨e', he', h⟩ := exists_embedding_eq L hL j s i
  · obtain ⟨x, hx⟩ := exists_eq_ofLp p
    obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : e = e' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (he.symm.trans he'))).2
    exact ⟨j.toFun i x s, hj i x s, Subtype.ext (h p x hx).1.symm⟩
  · obtain ⟨p, hp⟩ := exists_ofLp_eq x
    obtain ⟨y, hy, he⟩ := hj s i 0 e' he' p
    obtain rfl : y = j.toFun i x s :=
      (M.carrierHomeomorph L hL).injective (he.trans (Subtype.ext (h p x hp).1))
    exact hy

/-- **Discs inside discs.**  At every point of the simplex the discs inside the discs of a framed
embedding are the official composite of the framed embeddings. -/
theorem embedding_compose (j : FramedEmbeddingFamily M c 0)
    (d : BallDiscs.Family n (SegalGamma.mk k) (SegalGamma.mk c) l)
    (hd : ∀ i, d.map.toFun i ≠ none) (s : TopologicalSimplex l) :
    embedding L hL (compose j d hd) s =
      FramedEmbeddings.comp _ _ _ (discsInDiscs d hd s, embedding L hL j base) := by
  refine Subtype.ext (Subtype.ext (funext fun i => ?_))
  obtain ⟨e, he, h⟩ := exists_embedding_eq L hL (compose j d hd) s i
  obtain ⟨e₁, he₁, h₁⟩ := (exists_discsInDiscs d hd s).choose_spec i
  obtain ⟨e₂, he₂, h₂⟩ := exists_embedding_eq L hL j base (composeTarget d hd i)
  refine he.trans (Eq.trans ?_ (((congrArg _ he₁).trans
    (FrFam.Slot.comp_inr_inr (embedding L hL j base).1.1 _ e₁ he₂)).symm))
  refine congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 1)) (Emb1.ext (ContinuousMap.ext fun p => ?_)
    (ContinuousMap.ext fun ⟨p, t⟩ => Units.ext (ContinuousLinearMap.ext fun v => ?_)))) <;>
    obtain ⟨x, hx⟩ := exists_eq_ofLp p
  · exact Subtype.ext ((h p x hx).1.trans (h₂ _ _ (h₁ p x hx).1).1.symm)
  · exact ((h p x hx).2 t v).trans ((Matrix.mulVec_mulVec v _ _).symm.trans
      ((congrArg (Matrix.mulVec _) ((h₁ p x hx).2 t v).symm).trans
        ((h₂ _ _ (h₁ p x hx).1).2 t _).symm))

end Published3.Links.FramedDiscComposition

end
