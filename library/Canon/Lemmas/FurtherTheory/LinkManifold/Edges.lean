/-
Edges of the ∞-operad of framed manifolds over the link.
-/
import Canon.FurtherTheory.OverLink
import Canon.Lemmas.ChainFactorization.NerveEdges
import Canon.Lemmas.FactorizationHomology.FramedOperad
import Canon.Lemmas.FactorizationHomology.FramedOperadFibre
import Canon.Lemmas.FactorizationHomology.SurfaceExcision.IsotopyEquivalence
import Canon.Lemmas.FurtherTheory.LinkManifold.Lengths

/-!
# Edges between framed manifolds over the link

An edge between two framed manifolds over the link is an embedding with a homotopy of maps to the
link.  Such an edge over a given framed embedding exists exactly if the map of the target, followed
along the embedding, is homotopic to that of the source.

## Main results

* `FurtherTheory.LinkManifold.proj_eq`: the structure map as that of an operadic nerve.
* `FurtherTheory.LinkManifold.exists_edge_proj_iff`: edges over the identity of the index sets.
* `FurtherTheory.LinkManifold.exists_edge_iff`: edges over a morphism of families of manifolds.
* `FurtherTheory.LinkManifold.exists_hom_iff_homotopic`: embeddings that carry a homotopy.
-/

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology
open scoped NNReal unitInterval

noncomputable section

namespace FurtherTheory.LinkManifold

variable {d n : ℕ}

/-- On morphisms the functor that forgets the maps to the link is `forgetMap`. -/
theorem underlying_forgetFunctor_map {X Y : Families d n} (F : X ⟶ Y) :
    (CoherentNerve.underlying (forgetFunctor d n)).map F = forgetMap F := by
  rw [CoherentNerve.underlying_map, OperadicNerve.Fam.homEquiv'_eq]
  exact (FrFam.homEquiv'_symm_eq _).trans rfl

/-- Without the maps to the link the edge of a morphism of families is that of `forgetMap`. -/
theorem forget_app_edge {X Y : Families d n} (F : X ⟶ Y) :
    (overLink d n).hom.app _ (OperadicNerve.edge F) =
      (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (forgetMap F)) := by
  refine (ChainFactorization.mapOfEnriched_app_edge (forgetFunctor d n) F).trans ?_
  rw [underlying_forgetFunctor_map]
  rfl

/-- A morphism without its homotopies has the same map of indices. -/
theorem index_forgetMap {X Y : Families d n} (F : X ⟶ Y) :
    FrFam.Hom.index (forgetMap F) = OperadicNerve.Fam.Hom.index F := funext fun i => by
  change (forgetSlot (F.1 i)).index = Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i)
  rcases F.1 i with c | ⟨j, f⟩ <;> rfl

/-- The structure map of the framed manifolds over the link is that of an operadic nerve: to forget
the maps to the link keeps index sets. -/
theorem proj_eq : overLink.proj d n = OperadicNerve.proj (points d n) continuous_comp := by
  ext m T
  change CoherentNerve.toNerveApp (FrFam.isConstantOnEdges_indexFunctor n) m.unop.len
    (EnrichedFunctor.comp SSet T (forgetFunctor d n)) = CoherentNerve.toNerveApp
      (OperadicNerve.Fam.isConstantOnEdges_indexFunctor (points d n) continuous_comp) m.unop.len T
  unfold CoherentNerve.toNerveApp
  refine congrArg (CoherentNerve.up m.unop.len ⋙ ·)
    (CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_)
  exact (congrArg (FrFam.indexFunctor n).map ((CoherentNerve.underlying_comp_map T
    (forgetFunctor d n) _).trans (underlying_forgetFunctor_map _))).trans (index_forgetMap _)

/-- An embedding over the link as a morphism of families with one member. -/
def singleHom {M N : LinkManifold d n} (f : M ⟶ N) :
    OperadicNerve.Fam.singleObj (points d n) continuous_comp M ⟶
      OperadicNerve.Fam.singleObj (points d n) continuous_comp N :=
  .ofIndexed (fun _ => 0) (fun _ => f) (fun _ => (Hom.emb f).injective_map) fun i i' h =>
    (h.ne (Subsingleton.elim (α := Fin 1) i i')).elim

/-- An edge between two framed manifolds over the link, over the identity of the index sets, is that
of an embedding over the link. -/
theorem exists_singleHom_eq {M N : LinkManifold d n}
    (ε : SSet.Edge (OperadicNerve.pt (points d n) continuous_comp M) (OperadicNerve.pt _ _ N))
    (hε : (overLink.proj d n).app _ ε.edge = (NFin.{1}).σ 0 (NFin.pt 1)) :
    ∃ f : M ⟶ N, ε.edge = OperadicNerve.edge (singleHom f) := by
  obtain ⟨F, f, hF, hf⟩ := OperadicNerve.exists_edge_eq_of_proj ε (proj_eq ▸ hε)
  refine ⟨f, hF.trans (congrArg OperadicNerve.edge (Subtype.ext (funext fun i => ?_)))⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact hf

/-- The edge of an embedding over the link lies over the identity. -/
theorem proj_app_edge_singleHom {M N : LinkManifold d n} (f : M ⟶ N) :
    (overLink.proj d n).app _ (OperadicNerve.edge (singleHom f)) = (NFin.{1}).σ 0 (NFin.pt 1) := by
  rw [proj_eq]
  refine (OperadicNerve.proj_app_edge _).trans
    (Eq.trans ?_ (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{1} 1)).symm)
  exact congrArg ComposableArrows.mk₁ (funext fun i =>
    congrArg some (Subsingleton.elim (α := Fin 1) 0 i))

/-- There is an edge between two framed manifolds over the link, over the identity of the index
sets, exactly if there is an embedding over the link. -/
theorem exists_edge_proj_iff {M N : LinkManifold d n} :
    (∃ ε : SSet.Edge (OperadicNerve.pt (points d n) continuous_comp M) (OperadicNerve.pt _ _ N),
        (overLink.proj d n).app _ ε.edge = (NFin.{1}).σ 0 (NFin.pt 1)) ↔ Nonempty (M ⟶ N) :=
  ⟨fun ⟨ε, hε⟩ => ⟨(exists_singleHom_eq ε hε).choose⟩, fun ⟨f⟩ => ⟨SSet.Edge.mk _
    (OperadicNerve.δ_one_edge (singleHom f)) (OperadicNerve.δ_zero_edge _),
      proj_app_edge_singleHom f⟩⟩

/-- A morphism of families of framed manifolds comes from one over the link exactly if each of its
embeddings does. -/
theorem exists_forgetMap_eq_iff {X Y : Families d n} (F : forgetObj X ⟶ forgetObj Y) :
    (∃ G : X ⟶ Y, forgetMap G = F) ↔ ∀ (i : Fin X.1) (j : Fin Y.1)
      (e : Emb1 (X.2 i).piece (Y.2 j).piece), F.1 i = Sum.inr ⟨j, e⟩ →
        ∃ f : X.2 i ⟶ Y.2 j, Hom.emb f = e := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨G, rfl⟩ i j e h
    exact (exists_of_forgetSlot_eq h).imp fun f hf => hf.2
  have h' (i : Fin X.1) : ∃ c : OperadicNerve.Fam.Component X Y i, forgetSlot c = F.1 i := by
    rcases hF : F.1 i with c | ⟨j, e⟩
    · exact ⟨Sum.inl c, rfl⟩
    · obtain ⟨f, rfl⟩ := h i j e hF
      exact ⟨Sum.inr ⟨j, f⟩, rfl⟩
  choose c hc using h'
  refine ⟨⟨c, fun i j f _ => (Hom.emb f).injective_map, fun i i' j f f' hii hf hf' => ?_⟩,
    Subtype.ext (funext hc)⟩
  exact F.2 i i' j (Hom.emb f) (Hom.emb f') hii ((hc i).symm.trans (congrArg forgetSlot hf))
    ((hc i').symm.trans (congrArg forgetSlot hf'))

/-- There is an edge between two families of framed manifolds over the link that lies over a
morphism of families of framed manifolds exactly if this morphism comes from one over the link. -/
theorem exists_edge_iff {X Y : Families d n} (F : forgetObj X ⟶ forgetObj Y) :
    (∃ ε : SSet.Edge (OperadicNerve.vertex X) (OperadicNerve.vertex Y),
        (overLink d n).hom.app _ ε.edge =
          (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) ↔
      ∃ G : X ⟶ Y, forgetMap G = F := by
  refine ⟨fun ⟨ε, hε⟩ => ?_, fun ⟨G, hG⟩ => ⟨SSet.Edge.mk (OperadicNerve.edge G)
    (OperadicNerve.δ_one_edge _) (OperadicNerve.δ_zero_edge _), hG ▸ forget_app_edge _⟩⟩
  obtain ⟨X', Y', G, hG⟩ := OperadicNerve.exists_edge_eq ε.edge
  obtain rfl : X' = X := OperadicNerve.vertex_injective ((OperadicNerve.δ_one_edge G).symm.trans
    ((congrArg ((overLink d n).left.δ 1) hG).symm.trans ε.src_eq))
  obtain rfl : Y' = Y := OperadicNerve.vertex_injective ((OperadicNerve.δ_zero_edge G).symm.trans
    ((congrArg ((overLink d n).left.δ 0) hG).symm.trans ε.tgt_eq))
  exact ⟨G, FrOp.ofNerve_app_mk₁_injective ((forget_app_edge _).symm.trans (hG ▸ hε))⟩

/-- A framed embedding carries a homotopy of maps to the link exactly if the map of the target,
followed along the embedding, is homotopic to that of the source. -/
theorem exists_hom_iff_homotopic {M N : LinkManifold d n} (e : Emb1 M.piece N.piece) :
    (∃ f : M ⟶ N, Hom.emb f = e) ↔ M.toLink.Homotopic (N.toLink.comp e.map) := by
  refine ⟨?_, fun ⟨H⟩ => ⟨ofUnit ⟨(e, H.toContinuousMap), H.map_zero_left, H.map_one_left⟩, rfl⟩⟩
  rintro ⟨f, rfl⟩
  exact ⟨⟨(toUnit f).1.2, (toUnit f).2.1, (toUnit f).2.2⟩⟩

end FurtherTheory.LinkManifold
