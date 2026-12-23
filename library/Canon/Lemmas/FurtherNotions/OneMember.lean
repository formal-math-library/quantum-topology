import Canon.Lemmas.ChainFactorization.CollarPreimages
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.Topology.Conical.FamilyFibre
import Canon.Lemmas.Topology.Conical.OneMemberDiagram

/-!
# Maps to the families with one member

The families with one member form a category isomorphic to that of singular manifolds and open
embeddings.  So a map to the nerve of families all of whose chains lie over `⟨1⟩` is a map to the
nerve of singular manifolds.

## Main definitions and results

* `FurtherNotions.OneMember.single`, `FurtherNotions.OneMember.space`: the functors to families with one
  member and to spaces.
* `FurtherNotions.OneMember.exists_comp_nerveMap_single`: the factorisation.
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Topology InfinityCat
open Topology.SnglrFam (HomSimplex IsOverPt)

noncomputable section

namespace FurtherNotions.OneMember

/-- A singular manifold as a family with one member. -/
def single : SnglrInfty ⥤ SnglrFam where
  obj X := SnglrFam.single X
  map a := ChainFactorization.oneMemberHom a
  map_id X := HomSimplex.ext' rfl fun i j e _ => by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    rfl
  map_comp {X Y Z} a b := HomSimplex.ext' rfl fun i j e e' =>
    (SnglrFam.compMap_eq (ChainFactorization.oneMemberHom a)
      (ChainFactorization.oneMemberHom b) (i := i) (j := i) (l := j) e' rfl e').symm

/-- The space of a singular manifold. -/
def space : SnglrInfty ⥤ TopCat.{0} where
  obj X := TopCat.of X.space.carrier
  map a := TopCat.ofHom ⟨fun x => a.1 (0, x), (a.2.isOpenEmbedding 0).continuous⟩

/-- A map of singular manifolds is an open embedding of the spaces. -/
theorem isOpenEmbedding_space_map {X Y : SnglrInfty} (a : X ⟶ Y) :
    IsOpenEmbedding (space.map a) :=
  a.2.isOpenEmbedding 0

/-- A family with one member is given by that member. -/
theorem single_mem {X : SnglrFam} (h : X.card = 1) (i : Fin X.card) :
    single.obj (X.mem i) = X := by
  obtain ⟨x, rfl⟩ : ∃ x : SnglrInfty, X = SnglrFam.single x :=
    ⟨_, SnglrFam.eq_single_of_card_eq_one X h⟩
  rfl

variable {K : Type*} [Category K]

/-- A morphism of families with one member is an embedding of the members. -/
theorem heq_oneMemberHom {X Y : SnglrFam} (f : X ⟶ Y) (hX : X.card = 1) (hY : Y.card = 1)
    {i : Fin X.card} {j : Fin Y.card} (h : HomSimplex.index f i = some j) :
    ChainFactorization.oneMemberHom (X := X.mem i) (Y := Y.mem j) (HomSimplex.map f i j h) ≍ f := by
  obtain ⟨x, rfl⟩ : ∃ x : SnglrInfty, X = SnglrFam.single x :=
    ⟨_, SnglrFam.eq_single_of_card_eq_one X hX⟩
  obtain ⟨y, rfl⟩ : ∃ y : SnglrInfty, Y = SnglrFam.single y :=
    ⟨_, SnglrFam.eq_single_of_card_eq_one Y hY⟩
  have key : ∀ i' j' (e' : HomSimplex.index f i' = some j'), i = i' → j = j' →
      (HomSimplex.map f i j h : x ⟶ y) = HomSimplex.map f i' j' e' := by
    rintro _ _ _ rfl rfl
    rfl
  refine heq_of_eq (HomSimplex.ext' (funext fun i' => ?_) fun i' j' e e' =>
    key i' j' e' (Subsingleton.elim (α := Fin 1) _ _) (Subsingleton.elim (α := Fin 1) _ _))
  exact (congrArg some (Subsingleton.elim (α := Fin 1) _ _)).trans
    (h.symm.trans (congrArg (HomSimplex.index f) (Subsingleton.elim (α := Fin 1) _ _)))

section Diagrams

variable (H : K ⥤ SnglrFam) (hc : ∀ k, (H.obj k).card = 1)
  (hi : ∀ {k k' : K} (g : k ⟶ k') (i : Fin (H.obj k).card),
    ∃ j, HomSimplex.index (H.map g) i = some j)

/-- The diagram of the members gives back the diagram of families. -/
theorem memberDiagram_comp_single : SnglrFam.memberDiagram H hc hi ⋙ single = H :=
  CategoryTheory.Functor.hext (fun k => (SnglrFam.eq_single_of_card_eq_one _ (hc k)).symm)
    fun k k' g => by
      refine HEq.trans (heq_of_eq ?_) (heq_oneMemberHom (H.map g) (hc k) (hc k')
        ((SnglrFam.markedDiagram H hc hi).map g).2)
      exact congrArg ChainFactorization.oneMemberHom (SnglrFam.memberDiagram_map H hc hi g)

/-- A diagram of singular manifolds is determined by its families with one member. -/
theorem memberDiagram_eq {D : K ⥤ SnglrInfty} (h : D ⋙ single = H) :
    SnglrFam.memberDiagram H hc hi = D := by
  subst h
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun k k' g => heq_of_eq
    (SnglrFam.memberDiagram_map (D ⋙ single) hc hi g)

end Diagrams

/-- A map of simplicial sets to the nerve of singular manifolds is determined by the families with
one member. -/
theorem single_cancel {N : SSet.{1}} {s t : N ⟶ nerve SnglrInfty}
    (h : s ≫ nerveMap single = t ≫ nerveMap single) : s = t := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_
  have e : (s.app m z : ComposableArrows SnglrInfty m.unop.len) ⋙ single =
      (t.app m z : ComposableArrows SnglrInfty m.unop.len) ⋙ single :=
    congrArg (fun φ : N ⟶ nerve SnglrFam => φ.app m z) h
  exact (memberDiagram_eq _ (fun _ => rfl) (fun _ i => ⟨i, rfl⟩) rfl).symm.trans
    (memberDiagram_eq _ (fun _ => rfl) (fun _ i => ⟨i, rfl⟩) e.symm)

/-- The maps of indices of a chain of families over `⟨1⟩` send the members somewhere. -/
theorem exists_index_of_isOverPt {n : ℕ} {S : ComposableArrows SnglrFam n}
    (hσ : IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app (op ⦋n⦌) S)) {a b : Fin (n + 1)}
    (f : a ⟶ b) (i : Fin (S.obj a).card) : ∃ j, HomSimplex.index (S.map f) i = some j := by
  have e := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
    (CoherentNerve.down n ⋙ S) (ULift.up a) (ULift.up b) (ULift.up_le.2 (leOfHom f))
  have hv := ((homEquiv' _ _).symm_apply_eq.1
    ((CoherentNerve.underlying_map _ _).symm.trans e)).trans (SnglrFam.homEquiv'_eq _)
  have h := hσ.index ⟨a⟩ ⟨b⟩ (op ⦋0⦌)
    (homEquiv' _ _ (CoherentNerve.edgePath (ULift.up a) (ULift.up b)
      (ULift.up_le.2 (leOfHom f)))) i
  exact ⟨_, (congrArg (fun g => HomSimplex.index g i) hv).symm.trans h⟩

/-- A map to the nerve of families all of whose chains lie over `⟨1⟩` comes from the nerve of
singular manifolds. -/
theorem exists_comp_nerveMap_single {N : SSet.{1}} (s : N ⟶ nerve SnglrFam)
    (hs : ∀ m z, IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app m (s.app m z))) :
    ∃ t : N ⟶ nerve SnglrInfty, t ≫ nerveMap single = s := by
  let t (m : SimplexCategoryᵒᵖ) (z : N.obj m) : ComposableArrows SnglrInfty m.unop.len :=
    SnglrFam.memberDiagram (s.app m z) (fun k => (hs m z).card ⟨k⟩) fun f i =>
      exists_index_of_isOverPt (hs m z) f i
  have ht (m z) : t m z ⋙ single = s.app m z := memberDiagram_comp_single _ _ _
  refine ⟨{ app := fun m => ↾t m, naturality := fun m m' θ => ?_ },
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ (ht m)⟩
  refine ConcreteCategory.hom_ext _ _ fun z => memberDiagram_eq (s.app m' (N.map θ z)) _
    (fun f i => exists_index_of_isOverPt (hs m' (N.map θ z)) f i) ?_
  exact (congrArg ((nerve SnglrFam).map θ) (ht m z)).trans (NatTrans.naturality_apply s θ z).symm

end FurtherNotions.OneMember

end
