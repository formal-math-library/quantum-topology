/-
The twisted simplices as chains of sets above a vertex.
-/
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Cube
import Canon.Published3.InfinityCategory.LastVertex

/-!
# The twisted simplices as chains of sets above a vertex

A simplex of an official twisted simplex is a class of chains of sets.  Every class has exactly one
chain that starts with one vertex and has no elements below it, and the proofs work with these
chains.  So the two cosimplicial simplicial sets are isomorphic, and the two last vertex maps
correspond.

## Main definitions

* `Published3.Links.TwistedSimplex.cubeIso`: the isomorphism.

## Main results

* `Published3.Links.TwistedSimplex.cubeIso_hom_comp_lastVertex`: the last vertex maps agree.
-/

universe u

open CategoryTheory PartialOrder Canon.coherentNerve
open Published3.twistedSimplex (AgreeAbove largest)

namespace Published3.Links.TwistedSimplex

variable {n m : SimplexCategory} {k k' : SimplexCategoryᵒᵖ}

theorem largest_mem {n : ℕ} (I : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    ⟨largest n I⟩ ∈ I.finset :=
  Finset.max'_mem _ I.nonempty

theorem le_largest {n : ℕ} {I : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))}
    {j : Fin (n + 1)} (h : ⟨j⟩ ∈ I.finset) : j ≤ largest n I :=
  Finset.le_max' _ (⟨j⟩ : ULift.{u} (Fin (n + 1))) h

open Classical in
/-- The elements of the sets of a chain from the largest element of its first set on. -/
noncomputable def toChain (σ : (SimplexCategory.sd.{u}.obj n).obj k) : Chain.{u} n k where
  set l := Finset.univ.filter fun a => (⟨a⟩ : ULift.{u} (Fin (n.len + 1))) ∈ (σ.obj l).finset ∧
    largest n.len (σ.obj 0) ≤ a
  monotone i j h a ha := by
    have ha := (Finset.mem_filter.1 ha).2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, leOfHom (σ.map (homOfLE h)) ha.1, ha.2⟩
  card_zero := Finset.card_eq_one.2 ⟨largest n.len (σ.obj 0), Finset.ext fun a => by
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => (le_largest h.2.1).antisymm h.2.2, ?_⟩
    rintro rfl
    exact ⟨Finset.mem_univ _, largest_mem _, le_rfl⟩⟩
  le_of_mem _ _ ha _ hb :=
    (le_largest (Finset.mem_filter.1 ha).2.1).trans (Finset.mem_filter.1 hb).2.2

theorem mem_toChain {σ : (SimplexCategory.sd.{u}.obj n).obj k} {l : Fin (k.unop.len + 1)}
    {a : Fin (n.len + 1)} :
    a ∈ (toChain σ).set l ↔ (⟨a⟩ : ULift.{u} (Fin (n.len + 1))) ∈ (σ.obj l).finset ∧
      largest n.len (σ.obj 0) ≤ a := by
  simp [toChain]

theorem largest_mono (σ : (SimplexCategory.sd.{u}.obj n).obj k) {i j : Fin (k.unop.len + 1)}
    (h : i ≤ j) : largest n.len (σ.obj i) ≤ largest n.len (σ.obj j) :=
  (largest n.len).monotone (leOfHom (σ.map (homOfLE h)))

theorem top_toChain (σ : (SimplexCategory.sd.{u}.obj n).obj k) (l : Fin (k.unop.len + 1)) :
    (toChain σ).top l = largest n.len (σ.obj l) :=
  (le_largest (mem_toChain.1 ((toChain σ).top_mem l)).1).antisymm
    ((toChain σ).le_top (mem_toChain.2 ⟨largest_mem _, largest_mono σ (Fin.zero_le l)⟩))

/-- Chains that agree above a common element have the same elements from the largest element of
the first set on. -/
theorem toChain_eq_iff {σ τ : (SimplexCategory.sd.{u}.obj n).obj k} :
    toChain σ = toChain τ ↔ AgreeAbove σ τ := by
  constructor
  · intro h
    have h0 : largest n.len (σ.obj 0) = largest n.len (τ.obj 0) := by
      rw [← top_toChain, ← top_toChain, h]
    refine ⟨⟨largest n.len (σ.obj 0)⟩, fun l =>
      ⟨leOfHom (σ.map (homOfLE (Fin.zero_le l))) (largest_mem _), ?_, fun j hj => ?_⟩⟩
    · rw [h0]
      exact leOfHom (τ.map (homOfLE (Fin.zero_le l))) (largest_mem _)
    · have key (a : Fin (n.len + 1)) (ha : largest n.len (σ.obj 0) ≤ a) :
          (⟨a⟩ : ULift.{u} (Fin (n.len + 1))) ∈ (σ.obj l).finset ↔
            (⟨a⟩ : ULift.{u} (Fin (n.len + 1))) ∈ (τ.obj l).finset := by
        have e : a ∈ (toChain σ).set l ↔ a ∈ (toChain τ).set l := by rw [h]
        rwa [mem_toChain, mem_toChain, ← h0, and_iff_left ha, and_iff_left ha] at e
      exact key _ (le_of_lt hj)
  · rintro ⟨i, h⟩
    have key (a : Fin (n.len + 1)) (ha : i.down ≤ a) (l) :
        (⟨a⟩ : ULift.{u} (Fin (n.len + 1))) ∈ (σ.obj l).finset ↔
          (⟨a⟩ : ULift.{u} (Fin (n.len + 1))) ∈ (τ.obj l).finset := by
      rcases ha.eq_or_lt with rfl | ha
      · exact iff_of_true (h l).1 (h l).2.1
      · exact (h l).2.2 ⟨a⟩ ha
    have h0 : largest n.len (σ.obj 0) = largest n.len (τ.obj 0) :=
      (le_largest ((key _ (le_largest (h 0).1) 0).1 (largest_mem _))).antisymm
        (le_largest ((key _ (le_largest (h 0).2.1) 0).2 (largest_mem _)))
    refine Chain.ext (funext fun l => Finset.ext fun a => ?_)
    rw [mem_toChain, mem_toChain, h0]
    exact and_congr_left fun ha => key a ((h0 ▸ le_largest (h 0).1).trans ha) l

theorem restrict_toChain (σ : (SimplexCategory.sd.{u}.obj n).obj k) (g : k ⟶ k') :
    (toChain σ).restrict g = toChain ((SimplexCategory.sd.obj n).map g σ) := by
  refine Chain.ext (funext fun l => Finset.ext fun a => ?_)
  rw [mem_toChain]
  refine (Finset.mem_filter.trans (and_congr mem_toChain (by rw [top_toChain]))).trans ?_
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (largest_mono σ (Fin.zero_le _)).trans h.2⟩, h.2⟩⟩

theorem largest_map (f : n ⟶ m) (I : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1)))) :
    largest m.len (I.map f.toOrderHom.uliftMap) = f.toOrderHom (largest n.len I) := by
  refine le_antisymm ?_ (le_largest ((I.mem_map_iff _ _).2 ⟨_, largest_mem I, rfl⟩))
  obtain ⟨i, hi, h⟩ := (I.mem_map_iff _ _).1 (largest_mem (I.map f.toOrderHom.uliftMap))
  exact (congrArg ULift.down h).symm.trans_le (f.toOrderHom.monotone (le_largest hi))

theorem image_toChain (σ : (SimplexCategory.sd.{u}.obj n).obj k) (f : n ⟶ m) :
    (toChain σ).image f = toChain ((SimplexCategory.sd.map f).app k σ) := by
  refine Chain.ext (funext fun l => Finset.ext fun a => ?_)
  refine Finset.mem_image.trans (Iff.trans ?_ (mem_toChain.trans (and_congr
    ((σ.obj l).mem_map_iff f.toOrderHom.uliftMap ⟨a⟩)
    (by exact iff_of_eq (congrArg (· ≤ a) (largest_map f (σ.obj 0)))))).symm)
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨⟨b⟩, (mem_toChain.1 hb).1, rfl⟩, f.toOrderHom.monotone (mem_toChain.1 hb).2⟩
  · rintro ⟨⟨⟨b⟩, hb, h⟩, ha⟩
    obtain rfl : f.toOrderHom b = a := congrArg ULift.down h
    rcases le_total (largest n.len (σ.obj 0)) b with h' | h'
    · exact ⟨b, mem_toChain.2 ⟨hb, h'⟩, rfl⟩
    · exact ⟨_, mem_toChain.2 ⟨leOfHom (σ.map (homOfLE (Fin.zero_le l))) (largest_mem _), le_rfl⟩,
        ha.antisymm (f.toOrderHom.monotone h')⟩

/-- Every chain that starts with a vertex and has no elements below it is obtained. -/
theorem exists_toChain_eq (T : Chain.{u} n k) :
    ∃ σ : (SimplexCategory.sd.{u}.obj n).obj k, toChain σ = T := by
  let I (l : Fin (k.unop.len + 1)) : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) :=
    ⟨(T.set l).map Equiv.ulift.symm.toEmbedding, (T.nonempty l).map, fun _ _ => le_total _ _⟩
  have hI : Monotone I := fun _ _ h => Finset.map_subset_map.2 (T.monotone h)
  have mem (a : Fin (n.len + 1)) (l) : ⟨a⟩ ∈ (I l).finset ↔ a ∈ T.set l :=
    Finset.mem_map' Equiv.ulift.symm.toEmbedding
  have h0 : largest n.len (I 0) = T.top 0 :=
    (T.le_top ((mem _ _).1 (largest_mem _))).antisymm (le_largest ((mem _ _).2 (T.top_mem 0)))
  refine ⟨hI.functor, Chain.ext (funext fun l => Finset.ext fun a => mem_toChain.trans ?_)⟩
  exact (and_congr (mem a l) (by exact iff_of_eq (congrArg (· ≤ a) h0))).trans
    (and_iff_left_of_imp T.top_zero_le)

/-- The map from the twisted simplices to the chains that start with a vertex and have no elements
below it. -/
noncomputable def toCube : twistedSimplex.{u} ⟶ cube.{u} where
  app n := twistedSimplex.desc
    { app := fun k => ↾toChain
      naturality := fun _ _ g => by
        ext σ
        exact (restrict_toChain σ g).symm }
    fun _ _ _ h => toChain_eq_iff.2 h
  naturality n m f := by
    ext k ⟨σ⟩
    exact (image_toChain σ f).symm

instance : IsIso toCube.{u} :=
  (NatTrans.isIso_iff_isIso_app _).2 fun n => (NatTrans.isIso_iff_isIso_app _).2 fun k =>
    (isIso_iff_bijective _).2 ⟨by
      rintro ⟨σ⟩ ⟨τ⟩ h
      exact Quot.sound (toChain_eq_iff.1 h), fun T => by
      obtain ⟨σ, rfl⟩ := exists_toChain_eq T
      exact ⟨Quot.mk _ σ, rfl⟩⟩

/-- **The twisted simplices** are the simplicial sets of the chains of sets that start with a vertex
and have no elements below it. -/
noncomputable def cubeIso : twistedSimplex.{u} ≅ cube.{u} :=
  asIso toCube

/-- **The last vertex maps** of the proofs and of the official notion agree. -/
theorem cubeIso_hom_comp_lastVertex :
    cubeIso.{u}.hom ≫ Canon.coherentNerve.lastVertex = twistedSimplex.lastVertex := by
  ext n k ⟨σ⟩
  exact congrArg SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun l => top_toChain σ l)))

end Published3.Links.TwistedSimplex
