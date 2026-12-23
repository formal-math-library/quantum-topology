/-
The stage of framed disks and pairs with at most one pair.
-/
import Canon.Lemmas.ChainFactorization.MarkedCubesMonoidal
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.FactorizationHomology.Properties.Lift

/-!
# Families with at most one marked piece

Under the tensor product a family of unions of disks and pairs becomes one union.  The families
for which this union has at most one pair `ℝ^d ⊂ ℝ^n` make a full simplicial subset of
`markedDiskOp d n`.  Its map to pointed finite sets is an inner fibration, and every map of
pointed sets has a coCartesian lift at such a family, because a union of some of the members has
no more pairs than the family.

## Main results

* `FurtherTheory.DiskPairs.innerFibration_atMostOne`
* `FurtherTheory.DiskPairs.exists_isCoCartesianEdge_atMostOne`
-/

open CategoryTheory Topology Simplicial Opposite InfinityCat FactorizationHomology
open ChainFactorization

noncomputable section

namespace FurtherTheory.DiskPairs

variable {d n : ℕ}

/-- The marked pieces of all members of a family. -/
def markedPieces
    (X : OperadicNerve.Fam (MarkedCubes.points d n) MarkedCubes.continuous_comp) : Type :=
  {p : Σ i, Fin (X.2 i).card // (X.2 p.1).marked p.2 = true}

/-- The full simplicial subset on the families with at most one marked piece in all. -/
def atMostOne (d n : ℕ) : (markedDiskOp d n).Subcomplex :=
  fullSubcomplex (markedDiskOp d n) {v | Subsingleton (markedPieces (OperadicNerve.family v))}

/-- The stage with at most one pair maps to pointed finite sets by an inner fibration. -/
theorem innerFibration_atMostOne (d n : ℕ) :
    SSet.InnerFibration ((atMostOne d n).ι ≫ markedDiskOp.proj d n) := by
  have h₁ : SSet.InnerFibration (markedDiskOp.proj d n) :=
    (isSymmetricMonoidal_markedDiskOp d n).isCoCartesianFibration.1
  exact ⟨SSet.innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι _).mem h₁.mem⟩

/-- A piece of a union is embedded in one piece. -/
theorem fst_map_eq {a b : MarkedCubes d n} (f : a ⟶ b) (c : Fin a.card) (y z : Cube n) :
    (f.1.map (c, y)).1 = (f.1.map (c, z)).1 :=
  PreconnectedSpace.constant inferInstance
    (continuous_fst.comp (f.1.map.continuous.comp (continuous_const.prodMk continuous_id)))

/-- The origin, as a point of a marked piece, is a point of the submanifold. -/
theorem zero_mem_submanifold {a : MarkedCubes d n} {c : Fin a.card} (hc : a.marked c = true) :
    ((c, (⟨0, fun _ => by simp⟩ : Cube n)) : a.pts) ∈ a.submanifold :=
  ⟨hc, fun _ _ => rfl⟩

/-- Every map of pointed sets out of the index set of a family with at most one marked piece has
a coCartesian lift whose target has at most one marked piece. -/
theorem exists_isCoCartesianEdge_atMostOne
    (x : (atMostOne d n : SSet.{1}) _⦋0⦌) (f : NFin.{1} _⦋1⦌)
    (hf : NFin.δ 1 f = ((atMostOne d n).ι ≫ markedDiskOp.proj d n).app _ x) :
    ∃ e : (atMostOne d n : SSet.{1}) _⦋1⦌, (atMostOne d n : SSet.{1}).δ 1 e = x ∧
      ((atMostOne d n).ι ≫ markedDiskOp.proj d n).app _ e = f ∧
      IsCoCartesianEdge ((atMostOne d n).ι ≫ markedDiskOp.proj d n) e := by
  let U := MarkedCubes.points d n
  have hC := @MarkedCubes.continuous_comp d n
  let X := OperadicNerve.family (U := U) (hC := hC) x.1
  have hX : Subsingleton (markedPieces X) := (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hf' : NFin.δ 1 f = NFin.pt X.1 := by
    rw [hf]
    refine Eq.trans ?_ (OperadicNerve.proj_app_vertex X)
    exact (congrArg ((OperadicNerve.proj U hC).app (op ⦋0⦌)) (OperadicNerve.vertex_family x.1)).symm
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  choose Y inc _ hY using fun j : Fin l =>
    exists_isDisjointUnion (U := U) hC (fun _ => True)
      ⟨MarkedCubes.empty, trivial, ⟨fun p => p.1.elim0⟩, MarkedCubes.nonempty_unique_empty_hom⟩
      (fun a b _ _ => ⟨_, _, _, trivial, MarkedCubes.isBinaryDisjointUnion a b⟩)
      {i : Fin X.1 // α i = some j} (fun i => X.2 i) fun _ => trivial
  let e := OperadicNerve.Fam.pushHom X α Y inc hY
  have hsrc : ∀ q : markedPieces (OperadicNerve.Fam.ofFn U hC Y),
      ∃ (i : {i : Fin X.1 // α i = some q.1.1}) (c : Fin (X.2 i.1).card) (y : Cube n),
        (X.2 i.1).marked c = true ∧ ((inc q.1.1 i).1.map (c, y)).1 = q.1.2 := by
    intro q
    have h := (hY q.1.1).2.2.1
    obtain ⟨s, ⟨i, rfl⟩, ⟨⟨c, y⟩, hcy⟩⟩ :=
      (h.symm.subset (Set.mem_univ ((q.1.2, (⟨0, fun _ => by simp⟩ : Cube n)) : (Y q.1.1).pts)))
    change (inc q.1.1 i).1.map (c, y) = _ at hcy
    refine ⟨i, c, y, ?_, congrArg Prod.fst hcy⟩
    exact (((inc q.1.1 i).2.1 (c, y)).1 (hcy ▸ zero_mem_submanifold q.2)).1
  have hY₁ : Subsingleton (markedPieces (OperadicNerve.Fam.ofFn U hC Y)) := by
    refine ⟨fun ⟨⟨j, b⟩, hb⟩ ⟨⟨j', b'⟩, hb'⟩ => ?_⟩
    obtain ⟨⟨i, hi⟩, c, y, hc, hy⟩ := hsrc ⟨⟨j, b⟩, hb⟩
    obtain ⟨⟨i', hi'⟩, c', y', hc', hy'⟩ := hsrc ⟨⟨j', b'⟩, hb'⟩
    have h₁ : (⟨⟨i, c⟩, hc⟩ : markedPieces X) = ⟨⟨i', c'⟩, hc'⟩ := hX.elim _ _
    obtain ⟨rfl, h₂⟩ := Sigma.mk.inj (congrArg Subtype.val h₁)
    obtain rfl := eq_of_heq h₂
    obtain rfl : j = j' := Option.some_injective _ (hi.symm.trans hi')
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq ((hy.symm.trans (fst_map_eq _ c y y')).trans hy')))
  have hmem : OperadicNerve.edge e ∈ (atMostOne d n).obj (op ⦋1⦌) := fun v => by
    rcases OperadicNerve.family_map_edge e v with h | h
    · change Subsingleton (markedPieces (OperadicNerve.family _))
      exact h.symm ▸ hX
    · change Subsingleton (markedPieces (OperadicNerve.family _))
      exact h.symm ▸ hY₁
  refine ⟨⟨OperadicNerve.edge e, hmem⟩,
    Subtype.ext ((OperadicNerve.δ_one_edge e).trans (OperadicNerve.vertex_family x.1)), ?_, ?_⟩
  · refine (OperadicNerve.proj_app_edge e).trans ?_
    rw [OperadicNerve.Fam.index_pushHom]
  · exact isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _
      (OperadicNerve.isCoCartesianEdge_edge_pushHom X α Y inc hY)

end FurtherTheory.DiskPairs

end
