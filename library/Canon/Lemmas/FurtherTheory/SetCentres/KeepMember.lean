import Canon.Lemmas.FurtherTheory.SetCentres.PointExtension

/-!
# Keeping one member of a family

From a family of unions of cubes, and from a family of colours of left modules, there is a
coCartesian morphism to a family with one member that keeps exactly a given member.

## Main results

* `FurtherTheory.SetCentres.exists_keepMember`
* `FurtherTheory.SetCentres.exists_keepColours`
-/

universe w

open CategoryTheory InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherTheory.SetCentres

/-- The pointed map that keeps exactly `b`. -/
abbrev keepIndex {m : ℕ} (b : Fin m) (i : Fin m) : Option (Fin 1) :=
  if i = b then some 0 else none

/-- It keeps exactly `b`. -/
theorem keepIndex_ne_none_iff {m : ℕ} (b i : Fin m) : keepIndex b i ≠ none ↔ i = b := by
  by_cases h : i = b
  · exact iff_of_true (by rw [keepIndex, if_pos h]; exact Option.some_ne_none _) h
  · exact iff_of_false (fun h' => h' (if_neg h)) h

/-- A member of a family of unions of cubes is kept by a coCartesian morphism. -/
theorem exists_keepMember {n : ℕ} (K : RectFam.{w} n) (b : Fin ((RectFam.index n).obj K).card) :
    ∃ (K' : RectFam.{w} n) (f : K ⟶ K'), ((RectFam.index n).obj K').card = 1 ∧
      (∀ b', (RectFam.index n).map f b' ≠ none ↔ b' = b) ∧ rectCoCartesian n f := by
  obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes K
  let e : ∀ j, (Σ i : {i : Fin m // keepIndex b i = some j}, Fin (k i)) ≃
      Fin (Fintype.card (Σ i : {i : Fin m // keepIndex b i = some j}, Fin (k i))) :=
    fun j => Fintype.equivFin _
  exact ⟨_, RectFam.unionHom e, rfl, fun b' => (congrArg (· ≠ none)
    (congrFun (RectFam.index_unionHom.{w} (n := n) e) b')).to_iff.trans
      (keepIndex_ne_none_iff b b'),
    rectCoCartesian_unionHom e⟩

/-- A member of a family of colours is kept by a coCartesian morphism. -/
theorem exists_keepColours (c : ModuleFamily.{w}) (a : Fin (ModuleFamily.indexFunctor.obj c).card) :
    ∃ (c' : ModuleFamily.{w}) (f : c ⟶ c'), (ModuleFamily.indexFunctor.obj c').card = 1 ∧
      (∀ a', ModuleFamily.indexFunctor.map f a' ≠ none ↔ a' = a) ∧ moduleCoCartesian f :=
  ⟨_, ModuleFamily.toPushforward c (keepIndex a), rfl, keepIndex_ne_none_iff a,
    ModuleFamily.isCoCartesianEdge_toPushforward c _⟩

end FurtherTheory.SetCentres

end
