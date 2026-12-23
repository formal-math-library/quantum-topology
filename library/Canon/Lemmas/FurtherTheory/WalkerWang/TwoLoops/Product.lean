/-
Two plaquette terms whose loops do not cross commute.
-/
import Canon.Lemmas.FurtherTheory.WalkerWang.TwoLoops.Entries

/-!
# Plaquette terms whose loops do not cross commute

Where the product of two plaquette terms does not vanish both configurations are admissible at the
nodes of the loops and agree off them, and there it is the product of the two operators of the
graph. These commute.

## Main results

* `FurtherTheory.WalkerWang.TwoLoops.commute_of_compatible`: the terms commute.
-/

open CombinatorialMapB LatticeConjectures LatticeConjectures.Doubling

-- the darts of the graph are nested pairs over a finite set of nodes
set_option synthInstance.maxSize 2000

namespace FurtherTheory.WalkerWang.TwoLoops

open HigherFusion.WalkerWang Quantum.Lattice

variable {M : Type} [Fintype M] [DecidableEq M] {S : HalfSpaceLattice} {T : FusionTheory M}
  {B : T.Braiding} {pl : Bool → Plaquette} {Λ : Finset Site}
  {corner : loopNodes S pl → Fin 3 → Bool}

/-- What an entry of a plaquette term in a volume needs in order not to vanish. -/
theorem conditions_of_includeOp_ne_zero (hΛ : Holds S pl Λ) (ℓ : Bool)
    {u v : ∀ y : Λ, Fin (localDim T y)}
    (h : opMatrix (includeOp (hΛ ℓ) (plaquetteTerm S T B (pl ℓ))) u v ≠ 0) :
    (∀ y : Λ, (y : Site) ∉ nodesSites S pl → u y = v y) ∧
      (∀ x : loopNodes S pl, HigherFusion.WalkerWang.IsAdmissibleAt S T u x.1 ↔
        HigherFusion.WalkerWang.IsAdmissibleAt S T v x.1) ∧
      ∀ i, HigherFusion.WalkerWang.IsAdmissibleAt S T v (visit S (pl ℓ) i).node := by
  rw [opMatrix_includeOp] at h
  split_ifs at h with hoff
  · refine ⟨fun y hy => hoff y fun hy' => hy (plaquetteSites_subset ℓ hy'),
      fun x => isAdmissibleAt_iff_of_ne_zero (nodeSites_subset hΛ x) (hΛ ℓ) hoff h, fun i => ?_⟩
    exact (isAdmissibleAt_restrict hΛ ℓ v i).1 (isAdmissibleAt_of_ne_zero h i).2
  · exact absurd rfl h

/-- Admissibility at the nodes of both loops. -/
theorem isAdmissibleOnNodes_of_forall {ℓ : Bool} {c : ∀ y : Λ, Fin (localDim T y)}
    (h : ∀ i, HigherFusion.WalkerWang.IsAdmissibleAt S T c (visit S (pl ℓ) i).node)
    (h' : ∀ i, HigherFusion.WalkerWang.IsAdmissibleAt S T c (visit S (pl !ℓ) i).node) :
    IsAdmissibleOnNodes S T pl c := fun x => by
  obtain ⟨k, i, rfl⟩ := exists_loopNode x
  rcases (by cases k <;> cases ℓ <;> simp : k = ℓ ∨ k = !ℓ) with rfl | rfl
  exacts [h i, h' i]

/-- A product of two entries that does not vanish needs admissible configurations. -/
theorem conditions_of_mul_ne_zero (hΛ : Holds S pl Λ) (ℓ : Bool)
    {u m v : ∀ y : Λ, Fin (localDim T y)}
    (h : opMatrix (includeOp (hΛ ℓ) (plaquetteTerm S T B (pl ℓ))) u m *
      opMatrix (includeOp (hΛ (!ℓ)) (plaquetteTerm S T B (pl !ℓ))) m v ≠ 0) :
    (IsAdmissibleOnNodes S T pl u ∧ IsAdmissibleOnNodes S T pl m ∧
        IsAdmissibleOnNodes S T pl v) ∧
      (∀ y : Λ, (y : Site) ∉ nodesSites S pl → u y = m y) ∧
      ∀ y : Λ, (y : Site) ∉ nodesSites S pl → m y = v y := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
  obtain ⟨ha, hum, hm⟩ := conditions_of_includeOp_ne_zero hΛ ℓ h₁
  obtain ⟨hb, hmv, hv⟩ := conditions_of_includeOp_ne_zero hΛ (!ℓ) h₂
  have hall : IsAdmissibleOnNodes S T pl m :=
    isAdmissibleOnNodes_of_forall hm fun i => (hmv (loopNode S pl (!ℓ) i)).2 (hv i)
  exact ⟨⟨fun x => (hum x).2 (hall x), hall, fun x => (hmv x).1 (hall x)⟩, ha, hb⟩

open scoped Classical in
/-- **The product of two plaquette terms**, entry by entry. -/
theorem opMatrix_mul_entry (h : Compatible S pl corner) (hΛ : Holds S pl Λ) (ℓ : Bool)
    (u v : ∀ y : Λ, Fin (localDim T y)) :
    (opMatrix (includeOp (hΛ ℓ) (plaquetteTerm S T B (pl ℓ))) *
        opMatrix (includeOp (hΛ (!ℓ)) (plaquetteTerm S T B (pl !ℓ)))) u v =
      if (IsAdmissibleOnNodes S T pl u ∧ IsAdmissibleOnNodes S T pl v) ∧
          ∀ y : Λ, (y : Site) ∉ nodesSites S pl → u y = v y then
        (entries ((curves h).plaquetteOp T (mirrorBraiding B) NodeGraph.branching ℓ) *
          entries ((curves h).plaquetteOp T (mirrorBraiding B) NodeGraph.branching (!ℓ)))
          (graphConfig S T pl u) (graphConfig S T pl v)
      else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hQ
  · obtain ⟨⟨hu, hv⟩, huv⟩ := hQ
    rw [Matrix.mul_apply]
    refine Finset.sum_bij_ne_zero (fun m _ _ => graphConfig S T pl m)
      (fun _ _ _ => Finset.mem_univ _) (fun m _ hm m' _ hm' he => ?_) (fun d _ hd => ?_)
      fun m _ hm => ?_
    · obtain ⟨⟨-, hma, -⟩, -, hm₂⟩ := conditions_of_mul_ne_zero hΛ ℓ hm
      obtain ⟨⟨-, hma', -⟩, -, hm₂'⟩ := conditions_of_mul_ne_zero hΛ ℓ hm'
      exact graphConfig_injOn h hΛ hma hma'
        (fun y hy => (hm₂ y hy).trans (hm₂' y hy).symm) he
    · obtain ⟨m, hma, hmv, rfl⟩ :=
        exists_of_entries_ne_zero h hΛ (!ℓ) hv (right_ne_zero_of_mul hd)
      refine ⟨m, Finset.mem_univ _, ?_, rfl⟩
      rw [entries_plaquetteOp_curves h hΛ ℓ hu hma
          (fun y hy => (huv y hy).trans (hmv y hy).symm),
        entries_plaquetteOp_curves h hΛ (!ℓ) hma hv hmv]
      exact hd
    · obtain ⟨⟨-, hma, -⟩, hum, hmv⟩ := conditions_of_mul_ne_zero hΛ ℓ hm
      rw [entries_plaquetteOp_curves h hΛ ℓ hu hma hum,
        entries_plaquetteOp_curves h hΛ (!ℓ) hma hv hmv]
  · refine Finset.sum_eq_zero fun m _ => ?_
    by_contra hm
    obtain ⟨⟨hu, -, hv⟩, hum, hmv⟩ := conditions_of_mul_ne_zero hΛ ℓ hm
    exact hQ ⟨⟨hu, hv⟩, fun y hy => (hum y hy).trans (hmv y hy)⟩

/-- **Plaquette terms whose loops do not cross commute.** -/
theorem commute_of_compatible (h : Compatible S pl corner) (hΛ : Holds S pl Λ) :
    Commute (includeOp (hΛ false) (plaquetteTerm S T B (pl false)))
      (includeOp (hΛ true) (plaquetteTerm S T B (pl true))) := by
  classical
  refine opMatrix_injective (Matrix.ext fun u v => ?_)
  have hmul : ∀ a b : VolumeOp (localDim T) Λ, opMatrix (a * b) = opMatrix a * opMatrix b :=
    fun a b => map_mul _ a b
  rw [hmul, hmul]
  refine (opMatrix_mul_entry h hΛ false u v).trans (Eq.trans ?_
    (opMatrix_mul_entry h hΛ true u v).symm)
  have hc := congrArg entries
    ((curves h).commute_plaquetteOp (mirrorBraiding B) NodeGraph.branching false true).eq
  simp only [entries, map_mul] at hc
  simp only [Bool.not_false, Bool.not_true]
  split_ifs
  · exact congrFun (congrFun hc _) _
  · rfl

end FurtherTheory.WalkerWang.TwoLoops
