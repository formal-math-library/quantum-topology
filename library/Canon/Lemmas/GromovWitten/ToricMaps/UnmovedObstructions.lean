/-
The torus moves all obstructions of the fixed maps to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.FixedForms
import Canon.Lemmas.GromovWitten.ToricMaps.NumberedGraph
import Canon.Lemmas.GromovWitten.ToricMaps.ObstructionRepresentation
import Canon.Lemmas.GromovWitten.ToricMaps.TangentFormSpace

/-!
# The obstructions that the torus does not move

For generic parameters the torus fixes no element of `H¹(C, f^*TX)` but zero, for any stable map `f`
to the toric threefold `X` that it fixes.  So the Euler class of the bundle of the fixed elements is
`1`.

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.ker_obstructions`
* `GromovWitten.ToricMaps.NumberedGraph.exists_virtualClass`
-/

open Filter StableMappingClass.Moduli
open GromovWitten.FixedMaps (TorusBundle)

namespace GromovWitten

/-- If the torus fixes no vector but zero, the part that it fixes has the bundle without summands. -/
theorem CurveObjects.Representation.hasBundle_fixed_empty {V : Type} {g n : V → ℕ}
    {𝒜 : CurveObjects g n} {E : 𝒜.Representation} (h : ∀ A, LinearMap.ker (E.action A) = ⊥)
    (h0 : ∀ {A : 𝒜.Obj} {D : ℕ → 𝒜.Obj}
      (h : ∀ v k, (𝒜.part A v).carrier → (𝒜.part (D k) v).carrier), E.TendsTo h 0 0) :
    E.fixed.HasBundle (.pi (κ := Empty) Empty.elim) := by
  have hs (A) : Subsingleton (E.fixed.space A) := Submodule.subsingleton_iff_eq_bot.2 (h A)
  have : IsEmpty (TorusBundle.pi (g := g) (n := n) (κ := Empty) Empty.elim).index :=
    inferInstanceAs (IsEmpty (Σ k : Empty, _))
  refine ⟨fun A => 0, fun A x => Subsingleton.elim _ _, fun I x => Subsingleton.elim _ _,
    fun {A D k} _ x x₀ => ⟨fun _ i => isEmptyElim i, fun _ => ?_⟩⟩
  rw [Subsingleton.elim x₀ 0, funext fun k => Subsingleton.elim (x k) 0]
  exact h0 k

/-- For generic parameters the torus fixes no obstruction. -/
theorem ToricTriangulation.MapGraph.ker_obstructions {X : ToricTriangulation} {V E : Type}
    [DecidableEq V] [Finite E] {n : ℕ} {L : X.MapGraph V E n} (hL : L.IsConnected) {u : Fin 3 → ℂ}
    (hu : X.IsGeneric u) (A : L.joinedCurves.Obj) :
    LinearMap.ker ((L.obstructions hL u).action A) = ⊥ := by
  have := A.domain.compactSpace
  have := finite_tangentForms (node := A.domain.node) (L.mdifferentiable_toMap A)
  exact ker_tangentObstructionAction (L.mdifferentiable_toMap A) (L.toMap_node A)
    (isTorusField_toMap A hL u) (S := A.domain.specialSet) (e := L.side) (d := L.degree)
    (j := A.cover) (fun y hy => .inl (by
      rwa [NodalCurve.mem_branchSet_iff_exists_pair, ← FixedMaps.mem_branches_iff]))
    (A.isRotation hL _) hu (fun k => (L.degree_pos k).ne') (toMap_cover A)

namespace ToricMaps.NumberedGraph

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

/-- **For generic parameters the torus moves all obstructions.**  So the virtual class of the fixed
maps with one graph is `1`. -/
theorem exists_virtualClass (Γ : NumberedGraph X g n β) {u : Fin 3 → ℂ} (hu : X.IsGeneric u) :
    ∃ B : TorusBundle Γ.graph.genus Γ.graph.numPoints,
      (Γ.graph.obstructions Γ.isConnected u).fixed.HasBundle B ∧
        B.eulerClass Γ.graph.two_lt_numPoints = 1 :=
  ⟨_, CurveObjects.Representation.hasBundle_fixed_empty
    (ToricTriangulation.MapGraph.ker_obstructions Γ.isConnected hu) fun _ _ _ _ _ _ =>
      tendsto_const_nhds, (TorusBundle.eulerClass_pi _ _).trans (Finset.prod_of_isEmpty _)⟩

end ToricMaps.NumberedGraph

end GromovWitten
