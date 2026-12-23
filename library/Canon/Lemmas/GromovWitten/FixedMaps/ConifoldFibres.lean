/-
The cohomology of the pulled back tangent bundle of the resolved conifold.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.NaturalSum
import Canon.Lemmas.GromovWitten.FixedMaps.NormalBundle
import Canon.Lemmas.GromovWitten.FixedMaps.NormalFibres
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionLimit

/-!
# The tangent bundle of the resolved conifold on the fixed maps

The tangent bundle of the resolved conifold `X` is the sum of the line bundles `O(2)`, `O(-1)` and
`O(-1)` on the sphere.  So the cohomology of its pull backs by the fixed stable maps with a numbered
graph forms torus bundles.

## Main results

* `GromovWitten.FixedMaps.hasFibres_conifoldSections`
* `GromovWitten.FixedMaps.hasFibres_conifoldObstructions`
-/

open Filter GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

/-- The spaces **`H⁰(C, f^*TX)`**, where the torus acts on the tangent space of `X` at `0` with the
weights `α`, of which `t` is that of the sphere. -/
def NaturalRepresentation.tangentSections (t : ℂ) (α : Fin 3 → ℂ) : NaturalRepresentation Γ m :=
  .pi fun i => .sections Γ m t (α i) (lineDegree i)

/-- The spaces **`H¹(C, f^*TX)`**. -/
def NaturalRepresentation.tangentObstructions (t : ℂ) (α : Fin 3 → ℂ) :
    NaturalRepresentation Γ m :=
  .pi fun i => .obstructions Γ m t (α i) (lineDegree i)

/-- **The spaces `H⁰(C, f^*TX)`** are the fibres of `conifoldSections`. -/
theorem hasFibres_conifoldSections (t : ℂ) (α : Fin 3 → ℂ) :
    (conifoldSections Γ m t α).HasFibres (.tangentSections Γ m t α) := by
  have h0 (i : Fin 3) (hi : ¬ (e = 0 ∨ 0 < lineDegree i)) (A : AssembledMap Γ m) :
      lineSections A.map.curve.node A.map.toFun (lineDegree i) = ⊥ := by
    obtain ⟨he, hi⟩ := not_or.1 hi
    refine A.isAssembly.lineSections_eq_bot ?_ ⟨0, Nat.pos_of_ne_zero he⟩
    revert hi
    fin_cases i <;> decide
  refine TorusBundle.HasFibres.pi_subtype (p := fun i : Fin 3 => e = 0 ∨ 0 < lineDegree i)
    (fun i => hasFibres_sectionBundle Γ m i.2 t (α i)) (fun i hi A => ?_) fun i hi A D h b y => ?_
  · exact Submodule.subsingleton_iff_eq_bot.2 (h0 i hi A)
  · exact tendsto_const_nhds

/-- **The spaces `H¹(C, f^*TX)`** are the fibres of `conifoldObstructions`. -/
theorem hasFibres_conifoldObstructions {t : ℂ} {α : Fin 3 → ℂ} (hα : α 0 = t) :
    (conifoldObstructions Γ m t α).HasFibres (.tangentObstructions Γ m t α) := by
  subst hα
  have h1 (w : ℂ) := hasFibres_obstructionBundle Γ m (l := -1) (.inr (by decide)) (α 0) w
  refine ((hasFibres_tangentObstruction Γ m (α 0)).sum ((h1 (α 1)).sum (h1 (α 2)))).congr (fun A =>
    { toFun := fun x => (x 0, x 1, x 2)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun x => fun
        | 0 => x.1
        | 1 => x.2.1
        | 2 => x.2.2
      left_inv := fun x => funext fun i => by fin_cases i <;> rfl
      right_inv := fun x => rfl }) (fun A x => rfl) (fun I x => rfl) fun x x₀ => ?_
  exact ⟨fun hx => ⟨hx 0, hx 1, hx 2⟩, fun hx i => by
    fin_cases i
    exacts [hx.1, hx.2.1, hx.2.2]⟩

end GromovWitten.FixedMaps
