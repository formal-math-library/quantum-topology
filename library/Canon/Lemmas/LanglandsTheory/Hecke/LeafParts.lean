import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalValue

/-!
# The inputs of an output as parts of an operator

The part of an output at the start of an operator maps to the parts of its inputs, one for each, and
to the part at the end.  On positions the first maps are the projections, and the last one sends all
inputs to one position.

## Main definitions and results

* `LanglandsTheory.Hecke.leafPart`, `LanglandsTheory.Hecke.leafHom`: the inputs of an output.
* `LanglandsTheory.Hecke.leafHom_rho`, `LanglandsTheory.Hecke.map_pushHom_apply`: the maps of positions.
-/

universe w

open CategoryTheory MonoidalCategory SSet InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}

/-- A part whose level is the last one has one position. -/
theorem card_leaves_eq_one (x : SubOperation π σ) (h : x.level = x.last) : x.leaves.card = 1 := by
  obtain ⟨f, l, la, h₁, h₂, r⟩ := x
  obtain rfl : l = la := h
  refine Finset.card_eq_one.2 ⟨r, Finset.ext fun a => ?_⟩
  rw [SubOperation.mem_leaves, show σ.map (homOfLE h₂) = 𝟙 _ from σ.map_id _, positionMap_id]
  simp

/-- Going to the only position forgets the position. -/
theorem bind_eqToHom_one {m : ℕ} (h : m = 1) (v : Option (Fin m)) :
    v.bind (eqToHom (congrArg FinPtd.of.{w} h) : FinPtd.of m ⟶ FinPtd.of 1) =
      v.map fun _ => (0 : Fin 1) := by
  subst h
  rcases v with _ | j
  · rfl
  · exact congrArg some (Subsingleton.elim (α := Fin 1) j 0)

/-- A universal value over an identity is one over an identification of the positions. -/
theorem isUniversalValue_eqToHom {B E W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
    {p : E ⟶ B ⊗ NFin.{w}} {s : partPoints ω σ ⟶ E} {hs : IsCorrespondenceSection ω β p σ s}
    {x y : SubOperation π σ} {f : x ⟶ y} {c : FinPtd.{w}}
    (e : (SubOperation.toFinPtd σ).obj y = c) (h : IsUniversalValue hs f (𝟙 _)) :
    IsUniversalValue hs f (eqToHom e) := by
  subst e
  exact h

variable {ρ : ComposableArrows O 1} (c : Fin (π.obj (ρ.obj 1)).card)
  (i : Fin (startPart (π := π) c).leaves.card)

/-- The part at the start of one input of an output. -/
abbrev leafPart : SubOperation π ρ :=
  ⟨0, 0, 0, le_rfl, le_rfl, (startPart (π := π) c).leaves.orderEmbOfFin rfl i⟩

/-- The map to it. -/
def leafHom : startPart (π := π) c ⟶ leafPart c i :=
  ⟨le_rfl, le_rfl, Fin.zero_le _, (SubOperation.mem_leaves (x := startPart (π := π) c)).1
    (Finset.orderEmbOfFin_mem _ _ _)⟩

/-- The map of positions to one input is the projection to it. -/
theorem leafHom_rho :
    (SubOperation.toFinPtd ρ).map (leafHom c i) ≫
        eqToHom (congrArg FinPtd.of.{w} (card_leaves_eq_one (leafPart c i) rfl)) =
      FinPtd.rho.{w} _ i := by
  refine funext fun (j : Fin (startPart (π := π) c).leaves.card) => ?_
  refine (bind_eqToHom_one (card_leaves_eq_one (leafPart c i) rfl)
    (SubOperation.leavesMap (leafHom c i) j)).trans ?_
  rw [SubOperation.leavesMap, show ρ.map (homOfLE (leafHom c i).level_le) = 𝟙 _ from ρ.map_id _,
    positionMap_id, Option.bind_some]
  have hmem : ∀ a, a ∈ (leafPart c i).leaves ↔
      a = (startPart (π := π) c).leaves.orderEmbOfFin rfl i := fun a => by
    refine SubOperation.mem_leaves.trans ?_
    rw [show ρ.map (homOfLE (leafPart c i).le_last) = 𝟙 _ from ρ.map_id _, positionMap_id]
    exact Option.some_inj
  change _ = if j = i then some (0 : Fin 1) else none
  by_cases hj : j = i
  · rw [dif_pos ((hmem _).2 (congrArg _ hj)), if_pos hj, Option.map_some]
  · rw [dif_neg fun h => hj ((Finset.orderEmbOfFin _ rfl).injective ((hmem _).1 h)), if_neg hj,
      Option.map_none]

/-- Every input goes to the output at the end. -/
theorem map_pushHom_apply :
    ((SubOperation.toFinPtd ρ).map (pushHom c) ≫
        eqToHom (congrArg FinPtd.of.{w} (card_leaves_eq_one (endPart (π := π) c) rfl))) i =
      some (0 : Fin 1) := by
  refine (bind_eqToHom_one (card_leaves_eq_one (endPart (π := π) c) rfl)
    (SubOperation.leavesMap (pushHom c) i)).trans ?_
  have hc : c ∈ (endPart (π := π) c).leaves :=
    SubOperation.mem_leaves.2 (positionMap_map_self _ _)
  have hi : positionMap π (ρ.map (homOfLE (pushHom c).level_le))
      ((startPart (π := π) c).leaves.orderEmbOfFin rfl i) = some c :=
    SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem _ _ _)
  rw [SubOperation.leavesMap, hi, Option.bind_some, dif_pos hc, Option.map_some]

end LanglandsTheory.Hecke

end
