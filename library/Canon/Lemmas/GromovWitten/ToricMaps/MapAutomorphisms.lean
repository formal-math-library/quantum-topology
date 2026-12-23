/-
The automorphisms of the stable maps to a toric threefold that the torus fixes.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.GluingMap
import Canon.Lemmas.GromovWitten.ToricSpace.LineCharts

/-!
# The automorphisms of fixed maps

A stable map to a toric threefold that is put together along a graph has finitely many
automorphisms.  They consist of an automorphism of the graph that keeps the curves at the vertices,
of automorphisms of these curves, and of deck transformations of the covers.

## Main definitions

* `GromovWitten.ToricTriangulation.StableMap.automorphisms`

## Main results

* `GromovWitten.ToricTriangulation.MapGraph.isRenumbering_iff`: the renumberings that keep a graph.
* `GromovWitten.ToricMaps.NumberedGraph.card_automorphisms`: the number of automorphisms.
-/

open Function Set StableMappingClass.Moduli
open scoped OnePoint

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation}

namespace InteriorSide

variable {e e' : X.InteriorSide}

/-- Two invariant curves with a common point that is no fixed point are the same, up to the
direction. -/
theorem eq_or_eq_swap_of_line_eq {z w : OnePoint ℂ} (h : e.line z = e'.line w)
    (hz : e.line z ∉ range X.fixedPoint) : e' = e ∨ e' = e.swap := by
  have hw := h ▸ hz
  rw [line_mem_range_fixedPoint_iff, not_or] at hw
  have h0 : e'.source.1 = e.source.1 ∨ e'.source.1 = e.target.1 :=
    e.eq_source_or_eq_target (h ▸ e'.line_mem_source_iff.2 hw.2)
  have h1 : e'.target.1 = e.source.1 ∨ e'.target.1 = e.target.1 :=
    e.eq_source_or_eq_target (h ▸ e'.line_mem_target_iff.2 hw.1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) e'.source_ne_target
  · exact .inl (eq_of_line_eq h0.symm h1.symm h hz).symm
  · exact .inr (eq_of_line_eq (e := e.swap) h0.symm h1.symm ((e.line_swap z).trans h)
      ((e.line_swap z).symm ▸ hz)).symm
  · exact absurd (h0.trans h1.symm) e'.source_ne_target

/-- A side is determined by the parametrisation of its invariant curve. -/
theorem line_injective : Injective (line : X.InteriorSide → C(OnePoint ℂ, X.ComplexPoints)) := by
  intro e e' h
  have h1 : e.line ((1 : ℂ) : OnePoint ℂ) ∉ range X.fixedPoint := by
    rw [line_mem_range_fixedPoint_iff]
    simp
  refine eq_of_line_eq (injective_fixedPoint ?_) (injective_fixedPoint ?_)
    (DFunLike.congr_fun h _) h1
  · rw [← line_zero, ← line_zero, h]
  · rw [← line_infty, ← line_infty, h]

end InteriorSide

namespace MapGraph

open CurveGraph (Renumbering turnRound_true turnRound_turnRound)

variable {V E : Type} {n : ℕ} {Γ : X.MapGraph V E n}

/-- **The renumberings that keep a graph of maps** are those that keep the graph, the fixed points,
the invariant curves and the degrees. -/
theorem isRenumbering_iff {ρ : Renumbering V E V E} : IsRenumbering ρ Γ Γ ↔
    ρ.Keeps (fun v => X.fixedPoint (Γ.place v)) (fun k => (Γ.side k).line) Γ.degree ∧
      CurveGraph.IsRenumbering ρ Γ.toCurveGraph Γ.toCurveGraph := by
  constructor
  · refine fun hρ => ⟨⟨fun v => congrArg _ (hρ.place v), fun k z => ?_, hρ.degree⟩,
      hρ.toIsRenumbering⟩
    rw [hρ.side_edge]
    cases ρ.turned k
    · rfl
    · rw [turnRound_true, if_pos rfl, InteriorSide.line_swap]
  · rintro ⟨h, hρ⟩
    refine ⟨hρ, fun v => injective_fixedPoint (h.place v), fun k => ?_, h.degree⟩
    have hl := h.line k
    cases ht : ρ.turned k
    · rw [ht] at hl
      have h1 : Γ.side (ρ.edge k) = Γ.side k :=
        InteriorSide.line_injective (ContinuousMap.ext hl)
      rintro (_ | _)
      exacts [congrArg (fun e => e.1.1.2) h1, congrArg (fun e => e.1.2.2) h1]
    · rw [ht] at hl
      have h1 : (Γ.side (ρ.edge k)).swap = Γ.side k :=
        InteriorSide.line_injective (ContinuousMap.ext fun z => ((hl z).symm.trans
          ((InteriorSide.line_swap _ _).symm.trans
            (congrArg _ (turnRound_turnRound true z)))).symm)
      rintro (_ | _)
      exacts [congrArg (fun e => e.1.1.2) h1, congrArg (fun e => e.1.2.2) h1]

variable [DecidableEq V] {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
  {F : D.carrier → X.ComplexPoints} {i : ∀ v, (C v).carrier → D.carrier}
  {j : E → OnePoint ℂ → D.carrier}

/-- A map that is put together along a graph covers invariant curves. -/
theorem IsAssembly.coversLines (hA : Γ.IsAssembly C D F i j) :
    Γ.toCurveGraph.CoversLines i j F (fun v => X.fixedPoint (Γ.place v))
      (fun k => (Γ.side k).line) Γ.degree where
  curve := hA.apply_curve
  cover := hA.apply_cover
  pos := Γ.degree_pos
  injective k := (Γ.side k).injective_line
  line_endPoint k s := by
    cases s
    exacts [(Γ.side k).line_zero, (Γ.side k).line_infty]
  exists_eq k l z w hz _ h := by
    have hz' : (Γ.side k).line z ∉ range X.fixedPoint := by
      rw [InteriorSide.line_mem_range_fixedPoint_iff, not_or]
      exact ⟨hz false, hz true⟩
    obtain hl | hl := InteriorSide.eq_or_eq_swap_of_line_eq h hz' <;> rw [hl]
    exacts [⟨false, fun _ => rfl⟩, ⟨true, InteriorSide.line_swap _⟩]

end MapGraph

namespace StableMap

variable {g n : ℕ} {β : ℤ × ℤ →₀ ℤ} {f f' : X.StableMap g n β}

/-- The **automorphisms** of a stable map. -/
def automorphisms (f : X.StableMap g n β) : Subgroup (Equiv.Perm f.curve.carrier) :=
  CurveGraph.mapAutomorphisms f.curve f.toFun

theorem mem_automorphisms {σ : Equiv.Perm f.curve.carrier} :
    σ ∈ f.automorphisms ↔ ∃ H, IsIso f f H ∧ H.toEquiv = σ :=
  exists_congr fun _ => by rw [IsIso, and_assoc, and_assoc]

/-- Isomorphic stable maps have equally many automorphisms. -/
theorem card_automorphisms_eq (h : f.toModuli = f'.toModuli) :
    Nat.card f.automorphisms = Nat.card f'.automorphisms := by
  obtain ⟨e, he⟩ := toModuli_eq_iff.1 h
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv.permCongr fun σ => ?_)
  rw [mem_automorphisms, mem_automorphisms]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, he.symm.trans (ha.trans he), rfl⟩
  · rintro ⟨a, ha, hσ⟩
    refine ⟨_, he.trans (ha.trans he.symm), ?_⟩
    ext x
    simp [biholTrans, biholSymm, hσ, Equiv.permCongr_apply]

end StableMap

end GromovWitten.ToricTriangulation

namespace GromovWitten.ToricMaps.NumberedGraph

open ToricTriangulation.MapGraph (isRenumbering_iff)

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ} {Γ : NumberedGraph X g n β}
  {C : ∀ v, StableNodalCurve (Γ.graph.genus v) (Γ.graph.numPoints v)} {f : X.StableMap g n β}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin Γ.e → OnePoint ℂ → f.curve.carrier}

/-- **The number of automorphisms of a map that is put together along a graph.**  They consist of
an automorphism of the graph that keeps the curves, of automorphisms of the curves, and of deck
transformations of the covers. -/
theorem card_automorphisms (hA : Γ.graph.IsAssembly C f.curve f.toFun i j) :
    Nat.card f.automorphisms =
      Nat.card (MulAction.stabilizer Γ.automorphisms (fun v => .mk (C v) : Γ.Space)) *
        ((∏ k, Γ.graph.degree k) *
          ∏ v, Nat.card (StableMappingClass.Moduli.automorphisms (C v))) := by
  refine (hA.coversLines.card_mapAutomorphisms hA.toIsJoined Γ.exists_slotVertex_eq).trans ?_
  rw [mul_comm (∏ v, _)]
  congr 1
  refine Nat.card_congr (Equiv.trans (Equiv.subtypeEquivRight fun ρ => ?_)
    (Equiv.subtypeSubtypeEquivSubtypeExists (· ∈ Γ.automorphisms)
      fun ρ : Γ.automorphisms => ρ • (fun v => .mk (C v) : Γ.Space) = fun v => .mk (C v)).symm)
  exact ⟨fun ⟨hK, hρ, h⟩ => ⟨isRenumbering_iff.2 ⟨hK, hρ⟩, h⟩,
    fun ⟨hρ, h⟩ => ⟨(isRenumbering_iff.1 hρ).1, hρ.toIsRenumbering, h⟩⟩

end GromovWitten.ToricMaps.NumberedGraph
