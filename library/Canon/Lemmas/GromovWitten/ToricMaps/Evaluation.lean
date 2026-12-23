/-
The evaluation maps on the stable maps to a toric threefold.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.Assembly
import Canon.Lemmas.GromovWitten.ToricMaps.StableMap

/-!
# Evaluation maps

The evaluation map at the `k`-th marked point sends a stable map to the image of this point.  If the
torus fixes the stable map, then this is the fixed point of a triangle, which the graph of the map
records.

## Main definitions

* `GromovWitten.ToricTriangulation.StableMap.Moduli.evaluation`

## Main results

* `GromovWitten.ToricTriangulation.StableMap.Moduli.evaluation_smul`: the evaluation maps are
  equivariant.
* `GromovWitten.ToricTriangulation.MapGraph.IsAssembly.apply_mark`: their values on assembled maps.
-/

open StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ}

namespace StableMap

/-- The **evaluation map** at the `k`-th marked point. -/
def Moduli.evaluation (k : Fin n) : Moduli X g n β → X.ComplexPoints :=
  Quotient.lift (fun f => f.toFun (f.curve.mark k)) fun f f' ⟨e, h⟩ => by rw [← h.2.1, h.2.2]

@[simp]
theorem evaluation_toModuli (f : X.StableMap g n β) (k : Fin n) :
    f.toModuli.evaluation k = f.toFun (f.curve.mark k) :=
  rfl

/-- The evaluation maps are equivariant. -/
theorem Moduli.evaluation_smul (s : X.volumeTorus) (x : Moduli X g n β) (k : Fin n) :
    (s • x).evaluation k = s • x.evaluation k :=
  Quotient.inductionOn x fun _ => rfl

end StableMap

/-- **The image of a marked point** under an assembled map is the fixed point at its vertex. -/
theorem MapGraph.IsAssembly.apply_mark {V E : Type} [DecidableEq V] {Γ : X.MapGraph V E n}
    {C : ∀ v, StableNodalCurve (Γ.genus v) (Γ.numPoints v)} {D : NodalCurve n}
    {F : D.carrier → X.ComplexPoints} {i : ∀ v, (C v).carrier → D.carrier}
    {j : E → OnePoint ℂ → D.carrier} (hA : Γ.IsAssembly C D F i j)
    (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) (k : Fin n) :
    F (D.mark k) = X.fixedPoint (Γ.place (Γ.mark k)) := by
  by_cases hk : Γ.IsPoint (Γ.mark k)
  · obtain ⟨s, hs⟩ := hp _ hk
    rw [hA.mark_cover k s hs.symm (hs ▸ hk), hA.apply_cover, coverMap_endPoint, ← hs]
    rfl
  · exact (congrArg F (hA.mark_curve _ ⟨Γ.toCurveGraph.place (.inr k), CurveGraph.place_lt hk⟩ k hk
      (Γ.getElem?_place _))).trans (hA.apply_curve _ hk _)

end GromovWitten.ToricTriangulation
