/-
The fixed maps to a toric threefold with a numbered graph are a product of moduli spaces.
-/
import Canon.Lemmas.GromovWitten.ToricMaps.NumberedGraph
import Canon.Lemmas.GromovWitten.ToricMaps.SameMap

/-!
# The gluing map of a numbered graph

The stable maps to a toric threefold that are put together along a numbered graph are given, up to
isomorphism, by the isomorphism classes of the curves at its vertices.

## Main definitions

* `GromovWitten.ToricMaps.NumberedGraph.glueMap`: the fixed map with given curves at the vertices.

## Main results

* `GromovWitten.ToricMaps.NumberedGraph.glueMap_mk`
* `GromovWitten.ToricMaps.NumberedGraph.glueMap_eq_glueMap_iff`: when two families of curves give
  the same map.
-/

open StableMappingClass.Moduli
open scoped OnePoint

noncomputable section

namespace GromovWitten.ToricMaps.NumberedGraph

open FixedMaps (relabelModuli relabelModuli_mk_eq_iff)
open StableNodalCurve (Moduli)
open ToricTriangulation (StableMap)
open ToricTriangulation.MapGraph (IsRenumbering)

variable {X : ToricTriangulation} {g n : ℕ} {β : ℤ × ℤ →₀ ℤ} (Γ : NumberedGraph X g n β)

/-- **Stable curves at the vertices** of a numbered graph are put together to a stable map. -/
theorem exists_isAssembly (C : ∀ v, StableNodalCurve (Γ.graph.genus v) (Γ.graph.numPoints v)) :
    ∃ (f : X.StableMap g n β) (i : ∀ v, (C v).carrier → f.curve.carrier)
      (j : Fin Γ.e → OnePoint ℂ → f.curve.carrier), Γ.graph.IsAssembly C f.curve f.toFun i j := by
  have : Nonempty (Fin Γ.a) := ⟨⟨0, Γ.pos⟩⟩
  have h := Γ.graph.exists_isAssembly Γ.isConnected Γ.exists_slotVertex_eq
    (by simpa using Γ.genus_eq) C
  rwa [Γ.curveClass_eq] at h

/-- The **gluing map** of a numbered graph: the isomorphism class of the fixed map with given
isomorphism classes of curves at the vertices. -/
def glueMap (x : Γ.Space) : X.fixedLocus g n β :=
  have hA := Γ.exists_isAssembly fun v => (x v).out
  ⟨hA.choose.toModuli,
    hA.choose_spec.choose_spec.choose_spec.toModuli_mem_fixedLocus Γ.exists_slotVertex_eq⟩

variable {Γ} {Γ' : NumberedGraph X g n β}
  {C : ∀ v, StableNodalCurve (Γ.graph.genus v) (Γ.graph.numPoints v)} {f : X.StableMap g n β}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin Γ.e → OnePoint ℂ → f.curve.carrier}

/-- The gluing map glues. -/
theorem glueMap_mk (hA : Γ.graph.IsAssembly C f.curve f.toFun i j) :
    (Γ.glueMap fun v => .mk (C v)).1 = f.toModuli := by
  obtain ⟨i', j', hA'⟩ := (Γ.exists_isAssembly fun v => (Moduli.mk (C v)).out).choose_spec
  choose φ hφ using fun v => mk_eq_mk_iff.1 (Quot.out_eq (Moduli.mk (C v)))
  obtain ⟨H, h1, h2, -, -, h3⟩ := hA'.exists_isIso hA Γ.exists_slotVertex_eq
    (φ := fun v => (φ v).toEquiv) (fun v _ => ⟨φ v, hφ v, rfl⟩) (s := 1) (r := 1) (by simp)
  exact StableMap.toModuli_eq_iff.2 ⟨H, h1, h2, fun x => (h3 x).trans (one_smul _ _)⟩

theorem exists_mk_eq (x : Γ.Space) :
    ∃ C : ∀ v, StableNodalCurve (Γ.graph.genus v) (Γ.graph.numPoints v),
      (fun v => Moduli.mk (C v)) = x :=
  ⟨fun v => (x v).out, funext fun v => Quot.out_eq (x v)⟩

/-- The same map is glued from curves with new numbers. -/
theorem glueMap_homeomorph {ρ} (hρ : IsRenumbering ρ Γ.graph Γ'.graph) (x : Γ.Space) :
    Γ'.glueMap (hρ.homeomorph x) = Γ.glueMap x := by
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨C', hC'⟩ := exists_mk_eq (hρ.homeomorph fun v => .mk (C v))
  obtain ⟨f, i, j, hA⟩ := Γ'.exists_isAssembly C'
  choose φ hφ using fun v => (relabelModuli_mk_eq_iff _ _).1
    ((hρ.homeomorph_apply _ v).symm.trans (congrFun hC' (ρ.vertex v)).symm)
  rw [← hC']
  exact Subtype.ext ((glueMap_mk hA).trans (glueMap_mk (hρ.isAssembly hA fun v _ =>
    ⟨φ v, (hφ v).1, (hφ v).2, rfl⟩)).symm)

/-- **Two families of curves are glued to the same map** exactly when a renumbering carries one to
the other. -/
theorem glueMap_eq_glueMap_iff {x : Γ.Space} {x' : Γ'.Space} : Γ.glueMap x = Γ'.glueMap x' ↔
    ∃ ρ, ∃ h : IsRenumbering ρ Γ.graph Γ'.graph, h.homeomorph x = x' := by
  refine ⟨fun hx => ?_, fun ⟨ρ, hρ, hx⟩ => hx ▸ (glueMap_homeomorph hρ x).symm⟩
  obtain ⟨C, rfl⟩ := exists_mk_eq x
  obtain ⟨C', rfl⟩ := exists_mk_eq x'
  obtain ⟨f, i, j, hA⟩ := Γ.exists_isAssembly C
  obtain ⟨f', i', j', hA'⟩ := Γ'.exists_isAssembly C'
  obtain ⟨H, hn, hm, hH⟩ := StableMap.toModuli_eq_iff.1
    ((glueMap_mk hA).symm.trans ((congrArg Subtype.val hx).trans (glueMap_mk hA')))
  obtain ⟨ρ, hρ, -, hφ⟩ := (hA.map hn hm hH).exists_isRenumbering hA' Γ.exists_slotVertex_eq
    Γ'.exists_slotVertex_eq
  refine ⟨ρ, hρ, funext (ρ.vertex.surjective.forall.2 fun v => ?_)⟩
  rw [hρ.homeomorph_apply]
  by_cases hv : Γ.graph.IsPoint v
  · have := CurveGraph.subsingleton_moduli hv (Γ.genus_eq_zero hv)
    exact (relabelModuli (hρ.genus v).symm (hρ.label v)).symm.injective.subsingleton.elim _ _
  · obtain ⟨φ, -, h⟩ := hφ v hv
    exact (relabelModuli_mk_eq_iff _ _).2 ⟨φ, h⟩

end GromovWitten.ToricMaps.NumberedGraph
