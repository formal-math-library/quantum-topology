/-
The fixed maps with a numbered graph are a product of moduli spaces.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Existence

/-!
# The gluing map of a numbered graph

The stable maps that are put together along a numbered graph are given, up to isomorphism, by the
isomorphism classes of the curves at its vertices.

## Main definitions

* `GromovWitten.FixedMaps.numPoints`: the number of marked points of the curve at a vertex.
* `GromovWitten.FixedMaps.glueMap`: the fixed map with given curves at the vertices.

## Main results

* `GromovWitten.FixedMaps.glueMap_mk`
-/

open Function Set GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

/-- The number of marked points of the curve at a vertex.  For a vertex that is a point a sphere
with three marked points is taken, which has no moduli. -/
def numPoints (v : Fin a ⊕ Fin b) : ℕ :=
  if IsPoint Γ m v then 3 else (slots Γ m v).length

variable {Γ m}

/-- The **gluing map** of a numbered graph: the isomorphism class of the fixed map with given
isomorphism classes of curves at the vertices. -/
def glueMap (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
    (x : ∀ v, StableNodalCurve.Moduli (Γ.genus v) (numPoints Γ m v)) : fixedLocus g (h + n) d :=
  have hA := exists_isAssembly (N := numPoints Γ m) (fun _ hv => (if_neg hv).symm) hpt
    fun v => (x v).out
  ⟨hA.choose.toModuli, hA.choose_spec.choose_spec.choose_spec.toModuli_mem_fixedLocus⟩

/-- The gluing map glues. -/
theorem glueMap_mk (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
    {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)} {f : StableMap g (h + n) d}
    {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
    (hA : IsAssembly Γ m C f i j) :
    (glueMap hpt fun v => .mk (C v) : StableMap.Moduli g (h + n) d) = f.toModuli := by
  have h := exists_isAssembly (N := numPoints Γ m) (fun _ hv => (if_neg hv).symm) hpt
    fun v => (StableNodalCurve.Moduli.mk (C v)).out
  obtain ⟨i', j', hA'⟩ := h.choose_spec
  choose φ hφ using fun v => mk_eq_mk_iff.1 (Quot.out_eq (StableNodalCurve.Moduli.mk (C v)))
  obtain ⟨H, hH, -⟩ := hA'.exists_isIso hA (φ := fun v => (φ v).toEquiv) fun v _ =>
    ⟨φ v, hφ v, rfl⟩
  exact StableMap.toModuli_eq_iff.2 ⟨H, hH⟩

end GromovWitten.FixedMaps
