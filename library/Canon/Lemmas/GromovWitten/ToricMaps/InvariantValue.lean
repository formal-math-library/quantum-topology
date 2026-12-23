/-
The values of the invariants of a toric Calabi-Yau threefold.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.GromovWitten.ToricMaps.GenericWeights
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.ParameterValue
import Canon.Lemmas.TopologicalVertex.Gluing.Effective

/-!
# The values of the invariants

The descendant invariants of a toric threefold are rational functions of the two parameters of the
torus that fixes the volume form.  At values of the parameters that are linearly independent over
`ℚ` they are defined, and they have the equivariant integrals as values.

## Main results

* `GromovWitten.ToricTriangulation.finite_localizationGraph`: there are finitely many graphs of a
  genus and a class.
* `GromovWitten.ToricTriangulation.hasValue_fixedIntegral`: the values of the invariants.
-/

open Finset FurtherNotions FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {s : Fin 2 → ℂ}

/-- The weights of the torus that fixes the volume form. -/
theorem hasValue_tangentWeight (s : Fin 2 → ℂ) (σ : Fin X.numTriangles) (i : Fin 3) :
    HasValue s (X.tangentWeight σ i) (X.torusWeight ![s 0, s 1, 0] σ i) := by
  have hp (j) : HasValue s (equivariantParameter j) (s j) := by
    simpa [equivariantParameter] using HasValue.polynomial (s := s) (MvPolynomial.X j)
  have hi (k : ℤ) : HasValue s k k := intCast_mem (valueRing s) k
  have h := ((hi (X.vertex σ (i + 1) - X.vertex σ i).1).mul (hp 1)).sub
    ((hi (X.vertex σ (i + 1) - X.vertex σ i).2).mul (hp 0))
  refine (congrArg (HasValue s _) ?_).mp h
  simp [torusWeight_eq]

namespace LocalizationGraph

variable (Γ : X.LocalizationGraph)

/-- **The value of the term of a graph** is the integral over the fixed maps with this graph. -/
theorem hasValue_term (hs : LinearIndependent ℚ s) (a : Fin Γ.numVertices → List ℕ) :
    HasValue s (Γ.term fun v => a v) (Γ.fixedIntegral (X.torusWeight ![s 0, s 1, 0]) a) := by
  have hu := X.isGeneric_of_linearIndependent hs
  have hw := hasValue_tangentWeight (X := X) s
  have hd (e) : (Γ.degree e : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos e).ne'
  have hk (σ) {i j : Fin 3} (hij : i ≠ j) (k d : ℕ) : X.torusWeight ![s 0, s 1, 0] σ i -
      k * X.torusWeight ![s 0, s 1, 0] σ j / d ≠ 0 := by
    simpa [mul_div_assoc] using hu.sub_mul_div_ne_zero σ hij k d
  rw [Γ.fixedIntegral_eq_graphTerm (fun _ _ => hu.torusWeight_ne_zero _ _)
    fun e i hi k _ => hu.sub_mul_div_ne_zero _ (by simpa using hi) k _]
  refine .div (.mul (.prod fun e _ => .edgeContribution (hw _ _) (hw _ _) (hw _ _)
    (hu.torusWeight_ne_zero _ _) (Γ.degree_pos e) (fun j _ => hk _ (by simp) j _)
      fun j _ => hk _ (by simp) j _) (.prod fun v _ => .markedVertexContribution _ (hw _)
        (hu.torusWeight_ne_zero _) (fun j => .div (hw _ _) (.natCast _) (hd _))
          (fun j => div_ne_zero (hu.torusWeight_ne_zero _ _) (hd _)) (fun _ hm => ?_) _))
    (.natCast _) (Nat.cast_ne_zero.2 (by positivity))
  rw [← (finCongr hm).symm.sum_comp, Fin.sum_univ_two]
  exact hu.div_add_div_ne_zero _ _ _ (Γ.degree_pos _) (Γ.degree_pos _)

/-- The class of a graph bounds the degrees of its edges. -/
theorem sum_degree_le : ((∑ e, Γ.degree e : ℕ) : ℤ) ≤ X.curveDegree Γ.curveClass := by
  rw [curveClass, map_sum, Nat.cast_sum]
  refine sum_le_sum fun e _ => ?_
  rw [map_nsmul, nsmul_eq_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (X.curveDegree_pos _)

end LocalizationGraph

/-- **Finitely many graphs** have a given genus and a given class. -/
instance finite_localizationGraph (g : ℕ) (β : ℤ × ℤ →₀ ℤ) :
    Finite {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β} := by
  let B := (X.curveDegree β).toNat
  let D := Σ (V : Fin (2 * B + 1)) (E : Fin (B + 1)), (Fin V → Fin X.numTriangles) ×
    (Fin V → Fin (g + 2 * B + 1)) × (Fin E → Bool → Fin V) × (Fin E → Bool → Fin 3) ×
      (Fin E → Fin (B + 1))
  refine .of_surjective (fun p : {p : D // ∃ h1 h2 h3 h4 h5,
    let Γ : X.LocalizationGraph := ⟨p.1, p.2.1, p.2.2.1, fun v => p.2.2.2.1 v, p.2.2.2.2.1,
      p.2.2.2.2.2.1, fun e => p.2.2.2.2.2.2 e, h1, h2, h3, h4, h5⟩
    Γ.totalGenus = g ∧ Γ.curveClass = β} =>
      ⟨_, p.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec⟩) ?_
  rintro ⟨Γ, hg, rfl⟩
  have h1 := Γ.sum_degree_le
  have h2 : Γ.numEdges ≤ ∑ e, Γ.degree e := by
    simpa using card_nsmul_le_sum univ Γ.degree 1 fun e _ => Γ.degree_pos e
  have h3 : Γ.numVertices ≤ 2 * Γ.numEdges := by
    simpa [mul_comm] using Fintype.card_le_of_surjective
      (fun p : Fin Γ.numEdges × Bool => Γ.endVertex p.1 p.2) fun v =>
        (Γ.exists_edge v).elim fun e h => h.elim fun b hb => ⟨(e, b), hb⟩
  have h4 (e) := single_le_sum (fun e _ => Nat.zero_le (Γ.degree e)) (mem_univ e)
  have h5 (v) := single_le_sum (fun v _ => Nat.zero_le (Γ.genus v)) (mem_univ v)
  rw [LocalizationGraph.totalGenus] at hg
  exact ⟨⟨⟨⟨Γ.numVertices, by omega⟩, ⟨Γ.numEdges, by omega⟩, Γ.place,
    fun v => ⟨Γ.genus v, by have := h5 v; omega⟩, Γ.endVertex, Γ.endAxis,
      fun e => ⟨Γ.degree e, by have := h4 e; omega⟩⟩,
        Γ.degree_pos, Γ.adjacent, Γ.connected, Γ.exists_edge, Γ.numEdges_pos, hg, rfl⟩, rfl⟩

/-- **The value of a descendant invariant** is the equivariant integral over the fixed maps, at
values of the two parameters that are linearly independent over the rational numbers. -/
theorem hasValue_fixedIntegral (hs : LinearIndependent ℚ s) (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {n : ℕ}
    (a : Fin n → ℕ) {γ : Fin n → Fin X.numTriangles → ℂ}
    {δ : Fin n → Fin X.numTriangles → EquivariantField} (hδ : ∀ k σ, HasValue s (δ k σ) (γ k σ)) :
    HasValue s (X.descendantInvariant g β a δ) (X.fixedIntegral ![s 0, s 1, 0] g β a γ) := by
  have hu := X.isGeneric_of_linearIndependent hs
  rw [descendantInvariant_eq, fixedIntegral]
  split_ifs
  · refine .sum fun σ _ => .mul (.prod fun j _ => hδ j σ) ?_
    rw [FixedLocus.integral_constant, Fin.univ_val_map]
    exact .markedVertexContribution _ (hasValue_tangentWeight s σ) (hu.torusWeight_ne_zero σ)
      (fun j => j.elim0) (fun j => j.elim0) (fun _ h => absurd h (by decide)) _
  · have := Fintype.ofFinite {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β}
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact .sum fun Γ _ => .sum fun p _ => .mul (.prod fun j _ => hδ _ _) (Γ.1.hasValue_term hs _)

end GromovWitten.ToricTriangulation
