/-
The localisation graphs of the resolved conifold from bipartite graphs.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.MarkedGraphs
import Canon.Lemmas.Homfly.FangZong.VertexWeights
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.ParameterValue
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldGraph
import Canon.Lemmas.TopologicalVertex.Gluing.GraphTranslation

/-!
# Localisation graphs of the resolved conifold

The two-torus of the resolved conifold contains the circle of the brane, and both have the same two
fixed points and the same invariant line.  A bipartite graph of the circle with a numbering of its
vertices and a direction of each edge is a decorated localisation graph of the resolved conifold,
and its term has the weight of the bipartite graph as its value at the weights of the circle.

## Main definitions

* `FurtherNotions.TorusKnotBrane.toricGraph`: the decorated localisation graph.

## Main results

* `FurtherNotions.TorusKnotBrane.hasValue_tangentWeight`: the weights of the circle.
* `FurtherNotions.TorusKnotBrane.hasValue_markedTerm`: the value of the term of a graph.
-/

noncomputable section

open Finset GromovWitten GromovWitten.TorusKnotBrane FurtherTheory.TorusKnotBrane
open GromovWitten.ToricTriangulation

namespace FurtherNotions.TorusKnotBrane

variable {K : Type*} [Field K] [Algebra ℚ K] {P Q g d a b e V : ℕ} {v : K}

/-- The triangle of a fixed point. -/
abbrev triangle (α : Fin 2) : Fin resolvedConifold.numTriangles := α

/-- The numbers in `tangentWeights` of the three axes at a triangle. -/
def axis (α : Fin 2) : Equiv.Perm (Fin 3) :=
  if α = 0 then Equiv.addRight 2 else Equiv.subLeft 1

/-- The values of the two equivariant parameters on the circle. -/
abbrev circlePoint (P Q : ℕ) (v : K) : Fin 2 → K := ![(P : K) * v, (Q : K) * v]

/-- The weights of the circle are not zero. -/
theorem weightsAt_ne_zero (hP : 0 < P) (hQ : 0 < Q) (hv : v ≠ 0) (α : Fin 2) (i : Fin 3) :
    weightsAt P Q v α i ≠ 0 :=
  smul_ne_zero (tangentWeights_ne_zero hP hQ α i) hv

/-- **The weights of the circle** are the values of those of the two-torus. -/
theorem hasValue_tangentWeight (P Q : ℕ) (v : K) (α : Fin 2) (i : Fin 3) :
    HasValue (circlePoint P Q v) (resolvedConifold.tangentWeight (triangle α) i)
      (weightsAt P Q v α (axis α i)) := by
  have : CharZero K := algebraRat.charZero K
  have hp : ∀ j, HasValue (circlePoint P Q v) (equivariantParameter j) (circlePoint P Q v j) :=
    fun j => by
      simpa [equivariantParameter] using
        HasValue.polynomial (s := circlePoint P Q v) (MvPolynomial.X j)
  have hi : ∀ k : ℤ, HasValue (circlePoint P Q v) (k : EquivariantField) k := fun k =>
    intCast_mem (valueRing _) k
  have h := ((hi (resolvedConifold.vertex (triangle α) (i + 1) -
    resolvedConifold.vertex (triangle α) i).1).mul (hp 1)).sub
    ((hi (resolvedConifold.vertex (triangle α) (i + 1) -
      resolvedConifold.vertex (triangle α) i).2).mul (hp 0))
  refine (congrArg (HasValue _ _) ?_).mp h
  fin_cases α <;> fin_cases i <;>
    simp [resolvedConifold, conifoldVertex, tangentWeights, axis, Algebra.smul_def] <;> ring

/-- A vertex does not see the order of the weights. -/
theorem markedVertexContribution_comp_perm (h : ℕ) (w : Fin 3 → K) (π : Equiv.Perm (Fin 3)) {m : ℕ}
    (z : Fin m → K) (c : Multiset ℕ) :
    markedVertexContribution h (fun i => w (π i)) z c = markedVertexContribution h w z c := by
  simp only [markedVertexContribution, vertexContribution, Equiv.prod_comp π w,
    Equiv.prod_comp π fun i => dualHodgePolynomial h (w i)]

/-! ### The ends of the edges -/

/-- The ends of an edge, the one at `p₀` for `false`. -/
def endOf (Γ : FixedGraph g d 0 a b e) (i : Fin e) : Bool → Fin a ⊕ Fin b
  | false => Sum.inl (Γ.ends i).1
  | true => Sum.inr (Γ.ends i).2

/-- The side of the edges on which a vertex lies. -/
def endBit : Fin a ⊕ Fin b → Bool := Sum.elim (fun _ => false) fun _ => true

/-- An edge ends at a vertex on its side. -/
theorem eq_endBit (Γ : FixedGraph g d 0 a b e) {u : Fin a ⊕ Fin b} {i : Fin e} {β : Bool}
    (h : endOf Γ i β = u) : β = endBit u := by
  subst h
  cases β <;> rfl

/-- Every vertex of a graph with edges is the end of one. -/
theorem exists_endOf (Γ : FixedGraph g d 0 a b e) (he : 0 < e) (u : Fin a ⊕ Fin b) :
    ∃ i β, endOf Γ i β = u := by
  by_contra h
  push Not at h
  have h1 := eq_of_no_edge Γ (u := u) fun i => ⟨h i false, h i true⟩
  exact h ⟨0, he⟩ false (h1 _)

/-- The factor of a vertex by the edges that end there. -/
theorem vertexFactor_eq_flagVertex (w : Fin 2 → Fin 3 → K) (z : Fin 0 → K)
    (Γ : FixedGraph g d 0 a b e) (u : Fin a ⊕ Fin b) (c : Multiset ℕ) :
    vertexFactor w z Γ u c = flagVertex w (vertexPlace u) (Γ.genus u)
      (fun i : {i // endOf Γ i (endBit u) = u} => w (vertexPlace u) 0 / (Γ.degree i : ℕ)) c := by
  rcases u with v | v
  · let f : {i // endOf Γ i false = Sum.inl v} ≃ {j // Γ.leg j = v} ⊕ {i // (Γ.ends i).1 = v} :=
      (Equiv.subtypeEquivRight fun i => by simp [endOf]).trans (Equiv.emptySum _ _).symm
    rw [vertexFactor]
    exact flagVertex_congr w 0 _ f (fun i => rfl) c
  · let f : {i // endOf Γ i true = Sum.inr v} ≃ {i // (Γ.ends i).2 = v} :=
      Equiv.subtypeEquivRight fun i => by simp [endOf]
    rw [vertexFactor]
    exact flagVertex_congr w 1 _ f (fun i => rfl) c

/-! ### The localisation graph -/

/-- **The decorated localisation graph** of a bipartite graph, for a numbering of its vertices and a
direction of each edge. -/
abbrev toricGraph (φ : Fin a ⊕ Fin b ≃ Fin V) (Γ : FixedGraph g d 0 a b e) (he : 0 < e)
    (o : Fin e → Bool) : resolvedConifold.LocalizationGraph where
  numVertices := V
  numEdges := e
  place v := triangle (vertexPlace (φ.symm v))
  genus v := Γ.genus (φ.symm v)
  endVertex i β := φ (endOf Γ i (β ^^ o i))
  endAxis _ _ := 1
  degree i := Γ.degree i
  degree_pos := Γ.degree_pos
  adjacent i := by
    simp only [Equiv.symm_apply_apply]
    cases o i
    · exact conifoldCurve.2
    · exact conifoldCurve.swap.2
  connected v w := by
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).1
      (Γ.connected.preconnected (φ.symm v) (φ.symm w))
    suffices H : ∀ u, Relation.ReflTransGen (incidenceGraph Γ.ends).Adj (φ.symm v) u →
        Relation.EqvGen (fun x y => ∃ i, φ (endOf Γ i (false ^^ o i)) = x ∧
          φ (endOf Γ i (true ^^ o i)) = y) v (φ u) by
      simpa using H _ h
    intro u hu
    induction hu with
    | refl => simpa using Relation.EqvGen.refl v
    | @tail x y _ hxy ih =>
      refine ih.trans _ _ _ ?_
      simp only [incidenceGraph, SimpleGraph.fromRel_adj] at hxy
      have key : ∀ i, Relation.EqvGen (fun x y => ∃ i, φ (endOf Γ i (false ^^ o i)) = x ∧
          φ (endOf Γ i (true ^^ o i)) = y) (φ (endOf Γ i false)) (φ (endOf Γ i true)) := fun i => by
        have := Relation.EqvGen.rel (r := fun x y => ∃ i, φ (endOf Γ i (false ^^ o i)) = x ∧
          φ (endOf Γ i (true ^^ o i)) = y) _ _ ⟨i, rfl, rfl⟩
        revert this
        cases o i
        · exact id
        · exact fun h => h.symm
      obtain ⟨-, ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩⟩ := hxy
      · exact key i
      · exact (key i).symm
  exists_edge v := by
    obtain ⟨i, β, h⟩ := exists_endOf Γ he (φ.symm v)
    refine ⟨i, β ^^ o i, ?_⟩
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, h, Equiv.apply_symm_apply]
  numEdges_pos := he

variable (φ : Fin a ⊕ Fin b ≃ Fin V) (Γ : FixedGraph g d 0 a b e) (he : 0 < e) (o : Fin e → Bool)

/-- The genus and the class of the graph. -/
theorem totalGenus_and_curveClass_toricGraph : (toricGraph φ Γ he o).totalGenus = g ∧
    (toricGraph φ Γ he o).curveClass = conifoldClass d := by
  constructor
  · have h1 := φ.symm.sum_comp fun u => (Γ.genus u : ℕ)
    have h2 := Γ.genus_eq
    have h3 : a + b = V := by simpa using Fintype.card_congr φ
    change (∑ v, (Γ.genus (φ.symm v) : ℕ)) + e + 1 - V = g
    omega
  · simp only [LocalizationGraph.curveClass, GopakumarVafa.curveClass_conifold, ← sum_smul]
    exact congrArg (· • curveClass conifoldCurve) Γ.degree_sum

/-- The side of an edge. -/
theorem side_toricGraph (i : Fin e) :
    (toricGraph φ Γ he o).side i = cond (o i) conifoldCurve.swap conifoldCurve := by
  refine InteriorSide.ext_source (Prod.ext ?_ ?_)
  · change triangle (vertexPlace (φ.symm (φ (endOf Γ i (false ^^ o i))))) = _
    rw [Equiv.symm_apply_apply]
    cases o i <;> rfl
  · change 1 = _
    cases o i <;> rfl

/-- The flags at a vertex are the edges that end there. -/
theorem exists_flagsEquiv (v : Fin V) :
    ∃ f : Fin ((toricGraph φ Γ he o).flags v).length ≃
        {i // endOf Γ i (endBit (φ.symm v)) = φ.symm v},
      ∀ j, (f j : Fin e) = (((toricGraph φ Γ he o).flags v).get j).1 := by
  have hmem : ∀ h : Fin e × Bool, h ∈ (toricGraph φ Γ he o).flags v ↔
      endOf Γ h.1 (h.2 ^^ o h.1) = φ.symm v := by
    rintro ⟨i, β⟩
    cases β <;> simp [LocalizationGraph.flags, Equiv.eq_symm_apply]
  have hnd : ((toricGraph φ Γ he o).flags v).Nodup :=
    .filter _ (List.nodup_flatMap.2 ⟨fun e _ => by simp,
      (List.nodup_finRange _).imp fun hne => by simp [List.disjoint_left, hne]⟩)
  refine ⟨(hnd.getEquiv _).trans
    { toFun := fun x => ⟨x.1.1, ?_⟩
      invFun := fun i => ⟨(i.1, endBit (φ.symm v) ^^ o i), (hmem _).2 (by simpa using i.2)⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl ?_)
      right_inv := fun i => rfl }, fun j => rfl⟩
  · rw [← eq_endBit Γ ((hmem _).1 x.2)]
    exact (hmem _).1 x.2
  · change (endBit (φ.symm v) ^^ o x.1.1) = x.1.2
    rw [← eq_endBit Γ ((hmem _).1 x.2), Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-! ### The values -/

variable (hP : 0 < P) (hQ : 0 < Q) (hv : v ≠ 0)

include hP hQ hv

/-- The factor of an edge. -/
theorem hasValue_edgeFactor (i : Fin e) :
    HasValue (circlePoint P Q v) ((toricGraph φ Γ he o).edgeFactor i)
      (edgeContribution (weightsAt P Q v 0 0) (weightsAt P Q v 0 1) (weightsAt P Q v 0 2)
        (-1) (-1) (Γ.degree i)) := by
  refine (congrArg (HasValue _ · _) (edgeFactor_eq (toricGraph φ Γ he o) i
    (side_toricGraph φ Γ he o i) rfl)).mpr ?_
  have hj (j : ℕ) : ¬ (j : ℤ) ≤ -1 * (Γ.degree i : ℕ) := by
    have := Γ.degree_pos i
    omega
  exact .edgeContribution (hasValue_tangentWeight P Q v 0 1) (hasValue_tangentWeight P Q v 0 2)
    (hasValue_tangentWeight P Q v 0 0) (weightsAt_ne_zero hP hQ hv 0 0) (Γ.degree_pos i)
    (fun j h => absurd h (hj j)) fun j h => absurd h (hj j)

/-- The factor of a vertex. -/
theorem hasValue_vertexFactor (z : Fin 0 → K) (u : Fin V) (c : Multiset ℕ) :
    HasValue (circlePoint P Q v) ((toricGraph φ Γ he o).vertexFactor u c)
      (vertexFactor (weightsAt P Q v) z Γ (φ.symm u) c) := by
  have : CharZero K := algebraRat.charZero K
  obtain ⟨f, hf⟩ := exists_flagsEquiv φ Γ he o u
  have hd : ∀ i, ((Γ.degree i : ℕ) : K) ≠ 0 := fun i => by exact_mod_cast (Γ.degree_pos i).ne'
  have hw := weightsAt_ne_zero hP hQ hv (vertexPlace (φ.symm u))
  have ha : ∀ α, axis α 1 = 0 := by decide
  rw [vertexFactor_eq_flagVertex, flagVertex_eq _ _ _ f,
    ← markedVertexContribution_comp_perm _ _ (axis (vertexPlace (φ.symm u)))]
  refine .markedVertexContribution _ (fun i => hasValue_tangentWeight P Q v _ i) (fun i => hw _)
    (fun j => ?_) (fun j => div_ne_zero (hw 0) (hd _)) (fun _ hm => ?_) c
  · rw [hf, ← ha (vertexPlace (φ.symm u))]
    exact .div (hasValue_tangentWeight P Q v _ 1) (.natCast _) (hd _)
  · simp only [div_eq_mul_inv, ← mul_sum]
    refine mul_ne_zero (hw 0) ?_
    have h : (∑ j, ((Γ.degree (f j) : ℕ) : ℚ)⁻¹) ≠ 0 := (sum_pos (fun j _ => inv_pos.2 (by
      exact_mod_cast Γ.degree_pos _)) (univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)).ne'
    simpa using (algebraMap ℚ K).injective.ne h

/-- **The term of the graph** has as its value the weight of the bipartite graph with the markings
on its vertices, over the number of numberings. -/
theorem hasValue_markedTerm (z : Fin 0 → K) {γ : List (ℕ × (Fin 2 → K))}
    {δ : Fin γ.length → Fin resolvedConifold.numTriangles → EquivariantField}
    (hδ : ∀ i α, HasValue (circlePoint P Q v) (δ i (triangle α)) ((γ.get i).2 α)) :
    HasValue (circlePoint P Q v) ((toricGraph φ Γ he o).markedTerm (fun i => (γ.get i).1) δ)
      ((∑ mark : Fin γ.length → Fin a ⊕ Fin b, Γ.weight (weightsAt P Q v) z (markPowers γ mark) *
        ∏ i, (γ.get i).2 (vertexPlace (mark i))) /
          ((V.factorial * e.factorial * 2 ^ e : ℕ) : K)) := by
  have : CharZero K := algebraRat.charZero K
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin γ.length)) φ.symm).sum_comp, sum_div]
  refine .sum fun p _ => ?_
  rw [mul_comm (Γ.weight _ _ _), mul_div_assoc, weight_eq, ← φ.symm.prod_comp, edgeProduct]
  refine .mul (.prod fun i _ => hδ i _) (.div (.mul (.prod fun i _ =>
    hasValue_edgeFactor φ Γ he o hP hQ hv i) (.prod fun v _ => ?_)) (.natCast _) ?_)
  · have h : markPowers γ (Equiv.arrowCongr (Equiv.refl (Fin γ.length)) φ.symm p) (φ.symm v) =
        (univ.filter fun i => p i = v).val.map fun i => (γ.get i).1 := by
      simp [markPowers]
    rw [h]
    exact hasValue_vertexFactor φ Γ he o hP hQ hv z v _
  · exact_mod_cast (by positivity : V.factorial * e.factorial * 2 ^ e ≠ 0)

end FurtherNotions.TorusKnotBrane
