import Canon.Lemmas.Complexity.NumberField.Lagrange
import Canon.Lemmas.Graph.Classed.Models
import Canon.Lemmas.Graph.Classed.Read

/-!
# Powers and products along the edges of a multigraph with classes, in polynomial time

The interpolations that move a point along a hyperbola of the Tutte plane divide the answers
by a power of a fixed number whose exponent is a sum along the edges, and by the product of
fixed weights of the classes of the edges. This file computes the three quantities in
polynomial time from the word of a multigraph with classes: the number of its edges in unary
(`Graph.Classed.exists_polyTime_length`), the power of a fixed element of a number field with
the exponent `∑ (j c + 1)` over the classes `c` of the edges, for numbers `j c` at most the
number of edges (`Graph.Classed.exists_fieldPolyTime_pow_sum_weight`), and the product of
fixed weights of the classes of the edges (`Graph.Classed.exists_fieldPolyTime_prod_weight`).
All three read the list of the classes of the edges on the word.
-/

namespace Graph

open Complexity Computability

attribute [local instance] Complexity.instPCodeMachineLetter

variable {K : Type*} [Field K] [Algebra ℚ K] {m r : ℕ}

/-- The values of a function of the classes along the edges of a multigraph with classes are
its values at the classes of the edges, in the order of the list. -/
theorem Classed.map_range_weight {M : Type*} [One M] (G : Classed r) (v : Fin r → M) :
    ((List.range G.2.length).map fun i => G.weight v i) = G.2.map fun e => v e.2 := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  have hi : i < G.2.length := by simpa using h₁
  rw [List.getElem_map, List.getElem_range, List.getElem_map, Classed.weight_of_lt G v hi]

/-- The number of the edges of a multigraph with classes is computed in unary in polynomial
time from its word. -/
theorem Classed.exists_polyTime_length (r : ℕ) :
    ∃ D : List Γ' → ℕ, PolyTime (fun x => List.replicate (D x) ()) ∧
      ∀ G : Classed r, D G.code = G.2.length := by
  obtain ⟨cl, hcl, hcl'⟩ := Classed.exists_polyTime_classes r
  exact ⟨fun x => (cl x).length, hcl.length, fun G => by
    change (cl G.code).length = _
    rw [hcl', List.length_map]⟩

/-- **The power along the edges.** For a fixed element `F` of a number field, the power of `F`
with the exponent `∑ (j c + 1)` over the classes `c` of the edges of a multigraph with classes
is computed in polynomial time from the word of the multigraph and the numbers `j c` in binary,
as long as no `j c` is larger than the number of the edges. -/
theorem Classed.exists_fieldPolyTime_pow_sum_weight (β : Module.Basis (Fin m) ℚ K) (F : K) :
    ∃ c : List Γ' × (Fin r → ℕ) → K, FieldPolyTime β c ∧
      ∀ (G : Classed r) (j : Fin r → ℕ), (∀ c, j c ≤ G.2.length) →
        c (G.code, j) =
          F ^ ((List.range G.2.length).map fun i => G.weight (fun c => j c + 1) i).sum := by
  obtain ⟨cl, hcl, hcl'⟩ := Classed.exists_polyTime_classes r
  have hk : PolyTime fun p : (List Γ' × (Fin r → ℕ)) × ℕ =>
      ∑ c : Fin r, if p.2 = (c : ℕ) then p.1.2 c else 0 :=
    PolyTime.finsetSum Finset.univ fun c _ =>
      PolyTime.ite (p := fun p : (List Γ' × (Fin r → ℕ)) × ℕ => p.2 = (c : ℕ))
        (by fun_prop) (by fun_prop) (by fun_prop)
  have hB : PolyTime fun p : (List Γ' × (Fin r → ℕ)) × ℕ =>
      List.replicate (cl p.1.1).length () :=
    PolyTime.length (f := fun p : (List Γ' × (Fin r → ℕ)) × ℕ => cl p.1.1) (by fun_prop)
  have hg := ((FieldPolyTime.const β F).pow_min hk hB).mul (FieldPolyTime.const β F)
  have hl : PolyTime fun p : List Γ' × (Fin r → ℕ) => cl p.1 := by fun_prop
  refine ⟨_, (FieldListPolyTime.map (g := fun (p : List Γ' × (Fin r → ℕ)) (k : ℕ) =>
    F ^ min (∑ c : Fin r, if k = (c : ℕ) then p.2 c else 0) (cl p.1).length * F) hg hl).prod,
    fun G j hj => ?_⟩
  change ((cl G.code).map fun k : ℕ =>
    F ^ min (∑ c : Fin r, if k = (c : ℕ) then j c else 0) (cl G.code).length * F).prod = _
  rw [Classed.map_range_weight, hcl', List.map_map, List.length_map]
  have key : ∀ l : List ((Fin G.1 × Fin G.1) × Fin r),
      (l.map ((fun k : ℕ =>
        F ^ min (∑ c : Fin r, if k = (c : ℕ) then j c else 0) G.2.length * F) ∘
          fun e => (e.2 : ℕ))).prod = F ^ (l.map fun e => j e.2 + 1).sum := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      have he : (∑ c : Fin r, if (e.2 : ℕ) = (c : ℕ) then j c else 0) = j e.2 := by
        simp only [Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, pow_add,
        Function.comp_apply, he, min_eq_left (hj e.2), pow_succ]
  exact key G.2

/-- **The product along the edges.** The product of fixed weights of the classes, taken over
the edges of a multigraph with classes, is computed in polynomial time from its word. -/
theorem Classed.exists_fieldPolyTime_prod_weight (β : Module.Basis (Fin m) ℚ K)
    (ρ : Fin r → K) :
    ∃ c : List Γ' → K, FieldPolyTime β c ∧
      ∀ G : Classed r, c G.code = ((List.range G.2.length).map fun i => G.weight ρ i).prod := by
  obtain ⟨cl, hcl, hcl'⟩ := Classed.exists_polyTime_classes r
  have hg : FieldPolyTime β fun p : List Γ' × ℕ =>
      ∏ c : Fin r, bif decide (p.2 = (c : ℕ)) then ρ c else 1 :=
    FieldPolyTime.finsetProd Finset.univ fun c _ =>
      FieldPolyTime.cond (t := fun p : List Γ' × ℕ => decide (p.2 = (c : ℕ))) (by fun_prop)
        (FieldPolyTime.const β (ρ c)) (FieldPolyTime.const β 1)
  refine ⟨_, (FieldListPolyTime.map (g := fun (_ : List Γ') (k : ℕ) =>
    ∏ c : Fin r, bif decide (k = (c : ℕ)) then ρ c else 1) hg hcl).prod, fun G => ?_⟩
  rw [Classed.map_range_weight, hcl', List.map_map]
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  rw [Function.comp_apply, Finset.prod_eq_single e.2
    (fun c' _ h => by rw [decide_eq_false fun h' => h (Fin.ext h').symm, cond_false])
    (fun h => absurd (Finset.mem_univ e.2) h), decide_eq_true rfl, cond_true]

end Graph
