/-
The cup square along a list of the vertices is a value of the official cup product pairing.
-/
import Canon.Lemmas.Links2.Proofs.SimplicialCup.Alternating
import Canon.Published2.SimplicialCup.Basic

/-!
# The cup square along a list of the vertices

For a list `e` of all vertices, a function `ε` of five vertices and a function `Z` of three, the
proofs use the sum `Canon.CupOrder.rankedSum e ε Z` of `ε v * (Z (v₀, v₁, v₂) * Z (v₂, v₃, v₄))`
over the lists `v` of five vertices in the order of `e`.  This is the official pairing
`Published2.SimplicialCup.cupPairing` of the cochain with the values `Z` with itself, on the chain
with the coefficients `ε`.

## Main results

* `Published2.Links.SimplicialCup.cupPairing_eq_sum`: the official pairing as a sum.
* `Published2.Links.SimplicialCup.rankedSum_eq_cupPairing`: the sum of the proofs is the pairing.
-/

open AbstractSimplicialComplex Canon.CupOrder

noncomputable section

namespace Published2.Links.SimplicialCup

open Published2.SimplicialCup

variable {V : Type*} [LinearOrder V] {K : AbstractSimplicialComplex V}

/-- The vertices of a face are the vertices of the simplex at the given positions. -/
theorem vertex_face {k n : ℕ} (j : Fin (k + 1) ↪o Fin (n + 1)) (s : K.Simplex n) :
    ⇑(face j s).vertex = s.vertex ∘ j :=
  funext <| Finset.orderEmbOfFin_eq_of_strictMono _
    (fun x => Finset.mem_map_of_mem (j.trans s.vertex).toEmbedding (Finset.mem_univ x))
    (s.vertex.strictMono.comp j.strictMono)

/-- The official pairing of two cochains of degree two on a chain of degree four. -/
theorem cupPairing_eq_sum (c : K.Simplex 4 →₀ ℝ)
    {φ ψ : (K.simplicialChainComplex ℝ).X 2 →ₗ[ℝ] ℝ} {Y Z : (Fin 3 → V) → ℝ}
    (hφ : ∀ s, valueEquiv K 2 φ s = Y s.vertex) (hψ : ∀ s, valueEquiv K 2 ψ s = Z s.vertex) :
    cupPairing (K := K) 2 2 c φ ψ = c.sum fun s a =>
      a * (Y ![s.vertex 0, s.vertex 1, s.vertex 2] * Z ![s.vertex 2, s.vertex 3, s.vertex 4]) :=
  Finsupp.sum_congr fun s _ => congrArg _ <| congrArg₂ (· * ·)
    ((hφ _).trans (congrArg Y ((vertex_face _ s).trans (funext fun i => by fin_cases i <;> rfl))))
    ((hψ _).trans (congrArg Z ((vertex_face (n := 4) _ s).trans
      (funext fun i => by fin_cases i <;> rfl))))

omit [LinearOrder V] in
/-- A complex with finitely many vertices has finitely many simplices. -/
theorem finite_simplex [Fintype V] (n : ℕ) : Finite (K.Simplex n) :=
  Finite.of_injective Simplex.vertices fun _ _ => Simplex.ext

/-- The simplices on finitely many vertices, listed in increasing order, are the increasing lists of
vertices. -/
theorem bijective_symm_comp_vertex {m n : ℕ} (e : Fin n ≃o V) :
    Function.Bijective fun s : Simplex (⊤ : AbstractSimplicialComplex V) m =>
      (⟨e.symm ∘ s.vertex, e.symm.strictMono.comp s.vertex.strictMono⟩ :
        {f : Fin (m + 1) → Fin n // StrictMono f}) := by
  constructor
  · intro s t h
    have h' : ⇑s.vertex = t.vertex := e.symm.injective.comp_left (congrArg Subtype.val h)
    refine Simplex.ext (Finset.coe_injective ?_)
    rw [← Finset.range_orderEmbOfFin s.vertices s.card_eq,
      ← Finset.range_orderEmbOfFin t.vertices t.card_eq]
    exact congrArg Set.range h'
  · rintro ⟨f, hf⟩
    have hs : StrictMono (e ∘ f) := e.strictMono.comp hf
    refine ⟨⟨Finset.univ.image (e ∘ f), Finset.univ_nonempty.image _, by
      rw [Finset.card_image_of_injective _ hs.injective, Finset.card_fin]⟩, Subtype.ext ?_⟩
    exact (e.symm_comp_eq _ _).2 (funext <| Finset.orderEmbOfFin_eq_of_strictMono _
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) hs)

attribute [local instance] finite_simplex in
/-- For a list `e` of all vertices in increasing order, all functions `ε` of five vertices and all
functions `Z` of three vertices, the sum `Canon.CupOrder.rankedSum e ε Z` of the proofs is the
official pairing, on the complex of all finite sets of vertices, of the cochain with the values `Z`
with itself on the chain with the coefficients `ε`.  Every list of all elements of a set is
increasing for exactly one order of the set. -/
theorem rankedSum_eq_cupPairing [Fintype V] {n : ℕ} (e : Fin n ≃o V) (ε : (Fin 5 → V) → ℝ)
    (Z : (Fin 3 → V) → ℝ) :
    rankedSum e.toEquiv ε Z = cupPairing (K := ⊤) 2 2
      (Finsupp.equivFunOnFinite.symm fun s => ε s.vertex :
        Simplex (⊤ : AbstractSimplicialComplex V) 4 →₀ ℝ)
      ((valueEquiv ⊤ 2).symm fun s => Z s.vertex) ((valueEquiv ⊤ 2).symm fun s => Z s.vertex) := by
  have := Fintype.ofFinite (Simplex (⊤ : AbstractSimplicialComplex V) 4)
  have hZ := congrFun ((valueEquiv (⊤ : AbstractSimplicialComplex V) 2).apply_symm_apply
    fun s => Z s.vertex)
  rw [cupPairing_eq_sum _ hZ hZ, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  refine (Fintype.sum_bijective _ (bijective_symm_comp_vertex e) _ _ fun s => ?_).symm
  simp [Function.comp_def]

end Published2.Links.SimplicialCup
