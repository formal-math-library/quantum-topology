/-
A two-legged series put into the edges of a diagram.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Spread
import Canon.Lemmas.Jacobi.KeepPlain

/-!
# A two-legged series put into the edges of a diagram

The series is put `d` times into each component of degree `d`, and it does not matter into which
edges.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram

variable (k : Type*) [Field k] [CharZero k]
  (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)))

/-- The part of degree `N` of the product of `β` at each of `n` colours. -/
def seriesAtCuts (n N : ℕ) : TangleSpace k (colourKinds n) :=
  ∑ d ∈ Finset.Nat.antidiagonalTuple n N,
    (List.ofFn fun i => atChord k i (GradedCompletion.component _ (d i) β)).prod

theorem recolourHom_seriesAtCuts {n : ℕ} (σ : Equiv.Perm (Fin n)) (N : ℕ) :
    GaussianParts.recolourHom (k := k) σ (seriesAtCuts k β n N) = seriesAtCuts k β n N := by
  rw [seriesAtCuts, map_sum]
  refine (Finset.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl ℕ)) (fun d => ?_)
    fun d hd => ?_).symm
  · simp only [Finset.Nat.mem_antidiagonalTuple, Equiv.arrowCongr_apply, Equiv.symm_symm,
      Equiv.coe_refl, Function.comp_apply, id_eq]
    rw [Equiv.sum_comp σ d]
  · exact (recolourHom_prod σ fun i => GradedCompletion.component _ (d i) β).symm

/-- Gluing the series respects link relations. -/
theorem exists_linkPairing_seriesAtCuts {S : Type} (κ : S → SiteKind) (n N : ℕ) :
    ∃ Λ : TangleSpace k (cutKinds κ n SiteKind.circledAsterisk) →ₗ[k] TangleSpace k κ,
      ∀ F : TangleDiagram (S ⊕ Colour n), Λ (of k _ F) =
        cutPairing k κ (of k _ F) (seriesAtCuts k β n N) := by
  choose Λ hΛ using fun d : Fin n → ℕ => exists_linkPairing k κ
    (fun i => GradedCompletion.component _ (d i) β) (List.finRange n)
  refine ⟨∑ d ∈ Finset.Nat.antidiagonalTuple n N, Λ d, fun F => ?_⟩
  rw [seriesAtCuts, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun d _ => by rw [hΛ, List.ofFn_eq_map]

variable {S : Type} (κ : S → SiteKind)

/-- What the series gives in the edges does not depend on the edges, if each component has as many
as its degree. -/
theorem cutValue_seriesAtCuts_eq (N : ℕ) {D : TangleDiagram S} {n n' : ℕ}
    {c : Fin n → HalfEdge D.V D.L} {c' : Fin n' → HalfEdge D.V D.L}
    (hc : D.graph.IsSpreadByDegree c) (hc' : D.graph.IsSpreadByDegree c') :
    ((2 : k) ^ n')⁻¹ • cutValue k κ D c' (List.nodup_finRange n') (seriesAtCuts k β n' N) =
      ((2 : k) ^ n)⁻¹ • cutValue k κ D c (List.nodup_finRange n) (seriesAtCuts k β n N) := by
  obtain rfl : n = n' := by
    have h1 := hc.two_mul
    have h2 := hc'.two_mul
    omega
  obtain ⟨Λ, hΛ⟩ := exists_linkPairing_seriesAtCuts k β κ n N
  refine congrArg _ (cutValue_eq_of_card (fun σ => recolourHom_seriesAtCuts k β σ N) hΛ fun a => ?_)
  have h1 := hc a
  have h2 := hc' a
  omega

/-- The part of degree `N` of a diagram with `β` put into its edges, as many times in each component
as its degree. -/
def edgeInserted (N : ℕ) (D : TangleDiagram S) : TangleSpace k κ :=
  let h := D.graph.exists_isSpreadByDegree
  ((2 : k) ^ h.choose)⁻¹ • cutValue k κ D h.choose_spec.choose (List.nodup_finRange _)
    (seriesAtCuts k β h.choose N)

/-- The part at any of the choices of edges. -/
theorem edgeInserted_eq (N : ℕ) {D : TangleDiagram S} {n : ℕ} {c : Fin n → HalfEdge D.V D.L}
    (hc : D.graph.IsSpreadByDegree c) :
    edgeInserted k β κ N D =
      ((2 : k) ^ n)⁻¹ • cutValue k κ D c (List.nodup_finRange n) (seriesAtCuts k β n N) :=
  cutValue_seriesAtCuts_eq k β κ N hc D.graph.exists_isSpreadByDegree.choose_spec.choose_spec

end Jacobi

end
