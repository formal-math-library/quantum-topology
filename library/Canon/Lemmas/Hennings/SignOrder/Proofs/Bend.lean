/-
The sign of the circles of a Heegaard diagram after a bend of its surface.
-/
import Canon.Lemmas.Hennings.Proofs.BentCollapse
import Canon.Lemmas.Hennings.SignOrder.Proofs.LooseCode
import Canon.Lemmas.Hennings.SignOrder.Stabilise

/-!
# The sign after a bend of the surface

A Heegaard surface is bent in a chart off the circles of a diagram, and the new handle gets a lower
and an upper circle which cross once. The sign of the circles stays.

## Main results

* `AdditionalLemmas.SignOrder.pairSign_bend`: the sign of the new diagram.
-/

open Set Kuperberg AdditionalLemmas.Hennings FurtherProofs.KuperbergFramed
open Canon.BirthModel (Space)
open scoped Manifold ContDiff

namespace AdditionalLemmas.SignOrder

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h h' : M → ℝ} {g c : ℕ}
  {α β : Fin g → Circle → M} {a b : Circle → M} {χ χ' : EuclideanSpace ℝ (Fin 3) → M}
  {ψ : OpenPartialHomeomorph M Space} {θl θu : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ}
  {θl' θu' : Fin (g + 1) → ℝ} {ϑl' ψl' ϑu' ψu' : Fin (g + 1) → ℝ → ℝ}
  {lower upper : Fin g → List (Fin c)} {n t : Fin c → ℤ} {t' : Fin (c + 1) → ℤ}

/-- **The sign after a bend of the surface.** The two new circles cross once, with label `-1`. -/
theorem pairSign_bend (hb : IsBentSurface h h' ψ) (hα : ∀ i, Disjoint ψ.source (range (α i)))
    (hβ : ∀ j, Disjoint ψ.source (range (β j))) (hF : IsLooselyPresented o F h α β χ)
    (hc : IsCombed o F {p | h p ≤ 0} {p | 0 ≤ h p} α β h θl ϑl ψl θu ϑu ψu)
    (hr : IsReading α β ϑl ψl ϑu ψu lower upper n t)
    (hF' : IsLooselyPresented o F' h' (Fin.cons a α) (Fin.cons b β) χ')
    (hc' : IsCombed o F' {p | h' p ≤ 0} {p | 0 ≤ h' p} (Fin.cons a α) (Fin.cons b β) h' θl' ϑl' ψl'
      θu' ϑu' ψu')
    (hr' : IsReading (Fin.cons a α) (Fin.cons b β) ϑl' ψl' ϑu' ψu'
      (Fin.cons [0] fun i => (lower i).map Fin.succ) (Fin.cons [0] fun j => (upper j).map Fin.succ)
      (Fin.cons (-1) n) t') :
    pairSign o {p | h' p ≤ 0} {p | 0 ≤ h' p} (Fin.cons a α) (Fin.cons b β) =
      pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α β := by
  obtain ⟨q, hq, hR, hfix⟩ := exists_collapse hb
  have h1 := hasSmoothCode_of_isReading hF' hc' hr'
  have h2 : (fun x => paritySign ((Fin.cons (-1) n : Fin (c + 1) → ℤ) x)) =
      Fin.cons 1 fun x => paritySign (n x) := funext (Fin.cases rfl fun x => rfl)
  rw [h2] at h1
  have hD := hc'.isHeegaardDiagram
  exact pairSign_cons (hasSmoothCode_of_isReading hF hc hr) h1 hq hR
    (fun i z => hfix _ fun hz => disjoint_left.1 (hα i) hz ⟨z, rfl⟩)
    (fun j z => hfix _ fun hz => disjoint_left.1 (hβ j) hz ⟨z, rfl⟩)
    (hD.lower_isEmbedding 0).continuous (hD.upper_isEmbedding 0).continuous
    (fun z => hD.lower_subset 0 ⟨z, rfl⟩) fun z => hD.upper_subset 0 ⟨z, rfl⟩

end AdditionalLemmas.SignOrder
