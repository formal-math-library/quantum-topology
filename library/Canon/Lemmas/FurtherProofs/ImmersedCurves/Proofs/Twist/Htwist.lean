/-
The invariant of a twisted parametrisation.
-/
import Canon.BorderedFloer.ImmersedCurve.Proofs.Isotopy
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.BorderedBordism
import Canon.Lemmas.BorderedFloer.DiagramTransport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.Proofs.SmallModel
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Proofs.Drawing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Straighten
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Structure
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Twist.CircleCode
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Twist.CollaredExists

/-!
# The twist of the invariant

A nice diagram with a collar of the loop of the vertical axis, drawn with the twisted loop and a
finger up to the first marked face, is a nice diagram of the twisted parametrisation.  Its
structure is the twist of the old one, so by uniqueness the invariant of a twisted parametrisation
is the twist of the invariant.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Proofs.Htwist`, over fewer
files.

## Main results

* `FloerTheory.BorderedUniqueness.isHomotopyEquivalent_twist_of_isCFD`: the twist.
-/

open Set Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.GeometricTwist
  HeegaardFloer
open scoped Manifold ContDiff
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M]

/-- A change of lattice coordinates keeps a bordered structure. -/
private theorem isBorderedStructure_changed {bd : Set M} {φ : ℝ × ℝ → M}
    (hφ : IsBorderedStructure bd φ) {T : ℝ × ℝ ≃ₜ ℝ × ℝ} (hT : IsTorusChange T) :
    IsBorderedStructure bd (φ ∘ T) :=
  have h := parametrisation_comp_torusChange hT ⟨hφ.continuous, hφ.range_eq, hφ.apply_eq_iff⟩
  { hφ with continuous := h.1, range_eq := h.2.1, apply_eq_iff := h.2.2 }

variable [T2Space M]

/-- The structure of a nice diagram with numbered generators is an invariant. -/
private theorem exists_isCFD_fin {bd C U : Set M} {φ : ℝ × ℝ → M} {g m : ℕ}
    {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
    {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
    (hφ : IsBorderedStructure bd φ) (hd : IsBorderedDiagramOf bd φ g C U a b l)
    (hn : IsNiceBorderedDiagram (C ∩ U) a b l) (hc : IsBorderedCode (C ∩ U) a b l p₀ edge low up P)
    {X : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x}}
    (hi : ∀ x, X.idem x = generatorIdem low x.1) (hδ : X.δ = typeDMatrix p₀ edge low up P) :
    ∃ (k : ℕ) (K : TypeD (Fin k)), IsCFD bd φ K ∧ X.IsHomotopyEquivalent K := by
  obtain ⟨K, hK⟩ := CurveExistence.exists_reindex X (Fintype.equivFin _).symm
  exact ⟨_, K, ⟨hφ, g, C, U, a, b, l, m, p₀, edge, low, up, P, X, hd, hn, hc, hi, hδ,
    CurveExistence.isHomotopyEquivalent_symm hK⟩, hK⟩

/-- A nice diagram of the twisted parametrisation, in the lowest universe. -/
private theorem exists_isCFD_twist_small {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M)) {φ : ℝ × ℝ → M} {T : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hT : IsTorusChange T) (hlat : ∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1))
    {n : ℕ} {N : TypeD (Fin n)} (h : IsCFD ((𝓡∂ 3).boundary M) φ N) :
    ∃ (k k' : ℕ) (K : TypeD (Fin k)) (K' : TypeD (Fin k')),
      IsCFD ((𝓡∂ 3).boundary M) φ K ∧ IsCFD ((𝓡∂ 3).boundary M) (φ ∘ T.symm) K' ∧
        K'.IsHomotopyEquivalent (CurveTwist.twist K) := by
  classical
  have hφ := h.1
  obtain ⟨g, C, U, a, b, l, -, -, -, -, -, -, hd, hn, -, hconn, -, D, G, w, hDa, hGl, -, ⟨W⟩⟩ :=
    hasCollaredDiagram_of_isCFD h
  obtain ⟨m, p₀, edge, low, up, P, pt, c, z, hcode, hreg, hs⟩ := id hn
  have hC := isCircleCode_of_isNiceBorderedDiagram ho hφ hd hcode hn
  obtain ⟨N₀, hi, hδ⟩ := exists_typeD_of_isCircleCode hC
  obtain ⟨k, K, hK, hKN⟩ := exists_isCFD_fin hφ hd hn ⟨pt, c, z, hcode⟩ hi hδ
  -- the site, the straight collar and the first marked face
  obtain ⟨r, s, θ, hmono, h0, h1, hpt, hall, hfwd⟩ := exists_twistSite hd hcode
  obtain ⟨R, hR, hRP, hlt⟩ := exists_marked_on_left s hs hC.toIsLoopCode hC.alpha_complement
  obtain ⟨w', W', hW⟩ := exists_isStraight W hGl hd hcode s hmono h0 h1 hpt hall hfwd
  obtain ⟨T', a', l', pt', c', z', hT', hlat', hd', -, hcode', hreg'⟩ :=
    exists_twisted_diagram hd hcode hreg hconn hDa hGl W' s hW hR hRP
  have hφ' := isBorderedStructure_changed hφ hT'
  have hn' : IsNiceBorderedDiagram (C ∩ U) a' b l' :=
    ⟨_, _, _, _, _, _, pt', c', z', hcode', hreg', hasSmallFaces_fingerEdge s R hR hRP hs⟩
  have hC' := isCircleCode_of_isNiceBorderedDiagram ho hφ' hd' hcode' hn'
  obtain ⟨N₁, hi₁, hδ₁⟩ := exists_typeD_of_isCircleCode hC'
  obtain ⟨k', K', hK', hKN'⟩ := exists_isCFD_fin hφ' hd' hn' ⟨pt', c', z', hcode'⟩ hi₁ hδ₁
  -- the old code with the face of the corner 2 marked
  have hC₂ : IsCircleCode p₀ edge low up (P ∪ faceOf edge (p₀, 2)) :=
    { hC with
      faceNext_mem := (markTwo s).faceNext_mem_iff
      base_mem := Finset.mem_union_left _ hC.base_mem
      hasSmallFaces := fun d hd => hs d fun hP => hd (Finset.mem_union_left _ hP)
      alpha_complement := fun f hf hP => hC.alpha_complement f hf fun d hd =>
        hP d (Finset.mem_union_left _ hd)
      beta_complement := fun f hf hP => hC.beta_complement f hf fun d hd =>
        hP d (Finset.mem_union_left _ hd) }
  obtain ⟨N₂, hi₂, hδ₂⟩ := exists_typeD_of_isCircleCode hC₂
  have htwist := isHomotopyEquivalent_fingerCode s R hR hRP hlt hC.toIsLoopCode hC'.toIsLoopCode
    hi hδ hi₂ hδ₂ hC.up_edge hC'.up_edge N₁ hi₁ hδ₁
  have hsh : ∀ p, T' (latticePoint p) = T.symm (latticePoint p) := fun p => by
    rw [hlat', Homeomorph.eq_symm_apply, hlat]
    simp
  exact ⟨k, k', K, K', hK,
    isCFD_comp_torusChange hT' (PuncturedTorus.isTorusChange_symm hT) hsh hK',
    CurveExistence.isHomotopyEquivalent_trans
      (CurveExistence.isHomotopyEquivalent_symm hKN')
      (CurveExistence.isHomotopyEquivalent_trans
        (CurveExistence.isHomotopyEquivalent_symm htwist)
        (CurveTwist.isHomotopyEquivalent_twist hKN))⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **The invariant of a twisted parametrisation is the twist of the invariant**, the invariant
being unique. -/
theorem isHomotopyEquivalent_twist_of_isCFD (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (huniq : ∀ (ψ : ℝ × ℝ → M) (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')),
      IsCFD ((𝓡∂ 3).boundary M) ψ N → IsCFD ((𝓡∂ 3).boundary M) ψ N' →
        N.IsHomotopyEquivalent N')
    (φ : ℝ × ℝ → M) (T : ℝ × ℝ ≃ₜ ℝ × ℝ) (hT : IsTorusChange T)
    (hlat : ∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) (n n' : ℕ)
    (N : TypeD (Fin n)) (N' : TypeD (Fin n')) (h : IsCFD ((𝓡∂ 3).boundary M) φ N)
    (h' : IsCFD ((𝓡∂ 3).boundary M) (φ ∘ T.symm) N') :
    N'.IsHomotopyEquivalent (CurveTwist.twist N) := by
  obtain ⟨o, hbm⟩ := exists_isBorderedManifold ho h.1
  obtain ⟨Q, _, _, _, _, oQ, ψ, G, hQ, -, -, -, -⟩ := hbm.exists_smallModel
  have := hQ.compactSpace
  obtain ⟨k, k', K, K', hK, hK', hKK'⟩ := exists_isCFD_twist_small ⟨oQ⟩ hT hlat
    (DiagramTransport.isCFD_of_homeomorph G.symm
      (isBorderedStructure_of_homeomorph G.symm h.1) (fun _ => rfl) h)
  refine CurveExistence.isHomotopyEquivalent_trans (huniq _ _ _ _ _ h'
    (DiagramTransport.isCFD_of_homeomorph G h'.1 (fun x => G.apply_symm_apply _) hK')) ?_
  exact CurveExistence.isHomotopyEquivalent_trans hKK' (CurveTwist.isHomotopyEquivalent_twist
    (huniq _ _ _ _ _ (DiagramTransport.isCFD_of_homeomorph G h.1
      (fun x => G.apply_symm_apply _) hK) h))

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
