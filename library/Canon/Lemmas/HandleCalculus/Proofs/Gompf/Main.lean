/-
Homeomorphic closed four-manifolds are stably diffeomorphic.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.ArfCoboundary
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellStep
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FourCells
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GoodCircles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Homeomorphic
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.EvenCycle
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.OddCycle
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.LinkedTriangulation
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TriangleArf
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Triangles

/-!
# Gompf's theorem

Two connected closed oriented smooth four-manifolds which are homeomorphic by an
orientation-preserving map become diffeomorphic after sums with copies of `S² × S²`.

If a turn of the frames bounds, this is a case of the classification of manifolds up to such sums.
If not, a map close to the homeomorphism is made a local diffeomorphism over the skeleta of a smooth
triangulation, with sums where they are needed.  Over each triangle there is an obstruction modulo
two, the Arf invariant of a surface.  These obstructions have sum zero on each cycle of triangles,
since the map respects twisted intersection forms near the cycle.  So twists of the map along edges
remove them.

## Main results

* `HandleCalculus.Gompf.isStablyDiffeomorphic_of_homeomorphPreserves`: Gompf's theorem.
-/

open Set Matrix
open HandleCalculus.Wall (ClosedFour TurnBounds)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour}

/-- **The obstruction is zero on cycles.**  There is a smooth triangulation such that for every map
close to the homeomorphism `h` the Arf invariants of the triangles have sum zero on each cycle. -/
theorem exists_forall_dotProduct_eq_zero (h : M.carrier ≃ₜ N.carrier)
    (hM : IsAdmissible ⟨M, ⟨h, h.continuous⟩⟩) : ∃ T : TriangulationB N.carrier,
      T.IsOfClass (𝓡∂ 4) ∞ ∧ ∃ O : Set (M.carrier × N.carrier), IsOpen O ∧ (∀ x, (x, h x) ∈ O) ∧
        ∀ G : C(M.carrier, N.carrier), (∀ x, (x, G x) ∈ O) → IsStandardOver G (skeleton T 2) →
          ∀ o : T.Simplex 2 → ZMod 2, (∀ s, HasArf G (T.simplex s.1) (o s)) →
            ∀ y, y ᵥ* incidence T = 0 → y ⬝ᵥ o = 0 := by
  have := hM.connectedSpace
  have : ConnectedSpace N.carrier := h.surjective.connectedSpace h.continuous
  obtain ⟨T, hT, hl⟩ := exists_linkedTriangulation N
  have key : ∀ o : T.Simplex 2 → ZMod 2, ∃ O : Set (M.carrier × N.carrier), IsOpen O ∧
      (∀ x, (x, h x) ∈ O) ∧ ∀ G : C(M.carrier, N.carrier), (∀ x, (x, G x) ∈ O) →
        IsStandardOver G (skeleton T 2) → (∀ s, HasArf G (T.simplex s.1) (o s)) →
          ∀ y, y ᵥ* incidence T = 0 → y ⬝ᵥ o = 0 := fun o => by
    by_cases ho : ∀ y, y ᵥ* incidence T = 0 → y ⬝ᵥ o = 0
    · exact ⟨univ, isOpen_univ, fun _ => mem_univ _, fun _ _ _ _ => ho⟩
    · push Not at ho
      obtain ⟨y, hy, hyo⟩ := ho
      obtain ⟨z, hz, hzo, V, u, v, ε, c, hc, h1⟩ := hl hy hyo
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      obtain ⟨O, hO, hhO, hO'⟩ : ∃ O : Set (M.carrier × N.carrier), IsOpen O ∧
          (∀ x, (x, h x) ∈ O) ∧ ∀ G : C(M.carrier, N.carrier), (∀ x, (x, G x) ∈ O) →
            IsStandardOver G (skeleton T 2) → ∀ o : T.Simplex 2 → ZMod 2,
              (∀ s, HasArf G (T.simplex s.1) (o s)) → z ⬝ᵥ o = 0 := by
        obtain rfl | rfl := h2 ε
        exacts [exists_dotProduct_eq_zero_of_signs hT h hM hc,
          exists_dotProduct_eq_zero_of_odd hT h hM hz hc h1]
      exact ⟨O, hO, hhO, fun G hGO hGs hGo =>
        absurd (hzo.symm.trans (hO' G hGO hGs o hGo)) one_ne_zero⟩
  choose O hO hhO hO' using key
  exact ⟨T, hT, ⋂ o, O o, isOpen_iInter_of_finite hO, fun x => mem_iInter.2 fun o => hhO o x,
    fun G hGO hGs o => hO' o G (fun x => mem_iInter.1 (hGO x) o) hGs⟩

/-- Homeomorphic manifolds in which no turn bounds are stably diffeomorphic. -/
theorem isStablyDiffeomorphic_of_isAdmissible (h : M.carrier ≃ₜ N.carrier)
    (hh : M.orientation.HomeomorphPreserves N.orientation h)
    (hM : IsAdmissible ⟨M, ⟨h, h.continuous⟩⟩) : M.IsStablyDiffeomorphic N := by
  have := hM.connectedSpace
  have : ConnectedSpace N.carrier := h.surjective.connectedSpace h.continuous
  -- vertices and edges, and the invariants of the triangles
  obtain ⟨T, hT, O, hO, hhO, hz⟩ := exists_forall_dotProduct_eq_zero h hM
  obtain ⟨G, hG, hGO, hGs, o, ho⟩ := exists_hasArf_triangles hT hh hO hhO
  obtain ⟨G', hG', hGs', ho'⟩ := exists_forall_hasArf_zero hT hGs ho (hz G hGO hGs o ho)
  -- triangles
  have hA := hM.of_homotopic (hG.trans hG')
  obtain ⟨B, hB, hBs⟩ := exists_isMoveOver_triangles hT hA hGs' fun s =>
    exists_isGoodCut hT hA hGs' (ho' s)
  -- tetrahedra
  obtain ⟨C, hC, P, s, hP, hTP, hs⟩ := exists_section_tetrahedra hT (hB.isAdmissible hA) hBs
  obtain ⟨m, hm⟩ := hB.exists_isStabilisation
  obtain ⟨n, hn⟩ := hC.exists_isStabilisation
  exact isStablyDiffeomorphic_of_section (stabilisation_add hm hn)
    (hC.isAdmissible (hB.isAdmissible hA)) hT hP hTP hs
    (AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv h.toHomotopyEquiv)
    (isSignature_iff_of_homeomorph h hh)

/-- **Gompf's theorem**: homeomorphic closed four-manifolds are stably diffeomorphic. -/
theorem isStablyDiffeomorphic_of_homeomorphPreserves [ConnectedSpace M.carrier]
    (h : M.carrier ≃ₜ N.carrier) (hh : M.orientation.HomeomorphPreserves N.orientation h) :
    M.IsStablyDiffeomorphic N := by
  by_cases hx : ∃ x : M.carrier, TurnBounds univ x
  · exact isStablyDiffeomorphic_of_turnBounds hx.choose_spec h hh
  · exact isStablyDiffeomorphic_of_isAdmissible h hh
      (isAdmissible_of_homeomorph (not_exists.1 hx) h)

end HandleCalculus.Gompf
