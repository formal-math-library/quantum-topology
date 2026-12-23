/-
One connected test separates the vectors of a connected surface.
-/
import Canon.Bridge.Proofs.Bordism.GluedLinks
import Canon.Bridge.Proofs.Export.TQFT.SpanAvoiding
import Canon.Lemmas.Bordism.Reverse
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SkeinMap

/-!
# One connected test separates vectors

A vector of `V_p(S)` is determined by the values of the 3-manifolds out of `S` with framed links.
When `S` is connected, one connected 3-manifold with all its framed links is enough, and the links
can be asked to miss a given point.

## Main results

* `FurtherNotions.ColouredCylinder.eq_zero_of_linkMap_eq_zero`
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.QuantumAction

noncomputable section

namespace FurtherNotions.ColouredCylinder

/-- Every extended bordism is the reverse of another one. -/
theorem exists_reverse_eq {S S' : ExtendedSurface} (N : ExtendedBordismB S S') :
    ∃ M : ExtendedBordismB S' S, M.reverse = N := by
  refine ⟨N.reverse, ?_⟩
  cases N
  simp [ExtendedBordismB.reverse]

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)

/-- **One connected test.**  Let `N` be a connected extended bordism from a connected surface to
the empty one.  A vector which `N` with every framed link off a given point sends to zero is
zero. -/
theorem eq_zero_of_linkMap_eq_zero {S : ExtendedSurface} [ConnectedSpace S.surface.carrier]
    (N : ExtendedBordismB S ExtendedSurface.empty) [ConnectedSpace N.toBordismB.carrier]
    (z₀ : N.toBordismB.carrier) {v : StateSpace p A S}
    (h : ∀ L : FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier,
      z₀ ∉ (L : Set N.toBordismB.carrier) → (theory hp hA).linkMap N L v = 0) : v = 0 := by
  obtain ⟨M, rfl⟩ := exists_reverse_eq N
  have : ConnectedSpace M.toBordismB.carrier := ‹ConnectedSpace M.reverse.toBordismB.carrier›
  obtain ⟨hz, -, -, -, hB⟩ := exists_tqft_proved p hp A hA
  obtain ⟨B, hB⟩ := hB S
  have h1 : ∀ L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier, ∀ w : StateSpace p A S,
      B w (StateSpace.mk p A M L) = (theory hp hA).unit ((theory hp hA).linkMap M.reverse L w) := by
    intro L w
    induction w using stateSpace_induction with
    | zero => simp
    | add v w hv hw => simp only [map_add, LinearMap.add_apply, hv, hw]
    | smul a v hv => simp only [map_smul, LinearMap.smul_apply, hv]
    | mk E F K =>
      obtain ⟨X, J, j₁, j₂, hg, hJ⟩ := ExtendedBordismB.exists_gluing_links F M.reverse K L
      obtain ⟨z, hz, -⟩ := hz _ _ X J
      rw [theory_linkMap_mk hp hA hg hJ, theory_unit_mk hp hA hz]
      exact hB _ _ F K M L X J j₁ j₂ hg hJ z hz
  have h2 : ∀ w, B v w = 0 := fun w => by
    have hw := Export.mem_span_mk_notMem hp
      (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) M z₀ w
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨L, hL, rfl⟩ := hw
      rw [h1, h L hL, map_zero]
    | zero => exact map_zero _
    | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
    | smul a v _ hv => rw [LinearMap.map_smulₛₗ, hv, smul_zero]
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective (stateKernel p A S) v
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  simp only [stateKernel, Submodule.mem_iInf, LinearMap.mem_ker]
  rintro ⟨E', hE'⟩ N' K' ⟨z, hz'⟩
  obtain ⟨M', rfl⟩ := exists_reverse_eq N'
  refine (?_ : _ = B ((stateKernel p A S).mkQ f) (StateSpace.mk p A M' K')).trans (h2 _)
  refine LinearMap.congr_fun (f := Finsupp.linearCombination ℂ z)
    (g := (B.flip (StateSpace.mk p A M' K')).comp (stateKernel p A S).mkQ) ?_ f
  refine Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_
  rw [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul]
  have := F.1.2
  obtain ⟨X, J, j₁, j₂, hg, hJ⟩ := ExtendedBordismB.exists_gluing_links F.2.1 M'.reverse F.2.2 K'
  obtain ⟨w, hw, -⟩ := hz _ _ X J
  rcases hz' F with ⟨X', J', i₁, i₂, hg', hJ', hw'⟩ | ⟨h0, -⟩
  · exact (hB _ _ F.2.1 F.2.2 M' K' X' J' i₁ i₂ hg' hJ' _ hw').symm
  · exact (h0 ⟨w, X, J, j₁, j₂, hg, hJ, hw⟩).elim

end FurtherNotions.ColouredCylinder
