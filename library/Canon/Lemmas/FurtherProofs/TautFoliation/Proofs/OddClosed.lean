/-
In an L-space closed elements of the wrong sign are boundaries.
-/
import Canon.HeegaardFloer.LSpace
import Canon.Lemmas.FloerAnalysis.BDC.HomeomorphTransport
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeHomology
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeSquare
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FloerAnalysis.BDC.SignedCrossings
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.FurtherProofs.TautFoliation.CircleOrientations
import Canon.Lemmas.FurtherProofs.TautFoliation.SmallHomology

/-!
# The hat complexes of L-spaces

The generators of a nice diagram have signs, the local intersection numbers of the two tori.  Their
sum is the order of the first homology up to sign.  In an L-space the homology is as small as this
sum, so an element on generators of the other sign is a boundary if it is closed.

## Main results

* `FurtherProofs.TautFoliation.finrank_eq_of_isHatHomology`: one dimension.
* `FurtherProofs.TautFoliation.natAbs_sum_sign_eq`: the signs of the generators.
* `FurtherProofs.TautFoliation.mem_range_hatDifferential`: closed elements.
-/

open Function Module HeegaardFloer FloerAnalysis FloerAnalysis.BDC
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- All hat homologies of a closed oriented three-manifold have the same dimension. -/
theorem finrank_eq_of_isHatHomology (o : Manifold.Orientation (𝓡 3) M) {V V' : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup V'] [Module (ZMod 2) V']
    (hV : IsHatHomology M V) (hV' : IsHatHomology M V') :
    finrank (ZMod 2) V = finrank (ZMod 2) V' := by
  obtain ⟨N, _, _, _, oN, e, -⟩ := Manifold.exists_type_zero_diffeomorph o
  have := e.toHomeomorph.symm.t2Space
  have := e.toHomeomorph.symm.compactSpace
  have := e.toHomeomorph.symm.surjective.connectedSpace e.toHomeomorph.symm.continuous
  exact BDC.finrank_eq_of_isHatHomology moveInputs countsPolygons_of_nice
    (fun _ => CodeCells.indexOneDomainsArePolygons) oN (areJoinedByAdmissibleMoves N oN)
    (isHatHomology_of_homeomorph e.toHomeomorph.symm hV)
    (isHatHomology_of_homeomorph e.toHomeomorph.symm hV')

variable {g m : ℕ} {H₁ H₂ : Set M} {a b : Fin g → Circle → M} {w : M}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)}

/-- The ends of a nice admissible code form darts, and its differential squares to zero. -/
theorem isDartCode_and_comp_self (o : Manifold.Orientation (𝓡 3) M)
    (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hbs : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P) :
    CodeDarts.IsDartCode edge circ ∧
      hatDifferential edge circ P ∘ₗ hatDifferential edge circ P = 0 :=
  isDartCode_and_comp_self_of_homeomorph o
    (fun D hD A => by
      obtain ⟨G, h1, h2, hG⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved D hD A
      exact ⟨G, h1, h2, fun J hJ => (hG J hJ).2.2.1⟩)
    (fun D hD A => countsPolygons_of_nice D A hD)
    (fun _ => CodeCells.indexOneDomainsArePolygons) (Homeomorph.refl M) hd hcode hbs hadm

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- **The signs of the generators add up to the order of the first homology**, up to sign. -/
theorem natAbs_sum_sign_eq (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hdart : CodeDarts.IsDartCode edge circ) {s : Fin m × ZMod 4 → ℤˣ}
    (hs : IsEndOrientation edge s) {sg : {x : Finset (Fin m) // IsGenerator circ x} → ℤˣ}
    (hsg : ∀ x (c : Fin g → Fin m) (σ : Equiv.Perm (Fin g)),
      (∀ i, c i ∈ x.1 ∧ circ (c i, true) = i ∧ circ (c i, false) = σ i) →
        sg x = Equiv.Perm.sign σ * ∏ p ∈ x.1, crossingSign s p) :
    (∑ x, (sg x : ℤ)).natAbs = Manifold3.firstHomologyOrder M := by
  obtain ⟨s₀, hs₀, hcard⟩ := exists_endOrientation_natCard_eq hd hcode
  obtain ⟨sg₀, hsg₀, hdet⟩ := exists_generatorSign circ (crossingSign s₀)
  obtain ⟨κ, hκ⟩ := exists_prod_crossingSign_eq hdart hs₀ hs
  have hsum : ∑ x, (sg x : ℤ) = κ * ∑ x, (sg₀ x : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨⟨c, σ⟩, hσ, -⟩ := existsUnique_tuple x.2
    rw [hsg x c σ hσ, hsg₀ x c σ hσ, hκ x.1 x.2, mul_left_comm, Units.val_mul]
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ : Nonempty M := inferInstance
  rw [Manifold3.firstHomologyOrder,
    ← Nat.card_congr (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).toEquiv, hcard x, hdet, hsum,
    Int.natAbs_mul, Int.units_natAbs, one_mul]

/-- **In an L-space closed elements of the wrong sign are boundaries**, on every nice admissible
diagram with any orientations of its circles.  The sign `sg x` of a generator is that of the
permutation times the signs of the crossings, and the right sign is that of the sum over all
generators. -/
theorem mem_range_hatDifferential (o : Manifold.Orientation (𝓡 3) M) (hM : IsLSpace M)
    (hd : Manifold3.IsHeegaardDiagram g H₁ H₂ a b)
    (hcode : IsCellCode (H₁ ∩ H₂) (uncurry a) (uncurry b) w edge circ P)
    (hbs : HasBigonSquareFaces edge P) (hadm : IsAdmissibleCode edge P)
    {s : Fin m × ZMod 4 → ℤˣ} (hs : IsEndOrientation edge s)
    {sg : {x : Finset (Fin m) // IsGenerator circ x} → ℤˣ}
    (hsg : ∀ x (c : Fin g → Fin m) (σ : Equiv.Perm (Fin g)),
      (∀ i, c i ∈ x.1 ∧ circ (c i, true) = i ∧ circ (c i, false) = σ i) →
        sg x = Equiv.Perm.sign σ * ∏ p ∈ x.1, crossingSign s p)
    {v : {x : Finset (Fin m) // IsGenerator circ x} → ZMod 2}
    (hv : hatDifferential edge circ P v = 0)
    (hvs : ∀ x, v x ≠ 0 → (sg x : ℤ) * ∑ y, (sg y : ℤ) < 0) :
    v ∈ LinearMap.range (hatDifferential edge circ P) := by
  obtain ⟨hdart, hsq⟩ := isDartCode_and_comp_self o hd hcode hbs hadm
  have hrank : finrank (ZMod 2) (hatHomology edge circ P) = (∑ x, (sg x : ℤ)).natAbs := by
    obtain ⟨-, V, _, _, hV, he⟩ := hM
    rw [finrank_eq_of_isHatHomology o ⟨g, H₁, H₂, a, b, w, m, edge, circ, P, hd, hcode, hbs, hadm,
      ⟨LinearEquiv.refl _ _⟩⟩ hV, he, natAbs_sum_sign_eq hd hcode hdart hs hsg]
  set L := Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2)
    {x : Finset (Fin m) // IsGenerator circ x}
  let δ := L.symm.toLinearMap ∘ₗ hatDifferential edge circ P ∘ₗ L.toLinearMap
  have hδ (x y) : δ (Finsupp.single x 1) y = (polygonCount edge P x.1 y.1 : ZMod 2) := by
    simp [δ, L, hatDifferential]
  obtain ⟨e⟩ := CodeBridge.nonempty_equiv_differentialHomology edge circ P (Equiv.refl _) δ hδ
  have hδδ : δ ∘ₗ δ = 0 := LinearMap.ext fun v => by
    simp [δ, show ∀ w, hatDifferential edge circ P (hatDifferential edge circ P w) = 0 from
      LinearMap.congr_fun hsq]
  have hflip (x y) (hne : δ (Finsupp.single x 1) y ≠ 0) : sg y ≠ sg x := by
    rw [hδ] at hne
    obtain ⟨F, hF⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero fun h0 => hne (by
      rw [polygonCount, h0, Nat.cast_zero]))
    obtain ⟨⟨c, σ⟩, hσ, -⟩ := existsUnique_tuple x.2
    obtain ⟨⟨d, τ⟩, hτ, -⟩ := existsUnique_tuple y.2
    rw [hsg y d τ hτ, hsg x c σ hσ,
      sign_ne_of_isEmptyPolygon hdart hbs hs x.2 y.2 (Finset.mem_filter.1 hF).2 hσ hτ]
    exact units_ne_neg_self _
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (ε : ℤ) * ∑ x, (sg x : ℤ) = |∑ x, (sg x : ℤ)| := by
    rcases abs_cases (∑ x, (sg x : ℤ)) with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  obtain ⟨u, hu⟩ := mem_range_of_finrank_le hδδ hflip (ε := ε) (v := L.symm v)
    (by rw [← e.finrank_eq, hrank, hε, Int.abs_eq_natAbs]) (by simp [δ, hv]) fun x hx h => by
      have h1 := hvs x (by simpa [L] using hx)
      rw [h, hε] at h1
      exact (abs_nonneg _).not_gt h1
  exact ⟨L u, by simpa [δ] using congrArg L hu⟩

end FurtherProofs.TautFoliation
