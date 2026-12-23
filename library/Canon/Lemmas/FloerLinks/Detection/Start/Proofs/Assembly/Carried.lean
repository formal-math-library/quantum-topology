/-
Lemmas only: a piece carried to the outside of a two-sided set of cubes.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.Connected
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.TautNeg

/-!
# Carried pieces and their lattice sets

Exchanging the parts of the edge carries a piece to the cut with the opposite sign.  If a piece is
carried to the cut of the value one sixteenth of a two-sided set of cubes, the cubes outside are
one region, as the side is connected; and if each component of the edge has a suture, each square
is chained to one of the other sign, as the sign of the cut sees only the signs near.

## Main results

* `FloerLinks.Detection.IsCarried.neg`
* `FloerLinks.Lattice.IsTwoSided.sameRegion_of_isCarried`
* `FloerLinks.Lattice.IsTwoSided.exists_edgeChained_of_isCarried`
-/

noncomputable section

open Set Grid.Cubical Canon.Sutured
open Canon (SphereThree toSphereThree)
open FloerLinks.Detection (outerFaces squareVertices IsCarried)
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- Exchanging the parts of the edge reverses the sign of the cut. -/
theorem IsCarried.neg {P : Piece SphereThree} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    {f s : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsCarried P e f s) :
    IsCarried P.neg e f fun x => -s x where
  height := h.height
  pole := h.pole
  sign x hx := by
    obtain ⟨h1, h2⟩ := h.sign x hx
    show (0 < -P.sign (e (toSphereThree x)) ↔ 0 < -s x) ∧
      (-P.sign (e (toSphereThree x)) = 0 ↔ -s x = 0)
    refine ⟨?_, by rw [neg_eq_zero, neg_eq_zero, h2]⟩
    rw [neg_pos, neg_pos, lt_iff_le_and_ne, lt_iff_le_and_ne (b := (0 : ℝ)), ← not_lt, ← not_lt,
      h1, Ne, Ne, h2]

end FloerLinks.Detection

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {Q : Finset Vertex} {T : Space → ℝ} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}

/-- **One region outside** the set of a carried piece. -/
theorem IsTwoSided.sameRegion_of_isCarried (hQ : IsTwoSided Q) (hN : 0 < N) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hc : IsCarried P e (fun y => 1 / 16 - sideValue N κ Q y) T)
    {c₀ c : Vertex} (hc₀ : c₀ ∉ Q) (hcQ : c ∉ Q) :
    SameRegion (↑(outerFaces Q) : Set Square) c₀ c := by
  refine hQ.sameRegion_of_outside hN hκ hκ₁ ?_ hc₀ hcQ
  have hmem : ∀ x, e (toSphereThree x) ∈ P.side ↔ sideValue N κ Q x ≤ 1 / 16 := fun x => by
    show 0 ≤ P.height _ ↔ _
    rw [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), (hc.height x).1, (hc.height x).2,
      sub_pos, sub_eq_zero, le_iff_lt_or_eq, eq_comm (a := (1 / 16 : ℝ))]
  obtain ⟨r, hr⟩ := exists_radius_sideValue_eq_zero (P := Q) hN hκ hκ₁
  refine isPreconnected_of_insert_northPole (r := r) (fun y hy => ?_) ?_
  · show sideValue N κ Q y ≤ 1 / 16
    rw [hr y hy]
    norm_num
  · have e' : insert SphereThree.northPole (toSphereThree '' {y | sideValue N κ Q y ≤ 1 / 16}) =
        e ⁻¹' P.side := by
      ext z
      by_cases hz : z = SphereThree.northPole
      · subst hz
        exact iff_of_true (mem_insert _ _) (hc.pole.le)
      · obtain ⟨x, rfl⟩ : z ∈ range toSphereThree := by
          rw [Canon.range_toSphereThree]
          exact hz
        rw [mem_preimage, hmem, mem_insert_iff, or_iff_right hz]
        exact Canon.toSphereThree_injective.mem_set_image
    rw [e']
    exact (e.toHomeomorph.isConnected_preimage.2 P.isConnected).isPreconnected

/-- Where both signs are near, squares of both signs are at the nearest vertex. -/
theorem exists_faces_of_not_isPureAt {σ : Square → Bool} {y : Space}
    (h₁ : ¬IsPureAt N κ (signedLayout Q σ) y true)
    (h₂ : ¬IsPureAt N κ (signedLayout Q σ) y false) :
    ∃ s ∈ outerFaces Q, ∃ t ∈ outerFaces Q, vertexNear N y ∈ squareVertices s ∧
      vertexNear N y ∈ squareVertices t ∧ σ s ≠ σ t := by
  simp only [IsPureAt, not_forall] at h₁ h₂
  obtain ⟨o, p, ho, he, -, -, hn⟩ := h₁
  obtain ⟨o', p', ho', he', -, -, hn'⟩ := h₂
  rw [sheets_signedLayout] at ho ho' he he'
  rw [isNegFace_signedLayout_iff he] at hn
  rw [isNegFace_signedLayout_iff he'] at hn'
  have hm := mem_iff_of_sameRegion (show SameSector _ _ o o' from ho.symm.trans ho').sameRegion
  refine ⟨_, Finset.mem_coe.1 he, _, Finset.mem_coe.1 he',
    Detection.squareVertices_octantFace _ o p,
    Detection.squareVertices_octantFace _ o' p', fun h => ?_⟩
  rw [h, hm] at hn
  simp only [Bool.false_eq_true, iff_false, not_not] at hn'
  simp only [iff_true] at hn
  exact hn hn'

/-- **Squares chained to the other sign** below a carried piece with sutures on every component
of its edge. -/
theorem IsTwoSided.exists_edgeChained_of_isCarried (hQ : IsTwoSided Q) (hN : 0 < N) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) {σ : Square → Bool}
    (hc : IsCarried P e (fun y => 1 / 16 - sideValue N κ Q y) T) (hE : P.HasEdgeSutures)
    (hneg : ∀ y, sideValue N κ Q y = 1 / 16 → IsPureAt N κ (signedLayout Q σ) y true → T y < 0)
    (hpos : ∀ y, sideValue N κ Q y = 1 / 16 → IsPureAt N κ (signedLayout Q σ) y false → 0 < T y) :
    ∀ s ∈ outerFaces Q, ∃ t ∈ outerFaces Q, σ t ≠ σ s ∧ EdgeChained Q s t := by
  refine hQ.exists_edgeChained_mixed hN hκ hκ₁ fun y hy => ?_
  have hmem : ∀ x, e (toSphereThree x) ∈ P.edge ↔ sideValue N κ Q x = 1 / 16 := fun x => by
    show P.height _ = 0 ↔ _
    rw [(hc.height x).2, sub_eq_zero, eq_comm]
  obtain ⟨z, hzC, hzS⟩ := hE _ ((hmem y).2 hy)
  set C := connectedComponentIn P.edge (e (toSphereThree y))
  have hsub : C ⊆ P.edge := connectedComponentIn_subset _ _
  have hrange : e ⁻¹' C ⊆ range toSphereThree := fun w hw => by
    rw [Canon.range_toSphereThree]
    rintro (rfl : w = SphereThree.northPole)
    exact hc.pole.ne' (hsub hw)
  have hpre : IsPreconnected (toSphereThree ⁻¹' (e ⁻¹' C)) :=
    ((e.toHomeomorph.isPreconnected_preimage).2
      isPreconnected_connectedComponentIn).preimage_of_isOpenMap Canon.toSphereThree_injective
        Canon.isOpenEmbedding_toSphereThree.isOpenMap hrange
  obtain ⟨x, hx⟩ := hrange (show e.symm z ∈ e ⁻¹' C by rwa [mem_preimage, e.apply_symm_apply])
  have hxz : e (toSphereThree x) = z := by rw [hx, e.apply_symm_apply]
  have hxU : sideValue N κ Q x = 1 / 16 := (hmem x).1 (hxz ▸ hsub hzC)
  have hxT : T x = 0 := by
    refine (hc.sign x ?_).2.1 (hxz ▸ hzS.2)
    show 1 / 16 - sideValue N κ Q x = 0
    rw [hxU, sub_self]
  refine ⟨x, hpre.subset_connectedComponentIn (F := {y | sideValue N κ Q y = 1 / 16})
    (mem_connectedComponentIn ((hmem y).2 hy)) (fun w hw => (hmem w).1 (hsub hw))
    (show e (toSphereThree x) ∈ C from hxz ▸ hzC), ?_⟩
  exact exists_faces_of_not_isPureAt (fun h => (hneg x hxU h).ne hxT)
    fun h => (hpos x hxU h).ne' hxT

end FloerLinks.Lattice

end
