import Canon.Lemmas.Khovanov.CurlBigonHomology
import Canon.Lemmas.Khovanov.IsoHomology
import Canon.Lemmas.Diagram.PlanarChain
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.KhovanovR3.FlipCube
import Canon.Lemmas.KhovanovR3.Flip

/-!
# Khovanov homology along chains of Reidemeister moves

Khovanov homology is invariant along a chain of relabellings and oriented Reidemeister moves
through planar codes (`Diagram.PD.PlanarChain`): this file assembles the invariance under a
relabelling (`KhovanovB.nonempty_homologyEquiv_of_isoCarrying`), under the first and second moves
(`KhovanovB.nonempty_homologyEquiv_of_orientedCurl`,
`KhovanovB.nonempty_homologyEquiv_of_orientedBigon`) and under the third move
(`KhovanovB.nonempty_homologyEquiv_of_orientedTriangle`).

## Main results

* `KhovanovB.nonempty_bracketHomologyEquiv_of_cube_matchings`: the homologies of the brackets of
  two planar codes whose cubes of resolutions cancel down to the same complex up to signs; this
  is the form in which the third move enters.
* `KhovanovB.nonempty_homologyEquiv_of_bracketHomologyEquiv`: from brackets to oriented codes
  with the same numbers of positive and negative crossings.
* `KhovanovB.nonempty_homologyEquiv_of_orientedTriangle`: the third move, from the matchings of
  the cubes of the two codes (`KhovanovR3.exists_cube_matchings_of_isFlipVia`).
* `KhovanovB.nonempty_homologyEquiv_of_isPlanarStep`: one step of a chain.
* `KhovanovB.nonempty_homologyEquiv_of_planarChain`: a chain.
-/

namespace KhovanovB

open Diagram

universe u

section Triangle

variable {D D' : PD}

/-- **Two matchings of the cubes of two planar codes.**  Suppose that some of the generators of
the cube of resolutions of each of the planar codes `D` and `D'` are matched in pairs, with
entries `1` or `-1` of the matrix of incidence numbers between the two generators of a pair and
zero between different pairs, and that the unmatched generators of both cubes are indexed by one
type `W`, with the same heights and degrees, so that the two matrices left on `W` after the
cancellation of the pairs are conjugate by a diagonal matrix of signs.  Then the homologies of
the brackets of `D'` and `D` are linearly equivalent in every bidegree. -/
theorem nonempty_bracketHomologyEquiv_of_cube_matchings (R : Type u) [CommRing R]
    (h : D.IsPlanar) (h' : D'.IsPlanar)
    {K K' W : Type*} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] [Fintype W]
    (e : K ⊕ K ⊕ W ≃ Σ s : D.State, D.Circle s → Bool)
    (e' : K' ⊕ K' ⊕ W ≃ Σ s : D'.State, D'.Circle s → Bool)
    (ε : K → ℤ) (ε' : K' → ℤ) (u : W → ℤ)
    (hε1 : ∀ k, ε k * ε k = 1) (hε1' : ∀ k, ε' k * ε' k = 1) (hu : ∀ w, u w * u w = 1)
    (hε : ∀ k k', PlanarCube.incidence D (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then ε k else 0)
    (hε' : ∀ k k', PlanarCube.incidence D' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inl k'))) =
      if k = k' then ε' k else 0)
    (hB : ∀ w w', u w * (PlanarCube.incidence D (e (Sum.inr (Sum.inr w)))
          (e (Sum.inr (Sum.inr w'))) -
        ∑ k, PlanarCube.incidence D (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ε k *
          PlanarCube.incidence D (e (Sum.inl k)) (e (Sum.inr (Sum.inr w')))) =
      (PlanarCube.incidence D' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inr w'))) -
        ∑ k, PlanarCube.incidence D' (e' (Sum.inr (Sum.inr w))) (e' (Sum.inr (Sum.inl k))) *
          ε' k * PlanarCube.incidence D' (e' (Sum.inl k)) (e' (Sum.inr (Sum.inr w')))) * u w')
    (hW : ∀ w, CubeDegree.height (e' (Sum.inr (Sum.inr w))) =
        CubeDegree.height (e (Sum.inr (Sum.inr w))) ∧
      CubeDegree.qDegree (e' (Sum.inr (Sum.inr w))) =
        CubeDegree.qDegree (e (Sum.inr (Sum.inr w))))
    (i j : ℤ) : Nonempty (bracketHomology R D' i j ≃ₗ[R] bracketHomology R D i j) := by
  refine nonempty_bracketHomologyEquiv_of_matchings R h h'
    (e.trans (EnhancedState.equivSigma D).symm) (e'.trans (EnhancedState.equivSigma D').symm)
    (fun k => Units.mkOfMulEqOne (ε k) (ε k) (hε1 k))
    (fun k k' => by
      rw [incidence_eq_planarCube h]
      exact hε k k')
    (fun k => Units.mkOfMulEqOne (ε' k) (ε' k) (hε1' k))
    (fun k k' => by
      rw [incidence_eq_planarCube h']
      exact hε' k k')
    (fun w => Units.mkOfMulEqOne (u w) (u w) (hu w))
    (fun w w' => ?_) (fun w => ?_) i j
  · simp only [incidence_eq_planarCube h, incidence_eq_planarCube h', Equiv.trans_apply,
      Equiv.apply_symm_apply]
    have h1 := hB w w'
    have h2 := hu w'
    show _ = u w * u w' * _
    show _ - ∑ k, _ * ε' k * _ = u w * u w' * (_ - ∑ k, _ * ε k * _)
    linear_combination (-u w') * h1 - (PlanarCube.incidence D' (e' (Sum.inr (Sum.inr w)))
      (e' (Sum.inr (Sum.inr w'))) - ∑ k, PlanarCube.incidence D' (e' (Sum.inr (Sum.inr w)))
        (e' (Sum.inr (Sum.inl k))) * ε' k * PlanarCube.incidence D' (e' (Sum.inl k))
          (e' (Sum.inr (Sum.inr w')))) * h2
  · rw [height_eq_cube, height_eq_cube, qDegree_eq_cube, qDegree_eq_cube]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact hW w

/-- The Khovanov homologies of two oriented codes with the same numbers of positive and of
negative crossings are linearly equivalent as soon as the homologies of their brackets are. -/
theorem nonempty_homologyEquiv_of_bracketHomologyEquiv (R : Type u) [CommRing R]
    (o : D.Orientation) (o' : D'.Orientation)
    (hpos : (Finset.univ.filter fun c => D'.sign o' c = 1).card =
      (Finset.univ.filter fun c => D.sign o c = 1).card)
    (hneg : (Finset.univ.filter fun c => D'.sign o' c = -1).card =
      (Finset.univ.filter fun c => D.sign o c = -1).card)
    (key : ∀ i j : ℤ, Nonempty (bracketHomology R D' i j ≃ₗ[R] bracketHomology R D i j))
    (i j : ℤ) : Nonempty (homology R D' o' i j ≃ₗ[R] homology R D o i j) := by
  show Nonempty (bracketHomology R D' (i + (Finset.univ.filter fun c => D'.sign o' c = -1).card)
    (j - (Finset.univ.filter fun c => D'.sign o' c = 1).card +
      2 * (Finset.univ.filter fun c => D'.sign o' c = -1).card) ≃ₗ[R]
    bracketHomology R D (i + (Finset.univ.filter fun c => D.sign o c = -1).card)
      (j - (Finset.univ.filter fun c => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card))
  rw [← hpos, ← hneg]
  exact key _ _

end Triangle

variable {X Y : Σ D : PD, D.Orientation}

/-- **Khovanov homology under the third Reidemeister move.**  The Khovanov homologies of two
planar oriented codes that differ by an oriented third Reidemeister move are linearly equivalent
in every bidegree: the cubes of resolutions of the two codes have matchings that leave the same
complex up to signs, and the move keeps the numbers of positive and of negative crossings. -/
theorem nonempty_homologyEquiv_of_orientedTriangle (R : Type u) [CommRing R]
    {τ : Bool × Bool × Bool} (h : PD.IsOrientedMove (.inr (.inr τ)) X Y) (hX : X.1.IsPlanar)
    (hY : Y.1.IsPlanar) (i j : ℤ) :
    Nonempty (homology R Y.1 Y.2 i j ≃ₗ[R] homology R X.1 X.2 i j) := by
  have hpos := PD.card_filter_sign_eq_of_isOrientedMove_triangle h 1
  have hneg := PD.card_filter_sign_eq_of_isOrientedMove_triangle h (-1)
  obtain ⟨a, b, c, hab, hbc, hac, ea, eb, ec, hoa, hoc, -, -, -, hiso⟩ :=
    PD.flipsOrientedTriangle_iff.1 h
  have hT : KhovanovR3.IsTriangle X.1 a b c := ⟨hab, hbc, hac, ea, eb, ec⟩
  obtain ⟨e, Φ, hF, hl⟩ := KhovanovR3.exists_isFlipVia hT (PD.IsoCarrying.iso hiso)
  have hov : ¬ (X.1.isOver a = X.1.isOver b ∧ X.1.isOver b = X.1.isOver c) := by
    rintro ⟨h1, h2⟩
    rw [hoa] at h1
    rw [← h1, hoc] at h2
    exact Bool.noConfusion h2
  obtain ⟨K, K', Wt, _, _, _, _, _, e₁, e₂, ε, ε', u, hε1, hε1', hu, hε, hε', hB, -, -, hW⟩ :=
    KhovanovR3.exists_cube_matchings_of_isFlipVia hT hF hl hX hY hov CubeRelabel.mulCoeff_comm
      CubeRelabel.comulCoeff_comm ReidemeisterII.isUnital_mulCoeff_comulCoeff
  exact nonempty_homologyEquiv_of_bracketHomologyEquiv R X.2 Y.2 hpos hneg
    (fun i j => nonempty_bracketHomologyEquiv_of_cube_matchings R hX hY e₁ e₂ ε ε' u hε1 hε1' hu
      hε hε' hB hW i j) i j

/-- **Khovanov homology along one step of a chain.**  The Khovanov homologies of two planar
oriented codes that differ by a relabelling or by one oriented Reidemeister move are linearly
equivalent in every bidegree. -/
theorem nonempty_homologyEquiv_of_isPlanarStep (R : Type u) [CommRing R]
    (h : PD.IsPlanarStep X Y) (i j : ℤ) :
    Nonempty (homology R X.1 X.2 i j ≃ₗ[R] homology R Y.1 Y.2 i j) := by
  have key : ∀ (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)
      (X Y : Σ D : PD, D.Orientation), PD.IsOrientedMove τ X Y → X.1.IsPlanar → Y.1.IsPlanar →
      Nonempty (homology R Y.1 Y.2 i j ≃ₗ[R] homology R X.1 X.2 i j) := by
    intro τ X Y hm hX hY
    rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | τ
    · exact nonempty_homologyEquiv_of_orientedCurl R hm hX hY i j
    · exact nonempty_homologyEquiv_of_orientedBigon R hm hX hY i j
    · exact nonempty_homologyEquiv_of_orientedTriangle R hm hX hY i j
  obtain ⟨hX, hY, hiso | ⟨τ, hm | hm⟩⟩ := h
  · obtain ⟨E⟩ := nonempty_homologyEquiv_of_isoCarrying R hiso hX i j
    exact ⟨E.symm⟩
  · obtain ⟨E⟩ := key τ X Y hm hX hY
    exact ⟨E.symm⟩
  · exact key τ Y X hm hY hX

/-- **Khovanov homology along a chain of Reidemeister moves.**  The Khovanov homologies of two
oriented codes that are joined by a chain of relabellings and oriented Reidemeister moves
through planar codes are linearly equivalent in every bidegree. -/
theorem nonempty_homologyEquiv_of_planarChain (R : Type u) [CommRing R]
    (h : PD.PlanarChain X Y) (i j : ℤ) :
    Nonempty (homology R X.1 X.2 i j ≃ₗ[R] homology R Y.1 Y.2 i j) := by
  induction h with
  | refl => exact ⟨LinearEquiv.refl R _⟩
  | tail _ hstep ih =>
    obtain ⟨E₁⟩ := ih
    obtain ⟨E₂⟩ := nonempty_homologyEquiv_of_isPlanarStep R hstep i j
    exact ⟨E₁.trans E₂⟩

end KhovanovB
