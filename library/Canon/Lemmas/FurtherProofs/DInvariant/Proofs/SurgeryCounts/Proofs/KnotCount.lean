import Canon.Lemmas.FloerTheory.SlopeFillings.Reversed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MeridianDescent.Proofs.SeifertMap

/-!
# Counts under surgery on a null-homologous knot

Let a count of closed oriented 3-manifolds be subadditive in surgery triangles, blind to the
orientation, and under a positive surgery on a Seifert framed tube at least multiply by the
coefficient.  By the dual knot a surgery with coefficient `±1` does not raise it, by the triangles
a positive one at most multiplies by the coefficient; so every surgery multiplies the count by the
absolute value of its coefficient.

## Main results

* `FurtherProofs.DInvariant.SurgeryCounts.count_eq_natAbs_mul`
-/

open scoped Manifold ContDiff

open Manifold3 FloerTheory FurtherProofs.DInvariant.FloerTheory.InfinityLarge
  FurtherProofs.DInvariant.FloerTheory.MeridianDescent

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryCounts

variable (n : BordismB.ClosedOrientedManifold 3 → ℤ)
  (hneg : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
    n { carrier := M.carrier, orientation := -M.orientation } = n M)
  (hlarge : ∀ (Y N : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
    (T : Knot.Tube K) (u : C(↥K.complement, Circle)) (c : ℕ),
    IsRationalHomologySphere (𝓡 3) Y.carrier → T.PreservesOrientation Y.orientation →
    IsSeifertMap T u → 0 < c →
    IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation →
    (c : ℤ) * n Y ≤ n N)
  (htri : ∀ (Y N N' : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
    (T : Knot.Tube K) (a : ℤ), IsRationalHomologySphere (𝓡 3) Y.carrier →
    IsRationalHomologySphere (𝓡 3) N.carrier → IsRationalHomologySphere (𝓡 3) N'.carrier →
    IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
    IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation →
    n N' ≤ n Y + n N)
  {Y N : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) Y.carrier 1} {T : Knot.Tube K}
  {u : C(↥K.complement, Circle)}

include hneg hlarge in
/-- The surgery with coefficient `1` does not raise the count. -/
theorem count_le_of_one_surgery (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (hu : IsSeifertMap T u)
    (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => 1) (fun _ => 1) N.orientation) :
    n N ≤ n Y := by
  have hNq := (firstHomologyOrder_of_isSeifertMap hY hN.2.1 hu hN).2 one_ne_zero
  obtain ⟨K', U, v, hU, hv, hback⟩ := exists_isSeifertMap_dual hu (.inl rfl) hN
  obtain ⟨v', hv'⟩ := exists_isSeifertMap_conj hv
  have h := hlarge { carrier := N.carrier, orientation := -N.orientation }
    { carrier := Y.carrier, orientation := -Y.orientation } K' U.conj v' 1 hNq
    (fun i => Knot.Tube.conj_preserves_neg (hU i)) hv' one_pos
    (by simpa using SlopeFillings.isOrientedDehnSurgery_reversed hback)
  rwa [hneg Y hY, hneg N hNq, Nat.cast_one, one_mul] at h

include hneg hlarge htri

/-- A positive surgery at most multiplies the count by the coefficient. -/
theorem count_le_mul (hY : IsRationalHomologySphere (𝓡 3) Y.carrier) (hu : IsSeifertMap T u)
    (c : ℕ) (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ) + 1) (fun _ => 1)
      N.orientation) : n N ≤ (c + 1) * n Y := by
  induction c generalizing N with
  | zero =>
    have := count_le_of_one_surgery n hneg hlarge hY hu (N := N) (by simpa using hN)
    simpa using this
  | succ c ih =>
    have hT := hN.2.1
    obtain ⟨N', hN'⟩ := exists_closed_isOrientedDehnSurgery Y T hT (p := fun _ => (c : ℤ) + 1)
      (q := fun _ => 1) fun _ => isCoprime_one_right
    have h := htri Y N' N K T (c + 1) hY
      ((firstHomologyOrder_of_isSeifertMap hY hT hu hN').2 (by omega))
      ((firstHomologyOrder_of_isSeifertMap hY hT hu hN).2 (by omega)) hN' (by simpa using hN)
    have := ih hN'
    push_cast
    linarith

/-- **Surgery on a null-homologous knot** multiplies the count by the coefficient. -/
theorem count_eq_natAbs_mul (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (hu : IsSeifertMap T u) {a : ℤ} (ha : a ≠ 0)
    (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation) :
    n N = a.natAbs * n Y := by
  have hpos : ∀ (Y N : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
      (T : Knot.Tube K) (u : C(↥K.complement, Circle)) (c : ℕ),
      IsRationalHomologySphere (𝓡 3) Y.carrier → IsSeifertMap T u → 0 < c →
      IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation →
      n N = c * n Y := fun Y N K T u c hY hu hc hN => by
    obtain ⟨c, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    refine le_antisymm ?_ (hlarge Y N K T u _ hY hN.2.1 hu hc hN)
    have := count_le_mul n hneg hlarge htri hY hu c (N := N) (by simpa using hN)
    simpa using this
  obtain ⟨c, rfl | rfl⟩ := a.eq_nat_or_neg
  · simpa using hpos Y N K T u c hY hu (by omega) hN
  · have hNq := (firstHomologyOrder_of_isSeifertMap hY hN.2.1 hu hN).2 ha
    obtain ⟨v, hv⟩ := exists_isSeifertMap_conj hu
    have h := hpos { carrier := Y.carrier, orientation := -Y.orientation }
      { carrier := N.carrier, orientation := -N.orientation } K T.conj v c hY hv (by omega)
      (by simpa using SlopeFillings.isOrientedDehnSurgery_reversed hN)
    rw [hneg Y hY, hneg N hNq] at h
    simpa using h

end FurtherProofs.DInvariant.SurgeryCounts
