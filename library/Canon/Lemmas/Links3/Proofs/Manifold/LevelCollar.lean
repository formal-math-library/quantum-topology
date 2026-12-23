import Canon.Manifold.BicollarSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar

/-!
# Collars of the zero set of a regular function

For a regular function on space, `Canon.RegularFunction.LevelCollar` is a collar of the zero set
along which the function changes sign.  These are exactly the smooth bicollars
`Manifold.IsBicollarBounding` of the zero set, placed in space by the inclusion, that bound the
region where the function is negative.
-/

open Function Set
open scoped Manifold ContDiff

namespace Published3.Links

/-- A map is a collar of the zero set of a regular function, along which the function changes sign,
exactly when it is a smooth bicollar that starts at the points of the zero set and bounds the region
where the function is negative. -/
theorem exists_levelCollar_toFun_eq_iff (f : Canon.RegularFunction)
    (C : f.ZeroSet × ℝ → EuclideanSpace ℝ (Fin 3)) :
    (∃ L : f.LevelCollar, L.toFun = C) ↔
      Manifold.IsBicollarBounding (𝓡 2) (𝓡 3) C {x | f.toFun x < 0} ∧
        ∀ p : f.ZeroSet, C (p, 0) = p.1 := by
  constructor
  · rintro ⟨L, rfl⟩
    exact ⟨⟨L.isLocalDiffeomorph, L.injective, f.isOpen_lowSide, L.isSideCollar.frontier_eq,
      L.neg_iff⟩, L.apply_zero⟩
  · rintro ⟨⟨hd, hi, -, -, hn⟩, h0⟩
    have hn' (p : f.ZeroSet) (t : ℝ) : f.toFun (C (p, t)) < 0 ↔ t < 0 := hn p t
    have hz (p : f.ZeroSet) (t : ℝ) : f.toFun (C (p, t)) = 0 ↔ t = 0 := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact congrArg Prod.snd (hi ((h0 ⟨C (p, t), h⟩).symm))
      · rw [h, h0]
        exact p.2
    refine ⟨⟨C, hd, hi, h0, hn', fun p t => ?_⟩, rfl⟩
    rw [← not_le, le_iff_lt_or_eq, hn', hz, ← le_iff_lt_or_eq, not_le]

end Published3.Links
