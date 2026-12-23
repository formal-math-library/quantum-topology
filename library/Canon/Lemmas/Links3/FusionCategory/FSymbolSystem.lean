import Canon.FusionMat.Monoidal
import Canon.Published3.FusionCategory.FSymbolSystem

/-!
# Systems of F-symbols and the matrix model

The laws of a system of F-symbols are those of the matrix model of `Canon.FusionMat.Monoidal`, and
the inverse F-symbols of a system are determined by the rest of it.
-/

universe v u

namespace Published3.FSymbolSystem

variable {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S]

/-- The laws of a system of F-symbols are those under which the matrix model of the semisimple
category with the simple objects `S` is a monoidal category. -/
theorem coherent (T : FSymbolSystem k S) : FusionMat.Coherent T.N T.F T.FInv T.vacuum :=
  ⟨T.F_support, fun s t u w v x y q p => T.pentagon s t u w v x y q p,
    ⟨T.F_mul_FInv, T.FInv_mul_F⟩, T.triangle, T.vacuum_left, T.vacuum_right⟩

/-- Two systems with the same fusion rules, vacuum and F-symbols are equal. -/
theorem eq_of_F_eq {T T' : FSymbolSystem k S} (hN : T.N = T'.N) (h1 : T.vacuum = T'.vacuum)
    (hF : T.F = T'.F) : T = T' := by
  have hG : T.FInv = T'.FInv := by
    funext a b c d f e
    by_cases h : T.N a b e ∧ T.N e c d ∧ T.N b c f ∧ T.N a f d
    · have h' : FSymbol.IsInverse T.N T.F T'.FInv := by
        constructor
        · intro a b c d e e'
          rw [hF, T'.F_mul_FInv]
          exact if_congr (by rw [hN]) rfl rfl
        · intro a b c d f f'
          rw [hF, T'.FInv_mul_F]
          exact if_congr (by rw [hN]) rfl rfl
      exact FSymbol.IsInverse.eq_of_isInverse ⟨T.F_mul_FInv, T.FInv_mul_F⟩ h' h.1 h.2.1 h.2.2.1
        h.2.2.2
    · have h0 : T.FInv a b c d f e = 0 := by
        by_contra hne
        exact h (T.FInv_support _ _ _ _ _ _ hne)
      have h0' : T'.FInv a b c d f e = 0 := by
        by_contra hne
        exact h (hN ▸ T'.FInv_support _ _ _ _ _ _ hne)
      rw [h0, h0']
  cases T
  cases T'
  cases hN
  cases h1
  cases hF
  cases hG
  congr!

end Published3.FSymbolSystem
