/-
Lee's isomorphism at a named triangle with the last crossing negative.
-/
import Canon.Khovanov.TransverseInvariance
import Canon.Lemmas.Khovanov.Transverse.SignTransport
import Canon.Lemmas.Khovanov.Transverse.TriangleConfiguration
import Canon.Lemmas.Khovanov.Transverse.TriangleIsomorphism

/-!
# Lee's isomorphism at a named triangle

At a triangle at the last three crossings with the last crossing negative Lee's isomorphism
exists for any directions that the correspondence carries to each other.

## Main results

* `KhovanovB.exists_triangleEquiv_of_position`: the isomorphism.
-/

open Diagram

namespace KhovanovB

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {a b c : D.Crossing}
  {x y z : D.Dart} {f : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} {Ψ : D.Dart → D'.Dart}

/-- Lee's isomorphism at a triangle in position, with its values and with representatives. -/
theorem exists_triangleEquiv_of_position (hpos : IsTrianglePosition D o a b c x y z)
    (hf : ∀ k, (f k : ℕ) = if k = a then (b : ℕ) else if k = b then (a : ℕ) else (k : ℕ))
    (hΨ : D.IsOmega3At D' x y z f r Ψ)
    (hout : ∀ k i, o'.out (f k, i + r k) = o.out (k, i))
    (b₁ : (D.resolve c false).Crossing) (hb₁ : (b₁ : ℕ) = b)
    (a₂ : ((D.resolve c false).resolve b₁ false).Crossing) (ha₂ : (a₂ : ℕ) = a) (i j : ℤ) :
    ∃ (J : (EnhancedState D → ℤ) →ₗ[ℤ] (EnhancedState D' → ℤ))
      (e : homology ℤ D o i j ≃ₗ[ℤ] homology ℤ D' o' i j),
      IsTriangleIdentification D D' a b c x y z f Ψ J ∧
      (∀ p q : ℤ, ∀ v ∈ LinearMap.range (resolveIncl ℤ D c true) ⊓ bracketPiece ℤ D p q,
        J v ∈ bracketPiece ℤ D' p q) ∧
      LinearMap.range (resolveIncl ℤ D' (f c) true) ≤
        (LinearMap.range (resolveIncl ℤ D c true)).map J ∧
      (∀ z' : shiftedCycles ℤ D o i j, ∃ (z₀ : shiftedCycles ℤ D o i j)
        (v v' : EnhancedState D → ℤ),
        v ∈ LinearMap.range (resolveIncl ℤ D c false ∘ₗ
            resolveIncl ℤ (D.resolve c false) b₁ false ∘ₗ
            resolveIncl ℤ ((D.resolve c false).resolve b₁ false) a₂ true) ∧
        v' ∈ LinearMap.range (resolveIncl ℤ D c true) ∧
        z₀.1 = v + splitOff ℤ D a x false (edgeMap ℤ D b v) + v' ∧
        cycleClass ℤ D o i j z₀ = cycleClass ℤ D o i j z') ∧
      ∀ ζ : shiftedCycles ℤ D o i j,
        ∀ v ∈ LinearMap.range (resolveIncl ℤ D c false ∘ₗ
            resolveIncl ℤ (D.resolve c false) b₁ false ∘ₗ
            resolveIncl ℤ ((D.resolve c false).resolve b₁ false) a₂ true),
        ∀ v' ∈ LinearMap.range (resolveIncl ℤ D c true),
          ζ.1 = v + splitOff ℤ D a x false (edgeMap ℤ D b v) + v' →
          ∃ h, e (cycleClass ℤ D o i j ζ) = cycleClass ℤ D' o' i j
            ⟨J v + splitOff ℤ D' (f a) (f b, x.2 + 2 + r b) false (edgeMap ℤ D' (f b) (J v)) +
              J v', h⟩ := by
  obtain ⟨ha3, hb2, hc1, hx, hyz, hox, hoy, hoz, -⟩ := hpos
  obtain ⟨h12, h23, h13, e1, e2, e3, -, -, -, -, hl⟩ := id hΨ
  let o'' : D'.Orientation :=
    ⟨o'.out, o'.out_edge, o'.out_opp, fun l => o.loopDir (Fin.cast hl l)⟩
  have hs : ∀ k, D'.sign o'' (f k) = D.sign o k := fun k =>
    PD.sign_eq_of_rotate o o'' k (f k) (r k) (fun t => hΨ.2.2.2.2.2.2.2.1 (k, t))
      fun t => hout k t
  exact exists_triangleEquiv ℤ o o'' a b c ha3 hb2 hc1 x y z hx hyz hox hoy hoz f hf r Ψ
    hΨ b₁ hb₁ a₂ ha₂ hs i j

end KhovanovB
