import Canon.Lemmas.LieSuper.Kac.CartanDatumExists
import Canon.Lemmas.LieSuper.Kac.ExceptionalDatum
import Canon.Lemmas.LieSuper.Kac.OrthosymplecticRecognition
import Canon.Lemmas.LieSuper.Kac.SpecialLinearDatum
import Canon.Lemmas.LieSuper.Ladder.BasicSimple
import Canon.Lemmas.LieSuper.Ladder.DTwoOneKilling

/-!
# The simple Lie superalgebras with a Killing form that is not zero

Kac's classification, in the form used for Vogel's element: a simple Lie superalgebra of finite
dimension over an algebraically closed field of characteristic zero that is metrized by some
form and whose Killing form is not zero is a Lie algebra or is isomorphic to `sl(m|n)` with
`m ≠ n`, to `osp(m|2n)`, to `G(3)` or to `F(4)`; so it is basic simple, and the character of
Vogel's element `vogelU` vanishes on it.

The proof assembles the parts of the classification: a simple Lie superalgebra with an odd part
and a Killing form that is not zero has Chevalley generators whose matrix is the Gram matrix of
the distinguished simple roots of one of the six families
(`LieSuperalgebraB.IsSimple.exists_cartanDatum_of_killing_ne_zero`), and a simple Lie
superalgebra with such generators is isomorphic to the model of the family.

## Main results

* `LieSuperalgebraB.IsSimple.isBasicSimple_of_exists_cartanDatum`: recognition by Chevalley
  generators.
* `LieSuperalgebraB.IsSimple.isBasicSimple_of_killing_ne_zero`: the classification.
* `LieSuperalgebraB.IsSimple.vogelCharacter_vogelU_of_killing_ne_zero`: the character of
  `vogelU` vanishes.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {L : Type*} [AddCommGroup L]
  [Module K L] [FiniteDimensional K L] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **Recognition by Chevalley generators.** A finite-dimensional simple Lie superalgebra with
Chevalley generators whose matrix is, up to a rescaling of its rows, the Gram matrix of the
distinguished simple roots of `sl(a + 1 | b + 1)` with `a ≠ b`, of `osp(2m + 1 | 2n)`,
`osp(2 | 2n)` or `osp(2m | 2n)`, of `G(3)` or of `F(4)` is isomorphic to that algebra, so it is
basic simple. -/
theorem IsSimple.isBasicSimple_of_exists_cartanDatum (hs : g.IsSimple)
    (hd : (∃ a b : ℕ, a ≠ b ∧ ∃ d : g.CartanDatum (Fin (a + b + 1)),
        d.HasGram (gramA K a b) (parityAt (a + b + 1) a)) ∨
      (∃ m n : ℕ, 1 ≤ n ∧ ∃ d : g.CartanDatum (Fin (n + m)),
        d.HasGram (gramB K m n) (parityAt (n + m) (n - 1))) ∨
      (∃ n : ℕ, 1 ≤ n ∧ ∃ d : g.CartanDatum (Fin (n + 1)),
        d.HasGram (gramC K n) (parityAt (n + 1) 0)) ∨
      (∃ m n : ℕ, 2 ≤ m ∧ 1 ≤ n ∧ ∃ d : g.CartanDatum (Fin (n + m)),
        d.HasGram (gramD K m n) (parityAt (n + m) (n - 1))) ∨
      (∃ d : g.CartanDatum (Fin 3), d.HasGram (gramG K) (parityAt 3 0)) ∨
      ∃ d : g.CartanDatum (Fin 4), d.HasGram (gramF K) (parityAt 4 0)) : g.IsBasicSimple := by
  refine ⟨inferInstance, hs, ?_⟩
  rcases hd with ⟨a, b, hab, d, hd⟩ | ⟨m, n, hn, d, hd⟩ | ⟨n, hn, d, hd⟩ |
    ⟨m, n, hm, hn, d, hd⟩ | ⟨d, hd⟩ | ⟨d, hd⟩
  · exact Or.inr (Or.inl ⟨a + 1, b + 1, by omega, d.isSl_of_hasGram hab hs hd⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * m + 1, n, d.isOsp_of_hasGram_gramB hn hs hd⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, n, d.isOsp_of_hasGram_gramC hn hs hd⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2 * m, n, d.isOsp_of_hasGram_gramD hm hn hs hd⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (d.isGThree_of_hasGram hs hd))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (d.isFFour_of_hasGram hs hd))))))

/-- **The simple Lie superalgebras with a Killing form that is not zero** (Kac). A simple Lie
superalgebra of finite dimension over an algebraically closed field of characteristic zero that
is metrized by some form and whose Killing form, the supertrace of `ad x ∘ ad y`, is not zero,
is basic simple: it is a Lie algebra, or it is isomorphic to `sl(m|n)` with `m ≠ n`, to
`osp(m|2n)`, to `G(3)` or to `F(4)`. -/
theorem IsSimple.isBasicSimple_of_killing_ne_zero (hs : g.IsSimple) (h : g.IsMetrized B)
    (hK : ∃ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) ≠ 0) : g.IsBasicSimple := by
  by_cases hodd : g.part 1 = ⊥
  · exact ⟨inferInstance, hs, Or.inl hodd⟩
  · exact hs.isBasicSimple_of_exists_cartanDatum
      (hs.exists_cartanDatum_of_killing_ne_zero h hK hodd)

/-- **The character of Vogel's element vanishes on the simple Lie superalgebras with a Killing
form that is not zero.** For a simple Lie superalgebra `g` of finite dimension over an
algebraically closed field of characteristic zero whose Killing form is not zero, and every form
`B` that metrizes `g`, the character of `g` and `B` at the element `vogelU` of `Λ` is zero: `g`
is basic simple, and it is not a `D(2,1;α)`, whose Killing form is zero. -/
theorem IsSimple.vogelCharacter_vogelU_of_killing_ne_zero [Algebra ℚ K] (hs : g.IsSimple)
    (h : g.IsMetrized B) (hK : ∃ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) ≠ 0) :
    g.vogelCharacter B Jacobi.Lambda.vogelU = 0 := by
  refine (hs.isBasicSimple_of_killing_ne_zero h hK).vogelCharacter_vogelU ?_ h
  rintro ⟨α, hα⟩
  obtain ⟨x, y, hxy⟩ := hK
  exact hxy (hα.supertrace_bracket_comp_bracket x y)

end LieSuperalgebraB
