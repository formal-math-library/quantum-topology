/-
The comparison from the limit at the polygons of feet of braid words.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.AssemblyLimit
import Canon.Lemmas.Jacobi.Strands.BraidWord.Conjugate
import Canon.Lemmas.Jacobi.Strands.BraidWord.Letters
import Canon.Lemmas.Jacobi.Strands.ChordImage

/-!
# The comparison from the limit at the polygons of braid words

The holonomy of the polygon of a word is the product of the half turns of its letters.  When the
half turns are the generators of a braiding pair conjugated along a chain, the holonomy of a word is
the image of its braid twisted by the chain.  So it is enough that the series of knots in a thin
ring tends to the closure of the holonomy of a word of the braid, less the full twists of the ring,
times the value of the ring.

## Main results

* `Jacobi.chordImage_halfTurnWord`: the holonomy of a word as a product of letters.
* `Jacobi.chordImage_halfTurnWord_eq_twist`: the holonomy of a word as a twisted image of its braid.
* `Jacobi.exists_comparison_of_word_limit`: the comparison.
-/

open scoped Manifold Topology
open Filter

noncomputable section

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace GradedCompletion Braid BraidGroup

variable {L : ∀ n, Fin (n - 1) × Bool → BraidRep.Semi ℂ n}
  (hright : ∀ n a, (L n a).right = adjSwap n a.1)
  (hleft : ∀ n a, (L n a).left.val = Strands.chordImage ℂ (Fin n) (Strands.halfTurn n a))

include hright hleft in
/-- The holonomy of a word is the left part of the product of its letters. -/
theorem chordImage_halfTurnWord (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Strands.chordImage ℂ (Fin n) (Strands.halfTurnWord n w) = (w.map (L n)).prod.left.val := by
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, SemidirectProduct.one_left, Units.val_one]
    exact map_one _
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, SemidirectProduct.mul_left, Units.val_mul, hleft, hright,
      permAut_apply, val_pullU, ← ih, Strands.pull_chordImage,
      show (fun c => some ((adjSwap n a.1).symm c)) = fun c => some (adjSwap n a.1 c) by
        funext c; rw [show (adjSwap n a.1).symm = adjSwap n a.1 from Equiv.swap_inv _ _],
      ← map_mul]
    rfl

variable {E : ∀ n, (CompletedChordAlgebra ℂ (Fin n))ˣ} {Φc : (CompletedChordAlgebra ℂ (Fin 3))ˣ}
  {r : (CompletedChordAlgebra ℂ (Fin 2))ˣ} (hP : IsBraidingPair ℂ Φc r)
  (hfirst : ∀ n (a : Fin (n - 1) × Bool) (i : Fin (n + 1 - 1)), i.val = a.1.val →
    L (n + 1) (i, a.2) = BraidRep.conjBy (E (n + 1))
      (SemidirectProduct.inl (pullU ℂ (BraidRep.addLast n) (L n a).left) *
        SemidirectProduct.inr (adjSwap (n + 1) i)))
  (hlast : ∀ m b, L (m + 2) (⟨m, by omega⟩, b) =
    BraidRep.conjBy (pullU ℂ (BraidRep.addLast (m + 1)) (E (m + 1)) * E (m + 2))
      (BraidRep.signedGen hP (n := m + 2) (⟨m, by omega⟩, b)))

include hright hleft hfirst hlast in
/-- **The holonomy of a word is the image of its braid twisted by the chain.** -/
theorem chordImage_halfTurnWord_eq_twist (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Strands.chordImage ℂ (Fin n) (Strands.halfTurnWord n w) =
      ((BraidRep.chain E n)⁻¹).val *
        ((braidRepOfPair hP n (BraidGroup.mk n (FreeGroup.mk w))).left).val *
          permute ℂ (toPerm n (BraidGroup.mk n (FreeGroup.mk w))) (BraidRep.chain E n).val := by
  rw [chordImage_halfTurnWord hright hleft n w,
    BraidRep.wordProd_eq_conj E hP L hfirst hlast n w, BraidRep.left_conjBy, right_braidRepOfPair,
    Units.val_mul, Units.val_mul]
  rfl

variable {a : CompletedChordAlgebra ℂ (Fin 2)} {u : CompletedChordAlgebra ℂ (Fin 1)}

include hright hleft in
/-- **The comparison from the limit at polygons of words.**  If the series of configuration space
integrals of knots in a ring with `m` full twists tends to the closure of the holonomy of a word of
the braid less the twists times the value of the ring, and the half turns are the letters of the
pair `(Φc, exp (a / 2))` along a chain, then the anomaly is the symmetrization of a two-legged
series whose substitution in the Kontsevich integral of a knot is the corrected series. -/
theorem exists_comparison_of_word_limit
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 2)) 1 a =
      ChordAlgebra.of ℂ (Fin 2) (StrandChord.Diagram.chord 0 1))
    (h0 : component (ChordAlgebra.degreePart ℂ (Fin 2)) 0 a = 0)
    (hsym : pull ℂ ![some 1, some 0] a = a)
    (hd : ∀ i : Fin 3, delete ℂ i Φc.val = 1)
    (hs : Φc.val * permute ℂ (Equiv.swap 0 2) Φc.val = 1)
    (hs' : permute ℂ (Equiv.swap 0 2) Φc.val * Φc.val = 1)
    (hp : addStrand ℂ 0 Φc.val * double ℂ 1 Φc.val * addStrand ℂ 3 Φc.val =
      double ℂ 2 Φc.val * double ℂ 0 Φc.val)
    (hh : permute ℂ (finRotate 3) Φc.val *
          double ℂ 1 (exp (algebraMap ℚ ℂ 2⁻¹ • a)) * Φc.val =
        exp (algebraMap ℚ ℂ 2⁻¹ • pull ℂ (pairOn 0 2) a) *
          permute ℂ (Equiv.swap 0 1) Φc.val *
          exp (algebraMap ℚ ℂ 2⁻¹ • pull ℂ (pairOn 0 1) a))
    (hconj : ∀ (r : (CompletedChordAlgebra ℂ (Fin 2))ˣ) (hP : IsBraidingPair ℂ Φc r),
      r.val = exp (algebraMap ℚ ℂ 2⁻¹ • a) →
      (∀ n (x : Fin (n - 1) × Bool) (i : Fin (n + 1 - 1)), i.val = x.1.val →
        L (n + 1) (i, x.2) = BraidRep.conjBy (E (n + 1))
          (SemidirectProduct.inl (pullU ℂ (BraidRep.addLast n) (L n x).left) *
            SemidirectProduct.inr (adjSwap (n + 1) i))) ∧
      ∀ m b, L (m + 2) (⟨m, by omega⟩, b) =
        BraidRep.conjBy (pullU ℂ (BraidRep.addLast (m + 1)) (E (m + 1)) * E (m + 2))
          (BraidRep.signedGen hP (n := m + 2) (⟨m, by omega⟩, b)))
    {m : ℤ} (hu : component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 u = 1)
    (hu1 : component (ChordAlgebra.degreePart ℂ (Fin 1)) 1 u =
      ((m : ℂ) / 2) • ChordAlgebra.of ℂ (Fin 1) (StrandChord.Diagram.chord 0 0))
    (hlimit : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n)
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosedBraidFrom w f C →
      ∃ (K : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (w' : List (Fin (n - 1) × Bool)),
        BraidGroup.mk n (FreeGroup.mk w') =
          BraidGroup.mk n (FreeGroup.mk w) * dualGarside n ^ ((n : ℤ) * -m) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), C.IsotopicB (K ε)) ∧
        ∀ (d : ℕ) (ℓ : Module.Dual ℂ (ClosedSpace ℂ)),
          Tendsto (fun ε => ℓ (component _ d (knotConfigurationSeries ℂ (K ε)))) (𝓝[>] (0 : ℝ))
            (𝓝 (ℓ (component _ d
              (braidClosure ℂ (toPerm n (BraidGroup.mk n (FreeGroup.mk w))) (f 0)
                (Strands.chordImage ℂ (Fin n) (Strands.halfTurnWord n w') *
                  pull ℂ (fun _ => some 0) u)))))) :
    ∃ β : GradedCompletion (degreePart ℂ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
      ∀ Φ, IsPerChordSubstitution ℂ β Φ →
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse → anomalyCorrectedSeries ℂ K =
            Φ (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)) := by
  refine exists_comparison_of_tendsto h1 h0 hsym hd hs hs' hp hh (m := m) hu hu1
    fun r hP hr n w f C hC => ?_
  obtain ⟨K, w', hw', hiso, hlim⟩ := hlimit n w f C hC
  obtain ⟨hfirst, hlast⟩ := hconj r hP hr
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 :=
    Nat.exists_eq_add_one_of_ne_zero fun h => (h ▸ f 0).elim0
  refine ⟨K, BraidRep.chain E (N + 1), hiso, fun d ℓ => ?_⟩
  have htwist := chordImage_halfTurnWord_eq_twist hright hleft hP hfirst hlast (N + 1) w'
  have hperm : toPerm (N + 1) (BraidGroup.mk (N + 1) (FreeGroup.mk w) *
      dualGarside (N + 1) ^ (((N + 1 : ℕ) : ℤ) * -m)) =
        toPerm (N + 1) (BraidGroup.mk (N + 1) (FreeGroup.mk w)) := by
    push_cast
    rw [BraidRep.toPerm_mul_dualGarside_zpow]
  rw [hw', hperm] at htwist
  rw [← htwist]
  exact hlim d ℓ

end Jacobi

end
