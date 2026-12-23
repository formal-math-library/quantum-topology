import Canon.Lemmas.KLR.PermWord
import Canon.Lemmas.KLR.PolynomialRep

/-!
# The basis theorem for the ring `R(ν)` of a graph

For a simple graph `G` and a domain `k`, the polynomial representation `KLRAlgebra.polyRep` of
`KLRAlgebra (graphDatum G) ν` satisfies the hypotheses of `KLRAlgebra.basisOfPolyRep`. Hence the
products `τ_v x^e 1_i`, for the permutations `v` of the strands (each with its reduced word
`permWord v`), the exponents `e` and the sequences `i`, are a basis of `R(ν)`
(Khovanov–Lauda I, Theorem 2.5), and the products along any reduced words with different
permutations are linearly independent.

## Main results

* `KLRAlgebra.graphBasis`: the basis `τ_v x^e 1_i` of `KLRAlgebra (graphDatum G) ν`.
* `KLRAlgebra.linearIndependent_tauWord_graph`: independence for any reduced words.
-/

universe u v

open MvPolynomial

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] [IsDomain k] (G : SimpleGraph I)
  {o : I → I → Prop} {ν : Multiset I}

/-- The factor of a crossing of strands of different colours does not vanish. -/
theorem edgeFactor_X_ne_zero {σ : Type*} (o : I → I → Prop) (c d : I) {p q : σ} (hpq : p ≠ q) :
    (edgeFactor G o c d (X p) (X q) : MvPolynomial σ k) ≠ 0 := by
  classical
  unfold edgeFactor
  split_ifs
  · intro h
    have h1 := congrArg (MvPolynomial.eval fun b => if b = p then (1 : k) else 0) h
    simp [hpq.symm] at h1
  · exact one_ne_zero

variable {G}

omit [IsDomain k] in
/-- In the polynomial representation the idempotent `1_i` is the identity on the summand of `i`. -/
theorem polyRep_idem_apply_same (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c)) (i : Seq ν)
    (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) :
    polyRep G o ho (idem (graphDatum G) i) F i = F i := by
  classical
  rw [polyRep_idem_apply, Pi.single_eq_same]

omit [IsDomain k] in
/-- In the polynomial representation the idempotent `1_i` has zero component in the summand of every
other sequence. -/
theorem polyRep_idem_apply_of_ne (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c)) (i : Seq ν)
    (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k) (j : Seq ν) (h : j ≠ i) :
    polyRep G o ho (idem (graphDatum G) i) F j = 0 := by
  classical
  rw [polyRep_idem_apply, Pi.single_eq_of_ne h]

omit [IsDomain k] in
/-- In the polynomial representation the dot on the strand `b` multiplies every summand by the
variable `X b`. -/
theorem polyRep_dotSum_apply (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c))
    (b : Fin (Multiset.card ν)) (F : Seq ν → MvPolynomial (Fin (Multiset.card ν)) k)
    (j : Seq ν) : polyRep G o ho (dotSum (graphDatum G) b) F j = X b * F j := by
  rw [polyRep_dotSum, polDot_apply]

/-- In the polynomial representation the crossing `τ_{a,i}` takes `f` in the summand of `i` to
`(α s_a f + β f) / (X a - X (a+1))` in the summand of `s_a i`, with `α ≠ 0` and with `β = 0`
unless `s_a i = i`. -/
theorem exists_polyRep_cross_apply (ho : ∀ c d, G.Adj c d → (o c d ↔ ¬ o d c))
    (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
      (X (lo a) - X (hi a)) * polyRep G o ho (cross (graphDatum G) a i) F (i.swap a) =
        α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i := by
  classical
  have hX : (X (lo a) - X (hi a) : MvPolynomial (Fin (Multiset.card ν)) k) ≠ 0 :=
    sub_ne_zero.2 fun h => lo_ne_hi a (X_injective h)
  by_cases hc : i (lo a) = i (hi a)
  · refine ⟨-1, 1, neg_ne_zero.2 one_ne_zero, fun h => absurd (Seq.swap_eq_self hc) h,
      fun F => ?_⟩
    rw [polyRep_cross_apply, Pi.single_eq_same, crossOp, hc, colourOp_self,
      Soergel.demazure_spec]
    ring
  · refine ⟨(X (lo a) - X (hi a)) * edgeFactor G o (i (lo a)) (i (hi a)) (X (lo a)) (X (hi a)),
      0, mul_ne_zero hX (edgeFactor_X_ne_zero G o _ _ (lo_ne_hi a)), fun _ => rfl, fun F => ?_⟩
    rw [polyRep_cross_apply, Pi.single_eq_same, crossOp, colourOp_of_ne G o hc]
    ring

variable (G)

/-- **The basis theorem** (Khovanov–Lauda I, Theorem 2.5): the products `τ_v x^e 1_i`, for the
permutations `v` of the strands, the exponents `e` and the sequences `i`, form a basis of the
ring `R(ν)` of a graph over a domain `k`. -/
noncomputable def graphBasis :
    Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) k
      (KLRAlgebra (graphDatum (k := k) G) ν) :=
  basisOfPolyRep (graphDatum G)
    (polyRep G (Classical.choose (exists_orientation G))
      (Classical.choose_spec (exists_orientation G)))
    (polyRep_idem_apply_same _) (polyRep_idem_apply_of_ne _) (polyRep_dotSum_apply _)
    (exists_polyRep_cross_apply _)

/-- The basis of the ring `R(ν)` of a graph takes `(v, e, i)` to the product `τ_v x^e 1_i` along the
word of `v`. -/
@[simp]
theorem graphBasis_apply
    (p : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) :
    graphBasis (k := k) G p =
      tauWord (graphDatum G) (permWord p.1) * dotMonomial (graphDatum G) p.2.1 *
        idem (graphDatum G) p.2.2 :=
  basisOfPolyRep_apply _ _ _ _ _ _ p

/-- For every family of reduced words with pairwise different permutations, the products
`τ_w x^e 1_i` are linearly independent in the ring `R(ν)` of a graph. -/
theorem linearIndependent_tauWord_graph {ι : Type*} (l : ι → List ℕ)
    (hl : ∀ s, ∀ a ∈ l s, a + 1 < Multiset.card ν)
    (hred : ∀ s, Garside.Perm.invCount (wordPerm (Multiset.card ν) (l s)) = (l s).length)
    (hinj : Function.Injective fun s => wordPerm (Multiset.card ν) (l s)) :
    LinearIndependent k fun p : ι × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      tauWord (graphDatum (k := k) G) (l p.1) * dotMonomial (graphDatum G) p.2.1 *
        idem (graphDatum G) p.2.2 :=
  linearIndependent_tauWord_mul_dotMonomial_mul_idem (graphDatum G)
    (polyRep G (Classical.choose (exists_orientation G))
      (Classical.choose_spec (exists_orientation G)))
    (polyRep_idem_apply_same _) (polyRep_idem_apply_of_ne _) (polyRep_dotSum_apply _)
    (exists_polyRep_cross_apply _) l hl hred hinj

end KLRAlgebra
