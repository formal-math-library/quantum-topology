import Canon.Lemmas.Hecke.TraceWeights
import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Traces
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.Trace

/-!
# The trace of closed braids and the Ocneanu trace

`Canon.BraidWord.limitTrace` is the renormalised skein value of closed braids, a functional on the
limit of the tower of Hecke algebras with the quadratic relation `T ^ 2 = z T + 1`.  It is the
Ocneanu trace `HeckeAlgebraB.ocneanuTrace` with the parameter `v⁻¹ μ⁻¹`.  For `z = s - s⁻¹` it is a
specialisation of the Ocneanu trace `HeckeAlgebraB.genericOcneanuTrace` with indeterminate
parameters: on a product of `l` generators that one takes the value `s ^ l` times as large if its
parameters are `s ^ 2` and `s v⁻¹ μ⁻¹`.

## Main statements

* `Published2.Links.HeckeAlgebra.limitTrace_eq_ocneanuTrace`
* `Published2.Links.HeckeAlgebra.map_genericOcneanuTrace_eq_limitTrace`
-/

open HeckeAlgebraB

namespace Published2.Links.HeckeAlgebra

section Specialisation

variable {P K : Type*} [CommRing P] [CommRing K]

/-- The family of functionals constructed by induction on the number of strands is the Ocneanu
trace. -/
theorem ocneanuTrace_eq_family (a b τ : K) : ocneanuTrace a b τ = Induced.family τ :=
  (Classical.choose_spec (exists_isOcneanuTrace a b τ)).eq
    ⟨Induced.family_one τ, Induced.family_incl τ, Induced.family_comm τ, Induced.family_mid τ⟩

/-- The Ocneanu traces commute with homomorphisms of the ground ring. -/
theorem map_ocneanuTrace (φ : P →+* K) (a b τ : P) (n : ℕ) (x : HeckeAlgebraB P a b n) :
    φ (ocneanuTrace a b τ n x) =
      ocneanuTrace (φ a) (φ b) (φ τ) n (mapRingHom φ a b n x) := by
  simp only [ocneanuTrace_eq_family]
  cases n with
  | zero =>
    obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) x
    simp [Algebra.algebraMap_eq_smul_one, mapRingHom_smul, Induced.family_one]
  | succ m => exact (Induced.trGen_mapRingHom φ τ m x).symm

/-- Multiplication of the generators by a unit `s` multiplies the parameter of the Ocneanu trace
by `s`. -/
theorem ocneanuTrace_rescaleInvHom (s : Kˣ) (a b τ : K) (n : ℕ)
    (x : HeckeAlgebraB K (s * a) (s ^ 2 * b) n) :
    ocneanuTrace a b τ n (rescaleInvHom n s a b x) =
      ocneanuTrace (s * a) (s ^ 2 * b) (s * τ) n x := by
  have h : IsOcneanuTrace a b τ (ocneanuTrace a b τ) :=
    Classical.choose_spec (exists_isOcneanuTrace a b τ)
  have hi : ∀ k (x : HeckeAlgebraB K (s * a) (s ^ 2 * b) k),
      rescaleInvHom (k + 1) s a b (incl _ _ k.le_succ x) =
        incl a b k.le_succ (rescaleInvHom k s a b x) := fun k => by
    refine DFunLike.congr_fun (f := (rescaleInvHom (k + 1) s a b).comp (incl _ _ k.le_succ))
      (g := (incl a b k.le_succ).comp (rescaleInvHom k s a b)) ?_
    exact algHom_ext _ _ fun i => by simp [incl_T, rescaleInvHom_T]
  have h' : IsOcneanuTrace (s * a) (s ^ 2 * b) (s * τ)
      fun k => ocneanuTrace a b τ k ∘ₗ (rescaleInvHom k s a b).toLinearMap :=
    .of_markov_right (fun k => by simp [h.map_one]) (fun k x => by simp [hi, h.map_incl])
      (fun k x y => by simp [h.map_mul_comm]) fun k x => by
        simp [hi, rescaleInvHom_T, h.markov_right, mul_assoc]
  exact DFunLike.congr_fun (congrFun
    (h'.eq (Classical.choose_spec (exists_isOcneanuTrace _ _ _))) n) x

/-- A specialisation of the Ocneanu trace with indeterminate parameters.  If a homomorphism from
`ℤ[q, q⁻¹, z]` sends `q - 1`, `q` and `z` to `s a`, `s ^ 2 b` and `s τ`, then it sends the trace of
a product of `l` generators to `s ^ l` times the Ocneanu trace with the parameter `τ` of the product
of the same generators of the Hecke algebra with the quadratic relation `T ^ 2 = a T + b`. -/
theorem map_genericOcneanuTrace (φ : Polynomial (LaurentPolynomial ℤ) →+* K) (s : Kˣ) {a b τ : K}
    (ha : φ genericQ - 1 = s * a) (hb : φ genericQ = s ^ 2 * b) (hτ : φ Polynomial.X = s * τ)
    (n : ℕ) (l : List (Fin (n - 1))) :
    φ (genericOcneanuTrace (toLimit _ _ n (l.map (T (genericQ - 1) genericQ)).prod)) =
      s ^ l.length * ocneanuTrace a b τ n (l.map (T a b)).prod := by
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec exists_genericOcneanuTrace
  have e : genericOcneanuTrace (toLimit _ _ n (l.map (T (genericQ - 1) genericQ)).prod) =
      ocneanuTrace _ _ Polynomial.X n (l.map (T (genericQ - 1) genericQ)).prod :=
    limit_trace_apply_toLimit h1 h2 h3 n _
  have hr : rescaleInvHom n s a b (l.map (T (s * a) (s ^ 2 * b))).prod =
      (s : K) ^ l.length • (l.map (T a b)).prod := by
    clear e
    induction l with
    | nil => simp
    | cons i l ih => simp [rescaleInvHom_T, ih, pow_succ, smul_smul]
  rw [e, map_ocneanuTrace, map_list_prod, List.map_map,
    show mapRingHom φ (genericQ - 1) genericQ n ∘ T (genericQ - 1) genericQ =
      T (φ (genericQ - 1)) (φ genericQ) from funext (mapRingHom_T φ _ _ n),
    show φ (genericQ - 1) = s * a by rw [map_sub, map_one, ha], hb, hτ,
    ← ocneanuTrace_rescaleInvHom, hr, map_smul, smul_eq_mul]

end Specialisation

section ClosedBraids

variable {K : Type*} [Field K] {v : Kˣ} {z μ : K} (hμ : z * μ = (↑v⁻¹ : K) - v) (hμ0 : μ ≠ 0)
  (hz : z ≠ 0)

/-- The renormalised skein value of closed braids on `n` strands is the Ocneanu trace with the
parameter `v⁻¹ μ⁻¹`. -/
theorem limitTrace_eq_ocneanuTrace (n : ℕ) (x : Canon.HeckeAlgebra z 1 n) :
    Canon.BraidWord.limitTrace hμ hμ0 hz (Canon.HeckeAlgebra.toLimit z 1 n x) =
      ocneanuTrace z 1 (↑v⁻¹ * μ⁻¹) n (algEquiv z 1 n x) := by
  rw [(Canon.BraidWord.isOcneanuTrace_limitTrace hμ hμ0 hz).eq_ocneanuTrace, ocneanuTrace_algEquiv]

/-- If `z = s - s⁻¹`, then the Ocneanu trace with indeterminate parameters determines the
renormalised skein value of closed braids: a homomorphism from `ℤ[q, q⁻¹, z]` that sends `q` to
`s ^ 2` and `z` to `s v⁻¹ μ⁻¹` sends the trace of a product of `l` generators to `s ^ l` times the
renormalised skein value of the same product. -/
theorem map_genericOcneanuTrace_eq_limitTrace (φ : Polynomial (LaurentPolynomial ℤ) →+* K) (s : Kˣ)
    (hs : z = s - (↑s⁻¹ : K)) (hq : φ genericQ = s ^ 2)
    (hX : φ Polynomial.X = s * (↑v⁻¹ * μ⁻¹)) (n : ℕ) (l : List (Fin (n - 1))) :
    φ (genericOcneanuTrace (toLimit _ _ n (l.map (T (genericQ - 1) genericQ)).prod)) =
      s ^ l.length * Canon.BraidWord.limitTrace hμ hμ0 hz
        (Canon.HeckeAlgebra.toLimit z 1 n (l.map (Canon.HeckeAlgebra.T z 1 n)).prod) := by
  rw [map_genericOcneanuTrace φ s (a := z) (b := 1) (by rw [hq, hs]; simp [mul_sub, sq])
    (by rw [hq, mul_one]) hX, limitTrace_eq_ocneanuTrace, map_list_prod (algEquiv z 1 n),
    List.map_map]
  simp [Function.comp_def]

end ClosedBraids

end Published2.Links.HeckeAlgebra
