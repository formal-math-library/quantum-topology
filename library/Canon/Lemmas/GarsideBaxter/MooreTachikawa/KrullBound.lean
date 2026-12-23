/-
A lower bound on the transcendence degree of a component cut out by few equations.
-/
import Canon.Lemmas.RingTheory.CenterSurjection
import Canon.Lemmas.RingTheory.Jacobian.PointDimension
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.NoetherNormalization

/-!
# Components of the zero locus of few polynomials

Every maximal ideal of a polynomial ring over a field has full height.  So a component of the zero
locus of `c` polynomials in `n` variables has transcendence degree at least `n - c`: at a point of
the component that lies on no other, the height `n` is at most the dimension of the component plus
`c`, and by Noether normalisation this dimension is attained by an algebraically independent
family.

## Main results

* `GarsideBaxter.MooreTachikawa.exists_algebraicIndependent_of_mem_minimalPrimes`: the bound.
-/

open MvPolynomial

namespace GarsideBaxter.MooreTachikawa

variable {k σ : Type*} [Field k] [Finite σ]

/-- **The bound**: a component of the zero locus of the polynomials in `S` has transcendence
degree at least the number of variables less the number of equations. -/
theorem exists_algebraicIndependent_of_mem_minimalPrimes (S : Finset (MvPolynomial σ k))
    {p : Ideal (MvPolynomial σ k)} (hp : p ∈ (Ideal.span (S : Set _)).minimalPrimes) :
    ∃ (s : ℕ) (x : Fin s → MvPolynomial σ k ⧸ p),
      AlgebraicIndependent k x ∧ Nat.card σ ≤ s + S.card := by
  classical
  set I := Ideal.span (S : Set (MvPolynomial σ k)) with hI
  have hpp : p.IsPrime := hp.isPrime
  have hIp : I ≤ p := hp.1.2
  -- a function vanishing on the other components and not on this one
  have hfin := I.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k)
  have hex : ∀ q ∈ hfin.toFinset.erase p, ∃ f ∈ q, f ∉ p := fun q hq ↦ by
    obtain ⟨hqp, hqI⟩ := Finset.mem_erase.1 hq
    rw [Set.Finite.mem_toFinset] at hqI
    exact SetLike.not_le_iff_exists.1 fun hle ↦ hqp (le_antisymm hle (hp.2 hqI.1 hle))
  choose f hfq hfp using hex
  let g := ∏ q ∈ (hfin.toFinset.erase p).attach, f q.1 q.2
  have hgp : g ∉ p := fun h ↦ by
    obtain ⟨q, -, hq⟩ := (hpp.prod_mem_iff).1 h
    exact hfp _ _ hq
  -- a point of the component outside the others
  obtain ⟨m, hpm, hm, hgm⟩ : ∃ m, p ≤ m ∧ m.IsMaximal ∧ g ∉ m := by
    rw [← hpp.radical, Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at hgp
    push Not at hgp
    obtain ⟨m, ⟨h₁, h₂⟩, h₃⟩ := hgp
    exact ⟨m, h₁, h₂, h₃⟩
  -- the primes below this point over `I` contain the component
  let mk := Ideal.Quotient.mk I
  have hIm : I ≤ m := hIp.trans hpm
  have : (m.map mk).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIm
  let top : PrimeSpectrum (MvPolynomial σ k ⧸ I) := ⟨m.map mk, inferInstance⟩
  have hbelow : ∀ Q : Set.Iic top, p ≤ Q.1.asIdeal.comap mk := fun Q ↦ by
    have hIQ : I ≤ Q.1.asIdeal.comap mk := fun x hx ↦ by
      simp [mk, Ideal.Quotient.eq_zero_iff_mem.2 hx]
    obtain ⟨q, hq, hqQ⟩ := Ideal.exists_minimalPrimes_le hIQ
    by_cases hqp : q = p
    · exact hqp ▸ hqQ
    · refine absurd ?_ hgm
      have hmem : q ∈ hfin.toFinset.erase p := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
      have hle : Q.1.asIdeal.comap mk ≤ m := fun x hx ↦
        (Ideal.mem_quotient_iff_mem hIm).1 (Q.2 hx)
      exact m.mem_of_dvd (Finset.dvd_prod_of_mem (fun q ↦ f q.1 q.2)
        (Finset.mem_attach _ ⟨q, hmem⟩)) (hle (hqQ (hfq q hmem)))
  have hdim : ((m.map mk).height : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ k ⧸ p) := by
    rw [show (m.map mk).height = Order.height top from top.height_eq_orderHeight,
      Order.height_eq_krullDim_Iic]
    refine Order.krullDim_le_of_strictMono
      (fun Q : Set.Iic top ↦ (⟨(Q.1.asIdeal.comap mk).map (Ideal.Quotient.mk p),
        Ideal.isPrime_map_quotientMk_of_isPrime (hbelow Q)⟩ :
          PrimeSpectrum (MvPolynomial σ k ⧸ p))) ?_
    refine Monotone.strictMono_of_injective (fun Q Q' h ↦ Ideal.map_mono (Ideal.comap_mono h)) ?_
    intro Q Q' h
    have h' := congrArg (Ideal.comap (Ideal.Quotient.mk p)) (PrimeSpectrum.ext_iff.1 h)
    simp only [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 (hbelow Q),
      sup_eq_left.2 (hbelow Q')] at h'
    exact Subtype.ext <| PrimeSpectrum.ext <|
      Ideal.comap_injective_of_surjective mk Ideal.Quotient.mk_surjective h'
  -- Noether normalisation of the component
  obtain ⟨s, φ, hinj, hφ⟩ := exists_finite_inj_algHom_of_fg k (MvPolynomial σ k ⧸ p)
  refine ⟨s, fun i ↦ φ (X i), ?_, ?_⟩
  · rwa [algebraicIndependent_iff_injective_aeval,
      show (fun i ↦ φ (X i)) = φ ∘ X from rfl, ← aeval_unique φ]
  have hs := Algebra.ringKrullDim_le_of_isIntegral φ.toRingHom hφ.to_isIntegral
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card, Fintype.card_fin] at hs
  have hle := Ideal.height_le_height_add_spanFinrank_of_le hIm
  rw [height_eq_natCard_of_isMaximal] at hle
  have hspan : I.spanFinrank ≤ S.card := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite S.finite_toSet).trans ?_
    rw [Set.ncard_coe_finset]
  have hms : (m.map mk).height ≤ (s : ℕ∞) := by exact_mod_cast hdim.trans hs
  have : (Nat.card σ : ℕ∞) ≤ (s : ℕ∞) + (S.card : ℕ∞) :=
    hle.trans (add_le_add hms (by exact_mod_cast hspan))
  exact_mod_cast this

end GarsideBaxter.MooreTachikawa
