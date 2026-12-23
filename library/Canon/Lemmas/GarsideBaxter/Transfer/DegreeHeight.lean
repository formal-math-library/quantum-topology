/-
The degree of `Q_l` from a fundamental module.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.BaxterTop
import Canon.Lemmas.GarsideBaxter.Transfer.CyclicFinite
import Canon.Lemmas.GarsideBaxter.Transfer.Degree
import Canon.Lemmas.GarsideBaxter.Transfer.FundamentalTop

/-!
# `deg Q_l = ht_l`

For a simple `W` and the fundamental module with highest monomial `Y_{l,b}` the tops form an
extremal pair; as `ω_l` is a weight of the fundamental module, the degree is the height.

## Main declarations

* `GarsideBaxter.Transfer.natDegree_eq_height`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open scoped ModuleCat Matrix

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V W : TypeOneModule C q} {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- **The degree of `Q_l` is the height `ht_l`.** The hypothesis `hFtop` gives the scalar of the
transfer matrix of `V` on the two tops, which Baxter's relation provides. -/
theorem natDegree_eq_height (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hgcd : Finset.univ.gcd C.d = 1) (hq : ¬ IsOfFinOrder q) {h : ℂ} (hh : Complex.exp h = q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) {l : I} {b : ℂˣ}
    (hV : IsKirillovReshetikhin C q V l 1 b) (hW : IsSimpleModule (QuantumAffine C q) W)
    {ω : I → ℤ} {top : I × ℂˣ →₀ ℤ} (hhigh : IsHighestMonomial C q W ω top)
    {Ω : Type} [Field Ω] [Algebra ℂ Ω] {t : I → Ωˣ} (hinj : Function.Injective (torusEval t))
    {z : I → ℤ} {ht : I → ℕ} (hht : ∀ j, ω j - z j = ∑ i, C.cartan j i * (ht i : ℤ))
    {n : Type} [Fintype n] [DecidableEq n] (bz : Basis n ℂ (QuantumAffine.weightSpace C q W z))
    {μ : ℕ → Ω} {u : n → Ω} (hu : u ≠ 0)
    (hμ : ∀ m, ((coefficientMatrix Θ h W hq bz V m).map (torusEval t)) *ᵥ u = μ m • u)
    {Q : I → Polynomial Ω} (hQ : ∀ i, Q i ≠ 0)
    (hspec : HahnSeries.ofPowerSeries ℤ Ω (PowerSeries.mk μ) =
      spectrumSeries C q h ω top ht (fun i => (t i : Ω)) Q V) :
    (Q l).natDegree = ht l := by
  obtain ⟨v, v₂, hv0, -, hv, -⟩ := exists_fundamentalTop hC hq hV
  have hWt := isTensorOfSimples_of_isSimpleModule W hW
  obtain ⟨htopW, hω⟩ := hasTopMonomial_of_isHighestMonomial hC hind hq hWt hhigh
  obtain ⟨⟨w, hw'⟩, hw0', -⟩ :=
    finrank_eq_one_iff'.1 (finrank_weightSpace_highest hC hind hq hWt hhigh)
  have hw0 : w ≠ 0 := fun h0 => hw0' (Subtype.ext h0)
  have hw := weightSpace_highest_eq_span hC hind hq hhigh hw0 hw'
  have hmV : HasTopMonomial C q (qCharacter C q V) (Finsupp.single (l, b) 1) := by
    simpa [stringExponent] using hasTopMonomial_of_isKirillovReshetikhin hC hq hV
  have hy₀ : monomialWeight (Finsupp.single (l, b) (1 : ℤ)) = Pi.single l 1 := by
    rw [monomialWeight_single]
  -- weights lie below the tops
  have hbelow : ∀ {X : TypeOneModule C q} {top' : I × ℂˣ →₀ ℤ} {y : I → ℤ},
      HasTopMonomial C q (qCharacter C q X) top' → QuantumAffine.weightSpace C q X y ≠ ⊥ →
      ∃ k : I → ℕ, monomialWeight top' = y + C.toWeight fun i => (k i : ℤ) := by
    intro X top' y ht' hy
    obtain ⟨m, hm, rfl⟩ := exists_coeff_ne_zero_of_weightSpace_ne_bot hC hq X hy
    obtain ⟨k, hk, -⟩ := exists_height_of_hasTopMonomial ht' hm
    refine ⟨k, funext fun j => ?_⟩
    rw [Pi.add_apply, C.toWeight_apply]
    simp only [mul_comm _ (C.cartan j _)]
    rw [← hk]
    ring
  have hline : ∀ γ : I → ℤ,
      QuantumAffine.weightSpace C q V (Pi.single l 1 + C.toWeight γ) ≠ ⊥ →
      QuantumAffine.weightSpace C q W (ω - C.toWeight γ) ≠ ⊥ → γ = 0 := by
    intro γ h1 h2
    obtain ⟨k, hk⟩ := hbelow hmV h1
    obtain ⟨k', hk'⟩ := hbelow htopW h2
    rw [hy₀, add_assoc, left_eq_add, ← C.toWeight_add, ← C.toWeight_zero] at hk
    rw [hω, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_right_inj] at hk'
    have e1 := hC.toWeight_injective hk
    have e2 := hC.toWeight_injective hk'
    funext i
    have a1 := congrFun e1 i
    have a2 := congrFun e2 i
    simp only [Pi.add_apply, Pi.zero_apply] at a1 a2 ⊢
    omega
  -- the pair of tops is cyclic
  have := hV.2.2.1
  obtain ⟨s, -, hspan⟩ := exists_span_nodeAt_eq_top hC hind hq (rMatrix_nodePair hΘ) hv0 hv
    (fun y hy => let ⟨k, hk⟩ := hbelow hmV hy; ⟨k, by rw [← hy₀, hk, add_sub_cancel_left]⟩) hw0 hw
    (fun y hy => let ⟨k, hk⟩ := hbelow htopW hy; ⟨k, by rw [← hω, hk, add_sub_cancel_left]⟩)
  have hF := thetaMode_fundamental_top hC hind hgcd hq hh hΘ hhigh hw0 hw' hV
    (u := v) (hv ▸ Submodule.mem_span_singleton_self v)
  have hsum := weightPairing_natDegree_eq hC hind hgcd hq hh hΘ hmV hy₀ hω hv hw hv0 hw0 hline
    hspan hinj hF hht bz hu hμ hQ hspec (y := Pi.single l 1)
    ((Submodule.ne_bot_iff _).2 ⟨v, hv ▸ Submodule.mem_span_singleton_self v, hv0⟩)
  rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, mul_one,
    mul_eq_zero] at hsum
  have := C.d_pos l
  omega

end GarsideBaxter.Transfer
