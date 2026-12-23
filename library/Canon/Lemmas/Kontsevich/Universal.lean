/-
The theorems on the final Kontsevich integral that follow from its invariance.
-/
import Canon.Kontsevich.Normalized
import Canon.Lemmas.Vassiliev.Universal
import Canon.Lemmas.Kontsevich.GradedSymbol
import Canon.Lemmas.Kontsevich.Invariance.BridgeMorse
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Knot.Morse

/-!
# The final Kontsevich integral as a universal Vassiliev invariant

Suppose that the final Kontsevich integral takes the same value on isotopic Morse knots. Then
it extends to a function `J` of all knots in `ℝ³` whose term of degree `n` is, for every `n`, a
Vassiliev invariant of order at most `n` with the symbol that sends every chord diagram to its
class (`Kontsevich.exists_finalIntegral_isSymbol_of`). This file derives from that hypothesis,
by `Canon.Lemmas.Vassiliev.Universal`:

* `Kontsevich.finalIntegral_universal_of`: the weight systems applied to `J` give Vassiliev
  invariants, and these span all Vassiliev invariants;
* `Kontsevich.exists_finalIntegral_degree_isSymbol_of`: the term of degree `n` and the orders
  of the invariants of the weight systems;
* `Kontsevich.normalizedIntegral_invariant_and_eq_iff_vassiliev_of`: the final and the
  normalised integral are invariants of Morse knots that separate exactly the knots separated by
  Vassiliev invariants, while the Kontsevich integral itself is not an invariant.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram Knot Vassiliev

/-- A Morse knot has at least two critical points of the height. -/
theorem two_le_numCritical
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    2 ≤ numCritical K 0 := by
  obtain ⟨s, -, hs, -, -⟩ := hK.exists_critical_ne
  have hper : Function.Periodic (deriv (K.height 0)) (2 * Real.pi) := by
    intro x
    have h : (fun y => K.height 0 (y + 2 * Real.pi)) = K.height 0 :=
      funext (K.periodic_height 0)
    rw [← deriv_comp_add_const, h]
  have hfin : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K.height 0) s = 0}.Finite :=
    (hK.finite_critical 0).subset fun x hx => ⟨⟨hx.1.1, hx.1.2.le⟩, hx.2⟩
  have hmem : toIcoMod Real.two_pi_pos 0 s ∈
      {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K.height 0) s = 0} := by
    have h := toIcoMod_mem_Ico Real.two_pi_pos 0 s
    rw [zero_add] at h
    refine ⟨⟨h.1, h.2⟩, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, hper.sub_int_mul_eq]
    exact hs
  have hpos : 0 < numCritical K 0 := (Set.ncard_pos hfin).2 ⟨_, hmem⟩
  obtain ⟨p, hp⟩ := Invariance.even_numCritical hK
  omega

/-- For a Morse knot the normalised integral is the final integral times the integral of the
hump. -/
theorem normalizedIntegral_eq_mul_finalIntegral
    {K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    normalizedIntegral K = integral hump * finalIntegral K := by
  have h2 := two_le_numCritical hK
  have e1 : normalizedIntegral K =
      integral K * Ring.inverse (integral hump) ^ (numCritical K 0 / 2 - 1) := by
    rw [normalizedIntegral_of_isMorse hK, mul_comm]
    rfl
  rw [e1, Invariance.finalIntegral_knot hK]
  obtain ⟨m, hm⟩ : ∃ m, numCritical K 0 / 2 = m + 1 := ⟨numCritical K 0 / 2 - 1, by omega⟩
  have hu := Ring.mul_inverse_cancel _ (isUnit_integral hump)
  rw [hm, Nat.add_sub_cancel, pow_succ]
  linear_combination (-(integral K * Ring.inverse (integral hump) ^ m)) * hu

/-- Two Morse knots have the same normalised integral exactly when they have the same final
integral. -/
theorem normalizedIntegral_eq_iff
    {K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    (hK' : K'.IsMorse) :
    normalizedIntegral K = normalizedIntegral K' ↔ finalIntegral K = finalIntegral K' := by
  rw [normalizedIntegral_eq_mul_finalIntegral hK, normalizedIntegral_eq_mul_finalIntegral hK']
  exact (isUnit_integral hump).mul_right_inj

section Of

variable (hinv : ∀ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
  K.IsMorse → K'.IsMorse → K.IsotopicB K' → finalIntegral K = finalIntegral K')

include hinv

/-- The universality of the final Kontsevich integral, given its invariance under the
isotopies of Morse knots. -/
theorem finalIntegral_universal_of :
    ∃ J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Completed ℂ 1,
      (∀ K, K.IsMorse → J K = finalIntegral K) ∧
      (∀ K K', K.IsotopicB K' → J K = J K') ∧
      (∀ (n : ℕ) (w : unframedWeightSystem ℂ n),
        Link.IsVassilievOfOrderLE n fun K => weightFunctional ℂ n w (J K n)) ∧
      ∀ u : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ,
        (∃ d, Link.IsVassilievOfOrderLE d u) ↔
          u ∈ Submodule.span ℂ {v | ∃ (n : ℕ) (w : unframedWeightSystem ℂ n),
            v = fun K => weightFunctional ℂ n w (J K n)} := by
  obtain ⟨J, hM, hV, hS⟩ := exists_finalIntegral_isSymbol_of hinv
    fun K hK => Invariance.isConvergent_of_isMorse hK
  exact ⟨J, hM, fun K K' h => funext fun n => (hV n).1 K K' h,
    fun n w => isVassilievOfOrderLE_map (hV n) (weightFunctional ℂ n w).toAddMonoidHom,
    fun u => ⟨fun ⟨d, hd⟩ => mem_span_weightFunctional hV hS hd,
      exists_isVassilievOfOrderLE_of_mem_span hV⟩⟩

/-- The term of degree `n` of the final Kontsevich integral, its symbol and the orders of the
invariants of the weight systems, given the invariance of the integral under the isotopies of
Morse knots. -/
theorem exists_finalIntegral_degree_isSymbol_of (n : ℕ) :
    ∃ v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
        ReducedSpace.degree ℂ 1 n,
      (∀ K, K.IsMorse → v K = finalIntegral K n) ∧
      Link.IsVassilievOfOrderLE n v ∧
      IsSymbol n v (unframedClass ℂ n) ∧
      ∀ w : unframedWeightSystem ℂ n,
        Link.IsVassilievOfOrderLE n (fun K => weightFunctional ℂ n w (v K)) ∧
        IsSymbol n (fun K => weightFunctional ℂ n w (v K)) w.1 ∧
        (w ≠ 0 → (fun K => weightFunctional ℂ n w (v K)) ≠ 0 ∧
          ∀ m, m < n → ¬ Link.IsVassilievOfOrderLE m fun K => weightFunctional ℂ n w (v K)) := by
  obtain ⟨J, hM, hV, hS⟩ := exists_finalIntegral_isSymbol_of hinv
    fun K hK => Invariance.isConvergent_of_isMorse hK
  refine ⟨fun K => J K n, fun K hK => congrFun (hM K hK) n, hV n, hS n, fun w => ⟨
    isVassilievOfOrderLE_map (hV n) (weightFunctional ℂ n w).toAddMonoidHom,
    isSymbol_weightFunctional (hS n) w, fun hw => ?_⟩⟩
  exact not_isVassilievOfOrderLE_of_isSymbol (isSymbol_weightFunctional (hS n) w)
    fun h0 => hw (Subtype.ext h0)

/-- Kontsevich's theorem on the invariance and the strength of the normalised integrals, given
the invariance of the final integral under the isotopies of Morse knots. The Kontsevich integral
itself separates the round unknot from the hump. -/
theorem normalizedIntegral_invariant_and_eq_iff_vassiliev_of :
    (∃ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse ∧ K'.IsMorse ∧ K.IsotopicB K' ∧ integral K ≠ integral K') ∧
    (∀ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → K'.IsMorse → K.IsotopicB K' →
        finalIntegral K = finalIntegral K' ∧ normalizedIntegral K = normalizedIntegral K') ∧
    ∀ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → K'.IsMorse →
        (finalIntegral K = finalIntegral K' ↔
          ∀ (d : ℕ) (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ),
            Link.IsVassilievOfOrderLE d v → v K = v K') ∧
        (normalizedIntegral K = normalizedIntegral K' ↔
          ∀ (d : ℕ) (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ),
            Link.IsVassilievOfOrderLE d v → v K = v K') := by
  obtain ⟨J, hM, hV, hS⟩ := exists_finalIntegral_isSymbol_of hinv
    fun K hK => Invariance.isConvergent_of_isMorse hK
  have hfin : ∀ K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → K'.IsMorse →
        (finalIntegral K = finalIntegral K' ↔
          ∀ (d : ℕ) (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → ℂ),
            Link.IsVassilievOfOrderLE d v → v K = v K') := by
    intro K K' hK hK'
    rw [← hM K hK, ← hM K' hK']
    exact ⟨fun h d v hv => apply_eq_of_apply_eq hV hS h hv,
      fun h => eq_of_forall_isVassilievOfOrderLE hV h⟩
  refine ⟨⟨roundUnknot, hump, isMorse_roundUnknot, Invariance.isMorse_hump,
    Invariance.isotopic_roundUnknot_hump, ?_⟩, fun K K' hK hK' h => ?_, fun K K' hK hK' =>
    ⟨hfin K K' hK hK', (normalizedIntegral_eq_iff hK hK').trans (hfin K K' hK hK')⟩⟩
  · rw [Invariance.integral_roundUnknot]
    exact (integral_ne_one_of_eq_hump hump (fun _ => rfl) (fun _ _ => rfl)).symm
  · have h1 : finalIntegral K = finalIntegral K' := by
      rw [← hM K hK, ← hM K' hK']
      exact funext fun n => (hV n).1 K K' h
    exact ⟨h1, (normalizedIntegral_eq_iff hK hK').2 h1⟩

end Of

end Kontsevich

end
