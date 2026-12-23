/-
Sections over the moduli space as values of vacua.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Density
import Canon.Lemmas.FurtherProofs.LaszloVacuum.LocalFunction
import Canon.Lemmas.FurtherProofs.LaszloVacuum.WordPaths
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Sections are vacua

A holomorphic section is near a word a function of the values of the vacua of one level, which is
homogeneous and polynomial along the lines of words.  So it is given by a vacuum.

## Main results

* `LaszloVacuum.ValueSystem.IsDiscriminant.eq_zero_of_value_eq_zero`: the values determine a vacuum.
* `LaszloVacuum.ValueSystem.IsDiscriminant.exists_vacuum`: sections as values of vacua.
-/

noncomputable section

open CFT FlatConnection LaszloLoops LaszloRoute Module QuantumRep.SUn Topology Filter Set Polynomial
open scoped MatrixGroups

namespace LaszloVacuum

/-- Continuous functions with the same powers differ near a point by a constant. -/
theorem eventually_eq_div_mul {f f' : ℂ → ℂ} {x : ℂ} (hf : ContinuousAt f x)
    (hf' : ContinuousAt f' x) {M : ℕ} (hM : M ≠ 0) (hx : f' x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, f y ^ M = f' y ^ M) : ∀ᶠ y in 𝓝 x, f y = f x / f' x * f' y := by
  have hfin : {y : ℂ | (X ^ M - C 1 : ℂ[X]).IsRoot y}.Finite :=
    finite_setOfPred_isRoot (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hM) 1)
  have h1 : ContinuousAt (fun y => f y / f' y) x := hf.div hf' hx
  have h1 := h1.eventually ((hfin.subset
    (sdiff_subset (t := {f x / f' x}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  filter_upwards [h, h1, hf'.eventually_ne hx] with y h2 h3 h4
  refine (div_eq_iff h4).1 (not_ne_iff.1 fun h5 => h3 ⟨?_, h5⟩)
  rw [mem_ofPred_eq, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, div_pow, h2,
    div_self (pow_ne_zero _ h4), sub_self]

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

namespace ValueSystem

variable {W : ValueSystem Q hN h hh} {ι : Type} [Fintype ι] {M : ℕ+}
  {φ : ι → Dual ℂ (vacuumModule hN M)} {Δ : Dual ℂ (vacuumModule hN M)}

variable {w₀ : List (RootFactor N)} (hD : W.IsDiscriminant φ Δ)
  (hΔ₀ : Δ (loopOrbitVector hN M w₀) ≠ 0)
  (hacc : ∀ a : List (RootFactor N), ∃ᶠ τ in 𝓝[≠] (0 : ℂ), ∃ p ν,
    W.IsOver (w₀ ++ a.map fun f => (f.1, f.2.1, τ * f.2.2)) p ν)

include hD hΔ₀ hacc

/-- All words where `Δ` does not vanish have the values of points. -/
theorem IsDiscriminant.exists_isOver_append {a : List (RootFactor N)}
    (ha : Δ (loopOrbitVector hN M (w₀ ++ a)) ≠ 0) : ∃ p ν, W.IsOver (w₀ ++ a) p ν := by
  have h1 : (a.map fun f => (f.1, f.2.1, 1 * f.2.2)) = a := by simp
  have h2 := hD.exists_isOver (isPolynomialPath_append_map w₀ a) (τ₀ := 0) (τ := 1)
    (by rwa [loopOrbitVector_append_map_zero]) (hacc a) (by rwa [h1])
  rwa [h1] at h2

/-- A vacuum whose values at all points vanish where `Δ` does not is zero. -/
theorem IsDiscriminant.eq_zero_of_value_eq_zero {k : ℕ+} {ψ : Dual ℂ (vacuumModule hN k)}
    (hψ : ψ ∈ vacuaFibre hN k (mirrorMarking h))
    (h0 : ∀ p, W.value M Δ p ≠ 0 → W.value k ψ p = 0) : ψ = 0 := by
  have h1 : ∀ a, Δ (loopOrbitVector hN M (w₀ ++ a)) ≠ 0 →
      ψ (loopOrbitVector hN k (w₀ ++ a)) = 0 := fun a ha => by
    obtain ⟨p, ν, hp⟩ := hD.exists_isOver_append hΔ₀ hacc ha
    rw [hp.apply_eq k ψ hψ, h0 p (right_ne_zero_of_mul (hp.apply_eq M Δ hD.mem ▸ ha)), mul_zero]
  refine eq_zero_of_eventually (w₀ := w₀) fun n f => .of_forall fun x => ?_
  set a := List.ofFn fun i => ((f i).1, (f i).2, x i)
  have hw := isPolynomialPath_append_map (hN := hN) w₀ a
  obtain ⟨P, hP⟩ := hw k ψ
  obtain ⟨D, hDe⟩ := hw M Δ
  have h2 : P * D = 0 := Polynomial.funext fun τ => by
    rw [eval_mul, eval_zero, mul_eq_zero, ← hP, ← hDe, or_iff_not_imp_right]
    exact h1 _
  have h3 : P = 0 := (mul_eq_zero.1 h2).resolve_right fun h3 => hΔ₀ (by
    rw [← loopOrbitVector_append_map_zero w₀ a, hDe, h3, eval_zero])
  have h4 := hP 1
  rw [h3, eval_zero] at h4
  simpa using h4

/-- **Sections are vacua.** -/
theorem IsDiscriminant.exists_vacuum {p₀ : Q.Total} {ν₀ : ℂ} (h₀ : W.IsOver w₀ p₀ ν₀) {k : ℕ+}
    {s : Q.Total → ℂ} (hs : s ∈ Q.globalSections k h hh) :
    ∃ ψ ∈ vacuaFibre hN k (mirrorMarking h), ∀ u p ν, Δ (loopOrbitVector hN M u) ≠ 0 →
      W.IsOver u p ν → ν ^ (k : ℕ) * s p = ψ (loopOrbitVector hN k u) := by
  have hone : ∀ a : List (RootFactor N), (a.map fun f => (f.1, f.2.1, 1 * f.2.2)) = a := by simp
  have hall := fun a => hD.exists_isOver_append hΔ₀ hacc (a := a)
  obtain ⟨O, G, J, χ, hO, hw₀, hG, hGd, hJ, hJ₀, hloc⟩ := hD.exists_localFunction h₀ hΔ₀ hs
  have hGa : ∀ z ∈ O, AnalyticAt ℂ G z :=
    StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hO hG
  -- the local function along a path of words from `w₀`
  have hpath : ∀ a : ℂ → List (RootFactor N), IsPolynomialPath hN (fun τ => w₀ ++ a τ) →
      wordValue φ (w₀ ++ a 0) ∈ O → ∀ᶠ τ in 𝓝 0, Δ (loopOrbitVector hN M (w₀ ++ a τ)) ≠ 0 ∧
        ∀ p ν, W.IsOver (w₀ ++ a τ) p ν → G (wordValue φ (w₀ ++ a τ)) =
          (J (wordValue φ (w₀ ++ a 0)) /
            χ (loopOrbitVector hN (M + 1 : ℕ+) (w₀ ++ a 0))) ^ (k : ℕ) * (ν ^ (k : ℕ) * s p) :=
    fun a ha h0 => by
    have h1 : Continuous fun τ => wordValue φ (w₀ ++ a τ) :=
      continuous_pi fun i => (ha.differentiable M (φ i)).continuous
    have h2 := h1.continuousAt.eventually (hO.mem_nhds h0)
    obtain ⟨p, ν, hp⟩ := hall _ (hloc _ h0).1
    have h3 := eventually_eq_div_mul (f := fun τ => J (wordValue φ (w₀ ++ a τ)))
      (ContinuousAt.comp (f := fun τ => wordValue φ (w₀ ++ a τ)) (g := J)
        (hJ.continuousAt (hO.mem_nhds h0)) h1.continuousAt)
      (ha.differentiable _ χ).continuous.continuousAt M.ne_zero ((hloc _ h0).2 p ν hp).1
      (h2.mono fun τ hτ => by
        obtain ⟨p, ν, hp⟩ := hall _ (hloc _ hτ).1
        exact ((hloc _ hτ).2 p ν hp).2.1)
    filter_upwards [h2, h3] with τ h4 h5
    refine ⟨(hloc _ h4).1, fun p ν hp => ?_⟩
    obtain ⟨h6, -, h7⟩ := (hloc _ h4).2 p ν hp
    refine mul_right_cancel₀ (pow_ne_zero _ h6) (h7.trans ?_)
    rw [h5]
    ring
  obtain ⟨n, hn⟩ := exists_forall_eq_eval (hN := hN) M (highestRoot hN) (-1)
  have hMk : ((M : ℕ) : ℂ) * ((k : ℕ) / (M : ℕ)) = (k : ℕ) :=
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 M.ne_zero)
  obtain ⟨ψ, hψ, hψv⟩ := exists_dual_of_values hN φ w₀ hO (k := k) hGa hGd hMk hw₀ (n * k)
    fun a ha => by
      set b : ℂ → List (RootFactor N) := fun τ => a ++ [(highestRoot hN, -1, τ)]
      have h1 K : loopOrbitVector hN K (w₀ ++ b 0) = loopOrbitVector hN K (w₀ ++ a) := by
        rw [← List.append_assoc, loopOrbitVector_eq_wordFlow, wordFlow_append, wordFlow, flow_zero]
        exact (loopOrbitVector_eq_wordFlow K _).symm
      have hb : IsPolynomialPath hN fun τ => w₀ ++ b τ := fun K ψ => by
        obtain ⟨_, hn⟩ := exists_forall_eq_eval (hN := hN) K (highestRoot hN) (-1)
        obtain ⟨P, -, hP⟩ := hn (w₀ ++ a) ψ
        exact ⟨P, fun τ => by rw [← hP, List.append_assoc]⟩
      obtain ⟨R, hR, hRs⟩ := hD.exists_polynomial hb (n := n)
        (fun i => by simpa only [List.append_assoc] using hn (w₀ ++ a) (φ i)) (fun τ => hall _) hs
      refine ⟨C ((J (wordValue φ (w₀ ++ b 0)) /
        χ (loopOrbitVector hN (M + 1 : ℕ+) (w₀ ++ b 0))) ^ (k : ℕ)) * R,
          (natDegree_C_mul_le _ _).trans hR, ?_⟩
      have h2 : wordValue φ (w₀ ++ b 0) = wordValue φ (w₀ ++ a) :=
        funext fun i => congrArg (φ i) (h1 M)
      filter_upwards [hpath b hb (h2 ▸ ha)] with τ hτ
      obtain ⟨p, ν, hp⟩ := hall _ hτ.1
      rw [eval_mul, eval_C, ← hRs τ p ν hτ.1 hp]
      exact hτ.2 p ν hp
  refine ⟨ψ, hψv _ hD.apply_mem, fun u p ν hu hp => ?_⟩
  obtain ⟨a, ha⟩ := exists_append_eq (hN := hN) w₀ u
  simp only [← ha] at hu ⊢
  have hw := isPolynomialPath_append_map (hN := hN) w₀ a
  obtain ⟨P, hP⟩ := hw k ψ
  choose D hDe using fun i => hw M (φ i)
  obtain ⟨R, -, hRs⟩ := hD.exists_polynomial hw (n := Finset.univ.sup fun i => (D i).natDegree)
    (fun i => ⟨D i, Finset.le_sup (f := fun i => (D i).natDegree) (Finset.mem_univ i), hDe i⟩)
    (fun τ => hall _) hs
  have h1 := loopOrbitVector_append_map_zero (hN := hN) w₀ a
  have h2 : wordValue φ (w₀ ++ a.map fun f => (f.1, f.2.1, 0 * f.2.2)) = wordValue φ w₀ :=
    funext fun i => congrArg (φ i) (h1 M)
  have h3 : ∀ᶠ τ in 𝓝 0, P.eval τ = R.eval τ := by
    filter_upwards [hψ a, hpath _ hw (h2 ▸ hw₀)] with τ h3 h4
    obtain ⟨p, ν, hp⟩ := hall _ h4.1
    rw [← hRs τ p ν h4.1 hp, ← hP, h3]
    refine (h4.2 p ν hp).trans ?_
    rw [h2, h1, hJ₀, div_self, one_pow, one_mul]
    exact ((hloc _ hw₀).2 p₀ ν₀ h₀).1
  have h4 : P = R := eq_of_infinite_eval_eq _ _ (infinite_of_mem_nhds 0 h3)
  have h5 := hRs 1 p ν
  simp only [hone] at h5
  rw [h5 hu ⟨hp.ne_zero, fun K ψ hψ => ha K ▸ hp.apply_eq K ψ hψ⟩, ← h4, ← hP]
  simp only [hone]

end ValueSystem

end LaszloVacuum

end
