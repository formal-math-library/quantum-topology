/-
A link together with a short push-off along a nowhere tangent field.
-/
import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Knot.PushoffLinkingNumber

/-!
# A link and its short push-off form a link

For a field `v` that is nowhere tangent to a link `L` in `ℝ³`, the components of `L` and their
copies pushed off by a small `ε > 0` along `v` are the `n + n` components of a link, whose
linking numbers between the two halves are the Gauss linking integrals divided by `4π`.

## Main results

* `Knot.Link.exists_pos_forall_pushoff_link`: the link of a link and its push-off.
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace Knot

namespace Link

variable {n : ℕ}

/-- **A link and its short push-off form a link.**  For a nowhere tangent field `v` along a link
`L` in `ℝ³` and every small `ε > 0`, there is a link whose first `n` components are those of `L`
and whose other `n` components are their push-offs by `ε` along `v`; `4π` times the linking
number of a component of `L` with a push-off is their Gauss linking integral. -/
theorem exists_pos_forall_pushoff_link (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {v : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ j, ContDiff ℝ ∞ (v j) ∧ Function.Periodic (v j) (2 * Real.pi))
    (hvT : ∀ j t (c : ℝ), v j t ≠ c • deriv (L j) t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + n),
        (∀ i t, P (Fin.castAdd n i) t = L i t ∧ P (Fin.natAdd n i) t = L i t + ε • v i t) ∧
        ∀ i j, 4 * Real.pi * (P.linkingNumber (Fin.castAdd n i) (Fin.natAdd n j) : ℝ) =
          linkingIntegral (L i) (fun t => L j t + ε • v j t) := by
  obtain ⟨δ, hδ, hband⟩ := NormalBand.exists_pos_band_family (c := fun _ k => L k)
    (v := fun _ => v) Real.two_pi_pos
    (fun k => ((L.contDiff k).comp contDiff_snd).of_le ENat.LEInfty.out)
    (fun k => ((hv k).1.comp contDiff_snd).of_le ENat.LEInfty.out) (fun _ => L.periodic)
    (fun _ k => (hv k).2) (fun _ _ _ _ _ _ h => L.injective h)
    (fun _ _ k t => (LinearIndependent.pair_iff' (L.deriv_ne_zero k t)).2
      fun c h => hvT k t c h.symm)
  refine ⟨δ, hδ, fun ε hε hle => ?_⟩
  obtain ⟨hb₁, hb₂⟩ := hband 0 ⟨le_rfl, zero_le_one⟩
  have h0 : |(0 : ℝ)| ≤ δ := by simpa using hδ.le
  have hεδ : |ε| ≤ δ := by rwa [abs_of_pos hε]
  have hd : ∀ i t, deriv (fun t => L i t + ε • v i t) t = deriv (L i) t + ε • deriv (v i) t := by
    intro i t
    exact ((((L.contDiff i).differentiable (by simp)) t).hasDerivAt.add
      (((((hv i).1).differentiable (by simp)) t).hasDerivAt.const_smul ε)).deriv
  let γ : Fin (n + n) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Fin.addCases (fun i => L i) fun i t => L i t + ε • v i t
  have eL : ∀ i, γ (Fin.castAdd n i) = L i := fun i => Fin.addCases_left i
  have eR : ∀ i, γ (Fin.natAdd n i) = fun t => L i t + ε • v i t := fun i => Fin.addCases_right i
  have hsm : ∀ j, ContDiff ℝ ∞ (γ j) := fun j => by
    induction j using Fin.addCases with
    | left i => rw [eL i]; exact L.contDiff i
    | right i => rw [eR i]; exact (L.contDiff i).add ((hv i).1.const_smul ε)
  have hper : ∀ j, Function.Periodic (γ j) (2 * Real.pi) := fun j => by
    induction j using Fin.addCases with
    | left i => rw [eL i]; exact L.periodic i
    | right i =>
      intro t
      simp only [eR i, L.periodic i t, (hv i).2 t]
  have hne : ∀ j t, deriv (γ j) t ≠ 0 := fun j t => by
    induction j using Fin.addCases with
    | left i => rw [eL i]; exact L.deriv_ne_zero i t
    | right i =>
      rw [eR i, hd i t]
      exact (hb₂ i t ε hεδ).ne_zero 0
  have hinj : ∀ a b s t, γ a s = γ b t → a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro a b s t h
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [eL] at h
        obtain ⟨rfl, hk⟩ := L.injective h
        exact ⟨rfl, hk⟩
      | right j =>
        simp only [eL, eR] at h
        exact absurd (hb₁ i j s t 0 ε h0 hεδ (by simpa using h)).2.1 hε.ne
    | right i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [eL, eR] at h
        exact absurd (hb₁ i j s t ε 0 hεδ h0 (by simpa using h)).2.1 hε.ne'
      | right j =>
        simp only [eR] at h
        obtain ⟨rfl, -, hk⟩ := hb₁ i j s t ε ε hεδ hεδ (by simpa using h)
        exact ⟨rfl, hk⟩
  refine ⟨Link.ofContDiff γ hsm hper hne hinj, fun i t =>
    ⟨congrFun (eL i) t, congrFun (eR i) t⟩, fun i j => ?_⟩
  have hne' : Fin.castAdd n i ≠ Fin.natAdd n j := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  rw [← linkingIntegral_eq_four_pi_mul_linkingNumber _ hne']
  show linkingIntegral (γ _) (γ _) = _
  rw [eL, eR]

end Link

end Knot

end
