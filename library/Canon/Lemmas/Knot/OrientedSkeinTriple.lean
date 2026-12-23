/-
Reparametrizations of links in skein triples.
-/
import Canon.Lemmas.Knot.Reparametrization
import Canon.Lemmas.Knot.SkeinTriple.Mirror
import Canon.Lemmas.Skein.Pictures

/-!
# Reparametrizations of links in skein triples

A skein triple in standard position stays one when the smoothing `L₀` is given another
parametrization.

## Main results

* `Knot.IsSkeinTriple.congr_zero`: the third link of a skein triple may be reparametrized.
* `Knot.IsSkeinTriple.carrier_ne`: the links `L₊` and `L₋` of a skein triple have different
  images.
* `Knot.IsOrientedSkeinTriple.congr`: the three links of an oriented skein triple may be
  reparametrized.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n m : ℕ}

/-- **The smoothing of a skein triple may be reparametrized.**  In a skein triple in standard
position the third link enters through its image and its directions only. -/
theorem IsSkeinTriple.congr_zero [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {Lp Lm : Link I M n} {L0 L0' : Link I M m} (h : IsSkeinTriple o Lp Lm L0)
    (h0 : L0.IsReparametrization L0') : IsSkeinTriple o Lp Lm L0' := by
  obtain ⟨φ, hφ, hst, hcar, hout, h0in, h0out, hdir⟩ := h
  have hc := h0.carrier_eq
  obtain ⟨σ, θ, hθ⟩ := h0
  refine ⟨φ, hφ, hst, hcar, hout, hc ▸ h0in, hc ▸ h0out, fun k u i s hks hs => ?_⟩
  rw [(hθ k).2.2.2] at hks
  obtain ⟨r, hr, e⟩ := hdir (σ k) (θ k u) i s hks hs
  refine ⟨deriv (θ k) u * r, mul_pos ((hθ k).2.1 u) hr, ?_⟩
  have e2 : L0' k = fun s => L0 (σ k) (θ k s) := funext fun s => (hθ k).2.2.2 s
  rw [e2, Link.mfderiv_comp_reparam L0 (σ k) (hθ k).1 u, e]
  exact smul_smul (deriv (θ k) u) r (mfderiv 𝓘(ℝ, ℝ) I (Lp i) s (1 : ℝ))

/-- **The links `L₊` and `L₋` of a skein triple have different images**: the point of the upper
strand of `L₊` over `(1/2, 0, 0)`, at the positive height `Skein.hill (1/2)`, is not a point of
`L₋`, whose strand over the first axis is at the negative of that height. -/
theorem IsSkeinTriple.carrier_ne [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {Lp Lm : Link I M n} {L0 : Link I M m} (h : IsSkeinTriple o Lp Lm L0) :
    Lp.carrier ≠ Lm.carrier := by
  obtain ⟨φ, hφ, ⟨i, j, a, b, c, d, -, -, hov, hun⟩, hcar, hout, -⟩ := h
  intro hcc
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (-3 : ℝ) 3 := by constructor <;> norm_num
  have hmem : overArc (1 / 2) ∈ Skein.standardBall := overArc_mem_standardBall ht
  have hx : φ (overArc (1 / 2)) ∈ Lm.carrier := by
    rw [← hcc, ← (hov _ ht).1]
    exact Link.apply_mem_carrier Lp i _
  obtain ⟨k, s, hks⟩ := Link.mem_carrier.1 hx
  have hpos : 0 < Skein.hill (1 / 2) := Skein.hill_pos (by norm_num)
  by_cases hin : Lp k s ∈ φ '' Skein.standardBall
  · obtain ⟨p, hp, -, hpm⟩ := exists_mirrorMap_of_mem_image_standardBall hov hun hcar k s hin
    have e := hφ.2.2 (mirrorMap_mem_standardBall hp.2) hmem (hpm.symm.trans hks)
    have e0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) e
    have e2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e
    simp only [overArc, mirrorMap_apply, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e0 e2
    rcases hp.1 with ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [h2, e0] at e2
      linarith
    · rw [h1] at e0
      norm_num at e0
  · have e := hout k s hin
    rw [hks] at e
    exact hin (e ▸ Set.mem_image_of_mem φ hmem)

/-- **The links of an oriented skein triple may be reparametrized.**  If `(L₊, L₋, L₀)` is an
oriented skein triple of the 3-sphere and `L₊'`, `L₋'`, `L₀'` are the same oriented links with
other parametrizations, then `(L₊', L₋', L₀')` is an oriented skein triple. -/
theorem IsOrientedSkeinTriple.congr
    {Lp Lm Lp' Lm' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {L0 L0' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (h : IsOrientedSkeinTriple Lp Lm L0) (hp : Lp.IsReparametrization Lp')
    (hm : Lm.IsReparametrization Lm') (h0 : L0.IsReparametrization L0') :
    IsOrientedSkeinTriple Lp' Lm' L0' := by
  obtain ⟨Kp, Km, hKp, hKm, hT⟩ := h
  exact ⟨Kp, Km, hp.symm.trans hKp, hm.symm.trans hKm, hT.congr_zero h0⟩

end Knot
