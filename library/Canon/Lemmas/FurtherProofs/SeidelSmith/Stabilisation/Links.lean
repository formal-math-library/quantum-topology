import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Junction

/-!
# Composition of links

Graded submanifolds that are linked over two homotopy classes of paths of configurations are linked
over the composite.  The points may have to be renumbered at the junction, which the fibres do not
notice.

## Main results

* `SeidelSmith.exists_hasTrace_junction`: the trace of a junction of motions.
* `SeidelSmith.LinkedThrough.trans`: composition of links through given potentials.
* `SeidelSmith.LinkedAlong.trans`: composition.
-/

open Braid EmbeddedKahler FurtherTheory.SymplecticKhovanov Function FurtherProofs.SeidelSmith
  SeidelSmith.Transport Set SymplecticKhovanov UnorderedConfigurationSpace
open scoped ContDiff unitInterval

noncomputable section

namespace SeidelSmith

/-- The trace of a junction of two motions is homotopic to the composite of their traces. -/
theorem exists_hasTrace_junction {n : ℕ} {x y z : UnorderedConfigurationSpace (Fin n) ℂ}
    {c c' : ℝ → Fin n → ℂ} {p : Path x y} {q : Path y z} (hp : HasTrace c p) (hq : HasTrace c' q)
    (h : c 1 = c' 0) :
    ∃ w : Path x z, HasTrace (junction c c') w ∧ w.Homotopic (p.trans q) := by
  let ρ : ℝ → I := fun r => ⟨Real.smoothTransition r, smoothTransition_mem r⟩
  have hρ : Continuous ρ := Real.smoothTransition.continuous.subtype_mk _
  have h0 : ∀ r ≤ 0, ρ r = 0 := fun r hr => Subtype.ext (Real.smoothTransition.zero_of_nonpos hr)
  have h1 : ∀ r, 1 ≤ r → ρ r = 1 := fun r hr => Subtype.ext (Real.smoothTransition.one_of_one_le hr)
  let P := p.reparam (fun s => ρ (3 / 2 * s)) (by fun_prop) (h0 _ (by simp)) (h1 _ (by norm_num))
  let Q := q.reparam (fun s => ρ (3 / 2 * s - 1 / 2)) (by fun_prop) (h0 _ (by norm_num))
    (h1 _ (by norm_num))
  refine ⟨P.trans Q, fun s => ?_, Path.Homotopic.hcomp ⟨(Path.Homotopy.reparam p _ _ _ _).symm⟩
    ⟨(Path.Homotopy.reparam q _ _ _ _).symm⟩⟩
  rw [Path.trans_apply]
  split_ifs with hs
  · rw [junction_eq_left h (by linarith), show 3 * (s : ℝ) = 3 / 2 * (2 * s) by ring]
    exact hp (ρ (3 / 2 * (2 * s)))
  · rw [junction_eq_right h (by linarith),
      show 3 * (s : ℝ) - 2 = 3 / 2 * (2 * s - 1) - 1 / 2 by ring]
    exact hq (ρ (3 / 2 * (2 * s - 1) - 1 / 2))

variable {m : ℕ} {x y z : UnorderedConfigurationSpace (Fin (2 * m)) ℂ}

/-- The equation of the fibres does not depend on the order of the points. -/
theorem fibreEquation_comp_perm (μ : Fin (2 * m) → ℂ) (e : Equiv.Perm (Fin (2 * m))) (y : Slice m) :
    fibreEquation m (μ ∘ e, y) = fibreEquation m (μ, y) := by
  have h : ∀ j, centred (μ ∘ e) j = centred μ (e j) := fun j => by
    simp only [centred, comp_apply, Equiv.sum_comp e μ]
  simp only [fibreEquation, h, Equiv.prod_comp e fun j => Polynomial.X - Polynomial.C (centred μ j)]

/-- Potentials on the fibres do not depend on the order of the points. -/
theorem isPotentialFamily_comp_perm {c : ℝ → Fin (2 * m) → ℂ} {S : Set ℝ} {N : ℝ}
    {Φ : ℝ → Slice m → ℝ} (h : IsPotentialFamily (fibreEquation m) c S N Φ)
    (e : Equiv.Perm (Fin (2 * m))) :
    IsPotentialFamily (fibreEquation m) (fun r => c r ∘ e) S N Φ := by
  have h2 : ∀ r, level (fibreEquation m) (c r ∘ e) = level (fibreEquation m) (c r) := fun r => by
    simp only [level, fibreEquation_comp_perm]
  have h3 : ∀ r y, Transport.slope (fibreEquation m) (c r ∘ e, y) =
      Transport.slope (fibreEquation m) (c r, y) := fun r y => by
    simp only [Transport.slope, fibreEquation_comp_perm]
  obtain ⟨R, hR⟩ := h.flat
  exact ⟨h.contDiff, fun r hr y hy v hv => h.levi_pos r hr y (h2 r ▸ hy) v (h3 r y ▸ hv), h.pos, R,
    fun r hr y hy => hR r hr y (h2 r ▸ hy)⟩

/-- A motion traces the same path when its points are renumbered. -/
theorem hasTrace_comp_equiv {n : ℕ} {x y : UnorderedConfigurationSpace (Fin n) ℂ}
    {c : ℝ → Fin n → ℂ} {p : Path x y} (h : HasTrace c p) (e : Equiv.Perm (Fin n)) :
    HasTrace (fun r => c r ∘ e) p := fun s => by
  obtain ⟨i, hi⟩ := h s
  exact ⟨i.comp e.injective, hi.trans (mk_permute e _).symm⟩

/-- A graded submanifold `K` of the fibre over `x` is linked to `K'` over some path of configurations
in the class of `p`, through submanifolds that are exact for the potentials `Φ`. -/
def LinkedThrough (Φ : ℝ → Slice m → ℝ) (p : Path x y) (K : Set (Slice m)) (a : Slice m → ℝ)
    (K' : Set (Slice m)) (a' : Slice m → ℝ) : Prop :=
  ∃ (c : ℝ → Fin (2 * m) → ℂ) (q : Path x y) (f : ℝ → Slice m → Slice m) (θ : Slice m → ℝ → ℝ),
    ContDiff ℝ ∞ c ∧ HasTrace c q ∧ q.Homotopic p ∧
    IsPotentialFamily (fibreEquation m) c (Icc 0 1) 1 Φ ∧
    IsGradedPotentialPath (fibreVolume m) (fun r => fibre m (c r)) Φ K f θ ∧
    (∀ y ∈ K, θ y 0 = a y) ∧ f 1 '' K = K' ∧ ∀ y ∈ K, a' (f 1 y) = θ y 1

/-- Links are links through some potentials. -/
theorem linkedAlong_iff {p : Path x y} {K K' : Set (Slice m)} {a a' : Slice m → ℝ} :
    LinkedAlong p K a K' a' ↔ ∃ Φ, LinkedThrough Φ p K a K' a' :=
  ⟨fun ⟨c, q, Φ, f, θ, h⟩ => ⟨Φ, c, q, f, θ, h⟩, fun ⟨Φ, c, q, f, θ, h⟩ => ⟨c, q, Φ, f, θ, h⟩⟩

/-- **Composition of links** through given potentials. -/
theorem LinkedThrough.trans {Φ Φ' : ℝ → Slice m → ℝ} {p : Path x y} {q : Path y z}
    {L L' L'' : Set (Slice m)} {a a' a'' : Slice m → ℝ} (h : LinkedThrough Φ p L a L' a')
    (h' : LinkedThrough Φ' q L' a' L'' a'') :
    LinkedThrough (junction Φ Φ') (p.trans q) L a L'' a'' := by
  obtain ⟨c, p', f, θ, hc, hp', hp, hΦ, hf, h0, rfl, h1⟩ := h
  obtain ⟨c', q', f', θ', hc', hq', hq, hΦ', hf', h0', rfl, h1'⟩ := h'
  -- the points are renumbered
  obtain ⟨e, he⟩ : ∃ e : Equiv.Perm (Fin (2 * m)), c 1 = c' 0 ∘ e := by
    obtain ⟨i, hi⟩ := hq' 0
    obtain ⟨j, hj⟩ := hp' 1
    rw [q'.source] at hi
    rw [p'.target] at hj
    exact mk_eq_mk_iff.1 (hi.symm.trans hj)
  have hc₁ : ContDiff ℝ ∞ fun r => c' r ∘ e := contDiff_pi.2 fun k => contDiff_pi.1 hc' (e k)
  obtain ⟨w, hw, hwp⟩ := exists_hasTrace_junction hp' (hasTrace_comp_equiv hq' e) he
  have hf₁ : IsGradedPotentialPath (fibreVolume m) (fun r => fibre m (c' r ∘ e)) Φ' (f 1 '' L) f'
      θ' := by
    simpa only [fibre_comp_perm] using hf'
  have hd : ∀ {Ψ : ℝ → Slice m → ℝ} (r : ℝ), ContDiff ℝ ∞ (uncurry Ψ) → Differentiable ℝ (Ψ r) :=
    fun r hΨ => differentiable_of_uncurry hΨ r
  refine ⟨junction c fun r => c' r ∘ e, w, _, _, contDiff_junction hc hc₁, hw,
    hwp.trans (hp.hcomp hq), hΦ.junction (isPotentialFamily_comp_perm hΦ' e) he,
    hf.junction hf₁ he (hd 1 hΦ.contDiff) (hd 0 hΦ'.contDiff) fun y hy => ?_, fun y hy => ?_, ?_,
    fun y hy => ?_⟩
  · rw [← h1 y hy, h0' _ (mem_image_of_mem _ hy)]
  · rw [junction_of_nonpos _ _ le_rfl, h0 y hy]
  · rw [junction_of_one_le _ _ le_rfl, image_image]
  · rw [junction_of_one_le _ _ le_rfl, junction_of_one_le _ _ le_rfl, h1' _ (mem_image_of_mem _ hy)]

/-- **Composition of links.** -/
theorem LinkedAlong.trans {p : Path x y} {q : Path y z} {L L' L'' : Set (Slice m)}
    {a a' a'' : Slice m → ℝ} (h : LinkedAlong p L a L' a') (h' : LinkedAlong q L' a' L'' a'') :
    LinkedAlong (p.trans q) L a L'' a'' := by
  obtain ⟨Φ, h⟩ := linkedAlong_iff.1 h
  obtain ⟨Φ', h'⟩ := linkedAlong_iff.1 h'
  exact linkedAlong_iff.2 ⟨_, h.trans h'⟩

end SeidelSmith
