import Canon.Lemmas.GromovWitten.BehrendFantechi.SquareCompletion
import Canon.Lemmas.Topology.PartialHomeomorphSubsets
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Families of nodes as double covers

Let `D` be a function of a complex number `s` and of a parameter `p`, near a point where it is
`((s - m p) ^ 2 - t p) * V (s, p) ^ 2` with `V` invertible. The double cover `w ^ 2 = D (s, p)` is
there the family of nodes `x * y = t p`, with the coordinates `s - m p ± w / V (s, p)`.

## Main results

* `GromovWitten.exists_nodeChart_of_eq`: the homeomorphism of the two families near the point, with
  its formula.
* `GromovWitten.exists_nodeChart`: `D` has this form if it has a zero of order two in `s`.
-/

open Filter Topology

noncomputable section

namespace GromovWitten

variable {B : Type*} [TopologicalSpace B] {m t : B → ℂ} {V : ℂ × B → ℂ} {N : Set (ℂ × B)}
  {W : Set B}

/-- The coordinates `s - m ± w / V` in place of `s` and `w`. -/
def nodeCoordinates (hN : IsOpen N) (hW : IsOpen W) (hNW : ∀ q ∈ N, q.2 ∈ W)
    (hm : ContinuousOn m W) (hV : ContinuousOn V N) (hV0 : ∀ q ∈ N, V q ≠ 0) :
    OpenPartialHomeomorph (ℂ × ℂ × B) ((Bool → ℂ) × B) where
  toFun q := (fun b => q.1 - m q.2.2 + (bif b then -1 else 1) * (q.2.1 / V (q.1, q.2.2)), q.2.2)
  invFun r := (m r.2 + (r.1 false + r.1 true) / 2,
    V (m r.2 + (r.1 false + r.1 true) / 2, r.2) * ((r.1 false - r.1 true) / 2), r.2)
  source := {q | (q.1, q.2.2) ∈ N}
  target := {r | r.2 ∈ W ∧ (m r.2 + (r.1 false + r.1 true) / 2, r.2) ∈ N}
  map_source' q hq := by
    refine ⟨hNW (q.1, q.2.2) hq, ?_⟩
    have : m q.2.2 + (q.1 - m q.2.2 + (bif false then -1 else 1) * (q.2.1 / V (q.1, q.2.2)) +
      (q.1 - m q.2.2 + (bif true then -1 else 1) * (q.2.1 / V (q.1, q.2.2)))) / 2 = q.1 := by
      simp only [cond_false, cond_true]
      ring
    exact this.symm ▸ hq
  map_target' r hr := hr.2
  left_inv' q hq := by
    have : m q.2.2 + (q.1 - m q.2.2 + (bif false then -1 else 1) * (q.2.1 / V (q.1, q.2.2)) +
      (q.1 - m q.2.2 + (bif true then -1 else 1) * (q.2.1 / V (q.1, q.2.2)))) / 2 = q.1 := by
      simp only [cond_false, cond_true]
      ring
    refine Prod.ext this (Prod.ext ?_ rfl)
    have h := hV0 _ hq
    dsimp only
    rw [this]
    simp only [cond_false, cond_true]
    field_simp
    ring
  right_inv' r hr := by
    refine Prod.ext (funext fun b => ?_) rfl
    have h := hV0 _ hr.2
    dsimp only
    rw [mul_div_cancel_left₀ _ h]
    cases b <;> simp only [cond_false, cond_true] <;> ring
  open_source := hN.preimage (by fun_prop)
  open_target := by
    refine ContinuousOn.isOpen_inter_preimage (s := {r : (Bool → ℂ) × B | r.2 ∈ W})
      (f := fun r => (m r.2 + (r.1 false + r.1 true) / 2, r.2)) ?_ (hW.preimage continuous_snd) hN
    exact ((hm.comp continuousOn_snd fun _ h => h).add (by fun_prop)).prodMk continuousOn_snd
  continuousOn_toFun := by
    have h₁ : ContinuousOn (fun q : ℂ × ℂ × B => m q.2.2) {q | (q.1, q.2.2) ∈ N} :=
      hm.comp (by fun_prop) fun q hq => hNW (q.1, q.2.2) hq
    have h₂ : ContinuousOn (fun q : ℂ × ℂ × B => V (q.1, q.2.2)) {q | (q.1, q.2.2) ∈ N} :=
      hV.comp (by fun_prop) fun q hq => hq
    refine (continuousOn_pi.2 fun b => ?_).prodMk (by fun_prop)
    exact (continuousOn_fst.sub h₁).add (continuousOn_const.mul
      ((continuous_fst.comp continuous_snd).continuousOn.div h₂ fun q hq => hV0 _ hq))
  continuousOn_invFun := by
    have h : ContinuousOn (fun r : (Bool → ℂ) × B => (m r.2 + (r.1 false + r.1 true) / 2, r.2))
        {r | r.2 ∈ W ∧ (m r.2 + (r.1 false + r.1 true) / 2, r.2) ∈ N} :=
      ((hm.comp continuousOn_snd fun _ h => h.1).add (by fun_prop)).prodMk continuousOn_snd
    exact (continuous_fst.comp_continuousOn h).prodMk
      (((hV.comp h fun r hr => hr.2).mul (by fun_prop)).prodMk continuousOn_snd)

/-- The double cover `w² = D(s, p)` with `D = ((s - m)² - t) V²` near a point is `x y = t`. -/
theorem exists_nodeChart_of_eq {p₀ : B} {D : ℂ × B → ℂ} (hm0 : m p₀ = 0) (ht0 : t p₀ = 0)
    (hm : ∀ᶠ p in 𝓝 p₀, ContinuousAt m p)
    (hV : ∀ᶠ q in 𝓝 ((0 : ℂ), p₀), ContinuousAt V q ∧
      DifferentiableAt ℂ (fun s => V (s, q.2)) q.1 ∧ V q ≠ 0 ∧
        D q = ((q.1 - m q.2) ^ 2 - t q.2) * V q ^ 2) :
    ∃ e : OpenPartialHomeomorph {q : ℂ × ℂ × B // q.2.1 ^ 2 = D (q.1, q.2.2)}
        {r : (Bool → ℂ) × B // r.1 false * r.1 true = t r.2},
      (∀ q : {q : ℂ × ℂ × B // q.2.1 ^ 2 = D (q.1, q.2.2)}, q.1 = (0, 0, p₀) →
        q ∈ e.source ∧ (e q).1 = (0, p₀)) ∧
      ∀ q ∈ e.source, V (q.1.1, q.1.2.2) ≠ 0 ∧
        DifferentiableAt ℂ (fun s => V (s, q.1.2.2)) q.1.1 ∧
        (e q).1 = (fun b => q.1.1 - m q.1.2.2 +
          (bif b then -1 else 1) * (q.1.2.1 / V (q.1.1, q.1.2.2)), q.1.2.2) := by
  obtain ⟨W, hWm, hW, hpW⟩ := mem_nhds_iff.1 hm
  obtain ⟨N, hN', hN, hpN⟩ := mem_nhds_iff.1
    (inter_mem hV (continuous_snd.continuousAt.preimage_mem_nhds (hW.mem_nhds hpW)))
  let E := nodeCoordinates (m := m) (V := V) hN hW (fun q hq => (hN' hq).2)
    (fun p hp => (hWm hp).continuousWithinAt) (fun q hq => (hN' hq).1.1.continuousWithinAt)
    fun q hq => (hN' hq).1.2.2.1
  let S : Set (ℂ × ℂ × B) := {q | q.2.1 ^ 2 = D (q.1, q.2.2)}
  let T : Set ((Bool → ℂ) × B) := {r | r.1 false * r.1 true = t r.2}
  have h (q) (hq : q ∈ E.source) : q ∈ S ↔ E q ∈ T := by
    obtain ⟨-, -, h0, hD⟩ := (hN' hq).1
    change q.2.1 ^ 2 = D (q.1, q.2.2) ↔
      (q.1 - m q.2.2 + 1 * (q.2.1 / V (q.1, q.2.2))) *
        (q.1 - m q.2.2 + -1 * (q.2.1 / V (q.1, q.2.2))) = t q.2.2
    rw [hD]
    dsimp only
    field_simp
    constructor <;> intro h <;> linear_combination -h
  have : Nonempty S := ⟨⟨(0, 0, p₀), by
    have := (hN' hpN).1.2.2.2
    change (0 : ℂ) ^ 2 = D (0, p₀)
    rw [this]
    simp [hm0, ht0]⟩⟩
  have : Nonempty T := ⟨⟨(0, p₀), by simp [T, ht0]⟩⟩
  let e : OpenPartialHomeomorph S T := E.restrictSets h
  refine ⟨e, fun q hq => ?_, fun q hq => ⟨(hN' hq).1.2.2.1, (hN' hq).1.2.1,
    E.coe_restrictSets h hq⟩⟩
  have hs : q.1 ∈ E.source := by rw [hq]; exact hpN
  refine ⟨hs, (E.coe_restrictSets h hs).trans ?_⟩
  rw [hq]
  refine Prod.ext (funext fun b => ?_) rfl
  change (0 : ℂ) - m p₀ + (bif b then -1 else 1) * (0 / V (0, p₀)) = 0
  simp [hm0]

/-- **The double cover `w² = D(s, p)` is a family of nodes** near a point where `D` has a zero of
order two in `s`. -/
theorem exists_nodeChart {p₀ : B} {D : ℂ × B → ℂ} (hc : ∀ᶠ q in 𝓝 ((0 : ℂ), p₀), ContinuousAt D q)
    (hd : ∀ᶠ q in 𝓝 ((0 : ℂ), p₀), DifferentiableAt ℂ (fun s => D (s, q.2)) q.1)
    (h2 : analyticOrderAt (fun s => D (s, p₀)) 0 = 2) :
    ∃ (m t : B → ℂ) (V : ℂ × B → ℂ)
      (e : OpenPartialHomeomorph {q : ℂ × ℂ × B // q.2.1 ^ 2 = D (q.1, q.2.2)}
        {r : (Bool → ℂ) × B // r.1 false * r.1 true = t r.2}),
      t p₀ = 0 ∧ (∀ᶠ p in 𝓝 p₀, ContinuousAt t p) ∧
      (∀ q : {q : ℂ × ℂ × B // q.2.1 ^ 2 = D (q.1, q.2.2)}, q.1 = (0, 0, p₀) →
        q ∈ e.source ∧ (e q).1 = (0, p₀)) ∧
      ∀ q ∈ e.source, V (q.1.1, q.1.2.2) ≠ 0 ∧
        DifferentiableAt ℂ (fun s => V (s, q.1.2.2)) q.1.1 ∧
        (e q).1 = (fun b => q.1.1 - m q.1.2.2 +
          (bif b then -1 else 1) * (q.1.2.1 / V (q.1.1, q.1.2.2)), q.1.2.2) := by
  obtain ⟨m, t, V, hm0, ht0, hmt, hV⟩ := exists_square_completion hc hd h2
  obtain ⟨e, he⟩ := exists_nodeChart_of_eq hm0 ht0 (hmt.mono fun _ h => h.1) hV
  exact ⟨m, t, V, e, ht0, hmt.mono fun _ h => h.2, he⟩

end GromovWitten
