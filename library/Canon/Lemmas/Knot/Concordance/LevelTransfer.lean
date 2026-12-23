/-
Transfer of level links between slab maps.
-/
import Canon.Lemmas.Knot.Concordance.LevelLink
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Transfer of level links between slab maps

Two slab maps `F` and `F'` may have the same image of a level `c`: this happens when a surface
is cut into slabs and every slab is parametrized on its own.  If the change of parameters from
`F` to `F'` preserves the orientation of the plane, a level link of `F` at the height `c` is a
level link of `F'` as well: the link is the same, only the lifts of its components to the
parameter plane change.

The new lifts are obtained by lifting: near every time, the lift of a component to the plane of
`F` is carried to the plane of `F'` by the change of parameters, which determines the new lift
up to a deck translation; these local lifts are glued by lifting the angle of their first
coordinate through the covering of the circle by the line.

## Main results

* `Knot.exists_continuous_eq_add_deck`: gluing local lifts given up to deck translations.
* `Knot.hamiltonian_comp`: the Hamiltonian field under a change of parameters.
* `Knot.IsLevelLink.transfer`: the transfer of a level link.
-/

open Set Filter Topology
open scoped NNReal ContDiff Manifold

noncomputable section

namespace Knot

/-- **Gluing local lifts.**  A curve `y` of the plane which is, near every time and up to deck
translations depending on the time, a curve continuous at this time, is a continuous curve up to
deck translations depending on the time. -/
theorem exists_continuous_eq_add_deck (y : ℝ → ℝ × ℝ)
    (hy : ∀ s₀, ∃ f : ℝ → ℝ × ℝ, ContinuousAt f s₀ ∧ ∀ᶠ s in 𝓝 s₀, ∃ k : ℤ, y s = f s + deck k) :
    ∃ g : ℝ → ℝ × ℝ, Continuous g ∧ ∀ s, ∃ k : ℤ, g s = y s + deck k := by
  -- the angle of the first coordinate and the second coordinate are continuous
  have h1 : Continuous fun s => Circle.exp (y s).1 := by
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    obtain ⟨f, hf, hev⟩ := hy s₀
    have h2 : ContinuousAt (fun s => Circle.exp (f s).1) s₀ :=
      Circle.exp.continuous.continuousAt.comp hf.fst
    refine h2.congr ?_
    filter_upwards [hev] with s hs
    obtain ⟨k, hk⟩ := hs
    rw [hk]
    exact (Circle.exp_eq_exp.2 ⟨k, by rw [Prod.fst_add, deck_fst]⟩).symm
  have h2 : Continuous fun s => (y s).2 := by
    refine continuous_iff_continuousAt.2 fun s₀ => ?_
    obtain ⟨f, hf, hev⟩ := hy s₀
    refine hf.snd.congr ?_
    filter_upwards [hev] with s hs
    obtain ⟨k, hk⟩ := hs
    rw [hk, Prod.snd_add, deck_snd, add_zero]
  -- the angle lifts to the line
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun s => Circle.exp (y s).1, h1⟩ 0 (y 0).1 rfl
  refine ⟨fun s => (θ s, (y s).2), θ.continuous.prodMk h2, fun s => ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrFun hθ s)
  refine ⟨m, Prod.ext ?_ ?_⟩
  · rw [Prod.fst_add, deck_fst]
    exact hm
  · rw [Prod.snd_add, deck_snd, add_zero]

/-- Two curves of the plane, continuous at a time, which differ near this time by deck
translations depending on the time, differ near this time by one deck translation. -/
theorem eventually_eq_add_deck {g f : ℝ → ℝ × ℝ} {s₀ : ℝ} (hg : ContinuousAt g s₀)
    (hf : ContinuousAt f s₀) (h : ∀ᶠ s in 𝓝 s₀, ∃ k : ℤ, g s = f s + deck k) :
    ∃ k : ℤ, ∀ᶠ s in 𝓝 s₀, g s = f s + deck k := by
  obtain ⟨k₀, hk₀⟩ := h.self_of_nhds
  refine ⟨k₀, ?_⟩
  have hd : ContinuousAt (fun s => (g s).1 - (f s).1) s₀ := hg.fst.sub hf.fst
  have h1 : ∀ᶠ s in 𝓝 s₀, |((g s).1 - (f s).1) - ((g s₀).1 - (f s₀).1)| < 1 := by
    have h0 := hd.eventually (Metric.ball_mem_nhds ((g s₀).1 - (f s₀).1) one_pos)
    filter_upwards [h0] with s hs
    rwa [Real.dist_eq] at hs
  filter_upwards [h, h1] with s hs hs1
  obtain ⟨k, hk⟩ := hs
  rw [hk, hk₀] at hs1
  simp only [Prod.fst_add, deck_fst, add_sub_cancel_left] at hs1
  have h2 : |((k - k₀ : ℤ) : ℝ)| * (2 * Real.pi) < 1 := by
    have e : ((k - k₀ : ℤ) : ℝ) * (2 * Real.pi) = k * (2 * Real.pi) - k₀ * (2 * Real.pi) := by
      push_cast
      ring
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), ← abs_mul, e]
    exact hs1
  have h3 : |((k - k₀ : ℤ) : ℝ)| < 1 := by
    by_contra hcon
    have h4 : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := not_lt.1 hcon
    have h5 : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith [abs_nonneg ((k - k₀ : ℤ) : ℝ)]
  have h4 : k - k₀ = 0 := by
    have : |k - k₀| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  rw [hk, sub_eq_zero.1 h4]

/-- **The Hamiltonian field under a change of parameters.**  If the function `g` is the function
`g'` after the map `τ` near a point `p`, the differential of `τ` at `p` carries the Hamiltonian
field of `g` at `p` to the Hamiltonian field of `g'` at `τ p`, multiplied by its determinant. -/
theorem hamiltonian_comp {g g' : ℝ × ℝ → ℝ} {τ : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hτ : DifferentiableAt ℝ τ p) (hg' : DifferentiableAt ℝ g' (τ p))
    (h : ∀ᶠ x in 𝓝 p, g' (τ x) = g x) :
    fderiv ℝ τ p (hamiltonian g p) = (fderiv ℝ τ p).det • hamiltonian g' (τ p) := by
  have h1 : fderiv ℝ g p = (fderiv ℝ g' (τ p)).comp (fderiv ℝ τ p) := by
    have h2 : HasFDerivAt (fun x => g' (τ x)) ((fderiv ℝ g' (τ p)).comp (fderiv ℝ τ p)) p :=
      hg'.hasFDerivAt.comp p hτ.hasFDerivAt
    exact (h2.congr_of_eventuallyEq (h.mono fun x hx => hx.symm)).fderiv
  set A := fderiv ℝ τ p with hA
  set ℓ := fderiv ℝ g' (τ p) with hℓ
  have hdet : A.det = (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd]
  have hℓv : ∀ v : ℝ × ℝ, ℓ v = v.1 * ℓ (1, 0) + v.2 * ℓ (0, 1) := clm_apply_eq ℓ
  have hAv : ∀ v : ℝ × ℝ, A v = v.1 • A (1, 0) + v.2 • A (0, 1) := by
    intro v
    have : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]
  simp only [hamiltonian, h1, ContinuousLinearMap.comp_apply]
  rw [hAv, hdet, hℓv (A (0, 1)), hℓv (A (1, 0))]
  ext <;> simp <;> ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A level link of one slab map is a level link of another** with the same image of the
level, when the change of parameters preserves the orientation of the plane: the link is the
same, only the lifts change.  Here `F` and `F'` are slab maps over sets of heights which contain
the level `c`; near every point `p` of the level of `F` there is a smooth map `τ` of the plane
with `F' ∘ τ = F` and positive Jacobian determinant at `p`, and every point of the level of `F'`
has the same image as a point of the plane under `F`. -/
theorem IsLevelLink.transfer {F F' : ℝ × ℝ → E × ℝ} {S S' : Set ℝ} (hF : IsSlabMap F S)
    (hF' : IsSlabMap F' S') {c : ℝ} (hc' : c ∈ S') {n : ℕ}
    {L : Link 𝓘(ℝ, E) E n} {γ : Fin n → ℝ → ℝ × ℝ} (hL : IsLevelLink F c L γ)
    (htr : ∀ p, (F p).2 = c → ∃ τ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ τ p ∧
      (∀ᶠ x in 𝓝 p, F' (τ x) = F x) ∧ 0 < (fderiv ℝ τ p).det)
    (hsurj : ∀ q, (F' q).2 = c → ∃ p, F p = F' q) :
    ∃ γ' : Fin n → ℝ → ℝ × ℝ, IsLevelLink F' c L γ' := by
  choose! τ hτs hτe hτd using htr
  have hγc : ∀ i, Continuous (γ i) := fun i => (hL.contDiff i).continuous
  -- the pointwise lifts
  have hy : ∀ i s, F' (τ (γ i s) (γ i s)) = F (γ i s) := fun i s =>
    (hτe _ (hL.snd_apply i s)).self_of_nhds
  -- near a time, the change of parameters at this time lifts the curve
  have hloc : ∀ i s₀, ∀ᶠ s in 𝓝 s₀, F' (τ (γ i s₀) (γ i s)) = F (γ i s) := fun i s₀ =>
    (hγc i).continuousAt.eventually (hτe _ (hL.snd_apply i s₀))
  have hcont : ∀ i s₀, ContinuousAt (fun s => τ (γ i s₀) (γ i s)) s₀ := fun i s₀ =>
    ContinuousAt.comp (f := γ i) (hτs _ (hL.snd_apply i s₀)).continuousAt (hγc i).continuousAt
  have hmem : ∀ i s, (F' (τ (γ i s) (γ i s))).2 ∈ S' := fun i s => by
    rw [hy, hL.snd_apply]
    exact hc'
  -- the global lifts
  have hglue : ∀ i, ∃ g : ℝ → ℝ × ℝ, Continuous g ∧
      ∀ s, ∃ k : ℤ, g s = τ (γ i s) (γ i s) + deck k := fun i =>
    exists_continuous_eq_add_deck _ fun s₀ => ⟨_, hcont i s₀, by
      filter_upwards [hloc i s₀] with s hs
      exact hF'.exists_eq_add_deck (hmem i s) ((hy i s).trans hs.symm)⟩
  choose γ' hγ'c hγ' using hglue
  have happly : ∀ i s, F' (γ' i s) = F (γ i s) := fun i s => by
    obtain ⟨k, hk⟩ := hγ' i s
    rw [hk, hF'.apply_add_deck, hy]
  -- near a time, the lift is the curve after the change of parameters at this time
  have hP : ∀ i s₀, ∃ k : ℤ, ∀ᶠ s in 𝓝 s₀, γ' i s = τ (γ i s₀) (γ i s) + deck k := fun i s₀ => by
    refine eventually_eq_add_deck (hγ'c i).continuousAt (hcont i s₀) ?_
    filter_upwards [hloc i s₀] with s hs
    refine hF'.exists_eq_add_deck ?_ ((happly i s).trans hs.symm)
    rw [happly, hL.snd_apply]
    exact hc'
  refine ⟨γ', fun i => contDiff_iff_contDiffAt.2 fun s₀ => ?_, fun i s => ?_, fun q hq => ?_,
    fun i s₀ => ?_⟩
  · obtain ⟨k, hk⟩ := hP i s₀
    have h1 : ContDiffAt ℝ ∞ (fun s => τ (γ i s₀) (γ i s) + deck k) s₀ :=
      (ContDiffAt.comp (f := γ i) s₀ (hτs _ (hL.snd_apply i s₀))
        (hL.contDiff i).contDiffAt).add contDiffAt_const
    exact h1.congr_of_eventuallyEq hk
  · rw [happly, hL.apply]
  · obtain ⟨p, hp⟩ := hsurj q hq
    obtain ⟨i, s, k, rfl⟩ := hL.surj p (by rw [hp, hq])
    rw [hF.apply_add_deck, ← happly i s] at hp
    obtain ⟨k', hk'⟩ := hF'.exists_eq_add_deck (by rw [hq]; exact hc') hp.symm
    exact ⟨i, s, k', hk'⟩
  · obtain ⟨k, hk⟩ := hP i s₀
    obtain ⟨r, hr, hdir⟩ := hL.direction i s₀
    have hp₀ := hL.snd_apply i s₀
    have hτdiff : DifferentiableAt ℝ (τ (γ i s₀)) (γ i s₀) :=
      (hτs _ hp₀).differentiableAt (by simp)
    have hγd : HasDerivAt (γ i) (deriv (γ i) s₀) s₀ :=
      ((hL.contDiff i).differentiable (by simp) s₀).hasDerivAt
    have h1 : HasDerivAt (fun s => τ (γ i s₀) (γ i s) + deck k)
        (fderiv ℝ (τ (γ i s₀)) (γ i s₀) (deriv (γ i) s₀)) s₀ :=
      (hτdiff.hasFDerivAt.comp_hasDerivAt s₀ hγd).add_const _
    have h2 : deriv (γ' i) s₀ = fderiv ℝ (τ (γ i s₀)) (γ i s₀) (deriv (γ i) s₀) := by
      rw [Filter.EventuallyEq.deriv_eq hk]
      exact h1.deriv
    have h3 := hamiltonian_comp (g := fun p => (F p).2) (g' := fun p => (F' p).2) hτdiff
      ((hF'.isAnnulusHeight.contDiff.differentiable (by simp)) _)
      ((hτe _ hp₀).mono fun x hx => by rw [hx])
    refine ⟨r * (fderiv ℝ (τ (γ i s₀)) (γ i s₀)).det, mul_pos hr (hτd _ hp₀), ?_⟩
    rw [h2, hdir, map_smul, h3, hk.self_of_nhds, hF'.isAnnulusHeight.hamiltonian_add_deck,
      smul_smul]

end Knot
