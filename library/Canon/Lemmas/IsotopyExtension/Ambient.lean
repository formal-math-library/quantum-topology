/-
Isotopy extension for curves in a normed space: perturbations of the identity, extension of
displacement fields, ambient isotopies relative to a closed set.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Isotopy extension for curves in a normed space

## Perturbations of the identity

* `IsotopyExtension.exists_contDiff_inverse_id_add`: if `g` is `C^n` with derivative of norm at
  most `c < 1` everywhere, then `x ↦ x + g x` has a `C^n` two-sided inverse.
* `IsotopyExtension.mapsTo_id_add_of_lipschitzWith`: if moreover `g` vanishes on the frontier of
  a closed set `B`, then `x ↦ x + g x` preserves `B` and its complement.

## Displacement fields

Let `c i s t` be a family of curves in a finite-dimensional normed space `E`, jointly smooth in
the time `s` and the curve parameter `t`. Near a base time `s₀` we extend the displacement
`c i s t - c i s₀ t`, which is defined on the curves at time `s₀`, to a smooth map `g (s, x)` on
all of `ℝ × E`:

* `IsotopyExtension.exists_local_displacement`: the extension near one point of a curve, through
  a local inverse of `t ↦ ℓ (c s₀ t)` for a linear functional `ℓ` that does not vanish on the
  velocity.
* `IsotopyExtension.exists_contDiff_forall_mem_convex_of_local`: smooth gluing of local solutions
  of a convex constraint, from Mathlib's partition of unity lemma on manifolds.
* `IsotopyExtension.exists_displacement_field`: the global extension, vanishing at time `s₀`, on
  the frontier of a given set `B` and outside a bounded set.
* `IsotopyExtension.exists_forall_nnnorm_fderiv_le`: the space derivative of such a `g` is
  uniformly small for times close to `s₀`.

## Ambient isotopies

* `IsotopyExtension.IsAmbientIsotopyRel B H`: the family `H u`, `u ∈ ℝ`, is a smooth ambient
  isotopy of `E` that fixes the frontier of `B` pointwise and preserves `B` and its complement.
  Such families contain the constant one, compose stage by stage and can be reversed.
* `IsotopyExtension.exists_isAmbientIsotopyRel_of_family`: a smooth motion of finitely or
  infinitely many embedded curves whose union stays compact, whose points on the frontier of `B`
  are fixed and transverse to it, is induced at time `1` by an ambient isotopy relative to `B`.

The proof uses no flows of vector fields. Near each time the displacement field of the motion is
extended to the ambient space and added to the identity, which gives diffeomorphisms for nearby
times; these short isotopies are composed along the time axis by a connectedness argument.
-/

open Set Function Metric
open scoped ContDiff NNReal Topology

namespace IsotopyExtension

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A `C^n` perturbation of the identity whose derivative has norm at most `c < 1` everywhere
has a `C^n` two-sided inverse. -/
theorem exists_contDiff_inverse_id_add {n : WithTop ℕ∞} (hn : n ≠ 0) {g : E → E}
    (hg : ContDiff ℝ n g) {c : ℝ≥0} (hc : c < 1) (hg' : ∀ x, ‖fderiv ℝ g x‖₊ ≤ c) :
    ∃ K : E → E, ContDiff ℝ n K ∧ LeftInverse K (fun x => x + g x) ∧
      RightInverse K (fun x => x + g x) := by
  have hdiff : Differentiable ℝ g := hg.differentiable hn
  have hlip : LipschitzWith c g := lipschitzWith_of_nnnorm_fderiv_le hdiff hg'
  have happ : ApproximatesLinearOn (fun x => x + g x)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ c := by
    intro x _ y _
    have h1 := hlip.dist_le_mul x y
    have h : x + g x - (y + g y) - (x - y) = g x - g y := by abel
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.coe_id', id_eq]
    rw [h]
    simpa [dist_eq_norm] using h1
  have hcinv : Subsingleton E ∨
      c < ‖(((ContinuousLinearEquiv.refl ℝ E).symm : E ≃L[ℝ] E) : E →L[ℝ] E)‖₊⁻¹ := by
    by_cases hE : Subsingleton E
    · exact Or.inl hE
    · right
      have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
      simpa using hc
  let e : E ≃ₜ E := happ.toHomeomorph _ hcinv
  have he : ∀ x, e x = x + g x := fun x => rfl
  have hT : ∀ a, ‖-(fderiv ℝ g a)‖ < 1 := by
    intro a
    rw [norm_neg]
    exact lt_of_le_of_lt (hg' a) hc
  let f₀' : E → E ≃L[ℝ] E := fun a => ContinuousLinearEquiv.ofUnit (Units.oneSub _ (hT a))
  have hf₀' : ∀ a, HasFDerivAt (⇑e) ((f₀' a : E ≃L[ℝ] E) : E →L[ℝ] E) a := by
    intro a
    have h1 : HasFDerivAt (fun x => x + g x) (ContinuousLinearMap.id ℝ E + fderiv ℝ g a) a :=
      (hasFDerivAt_id a).add (hdiff a).hasFDerivAt
    have h2 : ((f₀' a : E ≃L[ℝ] E) : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E + fderiv ℝ g a := by
      ext x
      simp [f₀', ContinuousLinearEquiv.ofUnit]
    rw [h2]
    exact h1
  have hsmooth : ContDiff ℝ n (⇑e) := contDiff_id.add hg
  refine ⟨e.symm, e.contDiff_symm hf₀' hsmooth, ?_, ?_⟩
  · intro x
    have := e.symm_apply_apply x
    rwa [he] at this
  · intro y
    have := e.apply_symm_apply y
    rwa [he] at this

end Inverse

section Frontier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A segment that starts in the interior of a set and ends outside that interior meets the
frontier of the set. -/
theorem exists_mem_segment_frontier {B : Set E} {x y : E} (hx : x ∈ interior B)
    (hy : y ∉ interior B) : ∃ b ∈ segment ℝ x y, b ∈ frontier B := by
  by_contra hcon
  have hcon' : ∀ b ∈ segment ℝ x y, b ∉ frontier B := fun b hb hbf => hcon ⟨b, hb, hbf⟩
  have hsub : segment ℝ x y ⊆ interior B ∪ (closure B)ᶜ := by
    intro b hb
    by_cases h1 : b ∈ interior B
    · exact Or.inl h1
    · right
      intro h2
      exact hcon' b hb ⟨h2, h1⟩
  have hdisj : Disjoint (interior B) (closure B)ᶜ := by
    rw [Set.disjoint_left]
    intro b hb hb'
    exact hb' (subset_closure (interior_subset hb))
  rcases IsPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl hdisj hsub
    (convex_segment x y).isPreconnected with h | h
  · exact hy (h (right_mem_segment ℝ x y))
  · exact h (left_mem_segment ℝ x y) (subset_closure (interior_subset hx))

/-- If `g` is `c`-Lipschitz with `c < 1` and vanishes on the frontier of `B`, then the map
`x ↦ x + g x` sends the interior of `B` into itself. -/
theorem add_mem_interior_of_lipschitzWith {B : Set E} {g : E → E} {c : ℝ≥0} (hc : c < 1)
    (hlip : LipschitzWith c g) (h0 : ∀ x ∈ frontier B, g x = 0) {x : E} (hx : x ∈ interior B) :
    x + g x ∈ interior B := by
  by_contra hy
  obtain ⟨b, hb, hbf⟩ := exists_mem_segment_frontier hx hy
  have h1 : dist b x ≤ dist x (x + g x) := by
    have := segment_subset_closedBall_left x (x + g x) hb
    simpa [mem_closedBall] using this
  have h2 : dist x (x + g x) = ‖g x‖ := by simp [dist_eq_norm]
  have h3 : ‖g x‖ ≤ c * dist x b := by
    have := hlip.dist_le_mul x b
    rw [h0 b hbf] at this
    simpa [dist_eq_norm] using this
  have h4 : ‖g x‖ ≤ c * ‖g x‖ := by
    calc ‖g x‖ ≤ c * dist x b := h3
      _ ≤ c * ‖g x‖ := by
        gcongr
        rw [dist_comm, ← h2]; exact h1
  have hc' : (c : ℝ) < 1 := by exact_mod_cast hc
  have h5 : ‖g x‖ = 0 := by
    have h6 : 0 ≤ ‖g x‖ := norm_nonneg _
    nlinarith
  have h7 : g x = 0 := norm_eq_zero.mp h5
  rw [h7, add_zero] at hy
  exact hy hx

/-- If `g` is `c`-Lipschitz with `c < 1` and vanishes on the frontier of a closed set `B`, then
`x ↦ x + g x` maps `B` into `B` and the complement of `B` into the complement of `B`. -/
theorem mapsTo_id_add_of_lipschitzWith {B : Set E} (hB : IsClosed B) {g : E → E} {c : ℝ≥0}
    (hc : c < 1) (hlip : LipschitzWith c g) (h0 : ∀ x ∈ frontier B, g x = 0) :
    MapsTo (fun x => x + g x) B B ∧ MapsTo (fun x => x + g x) Bᶜ Bᶜ := by
  constructor
  · intro x hx
    by_cases hxi : x ∈ interior B
    · exact interior_subset (add_mem_interior_of_lipschitzWith hc hlip h0 hxi)
    · have hxf : x ∈ frontier B := ⟨subset_closure hx, hxi⟩
      simpa [h0 x hxf] using hx
  · intro x hx
    have hx' : x ∈ interior Bᶜ := by
      rw [interior_compl, hB.closure_eq]; exact hx
    have h0' : ∀ x ∈ frontier Bᶜ, g x = 0 := by
      intro y hy; rw [frontier_compl] at hy; exact h0 y hy
    exact interior_subset (add_mem_interior_of_lipschitzWith hc hlip h0' hx')

end Frontier

section Displacement

open scoped Manifold

section LocalInverse

/-- A nonzero real derivative, read as a continuous linear equivalence of the real line. -/
theorem hasFDerivAt_unitsEquivAut_of_deriv_ne_zero {u : ℝ → ℝ} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hd : deriv u t ≠ 0) :
    HasFDerivAt u ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv u t) hd) :
      ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ) t := by
  rw [hasFDerivAt_iff_hasDerivAt]
  simpa using hu.hasDerivAt

/-- A smooth real function has, near a point where its derivative does not vanish, a local
inverse that is smooth on an open set containing the image of a small interval. -/
theorem exists_local_inverse_of_deriv_ne_zero {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) {t₁ : ℝ}
    (hd : deriv u t₁ ≠ 0) :
    ∃ ε > 0, ∃ V : Set ℝ, IsOpen V ∧ ∃ ρ : ℝ → ℝ, ContDiffOn ℝ ∞ ρ V ∧
      ∀ t, |t - t₁| < ε → u t ∈ V ∧ ρ (u t) = t := by
  have hdiff : Differentiable ℝ u := hu.differentiable (by simp)
  have hf' := hasFDerivAt_unitsEquivAut_of_deriv_ne_zero (hdiff t₁) hd
  let Φ := ContDiffAt.toOpenPartialHomeomorph u hu.contDiffAt hf' (by simp)
  have hΦ : (Φ : ℝ → ℝ) = u := ContDiffAt.toOpenPartialHomeomorph_coe _ _ _
  have ht₁ : t₁ ∈ Φ.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  let S' : Set ℝ := Φ.source ∩ {t | deriv u t ≠ 0}
  have hS'open : IsOpen S' :=
    Φ.open_source.inter (isOpen_ne.preimage (hu.continuous_deriv (by simp)))
  have ht₁' : t₁ ∈ S' := ⟨ht₁, hd⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS'open t₁ ht₁'
  refine ⟨ε, hε, Φ '' S', Φ.isOpen_image_of_subset_source hS'open inter_subset_left, Φ.symm, ?_, ?_⟩
  · rintro y ⟨t, ht, rfl⟩
    have hy : Φ t ∈ Φ.target := Φ.map_source ht.1
    have hsymm : Φ.symm (Φ t) = t := Φ.left_inv ht.1
    refine ContDiffAt.contDiffWithinAt ?_
    apply Φ.contDiffAt_symm
      (f₀' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv u t) ht.2)) hy
    · rw [hsymm, hΦ]
      exact hasFDerivAt_unitsEquivAut_of_deriv_ne_zero (hdiff t) ht.2
    · rw [hsymm, hΦ]
      exact hu.contDiffAt
  · intro t ht
    have hmem : t ∈ S' := hball (by simpa [Real.dist_eq] using ht)
    refine ⟨⟨t, hmem, by rw [hΦ]⟩, ?_⟩
    rw [← hΦ]
    exact Φ.left_inv hmem.1

end LocalInverse

section LocalDisplacement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local extension of the displacement of a moving curve. Let `c s t` be jointly smooth and let
`ℓ` be a continuous linear functional with `ℓ (∂ₜ c s₀ t₁) ≠ 0`. Then on an open set `U` around
`c s₀ t₁` there is a smooth map `G (s, x)` that vanishes for `s = s₀`, equals the displacement
`c s t - c s₀ t` at the points `x = c s₀ t` with `t` near `t₁`, and equals `c s t₁ - c s₀ t₁` on
the level set of `ℓ` through `c s₀ t₁`. -/
theorem exists_local_displacement (c : ℝ → ℝ → E)
    (hc : ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1 p.2)) (s₀ t₁ : ℝ) (ℓ : E →L[ℝ] ℝ)
    (hℓ : ℓ (deriv (c s₀) t₁) ≠ 0) :
    ∃ ε > 0, ∃ U : Set E, IsOpen U ∧ c s₀ t₁ ∈ U ∧ ∃ G : ℝ × E → E,
      ContDiffOn ℝ ∞ G (univ ×ˢ U) ∧ (∀ x ∈ U, G (s₀, x) = 0) ∧
      (∀ s t, |t - t₁| < ε → c s₀ t ∈ U ∧ G (s, c s₀ t) = c s t - c s₀ t) ∧
      (∀ s, ∀ x ∈ U, ℓ x = ℓ (c s₀ t₁) → G (s, x) = c s t₁ - c s₀ t₁) := by
  have hc₀ : ContDiff ℝ ∞ (c s₀) := by
    have : c s₀ = (fun p : ℝ × ℝ => c p.1 p.2) ∘ (fun t => (s₀, t)) := rfl
    rw [this]
    exact hc.comp (contDiff_const.prodMk contDiff_id)
  have hu : ContDiff ℝ ∞ (fun t => ℓ (c s₀ t)) := ℓ.contDiff.comp hc₀
  have hderiv : deriv (fun t => ℓ (c s₀ t)) t₁ = ℓ (deriv (c s₀) t₁) := by
    have h1 : HasDerivAt (c s₀) (deriv (c s₀) t₁) t₁ :=
      ((hc₀.differentiable (by simp)) t₁).hasDerivAt
    exact (ℓ.hasFDerivAt.comp_hasDerivAt t₁ h1).deriv
  have hd : deriv (fun t => ℓ (c s₀ t)) t₁ ≠ 0 := by rw [hderiv]; exact hℓ
  obtain ⟨ε, hε, V, hV, ρ, hρ, hρu⟩ := exists_local_inverse_of_deriv_ne_zero hu hd
  have ht₁ := hρu t₁ (by simpa using hε)
  refine ⟨ε, hε, ℓ ⁻¹' V, hV.preimage ℓ.continuous, ht₁.1,
    fun p => c p.1 (ρ (ℓ p.2)) - c s₀ (ρ (ℓ p.2)), ?_, ?_, ?_, ?_⟩
  · have hρℓ : ContDiffOn ℝ ∞ (fun p : ℝ × E => ρ (ℓ p.2)) (univ ×ˢ (ℓ ⁻¹' V)) := by
      refine hρ.comp (ℓ.contDiff.comp contDiff_snd).contDiffOn ?_
      rintro ⟨s, x⟩ ⟨-, hx⟩
      exact hx
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × E => c p.1 (ρ (ℓ p.2))) (univ ×ˢ (ℓ ⁻¹' V)) :=
      hc.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hρℓ)
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × E => c s₀ (ρ (ℓ p.2))) (univ ×ˢ (ℓ ⁻¹' V)) :=
      hc₀.comp_contDiffOn hρℓ
    exact h1.sub h2
  · intro x _
    simp
  · intro s t ht
    obtain ⟨h1, h2⟩ := hρu t ht
    refine ⟨h1, ?_⟩
    simp only
    rw [h2]
  · intro s x _ hx
    simp only
    rw [hx, ht₁.2]

end LocalDisplacement

section Gluing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth gluing of local solutions of a convex constraint on a finite-dimensional normed space:
if `t x` is convex for every `x`, and near every point there is a smooth map with values in the
sets `t y`, then there is a globally smooth map `g` with `g x ∈ t x` for all `x`. -/
theorem exists_contDiff_forall_mem_convex_of_local {t : E → Set F} (ht : ∀ x, Convex ℝ (t x))
    (Hloc : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, g y ∈ t y) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x, g x ∈ t x := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, E) ht
    (fun x => by
      obtain ⟨U, hU, g, hg, hgt⟩ := Hloc x
      exact ⟨U, hU, g, contMDiffOn_iff_contDiffOn.mpr hg, hgt⟩)
  exact ⟨g, g.contMDiff.contDiff, hg⟩

/-- Extension of the displacement of a moving family of curves to a smooth field on the ambient
space. The curves `c i s t` are jointly smooth, `D i` is the parameter set of the `i`-th curve,
and `s₀` is a base time. Assume that the union of the curves at time `s₀` is compact, that it is
embedded in the sense of `hsep`, and that every point of it either has nonzero velocity and lies
off the frontier of `B`, or is a fixed point of the motion at which some functional `ℓ` is
nonzero on the velocity and locally constant on the frontier of `B`. Then there is a smooth map
`g (s, x)` with bounded support in `x`, vanishing for `s = s₀` and on the frontier of `B`, such
that `x ↦ x + g (s, x)` carries each curve at time `s₀` to the same curve at time `s`. -/
theorem exists_displacement_field {I : Type*} (B : Set E) (D : I → Set ℝ) (c : I → ℝ → ℝ → E)
    (s₀ : ℝ) (hc : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => c i p.1 p.2))
    (hcompact : IsCompact (⋃ i, c i s₀ '' D i))
    (hsep : ∀ i, ∀ t₁ ∈ D i, ∀ ε > 0, ∃ U ∈ 𝓝 (c i s₀ t₁), ∀ i', ∀ t' ∈ D i',
      c i' s₀ t' ∈ U → ∃ t, |t - t₁| < ε ∧ ∀ s, c i' s t' = c i s t)
    (hreg : ∀ i, ∀ t₁ ∈ D i,
      (deriv (c i s₀) t₁ ≠ 0 ∧ c i s₀ t₁ ∉ frontier B) ∨
      ∃ ℓ : E →L[ℝ] ℝ, ℓ (deriv (c i s₀) t₁) ≠ 0 ∧
        (∀ᶠ x in 𝓝 (c i s₀ t₁), x ∈ frontier B → ℓ x = ℓ (c i s₀ t₁)) ∧
        ∀ s, c i s t₁ = c i s₀ t₁) :
    ∃ g : ℝ × E → E, ContDiff ℝ ∞ g ∧ (∀ x, g (s₀, x) = 0) ∧
      (∀ s, ∀ x ∈ frontier B, g (s, x) = 0) ∧
      (∀ s i, ∀ t ∈ D i, g (s, c i s₀ t) = c i s t - c i s₀ t) ∧
      ∃ R : ℝ, ∀ s x, R ≤ ‖x‖ → g (s, x) = 0 := by
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_ball (0 : E)
  let T : ℝ × E → Set E := fun p => {v | (p.1 = s₀ → v = 0) ∧ (p.2 ∈ frontier B → v = 0) ∧
    (R ≤ ‖p.2‖ → v = 0) ∧ ∀ i, ∀ t ∈ D i, p.2 = c i s₀ t → v = c i p.1 t - c i s₀ t}
  have hconv : ∀ p, Convex ℝ (T p) := by
    intro p v hv w hw a b _ _ hab
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun i t ht hx => ?_⟩
    · rw [hv.1 h, hw.1 h]; simp
    · rw [hv.2.1 h, hw.2.1 h]; simp
    · rw [hv.2.2.1 h, hw.2.2.1 h]; simp
    · rw [hv.2.2.2 i t ht hx, hw.2.2.2 i t ht hx, Convex.combo_self hab]
  have hloc : ∀ p : ℝ × E, ∃ U ∈ 𝓝 p, ∃ g : ℝ × E → E, ContDiffOn ℝ ∞ g U ∧
      ∀ q ∈ U, g q ∈ T q := by
    rintro ⟨s₁, x₁⟩
    by_cases hx₁ : x₁ ∈ ⋃ i, c i s₀ '' D i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx₁
      obtain ⟨t₁, ht₁, rfl⟩ := hi
      have hnorm : c i s₀ t₁ ∈ ball (0 : E) R := hR hx₁
      -- the functional and the neighbourhood on which frontier points are harmless
      obtain ⟨ℓ, hℓ, N, hN, hNfr⟩ : ∃ ℓ : E →L[ℝ] ℝ, ℓ (deriv (c i s₀) t₁) ≠ 0 ∧
          ∃ N ∈ 𝓝 (c i s₀ t₁), ∀ x ∈ N, x ∈ frontier B →
            ℓ x = ℓ (c i s₀ t₁) ∧ ∀ s, c i s t₁ = c i s₀ t₁ := by
        rcases hreg i t₁ ht₁ with ⟨hd, hfr⟩ | ⟨ℓ, hℓ, hev, hfix⟩
        · obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ (deriv (c i s₀) t₁) (norm_ne_zero_iff.mpr hd)
          refine ⟨ℓ, ?_, (frontier B)ᶜ, isClosed_frontier.isOpen_compl.mem_nhds hfr, ?_⟩
          · rw [hℓ]
            exact_mod_cast norm_ne_zero_iff.mpr hd
          · intro x hx hx'
            exact absurd hx' hx
        · exact ⟨ℓ, hℓ, _, hev, fun x hx hx' => ⟨hx hx', hfix⟩⟩
      obtain ⟨ε, hε, U, hUo, hU, G, hG, hG0, hGc, hGℓ⟩ :=
        exists_local_displacement (c i) (hc i) s₀ t₁ ℓ hℓ
      obtain ⟨U', hU', hsep'⟩ := hsep i t₁ ht₁ ε hε
      refine ⟨univ ×ˢ (U ∩ U' ∩ ball (0 : E) R ∩ N), ?_, G, ?_, ?_⟩
      · refine prod_mem_nhds Filter.univ_mem ?_
        exact Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (hUo.mem_nhds hU) hU')
          (isOpen_ball.mem_nhds hnorm)) hN
      · refine hG.mono ?_
        rintro ⟨s, x⟩ ⟨-, hx⟩
        exact ⟨mem_univ _, hx.1.1.1⟩
      · rintro ⟨s, x⟩ ⟨-, ⟨⟨hxU, hxU'⟩, hxR⟩, hxN⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hs
          simp only at hs
          rw [hs]
          exact hG0 x hxU
        · intro hfr
          obtain ⟨h1, h2⟩ := hNfr x hxN hfr
          rw [hGℓ s x hxU h1, h2 s, sub_self]
        · intro hRx
          simp only [mem_ball, dist_zero_right] at hxR
          exact absurd hRx (not_le.mpr hxR)
        · intro i' t' ht' hx
          simp only at hx
          rw [hx] at hxU'
          obtain ⟨t, ht, hst⟩ := hsep' i' t' ht' hxU'
          simp only
          rw [hx, hst s₀, (hGc s t ht).2, hst s]
    · have hclosed : IsClosed (⋃ i, c i s₀ '' D i) := hcompact.isClosed
      refine ⟨univ ×ˢ (⋃ i, c i s₀ '' D i)ᶜ,
        prod_mem_nhds Filter.univ_mem (hclosed.isOpen_compl.mem_nhds hx₁), fun _ => 0,
        contDiffOn_const, ?_⟩
      rintro ⟨s, x⟩ ⟨-, hx⟩
      refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
      intro i t ht hxt
      have hmem : x ∈ ⋃ i, c i s₀ '' D i := mem_iUnion.mpr ⟨i, t, ht, hxt.symm⟩
      exact absurd hmem hx
  obtain ⟨g, hg, hgT⟩ := exists_contDiff_forall_mem_convex_of_local hconv hloc
  refine ⟨g, hg, fun x => (hgT (s₀, x)).1 rfl, fun s x hx => (hgT (s, x)).2.1 hx, ?_, R, ?_⟩
  · intro s i t ht
    exact (hgT (s, c i s₀ t)).2.2.2 i t ht rfl
  · intro s x hx
    exact (hgT (s, x)).2.2.1 hx

end Gluing

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the space variable of a jointly differentiable map `g (s, x)`. -/
theorem fderiv_snd_eq_comp_inr {g : ℝ × E → E} (hg : Differentiable ℝ g) (s : ℝ) (x : E) :
    fderiv ℝ (fun y => g (s, y)) x = (fderiv ℝ g (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h1 : HasFDerivAt (fun y : E => (s, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hasFDerivAt_prodMk_right s x
  have h2 : HasFDerivAt g (fderiv ℝ g (s, x)) (s, x) := (hg (s, x)).hasFDerivAt
  exact (h2.comp x h1).fderiv

variable [FiniteDimensional ℝ E]

/-- Let `g (s, x)` be jointly smooth, zero for `s = s₀` and zero for `‖x‖ ≥ R`. Then for times `s`
close to `s₀` the derivative of `x ↦ g (s, x)` is uniformly small. -/
theorem exists_forall_nnnorm_fderiv_le {g : ℝ × E → E} (hg : ContDiff ℝ ∞ g) {s₀ : ℝ}
    (h0 : ∀ x, g (s₀, x) = 0) {R : ℝ} (hR : ∀ s x, R ≤ ‖x‖ → g (s, x) = 0) {η : ℝ≥0}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ s, |s - s₀| < δ → ∀ x, ‖fderiv ℝ (fun y => g (s, y)) x‖₊ ≤ η := by
  have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
  let ψ : ℝ × E → E →L[ℝ] E := fun p => (fderiv ℝ g p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hψ : Continuous ψ :=
    (hg.continuous_fderiv (by simp)).clm_comp continuous_const
  have hopen : IsOpen {p : ℝ × E | ‖ψ p‖₊ < η} := isOpen_lt hψ.nnnorm continuous_const
  have hzero : ∀ x, ψ (s₀, x) = 0 := by
    intro x
    have h1 := fderiv_snd_eq_comp_inr hdiff s₀ x
    have h2 : (fun y => g (s₀, y)) = fun _ => (0 : E) := funext h0
    rw [h2] at h1
    simpa using h1.symm
  have hsub : ({s₀} : Set ℝ) ×ˢ closedBall (0 : E) R ⊆ {p : ℝ × E | ‖ψ p‖₊ < η} := by
    rintro ⟨s, x⟩ ⟨hs, -⟩
    simp only [mem_singleton_iff] at hs
    simp only [Set.mem_ofPred_eq, hs, hzero x, nnnorm_zero]
    exact hη
  obtain ⟨u, v, hu, -, hsu, hRv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : E) R) hopen hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hu s₀ (hsu rfl)
  refine ⟨δ, hδ, fun s hs x => ?_⟩
  have hsu' : s ∈ u := hball (by simpa [Real.dist_eq] using hs)
  by_cases hx : ‖x‖ ≤ R
  · have hmem : (s, x) ∈ u ×ˢ v := ⟨hsu', hRv (by simpa using hx)⟩
    rw [fderiv_snd_eq_comp_inr hdiff]
    exact le_of_lt (huv hmem)
  · have hev : (fun y => g (s, y)) =ᶠ[𝓝 x] fun _ => (0 : E) := by
      have hopen' : IsOpen {y : E | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen'.mem_nhds (not_le.mp hx)] with y hy
      exact hR s y (le_of_lt hy)
    rw [hev.fderiv_eq]
    simp

end Tube

end Displacement

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An ambient isotopy of the normed space `E` relative to a set `B`: a jointly smooth family
`H u`, `u ∈ ℝ`, of diffeomorphisms of `E` that starts at the identity, such that every `H u`
fixes the frontier of `B` pointwise and preserves both `B` and its complement. -/
def IsAmbientIsotopyRel (B : Set E) (H : ℝ → E → E) : Prop :=
  ContDiff ℝ ∞ (fun p : ℝ × E => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
  ∀ u, (∃ K : E → E, ContDiff ℝ ∞ K ∧ LeftInverse K (H u) ∧ RightInverse K (H u)) ∧
    (∀ x ∈ frontier B, H u x = x) ∧ MapsTo (H u) B B ∧ MapsTo (H u) Bᶜ Bᶜ

/-- The constant family at the identity is an ambient isotopy. -/
theorem IsAmbientIsotopyRel.refl (B : Set E) : IsAmbientIsotopyRel B (fun _ x => x) :=
  ⟨contDiff_snd, fun _ => rfl, fun _ =>
    ⟨⟨id, contDiff_id, fun _ => rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ hx => hx, fun _ hx => hx⟩⟩

/-- Ambient isotopies compose stage by stage. -/
theorem IsAmbientIsotopyRel.comp {B : Set E} {H₁ H₂ : ℝ → E → E}
    (h₁ : IsAmbientIsotopyRel B H₁) (h₂ : IsAmbientIsotopyRel B H₂) :
    IsAmbientIsotopyRel B (fun u x => H₂ u (H₁ u x)) := by
  refine ⟨?_, fun x => ?_, fun u => ?_⟩
  · exact h₂.1.comp (contDiff_fst.prodMk h₁.1)
  · simp only
    rw [h₁.2.1, h₂.2.1]
  · obtain ⟨⟨K₁, hK₁, hl₁, hr₁⟩, hf₁, hB₁, hC₁⟩ := h₁.2.2 u
    obtain ⟨⟨K₂, hK₂, hl₂, hr₂⟩, hf₂, hB₂, hC₂⟩ := h₂.2.2 u
    refine ⟨⟨K₁ ∘ K₂, hK₁.comp hK₂, fun x => ?_, fun x => ?_⟩, fun x hx => ?_,
      fun x hx => hB₂ (hB₁ hx), fun x hx => hC₂ (hC₁ hx)⟩
    · simp only [comp_apply]
      rw [hl₂, hl₁]
    · simp only [comp_apply]
      rw [hr₁, hr₂]
    · simp only
      rw [hf₁ x hx, hf₂ x hx]

/-- An ambient isotopy can be run backwards: there is an ambient isotopy whose final stage is the
inverse of the final stage of the given one. -/
theorem IsAmbientIsotopyRel.exists_reverse {B : Set E} {H : ℝ → E → E}
    (h : IsAmbientIsotopyRel B H) :
    ∃ H' : ℝ → E → E, IsAmbientIsotopyRel B H' ∧ ∀ x, H' 1 (H 1 x) = x := by
  obtain ⟨⟨K₁, hK₁, hl₁, hr₁⟩, hf₁, hB₁, hC₁⟩ := h.2.2 1
  have hK₁f : ∀ x ∈ frontier B, K₁ x = x := by
    intro x hx
    have := hl₁ x
    rwa [hf₁ x hx] at this
  have hK₁B : MapsTo K₁ B B := by
    intro x hx
    by_contra hcon
    have := hC₁ hcon
    rw [hr₁ x] at this
    exact this hx
  have hK₁C : MapsTo K₁ Bᶜ Bᶜ := by
    intro x hx hcon
    have := hB₁ hcon
    rw [hr₁ x] at this
    exact hx this
  refine ⟨fun u x => H (1 - u) (K₁ x), ⟨?_, fun x => ?_, fun u => ?_⟩, fun x => ?_⟩
  · exact h.1.comp ((contDiff_const.sub contDiff_fst).prodMk (hK₁.comp contDiff_snd))
  · simp only [sub_zero]
    exact hr₁ x
  · obtain ⟨⟨K, hK, hl, hr⟩, hf, hB, hC⟩ := h.2.2 (1 - u)
    refine ⟨⟨H 1 ∘ K, ?_, fun x => ?_, fun x => ?_⟩, fun x hx => ?_,
      fun x hx => hB (hK₁B hx), fun x hx => hC (hK₁C hx)⟩
    · have h1 : ContDiff ℝ ∞ (H 1) := by
        have : H 1 = (fun p : ℝ × E => H p.1 p.2) ∘ (fun x => ((1 : ℝ), x)) := rfl
        rw [this]
        exact h.1.comp (contDiff_const.prodMk contDiff_id)
      exact h1.comp hK
    · simp only [comp_apply]
      rw [hl, hr₁]
    · simp only [comp_apply]
      rw [hl₁, hr]
    · simp only
      rw [hK₁f x hx, hf x hx]
  · simp only [sub_self]
    rw [hl₁, h.2.1]

end Isotopy

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A jointly smooth family of perturbations `x ↦ x + g (s, x)` of the identity, run along a time
change `τ`, is an ambient isotopy relative to a closed set `B` as soon as `g` vanishes at time
`τ 0`, vanishes on the frontier of `B`, and has space derivative of norm at most `1/2` at all
times in the range of `τ`. -/
theorem isAmbientIsotopyRel_id_add {B : Set E} (hB : IsClosed B) {g : ℝ × E → E}
    (hg : ContDiff ℝ ∞ g) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (h0 : ∀ x, g (τ 0, x) = 0)
    (hfr : ∀ s, ∀ x ∈ frontier B, g (s, x) = 0)
    (hsmall : ∀ u x, ‖fderiv ℝ (fun y => g (τ u, y)) x‖₊ ≤ (1 / 2 : ℝ≥0)) :
    IsAmbientIsotopyRel B (fun u x => x + g (τ u, x)) := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine ⟨?_, fun x => ?_, fun u => ?_⟩
  · exact contDiff_snd.add (hg.comp ((hτ.comp contDiff_fst).prodMk contDiff_snd))
  · simp only
    rw [h0, add_zero]
  · have hgu : ContDiff ℝ ∞ (fun y => g (τ u, y)) :=
      hg.comp (contDiff_const.prodMk contDiff_id)
    have hhalf : (1 / 2 : ℝ≥0) < 1 := by
      rw [← NNReal.coe_lt_coe]; norm_num
    have hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun y => g (τ u, y)) :=
      lipschitzWith_of_nnnorm_fderiv_le (hgu.differentiable (by simp)) (hsmall u)
    obtain ⟨hBB, hCC⟩ := mapsTo_id_add_of_lipschitzWith hB hhalf hlip (fun x hx => hfr (τ u) x hx)
    refine ⟨exists_contDiff_inverse_id_add (by simp) hgu hhalf (hsmall u), fun x hx => ?_, hBB, hCC⟩
    simp only
    rw [hfr (τ u) x hx, add_zero]

/-- Isotopy extension for a moving family of curves in a finite-dimensional normed space, relative
to a closed set `B`. The curves `c i s t` are jointly smooth in the time `s` and the parameter
`t`, and `D i` is the parameter set of the `i`-th curve. Assume that at every time the union of
the curves is compact and embedded in the sense of `hsep`, and that every point of it either has
nonzero velocity and lies off the frontier of `B`, or is fixed during the motion and admits a
functional `ℓ` that is nonzero on the velocity and locally constant on the frontier of `B`. Then
an ambient isotopy relative to `B` carries the curves at time `0` to the curves at time `1`,
parameter by parameter. -/
theorem exists_isAmbientIsotopyRel_of_family {I : Type*} {B : Set E} (hB : IsClosed B)
    (D : I → Set ℝ) (c : I → ℝ → ℝ → E)
    (hc : ∀ i, ContDiff ℝ ∞ (fun p : ℝ × ℝ => c i p.1 p.2))
    (hcompact : ∀ s₀, IsCompact (⋃ i, c i s₀ '' D i))
    (hsep : ∀ s₀ i, ∀ t₁ ∈ D i, ∀ ε > 0, ∃ U ∈ 𝓝 (c i s₀ t₁), ∀ i', ∀ t' ∈ D i',
      c i' s₀ t' ∈ U → ∃ t, |t - t₁| < ε ∧ ∀ s, c i' s t' = c i s t)
    (hreg : ∀ s₀ i, ∀ t₁ ∈ D i,
      (deriv (c i s₀) t₁ ≠ 0 ∧ c i s₀ t₁ ∉ frontier B) ∨
      ∃ ℓ : E →L[ℝ] ℝ, ℓ (deriv (c i s₀) t₁) ≠ 0 ∧
        (∀ᶠ x in 𝓝 (c i s₀ t₁), x ∈ frontier B → ℓ x = ℓ (c i s₀ t₁)) ∧
        ∀ s, c i s t₁ = c i s₀ t₁) :
    ∃ H : ℝ → E → E, IsAmbientIsotopyRel B H ∧ ∀ i, ∀ t ∈ D i, H 1 (c i 0 t) = c i 1 t := by
  let Rel : ℝ → ℝ → Prop := fun s s' =>
    ∃ H : ℝ → E → E, IsAmbientIsotopyRel B H ∧ ∀ i, ∀ t ∈ D i, H 1 (c i s t) = c i s' t
  have hrefl : ∀ s, Rel s s := fun s => ⟨_, IsAmbientIsotopyRel.refl B, fun _ _ _ => rfl⟩
  have hsymm : ∀ s s', Rel s s' → Rel s' s := by
    rintro s s' ⟨H, hH, h1⟩
    obtain ⟨H', hH', hrev⟩ := hH.exists_reverse
    refine ⟨H', hH', fun i t ht => ?_⟩
    rw [← h1 i t ht, hrev]
  have htrans : ∀ s s' s'', Rel s s' → Rel s' s'' → Rel s s'' := by
    rintro s s' s'' ⟨H₁, hH₁, h1⟩ ⟨H₂, hH₂, h2⟩
    refine ⟨_, hH₁.comp hH₂, fun i t ht => ?_⟩
    rw [h1 i t ht, h2 i t ht]
  have hlocal : ∀ s₀, ∃ δ > 0, ∀ s', |s' - s₀| < δ → Rel s₀ s' := by
    intro s₀
    obtain ⟨g, hg, hg0, hgfr, hgc, R, hR⟩ :=
      exists_displacement_field B D c s₀ hc (hcompact s₀) (hsep s₀) (hreg s₀)
    obtain ⟨δ, hδ, hsmall⟩ :=
      exists_forall_nnnorm_fderiv_le hg hg0 hR (η := 1 / 2) (by norm_num)
    refine ⟨δ, hδ, fun s' hs' => ?_⟩
    let τ : ℝ → ℝ := fun u => s₀ + Real.smoothTransition u * (s' - s₀)
    have hτ : ContDiff ℝ ∞ τ :=
      contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
    have hτ0 : τ 0 = s₀ := by simp [τ, Real.smoothTransition.zero]
    have hτ1 : τ 1 = s' := by simp [τ, Real.smoothTransition.one]
    have hτδ : ∀ u, |τ u - s₀| < δ := by
      intro u
      have h1 : τ u - s₀ = Real.smoothTransition u * (s' - s₀) := by simp [τ]
      rw [h1, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
      calc Real.smoothTransition u * |s' - s₀| ≤ 1 * |s' - s₀| :=
            mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one u) (abs_nonneg _)
        _ < δ := by rw [one_mul]; exact hs'
    refine ⟨fun u x => x + g (τ u, x), isAmbientIsotopyRel_id_add hB hg hτ ?_ hgfr ?_, ?_⟩
    · intro x
      rw [hτ0]
      exact hg0 x
    · intro u x
      exact hsmall (τ u) (hτδ u) x
    · intro i t ht
      simp only
      rw [hτ1, hgc s' i t ht]
      abel
  have hopen : IsOpen {s | Rel 0 s} := by
    rw [Metric.isOpen_iff]
    intro s₀ hs₀
    obtain ⟨δ, hδ, hloc⟩ := hlocal s₀
    refine ⟨δ, hδ, fun s' hs' => ?_⟩
    exact htrans 0 s₀ s' hs₀ (hloc s' (by simpa [Real.dist_eq] using hs'))
  have hclosed : IsClosed {s | Rel 0 s} := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro s₀ hs₀
    obtain ⟨δ, hδ, hloc⟩ := hlocal s₀
    refine ⟨δ, hδ, fun s' hs' hcon => ?_⟩
    exact hs₀ (htrans 0 s' s₀ hcon (hsymm s₀ s' (hloc s' (by simpa [Real.dist_eq] using hs'))))
  have huniv : {s | Rel 0 s} = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hrefl 0⟩
  have h1 : (1 : ℝ) ∈ {s | Rel 0 s} := by rw [huniv]; exact mem_univ _
  exact h1

end Extension

end IsotopyExtension
