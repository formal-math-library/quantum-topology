/-
The surface swept out by a smooth family of links.
-/
import Canon.Knot.CobordismCylinder
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The trace of a smooth family of links

A family of links `Φ t` of `ℝ³` which is smooth in the time `t` and the parameter of the circles
together, and which does not depend on `t` before some positive time and after some time less
than `1`, sweeps out a link cobordism from `Φ 0` to `Φ 1`: its level at the time `t` is the link
`Φ t`.  The maps `(s, τ) ↦ (Φ τ i s, τ)` parametrize it, and the pair (inner product with the
velocity of `Φ τ`, height form) orients it.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The map `(s, τ) ↦ (Φ τ i s, τ)` into the trace of a continuous family of links sends every
open set of parameters with `s` in an open interval of length `2π` onto a relatively open subset
of the trace. -/
theorem exists_isOpen_image_traceMap (Φ : ℝ → Link 𝓘(ℝ, F) F n)
    (hΦ : ∀ i, Continuous fun p : ℝ × ℝ => Φ p.1 i p.2) (i : Fin n) (s₀ : ℝ)
    {V' : Set (ℝ × ℝ)} (hV' : IsOpen V')
    (hsub : V' ⊆ Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ Set.univ) :
    ∃ U : Set (F × ℝ), IsOpen U ∧
      (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2)) '' V' =
        {p : F × ℝ | p.1 ∈ (Φ p.2).carrier} ∩ U := by
  classical
  -- the parameters of all the circles, on a closed interval of length `2π`
  let X : Type := Fin n × Set.Icc (s₀ - Real.pi) (s₀ + Real.pi)
  -- the pairs (parameter, point of the swept surface at that parameter), the parameter not in `V'`
  let C : Set (X × (F × ℝ)) :=
    {y | ¬ (y.1.1 = i ∧ ((y.1.2 : ℝ), y.2.2) ∈ V') ∧ Φ y.2.2 y.1.1 y.1.2 = y.2.1}
  have hcont : Continuous fun y : X × (F × ℝ) => Φ y.2.2 y.1.1 y.1.2 := by
    have h1 : Continuous fun z : Fin n × (ℝ × ℝ) => Φ z.2.1 z.1 z.2.2 :=
      continuous_prod_of_discrete_left.2 fun j => hΦ j
    exact h1.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_snd).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  have hC : IsClosed C := by
    have h1 : IsOpen {y : X × (F × ℝ) | y.1.1 = i} :=
      (isOpen_discrete {i}).preimage (continuous_fst.comp continuous_fst)
    have h2 : IsOpen {y : X × (F × ℝ) | ((y.1.2 : ℝ), y.2.2) ∈ V'} :=
      hV'.preimage ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_snd))
    exact (h1.inter h2).isClosed_compl.inter
      (isClosed_eq hcont (continuous_fst.comp continuous_snd))
  refine ⟨(Prod.snd '' C)ᶜ, (isClosedMap_snd_of_compactSpace C hC).isOpen_compl, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨s, τ⟩, hq, rfl⟩
    refine ⟨Set.mem_iUnion.2 ⟨i, s, rfl⟩, ?_⟩
    rintro ⟨y, ⟨hy1, hy2⟩, hy⟩
    apply hy1
    have hτ : y.2.2 = τ := congrArg Prod.snd hy
    have hx : y.2.1 = Φ τ i s := congrArg Prod.fst hy
    rw [hτ, hx] at hy2
    have hs := (hsub hq).1
    have hI := y.1.2.2
    have hlt : |(y.1.2 : ℝ) - s| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, hI.1, hI.2]
    obtain ⟨h1, h2⟩ := (Φ τ).eq_of_apply_eq_of_abs_sub_lt hy2 hlt
    refine ⟨h1, ?_⟩
    rw [hτ, h2]
    exact hq
  · rintro ⟨hp1, hp2⟩
    obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 hp1
    have hpi : 0 < 2 * Real.pi := by positivity
    obtain ⟨s', hs', hss'⟩ := ((Φ p.2).periodic j).exists_mem_Ico hpi s (s₀ - Real.pi)
    have hs'I : s' ∈ Set.Icc (s₀ - Real.pi) (s₀ + Real.pi) := ⟨hs'.1, by linarith [hs'.2]⟩
    have hps' : Φ p.2 j s' = p.1 := by rw [← hss', hs]
    have hy : (((j, ⟨s', hs'I⟩), p) : X × (F × ℝ)) ∉ C := fun hy => hp2 ⟨_, hy, rfl⟩
    have hy' : j = i ∧ (s', p.2) ∈ V' := by
      by_contra hcon
      exact hy ⟨hcon, hps'⟩
    refine ⟨(s', p.2), hy'.2, Prod.ext ?_ rfl⟩
    show Φ p.2 i s' = p.1
    rw [← hy'.1, hps']

/-- The derivative of `(s, τ) ↦ (Φ τ i s, τ)`. -/
theorem hasFDerivAt_traceMap (Φ : ℝ → Link 𝓘(ℝ, F) F n) {i : Fin n}
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2))
      (((fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 i p.2) (q.2, q.1)).comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => Φ p.1 i p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 i p.2) (q.2, q.1)) (q.2, q.1) :=
    (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hs : HasFDerivAt (fun q : ℝ × ℝ => (q.2, q.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) q :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  exact (hd.comp q hs).prodMk hasFDerivAt_snd

/-- The derivative of `(s, τ) ↦ (Φ τ i s, τ)` in the direction of the parameter of the circle is
the velocity of the link `Φ τ`. -/
theorem fderiv_traceMap_fst (Φ : ℝ → Link 𝓘(ℝ, F) F n) {i : Fin n}
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2)) q (1, 0) = (deriv (Φ q.2 i) q.1, 0) := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => Φ p.1 i p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 i p.2) (q.2, q.1)) (q.2, q.1) :=
    (hΦ.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => Φ q.2 i s)
      (fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 i p.2) (q.2, q.1) (0, 1)) q.1 :=
    HasFDerivAt.comp_hasDerivAt (l := fun p : ℝ × ℝ => Φ p.1 i p.2) (f := fun s : ℝ => (q.2, s))
      q.1 hd (HasDerivAt.prodMk (hasDerivAt_const q.1 q.2) (hasDerivAt_id' q.1))
  rw [(hasFDerivAt_traceMap Φ hΦ q).fderiv, h2.deriv]
  simp

/-- The derivative of `(s, τ) ↦ (Φ τ i s, τ)` in the direction of the time has height `1`. -/
theorem fderiv_traceMap_snd (Φ : ℝ → Link 𝓘(ℝ, F) F n) {i : Fin n}
    (hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) (q : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2)) q (0, 1) =
      (fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 i p.2) (q.2, q.1) (1, 0), 1) := by
  rw [(hasFDerivAt_traceMap Φ hΦ q).fderiv]
  simp

end Link

/-- The pair of forms of a collar over a curve with velocity `v` takes the value `‖v‖ ^ 2` on
the pair (`v`, a vector of height `1`). -/
theorem wedge_collarCoframe_of_height_one (v a : EuclideanSpace ℝ (Fin 3)) :
    wedge (collarCoframe v) (v, 0) (a, 1) = ‖v‖ ^ 2 := by
  simp [wedge, collarCoframe]

variable {n : ℕ}

/-- The map `(s, τ) ↦ (Φ τ i s, τ)`, for all times `τ` and parameters `s` in an open interval of
length `2π`, is a positive parametrization of the trace of the smooth family of links `Φ`, for
the pair (inner product with the velocity of `Φ τ`, height form). -/
theorem isPositiveChart_traceMap
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) (i : Fin n) (s₀ : ℝ) :
    IsPositiveChart {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (Φ p.2).carrier}
      (fun p => collarCoframe ((Φ p.2).velocityAt p.1))
      (Set.Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ Set.univ)
      (fun q : ℝ × ℝ => (Φ q.2 i q.1, q.2)) := by
  refine ⟨isOpen_Ioo.prod isOpen_univ,
    (((hΦ i).comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd).contDiffOn, ?_,
    fun V' hV' hV'o =>
      Link.exists_isOpen_image_traceMap Φ (fun j => (hΦ j).continuous) i s₀ hV'o hV',
    fun q _ => ?_⟩
  · rintro ⟨s, τ⟩ ⟨hs, -⟩ ⟨s', τ'⟩ ⟨hs', -⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    have hlt : |s - s'| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
    rw [((Φ τ).eq_of_apply_eq_of_abs_sub_lt h1 hlt).2]
  · rw [Link.fderiv_traceMap_fst Φ (hΦ i), Link.fderiv_traceMap_snd Φ (hΦ i)]
    show 0 < wedge (collarCoframe ((Φ q.2).velocityAt (Φ q.2 i q.1))) _ _
    rw [Link.velocityAt_apply, wedge_collarCoframe_of_height_one]
    have := (Φ q.2).deriv_ne_zero i q.1
    positivity

namespace LinkCobordism

/-- The trace of a smooth family of links `Φ t` of `ℝ³` that does not depend on the time `t`
before the time `ε > 0` and after the time `1 - ε`: the link cobordism from `Φ 0` to `Φ 1` whose
level at every time `t` is the link `Φ t`, oriented so that the pair (velocity of `Φ t`, upward
vector) is positive. -/
noncomputable def ofFamily
    (Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 i p.2) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ t < ε, Φ t = Φ 0) (h1 : ∀ t > 1 - ε, Φ t = Φ 1) : LinkCobordism (Φ 0) (Φ 1) where
  carrier := {p | p.1 ∈ (Φ p.2).carrier}
  coframe p := collarCoframe ((Φ p.2).velocityAt p.1)
  exists_chart' := by
    intro p hp
    obtain ⟨i, s₀, hs₀⟩ := Set.mem_iUnion.1 hp
    exact ⟨_, _, isPositiveChart_traceMap Φ hΦ i s₀, (s₀, p.2),
      ⟨by constructor <;> linarith [Real.pi_pos], Set.mem_univ _⟩, Prod.ext hs₀ rfl⟩
  isCompact' := by
    have h : {p : EuclideanSpace ℝ (Fin 3) × ℝ | p.1 ∈ (Φ p.2).carrier} ∩
        {p | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        ⋃ j : Fin n, (fun q : ℝ × ℝ => (Φ q.1 j q.2, q.1)) ''
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) := by
      ext p
      constructor
      · rintro ⟨hp, hp0, hp1⟩
        obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 hp
        have hpi : 0 < 2 * Real.pi := by positivity
        obtain ⟨s', hs', hss'⟩ := ((Φ p.2).periodic j).exists_mem_Ico hpi s 0
        refine Set.mem_iUnion.2 ⟨j, (p.2, s'), ⟨⟨hp0, hp1⟩, hs'.1, by linarith [hs'.2]⟩,
          Prod.ext ?_ rfl⟩
        show Φ p.2 j s' = p.1
        rw [← hss', hs]
      · intro hp
        obtain ⟨j, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
        exact ⟨Set.mem_iUnion.2 ⟨j, q.2, rfl⟩, hq.1.1, hq.1.2⟩
    rw [h]
    exact isCompact_iUnion fun j =>
      (isCompact_Icc.prod isCompact_Icc).image ((hΦ j).continuous.prodMk continuous_fst)
  bottom' := ⟨ε, hε, fun t ht => ⟨fun x => by
    show x ∈ (Φ t).carrier ↔ x ∈ (Φ 0).carrier
    rw [h0 t ht], fun i s => by
    show collarCoframe ((Φ t).velocityAt (Φ 0 i s)) = collarCoframe (deriv (Φ 0 i) s)
    rw [h0 t ht, Link.velocityAt_apply]⟩⟩
  top' := ⟨ε, hε, fun t ht => ⟨fun x => by
    show x ∈ (Φ t).carrier ↔ x ∈ (Φ 1).carrier
    rw [h1 t ht], fun i s => by
    show collarCoframe ((Φ t).velocityAt (Φ 1 i s)) = collarCoframe (deriv (Φ 1 i) s)
    rw [h1 t ht, Link.velocityAt_apply]⟩⟩

end LinkCobordism

end Knot
