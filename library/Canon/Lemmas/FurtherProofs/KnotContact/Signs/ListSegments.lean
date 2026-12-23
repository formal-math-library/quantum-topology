/-
Segments of lists that frame a Cauchy-Riemann operator.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Padding

/-!
# Segments of lists

Along a segment of independent lists of right-hand sides that span the cokernel, an invariant of the
framed problems is constant: near each time one list of equations frames all lists of the segment.

## Main results

* `KnotContact.eventually_isFraming_segment`: framings persist along segments.
* `KnotContact.eq_of_locally_eq`: quantities that are locally constant in a weak sense.
* `KnotContact.IsInvariant.eq_of_segment`: invariants are constant along segments of lists.
-/

open FloerAnalysis.Orientation Module Set SingularInstanton Topology
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff

noncomputable section

namespace KnotContact

section

variable {U T W E : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {D : U → T} {L : W →L[ℝ] E} {m n : ℕ} {a b : Fin m → T} {Q : U → Fin n → ℝ}
  {M : Matrix (Fin n) (Fin m) ℝ} {t₀ : ℝ}

/-- A framing persists when its vectors move a little along segments. -/
theorem eventually_isFraming_segment (R : Realisation U0 T0 Q0 W E) (hR : R.Realises D L)
    (hL : IsFredholm L) (ha : ∀ j, a j ∈ T0) (hb : ∀ j, b j ∈ T0)
    (h : Border.IsFraming (⟨m, n, fun j => (1 - t₀) • a j + t₀ • b j, Q, M⟩ : Border U T) D U0 T0
      Q0) :
    ∀ᶠ t in 𝓝 t₀, Border.IsFraming
      (⟨m, n, fun j => (1 - t) • a j + t • b j, Q, M⟩ : Border U T) D U0 T0 Q0 := by
  have hm (t : ℝ) (j : Fin m) : (1 - t) • a j + t • b j ∈ T0 :=
    T0.add_mem (T0.smul_mem _ (ha j)) (T0.smul_mem _ (hb j))
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms h.2.1
  let e (t : ℝ) (j : Fin m) : E := (1 - t) • R.tgt ⟨a j, ha j⟩ + t • R.tgt ⟨b j, hb j⟩
  have he (t : ℝ) : (fun j => R.tgt ⟨(1 - t) • a j + t • b j, hm t j⟩) = e t := funext fun j => by
    simp only [e, ← map_smul, ← map_add]
    rfl
  have hiff (t : ℝ) : Border.IsFraming (⟨m, n, fun j => (1 - t) • a j + t • b j, Q, M⟩ :
      Border U T) D U0 T0 Q0 ↔ Function.Bijective (bordered L (e t) ℓ M) := by
    rw [← he]
    exact R.isFraming_iff hR hL
      (⟨m, n, fun j => (1 - t) • a j + t • b j, Q, M⟩ : Border U T) (hm t) h.2.1 ℓ hℓ
  have hc : Continuous fun t => bordered L (e t) ℓ M := by
    refine (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((continuous_const.add
      (continuous_finsetSum _ fun j _ => ?_)).prodMk continuous_const)
    exact (ContinuousLinearMap.smulRightL ℝ _ _ _).continuous.comp (by fun_prop)
  have h0 := (hiff t₀).1 h
  have hopen := (ContinuousLinearEquiv.isOpen (E := W × (Fin m → ℝ)) (F := E × (Fin n → ℝ))
    (𝕜 := ℝ)).mem_nhds ⟨ContinuousLinearEquiv.ofBijective (bordered L (e t₀) ℓ M)
      (LinearMap.ker_eq_bot.2 h0.1) (LinearMap.range_eq_top.2 h0.2),
      ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  filter_upwards [hc.continuousAt.eventually hopen] with t ⟨u, hu⟩
  rw [hiff, ← hu]
  exact u.bijective

end

/-- A quantity that is constant on the members of a family at each time, and near each time on some
of them, is constant. -/
theorem eq_of_locally_eq {α β : Type*} {S : ℝ → Set α} {f : α → β}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S t, ∀ y ∈ S t, f x = f y)
    (hloc : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∃ x ∈ S t₀, ∀ᶠ t in 𝓝[Icc 0 1] t₀, ∃ y ∈ S t, f y = f x)
    {x y : α} (hx : x ∈ S 0) (hy : y ∈ S 1) : f x = f y := by
  let _ : TopologicalSpace β := ⊥
  have : DiscreteTopology β := ⟨rfl⟩
  have : Nonempty α := ⟨x⟩
  choose! u hu hu' using hloc
  have hcont : ContinuousOn (fun t => f (u t)) (Icc 0 1) := fun t₀ ht₀ => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu' t₀ ht₀, self_mem_nhdsWithin] with t ⟨y, hy, hyt⟩ ht
    rw [← hyt, hc t ht _ (hu t ht) y hy]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  rw [hc 0 h0 x hx _ (hu 0 h0), hc 1 h1 y hy _ (hu 1 h1)]
  exact isPreconnected_Icc.constant hcont h0 h1

/-- What holds near a time holds on the segments to the nearby times. -/
theorem eventually_forall_segment {p : ℝ → Prop} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (h : ∀ᶠ t in 𝓝[Icc 0 1] t₀, p t) :
    ∀ᶠ t in 𝓝[Icc 0 1] t₀, ∀ s ∈ Icc (0 : ℝ) 1, p (t₀ + s * (t - t₀)) := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine Metric.mem_nhdsWithin_iff.2 ⟨ε, hε, fun t ht s hs => h ?_⟩
  exact ((convex_ball t₀ ε).inter (convex_Icc 0 1)).add_smul_sub_mem
    ⟨Metric.mem_ball_self hε, ht₀⟩ ht hs

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {top : EndOperator} {r : Vec}
  {ρ : EndProblem → ℤˣ} {B : ℂ → Vec →L[ℝ] Vec} {m n n' : ℕ} {a b : Fin m → ℂ → Vec}
  {q : Fin n → (ℂ → Vec) → ℝ} {q' : Fin n' → (ℂ → Vec) → ℝ}

/-- **Segments of lists.**  An invariant has the same value at the ends of a segment of independent
lists that span the cokernel. -/
theorem IsInvariant.eq_of_segment (hρ : IsInvariant top r ρ) (R : EndRealisation top r W E)
    (htop : top.IsFramed r) (hB : B ∈ top.potentials) (ha : ∀ j, a j ∈ vanishingFar)
    (hb : ∀ j, b j ∈ vanishingFar) (hs : ∀ t ∈ Icc (0 : ℝ) 1,
      IsSpanning (dbarOperator (Fin.elim0 : Fin 0 → ℝ) B) R.source R.target
        fun j => (1 - t) • a j + t • b j)
    (hf : (top.problem B a q).IsFramed r) (hf' : (top.problem B b q').IsFramed r) :
    ρ (top.problem B a q) = ρ (top.problem B b q') := by
  have hD := (R.realises B hB).isLinearMap
  let φ (t : ℝ) (j : Fin m) : ℂ → Vec := (1 - t) • a j + t • b j
  have hφ0 : φ 0 = a := funext fun j => by simp [φ]
  have hφ1 : φ 1 = b := funext fun j => by simp [φ]
  have hφ (t : ℝ) (j : Fin m) : φ t j ∈ vanishingFar :=
    vanishingFar.add_mem (vanishingFar.smul_mem _ (ha j)) (vanishingFar.smul_mem _ (hb j))
  refine eq_of_locally_eq (S := fun t => {P | ∃ (n : ℕ) (q : Fin n → (ℂ → Vec) → ℝ),
    (top.problem B (φ t) q).IsFramed r ∧ P = top.problem B (φ t) q}) (f := ρ) ?_
    (fun t₀ ht₀ => ?_) ⟨n, q, by rwa [hφ0], by rw [hφ0]⟩ ⟨n', q', by rwa [hφ1], by rw [hφ1]⟩
  · rintro t - _ ⟨n, q, hq, rfl⟩ _ ⟨n', q', hq', rfl⟩
    exact hρ.eq_of_forms R htop hB (hφ t) hq hq'
  · have := finiteDimensional_preimageSpan hD (R.isFramed_iff.1 hf) (φ t₀)
    obtain ⟨n, Q, hQ⟩ := (hs t₀ ht₀).exists_isFraming hD (Q0 := formSpace)
      (fun q => isLinearMap_of_mem_discForms) fun ξ hξ h => congrArg Subtype.val
        (R.spaces.forms_separate ⟨ξ, hξ⟩ h)
    have hfr (t : ℝ) : (top.problem B (φ t) fun i ξ => Q ξ i).IsFramed r ↔ _ := R.isFramed_iff
    have hev := eventually_isFraming_segment R.spaces (R.realises B hB) (R.isFredholm B hB)
      (R.isFramed_iff.1 hf).1 (R.isFramed_iff.1 hf').1 hQ
    refine ⟨_, ⟨n, fun i ξ => Q ξ i, (hfr t₀).2 hQ, rfl⟩, ?_⟩
    filter_upwards [eventually_forall_segment ht₀ (nhdsWithin_le_nhds hev)] with t ht
    have h1 : t₀ + 1 * (t - t₀) = t := by ring
    have h0 : t₀ + 0 * (t - t₀) = t₀ := by ring
    refine ⟨_, ⟨n, fun i ξ => Q ξ i, (hfr t).2 ?_, rfl⟩, ?_⟩
    · have := ht 1 (right_mem_Icc.2 zero_le_one)
      rwa [h1] at this
    obtain ⟨ρ₁, hρ₁⟩ := hB.2
    obtain ⟨ρ₂, hρ₂⟩ := exists_radius ha
    obtain ⟨ρ₃, hρ₃⟩ := exists_radius hb
    have key := hρ.eq_of_path htop (B := fun _ => B) (ψ := fun s => φ (t₀ + s * (t - t₀)))
      (q := fun _ i ξ => Q ξ i) (R₀ := max ρ₁ (max ρ₂ ρ₃))
      (hB.1.comp contDiff_snd.contDiffOn fun _ h => h.2) (fun j => ?_)
      (fun i => isContinuousForm_const (hQ.2.1 i))
      (fun _ z hz h => hρ₁ z hz ((le_max_left _ _).trans h)) (fun s j z hz h => ?_)
      fun s hs => (hfr _).2 (ht s hs)
    · rw [h0, h1] at key
      exact key.symm
    · have hac : ContinuousOn (a j) upperHalf :=
        (puncturedHalf_elim0 ▸ (hf.1 j).2.1).continuousOn
      have hbc : ContinuousOn (b j) upperHalf :=
        (puncturedHalf_elim0 ▸ (hf'.1 j).2.1).continuousOn
      have hs : ContinuousOn (fun x : ℝ × ℂ => t₀ + x.1 * (t - t₀)) (univ ×ˢ upperHalf) := by
        fun_prop
      exact ((continuousOn_const.sub hs).smul (hac.comp continuousOn_snd fun _ h => h.2)).add
        (hs.smul (hbc.comp continuousOn_snd fun _ h => h.2))
    · have h2 := (le_max_right _ _).trans h
      simp only [φ, Pi.add_apply, Pi.smul_apply, hρ₂ j z hz ((le_max_left _ _).trans h2),
        hρ₃ j z hz ((le_max_right _ _).trans h2), smul_zero, add_zero]

end KnotContact

end
