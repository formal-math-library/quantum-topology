/-
Limits of isomorphisms which carry operators and signs along.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses

/-!
# Limits of isomorphisms which carry signs along

The operators over a manifold with given limits at the ends are closed.  If isomorphisms carry such
operators to operators with other limits, then so do their limits, and signs which they carry along
are carried along by the limits, too.  For example, gauge transformations with limits at the ends
are limits of gauge transformations which do not depend on the time far out on the ends.

## Main results

* `FurtherProofs.InstantonKnot.isClosed_endClass`: operators with given limits are closed.
* `FurtherProofs.InstantonKnot.carriesSigns_of_limit`: **limits of isomorphisms** carry signs
  along.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

section Closed

variable {ι κ : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A small operator almost splits into itself and zero. -/
private theorem isSplit_prodMap_zero {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {P : Pieces E F (E × E₀) (F × F₀)} {c η : ℝ}
    (hP : P.IsBoundedBy c) (hc : 0 ≤ c) {U : E →L[ℝ] F} (hU : ‖U‖ ≤ η) :
    P.IsSplit U (U.prodMap 0) (2 * (c * η)) := by
  have h1 (v : E × E₀) : ‖U.prodMap (0 : E₀ →L[ℝ] F₀) v‖ ≤ η * ‖v‖ := norm_prod_le_iff.2
    ⟨U.le_of_opNorm_le_of_le hU (norm_fst_le v), norm_zero.trans_le
      (mul_nonneg ((norm_nonneg U).trans hU) (norm_nonneg v))⟩
  have hη : 0 ≤ η := (norm_nonneg U).trans hU
  refine ⟨fun u => ?_, fun v => ?_⟩
  · refine (norm_sub_le _ _).trans ((add_le_add ((h1 _).trans
      (mul_le_mul_of_nonneg_left (hP.norm_cut u) hη)) ((hP.norm_cutF _).trans
        (mul_le_mul_of_nonneg_left (U.le_of_opNorm_le hU u) hc))).trans_eq (by ring))
  · refine (norm_sub_le _ _).trans ((add_le_add (U.le_of_opNorm_le_of_le hU (hP.norm_glue v))
      ((hP.norm_glueF _).trans (mul_le_mul_of_nonneg_left (h1 v) hc))).trans_eq (by ring))

variable {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)]
  [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)] [Fintype κ] [l.NeBot]
  {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {D : E →L[ℝ] F} {K : ∀ k, E₀ k →L[ℝ] F₀ k}

/-- **The operators with given limits** at the ends are closed. -/
theorem isClosed_endClass (hP : ∀ k, IsExhausting l (P k)) : IsClosed (endClass l P D K) := by
  refine isClosed_of_closure_subset fun T hT => ?_
  rw [Metric.mem_closure_iff] at hT
  obtain ⟨T₀, h₀, -⟩ := hT 1 one_pos
  have h1 : T - T₀ ∈ approximable E F := by
    refine (Submodule.isClosed_topologicalClosure _).closure_subset
      (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨T', h', h2⟩ := hT ε hε
    exact ⟨T' - T₀, sub_mem_of_mem_endClass hP h₀ h', by rwa [dist_sub_right]⟩
  refine ⟨h₀.1.mono fun a ha => ?_, fun k ε hε => ?_⟩
  · rw [← sub_add_sub_cancel T T₀ D, ContinuousLinearMap.add_comp]
    exact add_mem (mem_approximable_comp h1 _) ha
  · obtain ⟨c, hc1, -, hc⟩ := (hP k).exists_one_le 1
    have hc0 : 0 < c := zero_lt_one.trans_le hc1
    obtain ⟨T', h', h2⟩ := hT (ε / (4 * c)) (by positivity)
    filter_upwards [hc, h'.2 k _ (half_pos hε)] with i hi hs
    have h3 := hs.add (isSplit_prodMap_zero hi hc0.le ((dist_eq_norm T T').symm.trans_le h2.le))
    have h4 : T'.prodMap (K k) + (T - T').prodMap 0 = T.prodMap (K k) :=
      ContinuousLinearMap.ext fun x => Prod.ext (add_sub_cancel _ _) (add_zero _)
    rw [h4, add_sub_cancel] at h3
    exact h3.mono (by field_simp; norm_num)

end Closed

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- The isomorphisms `a` and `b` carry the operators in `𝒟` to operators in `𝒟'`, and their signs
`σ` to the signs `σ'`. -/
structure CarriesSigns (𝒟 : Set (E →L[ℝ] F)) (σ : BorderFunction E F) (𝒟' : Set (G →L[ℝ] H))
    (σ' : BorderFunction G H) (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) : Prop where
  mem {T : E →L[ℝ] F} : T ∈ 𝒟 → (b : F →L[ℝ] H) ∘L T ∘L (a.symm : G →L[ℝ] E) ∈ 𝒟'
  sign_eq {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} : corner S ∈ 𝒟 → S.IsInvertible →
    σ' (carried a b S) = σ S

variable {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} {𝒟' : Set (G →L[ℝ] H)}
  {σ' : BorderFunction G H} {a : E ≃L[ℝ] G} {b : F ≃L[ℝ] H}

theorem CarriesSigns.corner_mem (h : CarriesSigns 𝒟 σ 𝒟' σ' a b) {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ 𝒟) :
    corner (carried a b S) ∈ 𝒟' :=
  corner_carried (a := a) (b := b) S ▸ h.mem hS

variable [CompleteSpace E] [CompleteSpace G] [CompleteSpace H]

omit [CompleteSpace E] in
/-- Signs which orient a class are locally constant. -/
private theorem eventually_eq_of_orients (h : Orients 𝒟' σ') (h𝒟 : IsOperatorClass 𝒟') {p q : ℕ}
    {S : G × (Fin p → ℝ) →L[ℝ] H × (Fin q → ℝ)} (hS : corner S ∈ 𝒟') (i : S.IsInvertible) :
    ∀ᶠ S' in 𝓝 S, corner S' ∈ 𝒟' → σ' S' = σ' S := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 i.eventually_nhds
  filter_upwards [Metric.ball_mem_nhds S hr] with S' hS' hc
  have h1 : sign S S = sign S S' := sign_eq_of_segment (fun R hR => by
      rw [segment_same] at hR
      exact hR ▸ i) (fun R hR => hb R ((convex_ball S r).segment_subset (Metric.mem_ball_self hr)
        hS' hR)) (h𝒟.sub_mem hS hS) (h𝒟.sub_mem hS hc)
  rw [h.eq_mul_sign hS hc i (hb _ hS'), ← h1, sign_self, mul_one]

omit [CompleteSpace G] [CompleteSpace H] in
/-- Near isomorphisms have near inverses. -/
private theorem exists_tendsto {p : (E ≃L[ℝ] G) → (F ≃L[ℝ] H) → Prop}
    (hab : ∀ δ > 0, ∃ (a' : E ≃L[ℝ] G) (b' : F ≃L[ℝ] H), p a' b' ∧
      ‖(a' : E →L[ℝ] G) - a‖ ≤ δ ∧ ‖(b' : F →L[ℝ] H) - b‖ ≤ δ) :
    ∃ (a' : ℕ → E ≃L[ℝ] G) (b' : ℕ → F ≃L[ℝ] H), (∀ n, p (a' n) (b' n)) ∧
      Tendsto (fun n => ((b' n : F →L[ℝ] H), ((a' n).symm : G →L[ℝ] E))) atTop
        (𝓝 (b, a.symm)) := by
  choose a' b' hp ha hb using fun n : ℕ => hab (1 / (n + 1)) Nat.one_div_pos_of_nat
  have h1 : Tendsto (fun n => (a' n : E →L[ℝ] G)) atTop (𝓝 a) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) ha tendsto_one_div_add_atTop_nhds_zero_nat)
  have h2 : Tendsto (fun n => (b' n : F →L[ℝ] H)) atTop (𝓝 b) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun _ => norm_nonneg _) hb tendsto_one_div_add_atTop_nhds_zero_nat)
  have h3 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) a).continuousAt.tendsto.comp h1
  simp only [Function.comp_def, ContinuousLinearMap.inverse_equiv] at h3
  exact ⟨a', b', hp, h2.prodMk_nhds h3⟩

omit [CompleteSpace G] [CompleteSpace H] in
/-- **Limits of isomorphisms** which carry an operator to a closed class do so, too. -/
theorem comp_comp_mem_of_limit (hc : IsClosed 𝒟') {T : E →L[ℝ] F}
    (hab : ∀ δ > 0, ∃ (a' : E ≃L[ℝ] G) (b' : F ≃L[ℝ] H),
      (b' : F →L[ℝ] H) ∘L T ∘L (a'.symm : G →L[ℝ] E) ∈ 𝒟' ∧
        ‖(a' : E →L[ℝ] G) - a‖ ≤ δ ∧ ‖(b' : F →L[ℝ] H) - b‖ ≤ δ) :
    (b : F →L[ℝ] H) ∘L T ∘L (a.symm : G →L[ℝ] E) ∈ 𝒟' := by
  obtain ⟨a', b', h1, h2⟩ := exists_tendsto hab
  have h3 : Continuous fun x : (F →L[ℝ] H) × (G →L[ℝ] E) => x.1 ∘L T ∘L x.2 :=
    continuous_fst.clm_comp (continuous_const.clm_comp continuous_snd)
  exact hc.mem_of_tendsto ((h3.tendsto _).comp h2) (.of_forall h1)

/-- **Limits of isomorphisms** which carry signs along do so, too. -/
theorem carriesSigns_of_limit (h : Orients 𝒟' σ') (h𝒟 : IsOperatorClass 𝒟') (hc : IsClosed 𝒟')
    (hab : ∀ δ > 0, ∃ (a' : E ≃L[ℝ] G) (b' : F ≃L[ℝ] H), CarriesSigns 𝒟 σ 𝒟' σ' a' b' ∧
      ‖(a' : E →L[ℝ] G) - a‖ ≤ δ ∧ ‖(b' : F →L[ℝ] H) - b‖ ≤ δ) :
    CarriesSigns 𝒟 σ 𝒟' σ' a b := by
  have h1 {T : E →L[ℝ] F} (hT : T ∈ 𝒟) : (b : F →L[ℝ] H) ∘L T ∘L (a.symm : G →L[ℝ] E) ∈ 𝒟' :=
    comp_comp_mem_of_limit hc fun δ hδ => by
      obtain ⟨a', b', h1, h2⟩ := hab δ hδ
      exact ⟨a', b', h1.mem hT, h2⟩
  obtain ⟨a', b', hσ, h2⟩ := exists_tendsto hab
  refine ⟨h1, fun {p q S} hS i => ?_⟩
  have h3 : Continuous fun x : (F →L[ℝ] H) × (G →L[ℝ] E) =>
      x.1.prodMap (.id ℝ (Fin q → ℝ)) ∘L S ∘L x.2.prodMap (.id ℝ (Fin p → ℝ)) :=
    (continuous_fst.prod_mapL ℝ continuous_const).clm_comp
      (continuous_const.clm_comp (continuous_snd.prod_mapL ℝ continuous_const))
  have h4 : ∀ᶠ n in atTop, corner (carried (a' n) (b' n) S) ∈ 𝒟' →
      σ' (carried (a' n) (b' n) S) = σ' (carried a b S) :=
    ((h3.tendsto _).comp h2).eventually (eventually_eq_of_orients h h𝒟
      (corner_carried (a := a) (b := b) S ▸ h1 hS) (isInvertible_carried i))
  obtain ⟨n, hn⟩ := h4.exists
  exact (hn ((hσ n).corner_mem hS)).symm.trans ((hσ n).sign_eq hS i)

end FurtherProofs.InstantonKnot
