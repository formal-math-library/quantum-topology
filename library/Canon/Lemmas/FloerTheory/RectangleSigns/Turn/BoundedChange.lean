/-
The bounded change from the turned chart family to one along the turned rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.ChangeBounds
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Change
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegular

/-!
# The change along a rectangle and the turned one

A chart family along a rectangle read in an extension of the turn is a chart family, and along two
sections with the same values the change from it to a family along the turned rectangle is
bounded, with bounded inverse.

## Main results

* `FloerTheory.RectangleSigns.isBoundedChange_endShift`: the bounded change for a shift of the ends.
* `FloerTheory.RectangleSigns.isBoundedChange_turnStrip`: the bounded change for the turn.
-/

open Set Filter Metric ContinuousLinearMap HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}
  {O : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ × ℝ}

/-- The derivative along the fibre of the change read along a map of the base is that of the change
between two points. -/
theorem fibreField_changeAlong (hf : GLUA.IsChartFamily Φ Ψ V W)
    (hf' : GLUA.IsChartFamily Φ' Ψ' V' W') (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hq : q ∈ GLUA.transitionDomain (fun q => Φ (g q.1, q.2))
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W') :
    ((q.1, g q.1), q.2) ∈ turnDomain Φ V W' ∧
      Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q =
        turnField Φ Ψ' ((q.1, g q.1), q.2) := by
  have hm : ((q.1, g q.1), q.2) ∈ turnDomain Φ V W' := ⟨hq.1.2, hq.2⟩
  obtain ⟨hD, hτ, -⟩ := contDiffOn_pairChange hf hf'
  have hgd : HasFDerivAt g (fderiv ℝ g q.1) q.1 :=
    ((hg.contDiffAt (hO.mem_nhds hq.1.1)).differentiableAt (by simp)).hasFDerivAt
  have hι : HasFDerivAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, g q.1), q.2))
      (((fst ℝ (ℝ × ℝ) (Fin d → ℂ)).prod
        ((fderiv ℝ g q.1).comp (fst ℝ (ℝ × ℝ) (Fin d → ℂ)))).prod
          (snd ℝ (ℝ × ℝ) (Fin d → ℂ))) q :=
    (hasFDerivAt_fst.prodMk (hgd.comp q hasFDerivAt_fst)).prodMk hasFDerivAt_snd
  have hd : HasFDerivAt (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') _ q :=
    ((hτ.contDiffAt (hD.mem_nhds hm)).differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun q : (ℝ × ℝ) × (Fin d → ℂ) => ((q.1, g q.1), q.2))
      (g := turnTransition Φ Ψ') q hι
  refine ⟨hm, ContinuousLinearMap.ext fun w => ?_⟩
  simp [Punctured.fibreField, turnField, hd.fderiv, Prod.mk_zero_zero]

variable {k k₁ : ℝ} {Ta Tb Tc Te Ta' Tb' Tc' Te' : Set X} {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : X}
  {ρ ρ' R R' : ℝ} {T : ℝ × ℝ → ℝ × ℝ} {m : Fin 4}

/-- **The change along two rectangles with shifted ends is bounded**, with bounded inverse, when
at every edge point one set cuts out the real vectors in both families. -/
theorem isBoundedChange_endShift {hk : 1 / 5 ≤ k} {hk₁ : 1 / 5 ≤ k₁} (hT : IsEndShift k k₁ T m)
    (h : IsRectangleChart Ta Tb Tc Te k₁ x₁ x₂ x₃ x₄ Φ Ψ V W ρ R)
    (h' : IsRectangleChart Ta' Tb' Tc' Te' k y₁ y₂ y₃ y₄ Φ' Ψ' V' W' ρ' R')
    (hv : ∀ e, ![x₁, x₂, x₃, x₄] (e + m) = ![y₁, y₂, y₃, y₄] e) (hO : IsOpen O)
    (hsub : Punctured.puncturedStrip ({0, k} : Finset ℝ) ⊆ O) (hg : ContDiffOn ℝ ∞ g O)
    (hgc : EqOn g T (Punctured.puncturedStrip ({0, k} : Finset ℝ)))
    (hedge : ∀ q ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ), q.1 = 0 ∨ q.1 = 1 → ∃ Y : Set X,
      (∀ v ∈ ball (0 : Fin d → ℂ) ρ, Φ (T q, v) ∈ Y ↔ v ∈ realVectors d) ∧
        ∀ v ∈ ball (0 : Fin d → ℂ) ρ', Φ' (q, v) ∈ Y ↔ v ∈ realVectors d)
    {ξ : RectangleW d hk₁} {η ξ' : RectangleW d hk}
    (hrep : ∀ q ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      Punctured.rep η q = Punctured.rep ξ (T q))
    (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r) (hξ' : ∃ r < ρ', ∀ q, ‖Punctured.rep ξ' q‖ ≤ r)
    (heq : ∀ q ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      Φ' (q, Punctured.rep ξ' q) = Φ (T q, Punctured.rep ξ (T q))) :
    Punctured.IsBoundedChange (fun q => Φ (g q.1, q.2)) Ψ'
        (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W' η ξ' ∧
      (∀ q ∈ GLUA.transitionDomain (fun q => Φ (g q.1, q.2))
          (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W',
        (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).IsInvertible) ∧
      ∃ B : ℝ, ∀ x ∈ interior strip,
        let F := fun q =>
          (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).inverse
        let q := (x, Punctured.rep η x)
        ‖F q‖ ≤ B ∧ ‖(fderiv ℝ F q).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
          Punctured.scale ({0, k} : Finset ℝ) x *
            ‖(fderiv ℝ F q).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
  have hf := h.isChartFamily
  have hf' := h'.isChartFamily
  have hft := hf.comp_base hO hg
  set Φt := fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2) with hΦt
  set Vt := Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V
  set τ := GLUA.transition Φt Ψ'
  obtain ⟨r, hr, hle⟩ := hξ
  obtain ⟨r', hr', hle'⟩ := hξ'
  obtain ⟨hD, -, hTF⟩ := contDiffOn_pairChange hf hf'
  have hdom := fun q hq => fibreField_changeAlong hf hf' hO hg (q := q) hq
  have hsrc : ∀ q ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      (T q, Punctured.rep η q) ∈ V := fun q hq => by
    rw [hrep q hq]
    exact h.subset_source ⟨rectangleStrip_eq k₁ ▸ hT.mapsTo hq,
      mem_ball_zero_iff.2 ((hle _).trans_lt hr)⟩
  have hgraph : ∀ q ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      (q, Punctured.rep η q) ∈ GLUA.transitionDomain Φt Vt W' ∧
        τ (q, Punctured.rep η q) = Punctured.rep ξ' q := fun q hq =>
    GLUA.transition_eq_of_eq (Φ := Φt) (V := Vt) hf' (q := (q, Punctured.rep η q))
      ⟨hsub hq, show (g q, _) ∈ V from (hgc hq).symm ▸ hsrc q hq⟩
      (h'.subset_source ⟨rectangleStrip_eq k ▸ hq, mem_ball_zero_iff.2 ((hle' q).trans_lt hr')⟩)
      (by rw [hrep q hq, heq q hq, hΦt]; dsimp only; rw [hgc hq])
  have hend : ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      (T ≤ |q.2| ∨ ∃ c ∈ ({0, k} : Finset ℝ), (holoMap (cornerMap c) q).2 ≤ -T) →
        ‖Punctured.rep η q‖ ≤ ε := fun ε hε => by
    obtain ⟨T, hT⟩ := Punctured.exists_norm_rep_le_of_end (p := 4) (by norm_num) (by norm_num) η hε
    refine ⟨T, fun q hq hh => hT q hq (hh.imp id fun ⟨c, hc, hd⟩ => ⟨c, hc, ?_⟩)⟩
    rw [← Punctured.exp_height_cornerMap (hq.2 c hc), Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  -- the bounds along the section are those of the fields between two points
  have hbound : ∀ φ : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ ∞ (fun q => φ (turnField Φ Ψ' q)) (turnDomain Φ V W') →
      ∃ B : ℝ, ∀ x ∈ interior strip,
        let F := fun q => φ (Punctured.fibreField τ q)
        let q := (x, Punctured.rep η x)
        ‖F q‖ ≤ B ∧ ‖(fderiv ℝ F q).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
          Punctured.scale ({0, k} : Finset ℝ) x *
            ‖(fderiv ℝ F q).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
    intro φ hφ
    obtain ⟨B, hB⟩ := exists_bound_shiftChange hT h h' hv hO hsub hg hgc hφ
      (ξ := Punctured.rep η) (Punctured.continuousOn_rep η)
      (fun q hq => (hdom _ (hgraph q hq).1).1) hend
    refine ⟨B, fun x hx => ?_⟩
    have hev : (fun q => φ (Punctured.fibreField τ q)) =ᶠ[𝓝 (x, Punctured.rep η x)]
        fun q => φ (turnField Φ Ψ' ((q.1, g q.1), q.2)) := by
      filter_upwards [(GLUA.isOpen_transitionDomain hft hf').mem_nhds
        (hgraph x (Punctured.interior_strip_subset hx)).1] with q hq
      rw [(hdom q hq).2]
    obtain ⟨b₀, b₁, b₂⟩ := hB x hx
    simp only
    rw [hev.fderiv_eq]
    exact ⟨(congrArg norm hev.eq_of_nhds).trans_le b₀, b₁, b₂⟩
  refine ⟨⟨fun q hq => (hgraph q hq).1, fun q hq => (hgraph q hq).2, hbound id hTF, ?_⟩,
    fun q hq => (hdom q hq).2 ▸ isInvertible_pairChange hf hf' (hdom q hq).1,
    hbound ContinuousLinearMap.inverse fun q hq =>
      ((isInvertible_pairChange hf hf' hq).contDiffAt_map_inverse.comp q
        (hTF.contDiffAt (hD.mem_nhds hq))).contDiffWithinAt⟩
  -- the edges
  intro q hq he w hw
  have hv : Punctured.rep η q ∈ ball (0 : Fin d → ℂ) ρ := by
    rw [hrep _ hq]
    exact mem_ball_zero_iff.2 ((hle _).trans_lt hr)
  have hv' : τ (q, Punctured.rep η q) ∈ ball (0 : Fin d → ℂ) ρ' := by
    rw [(hgraph _ hq).2]
    exact mem_ball_zero_iff.2 ((hle' _).trans_lt hr')
  obtain ⟨Y, hY, hY'⟩ := hedge q hq he
  exact GLUA.fderiv_transition_mem_realVectors hft hf'
    (fun v hv => by rw [hΦt]; dsimp only; rw [hgc hq]; exact hY v hv) hY' hv
    (Punctured.rep_mem_edge η he) (hgraph _ hq).1 hv' hw

/-- **The change along a rectangle and the turned one is bounded**, with bounded inverse. -/
theorem isBoundedChange_turnStrip (hk : 1 / 5 ≤ k) (hk' : 1 / 5 ≤ dualHeight k)
    (h : IsRectangleChart Ta Tb Tc Te (dualHeight k) x₁ x₂ x₃ x₄ Φ Ψ V W ρ R)
    (h' : IsRectangleChart Tb Tc Te Ta k x₂ x₃ x₄ x₁ Φ' Ψ' V' W' ρ' R') (hO : IsOpen O)
    (hsub : Punctured.puncturedStrip ({0, k} : Finset ℝ) ⊆ O) (hg : ContDiffOn ℝ ∞ g O)
    (hgc : EqOn g (holoMap (turnStrip k)) (Punctured.puncturedStrip ({0, k} : Finset ℝ)))
    {ξ : RectangleW d hk'} {ξ' : RectangleW d hk} (hξ : ∃ r < ρ, ∀ q, ‖Punctured.rep ξ q‖ ≤ r)
    (hξ' : ∃ r < ρ', ∀ q, ‖Punctured.rep ξ' q‖ ≤ r)
    (heq : ∀ q ∈ Punctured.puncturedStrip ({0, k} : Finset ℝ),
      Φ' (q, Punctured.rep ξ' q) =
        Φ (holoMap (turnStrip k) q, Punctured.rep ξ (holoMap (turnStrip k) q))) :
    Punctured.IsBoundedChange (fun q => Φ (g q.1, q.2)) Ψ'
        (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W'
        (turnSections hk hk' ξ) ξ' ∧
      (∀ q ∈ GLUA.transitionDomain (fun q => Φ (g q.1, q.2))
          (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W',
        (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).IsInvertible) ∧
      ∃ B : ℝ, ∀ x ∈ interior strip,
        let F := fun q =>
          (Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') q).inverse
        let q := (x, Punctured.rep (turnSections hk hk' ξ) x)
        ‖F q‖ ≤ B ∧ ‖(fderiv ℝ F q).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B ∧
          Punctured.scale ({0, k} : Finset ℝ) x *
            ‖(fderiv ℝ F q).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ B := by
  refine isBoundedChange_endShift (isEndShift_turnStrip (pos_of_fifth_le hk)) h h'
    (fun e => by fin_cases e <;> rfl) hO hsub hg hgc ?_ (fun q hq => rep_turnSections ξ hq) hξ hξ'
    heq
  rintro ⟨s, t⟩ hq he
  obtain ⟨hright, hleft⟩ := turnStrip_edges (pos_of_fifth_le hk) (t := t)
  rcases he with hs | hs <;> obtain rfl : s = _ := hs
  · obtain ⟨hlo, hmid, hhi⟩ := hleft hq
    obtain ⟨h0, h1⟩ := (mem_rectangleStrip.1 (rectangleStrip_eq k ▸ hq)).2 rfl
    rcases h0.lt_or_gt with ht | ht
    · obtain ⟨e, e₁, e₂⟩ := hlo ht
      refine ⟨Tc, ?_, h'.edge_lower t ht⟩
      rw [← Prod.mk.eta (p := holoMap (turnStrip k) (0, t)), e]
      exact h.edge_middle _ e₁ e₂
    rcases h1.lt_or_gt with ht' | ht'
    · obtain ⟨e, e₁⟩ := hmid ht ht'
      refine ⟨Te, ?_, h'.edge_middle t ht ht'⟩
      rw [← Prod.mk.eta (p := holoMap (turnStrip k) (0, t)), e]
      exact h.edge_upper _ e₁
    · refine ⟨Ta, ?_, h'.edge_upper t ht'⟩
      rw [← Prod.mk.eta (p := holoMap (turnStrip k) (0, t)), hhi ht']
      exact h.edge_one _
  · refine ⟨Tb, ?_, h'.edge_one t⟩
    rw [← Prod.mk.eta (p := holoMap (turnStrip k) (1, t)), hright.1]
    exact h.edge_lower _ hright.2

end FloerTheory.RectangleSigns

end
