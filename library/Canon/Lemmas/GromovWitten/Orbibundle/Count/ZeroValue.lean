/-
The value of a Thom cocycle at a non-degenerate zero.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ThomCocycle
import Canon.Lemmas.GromovWitten.Orbibundle.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.SmallSimplex

/-!
# The value at a zero

At a non-degenerate zero of a map of orbibundles whose target has rank the dimension of the total
space of the source, the pull-back of a Thom cocycle has the value one on small positive simplices
round the zero.

## Main results

* `GromovWitten.Orbibundle.exists_chain_value_eq_one`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} {w' : Fin (v + D) → ℕ} {E : Orbibundle chart w} {F : Orbibundle chart w'}

/-- The coordinates of the point and of the vector. -/
def pointCoord (v D : ℕ) : (Fin (v + D) → ℂ) ≃L[ℂ] (Fin D → ℂ) × (Fin v → ℂ) :=
  (splitCoord v D).trans (ContinuousLinearEquiv.prodComm ℂ _ _)

/-- The chart of the total space in the coordinates of the point and of the vector. -/
theorem total_toFun (b : B) (x : Fin (v + D) → ℂ) :
    (E.chartAt b).total.toFun x = (E.chartAt b).toFun (pointCoord v D x) :=
  rfl

/-- **The value at a zero**, near one vector which represents it. -/
theorem exists_chain_value_eq_one_aux {τ : singularCochain F.Total ℂ (2 * (v + D))}
    (hτ : F.IsThomCocycle τ) {Ψ : C(E.Total, F.Total)} {x : E.Total}
    (hx : E.IsRegularZero F Ψ x) :
    ∃ q : (E.chartAt (E.proj x)).total.source, (E.chartAt (E.proj x)).total.map q = x ∧
      ∀ O : Set (E.chartAt (E.proj x)).total.source, IsOpen O → q ∈ O →
        ∃ g ∈ singularChainsIn (E.chartAt (E.proj x)).total.source O (2 * (v + D)),
          (E.chartAt (E.proj x)).total.orientation g q ∧
            Finsupp.linearCombination ℤ τ (singularChainPush _ Ψ
              (singularChainPush _ (E.chartAt (E.proj x)).total.map g)) = 1 := by
  obtain ⟨y, N, L, hxy, hN, hyN, hNs, hL, ⟨r, hr, H, M, hHc, hHe, hHz⟩, heq⟩ := hx
  set b := E.proj x
  set e := E.chartAt b
  set e' := F.chartAt b
  set A := pointCoord v D
  have hq₀ : A.symm (0, y) ∈ e.total.source := by
    change splitCoord v D (A.symm (0, y)) ∈ univ ×ˢ e.source
    have : (A (A.symm (0, y))).1 ∈ e.source := by
      rw [A.apply_symm_apply]
      exact e.zero_mem
    exact ⟨mem_univ _, this⟩
  refine ⟨⟨A.symm (0, y), hq₀⟩, ?_, fun O hO hqO => ?_⟩
  · change e.toFun (A (A.symm (0, y))) = x
    rw [A.apply_symm_apply, hxy]
  obtain ⟨O₁, hO₁, rfl⟩ := hO
  obtain ⟨p, hp⟩ := exists_isPositiveSimplexAtZero (v + D)
  -- the size of the simplex
  have hev : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ z ∈ Metric.closedBall (0 : Fin (v + D) → ℂ) 1,
      A.symm (0, y) + ρ • z ∈ e.total.source ∩ O₁ ∩ A ⁻¹' (N ∩ Metric.closedBall (0, y) r) ∧
        M (A (ρ • z)) ∈ Metric.ball (0 : Fin (v + D) → ℂ) 1 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z _ => ?_
    have h1 : Continuous fun ρz : ℝ × (Fin (v + D) → ℂ) => A.symm (0, y) + ρz.1 • ρz.2 := by
      fun_prop
    have h2 : Continuous fun ρz : ℝ × (Fin (v + D) → ℂ) => M (A (ρz.1 • ρz.2)) := by
      fun_prop
    refine ((h1.tendsto (0, z)).eventually ?_).and ((h2.tendsto (0, z)).eventually ?_)
    · rw [zero_smul, add_zero]
      refine Filter.inter_mem (Filter.inter_mem (e.total.isOpen_source.mem_nhds hq₀)
        (hO₁.mem_nhds hqO)) (A.continuous.continuousAt.preimage_mem_nhds ?_)
      rw [A.apply_symm_apply]
      exact Filter.inter_mem (hN.mem_nhds hyN) (Metric.closedBall_mem_nhds _ hr)
    · rw [zero_smul, map_zero, map_zero]
      exact Metric.ball_mem_nhds _ one_pos
  obtain ⟨ρ, hρ, hρ0⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
    self_mem_nhdsWithin).exists
  have hρ0 : 0 < ρ := hρ0
  obtain ⟨σ, hσ, hor⟩ := e.total.exists_smallSimplex ⟨A.symm (0, y), hq₀⟩ hρ0 hp
    fun z hz => (hρ z (Metric.ball_subset_closedBall hz)).1.1.1
  have hball : ∀ t, SingularSimplex.affine p t ∈ Metric.ball (0 : Fin (v + D) → ℂ) 1 := fun t =>
    (convex_ball (0 : Fin (v + D) → ℂ) 1).sum_mem (fun i _ => t.2.1 i) t.2.2 fun i _ => hp.1 i
  have hmem : ∀ t, (σ t : Fin (v + D) → ℂ) ∈
      e.total.source ∩ O₁ ∩ A ⁻¹' (N ∩ Metric.closedBall (0, y) r) := fun t => by
    rw [hσ]
    exact (hρ _ (Metric.ball_subset_closedBall (hball t))).1
  refine ⟨_, single_mem_singularChainsIn_of_forall_mem _ (fun t => (hmem t).1.2) _, hor, ?_⟩
  -- deform the map into a linear one and the point of the base into the centre
  have hAσ : ∀ t, A (σ t) - (0, y) = A (ρ • SingularSimplex.affine p t) := fun t => by
    rw [hσ, map_add, A.apply_symm_apply, add_sub_cancel_left]
  have hsrc : ∀ (t : stdSimplex ℝ (Fin (2 * (v + D) + 1))) (s : unitInterval),
      (1 - (s : ℝ)) • (A (σ t)).1 ∈ e'.source := fun t s => by
    have h := e'.convex_source (hNs (hmem t).2.1).1.2 e'.zero_mem (sub_nonneg.2 s.2.2) s.2.1
      (by ring)
    rwa [smul_zero, add_zero] at h
  let G : C(stdSimplex ℝ (Fin (2 * (v + D) + 1)) × unitInterval, F.Total) :=
    ⟨fun q => e'.toFun ((1 - (q.2 : ℝ)) • (A (σ q.1)).1, H (q.2, A (σ q.1))),
      e'.continuousOn.comp_continuous ((by fun_prop : Continuous _).prodMk
        (hHc.comp_continuous (by fun_prop) fun q => ⟨q.2.2, (hmem q.1).2.2⟩))
        fun q => ⟨hsrc q.1 q.2, mem_univ _⟩⟩
  have hG : ∀ t : stdSimplex ℝ (Fin (2 * (v + D) + 1)), (∃ i, t i = 0) → ∀ s,
      G (t, s) ∈ (range F.zero)ᶜ := fun t ht s h => by
    have h1 := hHz s s.2 _ (hmem t).2.2 ((F.toFun_mem_range_zero (hsrc t s)).1 h)
    have h2 := hAσ t
    rw [h1, sub_self, eq_comm, A.map_eq_zero_iff] at h2
    exact affine_ne_zero hp ht ((smul_eq_zero.1 h2).resolve_left hρ0.ne')
  have h := (Manifold.homologousRel_single_ofMap_of_homotopy _ G hG
    (σ₀ := Ψ.comp (e.total.map.comp σ)) (σ₁ := ⟨fun t => G (t, 1), by fun_prop⟩) (fun t => by
      refine (heq _ (hmem t).2.1).trans ?_
      change _ = e'.toFun ((1 - (0 : ℝ)) • (A (σ t)).1, H (0, A (σ t)))
      rw [(hHe _ (hmem t).2.2).1, sub_zero, one_smul]) fun t => rfl).linearCombination_eq (R := ℂ)
    (hτ.isRelCocycleOn.1.mono fun x hx => ⟨mem_univ x, hx⟩)
    (funext fun s => hτ.isRelCocycleOn.2 s fun _ => mem_univ _)
  rw [singularChainPush_single, singularChainPush_single]
  refine h.trans ?_
  rw [Finsupp.linearCombination_single, one_smul]
  let S : (Fin (v + D) → ℂ) ≃L[ℂ] (Fin (v + D) → ℂ) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (ρ : ℂ) (Complex.ofReal_ne_zero.2 hρ0.ne'))).trans
      (A.trans M)
  have hS : ∀ z, S z = M (A (ρ • z)) := fun z =>
    congrArg (fun q => M (A q)) (Complex.coe_smul ρ z)
  refine hτ.apply_eq_one b _ (isPositiveSimplexAtZero_comp hp S fun j => ?_) _ fun t => ?_
  · rw [hS]
    exact (hρ _ (Metric.ball_subset_closedBall (hp.1 j))).2
  · rw [SingularSimplex.toMap_ofMap]
    change e'.toFun ((1 - (1 : ℝ)) • (A (σ t)).1, H (1, A (σ t))) = _
    rw [(hHe _ (hmem t).2.2).2, hAσ, sub_self, zero_smul, ← hS, affine_eq_sum_complex,
      affine_eq_sum_complex, map_sum]
    simp only [map_smul]
    rfl

/-- **The value at a zero**, near every vector which represents it. -/
theorem exists_chain_value_eq_one {τ : singularCochain F.Total ℂ (2 * (v + D))}
    (hτ : F.IsThomCocycle τ) {Ψ : C(E.Total, F.Total)} {x : E.Total}
    (hx : E.IsRegularZero F Ψ x) {b : B} (hb : E.proj x = b) {q : (E.chartAt b).total.source}
    (hq : (E.chartAt b).total.map q = x) {O : Set (E.chartAt b).total.source} (hO : IsOpen O)
    (hqO : q ∈ O) :
    ∃ g ∈ singularChainsIn (E.chartAt b).total.source O (2 * (v + D)),
      (E.chartAt b).total.orientation g q ∧ Finsupp.linearCombination ℤ τ (singularChainPush _ Ψ
        (singularChainPush _ (E.chartAt b).total.map g)) = 1 := by
  subst hb
  let c := (E.chartAt (E.proj x)).total
  obtain ⟨q₀, hq₀, h⟩ := exists_chain_value_eq_one_aux hτ hx
  obtain ⟨γ, rfl⟩ := (c.map_eq_iff q₀ q).1 (hq₀.trans hq.symm)
  obtain ⟨g, hg, hor, h1⟩ := h (translateMap c.G γ ⁻¹' O) (hO.preimage (map_continuous _)) hqO
  refine ⟨singularChainPush _ (translateMap c.G γ) g,
    singularChainPush_mem_singularChainsIn _ _ (fun _ h => h) hg,
    c.mapsOrientation_translate γ g q₀ hor, ?_⟩
  rw [← singularChainPush_comp _ _ (translateMap c.G γ), show c.map.comp (translateMap c.G γ) =
    c.map from ContinuousMap.ext fun v => c.map_smul γ v, h1]

end GromovWitten.Orbibundle
