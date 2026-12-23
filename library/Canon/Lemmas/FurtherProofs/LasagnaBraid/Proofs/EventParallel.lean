/-
The pair of crossings born or dying at a tangency of strands that run alike.
-/
import Canon.Lemmas.Diagram.EventBigon
import Canon.Lemmas.FurtherProofs.LasagnaBraid.ParallelPair

/-!
# Parallel pairs at a tangency

When the velocities of the two branches at a tangency of the projection have positive inner
product, the two crossings of the bigon are those of strands that run alike: the coordinate along
the common tangent increases on both branches, so both meet the crossings in one order.

## Main results

* `FurtherProofs.LasagnaBraid.isParallelPair_of_close`: a bigon near two monotone branches.
* `FurtherProofs.LasagnaBraid.exists_parallelBigon`: **parallel pairs at a tangency.**
-/

noncomputable section

open Set Filter Metric
open Diagram (PlaneDiagram vertProj SameParam freeze IsBumpAt IsTangencyTime)
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace FurtherProofs.LasagnaBraid

variable {n : ℕ}

/-- A bigon near two branches that move forwards along one direction has a parallel pair: `γ` is
the limit, the two sides agree where it is outside the small disc, near the centre it consists
of the two branches, and common points of the branches are near their middles, the first over. -/
theorem isParallelPair_of_close {X Y : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hY : Y.IsProjectionOf L)
    {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {x v : EuclideanSpace ℝ (Fin 2)}
    {R ρ ε η w σ τ : ℝ} {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : X.AddsBigon Y x R i j a b a' b' p q)
    (hclose : ∀ l θ, dist (Y l θ) (γ l θ) ≤ ε)
    (heq : ∀ l θ, γ l θ ∉ ball x ρ → X l θ = Y l θ)
    (hbox : ∀ l θ, γ l θ ∈ closedBall x (ρ + 2 * ε) →
      (i = l ∧ ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Icc (σ - w) (σ + w)) ∨
        j = l ∧ ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Icc (τ - w) (τ + w))
    (hnear : ∀ s ∈ Icc (σ - w) (σ + w), ∀ t ∈ Icc (τ - w) (τ + w), Y i s = Y j t →
      |s - σ| < η ∧ |t - τ| < η)
    (hup : ∀ s t, |s - σ| < η → |t - τ| < η → L j t 2 < L i s 2)
    (hini : ∀ s, |s - σ| < η → Y i s ∈ closedBall x R)
    (hinj : ∀ t, |t - τ| < η → Y j t ∈ closedBall x R)
    (hmi : StrictMonoOn (fun s => ⟪v, Y i s⟫) (Icc (σ - w) (σ + w)))
    (hmj : StrictMonoOn (fun t => ⟪v, Y j t⟫) (Icc (τ - w) (τ + w))) :
    IsParallelPair Y x R := by
  obtain ⟨-, -, -, hX, hY', -, -, hlt, o₁, o₂⟩ := id h
  have hper : ∀ l u (k : ℤ), Y l (u + k * (2 * Real.pi)) = Y l u := fun l u k =>
    (Y.periodic l).int_mul k u
  have hLper : ∀ l u (k : ℤ), L l (u + k * (2 * Real.pi)) = L l u := fun l u k =>
    (L.periodic l).int_mul k u
  -- each crossing of the bigon lifts to the two branches
  have key : ∀ z ∈ Y.arcMeet i a b j a' b', Y.IsOver i z.1 → ∃ A B : ℝ,
      A ∈ Icc (σ - w) (σ + w) ∧ B ∈ Icc (τ - w) (τ + w) ∧ Y i A = Y j B ∧
      Y i A = Y i z.1 ∧ ¬ SameParam i j A B ∧ Y.IsOver i A := by
    intro z hz ho
    have hns : ¬ SameParam i j z.1 z.2 := h.not_sameParam hz.1 hz.2.1
    have hsome : γ i z.1 ∈ ball x ρ ∨ γ j z.2 ∈ ball x ρ := by
      by_contra hnot
      obtain ⟨h₁, h₂⟩ := not_or.1 hnot
      have hmem : z ∈ X.arcMeet i a b j a' b' :=
        ⟨hz.1, hz.2.1, by rw [heq i z.1 h₁, heq j z.2 h₂, hz.2.2]⟩
      rw [hX] at hmem
      exact hmem
    have hboth : γ i z.1 ∈ closedBall x (ρ + 2 * ε) ∧ γ j z.2 ∈ closedBall x (ρ + 2 * ε) := by
      have hd : dist (γ i z.1) (γ j z.2) ≤ 2 * ε := by
        refine (dist_triangle _ (Y i z.1) _).trans ?_
        rw [dist_comm (γ i z.1)]
        refine (add_le_add (hclose i z.1) ?_).trans_eq (two_mul ε).symm
        rw [hz.2.2]
        exact hclose j z.2
      have hd0 : 0 ≤ ε := dist_nonneg.trans (hclose i z.1)
      rcases hsome with hm | hm <;> rw [mem_ball] at hm <;>
        constructor <;> rw [mem_closedBall]
      · linarith
      · linarith [dist_triangle (γ j z.2) (γ i z.1) x, dist_comm (γ j z.2) (γ i z.1)]
      · linarith [dist_triangle (γ i z.1) (γ j z.2) x]
      · linarith
    rcases hbox i z.1 hboth.1 with ⟨-, k, hk⟩ | ⟨hji, k, hk⟩ <;>
      rcases hbox j z.2 hboth.2 with ⟨hij, m, hm⟩ | ⟨-, m, hm⟩
    · -- one branch twice
      subst hij
      refine absurd ⟨rfl, m - k, ?_⟩ hns
      have := hmi.injOn hk hm (by simp only [hper, hz.2.2])
      push_cast
      linarith
    · refine ⟨z.1 + k * (2 * Real.pi), z.2 + m * (2 * Real.pi), hk, hm,
        by rw [hper, hper, hz.2.2], hper _ _ _, ?_, ?_⟩
      · rintro ⟨hij, l, hl⟩
        exact hns ⟨hij, l - k + m, by push_cast; linarith⟩
      · have hp : Function.Periodic (Y.IsOver i) (2 * Real.pi) := fun u =>
          propext (Y.isOver_periodic' i u)
        exact (hp.int_mul k z.1).mpr ho
    · -- the second branch over the first
      subst hji
      obtain ⟨n₁, n₂⟩ := hnear _ hm _ hk (by rw [hper, hper, hz.2.2])
      have h₁ := hup _ _ n₁ n₂
      rw [hLper, hLper] at h₁
      exact lt_asymm ((hY.2 _ _ _ _ hz.2.2 hns).1 ho) h₁ |>.elim
    · subst hji
      refine absurd ⟨rfl, m - k, ?_⟩ hns
      have := hmj.injOn hk hm (by simp only [hper, hz.2.2])
      push_cast
      linarith
  obtain ⟨A, B, hA, hB, hAB, hAp, hnsA, hoA⟩ := key p h.fst_mem_arcMeet o₁
  obtain ⟨A', B', hA', hB', hAB', hAq, hnsA', hoA'⟩ := key q h.snd_mem_arcMeet o₂
  have hne : Y i A ≠ Y i A' := fun he => by
    have hmem : (p.1, q.1) ∈ Y.arcSelfMeet i a b :=
      ⟨h.fst_mem_arcMeet.1, h.snd_mem_arcMeet.1, hlt, by rw [← hAp, ← hAq, he]⟩
    rw [hY'] at hmem
    exact hmem
  have main : ∀ {A B A' B' : ℝ}, A ∈ Icc (σ - w) (σ + w) → B ∈ Icc (τ - w) (τ + w) →
      A' ∈ Icc (σ - w) (σ + w) → B' ∈ Icc (τ - w) (τ + w) → Y i A = Y j B → Y i A' = Y j B' →
      ¬ SameParam i j A B → ¬ SameParam i j A' B' → Y.IsOver i A → Y.IsOver i A' →
      Y i A ≠ Y i A' → A < A' → IsParallelPair Y x R := by
    intro A B A' B' hA hB hA' hB' hAB hAB' hns hns' ho ho' hne hlt
    have hBB : B < B' := by
      refine (hmj.lt_iff_lt hB hB').1 ?_
      simp only [← hAB, ← hAB']
      exact hmi hA hA' hlt
    obtain ⟨n₁, n₂⟩ := hnear A hA B hB hAB
    obtain ⟨n₁', n₂'⟩ := hnear A' hA' B' hB' hAB'
    rw [abs_lt] at n₁ n₂ n₁' n₂'
    exact ⟨i, j, ![A, A'], ![B, B'], hlt, hBB,
      fun u ⟨(h₁ : A ≤ u), (h₂ : u ≤ A')⟩ => hini u (abs_lt.2 ⟨by linarith, by linarith⟩),
      fun u ⟨(h₁ : B ≤ u), (h₂ : u ≤ B')⟩ => hinj u (abs_lt.2 ⟨by linarith, by linarith⟩),
      Fin.forall_fin_two.2 ⟨⟨hAB, hns, ho⟩, hAB', hns', ho'⟩, hne⟩
  rcases lt_trichotomy A A' with hl | rfl | hl
  · exact main hA hB hA' hB' hAB hAB' hnsA hnsA' hoA hoA' hne hl
  · exact absurd rfl hne
  · exact main hA' hB' hA hB hAB' hAB hnsA' hnsA hoA' hoA hne.symm hl

/-- Near a parameter where a curve moves forwards along `v`, every curve with close velocity
moves strictly forwards along `v`. -/
theorem exists_strictMonoOn_inner {f : ℝ → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ 1 f)
    {v : EuclideanSpace ℝ (Fin 2)} {s₀ : ℝ} (hpos : 0 < ⟪v, deriv f s₀⟫) :
    ∃ d > 0, ∃ ε > 0, ∀ g : ℝ → EuclideanSpace ℝ (Fin 2), Differentiable ℝ g →
      (∀ t, dist (deriv g t) (deriv f t) < ε) → ∀ w ≤ d,
        StrictMonoOn (fun t => ⟪v, g t⟫) (Icc (s₀ - w) (s₀ + w)) := by
  obtain ⟨m, hm, hball⟩ := Metric.isOpen_iff.1
    (isOpen_lt continuous_const (innerSL ℝ v).continuous) (deriv f s₀) hpos
  obtain ⟨ν, hν, hν'⟩ := Metric.continuousAt_iff.1
    (hf.continuous_deriv le_rfl).continuousAt (m / 2) (half_pos hm)
  refine ⟨ν / 2, half_pos hν, m / 2, half_pos hm, fun g hg hgf w hw => ?_⟩
  have hd : ∀ t, HasDerivAt (fun t => ⟪v, g t⟫) ⟪v, deriv g t⟫ t := fun t =>
    (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t (hg t).hasDerivAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hd t).deriv]
  refine hball (mem_ball.2 ((dist_triangle _ (deriv f t) _).trans_lt ?_))
  have hts : dist t s₀ < ν := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  linarith [hgf t, hν' hts]

/-- **Parallel pairs at a tangency.**  If the velocities at a tangency have positive inner
product then, near it, every bigon between the diagram of an earlier time and the hybrid diagram
in a disc of twice the radius of the bump has a parallel pair. -/
theorem exists_parallelBigon
    (F : ℝ → Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hF : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 l p.2) {e : ℝ} {i j : Fin n} {σ τ : ℝ}
    (he : IsTangencyTime (fun u l θ => vertProj (F u l θ)) e i j σ τ)
    (hh : F e j τ 2 < F e i σ 2)
    (hpar : 0 < ⟪deriv (fun θ => vertProj (F e i θ)) σ, deriv (fun θ => vertProj (F e j θ)) τ⟫) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ (vertProj (F e i σ)) ρ →
      ∃ δ > 0, ∀ s t, |s - e| < δ → |t - e| < δ →
      ∀ (G : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D H : PlaneDiagram n),
        (∀ l θ, G l θ = F (s + (t - s) * χ (vertProj (F e l θ))) l θ) →
        D.IsProjectionOf (F s) → H.IsProjectionOf G →
        ∀ R a b a' b' p q, 2 * ρ ≤ R →
          (D.AddsBigon H (vertProj (F e i σ)) R i j a b a' b' p q →
            IsParallelPair H (vertProj (F e i σ)) R) ∧
          (H.AddsBigon D (vertProj (F e i σ)) R i j a b a' b' p q →
            IsParallelPair D (vertProj (F e i σ)) R) := by
  set γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun l θ => vertProj (F e l θ) with hγ
  have hcs : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => vertProj (F p.1 l p.2) := fun l =>
    Diagram.vertProjL.contDiff.comp (hF l)
  have hcu : ∀ l, ContDiff ℝ ∞ (γ l) := fun l =>
    (hcs l).comp (contDiff_const.prodMk contDiff_id)
  have hγper : ∀ l, Function.Periodic (γ l) (2 * Real.pi) := fun l θ =>
    congrArg vertProj ((F e).periodic l θ)
  have hxj : γ j τ = γ i σ := he.eq.symm
  obtain ⟨d, hd, μ, hμ, hmono⟩ := exists_strictMonoOn_inner ((hcu i).of_le (by norm_cast))
    (real_inner_self_pos.2 (he.deriv_ne_zero i σ))
  obtain ⟨d', hd', μ', hμ', hmono'⟩ :=
    exists_strictMonoOn_inner ((hcu j).of_le (by norm_cast)) hpar
  obtain ⟨w, hw, hww, -, -, -, -, hL0, -, -⟩ :=
    Reidemeister.Smooth.exists_local_tangency (c₁ := fun u a => vertProj (F u i a))
      (c₂ := fun u a => vertProj (F u j a)) (hcs i) (hcs j) he.eq (he.deriv_ne_zero i σ)
      (he.deriv_ne_zero j τ) he.planeDet_eq_zero he.injective_fderiv (min d d') (lt_min hd hd')
  obtain ⟨R₁, hR₁, hloc⟩ := Diagram.exists_pos_forall_mem_closedBall_near
    (fun l => (hcu l).continuous) hγper (γ i σ) (fun β : Bool => bif β then j else i)
    (fun β => bif β then τ else σ) (fun l θ hl => by
      rcases he.no_triple i j l σ τ θ he.eq (hxj.trans hl.symm) with h₁ | h₁ | h₁
      · exact absurd h₁ he.not_sameParam
      · exact ⟨true, h₁⟩
      · exact ⟨false, h₁⟩) hw
  refine ⟨R₁ / 2, half_pos hR₁, fun ρ hρ hρR χ hχ => ?_⟩
  -- near the two parameters: the small disc and the heights
  have hnhds : ∀ᶠ z in 𝓝 ((e, σ, τ) : ℝ × ℝ × ℝ), dist (γ i z.2.1) (γ i σ) < ρ / 2 ∧
      dist (γ j z.2.2) (γ i σ) < ρ / 2 ∧ F z.1 j z.2.2 2 < F z.1 i z.2.1 2 := by
    have hz : ∀ l (g : ℝ × ℝ × ℝ → ℝ), Continuous g →
        Continuous fun z : ℝ × ℝ × ℝ => F z.1 l (g z) 2 := fun l g hg =>
      (EuclideanSpace.proj (2 : Fin 3)).continuous.comp
        ((hF l).continuous.comp (continuous_fst.prodMk hg))
    refine IsOpen.mem_nhds ?_ (⟨?_, ?_, hh⟩ : (e, σ, τ) ∈
      {z : ℝ × ℝ × ℝ | dist (γ i z.2.1) (γ i σ) < ρ / 2 ∧
        dist (γ j z.2.2) (γ i σ) < ρ / 2 ∧ F z.1 j z.2.2 2 < F z.1 i z.2.1 2})
    · exact (isOpen_lt (((hcu i).continuous.comp (by fun_prop)).dist continuous_const)
        continuous_const).inter ((isOpen_lt (((hcu j).continuous.comp (by fun_prop)).dist
          continuous_const) continuous_const).inter
            (isOpen_lt (hz j _ (by fun_prop)) (hz i _ (by fun_prop))))
    · simpa using half_pos hρ
    · simpa [hxj] using half_pos hρ
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hnhds
  have hball : ∀ {u a b : ℝ}, |u - e| < η → |a - σ| < η → |b - τ| < η →
      dist (γ i a) (γ i σ) < ρ / 2 ∧ dist (γ j b) (γ i σ) < ρ / 2 ∧
        F u j b 2 < F u i a 2 := fun {u a b} hu ha hb =>
    hη' (y := (u, a, b)) (by
      simp only [Prod.dist_eq, Real.dist_eq]
      exact max_lt hu (max_lt ha hb))
  obtain ⟨εC, hεC, hC⟩ := Diagram.exists_pos_forall_near_of_close (γ₁ := γ i) (γ₂ := γ j)
    (isCompact_Icc (a := σ - w) (b := σ + w)) (isCompact_Icc (a := τ - w) (b := τ + w))
    (hcu i).continuous.continuousOn (hcu j).continuous.continuousOn hL0 hη
  set ε := min (min μ μ') (min εC (ρ / 2)) with hεdef
  have hε : 0 < ε := lt_min (lt_min hμ hμ') (lt_min hεC (half_pos hρ))
  have hεμ : ε ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  have hεμ' : ε ≤ μ' := (min_le_left _ _).trans (min_le_right _ _)
  have hεC' : ε ≤ εC := (min_le_right _ _).trans (min_le_left _ _)
  have hερ : ε ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, hfr⟩ := Metric.eventually_nhds_iff.1
    (Diagram.eventually_freeze_close (F := fun u l => F u l) hF
      (fun u l => (F u).periodic l) hχ.contDiff e 0 hε)
  refine ⟨min δ₁ η, lt_min hδ₁ hη,
    fun s t hs ht G D H hG hD hH R a b a' b' p q hR => ?_⟩
  have hsη := hs.trans_le (min_le_right _ _)
  have htη := ht.trans_le (min_le_right _ _)
  have key : ∀ {t' : ℝ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (E : PlaneDiagram n),
      |t' - e| < min δ₁ η → E.IsProjectionOf L →
      (∀ l θ, L l θ = F (s + (t' - s) * χ (γ l θ)) l θ) →
      ∀ X : PlaneDiagram n, (∀ l θ, γ l θ ∉ ball (γ i σ) ρ → X l θ = E l θ) →
        X.AddsBigon E (γ i σ) R i j a b a' b' p q → IsParallelPair E (γ i σ) R := by
    intro t' L E ht' hE hL X hXE h
    have hEf : ∀ l, E l = fun y => vertProj (freeze (fun u l => F u l) e χ l ((s, t', 0), y)) :=
      fun l => funext fun y => by rw [hE.1, hL, Diagram.freeze_zero]
    have hcl : ∀ l θ, dist (E l θ) (γ l θ) < ε ∧
        dist (deriv (E l) θ) (deriv (γ l) θ) < ε := by
      intro l θ
      rw [hEf l]
      refine hfr ?_ l θ
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self]
      exact max_lt (hs.trans_le (min_le_left _ _))
        (max_lt (ht'.trans_le (min_le_left _ _)) hδ₁)
    have hin : ∀ l θ, dist (γ l θ) (γ i σ) < ρ / 2 → E l θ ∈ closedBall (γ i σ) R := fun l θ h =>
      mem_closedBall.2 (by linarith [dist_triangle (E l θ) (γ l θ) (γ i σ), (hcl l θ).1])
    refine isParallelPair_of_close (η := η) (w := w) (σ := σ) (τ := τ) hE h
      (fun l θ => (hcl l θ).1.le) hXE (fun l θ hl => ?_)
      (hC (E i) (E j) (fun a _ => (hcl i a).1.le.trans hεC')
        (fun b _ => (hcl j b).1.le.trans hεC'))
      (fun u u' hu hu' => ?_)
      (fun u hu => hin _ _ (hball hsη hu (show |τ - τ| < η by simpa using hη)).1)
      (fun u hu => hin _ _ (hball hsη (show |σ - σ| < η by simpa using hη) hu).2.1)
      (hmono _ ((E.contDiff i).differentiable (by simp))
        (fun t => (hcl i t).2.trans_le hεμ) w (hww.trans (min_le_left _ _)))
      (hmono' _ ((E.contDiff j).differentiable (by simp))
        (fun t => (hcl j t).2.trans_le hεμ') w (hww.trans (min_le_right _ _)))
    · obtain ⟨β, hβ, k, hk⟩ := hloc l θ (mem_closedBall.2
        ((mem_closedBall.1 hl).trans (by linarith)))
      rw [abs_lt] at hk
      cases β <;> simp only [cond_false, cond_true] at hk hβ
      · exact .inl ⟨hβ, k, by constructor <;> linarith [hk.1, hk.2]⟩
      · exact .inr ⟨hβ, k, by constructor <;> linarith [hk.1, hk.2]⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hball (ht'.trans_le (min_le_right _ _)) hu hu'
      have e₁ : χ (γ i u) = 1 := hχ.eq_one _ (mem_closedBall.2 h₁.le)
      have e₂ : χ (γ j u') = 1 := hχ.eq_one _ (mem_closedBall.2 h₂.le)
      rw [hL, hL, e₁, e₂, mul_one, add_sub_cancel]
      exact h₃
  have hHD : ∀ l θ, γ l θ ∉ ball (γ i σ) ρ → H l θ = D l θ := fun l θ h => by
    rw [hH.1, hG, hD.1, hχ.eq_zero _ h, mul_zero, add_zero]
  exact ⟨key G H ht hH hG D (fun l θ h => (hHD l θ h).symm),
    key (F s) D hs hD (fun l θ => by simp) H hHD⟩

end FurtherProofs.LasagnaBraid

end
