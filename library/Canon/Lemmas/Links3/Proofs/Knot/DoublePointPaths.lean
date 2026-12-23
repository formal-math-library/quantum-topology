import Canon.Lemmas.Diagram.CuspFree
import Canon.Lemmas.Knot.NearPath

/-!
# Double points of a moving link

A moving link that depends continuously on the time, together with its velocity, and that has a
diagram at every time is seen in the plane as a moving picture.  A point of the plane that moves
continuously among the double points is covered by two points of the link, whose parameters can be
followed continuously.

## Main result

* `Published3.Links.DoublePointPaths.exists_paths`
-/

noncomputable section

open Diagram Filter Knot Real Set
open scoped InnerProductSpace Manifold Topology

namespace Published3.Links.DoublePointPaths

variable {n : ℕ}

section OneLink

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : PlaneDiagram n}

/-- Two points of space with the same projection and the same height are equal. -/
theorem eq_of_vertProj_eq {x y : EuclideanSpace ℝ (Fin 3)} (h : vertProj x = vertProj y)
    (h2 : x 2 = y 2) : x = y := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  ext k
  fin_cases k
  exacts [by simpa [vertProj] using h0, by simpa [vertProj] using h1, h2]

/-- The upper one of two points of a link over one point of the plane, and the lower one, are
determined by that point. -/
theorem sameParam_of_lt (hD : D.IsProjectionOf L) {a b a' b' : Fin n × ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (ha : vertProj (L a.1 a.2) = p) (hb : vertProj (L b.1 b.2) = p)
    (hlt : L b.1 b.2 2 < L a.1 a.2 2) (ha' : vertProj (L a'.1 a'.2) = p)
    (hb' : vertProj (L b'.1 b'.2) = p) (hlt' : L b'.1 b'.2 2 < L a'.1 a'.2 2) :
    SameParam a'.1 a.1 a'.2 a.2 ∧ SameParam b'.1 b.1 b'.2 b.2 := by
  have hne {c d : Fin n × ℝ} (h : L d.1 d.2 2 < L c.1 c.2 2) : ¬ SameParam c.1 d.1 c.2 d.2 :=
    fun hs => h.ne' (by rw [PlaneDiagram.link_apply_eq_of_sameParam L hs])
  have key (c : Fin n × ℝ) (hc : vertProj (L c.1 c.2) = p) :
      SameParam c.1 a.1 c.2 a.2 ∨ SameParam c.1 b.1 c.2 b.2 := by
    refine D.sameParam_or_sameParam ?_ ?_ (hne hlt) <;> rw [hD.1, hD.1]
    exacts [ha.trans hb.symm, hc.trans ha.symm]
  have hL {c d : Fin n × ℝ} (h : SameParam c.1 d.1 c.2 d.2) : L c.1 c.2 2 = L d.1 d.2 2 := by
    rw [PlaneDiagram.link_apply_eq_of_sameParam L h]
  rcases key a' ha' with h | h <;> rcases key b' hb' with h' | h'
  · exact absurd hlt' (by rw [hL h, hL h']; exact lt_irrefl _)
  · exact ⟨h, h'⟩
  · exact absurd hlt' (by rw [hL h, hL h']; exact hlt.asymm)
  · exact absurd hlt' (by rw [hL h, hL h']; exact lt_irrefl _)

end OneLink

/-- Points of numbered circles that are continuous at every time from `0` to `1` lie on one circle,
and their parameters can be followed continuously from any parameter of the first one. -/
theorem exists_lift {C : Icc (0 : ℝ) 1 → Fin n × ℝ}
    (hC : ∀ x₀ (g : Ultrafilter (Icc (0 : ℝ) 1)), ↑g ≤ 𝓝 x₀ →
      ∃ a, Tendsto C g (𝓝 a) ∧ SameParam a.1 (C x₀).1 a.2 (C x₀).2) {c : Fin n × ℝ}
    (h0 : SameParam (C 0).1 c.1 (C 0).2 c.2) :
    ∃ u : ℝ → ℝ, Continuous u ∧ u 0 = c.2 ∧
      ∀ x : Icc (0 : ℝ) 1, SameParam (C x).1 c.1 (C x).2 (u x) := by
  let q : Fin n × ℝ → Fin n × AddCircle (2 * π) := Prod.map id (↑)
  have hq : Continuous q := continuous_id.prodMap (AddCircle.continuous_mk' _)
  have hcoe {a b : Fin n × ℝ} (h : SameParam a.1 b.1 a.2 b.2) : q a = q b := by
    obtain ⟨k, hk⟩ := h.2
    exact Prod.ext h.1 (QuotientAddGroup.eq_iff_sub_mem.2 ⟨k, by simp [hk]⟩)
  have hcont : Continuous (q ∘ C) := by
    refine continuous_iff_continuousAt.2 fun x₀ => (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
    obtain ⟨a, ha, hs⟩ := hC x₀ g hg
    rw [Function.comp_apply, ← hcoe hs]
    exact (hq.tendsto a).comp ha
  have hcov := AddCircle.isCoveringMap_coe (2 * π)
  let γ : C(unitInterval, AddCircle (2 * π)) := ⟨_, hcont.snd⟩
  have hγ : γ 0 = c.2 := congrArg Prod.snd (hcoe h0)
  refine ⟨fun t => hcov.liftPath γ c.2 hγ (projIcc 0 1 zero_le_one t),
    (ContinuousMap.continuous _).comp continuous_projIcc, ?_, fun x => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [projIcc_left]
    exact hcov.liftPath_zero _ _ _
  · exact (PreconnectedSpace.constant inferInstance hcont.fst (x := x) (y := 0)).trans h0.1
  · beta_reduce
    rw [projIcc_val]
    obtain ⟨k, hk⟩ := QuotientAddGroup.eq_iff_sub_mem.1
      (congrFun (hcov.liftPath_lifts γ c.2 hγ) x).symm
    exact ⟨k, by simpa using hk.symm⟩

variable {Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  (hc : ∀ i, ContinuousOn (fun p : ℝ × ℝ => (Φ p.1 i p.2, deriv (Φ p.1 i) p.2))
    (Icc 0 1 ×ˢ univ))
include hc

/-- Where a link of a moving link has no vertical tangent, two points of a component over one point
of the plane do not come together. -/
theorem eventually_injective {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {i : Fin n} {s₀ : ℝ}
    (h : vertProj (deriv (Φ t₀ i) s₀) ≠ 0) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝[Icc 0 1] t₀ ×ˢ 𝓝 s₀ ×ˢ 𝓝 s₀,
      vertProj (Φ p.1 i p.2.1) = vertProj (Φ p.1 i p.2.2) → p.2.1 = p.2.2 := by
  set v := vertProj (deriv (Φ t₀ i) s₀)
  have hf : ContinuousWithinAt (fun p : ℝ × ℝ => ⟪vertProjL (deriv (Φ p.1 i) p.2), v⟫_ℝ)
      (Icc 0 1 ×ˢ univ) (t₀, s₀) :=
    ((vertProjL.continuous.comp_continuousOn (hc i).snd).inner continuousOn_const) _
      ⟨ht₀, mem_univ _⟩
  have hev := hf.eventually (lt_mem_nhds (show (0 : ℝ) < ⟪v, v⟫_ℝ from real_inner_self_pos.2 h))
  rw [nhdsWithin_prod_eq, nhdsWithin_univ, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  have key (t : ℝ) (ht : pa t) (s r : ℝ) (hs : s ∈ Metric.ball s₀ δ) (hr : r ∈ Metric.ball s₀ δ)
      (hsr : s < r) : vertProj (Φ t i s) ≠ vertProj (Φ t i r) := by
    have hd (x : ℝ) : HasDerivAt (fun x => vertProjL (Φ t i x)) (vertProjL (deriv (Φ t i) x)) x :=
      vertProjL.hasFDerivAt.comp_hasDerivAt x
        (((Φ t).contDiff i).differentiable (by simp) x).hasDerivAt
    refine ne_of_inner_deriv_pos (fun x => (hd x).differentiableAt) (w := v) hsr fun x hx => ?_
    rw [(hd x).deriv]
    exact hab ht (hball x ((convex_ball s₀ δ).ordConnected.out hs hr hx))
  have hb : ∀ᶠ s in 𝓝 s₀, s ∈ Metric.ball s₀ δ := Metric.ball_mem_nhds s₀ hδ
  filter_upwards [hpa.prod_mk (hb.prod_mk hb)] with p hp h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key p.1 hp.1 _ _ hp.2.1 hp.2.2 hlt h
  · exact key p.1 hp.1 _ _ hp.2.2 hp.2.1 hlt h.symm

/-- **The parameters of a moving double point.**  While a moving link has a diagram, a point of the
plane that moves continuously among the double points is covered by two parameters that move
continuously, from any two parameters over it at the time `0`, the first above the second. -/
theorem exists_paths_of_lt (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ t))
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ (Φ t).carrier, ∃ y ∈ (Φ t).carrier,
      x ≠ y ∧ vertProj x = p t ∧ vertProj y = p t) {a₀ b₀ : Fin n × ℝ}
    (ha₀ : vertProj (Φ 0 a₀.1 a₀.2) = p 0) (hb₀ : vertProj (Φ 0 b₀.1 b₀.2) = p 0)
    (hlt₀ : Φ 0 b₀.1 b₀.2 2 < Φ 0 a₀.1 a₀.2 2) :
    ∃ u v : ℝ → ℝ, Continuous u ∧ Continuous v ∧ u 0 = a₀.2 ∧ v 0 = b₀.2 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, vertProj (Φ t a₀.1 (u t)) = p t ∧ vertProj (Φ t b₀.1 (v t)) = p t ∧
        Φ t b₀.1 (v t) 2 < Φ t a₀.1 (u t) 2 := by
  -- the two parameters over the point, the upper one first
  have hpair (x : Icc (0 : ℝ) 1) : ∃ a b : Fin n × ℝ, a.2 ∈ Icc 0 (2 * π) ∧ b.2 ∈ Icc 0 (2 * π) ∧
      vertProj (Φ x a.1 a.2) = p x ∧ vertProj (Φ x b.1 b.2) = p x ∧
      Φ x b.1 b.2 2 < Φ x a.1 a.2 2 := by
    have hrep (y : EuclideanSpace ℝ (Fin 3)) (hy : y ∈ (Φ x).carrier) :
        ∃ a : Fin n × ℝ, a.2 ∈ Icc 0 (2 * π) ∧ Φ x a.1 a.2 = y := by
      obtain ⟨i, s, rfl⟩ := Link.mem_carrier.1 hy
      obtain ⟨r, hr, he⟩ := ((Φ x).periodic i).exists_mem_Ico₀ two_pi_pos s
      exact ⟨(i, r), Ico_subset_Icc_self hr, he.symm⟩
    obtain ⟨_, hy, _, hz, hyz, h1, h2⟩ := hmem x x.2
    obtain ⟨a, ha, rfl⟩ := hrep _ hy
    obtain ⟨b, hb, rfl⟩ := hrep _ hz
    rcases lt_trichotomy (Φ x b.1 b.2 2) (Φ x a.1 a.2 2) with h | h | h
    · exact ⟨a, b, ha, hb, h1, h2, h⟩
    · exact absurd (eq_of_vertProj_eq (h1.trans h2.symm) h.symm) hyz
    · exact ⟨b, a, hb, ha, h2, h1, h⟩
  choose A B hAI hBI hA hB hlt using hpair
  -- limits of the two parameters over the moving point are again such parameters
  have hev : ContinuousOn (fun z : Fin n × ℝ × ℝ => Φ z.2.1 z.1 z.2.2)
      (univ ×ˢ Icc 0 1 ×ˢ univ) :=
    continuousOn_prod_of_discrete_left.2 fun i => (hc i).fst.mono fun q hq => hq.2
  have hlim (x₀ : Icc (0 : ℝ) 1) (g : Ultrafilter (Icc (0 : ℝ) 1)) (hg : ↑g ≤ 𝓝 x₀) :
      ∃ a b, Tendsto A g (𝓝 a) ∧ Tendsto B g (𝓝 b) ∧
        SameParam a.1 (A x₀).1 a.2 (A x₀).2 ∧ SameParam b.1 (B x₀).1 b.2 (B x₀).2 := by
    have hcpt := (isCompact_univ (X := Fin n)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π))
    obtain ⟨a, -, ha⟩ := hcpt.ultrafilter_le_nhds (g.map A)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun x => ⟨mem_univ _, hAI x⟩)))
    obtain ⟨b, -, hb⟩ := hcpt.ultrafilter_le_nhds (g.map B)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun x => ⟨mem_univ _, hBI x⟩)))
    replace ha : Tendsto A g (𝓝 a) := ha
    replace hb : Tendsto B g (𝓝 b) := hb
    have hx : Tendsto (fun x : Icc (0 : ℝ) 1 => (x : ℝ)) g (𝓝[Icc 0 1] x₀) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_subtype_val.tendsto x₀).mono_left hg,
        .of_forall fun x => x.2⟩
    have hval (C : Icc (0 : ℝ) 1 → Fin n × ℝ) (c) (hC : Tendsto C g (𝓝 c)) :
        Tendsto (fun x : Icc (0 : ℝ) 1 => Φ x (C x).1 (C x).2) g (𝓝 (Φ x₀ c.1 c.2)) :=
      (hev (c.1, x₀, c.2) ⟨mem_univ _, x₀.2, mem_univ _⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hC.fst_nhds.prodMk_nhds ((hx.mono_right nhdsWithin_le_nhds).prodMk_nhds hC.snd_nhds),
          .of_forall fun x => ⟨mem_univ _, x.2, mem_univ _⟩⟩)
    have hpx : Tendsto (fun x : Icc (0 : ℝ) 1 => p x) g (𝓝 (p x₀)) := (hp x₀ x₀.2).tendsto.comp hx
    have h1 : vertProj (Φ x₀ a.1 a.2) = p x₀ := tendsto_nhds_unique
      ((vertProjL.continuous.tendsto _).comp (hval A a ha)) (hpx.congr fun x => (hA x).symm)
    have h2 : vertProj (Φ x₀ b.1 b.2) = p x₀ := tendsto_nhds_unique
      ((vertProjL.continuous.tendsto _).comp (hval B b hb)) (hpx.congr fun x => (hB x).symm)
    have h3 : Φ x₀ b.1 b.2 2 ≤ Φ x₀ a.1 a.2 2 := le_of_tendsto_of_tendsto'
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto _).comp (hval B b hb))
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto _).comp (hval A a ha))
      fun x => (hlt x).le
    obtain ⟨D, hDx⟩ := hD x₀ x₀.2
    have h4 : Φ x₀ b.1 b.2 2 ≠ Φ x₀ a.1 a.2 2 := fun he => by
      obtain ⟨hij, k, hk⟩ := (Φ x₀).injective (eq_of_vertProj_eq (h1.trans h2.symm) he.symm)
      have hB' : Tendsto (fun x => (B x).2 + k * (2 * π)) g (𝓝 a.2) := by
        rw [sub_eq_iff_eq_add'.1 hk]
        exact hb.snd_nhds.add_const _
      have ha1 := ha.fst_nhds
      have hb1 := hb.fst_nhds
      rw [nhds_discrete, tendsto_pure] at ha1 hb1
      obtain ⟨x, e1, e2, e3⟩ := (((hx.prodMk (ha.snd_nhds.prodMk hB')).eventually
        (eventually_injective hc x₀.2 (hDx.vertProj_deriv_ne_zero a.1 a.2))).and
        (ha1.and hb1)).exists
      have e4 : Φ x a.1 ((B x).2 + k * (2 * π)) = Φ x (B x).1 (B x).2 := by
        rw [e3, ← hij]
        exact ((Φ x).periodic a.1).int_mul k _
      have e5 : (A x).2 = (B x).2 + k * (2 * π) := e1 (by rw [e4, hB, ← e2, hA])
      exact (hlt x).ne (by rw [← e4, ← e5, ← e2])
    exact ⟨a, b, ha, hb, sameParam_of_lt hDx (hA x₀) (hB x₀) (hlt x₀) h1 h2 (h3.lt_of_ne h4)⟩
  obtain ⟨D, hD0⟩ := hD 0 ⟨le_rfl, zero_le_one⟩
  have h0 := sameParam_of_lt hD0 ha₀ hb₀ hlt₀ (hA 0) (hB 0) (hlt 0)
  obtain ⟨u, hu, hu0, hAu⟩ := exists_lift (fun x₀ g hg => by
    obtain ⟨a, -, ha, -, h, -⟩ := hlim x₀ g hg; exact ⟨a, ha, h⟩) h0.1
  obtain ⟨v, hv, hv0, hBv⟩ := exists_lift (fun x₀ g hg => by
    obtain ⟨-, b, -, hb, -, h⟩ := hlim x₀ g hg; exact ⟨b, hb, h⟩) h0.2
  refine ⟨u, v, hu, hv, hu0, hv0, fun t ht => ?_⟩
  rw [← PlaneDiagram.link_apply_eq_of_sameParam (Φ t) (hAu ⟨t, ht⟩),
    ← PlaneDiagram.link_apply_eq_of_sameParam (Φ t) (hBv ⟨t, ht⟩)]
  exact ⟨hA ⟨t, ht⟩, hB ⟨t, ht⟩, hlt ⟨t, ht⟩⟩

/-- **The parameters of a moving double point.**  While a moving link has a diagram, a point of the
plane that moves continuously among the double points is covered by two parameters that move
continuously, from any two different parameters over it at the time `0`. -/
theorem exists_paths (hD : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (Φ t))
    {p : ℝ → EuclideanSpace ℝ (Fin 2)} (hp : ContinuousOn p (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ (Φ t).carrier, ∃ y ∈ (Φ t).carrier,
      x ≠ y ∧ vertProj x = p t ∧ vertProj y = p t) {i j : Fin n} {s r : ℝ}
    (hs : vertProj (Φ 0 i s) = p 0) (hr : vertProj (Φ 0 j r) = p 0) (hne : ¬ SameParam i j s r) :
    ∃ u v : ℝ → ℝ, Continuous u ∧ Continuous v ∧ u 0 = s ∧ v 0 = r ∧
      ∀ t ∈ Icc (0 : ℝ) 1, vertProj (Φ t i (u t)) = vertProj (Φ t j (v t)) ∧
        ¬ SameParam i j (u t) (v t) := by
  have hL {t u v : ℝ} (h : SameParam i j u v) : Φ t i u 2 = Φ t j v 2 := by
    rw [PlaneDiagram.link_apply_eq_of_sameParam (Φ t) h]
  rcases lt_trichotomy (Φ 0 j r 2) (Φ 0 i s 2) with h | h | h
  · obtain ⟨u, v, hu, hv, hu0, hv0, h⟩ :=
      exists_paths_of_lt hc hD hp hmem (a₀ := (i, s)) (b₀ := (j, r)) hs hr h
    exact ⟨u, v, hu, hv, hu0, hv0, fun t ht =>
      ⟨(h t ht).1.trans (h t ht).2.1.symm, fun he => (h t ht).2.2.ne (hL he).symm⟩⟩
  · exact absurd ((Φ 0).injective (eq_of_vertProj_eq (hs.trans hr.symm) h.symm)) hne
  · obtain ⟨v, u, hv, hu, hv0, hu0, h⟩ :=
      exists_paths_of_lt hc hD hp hmem (a₀ := (j, r)) (b₀ := (i, s)) hr hs h
    exact ⟨u, v, hu, hv, hu0, hv0, fun t ht =>
      ⟨(h t ht).2.1.trans (h t ht).1.symm, fun he => (h t ht).2.2.ne (hL he)⟩⟩

end Published3.Links.DoublePointPaths
