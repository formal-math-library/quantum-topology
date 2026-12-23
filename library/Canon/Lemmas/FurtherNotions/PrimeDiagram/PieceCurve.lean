/-
Two pieces of a plane diagram: a closed curve that crosses one arc twice.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.FurtherNotions.PrimeDiagram.CutCurve
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Halves
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# A closed curve around a point of a disconnected diagram

The shortest segment from a crossing of one piece of a diagram to another piece ends in an inner
point of an arc.  A smooth simple closed curve crosses the diagram twice, both times on this arc and
close to this point, and has crossings of both pieces on its two sides.
-/

open Diagram Set Filter
open scoped Topology

noncomputable section

namespace FurtherNotions.PrimeDiagram

variable {n : ℕ} {P : PD} {D : PlaneDiagram n}

/-- A point of a diagram that is nearest to a point off the diagram, among the nearby points of the
diagram, is no crossing. -/
theorem notMem_crossings_of_isLocalMin {m p : EuclideanSpace ℝ (Fin 2)} (hne : m ≠ p)
    (h : ∀ᶠ z in 𝓝 m, z ∈ (⋃ i, range (D i)) → dist m p ≤ dist z p) : m ∉ D.crossings := by
  rintro ⟨i, j, s, t, hs, ht, hst⟩
  have key : ∀ i s, D i s = m → inner ℝ (m - p) (deriv (D i) s) = 0 := by
    intro i s hs
    have hd : HasDerivAt (fun s => ‖D i s - p‖ ^ 2) (2 * inner ℝ (D i s - p) (deriv (D i) s)) s :=
      (((D.contDiff i).differentiable (by simp) s).hasDerivAt.sub_const p).norm_sq
    have hmin : IsLocalMin (fun s => ‖D i s - p‖ ^ 2) s := by
      have hc : Tendsto (D i) (𝓝 s) (𝓝 m) := (D.contDiff i).continuous.tendsto' s m hs
      filter_upwards [hc.eventually h] with u hu
      have := hu (mem_iUnion.2 ⟨i, u, rfl⟩)
      rw [dist_eq_norm, dist_eq_norm] at this
      rw [hs]
      gcongr
    have := hmin.hasDerivAt_eq_zero hd
    rw [hs] at this
    linarith
  have hli := D.transversal (hs.trans ht.symm) hst
  have h0 : innerSL ℝ (m - p) = 0 := ContinuousLinearMap.coe_injective (LinearMap.ext_on_range
    (hli.span_eq_top_of_card_eq_finrank' (by simp)) fun k => by
      fin_cases k
      exacts [key i s hs, key j t ht])
  have h1 : inner ℝ (m - p) (m - p) = 0 := congrArg (· (m - p)) h0
  exact hne (sub_eq_zero.1 (inner_self_eq_zero.1 h1))

/-- **A closed curve around a point of a disconnected diagram.** -/
theorem exists_curve_of_not_reachable (A : Arcs P D) {c₁ c₂ : P.Crossing}
    (h : ¬ Relation.ReflTransGen P.Adj c₁ c₂) :
    ∃ C : PlaneDiagram 1, C.crossings = ∅ ∧ ((⋃ i, range (D i)) ∩ range (C 0)).ncard = 2 ∧
      (∀ i s t, D i s = C 0 t → D i s ∉ D.crossings ∧
        LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t]) ∧
      ∀ x ∉ range (C 0), ¬ Disjoint (connectedComponentIn (range (C 0))ᶜ x) D.crossings := by
  set σ : P.Crossing → Prop := fun c => Relation.ReflTransGen P.Adj c₁ c
  have hσ : ∀ e : P.Dart, σ e.1 → σ (P.edge e).1 := fun e he => he.tail ⟨e.2, rfl⟩
  set G₀ := A.part (fun c => ¬ σ c) ∪ crossingless D
  have hG₀ : IsCompact G₀ := (A.isCompact_part _).union (isCompact_crossingless D)
  have hdis : ∀ z ∈ A.part σ, z ∉ G₀ := fun z hz hz' => by
    obtain ⟨e, he, he', -⟩ := A.exists_midpoint hz hz'
    exact he' (hσ e he)
  have hend : ∀ (τ : P.Crossing → Prop) c, τ c → A.point (c, 0) 0 ∈ A.part τ := fun τ c hc =>
    A.point_mem_part hc ⟨le_rfl, (A.len_pos _).le⟩ fun _ => (half_pos (A.len_pos _)).le
  -- the nearest point
  set p := A.point (c₂, 0) 0
  have hp : p ∈ G₀ := .inl (hend _ c₂ h)
  obtain ⟨m, hm, hmin⟩ := (A.isCompact_part σ).exists_isMinOn ⟨_, hend σ c₁ .refl⟩
    (f := fun z => dist z p) (continuous_id.dist continuous_const).continuousOn
  have hmc : m ∉ D.crossings := notMem_crossings_of_isLocalMin (fun e => hdis m hm (e ▸ hp)) (by
    filter_upwards [hG₀.isClosed.isOpen_compl.mem_nhds (hdis m hm)] with z hz hzD
    exact hmin ((A.part_union_eq (σ := σ)).ge hzD |>.resolve_right hz))
  have hseg : ∀ z ∈ segment ℝ m p, z ∈ A.part σ → z = m := fun z hz hzF => by
    have h1 : dist m z + dist z p = dist m p := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      obtain rfl : a = 1 - b := by linarith
      have e1 : m - ((1 - b) • m + b • p) = b • (m - p) := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
      have e2 : (1 - b) • m + b • p - p = (1 - b) • (m - p) := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e1, e2, norm_smul, norm_smul,
        Real.norm_of_nonneg hb, Real.norm_of_nonneg ha]
      ring
    have h2 : dist m p ≤ dist z p := hmin hzF
    exact (dist_le_zero.1 (by linarith)).symm
  have hm' := hm
  obtain ⟨x, θ₀, hx, hθ₀, -, hxm⟩ := hm'
  have h0 : 0 < θ₀ := lt_of_le_of_ne hθ₀.1 (by
    rintro rfl
    exact hmc (hxm ▸ A.point_zero_mem x))
  have h1 : θ₀ < A.len x := lt_of_le_of_ne hθ₀.2 (by
    rintro rfl
    exact hmc (hxm ▸ A.point_len x ▸ A.point_zero_mem _))
  obtain ⟨a, ha0, haθ⟩ := exists_between h0
  obtain ⟨b, hθb, hb1⟩ := exists_between h1
  have hinj : ∀ t ∈ Ioo 0 (A.len x), ∀ t' ∈ Icc 0 (A.len x), A.point x t' = A.point x t →
      t' = t := by
    intro t ht t' ht' h
    rcases Arcs.eq_or_eq_edge_of_point ht ht' h with ⟨-, h⟩ | ⟨h, -⟩
    exacts [h, absurd h.symm (P.edge_ne x)]
  -- the two sets
  set F := (⋃ e ∈ {e : P.Dart | σ e.1 ∧ e ≠ x ∧ e ≠ P.edge x}, A.point e '' Icc 0 (A.len e)) ∪
    A.point x '' (Icc 0 a ∪ Icc b (A.len x))
  have hF : IsCompact F := ((toFinite _).isCompact_biUnion fun e _ =>
    isCompact_Icc.image (A.continuous_point e)).union
      ((isCompact_Icc.union isCompact_Icc).image (A.continuous_point x))
  have hFσ : F ⊆ A.part σ := by
    rintro z (hz | ⟨t, ht, rfl⟩)
    · simp only [mem_iUnion, mem_ofPred_eq] at hz
      obtain ⟨e, ⟨he, -⟩, θ, hθ, rfl⟩ := hz
      exact A.point_mem_part he hθ fun h => absurd (hσ e he) h
    · refine A.point_mem_part hx ?_ fun h => absurd (hσ x hx) h
      rcases ht with ht | ht
      exacts [⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith [ht.1], ht.2⟩]
  have hFx : ∀ t ∈ Ioo a b, A.point x t ∉ F := by
    intro t ht h
    have ht' : t ∈ Ioo 0 (A.len x) := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
    rcases h with h | ⟨t', h', h⟩
    · simp only [mem_iUnion, mem_ofPred_eq] at h
      obtain ⟨e, ⟨-, h2, h3⟩, θ, hθ, h⟩ := h
      rcases Arcs.eq_or_eq_edge_of_point ht' hθ h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [h2 h, h3 h]
    · rcases h' with h' | h'
      · linarith [hinj t ht' t' ⟨h'.1, by linarith [h'.2]⟩ h, h'.2, ht.1]
      · linarith [hinj t ht' t' ⟨by linarith [h'.1], h'.2⟩ h, h'.1, ht.2]
  have hxF : ∀ t ∈ Icc 0 (A.len x), A.point x t ∈ F ∪ A.point x '' Icc a b := by
    intro t ht
    rcases le_total t a with h | h
    · exact .inl (.inr (mem_image_of_mem _ (.inl ⟨ht.1, h⟩)))
    rcases le_total b t with h' | h'
    · exact .inl (.inr (mem_image_of_mem _ (.inr ⟨h', ht.2⟩)))
    · exact .inr (mem_image_of_mem _ ⟨h, h'⟩)
  have hσF : A.part σ ⊆ F ∪ A.point x '' Icc a b := by
    rintro z ⟨e, θ, he, hθ, -, rfl⟩
    by_cases h2 : e = x
    · rw [h2] at hθ ⊢
      exact hxF θ hθ
    by_cases h3 : e = P.edge x
    · rw [h3, A.len_edge] at hθ
      have h4 := A.point_edge x (A.len x - θ)
      rw [sub_sub_cancel] at h4
      rw [h3, h4]
      exact hxF _ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    · exact .inl (.inl (mem_biUnion (x := e) ⟨he, h2, h3⟩ (mem_image_of_mem _ hθ)))
  set S := segment ℝ m p
  have hS : IsCompact S := by
    rw [show S = _ from segment_eq_image ℝ m p]
    exact isCompact_Icc.image (by fun_prop)
  set G := G₀ ∪ S ∪ A.point x '' Icc a b
  have hG : IsCompact G := (hG₀.union hS).union (isCompact_Icc.image (A.continuous_point x))
  let d : Fin 2 → P.Dart := ![x, P.edge x]
  let θ : Fin 2 → ℝ := ![a, A.len x - b]
  have hq1 : A.point (d 1) (θ 1) = A.point x b := A.point_edge x b
  have hFG : F ∩ G ⊆ range fun j => A.point (d j) (θ j) := by
    rintro z ⟨hz, (hz' | hz') | ⟨t, ht, rfl⟩⟩
    · exact absurd hz' (hdis z (hFσ hz))
    · rw [hseg z hz' (hFσ hz), ← hxm] at hz
      exact absurd hz (hFx θ₀ ⟨haθ, hθb⟩)
    · rcases ht.1.eq_or_lt with rfl | h2
      · exact ⟨0, rfl⟩
      rcases ht.2.eq_or_lt with rfl | h3
      · exact ⟨1, hq1⟩
      · exact absurd hz (hFx t ⟨h2, h3⟩)
  have hxS : ∀ t ∈ Icc 0 (A.len x), A.point x t ∈ S → t = θ₀ := fun t ht h =>
    hinj θ₀ ⟨h0, h1⟩ t ht ((hseg _ h (A.point_mem_part hx ht fun h => absurd (hσ x hx) h)).trans
      hxm.symm)
  have hxG : ∀ t ∈ Icc 0 (A.len x), A.point x t ∈ G → t ∈ Icc a b := by
    rintro t ht ((h | h) | ⟨t', ht', h⟩)
    · exact absurd h (hdis _ (A.point_mem_part hx ht fun h => absurd (hσ x hx) h))
    · rw [hxS t ht h]
      exact ⟨haθ.le, hθb.le⟩
    · rwa [hinj t' ⟨ha0.trans_le ht'.1, ht'.2.trans_lt hb1⟩ t ht h.symm]
  have hflip : ∀ t, A.point (P.edge x) t = A.point x (A.len x - t) := fun t => by
    rw [← A.point_edge x, sub_sub_cancel]
  have hab : a < b := haθ.trans hθb
  have hθ : ∀ j, θ j ∈ Ioo 0 (A.len (d j)) := Fin.forall_fin_two.2
    ⟨⟨ha0, haθ.trans h1⟩, sub_pos.2 hb1, by
      change A.len x - b < A.len (P.edge x)
      rw [A.len_edge]
      linarith⟩
  have hqS : ∀ j, A.point (d j) (θ j) ∉ S := Fin.forall_fin_two.2
    ⟨fun h => haθ.ne (hxS a ⟨ha0.le, (haθ.trans h1).le⟩ h),
      fun h => hθb.ne' (hxS b ⟨(h0.trans hθb).le, hb1.le⟩ (hq1 ▸ h))⟩
  have hp0 : ∀ᶠ t in 𝓝[<] a, A.point x t ∉ G := by
    filter_upwards [Ioo_mem_nhdsLT ha0] with t ht h
    linarith [ht.2, (hxG t ⟨ht.1.le, by linarith [ht.2]⟩ h).1]
  have hp1 : ∀ᶠ t in 𝓝[<] (A.len x - b), A.point (P.edge x) t ∉ G := by
    filter_upwards [Ioo_mem_nhdsLT (sub_pos.2 hb1)] with t ht h
    rw [hflip] at h
    linarith [ht.2, (hxG _ ⟨by linarith [ht.2], by linarith [ht.1]⟩ h).2]
  have hf0 : ∀ᶠ t in 𝓝[>] a, A.point x t ∉ F := by
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact hFx t ht
  have hf1 : ∀ᶠ t in 𝓝[>] (A.len x - b), A.point (P.edge x) t ∉ F := by
    filter_upwards [Ioo_mem_nhdsGT (sub_lt_sub_left hab (A.len x))] with t ht
    rw [hflip]
    exact hFx _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine exists_curve_of_cut A hF hG hS.isClosed (fun z hz => ?_) ?_ hθ hFG hqS
    (Fin.forall_fin_two.2 ⟨hp0, hp1⟩) (Fin.forall_fin_two.2 ⟨hf0, hf1⟩) (t₁ := θ₀) ⟨haθ, h1⟩
    (fun t ht h => ?_) hS.isClosed (convex_segment m p).isPreconnected
    (fun z hz => .inr (.inl (.inr hz))) hqS (hxm ▸ left_mem_segment ℝ m p)
    (right_mem_segment ℝ m p) (A.point_zero_mem _)
  · rcases A.part_union_eq.ge hz with h | h
    · exact (hσF h).imp id .inr
    · exact .inr (.inl (.inl h))
  · rintro z (h | (h | h) | ⟨t, -, rfl⟩)
    · exact .inl (A.part_union_eq.le (.inl (hFσ h)))
    · exact .inl (A.part_union_eq.le (.inr h))
    · exact .inr h
    · exact .inl (mem_iUnion.2 ⟨_, _, rfl⟩)
  · linarith [ht.2, hinj b ⟨h0.trans hθb, hb1⟩ t ⟨ht.1, ht.2.trans h1.le⟩ (h.trans hq1)]

end FurtherNotions.PrimeDiagram
