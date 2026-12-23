/-
Sheets of triangulations that map one to one into the plane.
-/
import Canon.Lemmas.FloerLinks.TraceBinding
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Sheets in a disc

Where a union of triangles in space maps continuously and one to one into the plane, invariance of
domain makes the image of a triangle, and of two triangles at a common edge, a neighbourhood of
the images of their inner points.  So no three of the triangles share an edge, and the triangles do
not make up a closed surface.

## Main results

* `FloerLinks.RootValue.false_of_three_sheets`: no three sheets along an edge.
* `FloerLinks.RootValue.false_of_closed_sheets`: no closed surface.
-/

open GlFoam GlFoam.Triangulation FloerLinks.Trace Set Filter Topology

namespace FloerLinks.RootValue

variable {T : ℕ} {V : Fin T → Fin 3 → Space} {φ : Space → ℝ × ℝ}

/-- The image of an open set of parameters under the composite is open. -/
theorem mem_nhds_of_parameters {S : Set Space} (hc : ContinuousOn φ S) (hi : InjOn φ S)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (h0 : 0 ∈ O) {g : ℝ × ℝ → Space} (hg : Continuous g)
    (hgi : InjOn g O) (hgS : MapsTo g O S) : φ '' S ∈ 𝓝 (φ (g 0)) :=
  mem_of_superset
    ((isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two (by simp) (by simp) hO (hc.comp hg.continuousOn hgS)
      (hi.comp hgi hgS)).mem_nhds ⟨0, h0, rfl⟩)
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨g q, hgS hq, rfl⟩)

/-- **One sheet.**  The image of a triangle is a neighbourhood of that of an inner point. -/
theorem image_mem_nhds_of_inner (h : IsSpatial V) {t : Fin T} {x : Space} (hx : x ∈ inner V t)
    (hc : ContinuousOn φ (convexHull ℝ (range (V t))))
    (hi : InjOn φ (convexHull ℝ (range (V t)))) :
    φ '' convexHull ℝ (range (V t)) ∈ 𝓝 (φ x) := by
  obtain ⟨w, hw₀, hw, rfl⟩ := hx
  rw [Fin.sum_univ_three] at hw
  let ω : ℝ × ℝ → Fin 3 → ℝ := fun q => ![w 0 - q.1 - q.2, w 1 + q.1, w 2 + q.2]
  have hsum : ∀ q, ∑ k, ω q k = 1 := fun q => by simp [ω, Fin.sum_univ_three]; linarith
  have hcont : ∀ k, Continuous fun q => ω q k := fun k => by fin_cases k <;> simp [ω] <;> fun_prop
  have hg : Continuous fun q => comb V t (ω q) :=
    continuous_finsetSum _ fun k _ => (hcont k).smul continuous_const
  have h0 : comb V t (ω 0) = comb V t w := congrArg _ (funext fun k => by fin_cases k <;> simp [ω])
  rw [← h0]
  refine mem_nhds_of_parameters (g := fun q => comb V t (ω q)) hc hi (O := {q | ∀ k, 0 < ω q k})
    (by rw [show {q | ∀ k, 0 < ω q k} = ⋂ k, {q | 0 < ω q k} by ext; simp]
        exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (hcont k))
    (fun k => by have := hw₀ k; fin_cases k <;> simpa [ω] using this) hg ?_
    fun q hq => (mem_hull_iff t _).2 ⟨ω q, fun k => (hq k).le, hsum q, rfl⟩
  intro q _ q' _ he
  have e := h.weights_unique t (hsum q) (hsum q') he
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp [ω] at e1 e2
  exact Prod.ext e1 e2

/-- Small steps along an edge and into one of its triangles stay in that triangle. -/
theorem step_mem_hull {s s' : Fin T × Fin 3} (hs' : s' ∈ sidesAlong V s) {θ a b : ℝ} (hb : 0 ≤ b)
    (hb1 : b < 1) (h1 : 0 ≤ θ + a / (1 - b)) (h2 : θ + a / (1 - b) ≤ 1) :
    tail V s + θ • (head V s - tail V s) + a • (head V s - tail V s) +
      b • apexFrom V (tail V s + θ • (head V s - tail V s)) s' ∈
        convexHull ℝ (range (V s'.1)) := by
  convert (convex_convexHull ℝ (range (V s'.1)))
    (IsSpatial.mem_hull_of_mem_sidesAlong hs' (θ := θ + a / (1 - b)) ⟨h1, h2⟩)
    (subset_convexHull ℝ _ (mem_range_self (s'.2 + 2))) (show 0 ≤ 1 - b by linarith) hb
    (by ring) using 1
  have : (1 - b) * (a / (1 - b)) = a := mul_div_cancel₀ _ (by linarith)
  simp only [apexFrom, smul_add, smul_smul, mul_add, this]
  module

/-- **Two sheets.**  The image of two triangles at a common edge is a neighbourhood of that of an
inner point of the edge. -/
theorem image_mem_nhds_of_edge (h : IsSpatial V) {s s₁ s₂ : Fin T × Fin 3}
    (h₁ : s₁ ∈ sidesAlong V s) (h₂ : s₂ ∈ sidesAlong V s) (hne : s₁ ≠ s₂) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousOn φ (convexHull ℝ (range (V s₁.1)) ∪ convexHull ℝ (range (V s₂.1))))
    (hi : InjOn φ (convexHull ℝ (range (V s₁.1)) ∪ convexHull ℝ (range (V s₂.1)))) :
    φ '' (convexHull ℝ (range (V s₁.1)) ∪ convexHull ℝ (range (V s₂.1))) ∈
      𝓝 (φ (tail V s + θ • (head V s - tail V s))) := by
  set x := tail V s + θ • (head V s - tail V s) with hx
  set d := head V s - tail V s with hd
  set n₁ := apexFrom V x s₁
  set n₂ := apexFrom V x s₂
  let g : ℝ × ℝ → Space := fun q => x + q.1 • d + (max q.2 0 • n₁ + max (-q.2) 0 • n₂)
  have meet : ∀ {u v : Fin T × Fin 3}, u ∈ sidesAlong V s → v ∈ sidesAlong V s → u ≠ v →
      ∀ {a a' b b' : ℝ}, 0 ≤ b → 0 ≤ b' →
      a • d + b • apexFrom V x u = a' • d + b' • apexFrom V x v → b = 0 := fun hu hv huv _ _ _ _
    hb hb' e => h.halfPlanes_meet hu hv huv hθ hb hb' e
  have hd0 : d ≠ 0 := h.edge_ne_zero s
  have same : ∀ {u v : Fin T × Fin 3}, u ∈ sidesAlong V s → v ∈ sidesAlong V s → u ≠ v →
      ∀ {a a' b b' : ℝ}, a • d + b • apexFrom V x u = a' • d + b' • apexFrom V x u →
      a = a' ∧ b = b' := by
    intro u v hu hv huv a a' b b' e
    have hbb : b = b' := by
      rcases le_total b' b with hle | hle
      · exact sub_eq_zero.1 (meet hu hv huv (a := a - a') (a' := 0) (sub_nonneg.2 hle) le_rfl
          (by linear_combination (norm := module) e))
      · exact (sub_eq_zero.1 (meet hu hv huv (a := a' - a) (a' := 0) (sub_nonneg.2 hle) le_rfl
          (by linear_combination (norm := module) -e))).symm
    subst hbb
    exact ⟨smul_left_injective ℝ hd0 (add_right_cancel e), rfl⟩
  have hg0 : g 0 = x := by simp [g]
  rw [← hg0]
  set δ := min θ (1 - θ) with hδ
  have hδ0 : 0 < δ := lt_min hθ.1 (by linarith [hθ.2])
  refine mem_nhds_of_parameters (g := g) hc hi
    (O := {q | |q.2| < 1 / 2 ∧ 2 * |q.1| < δ})
    ((isOpen_lt (f := fun q : ℝ × ℝ => |q.2|) (g := fun _ => 1 / 2) (by fun_prop)
        continuous_const).inter
      (isOpen_lt (f := fun q : ℝ × ℝ => 2 * |q.1|) (g := fun _ => δ) (by fun_prop) continuous_const))
    (by simpa using hδ0) (by fun_prop) ?_ ?_
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ he
    simp only [g] at he
    have he' := add_left_cancel ((add_assoc x _ _).symm.trans (he.trans (add_assoc x _ _)))
    rcases le_total 0 b with hb | hb <;> rcases le_total 0 b' with hb' | hb'
    · simp only [max_eq_left hb, max_eq_left hb', max_eq_right (neg_nonpos.2 hb),
        max_eq_right (neg_nonpos.2 hb'), zero_smul, add_zero] at he'
      exact Prod.ext (same h₁ h₂ hne he').1 (same h₁ h₂ hne he').2
    · simp only [max_eq_left hb, max_eq_right hb', max_eq_right (neg_nonpos.2 hb),
        max_eq_left (neg_nonneg.2 hb'), zero_smul, add_zero, zero_add] at he'
      obtain rfl := meet h₁ h₂ hne hb (neg_nonneg.2 hb') he'
      obtain rfl := neg_eq_zero.1 (meet h₂ h₁ hne.symm (neg_nonneg.2 hb') le_rfl he'.symm)
      simp only [neg_zero, zero_smul, add_zero] at he'
      exact Prod.ext (smul_left_injective ℝ hd0 he') rfl
    · simp only [max_eq_right hb, max_eq_left hb', max_eq_right (neg_nonpos.2 hb'),
        max_eq_left (neg_nonneg.2 hb), zero_smul, add_zero, zero_add] at he'
      obtain rfl := meet h₁ h₂ hne hb' (neg_nonneg.2 hb) he'.symm
      obtain rfl := neg_eq_zero.1 (meet h₂ h₁ hne.symm (neg_nonneg.2 hb) le_rfl he')
      simp only [neg_zero, zero_smul, add_zero] at he'
      exact Prod.ext (smul_left_injective ℝ hd0 he') rfl
    · simp only [max_eq_right hb, max_eq_right hb', max_eq_left (neg_nonneg.2 hb),
        max_eq_left (neg_nonneg.2 hb'), zero_smul, zero_add] at he'
      exact Prod.ext (same h₂ h₁ hne.symm he').1 (neg_inj.1 (same h₂ h₁ hne.symm he').2)
  · rintro ⟨a, b⟩ ⟨hb1, ha⟩
    have key : ∀ c : ℝ, 0 ≤ c → c < 1 / 2 →
        0 ≤ θ + a / (1 - c) ∧ θ + a / (1 - c) ≤ 1 := fun c hc0 hc1 => by
      have : |a / (1 - c)| ≤ δ := by
        rw [abs_div, abs_of_pos (show 0 < 1 - c by linarith), div_le_iff₀ (by linarith)]
        nlinarith [abs_nonneg a]
      obtain ⟨hl, hr⟩ := abs_le.1 this
      constructor <;> linarith [min_le_left θ (1 - θ), min_le_right θ (1 - θ)]
    obtain ⟨hl, hr⟩ := abs_lt.1 hb1
    rcases le_total 0 b with hb | hb
    · left
      simp only [g, max_eq_left hb, max_eq_right (neg_nonpos.2 hb), zero_smul, add_zero]
      exact step_mem_hull h₁ hb (by linarith) (key b hb (by linarith)).1 (key b hb (by linarith)).2
    · right
      have hb' := neg_nonneg.2 hb
      simp only [g, max_eq_right hb, max_eq_left hb', zero_smul, zero_add]
      exact step_mem_hull h₂ hb' (by linarith) (key _ hb' (by linarith)).1
        (key _ hb' (by linarith)).2

/-- **No three sheets.**  Three triangles at a common edge do not map one to one and continuously
into the plane. -/
theorem false_of_three_sheets (h : IsSpatial V) {s s₁ s₂ s₃ : Fin T × Fin 3}
    (h₁ : s₁ ∈ sidesAlong V s) (h₂ : s₂ ∈ sidesAlong V s) (h₃ : s₃ ∈ sidesAlong V s)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (hc : ContinuousOn φ (convexHull ℝ (range (V s₁.1)) ∪ convexHull ℝ (range (V s₂.1)) ∪
      convexHull ℝ (range (V s₃.1))))
    (hi : InjOn φ (convexHull ℝ (range (V s₁.1)) ∪ convexHull ℝ (range (V s₂.1)) ∪
      convexHull ℝ (range (V s₃.1)))) : False := by
  have hθ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set x := tail V s + (1 / 2 : ℝ) • (head V s - tail V s) with hx
  have hnhds := image_mem_nhds_of_edge h h₁ h₂ h12 hθ (hc.mono subset_union_left)
    (hi.mono subset_union_left)
  have hev := IsSpatial.eventually_mem_inner_of_side h₃ hθ 0 (b := 1) one_pos
  have hray : Tendsto (fun r : ℝ => x + r • ((0 : ℝ) • (head V s - tail V s) +
      (1 : ℝ) • apexFrom V x s₃)) (𝓝[>] 0)
      (𝓝[convexHull ℝ (range (V s₃.1))] x) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_ray x _, hev.mono fun r hr => inner_subset_hull _ hr⟩
  have hlim := ((hc.mono subset_union_right).continuousWithinAt
    (IsSpatial.mem_hull_of_mem_sidesAlong h₃ ⟨hθ.1.le, hθ.2.le⟩)).tendsto.comp hray
  obtain ⟨r, ⟨y, hy, hyr⟩, hin⟩ := ((hlim.eventually_mem hnhds).and hev).exists
  obtain rfl := hi (subset_union_left hy) (subset_union_right (inner_subset_hull _ hin)) hyr
  rcases hy with hy | hy
  · exact h13 (h.side_ext (((Finset.mem_filter.1 h₁).2).trans (Finset.mem_filter.1 h₃).2.symm)
      (h.inner_inj hin hy))
  · exact h23 (h.side_ext (((Finset.mem_filter.1 h₂).2).trans (Finset.mem_filter.1 h₃).2.symm)
      (h.inner_inj hin hy))

/-- A compact set of the plane whose frontier is finite has no interior. -/
theorem interior_eq_empty_of_frontier_finite {K F : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hF : F.Finite) (h : K ⊆ interior K ∪ F) : interior K = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hconn : IsPreconnected Fᶜ := (hF.countable.isPathConnected_compl_of_one_lt_rank
    (by simp [← Module.finrank_eq_rank])).isConnected.isPreconnected
  have hinf : (interior K \ F).Nonempty :=
    ((infinite_of_mem_nhds _ (isOpen_interior.mem_nhds hq)).sdiff hF).nonempty
  have hsub : Fᶜ ⊆ K := by
    intro p hp
    by_contra hpK
    obtain ⟨r, hrF, hr⟩ := hconn (interior K) Kᶜ isOpen_interior hK.isClosed.isOpen_compl
      (fun r hr => (em (r ∈ K)).elim (fun hrK => Or.inl ((h hrK).resolve_right hr)) Or.inr)
      (by obtain ⟨r, hr, hrF⟩ := hinf; exact ⟨r, hrF, hr⟩) ⟨p, hp, hpK⟩
    exact hr.2 (interior_subset hr.1)
  have huniv : (univ : Set (ℝ × ℝ)) ⊆ K := by
    rw [← (hF.countable.dense_compl ℝ).closure_eq]
    exact closure_minimal hsub hK.isClosed
  exact noncompact_univ (ℝ × ℝ) (hK.of_isClosed_subset isClosed_univ huniv)

/-- **No closed surface.**  Triangles that find another of them at each of their sides do not map
one to one and continuously into the plane. -/
theorem false_of_closed_sheets (h : IsSpatial V) (A : Finset (Fin T)) (hA : A.Nonempty)
    (hclosed : ∀ t ∈ A, ∀ k, ∃ s ∈ sidesAlong V (t, k), s ≠ (t, k) ∧ s.1 ∈ A)
    (hc : ContinuousOn φ (⋃ t ∈ A, convexHull ℝ (range (V t))))
    (hi : InjOn φ (⋃ t ∈ A, convexHull ℝ (range (V t)))) : False := by
  set S := ⋃ t ∈ A, convexHull ℝ (range (V t)) with hS
  have hsub : ∀ t ∈ A, convexHull ℝ (range (V t)) ⊆ S := fun t ht =>
    subset_biUnion_of_mem (u := fun t => convexHull ℝ (range (V t))) ht
  have hK : IsCompact (φ '' S) := (A.isCompact_biUnion fun t _ =>
    (finite_range _).isCompact_convexHull ℝ).image_of_continuousOn hc
  have hmem : ∀ t ∈ A, ∀ x ∈ convexHull ℝ (range (V t)), x ∉ points V →
      φ x ∈ interior (φ '' S) := by
    intro t ht x hxt hxv
    rw [mem_interior_iff_mem_nhds]
    rcases IsSpatial.exists_weights_or_side (mem_iUnion.2 ⟨t, hxt⟩) hxv with
      ⟨t', w, hw₀, hw, rfl⟩ | ⟨s, θ, hθ, rfl⟩
    · obtain rfl := h.eq_of_mem hw₀ hw hxt
      exact mem_of_superset (image_mem_nhds_of_inner h ⟨w, hw₀, hw, rfl⟩ (hc.mono (hsub t ht))
        (hi.mono (hsub t ht))) (image_mono (hsub t ht))
    · obtain ⟨s', hs', rfl⟩ := h.exists_side_of_mem hθ hxt
      obtain ⟨s'', hs'', hne, hA''⟩ := hclosed s'.1 ht s'.2
      have hmem'' : s'' ∈ sidesAlong V s := Finset.mem_filter.2
        ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs'').2.trans (Finset.mem_filter.1 hs').2⟩
      have hu := union_subset (hsub _ ht) (hsub _ hA'')
      exact mem_of_superset
        (image_mem_nhds_of_edge h hs' hmem'' hne.symm hθ (hc.mono hu) (hi.mono hu))
        (image_mono hu)
  have hF : (φ '' (points V : Set Space)).Finite := (Finset.finite_toSet _).image _
  have hcover : φ '' S ⊆ interior (φ '' S) ∪ φ '' (points V : Set Space) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxv : x ∈ points V
    · exact Or.inr ⟨x, hxv, rfl⟩
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
      exact Or.inl (hmem t ht x hxt hxv)
  obtain ⟨t, ht⟩ := hA
  have hx : comb V t (fun _ => 1 / 3) ∈ inner V t :=
    ⟨_, fun _ => by norm_num, by simp, rfl⟩
  exact Set.notMem_empty _ ((interior_eq_empty_of_frontier_finite hK hF hcover) ▸
    hmem t ht _ (inner_subset_hull t hx) (h.inner_not_vertex hx))

end FloerLinks.RootValue
