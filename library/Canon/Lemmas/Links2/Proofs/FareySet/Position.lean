import Canon.Lemmas.Checks.Teichmuller.IdealArcPaths
import Canon.Lemmas.Links2.Proofs.FareySet.Geodesic

/-!
# Arcs in minimal position

Any two simple pairs of cusps of a punctured surface have arcs with as few common points as
possible: geodesics, or an edge of a triangulation and a parallel curve in a triangle at this edge.

* `Published2.Links.FareySet.exists_isTaut`: the arcs.
-/

namespace Published2.Links.FareySet

open Filter Topology Set _root_.FareySet

variable {S Sbar E : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace E]
  {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {j : S → Sbar} {g₀ k : ℕ}

/-- On a punctured surface without boundary there are cusps on both sides of every pair. -/
theorem isInnerPair (hS : Surface.IsPuncturedSurface j g₀ k) (T : IdealTriangulation G p cusp ι)
    {a b : C} (h : a ≠ b) : IsInnerPair s(a, b) := by
  by_contra hn
  have he : T.IsEdge s(a, b) := by
    by_contra hne
    obtain ⟨t, -, hc⟩ := T.exists_crosses s(a, b) (by simpa using h)
      (T.label_eq_none_of_not_isEdge hne)
    exact not_crosses_of_not_isInnerPair hn t hc
  obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp he
  exact hn ((T.isInnerPair_iff hi).mpr (T.isInnerEdge_of_isOfType hS.isOfType i))

/-- A point in the inside of a face lies in no other face. -/
theorem eq_of_faceMap_eq {F K : Type*} (T₀ : Surface.IdealTriangulation S F K) {f f' : F}
    {x x' : Surface.idealTriangle} (hx : ∀ i, (x : Fin 3 → ℝ) i ≠ 0)
    (h : T₀.faceMap f x = T₀.faceMap f' x') : f = f' ∧ x = x' := by
  rcases T₀.faceMap_eq_faceMap_iff.1 h with h | ⟨l, -, -, -, h0, -⟩
  · exact h
  · exact absurd h0 (hx _)

/-- A curve in the inside of the triangle from the vertex `i` to the vertex `i + 1`. -/
theorem exists_inner_curve (i : Fin 3) : ∃ σ : ℝ → Surface.idealTriangle, Continuous σ ∧
    Function.Injective σ ∧ (∀ r l, (σ r : Fin 3 → ℝ) l ≠ 0) ∧
    Tendsto (fun r => (σ r : Fin 3 → ℝ) i) atBot (𝓝 1) ∧
    Tendsto (fun r => (σ r : Fin 3 → ℝ) (i + 1)) atTop (𝓝 1) := by
  let q : ℝ → ℝ := Real.sigmoid
  have h0 : ∀ r, 0 < q r := Real.sigmoid_pos
  have h1 : ∀ r, 0 < 1 - q r := fun r => sub_pos.2 (Real.sigmoid_lt_one r)
  have h2 : ∀ r, 0 < q r * (1 - q r) := fun r => mul_pos (h0 r) (h1 r)
  have h3 : ∀ r, 0 < 1 - q r * (1 - q r) := fun r => by nlinarith [h0 r, h1 r]
  let y : ℝ → Fin 3 → ℝ := fun r l => if l = i then (1 - q r) * (1 - q r * (1 - q r)) else
    if l = i + 1 then q r * (1 - q r * (1 - q r)) else q r * (1 - q r)
  have hi : ∀ r, y r i = (1 - q r) * (1 - q r * (1 - q r)) := fun r => if_pos rfl
  have hi1 : ∀ r, y r (i + 1) = q r * (1 - q r * (1 - q r)) := fun r =>
    (if_neg (by simp)).trans (if_pos rfl)
  have hi2 : ∀ r, y r (i + 2) = q r * (1 - q r) := fun r =>
    (if_neg (by simp)).trans (if_neg (by simp))
  have hpos : ∀ r l, 0 < y r l := fun r l => by
    simp only [y]
    split_ifs
    exacts [mul_pos (h1 r) (h3 r), mul_pos (h0 r) (h3 r), h2 r]
  have hsum : ∀ r, ∑ l, y r l = 1 := fun r => by
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [y] <;> ring
  have hlt : ∀ r l, y r l < 1 := fun r l => by
    have := h0 r; have := h1 r; have := h2 r; have := h3 r
    simp only [y]
    split_ifs <;> nlinarith
  have hq : Continuous q := continuous_sigmoid
  have hy : ∀ l, Continuous fun r => y r l := fun l => by
    simp only [y]
    split_ifs <;> fun_prop
  refine ⟨fun r => ⟨y r, ⟨fun l => (hpos r l).le, hsum r⟩, fun l => (hlt r l).ne⟩,
    (continuous_pi hy).subtype_mk _, fun r r' e => ?_, fun r l => (hpos r l).ne', ?_, ?_⟩
  · have e : y r = y r' := congrArg Subtype.val e
    have e1 := congrFun e (i + 1)
    have e2 := congrFun e (i + 2)
    rw [hi1, hi1] at e1
    rw [hi2, hi2] at e2
    rw [e2] at e1
    exact Real.sigmoid_injective (mul_right_cancel₀ (h3 r').ne' e1)
  · have h : Tendsto q atBot (𝓝 0) := Real.tendsto_sigmoid_atBot
    have := ((h.const_sub 1).mul ((h.mul (h.const_sub 1)).const_sub 1))
    simpa [hi] using this
  · have h : Tendsto q atTop (𝓝 1) := Real.tendsto_sigmoid_atTop
    have := (h.mul ((h.mul (h.const_sub 1)).const_sub 1))
    simpa [hi1] using this

/-- **Parallel arcs.** Between the ends of every simple pair of cusps run two lines that project to
disjoint simple arcs, the first one to an ideal arc. -/
theorem exists_disjoint_lines (hS : Surface.IsPuncturedSurface j g₀ k)
    (T : IdealTriangulation G p cusp ι) {s : C × C} (hs : IsSimplePair G s(s.1, s.2)) :
    ∃ α β : ℝ → E, IsLine cusp α s ∧ IsLine cusp β s ∧ (Function.Injective fun r => p (α r)) ∧
      (Function.Injective fun r => p (β r)) ∧ (∀ x y, p (α x) ≠ p (β y)) ∧
        Teichmuller.IsIdealArc j (range fun r => p (α r)) := by
  have : T2Space Sbar := hS.1.t2Space
  have : CompactSpace Sbar := hS.1.compactSpace
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have : LocallyCompactSpace S := hS.2.1.locallyCompactSpace
  have := T.isFareyAction
  have hne : s.1 ≠ s.2 := ne_of_simple hs
  obtain ⟨U, -, hU⟩ := T.exists_subset_arcs (X := {ArcOrbit.mk _ (isInnerPair hS T hne) hs})
    (pairwise_singleton _ _)
  have he : U.IsEdge s(s.1, s.2) := U.mk_mem_arcs_iff.1 (hU rfl)
  obtain ⟨n, T₀, π, h1, h2, h3, h4, hL⟩ := U.exists_surface
  have main : ∀ {v x y : C}, IdealTriangulation.IsCorner U.label v x y →
      ∃ α β : ℝ → E, IsLine cusp α (v, x) ∧ IsLine cusp β (v, x) ∧
        (Function.Injective fun r => p (α r)) ∧ (Function.Injective fun r => p (β r)) ∧
          (∀ x y, p (α x) ≠ p (β y)) ∧ Teichmuller.IsIdealArc j (range fun r => p (α r)) := by
    intro v x y hc
    obtain ⟨L, hLc, hp, hv, hx, -⟩ := hL v x y hc
    obtain ⟨a, α, ha, hr, hα, h0, h1⟩ := Teichmuller.exists_edge_line U T₀ _ _ hLc hp hv hx
    obtain ⟨σ, hσ, hσi, hσ0, hσv, hσx⟩ := exists_inner_curve (π (v, x, y)).2
    have hpα : (fun r => p (α r)) = a := funext hα
    refine ⟨α, fun r => L (σ r), ⟨α.continuous, h0, h1⟩, ⟨hLc.comp hσ, hv.comp ?_, hx.comp ?_⟩,
      hpα ▸ ha.injective, fun r r' e => ?_, fun r r' e => ?_, ?_⟩
    · exact tendsto_comap_iff.2 hσv
    · exact tendsto_comap_iff.2 hσx
    · simp only [hp] at e
      exact hσi (eq_of_faceMap_eq T₀ (hσ0 r) e).2
    · obtain ⟨f, l, z, -, hz, hfz⟩ := hr.le ⟨r, (hα r).symm⟩
      rw [e, hp] at hfz
      obtain ⟨-, rfl⟩ := eq_of_faceMap_eq T₀ (hσ0 r') hfz.symm
      exact hσ0 r' _ hz
    · rw [hpα, hr]
      exact Checks.isIdealArc_edgeSet hS T₀ _
  obtain ⟨c, hc | hc⟩ := U.isLabelling.exists_isCorner_of_isSome he
  · exact main hc
  · obtain ⟨α, β, hα, hβ, ha, hb, hd, hI⟩ := main hc
    have hrange : (range fun r => p (α (-r))) = range fun r => p (α r) :=
      (Equiv.neg ℝ).surjective.range_comp fun r => p (α r)
    exact ⟨fun r => α (-r), fun r => β (-r), hα.reversed, hβ.reversed, ha.comp neg_injective,
      hb.comp neg_injective, fun x y => hd _ _, hrange ▸ hI⟩

/-- **Arcs in minimal position.** Any two simple pairs of cusps have lines that project to simple
arcs with as few common points as possible. -/
theorem exists_isTaut (hS : Surface.IsPuncturedSurface j g₀ k) (T : IdealTriangulation G p cusp ι)
    {s t : C × C} (hs : IsSimplePair G s(s.1, s.2)) (ht : IsSimplePair G s(t.1, t.2)) :
    ∃ α β, IsTaut G p cusp α β s t := by
  have hp := T.isQuotientCoveringMap
  have := hp.isCancelSMul
  have := T.isFareyAction
  by_cases h : ∃ g : G, SamePair s (g • t)
  · obtain ⟨g, hg⟩ := h
    obtain ⟨α, β, hα, hβ, ha, hb, hd, -⟩ := exists_disjoint_lines hS T hs
    obtain ⟨β', hβ', hb', hr⟩ : ∃ β', IsLine cusp β' t ∧ (Function.Injective fun r => p (β' r)) ∧
        ∀ r, ∃ r', p (β' r) = p (β r') := by
      have hβ := hβ.smul T g⁻¹
      have hb : Function.Injective fun r => p (g⁻¹ • β r) := by simpa only [hp.map_smul] using hb
      have e : t = g⁻¹ • s ∨ t = (g⁻¹ • s).swap := by
        rcases Sym2.eq_iff.1 hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · left
          exact (inv_smul_eq_iff.2 (Prod.ext e1 e2 : s = g • t)).symm
        · right
          exact Prod.ext (by simp [e2]) (by simp [e1])
      rcases e with rfl | rfl
      · exact ⟨_, hβ, hb, fun r => ⟨r, hp.map_smul _⟩⟩
      · exact ⟨_, hβ.reversed, hb.comp neg_injective, fun r => ⟨-r, hp.map_smul _⟩⟩
    have hno : ∀ (g : G) x y, α x ≠ g • β' y := fun g x y e => by
      obtain ⟨r', hr'⟩ := hr y
      exact hd x r' ((congrArg p e).trans ((hp.map_smul g).trans hr'))
    exact ⟨α, β', hα, hβ', ha, hb', fun g x y e => absurd e (hno g x y),
      fun g x y _ _ e => absurd e (hno g x y)⟩
  · obtain ⟨γ, hγ, hm⟩ := exists_geodesics hS T
    have hinj : ∀ {s : C × C}, IsSimplePair G s(s.1, s.2) →
        Function.Injective fun r => p (γ s r) := by
      intro s hs r r' e
      obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 e
      have hg : γ s r = g • γ s r' := hg.symm
      have hne := ne_of_simple hs
      by_cases hsame : SamePair s (g • s)
      · obtain rfl := eq_one_of_samePair hs hsame
        exact (hγ s hne).2 (hg.trans (one_smul _ _))
      · exact absurd (hm s s hne hne g r r' hg hsame).1 (not_cr_smul_right hs g)
    push Not at h
    exact ⟨γ s, γ t, (hγ s (ne_of_simple hs)).1, (hγ t (ne_of_simple ht)).1, hinj hs, hinj ht,
      fun g x y e => (hm s t (ne_of_simple hs) (ne_of_simple ht) g x y e (h g)).1,
      fun g x y x' y' e e' => (hm s t (ne_of_simple hs) (ne_of_simple ht) g x y e (h g)).2 x' y' e'⟩

end Published2.Links.FareySet
