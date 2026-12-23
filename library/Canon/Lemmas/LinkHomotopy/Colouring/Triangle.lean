/-
Triangles in space as tiles of elementary moves.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Step
import Canon.Lemmas.LinkHomotopy.Generic
import Mathlib.Analysis.Complex.Basic

/-!
# Triangles as tiles of elementary moves

A triangle with a point off its plane gives a tile whose rim is the three sides.  Inserting the
corner of a triangle into a polygonal component, or deleting it, is then an elementary move.

## Main results

* `LinkHomotopy.exists_sweep_triangle`: the tile of a triangle.
* `LinkHomotopy.isMove_insert`, `LinkHomotopy.isMove_delete`: the two moves along a triangle.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace LinkHomotopy

/-- The linear functional with the given three coefficients. -/
def coordCLM (k₁ k₂ k₃ : ℝ) : ℂ × ℝ →L[ℝ] ℝ :=
  k₁ • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
    k₂ • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
    k₃ • ContinuousLinearMap.snd ℝ ℂ ℝ

/-- The value of a functional given by coefficients. -/
theorem coordCLM_apply (k₁ k₂ k₃ : ℝ) (x : ℂ × ℝ) :
    coordCLM k₁ k₂ k₃ x = k₁ * x.1.re + k₂ * x.1.im + k₃ * x.2 := by
  simp [coordCLM]

/-- Coordinates in the frame `a; v, b, d` for four points that are not coplanar. -/
theorem exists_coordinates {a v b d : ℂ × ℝ} (h : vol a v b d ≠ 0) :
    ∃ β γ η : ℂ × ℝ →L[ℝ] ℝ,
      (∀ x, x = β x • (v - a) + γ x • (b - a) + η x • (d - a)) ∧
      (β (v - a) = 1 ∧ β (b - a) = 0 ∧ β (d - a) = 0) ∧
      (γ (v - a) = 0 ∧ γ (b - a) = 1 ∧ γ (d - a) = 0) ∧
      η (v - a) = 0 ∧ η (b - a) = 0 ∧ η (d - a) = 1 := by
  set D := vol a v b d with hD
  set v₁ := v.1.re - a.1.re
  set v₂ := v.1.im - a.1.im
  set v₃ := v.2 - a.2
  set b₁ := b.1.re - a.1.re
  set b₂ := b.1.im - a.1.im
  set b₃ := b.2 - a.2
  set d₁ := d.1.re - a.1.re
  set d₂ := d.1.im - a.1.im
  set d₃ := d.2 - a.2
  have hD' : D = v₁ * (b₂ * d₃ - b₃ * d₂) - v₂ * (b₁ * d₃ - b₃ * d₁) +
      v₃ * (b₁ * d₂ - b₂ * d₁) := rfl
  refine ⟨coordCLM ((b₂ * d₃ - b₃ * d₂) / D) (-(b₁ * d₃ - b₃ * d₁) / D)
      ((b₁ * d₂ - b₂ * d₁) / D),
    coordCLM ((v₃ * d₂ - v₂ * d₃) / D) (-(v₃ * d₁ - v₁ * d₃) / D)
      ((v₂ * d₁ - v₁ * d₂) / D),
    coordCLM ((v₂ * b₃ - v₃ * b₂) / D) (-(v₁ * b₃ - v₃ * b₁) / D)
      ((v₁ * b₂ - v₂ * b₁) / D), fun x => ?_, ?_, ?_, ?_⟩
  · apply Prod.ext
    · apply Complex.ext <;>
      · simp only [coordCLM_apply, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Complex.add_re,
          Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.sub_re, Complex.sub_im,
          smul_eq_mul]
        field_simp
        rw [hD']
        ring
    · simp only [coordCLM_apply, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      rw [hD']
      ring
  all_goals
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [coordCLM_apply, Prod.fst_sub, Prod.snd_sub, Complex.sub_re, Complex.sub_im]
      field_simp
      try rw [hD']
      ring

/-- A polynomial curve leaves every hyperplane through the origin at once. -/
theorem eventually_cubic_ne_zero {A B C : ℝ} (h : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * A + ε ^ 2 * B + ε ^ 3 * C ≠ 0 := by
  have key : ∀ {F : ℝ → ℝ}, Continuous F → F 0 ≠ 0 → ∀ k : ℕ,
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ k * F ε ≠ 0 := fun hF h0 k => by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hF.continuousAt.eventually_ne h0),
      self_mem_nhdsWithin] with ε hε (hpos : 0 < ε)
    exact mul_ne_zero (pow_ne_zero k hpos.ne') hε
  by_cases hA : A = 0
  · subst hA
    by_cases hB : B = 0
    · subst hB
      filter_upwards [key (continuous_const (y := C)) (by simpa using h) 3] with ε hε
      simpa using hε
    · filter_upwards [key (F := fun ε => B + ε * C) (by fun_prop) (by simpa using hB) 2]
        with ε hε
      convert hε using 1
      ring
  · filter_upwards [key (F := fun ε => A + ε * B + ε ^ 2 * C) (by fun_prop) (by simpa using hA) 1]
      with ε hε
    convert hε using 1
    ring

/-- A triangle with a point off its plane is a tile whose rim consists of its sides. -/
theorem exists_sweep_triangle {a v b d : ℂ × ℝ} (h : vol a v b d ≠ 0) :
    ∃ S : Sweep (ℂ × ℝ), S.tile = convexHull ℝ {a, v, b} ∧
      S.rim = segment ℝ a v ∪ segment ℝ v b ∪ segment ℝ a b := by
  obtain ⟨β, γ, η, hx, ⟨hβv, hβb, hβd⟩, ⟨hγv, hγb, hγd⟩, hηv, hηb, hηd⟩ := exists_coordinates h
  let aff : (ℂ × ℝ →L[ℝ] ℝ) → ℝ → (ℂ × ℝ →ᴬ[ℝ] ℝ) := fun L k =>
    L.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ (k - L a)
  have haff : ∀ L k x, aff L k x = L (x - a) + k := fun L k x => by
    simp [aff, map_sub]; ring
  have hlin : ∀ L k w, (aff L k).contLinear w = L w := fun L k w => by simp [aff]
  have hplane : ∀ s t : ℝ, β (planePoint a v b s t - a) = s ∧ γ (planePoint a v b s t - a) = t ∧
      η (planePoint a v b s t - a) = 0 := fun s t => by
    rw [show planePoint a v b s t - a = s • (v - a) + t • (b - a) by simp [planePoint]; abel]
    simp [map_add, map_smul, hβv, hβb, hγv, hγb, hηv, hηb]
  have hpt : ∀ x, η (x - a) = 0 → x = planePoint a v b (β (x - a)) (γ (x - a)) := fun x h0 => by
    conv_lhs => rw [← add_sub_cancel a x, hx (x - a), h0, zero_smul, add_zero, ← add_assoc]
    rfl
  let S : Sweep (ℂ × ℝ) :=
    { height := aff η 0
      side := ![aff β 0, aff γ 0, aff (-β - γ) 1]
      centre := planePoint a v b (1 / 3) (1 / 3)
      germ := fun ε => (-ε) • (d - a) + ε ^ 2 • (v - a) + ε ^ 3 • (b - a)
      height_centre := by rw [haff, (hplane _ _).2.2, add_zero]
      side_centre := fun k => by
        fin_cases k <;> norm_num [haff, (hplane _ _).1, (hplane _ _).2.1]
      germ_tendsto := by
        have : Tendsto (fun ε : ℝ => (-ε) • (d - a) + ε ^ 2 • (v - a) + ε ^ 3 • (b - a)) (𝓝 0)
            (𝓝 ((-(0 : ℝ)) • (d - a) + (0 : ℝ) ^ 2 • (v - a) + (0 : ℝ) ^ 3 • (b - a))) :=
          Continuous.tendsto (by fun_prop) 0
        simpa using this.mono_left nhdsWithin_le_nhds
      height_germ := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        rw [hlin]
        simp only [map_add, map_smul, hηd, hηv, hηb, smul_eq_mul]
        linarith
      germ_generic := fun l hl => by
        have : -l (d - a) ≠ 0 ∨ l (v - a) ≠ 0 ∨ l (b - a) ≠ 0 := by
          by_contra hc
          simp only [not_or, not_not, neg_eq_zero] at hc
          exact hl (ContinuousLinearMap.ext fun x => by rw [hx x]; simp [hc])
        filter_upwards [eventually_cubic_ne_zero this] with ε hε
        convert hε using 1
        simp only [map_add, map_smul, smul_eq_mul]
        ring }
  have htile : S.tile = convexHull ℝ {a, v, b} := by
    ext x
    rw [mem_hull_iff]
    constructor
    · rintro ⟨h0, hs⟩
      rw [show S.height = aff η 0 from rfl, haff, add_zero] at h0
      have h₀ := hs 0
      have h₁ := hs 1
      have h₂ := hs 2
      simp [S, haff, -map_sub] at h₀ h₁ h₂
      exact ⟨_, _, h₀, h₁, by linarith, hpt x h0⟩
    · rintro ⟨s, t, hs, ht, hst, rfl⟩
      refine ⟨?_, fun k => ?_⟩
      · rw [show S.height = aff η 0 from rfl, haff, (hplane s t).2.2, add_zero]
      · fin_cases k <;>
          simp [S, haff, (hplane _ _).1, (hplane _ _).2.1] <;> linarith
  refine ⟨S, htile, ?_⟩
  ext x
  constructor
  · rintro ⟨ht, k, hk⟩
    rw [htile, mem_hull_iff] at ht
    obtain ⟨s, t, hs, hs', hst, rfl⟩ := ht
    fin_cases k <;> simp [S, haff, (hplane _ _).1, (hplane _ _).2.1] at hk
    · exact Or.inr ⟨1 - t, t, by linarith, hs', by ring, by simp [planePoint, hk]; module⟩
    · exact Or.inl (Or.inl ⟨1 - s, s, by linarith, hs, by ring, by simp [planePoint, hk]; module⟩)
    · exact Or.inl (Or.inr ⟨s, t, hs, hs', by linarith, by
        rw [planePoint, show t = 1 - s by linarith]; module⟩)
  · have key : ∀ s t k, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → S.side k (planePoint a v b s t) = 0 →
        planePoint a v b s t ∈ S.rim := fun s t k hs ht hst hk =>
      ⟨by rw [htile, mem_hull_iff]; exact ⟨s, t, hs, ht, hst, rfl⟩, k, hk⟩
    rintro ((⟨u, u', hu, hu', huu, rfl⟩ | ⟨u, u', hu, hu', huu, rfl⟩) |
      ⟨u, u', hu, hu', huu, rfl⟩)
    · rw [show u • a + u' • v = planePoint a v b u' 0 by
        rw [planePoint, show u = 1 - u' by linarith]; module]
      exact key _ _ 1 hu' le_rfl (by linarith) (by simp [S, haff, (hplane _ _).2.1])
    · rw [show u • v + u' • b = planePoint a v b u u' by
        rw [planePoint, show u' = 1 - u by linarith]; module]
      exact key _ _ 2 hu hu' (by linarith)
        (by simp [S, haff, (hplane _ _).1, (hplane _ _).2.1]; linarith)
    · rw [show u • a + u' • b = planePoint a v b 0 u' by
        rw [planePoint, show u = 1 - u' by linarith]; module]
      exact key _ _ 0 le_rfl hu' (by linarith) (by simp [S, haff, (hplane _ _).1])

variable {ι : Type*} {i : ι} {X X' : ι → Set (ℂ × ℝ)} {R : Set (ℂ × ℝ)} {a v b d : ℂ × ℝ}

/-- Distinct sides of a triangle that spans a plane meet only at their common end. -/
theorem side_inter (h : vol a v b d ≠ 0) :
    segment ℝ a v ∩ segment ℝ a b ⊆ {a} ∧ segment ℝ v b ∩ segment ℝ a b ⊆ {b} := by
  refine ⟨fun x ⟨⟨s, t, _, _, hst, h1⟩, ⟨s', t', _, _, hst', h2⟩⟩ => ?_,
    fun x ⟨⟨s, t, _, _, hst, h1⟩, ⟨s', t', _, _, hst', h2⟩⟩ => ?_⟩
  · have : planePoint a v b t 0 = planePoint a v b 0 t' := by
      rw [planePoint, planePoint]
      calc _ = s • a + t • v := by rw [show s = 1 - t by linarith]; module
        _ = s' • a + t' • b := h1.trans h2.symm
        _ = _ := by rw [show s' = 1 - t' by linarith]; module
    obtain ⟨rfl, -⟩ := planePoint_inj h this
    simp only [mem_singleton_iff, ← h1, zero_smul, add_zero]
    rw [show s = 1 by linarith, one_smul]
  · have : planePoint a v b s t = planePoint a v b 0 t' := by
      rw [planePoint, planePoint]
      calc _ = s • v + t • b := by rw [show t = 1 - s by linarith]; module
        _ = s' • a + t' • b := h1.trans h2.symm
        _ = _ := by rw [show s' = 1 - t' by linarith]; module
    obtain ⟨rfl, -⟩ := planePoint_inj h this
    simp only [mem_singleton_iff, ← h1, zero_smul, zero_add]
    rw [show t = 1 by linarith, one_smul]

/-- An open segment is the segment without its ends, for distinct ends. -/
theorem segment_sdiff {x y : ℂ × ℝ} (h : x ≠ y) :
    segment ℝ x y \ {x, y} = openSegment ℝ x y := by
  refine Set.Subset.antisymm (fun z hz => ?_) fun z hz => ⟨openSegment_subset_segment ℝ x y hz, ?_⟩
  · obtain ⟨hz, hne⟩ := hz
    rw [← insert_endpoints_openSegment] at hz
    rcases hz with h' | h' | h'
    exacts [absurd (Or.inl h') hne, absurd (Or.inr h') hne, h']
  · rintro (rfl | rfl)
    · exact h (left_mem_openSegment_iff.1 hz)
    · exact h (right_mem_openSegment_iff.1 hz)

/-- **Inserting the corner of a triangle is a move.** -/
theorem isMove_insert {S : Sweep (ℂ × ℝ)}
    (hrim : S.rim = segment ℝ a v ∪ segment ℝ v b ∪ segment ℝ a b) (h : vol a v b d ≠ 0)
    (hR : IsClosed R) (hclosed : ∀ j, j ≠ i → IsClosed (X j))
    (hX : X i = R ∪ segment ℝ a b) (hX' : X' i = R ∪ (segment ℝ a v ∪ segment ℝ v b))
    (heq : ∀ j, j ≠ i → X' j = X j) (hdisj : ∀ j, j ≠ i → Disjoint (X j) S.tile)
    (hab : Disjoint R (openSegment ℝ a b)) (hne : a ≠ b) : IsMove S i X X' := by
  obtain ⟨h1, h2⟩ := side_inter h
  have hs : ∀ x y : ℂ × ℝ, IsClosed (segment ℝ x y) := fun x y => by
    rw [← convexHull_pair]
    exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
  refine ⟨fun j => ?_, hX' ▸ hR.union ((hs a v).union (hs v b)), heq, hdisj, ?_, ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [hX]; exact hR.union (hs a b)
    · exact hclosed j hj
  · rw [hX, hX', hrim]
    rintro x ⟨hx | hx, hn⟩
    · exact absurd (Or.inl hx) hn
    · exact Or.inr hx
  · rw [hX, hX', hrim]
    rintro x ((hx | hx) | hx)
    exacts [Or.inr (Or.inr (Or.inl hx)), Or.inr (Or.inr (Or.inr hx)), Or.inl (Or.inr hx)]
  · have : S.rim \ X' i = openSegment ℝ a b := by
      rw [hrim, hX', ← segment_sdiff hne]
      refine Set.Subset.antisymm (fun x ⟨hx, hn⟩ => ⟨?_, ?_⟩) fun x ⟨hx, hn⟩ => ⟨Or.inr hx, ?_⟩
      · rcases hx with (hx | hx) | hx
        exacts [absurd (Or.inr (Or.inl hx)) hn, absurd (Or.inr (Or.inr hx)) hn, hx]
      · rintro (rfl | rfl)
        exacts [hn (Or.inr (Or.inl (left_mem_segment ℝ _ _))),
          hn (Or.inr (Or.inr (right_mem_segment ℝ _ _)))]
      · rintro (hR' | hav | hvb)
        · exact hab.le_bot ⟨hR', segment_sdiff hne ▸ ⟨hx, hn⟩⟩
        · exact hn (Or.inl (h1 ⟨hav, hx⟩))
        · exact hn (Or.inr (h2 ⟨hvb, hx⟩))
    rw [this]
    exact (convex_openSegment a b).isPreconnected

/-- **Deleting the corner of a triangle is a move.** -/
theorem isMove_delete {S : Sweep (ℂ × ℝ)}
    (hrim : S.rim = segment ℝ a v ∪ segment ℝ v b ∪ segment ℝ a b) (h : vol a v b d ≠ 0)
    (hR : IsClosed R) (hclosed : ∀ j, j ≠ i → IsClosed (X j))
    (hX : X i = R ∪ (segment ℝ a v ∪ segment ℝ v b)) (hX' : X' i = R ∪ segment ℝ a b)
    (heq : ∀ j, j ≠ i → X' j = X j) (hdisj : ∀ j, j ≠ i → Disjoint (X j) S.tile)
    (hav : Disjoint R (segment ℝ a v \ {a})) (hvb : Disjoint R (segment ℝ v b \ {b})) :
    IsMove S i X X' := by
  obtain ⟨h1, h2⟩ := side_inter h
  have hs : ∀ x y : ℂ × ℝ, IsClosed (segment ℝ x y) := fun x y => by
    rw [← convexHull_pair]
    exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)
  refine ⟨fun j => ?_, hX' ▸ hR.union (hs a b), heq, hdisj, ?_, ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; rw [hX]; exact hR.union ((hs a v).union (hs v b))
    · exact hclosed j hj
  · rw [hX, hX', hrim]
    rintro x ⟨hx | hx, hn⟩
    · exact absurd (Or.inl hx) hn
    · exact Or.inl hx
  · rw [hX, hX', hrim]
    rintro x (hx | hx)
    exacts [Or.inl (Or.inr hx), Or.inr (Or.inr hx)]
  · have hav' : a ≠ v := fun e => h (by subst e; simp only [vol]; ring)
    have hvb' : v ≠ b := fun e => h (by subst e; simp only [vol]; ring)
    have : S.rim \ X' i = (segment ℝ a v \ {a}) ∪ (segment ℝ v b \ {b}) := by
      rw [hrim, hX']
      refine Set.Subset.antisymm (fun x ⟨hx, hn⟩ => ?_) ?_
      · have hne : x ≠ a ∧ x ≠ b :=
          ⟨fun e => hn (Or.inr (e ▸ left_mem_segment ℝ a b)),
            fun e => hn (Or.inr (e ▸ right_mem_segment ℝ a b))⟩
        rcases hx with (hx | hx) | hx
        exacts [Or.inl ⟨hx, hne.1⟩, Or.inr ⟨hx, hne.2⟩, absurd (Or.inr hx) hn]
      · rintro x (⟨hx, hxa⟩ | ⟨hx, hxb⟩)
        · refine ⟨Or.inl (Or.inl hx), ?_⟩
          rintro (hR' | hab)
          exacts [hav.le_bot ⟨hR', hx, hxa⟩, hxa (h1 ⟨hx, hab⟩)]
        · refine ⟨Or.inl (Or.inr hx), ?_⟩
          rintro (hR' | hab)
          exacts [hvb.le_bot ⟨hR', hx, hxb⟩, hxb (h2 ⟨hx, hab⟩)]
    rw [this]
    have hpre : ∀ x y : ℂ × ℝ, x ≠ y → IsPreconnected (segment ℝ x y \ {x}) := fun x y hxy => by
      refine (convex_openSegment x y).isPreconnected.subset_closure (fun z hz => ?_) fun z hz => ?_
      · rw [← segment_sdiff hxy] at hz
        exact ⟨hz.1, fun e => hz.2 (Or.inl e)⟩
      · exact segment_subset_closure_openSegment hz.1
    refine (hpre a v hav').union v ⟨right_mem_segment ℝ a v, hav'.symm⟩
      ⟨left_mem_segment ℝ v b, hvb'⟩ ?_
    have := hpre b v hvb'.symm
    rwa [segment_symm ℝ b v] at this

end LinkHomotopy

end
