/-
A band sum is the union of the two knots with the free edges of the band in place of the others.
-/
import Canon.Lemmas.Checks.MarkedSurface.LocalPicture
import Canon.Lemmas.Jordan.CurveInDisc
import Canon.Lemmas.Kirby.BandSumChart
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.MarkedSurface.ArcCurve.Push
import Canon.Lemmas.MarkedSurface.DiskTangle.LoopCrossed
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Rectangle

/-!
# The two arcs of a band sum

The band sum of two knots along a band `b` is usually written as
`K₁ ∪ K₂ ∖ b ({0, 1} × (0, 1)) ∪ b ([0, 1] × {0, 1})`, with rounded corners: the two edges of the
band on the knots give way to the two free edges.  The knots `K` with `Kirby.IsBandSum b K₁ K₂ K`
are those of this shape, where rounding replaces a free edge by an arc across the band with the
same ends.

## Main results

* `Kirby.isBandSum_iff_exists_arcs`: the comparison, in every manifold.
* `Jordan.IsJordanCurve.isArc_sdiff_subarc`: what an arc leaves of a simple closed curve.
-/

open Set
open scoped Manifold ContDiff

/-- **The rest of a curve.**  What an arc of a simple closed curve leaves of the curve is, with the
ends of the arc, an arc with the same ends. -/
theorem Jordan.IsJordanCurve.isArc_sdiff_subarc {X : Type*} [TopologicalSpace X] [T2Space X]
    {J A : Set X} {p q : X} (hJ : IsJordanCurve J) (hA : IsArc A p q) (hAJ : A ⊆ J) :
    IsArc (J \ (A \ {p, q})) p q := by
  obtain ⟨B, C, hB, hC, rfl, hi⟩ :=
    hJ.exists_isArc_union_eq (hAJ hA.left_mem) (hAJ hA.right_mem) hA.ne
  have key : ∀ {B C : Set X}, B ∩ C = {p, q} → (B ∪ C) \ (B \ {p, q}) = C := by
    intro B C hi
    have hpq : ({p, q} : Set X) ⊆ C := hi ▸ inter_subset_right
    ext x
    refine ⟨fun ⟨hx, hx'⟩ => ?_, fun hx => ⟨.inr hx, fun hx' => hx'.2 (hi ▸ ⟨hx'.1, hx⟩)⟩⟩
    by_cases hp : x ∈ ({p, q} : Set X)
    · exact hpq hp
    · exact hx.resolve_left fun h => hx' ⟨h, hp⟩
  rcases hB.eq_or_eq_of_subset_union hC hi hA hAJ with rfl | rfl
  · rwa [key hi]
  · rwa [union_comm, key (by rw [inter_comm, hi])]

namespace Kirby

/-- Disjoint arcs across a band do not join its opposite corners, even if they touch its free
edges. -/
theorem not_disjoint_of_diagonals {α β : Set (ℝ × ℝ)} (hα : Jordan.IsArc α (0, 0) (1, 1))
    (hα' : α ⊆ Ioo 0 1 ×ˢ Icc 0 1 ∪ {(0, 0), (1, 1)}) (hβ : Jordan.IsArc β (1, 0) (0, 1))
    (hβ' : β ⊆ Ioo 0 1 ×ˢ Icc 0 1 ∪ {(1, 0), (0, 1)}) : ¬ Disjoint α β := by
  -- the band is mapped to a square standing on a corner, its free edges bent inwards
  set h : ℝ × ℝ → ℝ := fun p => 1 / 2 + (p.2 - 1 / 2) * (1 - p.1 * (1 - p.1)) with hh
  set f : ℝ × ℝ → ℂ := fun p => ⟨p.1 + h p - 1, h p - p.1⟩ with hf
  have hpos : ∀ x : ℝ, 0 < 1 - x * (1 - x) := fun x => by nlinarith [sq_nonneg (x - 1 / 2)]
  have hfc : Continuous f := by
    have h1 : Continuous h := by fun_prop
    have h2 : f = fun p => ((p.1 + h p - 1 : ℝ) : ℂ) + ((h p - p.1 : ℝ) : ℂ) * Complex.I := by
      funext p
      apply Complex.ext <;> simp [hf]
    rw [h2]
    fun_prop
  have hfi : Function.Injective f := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp only [hf, hh] at e1 e2
    obtain rfl : x = x' := by linarith
    have e3 : (y - y') * (1 - x * (1 - x)) = 0 := by linarith
    rw [Prod.mk.injEq]
    exact ⟨rfl, by linarith [(mul_eq_zero.1 e3).resolve_right (hpos x).ne']⟩
  have hin : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |(f p).re| + |(f p).im| < 1 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have h0 : 0 < h (x, y) ∧ h (x, y) < 1 := by
      have := mul_pos hx.1 (sub_pos.2 hx.2)
      simp only [hh]
      constructor <;> nlinarith [hy.1, hy.2, hpos x]
    simp only [hf]
    rcases abs_cases (x + h (x, y) - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rcases abs_cases (h (x, y) - x) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e'] <;>
      linarith [hx.1, hx.2, h0.1, h0.2]
  intro hd
  have c1 : f (0, 0) = Complex.I ^ ((2 : Fin 4) : ℕ) := by
    apply Complex.ext <;> simp [hf, hh]
  have c2 : f (1, 1) = Complex.I ^ ((2 + 2 : Fin 4) : ℕ) := by
    apply Complex.ext <;> simp [hf, hh]
  have c3 : f (1, 0) = Complex.I ^ ((2 + 1 : Fin 4) : ℕ) := by
    apply Complex.ext <;> simp [hf, hh, pow_succ]
  have c4 : f (0, 1) = Complex.I ^ ((2 + 3 : Fin 4) : ℕ) := by
    apply Complex.ext <;> simp [hf, hh]
  refine Checks.MarkedSurface.not_disjoint_of_opposite (j := 2) (α := f '' α) (β := f '' β)
    ?_ ?_ ?_ ?_ ?_
  · rw [← c1, ← c2]
    exact hα.image hfc.continuousOn hfi.injOn
  · rw [← c1, ← c2]
    rintro _ ⟨p, hp, rfl⟩
    rcases hα' hp with hp | rfl | rfl
    exacts [.inl (hin p hp), .inr (.inl rfl), .inr (.inr rfl)]
  · rw [← c3, ← c4]
    exact hβ.image hfc.continuousOn hfi.injOn
  · rw [← c3, ← c4]
    rintro _ ⟨p, hp, rfl⟩
    rcases hβ' hp with hp | rfl | rfl
    exacts [.inl (hin p hp), .inr (.inl rfl), .inr (.inr rfl)]
  · exact (disjoint_image_iff hfi).2 hd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {b : ℝ × ℝ → M} {K₁ K₂ K : Knot.Link I M 1}

/-- The points of a knot form a simple closed curve. -/
theorem isJordanCurve_carrier (K : Knot.Link I M 1) : Jordan.IsJordanCurve K.carrier :=
  ⟨Manifold.circleDescent (K 0),
    (Manifold.contMDiff_circleDescent (K.contMDiff 0) (K.periodic 0)).continuous,
    Manifold.injective_circleDescent fun _ _ h => (K.injective h).2,
    by rw [Manifold.range_circleDescent (K.periodic 0), carrier_knot]⟩

/-- A knot that meets an embedded square in one of its edges is, off the open edge, an arc between
the ends of the edge. -/
theorem isArc_carrier_diff_edge [T2Space M] (hb : Continuous b) (hi : InjOn b (Icc 0 1)) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hK : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∈ K.carrier ↔ p.1 = a) :
    Jordan.IsArc (K.carrier \ b '' ({a} ×ˢ Ioo 0 1)) (b (a, 0)) (b (a, 1)) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, (a, t) ∈ Icc (0 : ℝ × ℝ) 1 := fun t ht =>
    ⟨⟨ha.1, ht.1⟩, ha.2, ht.2⟩
  have hA : Jordan.IsArc ((fun t => b (a, t)) '' Icc 0 1) (b (a, 0)) (b (a, 1)) :=
    Jordan.IsArc.of_Icc (γ := fun t => b (a, t)) one_pos (by fun_prop) fun s hs t ht e =>
      congrArg Prod.snd (hi (hmem s hs) (hmem t ht) e)
  convert (isJordanCurve_carrier K).isArc_sdiff_subarc hA ?_ using 2
  · ext x
    constructor
    · rintro ⟨⟨_, t⟩, ⟨rfl, ht⟩, rfl⟩
      refine ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, ?_⟩
      have ht' := hmem t (Ioo_subset_Icc_self ht)
      rintro (e | e)
      · exact ht.1.ne' (congrArg Prod.snd (hi ht' (hmem 0 (by simp)) e))
      · exact ht.2.ne (congrArg Prod.snd (hi ht' (hmem 1 (by simp)) e))
    · rintro ⟨⟨t, ht, rfl⟩, hn⟩
      refine ⟨(a, t), ⟨rfl, lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · rintro rfl
        exact hn (.inl rfl)
      · rintro rfl
        exact hn (.inr rfl)
  · rintro _ ⟨t, ht, rfl⟩
    exact (hK _ (hmem t ht)).2 rfl

/-- **A band sum written out.**  The knot `K` is a band sum of the disjoint knots `K₁` and `K₂`
along the band `b` exactly when it arises from their union by the usual replacement: the two edges
`{0} × (0, 1)` and `{1} × (0, 1)` of the band on the knots are taken out, and the two free edges
`[0, 1] × {0}` and `[0, 1] × {1}` are put in.  As `K` is smooth the corners are rounded: in place of
the free edges there may be any two disjoint arcs `α` and `β` across the band with the same
ends. -/
theorem isBandSum_iff_exists_arcs :
    IsBandSum b K₁ K₂ K ↔ IsBand b K₁ K₂ ∧ Disjoint K₁.carrier K₂.carrier ∧
      ∃ α β : Set (ℝ × ℝ), Jordan.IsArc α (0, 0) (1, 0) ∧ Jordan.IsArc β (0, 1) (1, 1) ∧
        Disjoint α β ∧ α ∪ β ⊆ Ioo 0 1 ×ˢ Icc 0 1 ∪ {0, 1} ×ˢ {0, 1} ∧
        K.carrier = K₁.carrier \ b '' ({0} ×ˢ Ioo 0 1) ∪ K₂.carrier \ b '' ({1} ×ˢ Ioo 0 1) ∪
          b '' (α ∪ β) := by
  have := K.t2Space
  change _ ∧ _ ∧ _ ∧ K₁.carrier \ b '' ({0} ×ˢ Ioo 0 1) ⊆ _ ∧
    K₂.carrier \ b '' ({1} ×ˢ Ioo 0 1) ⊆ _ ∧ _ ↔ _
  set A₁ := K₁.carrier \ b '' ({0} ×ˢ Ioo 0 1) with hA₁
  set A₂ := K₂.carrier \ b '' ({1} ×ˢ Ioo 0 1) with hA₂
  refine and_congr_right fun hB => and_congr_right fun hdis => ?_
  obtain ⟨hbs, hi, -, hb₁, hb₂⟩ := hB
  have hbc := hbs.continuous
  have hc : ∀ x ∈ ({0, 1} : Set ℝ), ∀ y ∈ ({0, 1} : Set ℝ), (x, y) ∈ Icc (0 : ℝ × ℝ) 1 := by
    rintro x (rfl | rfl) y (rfl | rfl) <;> exact ⟨⟨by simp, by simp⟩, by simp, by simp⟩
  constructor
  · rintro ⟨hsub, h₁, h₂, hav⟩
    have arc₁ : Jordan.IsArc A₁ (b (0, 0)) (b (0, 1)) :=
      isArc_carrier_diff_edge hbc hi (by simp) hb₁
    have arc₂ : Jordan.IsArc A₂ (b (1, 0)) (b (1, 1)) :=
      isArc_carrier_diff_edge hbc hi (by simp) hb₂
    -- the sum meets the two knots in the two arcs off the edges of the band
    have hK₁ : ∀ x ∈ K.carrier, x ∈ K₁.carrier → x ∈ A₁ := fun x hx hx₁ =>
      ⟨hx₁, fun ⟨z, hz, e⟩ => disjoint_left.1 hav hx ⟨z, ⟨.inl hz.1, hz.2⟩, e⟩⟩
    have hK₂ : ∀ x ∈ K.carrier, x ∈ K₂.carrier → x ∈ A₂ := fun x hx hx₂ =>
      ⟨hx₂, fun ⟨z, hz, e⟩ => disjoint_left.1 hav hx ⟨z, ⟨.inr hz.1, hz.2⟩, e⟩⟩
    have hdis' : ∀ x ∈ A₂, x ∉ A₁ := fun x hx hx' => disjoint_left.1 hdis hx'.1 hx.1
    -- the rest of the sum is an arc that runs through the second of them
    obtain ⟨A₀, A₃, c, d, hcd, h₀, h₃, hun, hi₀, hi₃, hd⟩ :=
      Jordan.IsArc.exists_split_of_subset
        ((isJordanCurve_carrier K).isArc_sdiff_subarc arc₁ h₁) arc₂
        (fun x hx => ⟨h₂ hx, fun hx' => hdis' x hx hx'.1⟩) (fun h => hdis' _ h arc₁.left_mem)
        (fun h => hdis' _ h arc₁.right_mem)
    have hY : ∀ x ∈ A₀ ∪ A₂ ∪ A₃, x ∈ K.carrier ∧
        (x ∈ K₁.carrier → x ∈ ({b (0, 0), b (0, 1)} : Set M)) := fun x hx => by
      rw [hun] at hx
      exact ⟨hx.1, fun hx₁ => by_contra fun h => hx.2 ⟨hK₁ x hx.1 hx₁, h⟩⟩
    have hA₀ : ∀ x ∈ A₀, x ∈ K.carrier := fun x hx => (hY x (.inl (.inl hx))).1
    have hA₃ : ∀ x ∈ A₃, x ∈ K.carrier := fun x hx => (hY x (.inr hx)).1
    -- its two other parts run across the band
    have key : ∀ {C : Set M} {u v : ℝ × ℝ}, Jordan.IsArc C (b u) (b v) →
        u ∈ ({0} ×ˢ {0, 1} : Set (ℝ × ℝ)) → v ∈ ({1} ×ˢ {0, 1} : Set (ℝ × ℝ)) →
        C ⊆ K.carrier → (∀ x ∈ C, x ∈ K₁.carrier → x = b u) → (∀ x ∈ C, x ∈ A₂ → x = b v) →
        Jordan.IsArc (Icc 0 1 ∩ b ⁻¹' C) u v ∧
          Icc 0 1 ∩ b ⁻¹' C ⊆ Ioo 0 1 ×ˢ Icc 0 1 ∪ {u, v} ∧ b '' (Icc 0 1 ∩ b ⁻¹' C) = C := by
      intro C u v hC hu hv hCK hu' hv'
      have hum : u ∈ Icc (0 : ℝ × ℝ) 1 := hc _ (.inl hu.1) _ hu.2
      have hvm : v ∈ Icc (0 : ℝ × ℝ) 1 := hc _ (.inr hv.1) _ hv.2
      have hCb : C ⊆ b '' Icc 0 1 := fun x hx => by
        rcases hsub (hCK hx) with (h | h) | h
        · exact ⟨u, hum, (hu' x hx h).symm⟩
        · exact h
        · exact ⟨v, hvm, (hv' x hx (hK₂ x (hCK hx) h)).symm⟩
      refine ⟨hC.inter_preimage isCompact_Icc hbc.continuousOn hi hCb hum hvm rfl rfl, ?_, ?_⟩
      · rintro z ⟨hz, hzC⟩
        by_cases h0 : z.1 = 0
        · exact .inr (.inl (hi hz hum (hu' _ hzC ((hb₁ z hz).2 h0))))
        by_cases h1 : z.1 = 1
        · exact .inr (.inr (hi hz hvm (hv' _ hzC (hK₂ _ (hCK hzC) ((hb₂ z hz).2 h1)))))
        exact .inl ⟨⟨lt_of_le_of_ne hz.1.1 (Ne.symm h0), lt_of_le_of_ne hz.2.1 h1⟩, hz.1.2, hz.2.2⟩
      · rw [image_inter_preimage, inter_eq_right]
        exact hCb
    have hd₀ : ∀ x ∈ A₀, x ∈ K₁.carrier → x = b (0, 0) := fun x hx hx₁ =>
      ((hY x (.inl (.inl hx))).2 hx₁).resolve_right fun h =>
        disjoint_left.1 hd hx (h ▸ h₃.right_mem)
    have hd₃ : ∀ x ∈ A₃, x ∈ K₁.carrier → x = b (0, 1) := fun x hx hx₁ =>
      ((hY x (.inr hx)).2 hx₁).resolve_left fun h => disjoint_left.1 hd (h ▸ h₀.left_mem) hx
    have hc₀ : ∀ x ∈ A₀, x ∈ A₂ → x = c := fun x hx hx' => hi₀.subset ⟨hx, hx'⟩
    have hc₃ : ∀ x ∈ A₃, x ∈ A₂ → x = d := fun x hx hx' => hi₃.subset ⟨hx', hx⟩
    have hd' : Disjoint (Icc 0 1 ∩ b ⁻¹' A₀) (Icc 0 1 ∩ b ⁻¹' A₃) :=
      disjoint_left.2 fun z hz hz' => disjoint_left.1 hd hz.2 hz'.2
    have hK : K.carrier = A₁ ∪ A₂ ∪ (A₀ ∪ A₃) := by
      refine Subset.antisymm (fun x hx => ?_)
        (union_subset (union_subset h₁ h₂) (union_subset hA₀ hA₃))
      by_cases hx₁ : x ∈ A₁
      · exact .inl (.inl hx₁)
      · rcases (hun ▸ ⟨hx, fun h => hx₁ h.1⟩ : x ∈ A₀ ∪ A₂ ∪ A₃) with (h | h) | h
        exacts [.inr (.inl h), .inl (.inr h), .inr (.inr h)]
    have hcorner : ∀ u ∈ ({0, 1} ×ˢ {0, 1} : Set (ℝ × ℝ)), ∀ v ∈ ({0, 1} ×ˢ {0, 1} : Set (ℝ × ℝ)),
        ({u, v} : Set (ℝ × ℝ)) ⊆ {0, 1} ×ˢ {0, 1} := fun u hu v hv =>
      insert_subset hu (singleton_subset_iff.2 hv)
    obtain ⟨v, w, hvw, rfl, rfl⟩ : ∃ v w : ℝ × ℝ,
        (v = (1, 0) ∧ w = (1, 1) ∨ v = (1, 1) ∧ w = (1, 0)) ∧ b v = c ∧ b w = d := by
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨_, _, .inl ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨_, _, .inr ⟨rfl, rfl⟩, rfl, rfl⟩]
    have hv : v ∈ ({1} ×ˢ {0, 1} : Set (ℝ × ℝ)) ∧ w ∈ ({1} ×ˢ {0, 1} : Set (ℝ × ℝ)) := by
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    obtain ⟨k₁, k₂, k₃⟩ := key h₀ (by simp) hv.1 hA₀ hd₀ hc₀
    obtain ⟨l₁, l₂, l₃⟩ := key h₃.symm (by simp) hv.2 hA₃ hd₃ hc₃
    rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, k₁, l₁, hd', union_subset
        (k₂.trans (union_subset_union_right _ (hcorner _ (by simp) _ (by simp))))
        (l₂.trans (union_subset_union_right _ (hcorner _ (by simp) _ (by simp)))),
        by rw [image_union, k₃, l₃, hK]⟩
    · exact absurd hd' (not_disjoint_of_diagonals k₁ k₂ l₁.symm (by rwa [pair_comm]))
  · rintro ⟨α, β, -, -, -, hsub, hK⟩
    have hsub' : α ∪ β ⊆ Icc 0 1 := fun z hz => by
      rcases hsub hz with h | h
      · exact ⟨⟨h.1.1.le, h.2.1⟩, h.1.2.le, h.2.2⟩
      · exact hc _ h.1 _ h.2
    rw [hK]
    refine ⟨union_subset (union_subset (fun x hx => .inl (.inl hx.1)) fun x hx => .inr hx.1)
      ((image_mono hsub').trans fun x hx => .inl (.inr hx)), fun x hx => .inl (.inl hx),
      fun x hx => .inl (.inr hx), disjoint_left.2 ?_⟩
    rintro _ hx ⟨z, ⟨hz, hz'⟩, rfl⟩
    have hzm : z ∈ Icc (0 : ℝ × ℝ) 1 := by
      rcases hz with h | h <;> exact ⟨⟨by simp [h], hz'.1.le⟩, by simp [h], hz'.2.le⟩
    rcases hx with (hx | hx) | ⟨w, hw, e⟩
    · exact hx.2 ⟨z, ⟨(hb₁ z hzm).1 hx.1, hz'⟩, rfl⟩
    · exact hx.2 ⟨z, ⟨(hb₂ z hzm).1 hx.1, hz'⟩, rfl⟩
    · obtain rfl := hi (hsub' hw) hzm e
      rcases hsub hw with h | h
      · rcases hz with h0 | h0
        exacts [h.1.1.ne' h0, h.1.2.ne h0]
      · rcases h.2 with h0 | h0
        exacts [hz'.1.ne' h0, hz'.2.ne h0]

end Kirby
