/-
The branches of a system of curves near one of its double points.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.AxisChart
import Canon.Lemmas.FurtherTheory.RogerYang.Diagram
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Ball

/-!
# Branches at a double point

Near a point that a system of closed curves and arcs passes exactly twice there are only the two
branches through it.  If they are transversal, a small box of the surface carries them as its two
axes.

## Main results

* `FurtherTheory.RogerYang.exists_nhds_branch`: the branches near a double point.
* `FurtherTheory.RogerYang.exists_isCrossingBox`: the box at a transversal double point.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel Skein.RogerYang Skein.RogerYang.Poisson

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n m : ℕ} {K : Fin n ⊕ Fin m → ℝ → Sbar}

/-- The curves are continuous on their domains. -/
theorem IsShadow.continuousOn (hK : IsShadow V K) (κ : Fin n ⊕ Fin m) :
    ContinuousOn (K κ) (coreDom (n := n) (m := m) κ) := by
  rcases κ with i | j
  · exact (hK.contMDiff i).continuous.continuousOn
  · exact (hK.arcs.contMDiffOn j).continuousOn

/-- Parameters of one point of the curves have one image. -/
theorem IsShadow.eq_of_sameParam (hK : IsShadow V K) {κ κ' : Fin n ⊕ Fin m} {t t' : ℝ}
    (h : SameParam κ κ' t t') : K κ t = K κ' t' := by
  obtain ⟨rfl, rfl | ⟨hk, z, rfl⟩⟩ := h
  · rfl
  · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
    simpa using ((hK.periodic i).int_mul z t).symm

/-- The parameters near a given one, modulo the period, form an open set. -/
theorem isOpen_setOf_sameParam (κ κ₁ : Fin n ⊕ Fin m) (s₁ ρ : ℝ) :
    IsOpen {t : ℝ | ∃ a : ℝ, |a| < ρ ∧ SameParam κ κ₁ t (s₁ + a)} := by
  have h : {t : ℝ | ∃ a : ℝ, |a| < ρ ∧ SameParam κ κ₁ t (s₁ + a)} =
      ⋃ z ∈ {z : ℤ | κ = κ₁ ∧ (z = 0 ∨ κ.isLeft)}, {t : ℝ | |t + z - s₁| < ρ} := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, SameParam]
    constructor
    · rintro ⟨a, ha, rfl, rfl | ⟨hk, z, hz⟩⟩
      · exact ⟨0, ⟨rfl, .inl rfl⟩, by simpa using ha⟩
      · exact ⟨z, ⟨rfl, .inr hk⟩, by rw [← hz]; simpa using ha⟩
    · rintro ⟨z, ⟨rfl, rfl | hk⟩, ht⟩
      · exact ⟨t - s₁, by simpa using ht, rfl, .inl (by ring)⟩
      · exact ⟨t + z - s₁, ht, rfl, .inr ⟨hk, z, by ring⟩⟩
  rw [h]
  exact isOpen_biUnion fun z _ => isOpen_lt (by fun_prop) continuous_const

/-- **The branches near a double point.** -/
theorem exists_nhds_branch [T2Space Sbar] (hK : IsShadow V K) {κ₁ κ₂ : Fin n ⊕ Fin m}
    {s₁ s₂ : ℝ} {x : Sbar}
    (honly : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, K κ t = x →
      SameParam κ κ₁ t s₁ ∨ SameParam κ κ₂ t s₂) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W ∈ 𝓝 x, ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, K κ t ∈ W →
      (∃ a : ℝ, |a| < ρ ∧ SameParam κ κ₁ t (s₁ + a)) ∨
        ∃ b : ℝ, |b| < ρ ∧ SameParam κ κ₂ t (s₂ + b) := by
  let O : Fin n ⊕ Fin m → Set ℝ := fun κ => {t | ∃ a : ℝ, |a| < ρ ∧ SameParam κ κ₁ t (s₁ + a)} ∪
    {t | ∃ b : ℝ, |b| < ρ ∧ SameParam κ κ₂ t (s₂ + b)}
  have hO : ∀ κ, IsOpen (O κ) := fun κ =>
    (isOpen_setOf_sameParam κ κ₁ s₁ ρ).union (isOpen_setOf_sameParam κ κ₂ s₂ ρ)
  have hdom : ∀ κ, Icc (0 : ℝ) 1 ⊆ coreDom (n := n) (m := m) κ := fun κ => by
    cases κ <;> simp
  have hC : ∀ κ, IsClosed (K κ '' (Icc 0 1 \ O κ)) := fun κ =>
    ((isCompact_Icc.diff (hO κ)).image_of_continuousOn
      ((hK.continuousOn κ).mono (sdiff_subset.trans (hdom κ)))).isClosed
  refine ⟨⋂ κ, (K κ '' (Icc 0 1 \ O κ))ᶜ,
    (isOpen_iInter_of_finite fun κ => (hC κ).isOpen_compl).mem_nhds (mem_iInter.2 fun κ => ?_),
    fun κ t ht hW => ?_⟩
  · rintro ⟨t, ⟨ht, hne⟩, e⟩
    rcases honly κ t (hdom κ ht) e with h | h
    · exact hne (.inl ⟨0, by simpa using hρ, by simpa using h⟩)
    · exact hne (.inr ⟨0, by simpa using hρ, by simpa using h⟩)
  have key : ∀ t' ∈ Icc (0 : ℝ) 1, K κ t' = K κ t → t' ∈ O κ := fun t' ht' e => by
    by_contra hne
    exact mem_iInter.1 hW κ ⟨t', ⟨ht', hne⟩, e⟩
  rcases κ with i | j
  · have h1 := key (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ (by
      rw [Int.fract]
      simpa using (hK.periodic i).sub_int_mul_eq (x := t) ⌊t⌋)
    have hz : ∀ {κ' : Fin n ⊕ Fin m} {s : ℝ},
        SameParam (n := n) (m := m) (.inl i) κ' (Int.fract t) s →
          SameParam (n := n) (m := m) (.inl i) κ' t s := by
      rintro κ' s ⟨rfl, rfl | ⟨-, z, rfl⟩⟩
      · exact ⟨rfl, .inr ⟨rfl, -⌊t⌋, by rw [Int.fract]; push_cast; ring⟩⟩
      · exact ⟨rfl, .inr ⟨rfl, z - ⌊t⌋, by rw [Int.fract]; push_cast; ring⟩⟩
    rcases h1 with ⟨a, ha, h1⟩ | ⟨a, ha, h1⟩
    · exact .inl ⟨a, ha, hz h1⟩
    · exact .inr ⟨a, ha, hz h1⟩
  · exact key t ht rfl

/-- Away from the punctures the parameters near a given one belong to the curve. -/
theorem IsShadow.coreDom_mem_nhds (hK : IsShadow V K) {κ : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) κ) (hV : K κ s ∉ V) :
    coreDom (n := n) (m := m) κ ∈ 𝓝 s := by
  rcases κ with i | j
  · exact univ_mem
  · have h := (hK.arcs.mem_iff j s hs).not.1 hV
    rw [not_or] at h
    exact Icc_mem_nhds (hs.1.lt_of_ne (Ne.symm h.1)) (hs.2.lt_of_ne h.2)

/-- Inside their domains the curves are smooth. -/
theorem IsShadow.contMDiffAt (hK : IsShadow V K) {κ : Fin n ⊕ Fin m} {s : ℝ}
    (hs : coreDom (n := n) (m := m) κ ∈ 𝓝 s) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (K κ) s := by
  rcases κ with i | j
  · exact hK.contMDiff i s
  · exact (hK.arcs.contMDiffOn j).contMDiffAt hs

/-- A square of a chart of the surface that two branches of the curves cross as its axes and that
no other branch meets. -/
structure IsCrossingBox (V : Set Sbar) (K : Fin n ⊕ Fin m → ℝ → Sbar) (κ₁ κ₂ : Fin n ⊕ Fin m)
    (s₁ s₂ : ℝ) (x : Sbar) (χ : OpenPartialHomeomorph Sbar ℂ) (ε : ℝ) : Prop where
  chart : Straighten.IsEndChart (insert x V) χ x
  notMem : x ∉ V
  pos : 0 < ε
  mem_target : ∀ z : ℂ, |z.re| ≤ 3 * ε → |z.im| ≤ 3 * ε → z ∈ χ.target
  dom₁ : ∀ a : ℝ, |a| ≤ 5 * ε → coreDom (n := n) (m := m) κ₁ ∈ 𝓝 (s₁ + a)
  dom₂ : ∀ b : ℝ, |b| ≤ 5 * ε → coreDom (n := n) (m := m) κ₂ ∈ 𝓝 (s₂ + b)
  eq₁ : ∀ a : ℝ, |a| ≤ 3 * ε → χ.symm a = K κ₁ (s₁ + a)
  eq₂ : ∀ b : ℝ, |b| ≤ 3 * ε → χ.symm (b * Complex.I) = K κ₂ (s₂ + b)
  only : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, ∀ z : ℂ, |z.re| ≤ 3 * ε → |z.im| ≤ 3 * ε →
    K κ t = χ.symm z → (z.im = 0 ∧ SameParam κ κ₁ t (s₁ + z.re)) ∨
      (z.re = 0 ∧ SameParam κ κ₂ t (s₂ + z.im))

/-- **The box at a transversal double point.** -/
theorem exists_isCrossingBox [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (hV : V.Finite)
    (hK : IsShadow V K) {κ₁ κ₂ : Fin n ⊕ Fin m} {s₁ s₂ : ℝ} {x : Sbar} (hx : x ∉ V)
    (hs₁ : s₁ ∈ coreDom (n := n) (m := m) κ₁) (hs₂ : s₂ ∈ coreDom (n := n) (m := m) κ₂)
    (e₁ : K κ₁ s₁ = x) (e₂ : K κ₂ s₂ = x)
    (hli : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (K κ₁) s₁ (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (K κ₂) s₂ (1 : ℝ) : EuclideanSpace ℝ (Fin 2))])
    (honly : ∀ κ, ∀ t ∈ coreDom (n := n) (m := m) κ, K κ t = x →
      SameParam κ κ₁ t s₁ ∨ SameParam κ κ₂ t s₂) :
    ∃ (χ : OpenPartialHomeomorph Sbar ℂ) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ ε ∈ Ioc 0 ε₀, IsCrossingBox V K κ₁ κ₂ s₁ s₂ x χ ε := by
  have d₁ := hK.coreDom_mem_nhds hs₁ (e₁ ▸ hx)
  have d₂ := hK.coreDom_mem_nhds hs₂ (e₂ ▸ hx)
  have hcl : IsClosed (insert x V \ {x}) := ((hV.insert x).subset sdiff_subset).isClosed
  obtain ⟨χ₀, hχ₀⟩ := Straighten.exists_isEndChart x hcl
  obtain ⟨χ, hχ, ρ₁, hρ₁, haxes⟩ := exists_axisChart hχ₀ e₁ e₂
    ((eventually_mem_nhds_iff.2 d₁).mono fun t ht => hK.contMDiffAt ht)
    ((eventually_mem_nhds_iff.2 d₂).mono fun t ht => hK.contMDiffAt ht) hli
  have hnear : ∀ {κ : Fin n ⊕ Fin m} {s : ℝ}, coreDom (n := n) (m := m) κ ∈ 𝓝 s →
      ∃ ρ > 0, ∀ a : ℝ, |a| < ρ → coreDom (n := n) (m := m) κ ∈ 𝓝 (s + a) := fun {κ s} h => by
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_mem_nhds_iff.2 h)
    exact ⟨ρ, hρ, fun a ha => hb (by simpa [Real.dist_eq] using ha)⟩
  obtain ⟨ρ₂, hρ₂, n₁⟩ := hnear d₁
  obtain ⟨ρ₃, hρ₃, n₂⟩ := hnear d₂
  obtain ⟨W, hW, hbr⟩ := exists_nhds_branch hK honly hρ₁
  -- the small squares lie in the neighbourhood
  have h0 : (0 : ℂ) ∈ χ.target := hχ.map_self ▸ χ.map_source hχ.mem_source
  have hx0 : χ.symm 0 = x := hχ.map_self ▸ χ.left_inv hχ.mem_source
  obtain ⟨ρ₄, hρ₄, hball⟩ := Metric.eventually_nhds_iff.1 ((χ.open_target.eventually_mem h0).and
    ((χ.continuousAt_symm h0).eventually (hx0.symm ▸ hW)))
  refine ⟨χ, min (min ρ₁ ρ₂) (min ρ₃ ρ₄) / 7, by positivity, fun ε hε => ?_⟩
  obtain ⟨l₁, l₂, l₃, l₄⟩ : 7 * ε ≤ ρ₁ ∧ 7 * ε ≤ ρ₂ ∧ 7 * ε ≤ ρ₃ ∧ 7 * ε ≤ ρ₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith [hε.2, min_le_left (min ρ₁ ρ₂) (min ρ₃ ρ₄), min_le_right (min ρ₁ ρ₂) (min ρ₃ ρ₄),
      min_le_left ρ₁ ρ₂, min_le_right ρ₁ ρ₂, min_le_left ρ₃ ρ₄, min_le_right ρ₃ ρ₄]
  have hε0 := hε.1
  have hsq : ∀ z : ℂ, |z.re| ≤ 3 * ε → |z.im| ≤ 3 * ε → z ∈ χ.target ∧ χ.symm z ∈ W :=
    fun z h1 h2 => hball (by
      rw [dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im z).trans_lt (by linarith))
  refine ⟨hχ, hx, hε0, fun z h1 h2 => (hsq z h1 h2).1, fun a ha => n₁ a (by linarith),
    fun b hb => n₂ b (by linarith), fun a ha => (haxes a (by linarith)).1.2,
    fun b hb => (haxes b (by linarith)).2.2, fun κ t ht z h1 h2 e => ?_⟩
  obtain ⟨hz, hzW⟩ := hsq z h1 h2
  rcases hbr κ t ht (e ▸ hzW) with ⟨a, ha, hs⟩ | ⟨b, hb, hs⟩
  · obtain ⟨⟨g1, g2⟩, -⟩ := haxes a ha
    have : z = a := χ.symm.injOn hz g1 (by rw [← e, hK.eq_of_sameParam hs, g2])
    exact .inl ⟨by simp [this], by simpa [this] using hs⟩
  · obtain ⟨-, g1, g2⟩ := haxes b hb
    have : z = b * Complex.I := χ.symm.injOn hz g1 (by rw [← e, hK.eq_of_sameParam hs, g2])
    exact .inr ⟨by simp [this], by simpa [this] using hs⟩

end FurtherTheory.RogerYang
