/-
The two sides of a closed surface as a pair of open sets; rooms cut out of one side.
-/
import Canon.Lemmas.Knot.SumPrinciple.SphereSides
import Canon.Lemmas.Knot.SumPrinciple.ThreeRooms

/-!
# Side pairs

A *side pair* of a set `S` of `ℝ³` (`Knot.IsSidePair S A B`) is a pair of disjoint connected open
sets `A`, `B` that cover the complement of `S` and have `S` in their closures: the two sides of a
closed surface.  A presented sphere has a side pair (`Knot.IsPresentedSphere.exists_isSidePair`).

## Main results

* `Knot.IsSidePair.subset_or_subset`: a connected set that misses the surface lies on one side.
* `Knot.IsSidePair.image_inter_halfSpaces`: in a chart that flattens the surface on a convex
  open set, the two halves of that set go to different sides.
* `Knot.IsSidePair.eventually_mem_of_chart`: a curve that crosses the surface in such a chart
  changes side.
* `Knot.IsSidePair.isThreeRooms`: two disjoint surfaces that lie, up to points of a first
  surface, on one side of it cut two rooms out of that side (`Knot.IsThreeRooms`).
-/

open Set Filter Topology

namespace Knot

variable {S S₁ S₂ A B WX WY A₁ B₁ A₂ B₂ Z : Set (EuclideanSpace ℝ (Fin 3))}

/-- The sets `A`, `B` are the *two sides* of the set `S`: they are open, connected and disjoint,
their union is the complement of `S`, and `S` lies in the closure of each of them. -/
structure IsSidePair (S A B : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The first side is open. -/
  isOpen_left : IsOpen A
  /-- The second side is open. -/
  isOpen_right : IsOpen B
  /-- The first side is connected. -/
  isPreconnected_left : IsPreconnected A
  /-- The second side is connected. -/
  isPreconnected_right : IsPreconnected B
  /-- The sides are disjoint. -/
  disjoint : Disjoint A B
  /-- The sides cover the complement of the surface. -/
  union_eq : A ∪ B = Sᶜ
  /-- The surface lies in the closure of the first side. -/
  subset_closure_left : S ⊆ closure A
  /-- The surface lies in the closure of the second side. -/
  subset_closure_right : S ⊆ closure B

/-- A presented sphere has two sides. -/
theorem IsPresentedSphere.exists_isSidePair (hS : IsPresentedSphere S) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 3)), IsSidePair S A B := by
  obtain ⟨A, B, hA, hB, hAc, hBc, hAB, hABS, hcA, hcB, -⟩ := hS.exists_sides
  exact ⟨A, B, hA, hB, hAc.isPreconnected, hBc.isPreconnected, hAB, hABS,
    hcA ▸ subset_union_right, hcB ▸ subset_union_right⟩

namespace IsSidePair

/-- The two sides in the other order. -/
theorem symm (h : IsSidePair S A B) : IsSidePair S B A :=
  ⟨h.isOpen_right, h.isOpen_left, h.isPreconnected_right, h.isPreconnected_left,
    h.disjoint.symm, by rw [union_comm]; exact h.union_eq, h.subset_closure_right,
    h.subset_closure_left⟩

/-- The first side misses the surface. -/
theorem disjoint_left (h : IsSidePair S A B) : Disjoint A S :=
  Set.disjoint_left.2 fun p hp hpS =>
    (h.union_eq ▸ (Or.inl hp : p ∈ A ∪ B) : p ∈ Sᶜ) hpS

/-- The second side misses the surface. -/
theorem disjoint_right (h : IsSidePair S A B) : Disjoint B S :=
  h.symm.disjoint_left

/-- A point off the surface lies on one of the two sides. -/
theorem mem_or_mem (h : IsSidePair S A B) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ S) :
    p ∈ A ∨ p ∈ B :=
  (h.union_eq ▸ (hp : p ∈ Sᶜ) : p ∈ A ∪ B)

/-- The closure of the first side consists of that side and of points of the surface. -/
theorem closure_left_subset (h : IsSidePair S A B) : closure A ⊆ A ∪ S := by
  intro p hp
  by_contra hcon
  rw [mem_union, not_or] at hcon
  rcases h.mem_or_mem hcon.2 with hA | hB
  · exact hcon.1 hA
  · exact Set.disjoint_left.1 (h.disjoint.closure_left h.isOpen_right) hp hB

/-- The closure of the second side consists of that side and of points of the surface. -/
theorem closure_right_subset (h : IsSidePair S A B) : closure B ⊆ B ∪ S :=
  h.symm.closure_left_subset

/-- A connected set that misses the surface lies on one side. -/
theorem subset_or_subset (h : IsSidePair S A B) (hZ : IsPreconnected Z) (hZS : Disjoint Z S) :
    Z ⊆ A ∨ Z ⊆ B :=
  hZ.subset_or_subset h.isOpen_left h.isOpen_right h.disjoint fun _ hp =>
    h.mem_or_mem (Set.disjoint_left.1 hZS hp)

/-- A connected set that misses the surface and meets the first side lies on the first side. -/
theorem subset_left_of_nonempty (h : IsSidePair S A B) (hZ : IsPreconnected Z)
    (hZS : Disjoint Z S) (hne : (Z ∩ A).Nonempty) : Z ⊆ A := by
  rcases h.subset_or_subset hZ hZS with hA | hB
  · exact hA
  · obtain ⟨p, hpZ, hpA⟩ := hne
    exact absurd (hB hpZ) (Set.disjoint_left.1 h.disjoint hpA)

/-- A connected set that misses the surface and meets the second side lies on the second
side. -/
theorem subset_right_of_nonempty (h : IsSidePair S A B) (hZ : IsPreconnected Z)
    (hZS : Disjoint Z S) (hne : (Z ∩ B).Nonempty) : Z ⊆ B :=
  h.symm.subset_left_of_nonempty hZ hZS hne

/-- The two sides can be named so that a given connected set off the surface lies on the
second. -/
theorem exists_subset_right (h : IsSidePair S A B) (hZ : IsPreconnected Z) (hZS : Disjoint Z S) :
    ∃ A' B' : Set (EuclideanSpace ℝ (Fin 3)), IsSidePair S A' B' ∧ Z ⊆ B' := by
  rcases h.subset_or_subset hZ hZS with hA | hB
  · exact ⟨B, A, h.symm, hA⟩
  · exact ⟨A, B, h, hB⟩

/-! ### Charts -/

/-- **The two halves of a flattening chart go to different sides.**  Let `τ` be a continuous
open map of `ℝ³` and `V` a convex open set on which the points that `τ` takes into `S` are those
of the plane `x = 0`, and which contains such a point.  Then `τ` takes the two halves of `V` to
different sides of `S`. -/
theorem image_inter_halfSpaces (h : IsSidePair S A B)
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : Continuous τ)
    (hτo : IsOpenMap τ) {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V)
    (hVc : Convex ℝ V) (hτS : ∀ x ∈ V, τ x ∈ S ↔ x 0 = 0)
    {c : EuclideanSpace ℝ (Fin 3)} (hcV : c ∈ V) (hc : c 0 = 0) :
    (τ '' (V ∩ {x | x 0 < 0}) ⊆ A ∧ τ '' (V ∩ {x | 0 < x 0}) ⊆ B) ∨
      (τ '' (V ∩ {x | x 0 < 0}) ⊆ B ∧ τ '' (V ∩ {x | 0 < x 0}) ⊆ A) := by
  have hlin : IsLinearMap ℝ fun x : EuclideanSpace ℝ (Fin 3) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).toLinearMap.isLinear
  have hneg : IsPreconnected (τ '' (V ∩ {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0})) :=
    ((hVc.inter (convex_halfSpace_lt hlin 0)).isPreconnected).image _ hτ.continuousOn
  have hpos : IsPreconnected (τ '' (V ∩ {x : EuclideanSpace ℝ (Fin 3) | 0 < x 0})) :=
    ((hVc.inter (convex_halfSpace_gt hlin 0)).isPreconnected).image _ hτ.continuousOn
  have hnegS : Disjoint (τ '' (V ∩ {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0})) S := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hxV, hx⟩, rfl⟩ hS
    exact (ne_of_lt hx) ((hτS x hxV).1 hS)
  have hposS : Disjoint (τ '' (V ∩ {x : EuclideanSpace ℝ (Fin 3) | 0 < x 0})) S := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hxV, hx⟩, rfl⟩ hS
    exact (ne_of_gt hx) ((hτS x hxV).1 hS)
  -- the two halves cannot go to the same side `P` when `S` lies in the closure of `Q`
  have key : ∀ P Q : Set (EuclideanSpace ℝ (Fin 3)), IsSidePair S P Q →
      τ '' (V ∩ {x | x 0 < 0}) ⊆ P → τ '' (V ∩ {x | 0 < x 0}) ⊆ P → False := by
    intro P Q hPQ h1 h2
    have h0 : τ c ∈ S := (hτS c hcV).2 hc
    obtain ⟨q, hqV, hqQ⟩ := mem_closure_iff.1 (hPQ.subset_closure_right h0) (τ '' V)
      (hτo V hV) ⟨c, hcV, rfl⟩
    obtain ⟨y, hyV, rfl⟩ := hqV
    have hy0 : y 0 ≠ 0 := fun h =>
      Set.disjoint_left.1 hPQ.disjoint_right hqQ ((hτS y hyV).2 h)
    rcases lt_or_gt_of_ne hy0 with hy | hy
    · exact Set.disjoint_left.1 hPQ.disjoint (h1 ⟨y, ⟨hyV, hy⟩, rfl⟩) hqQ
    · exact Set.disjoint_left.1 hPQ.disjoint (h2 ⟨y, ⟨hyV, hy⟩, rfl⟩) hqQ
  rcases h.subset_or_subset hneg hnegS with h1 | h1 <;>
    rcases h.subset_or_subset hpos hposS with h2 | h2
  · exact (key A B h h1 h2).elim
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact (key B A h.symm h1 h2).elim

/-- **A curve that crosses the surface in a chart changes side.**  Let `τ` be a continuous open
map of `ℝ³` under which the points of a surface `S'` correspond to the plane `x = 0`, let `S`
agree with `S'` on an open set `O`, and let `c` be a curve that is continuous at `t₀` and meets
the plane there, with `τ (c t₀) ∈ O`.  If `c` is on opposite sides of the plane along two
filters `l₁`, `l₂` that converge to `t₀`, and `τ ∘ c` is on the side `B` of `S` along `l₁`, then
it is on the side `A` along `l₂`. -/
theorem eventually_mem_of_chart (h : IsSidePair S A B)
    {S' O : Set (EuclideanSpace ℝ (Fin 3))}
    {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hτ : Continuous τ)
    (hτo : IsOpenMap τ) (hτS : ∀ x, τ x ∈ S' ↔ x 0 = 0) (hO : IsOpen O)
    (hSO : ∀ p ∈ O, p ∈ S ↔ p ∈ S') {c : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hc : ContinuousAt c t₀) (hc0 : c t₀ 0 = 0) (hcO : τ (c t₀) ∈ O) {l₁ l₂ : Filter ℝ}
    [l₁.NeBot] (hl₁ : l₁ ≤ 𝓝 t₀) (hl₂ : l₂ ≤ 𝓝 t₀)
    (hopp : ∀ᶠ t in l₁, ∀ᶠ t' in l₂, c t 0 * c t' 0 < 0)
    (hB : ∀ᶠ t in l₁, τ (c t) ∈ B) : ∀ᶠ t in l₂, τ (c t) ∈ A := by
  -- a ball around `c t₀` that `τ` takes into `O`
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.preimage hτ) (c t₀) hcO
  have hV : ∀ x ∈ Metric.ball (c t₀) r, τ x ∈ S ↔ x 0 = 0 := fun x hx =>
    (hSO _ (hrO hx)).trans (hτS x)
  have hmem : ∀ᶠ t in 𝓝 t₀, c t ∈ Metric.ball (c t₀) r :=
    hc (Metric.ball_mem_nhds _ hr)
  obtain ⟨t, ⟨ht, htB⟩, htV⟩ := ((hopp.and hB).and (hl₁ hmem)).exists
  have halves := h.image_inter_halfSpaces hτ hτo Metric.isOpen_ball (convex_ball _ _) hV
    (Metric.mem_ball_self hr) hc0
  filter_upwards [ht, hl₂ hmem] with t' ht' ht'V
  have hne : c t 0 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at ht'
    exact lt_irrefl _ ht'
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos' : 0 < c t' 0 := by
      by_contra hcon
      exact absurd ht' (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos hneg.le (not_lt.1 hcon)))
    rcases halves with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd htB (Set.disjoint_left.1 h.disjoint (h1 ⟨c t, ⟨htV, hneg⟩, rfl⟩))
    · exact h2 ⟨c t', ⟨ht'V, hpos'⟩, rfl⟩
  · have hneg' : c t' 0 < 0 := by
      by_contra hcon
      exact absurd ht' (not_lt.2 (mul_nonneg hpos.le (not_lt.1 hcon)))
    rcases halves with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1 ⟨c t', ⟨ht'V, hneg'⟩, rfl⟩
    · exact absurd htB (Set.disjoint_left.1 h.disjoint (h2 ⟨c t, ⟨htV, hpos⟩, rfl⟩))

/-! ### Rooms -/

/-- Let `W_Y` be the second side of `S` and let it lie on the second side `B₁` of a second
surface `S₁`.  Then the points of `S` off `S₁` lie in `B₁`. -/
theorem mem_right_of_mem (h : IsSidePair S WX WY) (h₁ : IsSidePair S₁ A₁ B₁) (hB₁ : WY ⊆ B₁)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ S) (hp₁ : p ∉ S₁) : p ∈ B₁ := by
  have h1 : p ∈ closure B₁ := closure_mono hB₁ (h.subset_closure_right hp)
  rcases h₁.closure_right_subset h1 with hB | hS
  · exact hB
  · exact absurd hS hp₁

/-- Let `W_Y` be the second side of `S` and let it lie on the second side `B₁` of a second
surface `S₁`.  Then a connected set that misses `S₁` and meets `S` lies in `B₁`. -/
theorem subset_right_of_inter_nonempty (h : IsSidePair S WX WY) (h₁ : IsSidePair S₁ A₁ B₁)
    (hB₁ : WY ⊆ B₁) (hZ : IsPreconnected Z) (hZ₁ : Disjoint Z S₁) (hne : (Z ∩ S).Nonempty) :
    Z ⊆ B₁ := by
  obtain ⟨p, hpZ, hpS⟩ := hne
  exact h₁.subset_right_of_nonempty hZ hZ₁
    ⟨p, hpZ, h.mem_right_of_mem h₁ hB₁ hpS (Set.disjoint_left.1 hZ₁ hpZ)⟩

/-- Let `W_Y` be the second side of `S` and let it lie on the second side `B₁` of a second
surface `S₁`.  Then the first side of `S₁` lies on the first side of `S`. -/
theorem left_subset_left (h : IsSidePair S WX WY) (h₁ : IsSidePair S₁ A₁ B₁) (hB₁ : WY ⊆ B₁) :
    A₁ ⊆ WX := by
  intro p hp
  have hpS : p ∉ S := fun hS => by
    obtain ⟨q, hqA, hqY⟩ := mem_closure_iff.1 (h.subset_closure_right hS) A₁ h₁.isOpen_left hp
    exact Set.disjoint_left.1 h₁.disjoint hqA (hB₁ hqY)
  rcases h.mem_or_mem hpS with hX | hY
  · exact hX
  · exact absurd (hB₁ hY) (Set.disjoint_left.1 h₁.disjoint hp)

/-- **Rooms from side pairs.**  Let `S₁` and `S₂` be disjoint connected surfaces, each of which
has a point on a surface `S`, and let the second side `W_Y` of `S` lie on the second sides `B₁`,
`B₂` of both.  Then the first sides `A₁`, `A₂` are rooms in the first side of `S`. -/
theorem isThreeRooms (h : IsSidePair S WX WY) (h₁ : IsSidePair S₁ A₁ B₁)
    (h₂ : IsSidePair S₂ A₂ B₂) (hS₁ : IsPreconnected S₁) (hS₂ : IsPreconnected S₂)
    (h12 : Disjoint S₁ S₂) (hne₁ : (S₁ ∩ S).Nonempty) (hne₂ : (S₂ ∩ S).Nonempty)
    (hB₁ : WY ⊆ B₁) (hB₂ : WY ⊆ B₂) : IsThreeRooms WX WY A₁ B₁ A₂ B₂ := by
  have hS₂B₁ : S₂ ⊆ B₁ := h.subset_right_of_inter_nonempty h₁ hB₁ hS₂ h12.symm hne₂
  have hS₁B₂ : S₁ ⊆ B₂ := h.subset_right_of_inter_nonempty h₂ hB₂ hS₁ h12 hne₁
  -- a room does not contain the other room
  have key : ∀ {T T' P Q P' Q' : Set (EuclideanSpace ℝ (Fin 3))}, IsSidePair T P Q →
      IsSidePair T' P' Q' → T ⊆ Q' → T' ⊆ Q → T.Nonempty → P ⊆ Q' := by
    intro T T' P Q P' Q' hT hT' hTQ' hT'Q hTne
    have hPT' : Disjoint P T' :=
      Set.disjoint_left.2 fun p hpP hpT' => Set.disjoint_left.1 hT.disjoint hpP (hT'Q hpT')
    rcases hT'.subset_or_subset hT.isPreconnected_left hPT' with hP | hQ
    · obtain ⟨q, hq⟩ := hTne
      have hq' : q ∈ closure P' := closure_mono hP (hT.subset_closure_left hq)
      rcases hT'.closure_left_subset hq' with hqP' | hqT'
      · exact absurd (hTQ' hq) (Set.disjoint_left.1 hT'.disjoint hqP')
      · exact absurd hqT' (Set.disjoint_left.1 hT'.disjoint_right (hTQ' hq))
    · exact hQ
  exact ⟨h.disjoint, h₁.disjoint, h₂.disjoint, h.left_subset_left h₁ hB₁,
    h.left_subset_left h₂ hB₂, key h₁ h₂ hS₁B₂ hS₂B₁ (hne₁.mono inter_subset_left),
    key h₂ h₁ hS₂B₁ hS₁B₂ (hne₂.mono inter_subset_left), hB₁, hB₂⟩

end IsSidePair

end Knot
