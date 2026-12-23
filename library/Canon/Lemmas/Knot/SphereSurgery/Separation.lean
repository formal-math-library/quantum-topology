/-
The two pieces of a connected surface of rank zero after a compression.
-/
import Canon.Lemmas.Knot.SpanCompression
import Canon.Lemmas.Knot.SphereSurgery.Components

/-!
# A compression cuts a sphere in two

Let the compact set `F'` be a compression of the compact set `F` along a disc, in the product
coordinates of `Knot.exists_compression_levelSet`: inside an open union `U` of lines parallel to
the first axis, `F` is in the slab `|x - a| < ε` the cylinder `g = 0` over a plane curve which
bounds the disc `g ≤ 0` of the plane `x = a`, and `F'` is the zero set of `g + M β(x - a)` there,
`β` being a bump of half-width `δ < ε`; off the box `|x - a| ≤ δ`, `g ≤ 0` the two sets agree.
The part of `F'` in the box consists of two caps, one on each side of the plane, both copies of
the disc.

If every map from `F` to the circle is null, then `F'` is not connected: the map that winds once
around the circle along the band `|x - a| ≤ δ` of the cylinder and is constant elsewhere has a
logarithm, which is constant on the components of the rest of `F` and takes values that differ
by `2π` on the two rims of the band; so no connected subset of `F'` contains both caps.  If `F`
is connected, every component of `F'` contains a cap.  Hence a compressed sphere has exactly two
components, one through each cap, and each of them minus its cap is connected, since a collar
of the rim of the cap in the component is a connected piece of the cylinder.

## Main definitions

* `Knot.compressionBox`, `Knot.compressionCap`: the box and the two caps.
* `Knot.IsCompression F F' U g a ε δ M`: the set `F'` is the compression of `F`.

## Main statements

* `Knot.IsCompression.isConnected_cap`: the caps are connected.
* `Knot.IsCompression.not_isPreconnected`: the compression of a set all of whose maps to the
  circle are null is not connected.
* `Knot.IsCompression.exists_mem_cap_mem_connectedComponentIn`: every component of the
  compression of a connected set contains a cap.
* `Knot.IsCompression.isConnected_connectedComponentIn_diff`: the component of a cap minus the
  box is connected.
-/

open scoped Manifold ContDiff Topology
open Set Module

noncomputable section

namespace Knot

/-- The box of a compression: the part `|x - a| ≤ δ`, `g ≤ 0` of `U`. -/
def compressionBox (U : Set (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (a δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ U ∧ |p 0 - a| ≤ δ ∧ g p ≤ 0}

/-- The cap of a compression on the side `σ = ± 1` of the plane `x = a`: the graph
`g + M β(x - a) = 0` over the part `g ≤ 0` of the plane in `U`, with `0 ≤ σ (x - a) ≤ δ`. -/
def compressionCap (U : Set (EuclideanSpace ℝ (Fin 3))) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (a δ M σ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p ∈ U ∧ 0 ≤ σ * (p 0 - a) ∧ σ * (p 0 - a) ≤ δ ∧ g p ≤ 0 ∧
    g p + M * levelBump δ (p 0 - a) = 0}

/-- The set `F'` is the compression of the set `F` along the disc `g ≤ 0` of the plane `x = a`
in `U`, with a bump of half-width `δ` and factor `M`: `U` is an open union of lines parallel to
the first axis, `g` does not depend on the first coordinate, in the slab `|x - a| < ε` the set
`F` is the cylinder `g = 0` inside `U` and `F'` is the zero set of `g + M β(x - a)`, where
`M β(0)` exceeds `-g` on the disc, and off the box `|x - a| ≤ δ`, `g ≤ 0` of `U` the two sets
agree. -/
structure IsCompression (F F' U : Set (EuclideanSpace ℝ (Fin 3)))
    (g : EuclideanSpace ℝ (Fin 3) → ℝ) (a ε δ M : ℝ) : Prop where
  /-- The half-width of the bump is positive. -/
  pos : 0 < δ
  /-- The bump lives in the slab. -/
  lt : δ < ε
  /-- The factor of the bump is positive. -/
  factor_pos : 0 < M
  /-- The set `U` is open. -/
  isOpen : IsOpen U
  /-- The set `U` is a union of lines parallel to the first axis. -/
  mem_of_eq : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U
  /-- The function `g` does not depend on the first coordinate. -/
  apply_eq : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p
  /-- In the slab, inside `U`, the old set is the cylinder `g = 0`. -/
  mem_iff : ∀ p ∈ U, |p 0 - a| < ε → (p ∈ F ↔ g p = 0)
  /-- The bump at the plane exceeds `-g` on the disc. -/
  lt_bump : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → p 0 = a → g p ≤ 0 →
    -g p < M * levelBump δ 0
  /-- Off the box the two sets agree. -/
  mem_iff_of_notMem : ∀ p, p ∉ compressionBox U g a δ → (p ∈ F' ↔ p ∈ F)
  /-- In the slab, inside `U`, the new set is the zero set of `g + M β(x - a)`. -/
  mem_iff_of_mem : ∀ p ∈ U, |p 0 - a| < ε →
    (p ∈ F' ↔ g p + M * levelBump δ (p 0 - a) = 0)

/-- For a sign `σ = ± 1` and a number `t` with `0 ≤ σ t`, the absolute value of `t` is `σ t`. -/
theorem abs_eq_sign_mul {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : 0 ≤ σ * t) : |t| = σ * t := by
  rcases hσ with rfl | rfl
  · rw [one_mul] at h0 ⊢
    exact abs_of_nonneg h0
  · rw [neg_one_mul] at h0 ⊢
    exact abs_of_nonpos (by linarith)

/-- The part over an interval `I` of heights of a cylinder `g = 0` in a union `U` of lines
parallel to the first axis is preconnected when `I` and the section of the cylinder by the plane
`x = a` are. -/
theorem isPreconnected_cylinder {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hUinv : ∀ p q : EuclideanSpace ℝ (Fin 3), p ∈ U → q 1 = p 1 → q 2 = p 2 → q ∈ U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hginv : ∀ p q : EuclideanSpace ℝ (Fin 3), q 1 = p 1 → q 2 = p 2 → g q = g p) {a : ℝ}
    (hZ : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0})
    {I : Set ℝ} (hI : IsPreconnected I) :
    IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 - a ∈ I ∧ g p = 0} := by
  have hc : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      q.2 + q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by fun_prop
  have himg : {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 - a ∈ I ∧ g p = 0} =
      (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
        q.2 + q.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ''
        (I ×ˢ {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0}) := by
    ext p
    constructor
    · rintro ⟨hpU, hpI, hpg⟩
      refine ⟨(p 0 - a, p + (a - p 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)),
        ⟨hpI, ?_, ?_, ?_⟩, ?_⟩
      · exact hUinv p _ hpU (add_smul_single_apply_one p _) (add_smul_single_apply_two p _)
      · rw [add_smul_single_apply_zero]
        ring
      · rw [hginv p _ (add_smul_single_apply_one p _) (add_smul_single_apply_two p _)]
        exact hpg
      · change p + (a - p 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (p 0 - a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = p
        rw [add_assoc, ← add_smul]
        simp
    · rintro ⟨⟨t, k⟩, ⟨ht, hkU, hka, hkg⟩, rfl⟩
      refine ⟨hUinv k _ hkU (add_smul_single_apply_one k t) (add_smul_single_apply_two k t), ?_, ?_⟩
      · change (k + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 - a ∈ I
        rw [add_smul_single_apply_zero, hka, add_sub_cancel_left]
        exact ht
      · change g (k + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0
        rw [hginv k _ (add_smul_single_apply_one k t) (add_smul_single_apply_two k t)]
        exact hkg
  rw [himg]
  exact (hI.prod hZ).image _ hc.continuousOn

namespace IsCompression

variable {F F' U : Set (EuclideanSpace ℝ (Fin 3))} {g : EuclideanSpace ℝ (Fin 3) → ℝ}
  {a ε δ M σ : ℝ}

/-- The box lies in the slab. -/
theorem abs_lt_of_mem_box (h : IsCompression F F' U g a ε δ M) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ compressionBox U g a δ) : |p 0 - a| < ε :=
  lt_of_le_of_lt hp.2.1 h.lt

/-- The cap on the side `σ` is the part of the new set in the box on that side of the plane. -/
theorem mem_cap_iff (h : IsCompression F F' U g a ε δ M) (hσ : σ = 1 ∨ σ = -1)
    {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ compressionCap U g a δ M σ ↔
      p ∈ F' ∧ p ∈ compressionBox U g a δ ∧ 0 ≤ σ * (p 0 - a) := by
  constructor
  · rintro ⟨hpU, h0, h1, hpg, hh⟩
    have habs : |p 0 - a| ≤ δ := by rw [abs_eq_sign_mul hσ h0]; exact h1
    exact ⟨(h.mem_iff_of_mem p hpU (lt_of_le_of_lt habs h.lt)).2 hh, ⟨hpU, habs, hpg⟩, h0⟩
  · rintro ⟨hpF', ⟨hpU, habs, hpg⟩, h0⟩
    refine ⟨hpU, h0, ?_, hpg, (h.mem_iff_of_mem p hpU (lt_of_le_of_lt habs h.lt)).1 hpF'⟩
    rw [← abs_eq_sign_mul hσ h0]
    exact habs

/-- A point of the new set in the box lies in one of the two caps. -/
theorem mem_cap_of_mem_box (h : IsCompression F F' U g a ε δ M) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ F') (hb : p ∈ compressionBox U g a δ) :
    p ∈ compressionCap U g a δ M (-1) ∨ p ∈ compressionCap U g a δ M 1 := by
  rcases le_total (p 0) a with hle | hle
  · exact Or.inl ((h.mem_cap_iff (Or.inr rfl)).2 ⟨hp, hb, by linarith⟩)
  · exact Or.inr ((h.mem_cap_iff (Or.inl rfl)).2 ⟨hp, hb, by linarith⟩)

/-- A cap lies strictly on its side of the plane. -/
theorem sign_mul_pos_of_mem_cap (h : IsCompression F F' U g a ε δ M) (hσ : σ = 1 ∨ σ = -1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ compressionCap U g a δ M σ) :
    0 < σ * (p 0 - a) := by
  obtain ⟨hpU, h0, -, hpg, hh⟩ := hp
  refine lt_of_le_of_ne h0 fun h0' => ?_
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hpa : p 0 = a := by
    have := (mul_eq_zero.1 h0'.symm).resolve_left hσ0
    linarith
  rw [hpa, sub_self] at hh
  have := h.lt_bump p hpU hpa hpg
  linarith

/-- The two caps are disjoint. -/
theorem disjoint_cap (h : IsCompression F F' U g a ε δ M) :
    Disjoint (compressionCap U g a δ M (-1)) (compressionCap U g a δ M 1) := by
  rw [Set.disjoint_left]
  intro p hp hp'
  have h1 := h.sign_mul_pos_of_mem_cap (Or.inr rfl) hp
  have h2 := h.sign_mul_pos_of_mem_cap (Or.inl rfl) hp'
  linarith

/-- A point of a cap that lies on the old set lies on the rim of the cap. -/
theorem eq_of_mem_cap_of_mem (h : IsCompression F F' U g a ε δ M) (hσ : σ = 1 ∨ σ = -1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ compressionCap U g a δ M σ) (hpF : p ∈ F) :
    σ * (p 0 - a) = δ ∧ g p = 0 := by
  obtain ⟨hpU, h0, h1, hpg, hh⟩ := hp
  have habs : |p 0 - a| ≤ δ := by rw [abs_eq_sign_mul hσ h0]; exact h1
  have hg0 : g p = 0 := (h.mem_iff p hpU (lt_of_le_of_lt habs h.lt)).1 hpF
  rw [hg0, zero_add] at hh
  have hb0 : levelBump δ (p 0 - a) = 0 := (mul_eq_zero.1 hh).resolve_left h.factor_pos.ne'
  have hle : δ ≤ |p 0 - a| := (levelBump_eq_zero_iff h.pos).1 hb0
  rw [abs_eq_sign_mul hσ h0] at hle
  exact ⟨le_antisymm h1 hle, hg0⟩

/-- The box is compact when the disc is. -/
theorem isCompact_box (h : IsCompression F F' U g a ε δ M)
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}) :
    IsCompact (compressionBox U g a δ) :=
  isCompact_slab h.mem_of_eq h.apply_eq hK δ

/-- The caps are compact. -/
theorem isCompact_cap (h : IsCompression F F' U g a ε δ M) (hσ : σ = 1 ∨ σ = -1)
    (hF' : IsCompact F')
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}) :
    IsCompact (compressionCap U g a δ M σ) := by
  have heq : compressionCap U g a δ M σ =
      F' ∩ compressionBox U g a δ ∩ {p | 0 ≤ σ * (p 0 - a)} := by
    ext p
    rw [h.mem_cap_iff hσ]
    exact ⟨fun hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩, fun hp => ⟨hp.1.1, hp.1.2, hp.2⟩⟩
  rw [heq]
  have hc0 : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  exact (hF'.inter_right (h.isCompact_box hK).isClosed).inter_right
    (isClosed_le continuous_const (continuous_const.mul (hc0.sub continuous_const)))

/-- **The caps are connected.**  Each cap of a compression along a connected disc is connected:
it is a copy of the disc. -/
theorem isConnected_cap (h : IsCompression F F' U g a ε δ M) (hσ : σ = 1 ∨ σ = -1)
    (hF' : IsCompact F')
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0})
    (hKc : IsConnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}) :
    IsConnected (compressionCap U g a δ M σ) := by
  obtain ⟨e⟩ := nonempty_homeomorph_cap h.mem_of_eq h.apply_eq h.pos h.factor_pos hσ h.lt_bump
    (D := compressionCap U g a δ M σ) rfl (h.isCompact_cap hσ hF' hK)
  have : ConnectedSpace ↥{p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0} :=
    isConnected_iff_connectedSpace.1 hKc
  have : ConnectedSpace ↥(compressionCap U g a δ M σ) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.2 this

/-- **A compression disconnects a set of rank zero.**  Let `F'` be a compression of the compact
set `F` along a non-empty disc whose boundary curve is connected.  If every map from `F` to the
circle is null, then `F'` is not connected: the map that winds once around the circle along the
band of `F` in the box has a logarithm, whose values on the two rims of the band differ by
`2π`, while it only takes values in one class modulo `2π` on the rest of `F`. -/
theorem not_isPreconnected (h : IsCompression F F' U g a ε δ M) (hF : IsCompact F)
    (hF' : IsCompact F')
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0})
    (hKne : {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0}.Nonempty)
    (hZ : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0})
    (hnull : ∀ u : C(↥F, Circle), Bruschlinsky.IsNull u) : ¬ IsPreconnected F' := by
  classical
  intro hpre
  have hδ := h.pos
  have hBcl : IsClosed (compressionBox U g a δ) := (h.isCompact_box hK).isClosed
  have hc0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 - a :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous).sub continuous_const
  -- the winding function
  set φ : ℝ → ℝ := fun t => Real.pi * (1 + max (-1) (min 1 (t / δ))) with hφ
  have hφc : Continuous φ :=
    continuous_const.mul (continuous_const.add (continuous_const.max
      (continuous_const.min (continuous_id.div_const δ))))
  have hφlow : ∀ t, t ≤ -δ → φ t = 0 := by
    intro t ht
    have h1 : t / δ ≤ -1 := by
      rw [div_le_iff₀ hδ]
      linarith
    have h2 : min 1 (t / δ) = t / δ := min_eq_right (by linarith)
    simp only [hφ, h2, max_eq_left h1]
    ring
  have hφhigh : ∀ t, δ ≤ t → φ t = 2 * Real.pi := by
    intro t ht
    have h1 : 1 ≤ t / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    simp only [hφ, min_eq_left h1]
    norm_num
    ring
  -- the map that winds along the band
  have hVo : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε} :=
    h.isOpen.inter (isOpen_lt (continuous_abs.comp hc0) continuous_const)
  set w : EuclideanSpace ℝ (Fin 3) → Circle := fun p =>
    if p ∈ U ∧ |p 0 - a| < ε then Circle.exp (φ (p 0 - a)) else 1 with hw
  have hwV : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → |p 0 - a| < ε →
      w p = Circle.exp (φ (p 0 - a)) := fun p hpU hpε => by
    simp only [hw, hpU, hpε, and_self, if_true]
  have hw1 : ∀ p ∈ F, p ∉ compressionBox U g a δ → w p = 1 := by
    intro p hpF hpB
    by_cases hpV : p ∈ U ∧ |p 0 - a| < ε
    · have hg0 : g p = 0 := (h.mem_iff p hpV.1 hpV.2).1 hpF
      have hlt : δ < |p 0 - a| := by
        by_contra hle
        exact hpB ⟨hpV.1, not_lt.1 hle, hg0.le⟩
      rw [hwV p hpV.1 hpV.2]
      rcases lt_or_ge (p 0 - a) 0 with hneg | hpos
      · rw [abs_of_neg hneg] at hlt
        rw [hφlow _ (by linarith), Circle.exp_zero]
      · rw [abs_of_nonneg hpos] at hlt
        rw [hφhigh _ hlt.le, Circle.exp_two_pi]
    · simp only [hw, hpV, if_false]
  have hwc : ContinuousOn w F := by
    intro p hpF
    by_cases hpV : p ∈ U ∧ |p 0 - a| < ε
    · have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 3) => Circle.exp (φ (q 0 - a))) p :=
        (Circle.exp.continuous.comp (hφc.comp hc0)).continuousAt
      have h2 : w =ᶠ[𝓝 p] fun q => Circle.exp (φ (q 0 - a)) := by
        filter_upwards [hVo.mem_nhds hpV] with q hq
        exact hwV q hq.1 hq.2
      exact (h1.congr h2.symm).continuousWithinAt
    · have hpB : p ∉ compressionBox U g a δ := fun hb => hpV ⟨hb.1, h.abs_lt_of_mem_box hb⟩
      have h2 : w =ᶠ[𝓝[F] p] fun _ => (1 : Circle) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hBcl.isOpen_compl.mem_nhds hpB),
          self_mem_nhdsWithin] with q hqB hqF
        exact hw1 q hqF hqB
      exact continuousWithinAt_const.congr_of_eventuallyEq h2 (hw1 p hpF hpB)
  -- its logarithm
  obtain ⟨θ, hθc, hθ⟩ := (hnull ⟨F.domRestrict w,
    continuousOn_iff_continuous_domRestrict.1 hwc⟩).exists_continuousOn
  have hθw : ∀ y ∈ F, w y = Circle.exp (θ y) := fun y hy => hθ y hy
  -- the logarithm on the band
  have hRF : {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε ∧ g p = 0} ⊆ F :=
    fun p hp => (h.mem_iff p hp.1 hp.2.1).2 hp.2.2
  obtain ⟨c, hc1, hc⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected
    (isPreconnected_slab h.mem_of_eq h.apply_eq hZ ε) (hθc.mono hRF)
    (G := fun q => φ (q 0 - a)) (hφc.comp hc0).continuousOn
    (fun y hy => by rw [← hθw y (hRF hy), hwV y hy.1 hy.2.1])
  have hrim : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ p ∈ compressionCap U g a δ M σ, p ∈ F →
      θ p = c + φ (σ * δ) := by
    intro σ hσ p hp hpF
    obtain ⟨h1, h2⟩ := h.eq_of_mem_cap_of_mem hσ hp hpF
    have hpε : |p 0 - a| < ε := by
      rw [abs_eq_sign_mul hσ hp.2.1, h1]
      exact h.lt
    have h3 := hc p ⟨hp.1, hpε, h2⟩
    have h4 : p 0 - a = σ * δ := by
      rcases hσ with rfl | rfl
      · rw [one_mul] at h1 ⊢
        exact h1
      · rw [neg_one_mul] at h1 ⊢
        linarith
    rw [h4] at h3
    linarith
  have hlow : ∀ p ∈ compressionCap U g a δ M (-1), p ∈ F → θ p = c := by
    intro p hp hpF
    rw [hrim (-1) (Or.inr rfl) p hp hpF, hφlow _ (by linarith), add_zero]
  have hhigh : ∀ p ∈ compressionCap U g a δ M 1, p ∈ F → θ p = c + 2 * Real.pi := by
    intro p hp hpF
    rw [hrim 1 (Or.inl rfl) p hp hpF, hφhigh _ (by linarith)]
  -- two closed sets that cover the new set
  have hcl : ∀ s : Set ℝ, IsClosed s → IsClosed (F ∩ F' ∩ θ ⁻¹' s) := fun s hs =>
    (hθc.mono inter_subset_left).preimage_isClosed_of_isClosed
      (hF.isClosed.inter hF'.isClosed) hs
  have hcap : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → (compressionCap U g a δ M σ).Nonempty := by
    intro σ hσ
    obtain ⟨e⟩ := nonempty_homeomorph_cap h.mem_of_eq h.apply_eq h.pos h.factor_pos hσ
      h.lt_bump (D := compressionCap U g a δ M σ) rfl (h.isCompact_cap hσ hF' hK)
    obtain ⟨k, hk⟩ := hKne
    exact ⟨e.symm ⟨k, hk⟩, (e.symm ⟨k, hk⟩).2⟩
  obtain ⟨x₁, hx₁⟩ := hcap (-1) (Or.inr rfl)
  obtain ⟨x₂, hx₂⟩ := hcap 1 (Or.inl rfl)
  have hx₁F' : x₁ ∈ F' := ((h.mem_cap_iff (Or.inr rfl)).1 hx₁).1
  have hx₂F' : x₂ ∈ F' := ((h.mem_cap_iff (Or.inl rfl)).1 hx₂).1
  obtain ⟨p, hpF', hp₁, hp₂⟩ := isPreconnected_closed_iff.1 hpre
    (compressionCap U g a δ M (-1) ∪ F ∩ F' ∩ θ ⁻¹' Iic (c + Real.pi))
    (compressionCap U g a δ M 1 ∪ F ∩ F' ∩ θ ⁻¹' Ici (c + Real.pi))
    ((h.isCompact_cap (Or.inr rfl) hF' hK).isClosed.union (hcl _ isClosed_Iic))
    ((h.isCompact_cap (Or.inl rfl) hF' hK).isClosed.union (hcl _ isClosed_Ici))
    (fun q hq => by
      by_cases hqB : q ∈ compressionBox U g a δ
      · rcases h.mem_cap_of_mem_box hq hqB with hq1 | hq1
        · exact Or.inl (Or.inl hq1)
        · exact Or.inr (Or.inl hq1)
      · have hqF : q ∈ F := (h.mem_iff_of_notMem q hqB).1 hq
        rcases le_total (θ q) (c + Real.pi) with hle | hle
        · exact Or.inl (Or.inr ⟨⟨hqF, hq⟩, hle⟩)
        · exact Or.inr (Or.inr ⟨⟨hqF, hq⟩, hle⟩))
    ⟨x₁, hx₁F', Or.inl hx₁⟩ ⟨x₂, hx₂F', Or.inl hx₂⟩
  have hpi := Real.pi_pos
  rcases hp₁ with hp₁ | ⟨⟨hpF, -⟩, hp₁⟩
  · rcases hp₂ with hp₂ | ⟨⟨hpF, -⟩, hp₂⟩
    · exact (Set.disjoint_left.1 h.disjoint_cap) hp₁ hp₂
    · have h1 := hlow p hp₁ hpF
      have h2 : c + Real.pi ≤ θ p := hp₂
      linarith
  · have hp₁' : θ p ≤ c + Real.pi := hp₁
    rcases hp₂ with hp₂ | ⟨-, hp₂⟩
    · have h1 := hhigh p hp₂ hpF
      linarith
    · have hp₂' : c + Real.pi ≤ θ p := hp₂
      have hθp : θ p = c + Real.pi := le_antisymm hp₁' hp₂'
      by_cases hpB : p ∈ compressionBox U g a δ
      · rcases h.mem_cap_of_mem_box hpF' hpB with hq1 | hq1
        · have h1 := hlow p hq1 hpF
          linarith
        · have h1 := hhigh p hq1 hpF
          linarith
      · have h1 : Circle.exp (θ p) = Circle.exp c := by
          rw [← hθw p hpF, hw1 p hpF hpB, hc1]
        rw [hθp, Circle.exp_eq_exp] at h1
        obtain ⟨m, hm⟩ := h1
        have h2 : Real.pi * 1 = Real.pi * (2 * (m : ℝ)) := by linarith
        have h3 : (1 : ℝ) = 2 * (m : ℝ) := mul_left_cancel₀ hpi.ne' h2
        have h4 : (1 : ℤ) = 2 * m := by exact_mod_cast h3
        omega

/-- **Every component of a compressed connected set contains a cap.**  Let `F'` be a compression
of the connected set `F`, and let `F'` be a compact surface with a continuous unit normal.  Then
every point of `F'` lies in the connected component in `F'` of a point of one of the two caps:
a component that misses the caps would be an open and closed part of `F` that misses the band. -/
theorem exists_mem_cap_mem_connectedComponentIn (h : IsCompression F F' U g a ε δ M)
    (hFc : IsPreconnected F) (hF' : IsCompact F')
    {ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h1 : ∀ p ∈ F', IsSurfaceAt F' p) (hν' : IsUnitNormal F' ν')
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0})
    (hZne : {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0}.Nonempty)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ F') :
    ∃ r ∈ connectedComponentIn F' q,
      r ∈ compressionCap U g a δ M (-1) ∨ r ∈ compressionCap U g a δ M 1 := by
  by_contra hcon
  have hsub := connectedComponentIn_subset F' q
  have hmeet : ∀ r ∈ connectedComponentIn F' q, r ∉ compressionBox U g a δ := fun r hr hrB =>
    hcon ⟨r, hr, h.mem_cap_of_mem_box (hsub hr) hrB⟩
  obtain ⟨hS, O, hO, hCO⟩ := IsSpanning.of_connectedComponentIn_of_mem hF' h1 hν' hq
  have hBcl : IsClosed (compressionBox U g a δ) := (h.isCompact_box hK).isClosed
  have hqC : q ∈ connectedComponentIn F' q := mem_connectedComponentIn hq
  obtain ⟨z, hzU, hza, hzg⟩ := hZne
  have hzε : |z 0 - a| < ε := by
    rw [hza, sub_self, abs_zero]
    exact h.pos.trans h.lt
  have hzB : z ∈ compressionBox U g a δ := by
    refine ⟨hzU, ?_, hzg.le⟩
    rw [hza, sub_self, abs_zero]
    exact h.pos.le
  obtain ⟨p, hpF, ⟨hpO, hpB⟩, hpC⟩ := hFc (O \ compressionBox U g a δ)
    (connectedComponentIn F' q)ᶜ (hO.sdiff hBcl) hS.isClosed.isOpen_compl
    (fun p hp => by
      by_cases hpC : p ∈ connectedComponentIn F' q
      · refine Or.inl ⟨?_, hmeet p hpC⟩
        rw [hCO] at hpC
        exact hpC.2
      · exact Or.inr hpC)
    ⟨q, (h.mem_iff_of_notMem q (hmeet q hqC)).1 hq, (hCO ▸ hqC : q ∈ F' ∩ O).2, hmeet q hqC⟩
    ⟨z, (h.mem_iff z hzU hzε).2 hzg, fun hzC => hmeet z hzC hzB⟩
  apply hpC
  rw [hCO]
  exact ⟨(h.mem_iff_of_notMem p hpB).2 hpF, hpO⟩

/-- **The component of a cap minus the box is connected.**  Let `F'` be a compression of `F`
along a disc whose boundary curve is connected, and let the connected component in `F'` of a
point of the cap on the side `σ` contain that cap and meet the box only on that side.  Then the
part of the component off the box is connected: near the rim of the cap it is a collar, a
connected piece of the cylinder `g = 0`. -/
theorem isConnected_connectedComponentIn_diff (h : IsCompression F F' U g a ε δ M)
    (hσ : σ = 1 ∨ σ = -1)
    (hK : IsCompact {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p ≤ 0})
    (hZ : IsConnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ p 0 = a ∧ g p = 0})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ compressionCap U g a δ M σ)
    (hc : compressionCap U g a δ M σ ⊆ connectedComponentIn F' x)
    (hside : ∀ p ∈ connectedComponentIn F' x, p ∈ compressionBox U g a δ →
      0 ≤ σ * (p 0 - a)) :
    IsConnected (connectedComponentIn F' x \ compressionBox U g a δ) := by
  have hδ := h.pos
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsub := connectedComponentIn_subset F' x
  have hBcl : IsClosed (compressionBox U g a δ) := (h.isCompact_box hK).isClosed
  have hc0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 - a :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous).sub continuous_const
  -- the pieces of the cylinder over the heights `I`
  have hmemI : ∀ (t₁ t₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)),
      (p 0 - a ∈ (fun t : ℝ => σ * t) '' Ico t₁ t₂ ↔ t₁ ≤ σ * (p 0 - a) ∧ σ * (p 0 - a) < t₂) :=
    fun t₁ t₂ p => by
      constructor
      · rintro ⟨t, ht, hte⟩
        have : σ * (p 0 - a) = t := by rw [← hte, ← mul_assoc, hσσ, one_mul]
        rw [this]
        exact ht
      · intro hp
        exact ⟨σ * (p 0 - a), hp, by
          show σ * (σ * (p 0 - a)) = p 0 - a
          rw [← mul_assoc, hσσ, one_mul]⟩
  have hmemI' : ∀ (t₁ t₂ : ℝ) (p : EuclideanSpace ℝ (Fin 3)),
      (p 0 - a ∈ (fun t : ℝ => σ * t) '' Ioo t₁ t₂ ↔ t₁ < σ * (p 0 - a) ∧ σ * (p 0 - a) < t₂) :=
    fun t₁ t₂ p => by
      constructor
      · rintro ⟨t, ht, hte⟩
        have : σ * (p 0 - a) = t := by rw [← hte, ← mul_assoc, hσσ, one_mul]
        rw [this]
        exact ht
      · intro hp
        exact ⟨σ * (p 0 - a), hp, by
          show σ * (σ * (p 0 - a)) = p 0 - a
          rw [← mul_assoc, hσσ, one_mul]⟩
  have hmulc : Continuous fun t : ℝ => σ * t := continuous_const.mul continuous_id
  -- the closed collar lies in the component
  have hcol : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ U → δ ≤ σ * (p 0 - a) → σ * (p 0 - a) < ε →
      g p = 0 → p ∈ connectedComponentIn F' x := by
    intro p hpU hp1 hp2 hpg
    have hpre : IsPreconnected {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧
        p 0 - a ∈ (fun t : ℝ => σ * t) '' Ico δ ε ∧ g p = 0} :=
      isPreconnected_cylinder h.mem_of_eq h.apply_eq hZ.isPreconnected
        (isPreconnected_Ico.image _ hmulc.continuousOn)
    have hF' : {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧
        p 0 - a ∈ (fun t : ℝ => σ * t) '' Ico δ ε ∧ g p = 0} ⊆ F' := by
      rintro r ⟨hrU, hrI, hrg⟩
      rw [hmemI] at hrI
      have h0 : 0 ≤ σ * (r 0 - a) := hδ.le.trans hrI.1
      have habs : |r 0 - a| = σ * (r 0 - a) := abs_eq_sign_mul hσ h0
      refine (h.mem_iff_of_mem r hrU (by rw [habs]; exact hrI.2)).2 ?_
      rw [hrg, (levelBump_eq_zero_iff hδ).2 (by rw [habs]; exact hrI.1)]
      ring
    -- a point of the rim
    obtain ⟨z, hzU, hza, hzg⟩ := hZ.nonempty
    set r : EuclideanSpace ℝ (Fin 3) :=
      z + (σ * δ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with hr
    have hrU : r ∈ U := h.mem_of_eq z r hzU (add_smul_single_apply_one z _)
      (add_smul_single_apply_two z _)
    have hrg : g r = 0 := by
      rw [h.apply_eq z r (add_smul_single_apply_one z _) (add_smul_single_apply_two z _)]
      exact hzg
    have hr0 : σ * (r 0 - a) = δ := by
      rw [hr, add_smul_single_apply_zero, hza, add_sub_cancel_left, ← mul_assoc, hσσ, one_mul]
    have hrS : r ∈ {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧
        p 0 - a ∈ (fun t : ℝ => σ * t) '' Ico δ ε ∧ g p = 0} :=
      ⟨hrU, (hmemI δ ε r).2 ⟨hr0.ge, hr0.le.trans_lt h.lt⟩, hrg⟩
    have hrcap : r ∈ compressionCap U g a δ M σ := by
      refine ⟨hrU, hr0 ▸ hδ.le, hr0.le, hrg.le, ?_⟩
      rw [hrg, (levelBump_eq_zero_iff hδ).2
        (by rw [abs_eq_sign_mul hσ (hr0 ▸ hδ.le), hr0])]
      ring
    rw [connectedComponentIn_eq (hc hrcap)]
    exact hpre.subset_connectedComponentIn hrS hF' ⟨hpU, (hmemI δ ε p).2 ⟨hp1, hp2⟩, hpg⟩
  -- the open collar
  set Λ : Set (EuclideanSpace ℝ (Fin 3)) := {p | p ∈ U ∧
    p 0 - a ∈ (fun t : ℝ => σ * t) '' Ioo δ ε ∧ g p = 0} with hΛ
  have hΛpre : IsPreconnected Λ :=
    isPreconnected_cylinder h.mem_of_eq h.apply_eq hZ.isPreconnected
      (isPreconnected_Ioo.image _ hmulc.continuousOn)
  have hΛT : Λ ⊆ connectedComponentIn F' x \ compressionBox U g a δ := by
    rintro p ⟨hpU, hpI, hpg⟩
    rw [hmemI'] at hpI
    refine ⟨hcol p hpU hpI.1.le hpI.2 hpg, fun hpB => ?_⟩
    have h1 := hpB.2.1
    rw [abs_eq_sign_mul hσ (hδ.le.trans hpI.1.le)] at h1
    exact absurd h1 (not_le.2 hpI.1)
  have hΛne : Λ.Nonempty := by
    obtain ⟨z, hzU, hza, hzg⟩ := hZ.nonempty
    refine ⟨z + (σ * ((δ + ε) / 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
      h.mem_of_eq z _ hzU (add_smul_single_apply_one z _) (add_smul_single_apply_two z _), ?_, ?_⟩
    · rw [hmemI', add_smul_single_apply_zero, hza, add_sub_cancel_left, ← mul_assoc, hσσ,
        one_mul]
      exact ⟨by linarith [h.lt], by linarith [h.lt]⟩
    · rw [h.apply_eq z _ (add_smul_single_apply_one z _) (add_smul_single_apply_two z _)]
      exact hzg
  -- the part of the new set near the cap, off the box, is the open collar
  have hWo : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε ∧
      0 < σ * (p 0 - a)} :=
    h.isOpen.inter ((isOpen_lt (continuous_abs.comp hc0) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.mul hc0)))
  have hWΛ : ∀ p ∈ F', p ∈ U → |p 0 - a| < ε → 0 < σ * (p 0 - a) →
      p ∉ compressionBox U g a δ → p ∈ Λ := by
    intro p hpF' hpU hpε hp0 hpB
    have habs : |p 0 - a| = σ * (p 0 - a) := abs_eq_sign_mul hσ hp0.le
    have hh := (h.mem_iff_of_mem p hpU hpε).1 hpF'
    have hb : 0 ≤ M * levelBump δ (p 0 - a) :=
      mul_nonneg h.factor_pos.le (levelBump_nonneg _ _)
    have hlt : δ < |p 0 - a| := by
      by_contra hle
      exact hpB ⟨hpU, not_lt.1 hle, by linarith⟩
    have hb0 : levelBump δ (p 0 - a) = 0 := (levelBump_eq_zero_iff hδ).2 hlt.le
    rw [hb0, mul_zero, add_zero] at hh
    exact ⟨hpU, (hmemI' δ ε p).2 ⟨habs ▸ hlt, habs ▸ hpε⟩, hh⟩
  -- if the collar lies in `u`, no point of the rest lies in `v`
  have key : ∀ u v : Set (EuclideanSpace ℝ (Fin 3)), IsOpen u → IsOpen v →
      connectedComponentIn F' x \ compressionBox U g a δ ⊆ u ∪ v →
      (connectedComponentIn F' x \ compressionBox U g a δ) ∩ (u ∩ v) = ∅ → Λ ⊆ u →
      ∀ q ∈ connectedComponentIn F' x \ compressionBox U g a δ, q ∉ v := by
    intro u v hu hv hcov hemp hΛu q hqT hqv
    obtain ⟨p, hpC, hpu, hpv, hpB⟩ :=
      (isPreconnected_connectedComponentIn (F := F') (x := x))
      (u ∪ {p : EuclideanSpace ℝ (Fin 3) | p ∈ U ∧ |p 0 - a| < ε ∧ 0 < σ * (p 0 - a)})
      (v \ compressionBox U g a δ) (hu.union hWo) (hv.sdiff hBcl)
      (fun p hp => by
        by_cases hpB : p ∈ compressionBox U g a δ
        · have hpcap : p ∈ compressionCap U g a δ M σ :=
            (h.mem_cap_iff hσ).2 ⟨hsub hp, hpB, hside p hp hpB⟩
          exact Or.inl (Or.inr ⟨hpB.1, h.abs_lt_of_mem_box hpB,
            h.sign_mul_pos_of_mem_cap hσ hpcap⟩)
        · rcases hcov ⟨hp, hpB⟩ with hpu | hpv
          · exact Or.inl (Or.inl hpu)
          · exact Or.inr ⟨hpv, hpB⟩)
      ⟨x, hc hx, Or.inr ⟨hx.1, by
        rw [abs_eq_sign_mul hσ hx.2.1]
        exact hx.2.2.1.trans_lt h.lt, h.sign_mul_pos_of_mem_cap hσ hx⟩⟩
      ⟨q, hqT.1, hqv, hqT.2⟩
    have hpT : p ∈ connectedComponentIn F' x \ compressionBox U g a δ := ⟨hpC, hpB⟩
    have hpu' : p ∈ u := by
      rcases hpu with hpu | ⟨hpU, hpε, hp0⟩
      · exact hpu
      · exact hΛu (hWΛ p (hsub hpC) hpU hpε hp0 hpB)
    have : p ∈ (connectedComponentIn F' x \ compressionBox U g a δ) ∩ (u ∩ v) :=
      ⟨hpT, hpu', hpv⟩
    rw [hemp] at this
    exact this
  refine ⟨hΛne.mono hΛT, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hemp
  have hΛemp : Λ ∩ (u ∩ v) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨hpΛ, hpuv⟩
    have : p ∈ (connectedComponentIn F' x \ compressionBox U g a δ) ∩ (u ∩ v) :=
      ⟨hΛT hpΛ, hpuv⟩
    rw [hemp] at this
    exact this
  rcases (isPreconnected_iff_subset_of_disjoint.1 hΛpre) u v hu hv (hΛT.trans hcov) hΛemp
    with hΛu | hΛv
  · refine Or.inl fun q hq => ?_
    rcases hcov hq with hqu | hqv
    · exact hqu
    · exact absurd hqv (key u v hu hv hcov hemp hΛu q hq)
  · refine Or.inr fun q hq => ?_
    rcases hcov hq with hqu | hqv
    · exact absurd hqu (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm v u]) hΛv q hq)
    · exact hqv

end IsCompression

end Knot
