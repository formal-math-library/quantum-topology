/-
Stacking of dotted surfaces.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Placement

/-!
# Stacking dotted surfaces

A dotted surface from `C` to `D` and one from `D` to `E` are stacked into one from `C` to `E`: the
first is squeezed to the levels below `1 / 2` and the second to the levels above.

## Main definitions

* `FurtherNotions.AnnularCobordism.squeeze a b`: the map `(z, t) ↦ (z, a * t + b)`.
* `FurtherNotions.AnnularCobordism.DottedSurface.stack`: the stack.
* `FurtherNotions.AnnularCobordism.DottedSurface.cylinder`: the cylinder over a curve.

## Main results

* `FurtherNotions.AnnularCobordism.isPlacement_stack_left`,
  `FurtherNotions.AnnularCobordism.isPlacement_stack_right`: stacking with a fixed surface is a
  placement.
-/

open Set TopologicalSpace Function
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {M : Opens ℂ} {C D E : Curve M}

/-! ### Local surfaces -/

namespace IsSurfaceAt

/-- A set that agrees near `p` with a smooth surface at `p` is one. -/
theorem congr {W W' V : Set (ℂ × ℝ)} {p : ℂ × ℝ} (h : IsSurfaceAt W p) (hV : IsOpen V)
    (hp : p ∈ V) (hWW : ∀ q ∈ V, q ∈ W' ↔ q ∈ W) : IsSurfaceAt W' p := by
  obtain ⟨U, f, hU, hpU, hf, hW, hd⟩ := h
  exact ⟨U ∩ V, f, hU.inter hV, ⟨hpU, hp⟩, hf.mono inter_subset_left,
    fun q hq => (hWW q hq.2).trans (hW q hq.1), hd⟩

/-- The preimage of a smooth surface under a smooth map with surjective differential is one. -/
theorem preimage {W : Set (ℂ × ℝ)} {φ : ℂ × ℝ → ℂ × ℝ} {p : ℂ × ℝ} (h : IsSurfaceAt W (φ p))
    {V : Set (ℂ × ℝ)} (hV : IsOpen V) (hp : p ∈ V) (hφ : ContDiffOn ℝ ∞ φ V)
    (hs : Surjective (fderiv ℝ φ p)) : IsSurfaceAt (φ ⁻¹' W) p := by
  obtain ⟨U, f, hU, hpU, hf, hW, hd⟩ := h
  refine ⟨V ∩ φ ⁻¹' U, f ∘ φ, hφ.continuousOn.isOpen_inter_preimage hV hU, ⟨hp, hpU⟩,
    hf.comp (hφ.mono inter_subset_left) fun q hq => hq.2, fun q hq => hW _ hq.2, fun h0 => hd ?_⟩
  have hφp := (hφ.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp)
  have hfp := (hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  rw [fderiv_comp p hfp hφp] at h0
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := hs v
  exact congrArg (· w) h0

end IsSurfaceAt

/-- The cylinder over a smooth curve is a smooth surface. -/
theorem isSurfaceAt_prod_univ {C : Set ℂ} {p : ℂ × ℝ} (h : PlaneCurve.IsCurveAt C p.1) :
    IsSurfaceAt (C ×ˢ univ) p := by
  obtain ⟨U, f, hU, hpU, hf, hd, hC⟩ := h
  refine ⟨U ×ˢ univ, fun q => f q.1, hU.prod isOpen_univ, ⟨hpU, mem_univ _⟩,
    hf.comp contDiff_fst.contDiffOn fun q hq => hq.1, fun q hq => ?_, fun h0 => hd ?_⟩
  · have := Set.ext_iff.1 hC q.1
    simp only [mem_inter_iff, mem_ofPred_eq, hq.1, and_true] at this
    simp [this]
  · have hfp := (hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
    have e : fderiv ℝ (fun q : ℂ × ℝ => f q.1) p =
        (fderiv ℝ f p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) :=
      (hfp.hasFDerivAt.comp p hasFDerivAt_fst).fderiv
    rw [e] at h0
    ext1 v
    exact congrArg (· (v, (0 : ℝ))) h0

/-! ### Squeezing -/

/-- The affine map `(z, t) ↦ (z, a * t + b)`. -/
def squeeze (a b : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := (q.1, a * q.2 + b)

/-- The affine map of the levels is smooth. -/
theorem contDiff_squeeze (a b : ℝ) : ContDiff ℝ ∞ (squeeze a b) :=
  contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)

/-- The affine map of the levels is injective if its slope is not zero. -/
theorem injective_squeeze {a : ℝ} (ha : a ≠ 0) (b : ℝ) : Injective (squeeze a b) := by
  rintro ⟨z, t⟩ ⟨w, s⟩ h
  simp only [squeeze, Prod.mk.injEq] at h
  exact Prod.ext h.1 (mul_left_cancel₀ ha (add_right_cancel h.2))

/-- The affine map of the levels has a bijective differential if its slope is not zero. -/
theorem bijective_fderiv_squeeze {a : ℝ} (ha : a ≠ 0) (b : ℝ) (q : ℂ × ℝ) :
    Bijective (fderiv ℝ (squeeze a b) q) := by
  have h : HasFDerivAt (squeeze a b)
      ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod (a • ContinuousLinearMap.snd ℝ ℂ ℝ)) q :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul a).add_const b)
  rw [h.fderiv]
  constructor
  · rintro ⟨z, t⟩ ⟨w, s⟩ h
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.mk.injEq] at h
    exact Prod.ext h.1 (mul_left_cancel₀ ha h.2)
  · rintro ⟨z, t⟩
    refine ⟨(z, t / a), ?_⟩
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [mul_div_cancel₀ _ ha]

namespace DottedSurface

/-- The cylinder over a curve, without dots. -/
def cylinder (C : Curve M) : DottedSurface C C where
  carrier := C.carrier ×ˢ univ
  dots := ∅
  isClosed := C.isCompact.isClosed.prod isClosed_univ
  isSurfaceAt p hp := isSurfaceAt_prod_univ (C.isCurveAt p.1 hp.1)
  exists_isCompact := ⟨C.carrier, C.isCompact, C.subset, subset_rfl⟩
  exists_collar := ⟨1, one_pos, fun z t => by simp⟩
  finite_dots := finite_empty
  dots_subset := empty_subset _

/-- The points of the stack of two surfaces. -/
def stackCarrier (A B : Set (ℂ × ℝ)) : Set (ℂ × ℝ) :=
  {q | q.2 ≤ 1 / 2 ∧ squeeze 2 0 q ∈ A ∨ 1 / 2 ≤ q.2 ∧ squeeze 2 (-1) q ∈ B}

/-- Near the middle level the stack is the cylinder over the curve in the middle. -/
theorem exists_mem_stackCarrier_iff (W : DottedSurface C D) (V : DottedSurface D E) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ q : ℂ × ℝ, q.2 < 1 / 2 + δ →
        (q ∈ stackCarrier W.carrier V.carrier ↔ squeeze 2 0 q ∈ W.carrier)) ∧
      (∀ q : ℂ × ℝ, 1 / 2 - δ < q.2 →
        (q ∈ stackCarrier W.carrier V.carrier ↔ squeeze 2 (-1) q ∈ V.carrier)) := by
  obtain ⟨ε, hε, h1⟩ := W.exists_collar
  obtain ⟨ε', hε', h2⟩ := V.exists_collar
  have hm : 0 < min ε ε' := lt_min hε hε'
  have hl := min_le_left ε ε'
  have hr := min_le_right ε ε'
  have key : ∀ q : ℂ × ℝ, 1 / 2 - min ε ε' / 2 < q.2 → q.2 < 1 / 2 + min ε ε' / 2 →
      (squeeze 2 0 q ∈ W.carrier ↔ squeeze 2 (-1) q ∈ V.carrier) := fun q hq1 hq2 =>
    ((h1 q.1 _).2 (by linarith)).trans ((h2 q.1 _).1 (by linarith)).symm
  refine ⟨min ε ε' / 2, half_pos hm, fun q hq => ?_, fun q hq => ?_⟩
  · constructor
    · rintro (⟨-, h⟩ | ⟨h, h'⟩)
      · exact h
      · exact (key q (by linarith) hq).2 h'
    · intro h
      rcases le_total q.2 (1 / 2) with hq' | hq'
      · exact Or.inl ⟨hq', h⟩
      · exact Or.inr ⟨hq', (key q (by linarith) hq).1 h⟩
  · constructor
    · rintro (⟨h, h'⟩ | ⟨-, h⟩)
      · exact (key q hq (by linarith)).1 h'
      · exact h
    · intro h
      rcases le_total q.2 (1 / 2) with hq' | hq'
      · exact Or.inl ⟨hq', (key q hq (by linarith)).2 h⟩
      · exact Or.inr ⟨hq', h⟩

/-- The stack of two dotted surfaces. -/
def stack (W : DottedSurface C D) (V : DottedSurface D E) : DottedSurface C E where
  carrier := stackCarrier W.carrier V.carrier
  dots := squeeze (1 / 2) 0 '' W.dots ∪ squeeze (1 / 2) (1 / 2) '' V.dots
  isClosed := ((isClosed_le continuous_snd continuous_const).inter
      (W.isClosed.preimage (contDiff_squeeze _ _).continuous)).union
    ((isClosed_le continuous_const continuous_snd).inter
      (V.isClosed.preimage (contDiff_squeeze _ _).continuous))
  isSurfaceAt p hp := by
    obtain ⟨δ, hδ, h1, h2⟩ := exists_mem_stackCarrier_iff W V
    rcases lt_or_ge p.2 (1 / 2 + δ) with h | h
    · exact ((W.isSurfaceAt _ ((h1 p h).1 hp)).preimage isOpen_univ (mem_univ _)
        (contDiff_squeeze _ _).contDiffOn (bijective_fderiv_squeeze two_ne_zero _ _).2).congr
        (isOpen_lt continuous_snd continuous_const) h h1
    · have h : 1 / 2 - δ < p.2 := by linarith
      exact ((V.isSurfaceAt _ ((h2 p h).1 hp)).preimage isOpen_univ (mem_univ _)
        (contDiff_squeeze _ _).contDiffOn (bijective_fderiv_squeeze two_ne_zero _ _).2).congr
        (isOpen_lt continuous_const continuous_snd) h h2
  exists_isCompact := by
    obtain ⟨K, hK, hKM, h1⟩ := W.exists_isCompact
    obtain ⟨L, hL, hLM, h2⟩ := V.exists_isCompact
    refine ⟨K ∪ L, hK.union hL, union_subset hKM hLM, ?_⟩
    rintro q (⟨-, h⟩ | ⟨-, h⟩)
    exacts [⟨Or.inl (h1 h).1, mem_univ _⟩, ⟨Or.inr (h2 h).1, mem_univ _⟩]
  exists_collar := by
    obtain ⟨ε, hε, h1⟩ := W.exists_collar
    obtain ⟨ε', hε', h2⟩ := V.exists_collar
    obtain ⟨δ, hδ, h3, h4⟩ := exists_mem_stackCarrier_iff W V
    have hm : 0 < min (min ε ε' / 2) (1 / 2) :=
      lt_min (half_pos (lt_min hε hε')) one_half_pos
    have hl : min (min ε ε' / 2) (1 / 2) ≤ min ε ε' / 2 := min_le_left _ _
    have hr : min (min ε ε' / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hl' := min_le_left ε ε'
    have hr' := min_le_right ε ε'
    exact ⟨_, hm, fun z t => ⟨fun ht =>
        (h3 (z, t) (show t < _ by linarith)).trans ((h1 z _).1 (by show 2 * t + 0 < ε; linarith)),
      fun ht => (h4 (z, t) (show _ < t by linarith)).trans
        ((h2 z _).2 (by show 1 - ε' < 2 * t + -1; linarith))⟩⟩
  finite_dots := (W.finite_dots.image _).union (V.finite_dots.image _)
  dots_subset := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨h1, -, h2, h3⟩ := W.dots_subset hq
      refine ⟨Or.inl ⟨?_, ?_⟩, mem_univ _, ?_, ?_⟩
      · show 1 / 2 * q.2 + 0 ≤ 1 / 2
        linarith
      · have : squeeze 2 0 (squeeze (1 / 2) 0 q) = q := Prod.ext rfl (by simp [squeeze])
        rwa [this]
      · show 0 < 1 / 2 * q.2 + 0
        linarith
      · show 1 / 2 * q.2 + 0 < 1
        linarith
    · obtain ⟨h1, -, h2, h3⟩ := V.dots_subset hq
      refine ⟨Or.inr ⟨?_, ?_⟩, mem_univ _, ?_, ?_⟩
      · show 1 / 2 ≤ 1 / 2 * q.2 + 1 / 2
        linarith
      · have : squeeze 2 (-1) (squeeze (1 / 2) (1 / 2) q) = q :=
          Prod.ext rfl (by simp only [squeeze]; ring)
        rwa [this]
      · show 0 < 1 / 2 * q.2 + 1 / 2
        linarith
      · show 1 / 2 * q.2 + 1 / 2 < 1
        linarith

end DottedSurface

open DottedSurface

/-- Stacking a fixed surface on top is a placement into the lower half. -/
theorem isPlacement_stack_left (C : Curve M) (V : DottedSurface D E) :
    IsPlacement (C := C) (squeeze (1 / 2) 0) fun W => W.stack V where
  contDiffOn := (contDiff_squeeze _ _).contDiffOn
  injOn := (injective_squeeze (by norm_num) _).injOn
  bijective_fderiv q _ := bijective_fderiv_squeeze (by norm_num) _ q
  mapsTo q hq := ⟨hq.1, by show 0 < 1 / 2 * q.2 + 0; linarith [hq.2.1],
    by show 1 / 2 * q.2 + 0 < 1; linarith [hq.2.2]⟩
  mem_iff W q hq := by
    obtain ⟨δ, hδ, h1, -⟩ := exists_mem_stackCarrier_iff W V
    have : squeeze 2 0 (squeeze (1 / 2) 0 q) = q := Prod.ext rfl (by simp [squeeze])
    exact (h1 _ (by show 1 / 2 * q.2 + 0 < _; linarith [hq.2.2])).trans (by rw [this])
  mem_dots_iff W q hq := by
    constructor
    · rintro (⟨x, hx, hxq⟩ | ⟨x, hx, hxq⟩)
      · rwa [← injective_squeeze (by norm_num) _ hxq]
      · have h1 : 1 / 2 * x.2 + 1 / 2 = 1 / 2 * q.2 + 0 := congrArg Prod.snd hxq
        linarith [hq.2.2, (V.dots_subset hx).2.2.1]
    · exact fun h => Or.inl ⟨q, h, rfl⟩
  mem_of_notMem W W' q hq h := by
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1, mem_of_notMem_slab
        (fun hs => hq ⟨_, hs, Prod.ext rfl (by simp [squeeze])⟩) h2⟩
    · exact Or.inr h
  mem_dots_of_notMem W W' q hq h := by
    rcases h with ⟨x, hx, rfl⟩ | h
    · exact absurd ⟨x, W.dots_subset_slab hx, rfl⟩ hq
    · exact Or.inr h

/-- Stacking a fixed surface below is a placement into the upper half. -/
theorem isPlacement_stack_right (E : Curve M) (W : DottedSurface C D) :
    IsPlacement (D := E) (squeeze (1 / 2) (1 / 2)) fun V => W.stack V where
  contDiffOn := (contDiff_squeeze _ _).contDiffOn
  injOn := (injective_squeeze (by norm_num) _).injOn
  bijective_fderiv q _ := bijective_fderiv_squeeze (by norm_num) _ q
  mapsTo q hq := ⟨hq.1, by show 0 < 1 / 2 * q.2 + 1 / 2; linarith [hq.2.1],
    by show 1 / 2 * q.2 + 1 / 2 < 1; linarith [hq.2.2]⟩
  mem_iff V q hq := by
    obtain ⟨δ, hδ, -, h1⟩ := exists_mem_stackCarrier_iff W V
    have : squeeze 2 (-1) (squeeze (1 / 2) (1 / 2) q) = q :=
      Prod.ext rfl (by simp only [squeeze]; ring)
    exact (h1 _ (by show _ < 1 / 2 * q.2 + 1 / 2; linarith [hq.2.1])).trans (by rw [this])
  mem_dots_iff V q hq := by
    constructor
    · rintro (⟨x, hx, hxq⟩ | ⟨x, hx, hxq⟩)
      · have h1 : 1 / 2 * x.2 + 0 = 1 / 2 * q.2 + 1 / 2 := congrArg Prod.snd hxq
        linarith [hq.2.1, (W.dots_subset hx).2.2.2]
      · rwa [← injective_squeeze (by norm_num) _ hxq]
    · exact fun h => Or.inr ⟨q, h, rfl⟩
  mem_of_notMem V V' q hq h := by
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, mem_of_notMem_slab
        (fun hs => hq ⟨_, hs, Prod.ext rfl (by simp only [squeeze]; ring)⟩) h2⟩
  mem_dots_of_notMem V V' q hq h := by
    rcases h with h | ⟨x, hx, rfl⟩
    · exact Or.inl h
    · exact absurd ⟨x, V.dots_subset_slab hx, rfl⟩ hq

end FurtherNotions.AnnularCobordism
