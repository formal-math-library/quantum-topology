/-
Gluing two manifolds along a third one that is openly embedded in both.
-/
import Canon.Lemmas.Manifold.OpenGluingDesc

/-!
# Gluing along open embeddings

Let `a : W → M` and `b : W → N` be open embeddings.  Gluing the point `a w` of `M` to the point
`b w` of `N`, for all `w`, is a gluing of `M` and `N` along open subsets
(`Manifold.OpenGluing`).  It is smooth if `a` and `b` are injective local diffeomorphisms.

## Main definitions and results

* `FurtherNotions.glueAlong`: the gluing data.
* `FurtherNotions.inl_eq_inr_glueAlong_iff`: the points that are glued.
* `FurtherNotions.isSmooth_glueAlong`: smoothness.
* `FurtherNotions.existsUnique_orientation_glueAlong`: the orientation of the glued manifold, if `a`
  and `b` preserve orientation.
-/

open Set Function Topology Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions

variable {W M N : Type*} [TopologicalSpace W] [TopologicalSpace M] [TopologicalSpace N]
  [Nonempty W]

/-- The inverse of an open embedding is continuous on its range. -/
theorem continuousOn_invFun_range {a : W → M} (ha : IsOpenEmbedding a) :
    ContinuousOn (invFun a) (range a) := by
  rintro _ ⟨w, rfl⟩
  refine ContinuousAt.continuousWithinAt (ha.continuousAt_iff.1 ?_)
  rw [invFun_comp ha.injective]
  exact continuousAt_id

/-- The gluing of `M` and `N` along a space `W` that is openly embedded in both, by `a` in `M` and
by `b` in `N`: the point `a w` is glued to the point `b w`, for every `w` in `W`. -/
def glueAlong (a : W → M) (b : W → N) (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) :
    OpenGluing M N where
  U := ⟨range a, ha.isOpen_range⟩
  V := ⟨range b, hb.isOpen_range⟩
  σ x := b (invFun a x)
  τ y := a (invFun b y)
  σ_mem _ _ := mem_range_self _
  τ_mem _ _ := mem_range_self _
  τ_σ := by
    rintro _ ⟨w, rfl⟩
    rw [leftInverse_invFun ha.injective w, leftInverse_invFun hb.injective w]
  σ_τ := by
    rintro _ ⟨w, rfl⟩
    rw [leftInverse_invFun hb.injective w, leftInverse_invFun ha.injective w]
  continuousOn_σ := hb.continuous.comp_continuousOn (continuousOn_invFun_range ha)
  continuousOn_τ := ha.continuous.comp_continuousOn (continuousOn_invFun_range hb)

variable {a : W → M} {b : W → N} (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)

/-- The gluing map sends `a w` to `b w`. -/
theorem glueAlong_σ (w : W) : (glueAlong a b ha hb).σ (a w) = b w :=
  congrArg b (leftInverse_invFun ha.injective w)

/-- The inverse gluing map sends `b w` to `a w`. -/
theorem glueAlong_τ (w : W) : (glueAlong a b ha hb).τ (b w) = a w :=
  congrArg a (leftInverse_invFun hb.injective w)

/-- The points `a w` and `b w` are glued, and no others. -/
theorem inl_eq_inr_glueAlong_iff {x : M} {y : N} :
    (glueAlong a b ha hb).inl x = (glueAlong a b ha hb).inr y ↔ ∃ w, a w = x ∧ b w = y := by
  rw [OpenGluing.inl_eq_inr_iff]
  constructor
  · rintro ⟨⟨w, rfl⟩, rfl⟩
    exact ⟨w, rfl, (glueAlong_σ ha hb w).symm⟩
  · rintro ⟨w, rfl, rfl⟩
    exact ⟨mem_range_self w, glueAlong_σ ha hb w⟩

section Smooth

variable {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [ChartedSpace H₀ W]
  {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [ChartedSpace H N] {n : WithTop ℕ∞}

omit [Nonempty W] in
/-- The inverse of an injective local diffeomorphism is smooth at the points of its range. -/
theorem contMDiffAt_invFun_of_isLocalDiffeomorphAt [Nonempty W] (hinj : Injective a) {w : W}
    (h : IsLocalDiffeomorphAt I₀ I n a w) : ContMDiffAt I I₀ n (invFun a) (a w) := by
  refine h.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with y hy
  have h1 : a (h.localInverse y) = y := h.localInverse_right_inv hy
  conv_lhs => rw [← h1]
  exact leftInverse_invFun hinj _

/-- The gluing along two injective local diffeomorphisms is smooth. -/
theorem isSmooth_glueAlong (ha' : IsLocalDiffeomorph I₀ I n a) (hb' : IsLocalDiffeomorph I₀ I n b) :
    (glueAlong a b ha hb).IsSmooth I n := by
  constructor
  · rintro _ ⟨w, rfl⟩
    exact ContMDiffAt.comp (g := b) (a w) (hb' _).contMDiffAt
      (contMDiffAt_invFun_of_isLocalDiffeomorphAt ha.injective (ha' w))
  · rintro _ ⟨w, rfl⟩
    exact ContMDiffAt.comp (g := a) (b w) (ha' _).contMDiffAt
      (contMDiffAt_invFun_of_isLocalDiffeomorphAt hb.injective (hb' w))

variable [FiniteDimensional ℝ E] [IsManifold I₀ 1 W] [IsManifold I 1 M] [IsManifold I 1 N]
  [IsManifold I 1 (glueAlong a b ha hb).Space]

/-- If the two embeddings preserve orientation, the glued manifold has exactly one orientation for
which the inclusions of the two pieces preserve orientation. -/
theorem existsUnique_orientation_glueAlong (hn : 1 ≤ n) (ha' : IsLocalDiffeomorph I₀ I n a)
    (hb' : IsLocalDiffeomorph I₀ I n b) {oW : Orientation I₀ W} {oM : Orientation I M}
    {oN : Orientation I N} (hao : oW.Preserves oM a) (hbo : oW.Preserves oN b) :
    ∃! o : Orientation I (glueAlong a b ha hb).Space,
      oM.Preserves o (glueAlong a b ha hb).inl ∧ oN.Preserves o (glueAlong a b ha hb).inr := by
  have hs := isSmooth_glueAlong ha hb ha' hb'
  have hs1 : (glueAlong a b ha hb).IsSmooth I 1 :=
    ⟨fun x hx => (hs.1 x hx).of_le hn, fun y hy => (hs.2 y hy).of_le hn⟩
  have hσ : ∀ x ∈ (glueAlong a b ha hb).U, oM.PreservesAt oN (glueAlong a b ha hb).σ x := by
    rintro _ ⟨w, rfl⟩
    refine Orientation.PreservesAt.of_comp_right (hao w) ?_
      ((hs1.1 _ (mem_range_self w)).mdifferentiableAt one_ne_zero)
      (((ha' w).contMDiffAt.of_le hn).mdifferentiableAt one_ne_zero)
    rw [show (glueAlong a b ha hb).σ ∘ a = b from funext (glueAlong_σ ha hb)]
    exact hbo w
  obtain ⟨o, ho, huniq⟩ := OpenGluing.existsUnique_orientation hs1 oM oN hσ
  exact ⟨o, (Orientation.preserves_sum_iff _ _ _ _).1 ho, fun o' ho' =>
    huniq o' ((Orientation.preserves_sum_iff _ _ _ _).2 ho')⟩

end Smooth

end FurtherNotions
