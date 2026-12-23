import Canon.Lemmas.FurtherNotions.FredholmK.BandClass

/-!
# Bands in a sum of twisted Hilbert bundles

Band maps to the summands of a twisted Hilbert bundle give a band map to the bundle, so the class of
second gradations in Karoubi's group is additive.

## Main results

* `FurtherNotions.TwistedHilbertBundle.Splitting.isBandMap_join`: the band map.
* `FurtherNotions.TwistedHilbertBundle.Splitting.bandClass_eq_add`: additivity.
-/

noncomputable section

open KTheory Matrix Bundle
open scoped InnerProductSpace

namespace FurtherNotions

namespace TwistedHilbertBundle.Splitting

variable {τ : EquivariantTwist} {H H₁ H₂ : TwistedHilbertBundle τ} (S : H.Splitting H₁ H₂)

/-- The same splitting with the summands exchanged. -/
def swap : H.Splitting H₂ H₁ where
  fst := S.snd
  snd := S.fst
  norm_sq x v := by rw [add_comm, S.norm_sq]
  surjective x v₂ v₁ := by
    obtain ⟨v, h₁, h₂⟩ := S.surjective x v₁ v₂
    exact ⟨v, h₂, h₁⟩
  fst_op := S.snd_op
  snd_op := S.fst_op
  fst_grading := S.snd_grading
  snd_grading := S.fst_grading

/-- Vectors with equal projections are equal. -/
lemma eq_of_proj {x : τ.space} {v w : H.fiber} (h₁ : S.fst x v = S.fst x w)
    (h₂ : S.snd x v = S.snd x w) : v = w := by
  have h := S.norm_sq x (v - w)
  rw [map_sub, map_sub, h₁, h₂, sub_self, sub_self, norm_zero, norm_zero] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)))

/-- The inner products of the projections add up. -/
lemma inner_add (x : τ.space) (v w : H.fiber) :
    ⟪S.fst x v, S.fst x w⟫_ℂ + ⟪S.snd x v, S.snd x w⟫_ℂ = ⟪v, w⟫_ℂ := by
  let f : H.fiber →ₗᵢ[ℂ] WithLp 2 (H₁.fiber × H₂.fiber) :=
    { toLinearMap := (WithLp.linearEquiv 2 ℂ _).symm.toLinearMap.comp
        ((S.fst x).toLinearMap.prod (S.snd x).toLinearMap)
      norm_map' := fun v => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
        exact S.norm_sq x v }
  exact (WithLp.prod_inner_apply _ _).symm.trans (f.inner_map_map v w)

/-- The inclusion of the first summand. -/
def inl (x : τ.space) : H₁.fiber →L[ℂ] H.fiber := (S.fst x).adjoint

/-- The inclusion moves across the inner product. -/
lemma inner_inl (x : τ.space) (v : H₁.fiber) (w : H.fiber) :
    ⟪S.inl x v, w⟫_ℂ = ⟪v, S.fst x w⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

/-- The projections of a vector of the first summand. -/
lemma proj_inl (x : τ.space) (v : H₁.fiber) :
    S.fst x (S.inl x v) = v ∧ S.snd x (S.inl x v) = 0 := by
  obtain ⟨w, h₁, h₂⟩ := S.surjective x v 0
  have e : S.inl x v = w := ext_inner_right ℂ fun y => by
    rw [S.inner_inl, ← S.inner_add x w, h₁, h₂, inner_zero_left, add_zero]
  rw [e]
  exact ⟨h₁, h₂⟩

/-- The inclusion depends continuously on the point. -/
lemma continuous_inl : Continuous S.inl :=
  (ContinuousLinearMap.adjoint (𝕜 := ℂ)).continuous.comp S.fst.continuous

/-- The inclusion commutes with the actions. -/
lemma op_inl (e : τ.extension.carrier) (x : τ.space) (v : H₁.fiber) :
    H.op e x (S.inl x v) = S.inl (τ.act (τ.extension.ext.rightHom e) x) (H₁.op e x v) :=
  S.eq_of_proj (by rw [S.fst_op, (S.proj_inl _ _).1, (S.proj_inl _ _).1])
    (by rw [S.snd_op, (S.proj_inl _ _).2, (S.proj_inl _ _).2, map_zero])

/-- The inclusion carries the gradation along. -/
lemma grading_inl (x : τ.space) (v : H₁.fiber) :
    H.grading x (S.inl x v) = S.inl x (H₁.grading x v) :=
  S.eq_of_proj (by rw [S.fst_grading, (S.proj_inl _ _).1, (S.proj_inl _ _).1])
    (by rw [S.snd_grading, (S.proj_inl _ _).2, (S.proj_inl _ _).2, map_zero])

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {B : BandFrame τ n} {s : τ.space → Matrix n n ℂ} {u : τ.space → n → H₁.fiber}
  {B' : BandFrame τ m} {s' : τ.space → Matrix m m ℂ} {u' : τ.space → m → H₂.fiber}

/-- Maps to the first summand are maps to the sum. -/
lemma isBandHom_inl (h : H₁.IsBandHom B s u) : H.IsBandHom B s fun x i => S.inl x (u x i) where
  sign := h.sign
  continuous := continuous_pi fun i =>
    S.continuous_inl.clm_apply ((continuous_apply i).comp h.continuous)
  proj x j := by
    rw [← h.proj x j]
    simp
  equivariant e x j := by
    rw [S.op_inl, h.equivariant]
    simp
  graded x j := by
    rw [S.grading_inl, h.graded]
    simp

/-- The vectors of two families in the summands. -/
def join (u : τ.space → n → H₁.fiber) (u' : τ.space → m → H₂.fiber) (x : τ.space) :
    n ⊕ m → H.fiber :=
  Sum.elim (fun i => S.inl x (u x i)) fun i => S.swap.inl x (u' x i)

omit [DecidableEq n] [DecidableEq m] in
/-- The squared pairings with the joined vectors. -/
lemma sum_join (x : τ.space) (w : H.fiber) :
    ∑ j, ‖⟪S.join u u' x j, w⟫_ℂ‖ ^ 2 =
      ∑ j, ‖⟪u x j, S.fst x w⟫_ℂ‖ ^ 2 + ∑ j, ‖⟪u' x j, S.snd x w⟫_ℂ‖ ^ 2 := by
  simp only [Fintype.sum_sum_type, join, Sum.elim_inl, Sum.elim_inr, inner_inl]
  rfl

/-- **Band maps to the summands give a band map to the sum.** -/
lemma isBandMap_join (h : H₁.IsBandMap B s u) (h' : H₂.IsBandMap B' s' u') :
    H.IsBandMap (B.sum B') (fun x => fromBlocks (s x) 0 0 (s' x)) (S.join u u') where
  toIsBandHom := (S.isBandHom_inl h.toIsBandHom).sum (S.swap.isBandHom_inl h'.toIsBandHom)
  contraction x w := by
    rw [S.sum_join, ← S.norm_sq x w]
    exact add_le_add (h.contraction x _) (h'.contraction x _)

variable {η : H.SecondGradation} {η₁ : H₁.SecondGradation} {η₂ : H₂.SecondGradation}

/-- Projections that carry the second gradation along carry the difference along. -/
lemma fst_diff (h₁ : ∀ x v, S.fst x (η.toFun x v) = η₁.toFun x (S.fst x v)) (x : τ.space)
    (v : H.fiber) : S.fst x (η.diff x v) = η₁.diff x (S.fst x v) := by
  rw [SecondGradation.diff_apply, map_sub, h₁, S.fst_grading, SecondGradation.diff_apply]

/-- **The class of a second gradation is additive.** -/
theorem bandClass_eq_add [CompactSpace τ.space] [τ.kernel.FiniteIndex]
    (h₁ : ∀ x v, S.fst x (η.toFun x v) = η₁.toFun x (S.fst x v))
    (h₂ : ∀ x v, S.snd x (η.toFun x v) = η₂.toFun x (S.snd x v))
    (hk : ∀ x, IsCompactOperator (η.diff x)) (hk₁ : ∀ x, IsCompactOperator (η₁.diff x))
    (hk₂ : ∀ x, IsCompactOperator (η₂.diff x)) :
    η.bandClass hk = η₁.bandClass hk₁ + η₂.bandClass hk₂ := by
  have d₁ := S.fst_diff h₁
  have d₂ : ∀ x v, S.snd x (η.diff x v) = η₂.diff x (S.snd x v) := S.swap.fst_diff h₂
  obtain ⟨n, _, _, B, s, u, h, hu⟩ := SecondGradation.exists_isBandMap (F := fun _ => η₁)
    (η₁.toFun.continuous.comp continuous_snd) fun _ => hk₁
  obtain ⟨m, _, _, B', s', u', h', hu'⟩ := SecondGradation.exists_isBandMap (F := fun _ => η₂)
    (η₂.toFun.continuous.comp continuous_snd) fun _ => hk₂
  have hc : η.IsCaptured (S.join u u') := fun x v => by
    rw [S.sum_join, ← S.norm_sq x (η.diff x v), ← S.norm_sq x v, d₁, d₂]
    linarith [hu 0 x (S.fst x v), hu' 0 x (S.snd x v)]
  have k := (h.isGapped_compress η₁ (hu 0)).isSign_flatField
  have k' := (h'.isGapped_compress η₂ (hu' 0)).isSign_flatField
  have e : η.compress (fun x => fromBlocks (s x) 0 0 (s' x)) (S.join u u') =
      fun x => fromBlocks (η₁.compress s u x) 0 0 (η₂.compress s' u' x) := funext fun x => by
    have i₂ : ∀ v w, ⟪S.swap.inl x v, w⟫_ℂ = ⟪v, S.snd x w⟫_ℂ := S.swap.inner_inl x
    have p₂ : ∀ v, S.snd x (S.swap.inl x v) = v ∧ S.fst x (S.swap.inl x v) = 0 := S.swap.proj_inl x
    ext (i | i) (j | j) <;>
      simp [SecondGradation.compress, gram, join, S.inner_inl, i₂, d₁, d₂, S.proj_inl, p₂]
  rw [SecondGradation.bandClass_eq _ hk (S.isBandMap_join h h') hc,
    SecondGradation.bandClass_eq _ hk₁ h (hu 0), SecondGradation.bandClass_eq _ hk₂ h' (hu' 0),
    IsBandMap.cls, signClass_congr _ _ (k.sum k') (by
      rw [e, flatField_fromBlocks (h.isGapped_compress η₁ (hu 0))
        (h'.isGapped_compress η₂ (hu' 0))])]
  exact signClass_sum h.sign k h'.sign k'

end TwistedHilbertBundle.Splitting

end FurtherNotions

end
