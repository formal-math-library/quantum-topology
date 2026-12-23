import Canon.Lemmas.FurtherNotions.FilledBordism.NeatFamily

/-!
# Moving a part of a bordism

A bordism with coloured boundary may be moved, away from its intervals, by a map that need not be
near the identity: the points go along segments, and further coordinates keep them apart.

## Main definitions and results

* `FurtherNotions.IsMove I O ι f`: the map `f` moves the part over `O` of the bordism `ι`.
* `FurtherNotions.moveMap χ T ι f a`: the bordism on the way from `ι` to `f`.
* `FurtherNotions.IsMove.injective_moveMap`, `FurtherNotions.IsMove.injective_differential_moveMap`: it is
  embedded.
-/

open Set Function Topology Filter HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {r n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {K : Fin n → ℕ}

/-- The differential of a map to `ℝ^r × ℝ^n`, with values in this space. -/
abbrev differential {r : ℕ} (g : M → (Fin r → ℝ) × (Fin n → ℝ)) (x : M) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
  mfderiv (𝓡 n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) g x

/-- The manifold `M`, embedded by `ι`, is a bordism with the intervals `I`, and the map `f` moves
its part over the open set `O`, which keeps away from the intervals.  The part of the bordism in the
half-space stays embedded there, and the rest stays on the other side of the hyperplane. -/
structure IsMove (I : ∀ i, IntSimplex (K i) 0) (O : Set (Fin n → ℝ))
    (ι f : M → (Fin (r + 1) → ℝ) × (Fin n → ℝ)) : Prop where
  isOpen : IsOpen O
  convex : Convex ℝ O
  closure_subset : ∀ t ∈ closure O, (t, ExtSimplex.vertex 0) ∈ boxFamily I
  notMem : ∀ t ∈ O, ∀ i j, (I i).a j (ExtSimplex.vertex 0) ≤ t i →
    ¬t i ≤ (I i).b j (ExtSimplex.vertex 0)
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin n → ℝ)) ∞ ι
  injective : Injective ι
  injective_mfderiv x : Injective (differential ι x)
  mem_box x : ((ι x).2, ExtSimplex.vertex 0) ∈ boxFamily I
  isCompact : ∀ C, IsCompact C → (∀ t ∈ C, (t, ExtSimplex.vertex 0) ∈ boxFamily I) →
    IsCompact ((fun x => (ι x).2) ⁻¹' C)
  isBounded : Bornology.IsBounded (range fun x => (ι x).1)
  cut : ∀ x i j, (I i).a j (ExtSimplex.vertex 0) ≤ (ι x).2 i →
    (ι x).2 i ≤ (I i).b j (ExtSimplex.vertex 0) → ∀ w : Fin n → ℝ,
      ∃ v, ∀ i', i ≤ i' → (differential ι x v).2 i' = w i'
  cut_wall : ∀ x i j, (ι x).1 0 = 0 → (I i).a j (ExtSimplex.vertex 0) ≤ (ι x).2 i →
    (ι x).2 i ≤ (I i).b j (ExtSimplex.vertex 0) →
      ∃ v, (differential ι x v).1 0 ≠ 0 ∧ ∀ i', i ≤ i' → (differential ι x v).2 i' = 0
  contMDiff_right : ContMDiff (𝓡 n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin n → ℝ)) ∞ f
  eventuallyEq x : (ι x).2 ∉ O → f =ᶠ[𝓝 x] ι
  mem_of_mem x : (ι x).2 ∈ O → (f x).2 ∈ O
  injOn : InjOn f {x | 0 ≤ (ι x).1 0}
  injective_mfderiv_right x : 0 ≤ (ι x).1 0 → Injective (differential f x)
  sign_eq x : SignType.sign ((f x).1 0) = SignType.sign ((ι x).1 0)
  exists_pos x : (ι x).1 0 = 0 →
    ∃ v, 0 < (differential ι x v).1 0 ∧ 0 < (differential f x v).1 0

/-- The size of the further coordinates at the time `a`. -/
def blockSize (χ : (Fin n → ℝ) → ℝ) (a : ℝ) (y : (Fin (r + 1) → ℝ) × (Fin n → ℝ)) : ℝ :=
  a * (1 - a) * χ y.2 + expNegInvGlue (-y.1 0)

/-- The bordism on the way from `ι` to `f`, at the time `a`.  The further coordinates are those of
`ι` under the linear isomorphism `T`. -/
def moveMap (χ : (Fin n → ℝ) → ℝ)
    (T : ((Fin (r + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin q))
    (ι f : M → (Fin (r + 1) → ℝ) × (Fin n → ℝ)) (a : ℝ) :
    M → (Fin (r + 1 + (q + 1)) → ℝ) × (Fin n → ℝ) :=
  withBlock (fun x => (1 - a) • ι x + a • f x) (fun x => blockSize χ a (ι x)) fun x => T (ι x)

variable {I : ∀ i, IntSimplex (K i) 0} {O : Set (Fin n → ℝ)}
  {ι f : M → (Fin (r + 1) → ℝ) × (Fin n → ℝ)} {χ : (Fin n → ℝ) → ℝ}
  {T : ((Fin (r + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin q)}

theorem contDiff_blockSize (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ fun z : ℝ × ((Fin (r + 1) → ℝ) × (Fin n → ℝ)) => blockSize χ z.1 z.2 := by
  have h := expNegInvGlue.contDiff (n := ⊤)
  unfold blockSize
  fun_prop

theorem blockSize_nonneg (hχ0 : ∀ t, 0 ≤ χ t) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (y : (Fin (r + 1) → ℝ) × (Fin n → ℝ)) : 0 ≤ blockSize χ a y :=
  add_nonneg (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.2 ha.2)) (hχ0 _)) (expNegInvGlue.nonneg _)

/-- The further coordinates vanish in the half-space, at the ends of the movement and off the
support. -/
theorem blockSize_eq_zero_iff (hχ0 : ∀ t, 0 ≤ χ t) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {y : (Fin (r + 1) → ℝ) × (Fin n → ℝ)} :
    blockSize χ a y = 0 ↔ 0 ≤ y.1 0 ∧ (a = 0 ∨ a = 1 ∨ χ y.2 = 0) := by
  rw [blockSize, add_eq_zero_iff_of_nonneg (mul_nonneg (mul_nonneg ha.1 (sub_nonneg.2 ha.2))
    (hχ0 _)) (expNegInvGlue.nonneg _), expNegInvGlue.zero_iff_nonpos, neg_nonpos, mul_eq_zero,
    mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), or_assoc, and_comm]

namespace IsMove

variable (h : IsMove I O ι f) (hχ : ContDiff ℝ ∞ χ) (hχO : support χ = O) (hχ0 : ∀ t, 0 ≤ χ t)

include h

theorem hasMFDerivAt_segment (a : ℝ) (x : M) : HasMFDerivAt (𝓡 n)
    𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin n → ℝ)) (fun x => (1 - a) • ι x + a • f x) x
      ((1 - a) • differential ι x + a • differential f x) :=
  ((h.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.const_smul (1 - a)).add
    ((h.contMDiff_right.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt.const_smul a)

theorem contMDiff_segment (a : ℝ) : ContMDiff (𝓡 n) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin n → ℝ)) ∞
    fun x => (1 - a) • ι x + a • f x :=
  ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := 1 - a)).smul h.contMDiff).add
    ((contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := a)).smul h.contMDiff_right)

theorem contMDiff_coordinates
    (T : ((Fin (r + 1) → ℝ) × (Fin n → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin q)) :
    ContMDiff (𝓡 n) (𝓡 q) ∞ fun x => T (ι x) :=
  T.contDiff.contMDiff.comp h.contMDiff

include hχ

theorem contMDiff_blockSize (a : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => blockSize χ a (ι x) :=
  ((contDiff_blockSize hχ).comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp h.contMDiff

/-- The movement is smooth. -/
theorem contMDiff_moveMap :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, (Fin (r + 1 + (q + 1)) → ℝ) × (Fin n → ℝ)) ∞
      (fun z : ℝ × M => moveMap χ T ι f z.1 z.2) := by
  have h₁ := h.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (M := ℝ) (N := M))
  have h₂ := h.contMDiff_right.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 n) (M := ℝ) (N := M))
  refine contMDiff_withBlock (((contMDiff_const.sub contMDiff_fst).smul h₁).add
    (contMDiff_fst.smul h₂)) ?_ (T.contDiff.contMDiff.comp h₁)
  exact (contDiff_blockSize hχ).contMDiff.comp (contMDiff_fst.prodMk_space h₁)

include hχ0

/-- Where the further coordinates vanish, so do their differentials. -/
theorem differential_moveMap {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) {x : M}
    (hx : blockSize χ a (ι x) = 0) (v : EuclideanSpace ℝ (Fin n)) :
    differential (moveMap χ T ι f a) x v =
      padProd (r + 1) _ n ((1 - a) • differential ι x v + a • differential f x v) := by
  let V := (Fin (r + 1) → ℝ) × (Fin n → ℝ)
  let B : V → Fin (q + 1) → ℝ := fun y => blockSize χ a y • Fin.cons 1 (T y)
  have hc : HasFDerivAt (blockSize χ a) (0 : V →L[ℝ] ℝ) (ι x) := by
    have h₁ : DifferentiableAt ℝ (blockSize χ a) (ι x) := ((contDiff_blockSize hχ).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have h₂ : IsLocalMin (blockSize χ a) (ι x) :=
      Eventually.of_forall fun y => hx.trans_le (blockSize_nonneg hχ0 ha y)
    exact h₂.fderiv_eq_zero ▸ h₁.hasFDerivAt
  have hB : HasFDerivAt B (0 : V →L[ℝ] Fin (q + 1) → ℝ) (ι x) := by
    have h₁ : DifferentiableAt ℝ (fun y : V => (Fin.cons 1 (T y) : Fin (q + 1) → ℝ)) (ι x) := by
      refine differentiableAt_pi.2 (Fin.cases ?_ fun i => ?_)
      · exact differentiableAt_const _
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp T.toContinuousLinearMap).differentiableAt
    refine (hc.smul h₁.hasFDerivAt).congr_fderiv ?_
    rw [hx]
    simp
  have h₁ := (h.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
  have h₃ := ((padProd (r + 1) (r + 1 + (q + 1)) n).hasMFDerivAt.comp x
    (h.hasMFDerivAt_segment a x)).add
      ((lastBlockProd (r + 1) (q + 1) n).hasMFDerivAt.comp x (hB.hasMFDerivAt.comp x h₁))
  refine (DFunLike.congr_fun h₃.mfderiv v).trans ?_
  exact (congrArg (_ + ·) (map_zero (lastBlockProd (r + 1) (q + 1) n))).trans (add_zero _)

omit hχ hχ0 in
theorem differential_eq {x : M} (hx : (ι x).2 ∉ O) : differential f x = differential ι x :=
  (h.eventuallyEq x hx).mfderiv_eq

include hχO

/-- The bordism stays immersed. -/
theorem injective_differential_moveMap {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (x : M) :
    Injective (differential (moveMap χ T ι f a) x) := by
  by_cases hx : blockSize χ a (ι x) = 0
  · have hpad := padProd_injective (Nat.le_add_right (r + 1) (q + 1)) n
    suffices hi : Injective ((1 - a) • differential ι x + a • differential f x) from fun v w hvw =>
      hi (hpad ((h.differential_moveMap hχ hχ0 ha hx v).symm.trans
        (hvw.trans (h.differential_moveMap hχ hχ0 ha hx w))))
    obtain ⟨h₀, rfl | rfl | h₁⟩ := (blockSize_eq_zero_iff hχ0 ha).1 hx
    · simpa using h.injective_mfderiv x
    · simpa using h.injective_mfderiv_right x h₀
    · rw [h.differential_eq (fun hO => (hχO ▸ hO : (ι x).2 ∈ support χ) h₁), ← add_smul,
        sub_add_cancel, one_smul]
      exact h.injective_mfderiv x
  · refine injective_mfderiv_withBlock (h.contMDiff_segment a) (h.contMDiff_blockSize hχ a)
      (h.contMDiff_coordinates T) ?_ hx
    have h₁ := T.toContinuousLinearMap.hasMFDerivAt.comp x
      (h.contMDiff.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt
    exact h₁.mfderiv ▸ T.injective.comp (h.injective_mfderiv x)

omit hχ in
/-- The bordism stays embedded. -/
theorem injective_moveMap {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : Injective (moveMap χ T ι f a) := by
  intro x y hxy
  have he : Injective fun x => T (ι x) := T.injective.comp h.injective
  by_cases hx : blockSize χ a (ι x) = 0
  · by_cases hy : blockSize χ a (ι y) = 0
    · have h₁ : (1 - a) • ι x + a • f x = (1 - a) • ι y + a • f y := by
        refine padProd_injective (Nat.le_add_right (r + 1) (q + 1)) n ?_
        simpa only [moveMap, withBlock, hx, hy, zero_smul, map_zero, add_zero] using hxy
      have hf {x : M} (h₂ : χ (ι x).2 = 0) : f x = ι x :=
        (h.eventuallyEq x fun hO => (hχO ▸ hO : (ι x).2 ∈ support χ) h₂).self_of_nhds
      obtain ⟨h₀, rfl | rfl | h₂⟩ := (blockSize_eq_zero_iff hχ0 ha).1 hx
      · exact h.injective (by simpa using h₁)
      · exact h.injOn h₀ ((blockSize_eq_zero_iff hχ0 ha).1 hy).1 (by simpa using h₁)
      · obtain ⟨h₀', rfl | rfl | h₃⟩ := (blockSize_eq_zero_iff hχ0 ha).1 hy
        · exact h.injective (by simpa using h₁)
        · exact h.injOn h₀ h₀' (by simpa using h₁)
        · rw [hf h₂, hf h₃, ← add_smul, ← add_smul, sub_add_cancel, one_smul, one_smul] at h₁
          exact h.injective h₁
    · exact (eq_of_withBlock_eq he hy hxy.symm).symm
  · exact eq_of_withBlock_eq he hx hxy

end IsMove

end FurtherNotions
