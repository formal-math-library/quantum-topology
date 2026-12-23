/-
Borders of a strip moving between the two triangles of a long rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.MovedBlocks

/-!
# The orientation while a strip moves along the neck

With a window of the neck kept just below the upper puncture, the first triangle with the strip at
any time below the window and the second triangle patch to the rectangle.  The borders of the
three pieces, the middle one moved with the strip, frame all the way with one bound, and at both
ends they are, up to a small error, the borders pushed at the middle of the neck.  So orientations
of the rectangles agree on the pushed borders at both ends of the way.

## Main results

* `FloerTheory.RectangleSigns.exists_sign_eq_moved_strip`: the orientations at both ends.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripTargets stripForms StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential
  IsTriangleStaticPotential IsTriangleFraming IsSideSmall incomingField outgoingField
  triangleModelMap triangleSpaces stripSpaces triangleTargetSubmodule triangleEval movedTarget
  movedTarget_mem sideBorder sideShift sideCut)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {T : NeckLength} {u W R δ : ℝ} {a b m m' c e : Fin d → ℝ}
  {S₁ S' S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {sgn : NeckSignFunction d}

/-- Along the way of the strip the potentials are potentials, patched below the upper puncture from
the first triangle with the strip and the second. -/
theorem exists_movedStrip_isPatched (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hm' : IsGeneric m') (hS₁ : IsTrianglePotential a b m S₁)
    (h₁ : IsTriangleStaticPotential a b m R S₁) (hS' : IsPotential m m' S')
    (h' : IsStatic m m' R S') (hS₂ : IsTrianglePotential m' c e S₂)
    (h₂ : IsTriangleStaticPotential m' c e R S₂) {f f' : StripBorder d}
    (hf : IsTriangleFraming f S₁) (hf' : IsModelFraming f' S') :
    ∃ c₀ K C L, 1 ≤ c₀ ∧ 0 ≤ K ∧ ∀ U ≥ L, ∀ T : NeckLength, 10 * U ≤ (T : ℝ) →
      ∀ h : IsNeckCut T ((T : ℝ) - U / 4) (U / 2), ∀ V : ℝ, U ≤ V → V ≤ (T : ℝ) - U →
        IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e]
            (movedStripPotential (T : ℝ) S₁ S' S₂ V) ∧
          (cutPatching d h).IsPatched
            (rectangleModelMap (neckHeight_le T) (movedStripPotential (T : ℝ) S₁ S' S₂ V))
            (triangleModelMap d (outgoingField S₁ S' V)) (triangleModelMap d S₂) c₀
            (K / (U / 2)) ∧
          FarFloer.Signs.HasInverse (W := TriangleW d) rep (triangleSpaces d)
            (triangleModelMap d (outgoingField S₁ S' V)) (f.append (sideBorder 1 f' V)) C := by
  obtain ⟨C, LC, hin⟩ := exists_hasInverse_moved ha hb hm hm' hS₁ h₁ hS' h' hf hf'
  obtain ⟨c₀, K, hc₀, hK, hpatch⟩ := exists_isPatched_cutPatching d
  obtain ⟨Lp, hpot⟩ := exists_isRectanglePotential_movedStrip a b c e m m' R
  refine ⟨c₀, K, C, max LC (max Lp (max (4 * R) 8)), hc₀, hK,
    fun U hU T hT h V hV hV' => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hU
  obtain ⟨u₁, u₂, u₃, u₄⟩ := hU
  have hR := h₁.1
  have hS := hpot V (u₂.trans hV) T (by linarith) S₁ S' S₂ hS₁ h₁ hS' h' hS₂ h₂
  obtain ⟨hX, hi⟩ := hin V (u₁.trans hV)
  refine ⟨hS, hpatch T _ _ h _ _ _ _ _ _ (isLeadMap_rectangleModelMap hS)
    (FarFloer.Signs.coeFn_triangleModelMap hX) (FarFloer.Signs.coeFn_triangleModelMap hS₂)
    (fun x _ hx => movedStripPotential_eq_bottom h' h₂ (by linarith) (by linarith))
    (fun x _ hx => by
      rw [movedStripPotential_eq_top h' h₂ (by linarith) (by linarith) (x := x) (by linarith)]
      rfl), hi⟩

/-- An interpolation at its first end. -/
theorem interpolation_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (x y z : E) :
    x + ((1 - (0 : ℝ)) • (y - x) + (0 : ℝ) • z) = y := by
  simp

/-- An interpolation at its last end. -/
theorem interpolation_one {E : Type*} [AddCommGroup E] [Module ℝ E] (x y z : E) :
    x + ((1 - (1 : ℝ)) • z + (1 : ℝ) • (y - x)) = y := by
  simp

/-- The forms pushed at the middle with the strip at the last corner of the first triangle. -/
theorem comp_res_bottom_end (h : IsNeckCut T u W) {f f' : StripBorder d}
    {ℓf : Fin f.n → TriangleW d →L[ℝ] ℝ} (hℓf : ∀ i w, ℓf i w = f.Q (rep w) i)
    {x : Fin f'.n → ℝ × ℝ} {l : Fin f'.n → (Fin d → ℂ) →L[ℝ] ℝ}
    (hQ : ∀ i, (fun w => f'.Q w i) = fun w => l i (w (x i))) {U : ℝ}
    {ℓl : Fin (f.append (sideBorder 1 f' U)).n → TriangleW d →L[ℝ] ℝ}
    (hℓl : ∀ i w, ℓl i w = (f.append (sideBorder 1 f' U)).Q (rep w) i)
    (hq : ∀ i, (stripMovedForms ℓf x l U i).comp (cutPatching d (isNeckCut_self T)).resW =
      (stripMovedForms ℓf x l U i).comp (cutPatching d h).resW) (i : Fin (f.n + f'.n)) :
    (stripMovedForms ℓf x l U i).comp (cutPatching d h).resW =
      (ℓl i).comp (cutPatching d (isNeckCut_self T)).resW :=
  (hq i).symm.trans (congrArg
    (fun q : TriangleW d →L[ℝ] ℝ => q.comp (cutPatching d (isNeckCut_self T)).resW)
    (ContinuousLinearMap.ext fun w => (stripMovedForms_eq hℓf hQ U i w).trans (hℓl i w).symm))

/-- The potentials along the way of the strip are continuous, and their two ends are glued from
two triangles. -/
theorem movedStrip_way (h₁ : IsTriangleStaticPotential a b m R S₁) (hS' : IsPotential m m' S')
    (h' : IsStatic m m' R S') (h₂ : IsTriangleStaticPotential m' c e R S₂) {U : ℝ} (hRU : R ≤ U)
    (hU : 2 * U + R ≤ (T : ℝ))
    (hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e]
      (movedStripPotential (T : ℝ) S₁ S' S₂ (U + τ * ((T : ℝ) - 2 * U)))) :
    ContinuousOn (fun τ => rectangleModelMap (neckHeight_le T)
        (movedStripPotential (T : ℝ) S₁ S' S₂ (U + τ * ((T : ℝ) - 2 * U)))) (Icc 0 1) ∧
      movedStripPotential (T : ℝ) S₁ S' S₂ (U + 0 * ((T : ℝ) - 2 * U)) =
        gluedPotential (T : ℝ) (outgoingField S₁ S' U) S₂ ∧
      movedStripPotential (T : ℝ) S₁ S' S₂ (U + 1 * ((T : ℝ) - 2 * U)) =
        gluedPotential (T : ℝ) S₁ (incomingField S' S₂ U) := by
  have hR := h₁.1
  refine ⟨continuousOn_rectangleModelMap hS fun τ₀ hτ₀ ε hε =>
    eventually_norm_movedStrip_sub_le h₁ hS' h' h₂ (by fun_prop) (fun τ hτ => ?_) hτ₀ hε, ?_, ?_⟩
  · obtain ⟨hl, hr⟩ := mem_wayTimes (T := T) (U := U) (by linarith) hτ
    exact ⟨by linarith, by linarith⟩
  · rw [zero_mul, add_zero]
    exact movedStripPotential_eq_left h' h₂ hRU (by linarith) (by linarith)
  · rw [movedStripPotential_eq_right h₁ h' (by linarith) (by linarith)]
    congr 2
    ring

/-- The constants of the way. -/
theorem exists_wayConstants (C₁ C₂ : ℝ) {c₀ : ℝ} (hc₀ : 1 ≤ c₀) (m₁ m₂ : ℕ) :
    ∃ M₀ θ δ, C₁ ≤ M₀ ∧ C₂ ≤ M₀ ∧ 0 < θ ∧ 0 < δ ∧ 10001 * δ + c₀ * (500 * δ) = θ ∧
      ∀ η ≤ θ, 2 * c₀ * M₀ * (η + ((m₁ : ℝ) + m₂) * θ) ≤ 1 / 2 := by
  have hM : 0 ≤ max C₁ (max C₂ 0) := (le_max_right C₂ 0).trans (le_max_right _ _)
  set θ := 1 / (4 * (c₀ * max C₁ (max C₂ 0) + 1) * (((m₁ : ℝ) + m₂) + 1)) with hθ
  have hθ0 : 0 < θ := by positivity
  refine ⟨max C₁ (max C₂ 0), θ, θ / (10001 + 500 * c₀), le_max_left _ _,
    (le_max_left _ _).trans (le_max_right _ _), hθ0, by positivity, by field_simp,
    fun η hη => two_mul_le_half (zero_le_one.trans hc₀) hM (by positivity) hθ hη rfl⟩

/-- The second triangle is framed with one bound. -/
theorem exists_hasInverse_top (hm' : IsGeneric m') (hc : IsGeneric c) (he : IsGeneric e)
    (hS₂ : IsTrianglePotential m' c e S₂) {f'' : StripBorder d} (hf'' : IsTriangleFraming f'' S₂) :
    ∃ C, FarFloer.Signs.HasInverse (W := TriangleW d) rep (triangleSpaces d)
      (triangleModelMap d S₂) f'' C := by
  obtain ⟨C₂, htop⟩ := FarFloer.Signs.exists_hasInverse_triangle (K := ({()} : Set Unit))
    isCompact_singleton hm' hc he (S := fun _ => S₂) (fun _ _ => hS₂)
    (fun _ _ ε hε => Eventually.of_forall fun _ _ _ => by simpa using hε.le) (fun _ _ => hf'')
  exact ⟨C₂, htop () rfl⟩

/-- **The orientations at both ends of the way of the strip agree** on the pushed borders, with
those of the three pieces bracketed from the left. -/
theorem exists_sign_eq_moved_strip (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hm' : IsGeneric m') (hc : IsGeneric c) (he : IsGeneric e)
    (hs : ∀ T : NeckLength, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e] (sgn T))
    (hS₁ : IsTrianglePotential a b m S₁) (h₁ : IsTriangleStaticPotential a b m R S₁)
    (hS' : IsPotential m m' S') (h' : IsStatic m m' R S') (hS₂ : IsTrianglePotential m' c e S₂)
    (h₂ : IsTriangleStaticPotential m' c e R S₂) {f f' f'' : StripBorder d}
    (hf : IsTriangleFraming f S₁) (hf' : IsModelFraming f' S') (hf'' : IsTriangleFraming f'' S₂) :
    ∃ U₁, ∀ U₀ ≥ U₁, ∀ (hψl : ∀ j, (f.append (sideBorder 1 f' U₀)).ψ j ∈ triangleTargetSubmodule d)
      (hψr : ∀ j, (sideBorder (-1) f' U₀).ψ j ∈ triangleTargetSubmodule d)
      (ℓl : Fin (f.append (sideBorder 1 f' U₀)).n → TriangleW d →L[ℝ] ℝ)
      (ℓf : Fin f.n → TriangleW d →L[ℝ] ℝ)
      (ℓr : Fin (sideBorder (-1) f' U₀).n → TriangleW d →L[ℝ] ℝ)
      (ℓt : Fin f''.n → TriangleW d →L[ℝ] ℝ),
      (∀ i w, ℓl i w = (f.append (sideBorder 1 f' U₀)).Q (rep w) i) →
      (∀ i w, ℓf i w = f.Q (rep w) i) →
      (∀ i w, ℓr i w = (sideBorder (-1) f' U₀).Q (rep w) i) →
      (∀ i w, ℓt i w = f''.Q (rep w) i) →
      ∀ᶠ T : NeckLength in atTop,
        sgn T (gluedPotential (T : ℝ) (outgoingField S₁ S' U₀) S₂)
          ((pushBorder (trianglePatching d T).cutE (trianglePatching d T).resW
            (fun j => (triangleSpaces d).tgt ⟨_, hψl j⟩) ℓl
            (f.append (sideBorder 1 f' U₀)).M).append
          (pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW'
            (fun j => (triangleSpaces d).tgt ⟨f''.ψ j, hf''.1 j⟩) ℓt f''.M)) =
        sgn T (gluedPotential (T : ℝ) S₁ (incomingField S' S₂ U₀))
          (((pushBorder (trianglePatching d T).cutE (trianglePatching d T).resW
            (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓf f.M).append
          (pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW'
            (fun j => (triangleSpaces d).tgt ⟨_, hψr j⟩) ℓr (sideBorder (-1) f' U₀).M)).append
          (pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW'
            (fun j => (triangleSpaces d).tgt ⟨f''.ψ j, hf''.1 j⟩) ℓt f''.M)) := by
  -- the bounds of the pieces
  have hR := h₁.1
  obtain ⟨c₀, K₀, C₁, L₀, hc₀, hK₀, hway⟩ :=
    exists_movedStrip_isPatched ha hb hm hm' hS₁ h₁ hS' h' hS₂ h₂ hf hf'
  obtain ⟨C₂, -, hψt, ℓt₀, hℓt₀, At, hAt, hAtn⟩ := exists_hasInverse_top hm' hc he hS₂ hf''
  obtain ⟨M₀, θ, δ₀, hM₁, hM₂, hθ0, hδ₀0, hδ₀θ, hsmallη⟩ :=
    exists_wayConstants C₁ C₂ hc₀ (f.m + f'.m) f''.m
  -- the times
  obtain ⟨Rf, hRf⟩ := FarFloer.Signs.exists_isSideSmall 1 hf.1 hf.2.1 hδ₀0
  obtain ⟨r, Lr, hmoved⟩ := FarFloer.Signs.exists_isSideSmall_moved hf'.1 hf'.2.1 hδ₀0
  obtain ⟨Rt, hRt⟩ := FarFloer.Signs.exists_isSideSmall (-1) hf''.1 hf''.2.1 hδ₀0
  choose Lm hLm using fun j => exists_norm_middle_sub_le (hf'.1 j) hδ₀0
  choose x' l' hx' hQ' using hf'.2.1
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop (4 * R + 1),
    eventually_ge_atTop 8, eventually_ge_atTop (|Rf| + 2), eventually_ge_atTop (2 * |Rt|),
    eventually_ge_atTop (2 * |r| + 4), eventually_ge_atTop Lr,
    eventually_ge_atTop (2 * K₀ / θ),
    eventually_all.2 fun j => eventually_ge_atTop (Lm j),
    eventually_all.2 fun i => eventually_ge_atTop (4 * |(x' i).2| + 1)]
    with U₀ uL uR u8 uf ut ur uLr uK um ux
  intro hψl hψr ℓl ℓf ℓr ℓt hℓl hℓf hℓr hℓt
  filter_upwards [tendsto_neckLength.eventually_ge_atTop (10 * U₀)] with T hT
  have hcut := isNeckCut_upper u8 hT
  have hway' := hway U₀ uL T hT hcut
  rw [← cutPatching_self]
  let P := cutPatching d hcut
  let P₀ := cutPatching d (isNeckCut_self T)
  let V : ℝ → ℝ := fun τ => U₀ + τ * ((T : ℝ) - 2 * U₀)
  have hVI : ∀ τ ∈ Icc (0 : ℝ) 1, U₀ ≤ V τ ∧ V τ ≤ (T : ℝ) - U₀ := fun τ hτ =>
    mem_wayTimes (by linarith) hτ
  have hV0 : V 0 = U₀ := show U₀ + 0 * _ = U₀ by rw [zero_mul, add_zero]
  have hV1 : V 1 = (T : ℝ) - U₀ := show U₀ + 1 * _ = _ by ring
  have hVc : ContinuousOn V (Icc 0 1) :=
    continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  let S : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ =>
    movedStripPotential (T : ℝ) S₁ S' S₂ (V τ)
  have hS : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e] (S τ) :=
    fun τ hτ => (hway' (V τ) (hVI τ hτ).1 (hVI τ hτ).2).1
  obtain ⟨hSc, k0, k1⟩ :=
    movedStrip_way (T := T) h₁ hS' h' h₂ (U := U₀) (by linarith) (by linarith) hS
  -- the border of the first piece
  let eF : Fin f.m → TriangleE d := fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩
  let et : Fin f''.m → TriangleE d := fun j => (triangleSpaces d).tgt ⟨f''.ψ j, hf''.1 j⟩
  let er : Fin f'.m → TriangleE d := fun j => (triangleSpaces d).tgt
    ⟨movedTarget (-1) U₀ (f'.ψ j), movedTarget_mem (hf'.1 j) (-1) U₀⟩
  have hψb : ∀ v (j : Fin (f.m + f'.m)),
      (f.append (sideBorder 1 f' v)).ψ j ∈ triangleTargetSubmodule d := fun v j => by
    show Fin.append f.ψ (fun j => movedTarget 1 v (f'.ψ j)) j ∈ _
    induction j using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact hf.1 j
    | right j => simp only [Fin.append_right]; exact movedTarget_mem (hf'.1 j) 1 _
  have heb : ∀ v, stripMovedVectors eF hf'.1 v = fun j : Fin (f.m + f'.m) =>
      (triangleSpaces d).tgt ⟨(f.append (sideBorder 1 f' v)).ψ j, hψb v j⟩ := fun v =>
    funext fun j => stripMovedVectors_eq hf.1 hf'.1 v j (hψb v j)
  have hqb := stripMovedForms_eq hℓf hQ'
  let Rb : ℝ := 2 * (T : ℝ) - 5 * U₀ / 4 - 1
  have hsmall₁ : ∀ τ ∈ Icc (0 : ℝ) 1, IsSideSmall 1 Rb δ₀ (f.append (sideBorder 1 f' (V τ))) :=
    fun τ hτ => FarFloer.Signs.isSideSmall_append
      (hRf Rb (by simp only [Rb]; linarith [le_abs_self Rf]))
      (hmoved 1 (V τ) (by linarith [(hVI τ hτ).1]) Rb
        (by simp only [Rb]; linarith [(hVI τ hτ).2, le_abs_self r]))
  have hsmall₀ : IsSideSmall 1 ((T : ℝ) / 2 - 1) δ₀ (f.append (sideBorder 1 f' U₀)) :=
    FarFloer.Signs.isSideSmall_append (hRf _ (by linarith [le_abs_self Rf]))
      (hmoved 1 U₀ (by linarith) _ (by linarith [le_abs_self r]))
  have hsmallF := hRf ((T : ℝ) / 2 - 1) (by linarith [le_abs_self Rf])
  have hsmallT := hRt (U₀ / 2) (by linarith [le_abs_self Rt])
  have wFirst : Rb < 2 * ((T : ℝ) - U₀ / 4) - 3 * (U₀ / 2) / 2 := by simp only [Rb]; linarith
  have clearFirst := clear_both_first (T := T) (R := (T : ℝ) / 2 - 1) (u := (T : ℝ) - U₀ / 4)
    (W := U₀ / 2) (by linarith) (by linarith)
  obtain ⟨dF, qF⟩ := cutPatching_sub_le (isNeckCut_self T) hcut (k := false) hf.1 hℓf hsmallF
    clearFirst
  obtain ⟨d₀, q₀⟩ := cutPatching_sub_le (isNeckCut_self T) hcut (k := false) (hψb U₀)
    (hqb U₀) hsmall₀ clearFirst
  -- the blocks
  let e₁ : Fin (f.m + f'.m) → RectangleE d (2 * (T : ℝ)) :=
    Fin.append (fun j => P₀.cutE (eF j)) fun j => P₀.cutE' (er j)
  let eG : ℝ → Fin (f.m + f'.m) → RectangleE d (2 * (T : ℝ)) := fun τ j =>
    P.cutE (stripMovedVectors eF hf'.1 (V τ) j) +
      ((1 - τ) •
          (P₀.cutE (stripMovedVectors eF hf'.1 U₀ j) - P.cutE (stripMovedVectors eF hf'.1 U₀ j)) +
        τ • (e₁ j - P.cutE (stripMovedVectors eF hf'.1 ((T : ℝ) - U₀) j)))
  have hend₀ : ∀ j, ‖P₀.cutE (stripMovedVectors eF hf'.1 U₀ j) -
      P.cutE (stripMovedVectors eF hf'.1 U₀ j)‖ ≤ 500 * δ₀ := fun j => by
    rw [congrFun (heb U₀) j]
    exact (d₀ j).trans (by linarith)
  have hend₁ := norm_top_end_sub_le (δ' := 500 * δ₀) hcut hf'.1 (eF := eF) (U := U₀)
    (fun j => (dF j).trans (by linarith))
    fun j => (hLm j U₀ (um j) T _ _ hcut (by linarith) (by linarith)).trans (by linarith)
  obtain rfl : ℓt₀ = ℓt :=
    funext fun i => ContinuousLinearMap.ext fun w => (hℓt₀ i w).trans (hℓt i w).symm
  have hW' : (0 : ℝ) < U₀ / 2 := by linarith
  have hη : K₀ / (U₀ / 2) ≤ θ := div_half_le hθ0 (by linarith) uK
  have hP : ∀ τ ∈ Icc (0 : ℝ) 1, P.IsPatched (rectangleModelMap (neckHeight_le T) (S τ))
      (triangleModelMap d (outgoingField S₁ S' (V τ))) (triangleModelMap d S₂) c₀
      (K₀ / (U₀ / 2)) := fun τ hτ => (hway' (V τ) (hVI τ hτ).1 (hVI τ hτ).2).2.1
  have hres := (hP 0 (left_mem_Icc.2 zero_le_one)).resE_le
  have hsecond := hδ₀θ ▸ isBlock_second_window hcut hf''.1 hℓt₀ hsmallT (by linarith) (by linarith)
    hc₀ ⟨hres.2, hres.1⟩ hδ₀0.le
  -- the way
  have key := sign_eq_moved_way (hs T) hS hSc
    (fun τ hτ => ((hS τ hτ).isFredholm_index (isGenericEnds_vec ha hb hc he) _).1) hcut hf.1 hf'.1
    hℓf hx' hQ' hVc (fun i τ hτ => by linarith [ux i, (hVI τ hτ).1, abs_nonneg (x' i).2]) hc₀ hP
    (M₀ := M₀) (fun τ hτ => by
      obtain ⟨h₀, hψ₀, q₀', hq₀, A, hA, hAn⟩ := (hway' (V τ) (hVI τ hτ).1 (hVI τ hτ).2).2.2
      exact ⟨h₀, hψ₀, q₀', hq₀, A, hA, hAn.trans hM₁⟩)
    hsmall₁ wFirst hend₀ hend₁ hδ₀θ hθ0.le (div_nonneg hK₀ hW'.le) (M'' := f''.M) hsecond
    ⟨At, hAt, hAtn.trans hM₂⟩
    (hsmallη _ hη)
  -- its ends
  have b0 := mk_eq_pushBorder (cut := P₀.cutE) (res := P₀.resW)
    (e := fun j => (triangleSpaces d).tgt ⟨_, hψl j⟩) (ℓ := ℓl) (eG := eG 0)
    (ℓG := fun i => (stripMovedForms ℓf x' l' (V 0) i).comp P.resW)
    (f.append (sideBorder 1 f' U₀)).M
    (fun j => by
      show P.cutE (stripMovedVectors eF hf'.1 (V 0) j) + _ = _
      rw [hV0, interpolation_zero, congrFun (heb U₀) j])
    (fun i => (congrArg (fun v => (stripMovedForms ℓf x' l' v i).comp P.resW) hV0).trans
      (comp_res_bottom_end hcut hℓf hQ' hℓl q₀ i))
  have b1 := mk_eq_pushBorder_append (cut := P₀.cutE) (cut' := P₀.cutE') (res := P₀.resW)
    (res' := P₀.resW') (e := eF) (ℓ := ℓf) (M := f.M) (e' := er) (ℓ' := ℓr)
    (M' := (sideBorder (-1) f' U₀).M) (eG := eG 1)
    (ℓG := fun i => (stripMovedForms ℓf x' l' (V 1) i).comp P.resW)
    (fun j => by
      show P.cutE (stripMovedVectors eF hf'.1 (V 1) j) + _ = _
      rw [hV1, interpolation_one])
    (fun i => (congrArg (fun v => (stripMovedForms ℓf x' l' v i).comp P.resW) hV1).trans
      (comp_res_top_end hcut hx' ux hT (by linarith)
        (fun i w => (hℓr i w).trans (congrFun (hQ' i) _)) qF i))
  refine (congrArg₂ (sgn T) k0.symm (congrArg (fun g => Border.append g _) b0.symm)).trans
    (key.symm.trans (congrArg₂ (sgn T) k1 ?_))
  exact congrArg (fun g => Border.append g _) b1

end FloerTheory.RectangleSigns

end
