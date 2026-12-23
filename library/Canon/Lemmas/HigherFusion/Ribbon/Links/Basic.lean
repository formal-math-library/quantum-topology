import Canon.Lemmas.HigherFusion.Ribbon.Regions.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# Link maps that are fibre bundles over the walls

The link map of a constructible bundle is a fibre bundle over the walls of the special fibre.  For a
framed map this is a condition at every point: near the point, the side of the wall on which the
image lies depends only on the side of a surface on which the point lies.  This surface is the
wall of the source if the point lies on one, and else it is transversal to the fibres.

## Main definitions

* `HigherFusion.Region.IsClean X W f F x`: this condition at the point `x`.

## Main results

* `HigherFusion.Region.IsClean.comp`: composites satisfy it.
* `HigherFusion.Region.IsFramedMap.isClean_of_det_ne_zero`,
  `HigherFusion.Region.IsFramedMap.isClean_of_mem_wall`: regular maps satisfy it.
-/

open Filter Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Region

variable {P Q : ParameterSpace}

/-- Near the point `x` of `X` the function `h` is smooth, and its derivative in the position at `x`
is `h'`. -/
def HasSmoothDeriv (X : Set P.Space) (h : P.Space → ℝ) (h' : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (x : P.Space) : Prop :=
  (∃ O ∈ 𝓝 x, ContDiffOn ℝ ∞ (fun v => h (P.point v)) (P.point ⁻¹' (X ∩ O))) ∧
    HasFDerivWithinAt (fun z => h (z, x.2)) h' {z | (z, x.2) ∈ X} x.1

/-- The map `f` from `X`, with walls `W` and the derivative `F` at the point `x`, is a fibre bundle
near `x` over the horizontal plane through the image of `x`: the side of this plane on which the
image lies depends only on the side of a surface on which the point lies.  The surface is the
horizontal plane if `x` lies on a wall, and else it is smooth and transversal to the fibres of the
first two coordinates. -/
def IsClean (X W : Set P.Space) (f : P.Space → Fin 3 → ℝ) (F : Matrix (Fin 3) (Fin 3) ℝ)
    (x : P.Space) : Prop :=
  ∃ (h : P.Space → ℝ) (p : SignType → SignType),
    (∀ᶠ y in 𝓝[X] x, SignType.sign (f y 2 - f x 2) = p (SignType.sign (h y))) ∧
      ((x ∈ W ∧ ∀ y, h y = y.1 2 - x.1 2) ∨ (x ∉ W ∧ ∃ h', HasSmoothDeriv X h h' x ∧
        ∃ v, (F *ᵥ v) 0 = 0 ∧ (F *ᵥ v) 1 = 0 ∧ h' v ≠ 0))

section

variable {X X' W W' : Set P.Space} {f f' : P.Space → Fin 3 → ℝ} {F F' : Matrix (Fin 3) (Fin 3) ℝ}
  {x : P.Space} {h : P.Space → ℝ} {h' : (Fin 3 → ℝ) →L[ℝ] ℝ}

/-- Smoothness near a point concerns only the points near it. -/
theorem HasSmoothDeriv.congr (H : HasSmoothDeriv X h h' x) (hX : X' =ᶠ[𝓝 x] X) :
    HasSmoothDeriv X' h h' x := by
  obtain ⟨⟨O, hO, H⟩, H'⟩ := H
  refine ⟨⟨_, inter_mem hO hX, H.mono fun v hv => ⟨hv.2.2.mp hv.1, hv.2.1⟩⟩,
    (hasFDerivWithinAt_congr_set ?_).2 H'⟩
  exact (continuous_id.prodMk continuous_const).continuousAt.eventually hX

/-- Smooth functions restrict to subsets. -/
theorem HasSmoothDeriv.mono (H : HasSmoothDeriv X h h' x) (hX : X' ⊆ X) :
    HasSmoothDeriv X' h h' x := by
  obtain ⟨⟨O, hO, H⟩, H'⟩ := H
  exact ⟨⟨O, hO, H.mono fun v hv => ⟨hX hv.1, hv.2⟩⟩, H'.mono fun _ hz => hX hz⟩

/-- The condition concerns only the points near `x`, and only the first two rows of the
derivative. -/
theorem IsClean.congr (h : IsClean X W f F x) (hx : x ∈ X) (hX : 𝓝[X'] x = 𝓝[X] x)
    (hW : x ∈ W ↔ x ∈ W') (hf : ∀ᶠ y in 𝓝[X] x, f' y 2 = f y 2)
    (hF : ∀ v, (F *ᵥ v) 0 = (F' *ᵥ v) 0 ∧ (F *ᵥ v) 1 = (F' *ᵥ v) 1) : IsClean X' W' f' F' x := by
  obtain ⟨h, p, hp, hh⟩ := h
  refine ⟨h, p, hX ▸ (hp.and hf).mono fun y hy => ?_, hh.imp (And.imp_left hW.1)
    (And.imp (mt hW.2) fun ⟨h', H, v, h₀, h₁, hv⟩ => ⟨h', H.congr
      (nhdsWithin_eq_iff_eventuallyEq.1 hX), v, (hF v).1 ▸ h₀, (hF v).2 ▸ h₁, hv⟩)⟩
  rw [hy.2, hf.self_of_nhdsWithin hx, hy.1]

/-- The condition for a family gives that for its members and for other families. -/
theorem IsClean.pull {θ : Q.Point → P.Point} (hθ : ParameterSpace.IsSmooth θ) {Y : Set Q.Space}
    {y : Q.Space} (hY : ∀ z ∈ Y, (z.1, θ z.2) ∈ X) (h : IsClean X W f F (y.1, θ y.2)) :
    IsClean Y {z | (z.1, θ z.2) ∈ W} (fun z => f (z.1, θ z.2)) F y := by
  obtain ⟨h, p, hp, hh⟩ := h
  have hc : Continuous fun z : Q.Space => (z.1, θ z.2) :=
    continuous_fst.prodMk (hθ.continuous.comp continuous_snd)
  refine ⟨fun z => h (z.1, θ z.2), p, (tendsto_nhdsWithin_iff.2 ⟨hc.continuousWithinAt,
    eventually_mem_nhdsWithin.mono hY⟩).eventually hp, hh.imp (And.imp_right fun H z => H _)
      (And.imp_right fun ⟨h', ⟨⟨O, hO, H⟩, H'⟩, hv⟩ => ⟨h', ⟨⟨_, hc.continuousAt hO, ?_⟩,
        H'.mono fun w hw => hY _ hw⟩, hv⟩)⟩
  refine (H.comp (f := fun v : (Fin 3 → ℝ) × Q.Vec => (v.1, P.vec (θ (Q.retract v.2))))
    (contDiff_fst.prodMk (ContDiff.comp hθ contDiff_snd)).contDiffOn fun v hv => ?_).congr
      fun v hv => congrArg h (P.point_vec _).symm
  exact (congrArg (· ∈ X ∩ O) (P.point_vec (v.1, θ (Q.retract v.2)))).mpr ⟨hY _ hv.1, hv.2⟩

end

variable {R K N : Region P} {U V : Set P.Space} {ψ φ : P.Space → Fin 3 → ℝ}
  {A B : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} {x : P.Space}

/-- A framed map takes points of `X` near `x` to points of `Y` near the image. -/
theorem IsFramedMap.tendsto_nhdsWithin (hf : IsFramedMap R K U ψ A) {X Y : Set P.Space}
    (hX : X ⊆ U) (hY : ∀ y ∈ X, (ψ y, y.2) ∈ Y) (hx : x ∈ U) :
    Tendsto (fun y => (ψ y, y.2)) (𝓝[X] x) (𝓝[Y] (ψ x, x.2)) := by
  have h : ContinuousOn ψ U := Map.continuousOn_ψ ⟨_, _, _, hf⟩
  exact tendsto_nhdsWithin_iff.2 ⟨((h x hx).mono hX).prodMk continuous_snd.continuousWithinAt,
    eventually_mem_nhdsWithin.mono hY⟩

/-- Smooth functions of the image are smooth. -/
theorem HasSmoothDeriv.comp {X Y : Set P.Space} {h : P.Space → ℝ} {h' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (H : HasSmoothDeriv Y h h' (ψ x, x.2)) (hf : IsFramedMap R K U ψ A) (hX : X ⊆ U)
    (hY : ∀ y ∈ X, (ψ y, y.2) ∈ Y) (hx : x ∈ U) : HasSmoothDeriv X (fun y => h (ψ y, y.2))
      (h'.comp (Matrix.toLin' (A x 0)).toContinuousLinearMap) x := by
  obtain ⟨⟨O, hO, H⟩, H'⟩ := H
  obtain ⟨O', -, hO'⟩ := hf.exists_isOpen
  refine ⟨⟨_, mem_nhdsWithin_iff_eventually.1 ((hf.tendsto_nhdsWithin subset_rfl
    (fun _ _ => mem_univ _) hx).eventually (mem_nhdsWithin_of_mem_nhds hO)), ?_⟩,
    H'.comp (f := fun z => ψ (z, x.2)) (g := fun z => h (z, x.2)) x.1
      ((hf.hasFDerivWithinAt x hx).mono fun z hz => (hO'.le (hX hz)).2) fun z => hY _⟩
  exact H.comp (g := fun v => h (P.point v)) (f := fun v => (ψ (P.point v), v.2))
    ((hf.contDiffOn.mono fun v hv => hX hv.1).prodMk contDiff_snd.contDiffOn)
      fun v hv => ⟨hY _ hv.1, hv.2 (hX hv.1)⟩

/-- Off the walls of the source, framed maps satisfy the condition where they are regular. -/
theorem IsFramedMap.isClean_of_det_ne_zero (hf : IsFramedMap R K U ψ A) (S : Set P.Point)
    (hx : x ∈ U) (hR : x ∉ R.wall) (hd : (A x 0).det ≠ 0) :
    IsClean {y ∈ U | y.2 ∈ S} R.wall ψ (A x 0) x := by
  let π : (Fin 3 → ℝ) →L[ℝ] ℝ := .proj 2
  have H : HasSmoothDeriv univ (fun y : P.Space => y.1 2 - ψ x 2) π (ψ x, x.2) :=
    ⟨⟨univ, univ_mem, ((π.contDiff.comp contDiff_fst).sub contDiff_const).contDiffOn⟩,
      (π.hasFDerivAt.sub_const _).hasFDerivWithinAt⟩
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hd)) (Pi.single 2 1)
  refine ⟨_, id, .of_forall fun _ => rfl, .inr ⟨hR, _, H.comp hf (fun y hy => hy.1)
    (fun _ _ => mem_univ _) hx, v, by simp [hv], by simp [hv], ?_⟩⟩
  simp [π, hv]

/-- Where a framed map is regular on a wall, it satisfies the condition if the walls are
horizontal. -/
theorem IsFramedMap.isClean_of_mem_wall (hf : IsFramedMap R K U ψ A) (S : Set P.Point)
    (hx : x ∈ U) (hR : x ∈ R.wall) (hd : (A x 0).det ≠ 0)
    (hflat : ∀ᶠ y in 𝓝[{y ∈ U | y.2 ∈ S}] x, (∀ t ∈ uIcc (x.1 2) (y.1 2),
      (Function.update y.1 2 t, y.2) ∈ U) ∧ (Function.update y.1 2 (x.1 2), y.2) ∈ R.wall)
    (hK : ∀ᶠ z in 𝓝[{z | z.2 ∈ S}] (ψ x, x.2), z ∈ K.wall → z.1 2 = ψ x 2) :
    IsClean {y ∈ U | y.2 ∈ S} R.wall ψ (A x 0) x := by
  obtain ⟨O', -, hO'⟩ := hf.exists_isOpen
  have hrow (M : Matrix (Fin 3) (Fin 3) ℝ) : (M *ᵥ Pi.single 2 1) 2 = M 2 2 := by simp
  -- the slope of the height in the vertical direction
  have hc : A x 0 2 2 ≠ 0 := fun hc => by
    obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hd)) (Pi.single 2 1)
    have h := (hf.cut x hx hR).2.1 (v - v 2 • Pi.single 2 1) (by simp)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hv, Pi.sub_apply, Pi.smul_apply, hrow, hc] at h
    simp at h
  have hA : ContinuousWithinAt (fun y => A x 0 2 2 * A y 0 2 2) U x := by
    have h : ContinuousWithinAt (fun y => A y 0) U x := (hf.continuousOn (x, 0) ⟨hx, trivial⟩).comp
      (f := fun y => (y, (0 : unitInterval))) (by fun_prop) fun y hy => ⟨hy, mem_univ _⟩
    exact continuousWithinAt_const.mul
      ((continuous_id.matrix_elem 2 2).continuousAt.comp_continuousWithinAt h)
  obtain ⟨O, hO, hxO, hpos⟩ := mem_nhdsWithin.1 (hA.eventually_const_lt (mul_self_pos.2 hc))
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds hxO)
  obtain ⟨δ, hδ, hu⟩ := Metric.mem_nhds_iff.1 hu
  have hk : ∀ᶠ y in 𝓝[{y ∈ U | y.2 ∈ S}] x,
      SignType.sign (A x 0 2 2 * (ψ y 2 - ψ (Function.update y.1 2 (x.1 2), y.2) 2)) =
        SignType.sign (y.1 2 - x.1 2) := by
    filter_upwards [hflat, nhdsWithin_le_nhds (prod_mem_nhds (Metric.ball_mem_nhds _ hδ) hv)]
      with y hy hy'
    have hseg : ∀ t ∈ uIcc (x.1 2) (y.1 2),
        0 < A x 0 2 2 * A (Function.update y.1 2 t, y.2) 0 2 2 := fun t ht => by
      refine hpos ⟨huv ⟨hu ((dist_pi_lt_iff hδ).2 fun i => ?_), hy'.2⟩, hy.1 t ht⟩
      have hi := (dist_pi_lt_iff hδ).1 hy'.1 i
      change dist (Function.update y.1 2 t i) (x.1 i) < δ
      by_cases h : i = 2
      · subst h
        rw [Function.update_self]
        exact (dist_comm t _ ▸ Real.dist_left_le_of_mem_uIcc ht).trans_lt (dist_comm (y.1 2) _ ▸ hi)
      · rwa [Function.update_of_ne h]
    have hder : ∀ t ∈ uIcc (x.1 2) (y.1 2),
        HasDerivWithinAt (fun t => A x 0 2 2 * ψ (Function.update y.1 2 t, y.2) 2)
          (A x 0 2 2 * A (Function.update y.1 2 t, y.2) 0 2 2) (uIcc (x.1 2) (y.1 2)) t :=
        fun t ht => by
      have h := HasFDerivWithinAt.comp_hasDerivWithinAt (l := fun w => ψ (w, y.2)) t
        (hf.hasFDerivWithinAt _ (hy.1 t ht)) (hasDerivAt_update y.1 2 t).hasDerivWithinAt
          fun r hr => (hO'.le (hy.1 r hr)).2
      exact ((hasDerivWithinAt_pi.1 h 2).congr_deriv (hrow _)).const_mul _
    have hmono : StrictMonoOn (fun t => A x 0 2 2 * ψ (Function.update y.1 2 t, y.2) 2)
        (uIcc (x.1 2) (y.1 2)) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_uIcc _ _)
        (fun t ht => (hder t ht).continuousWithinAt)
        (fun t ht => (hder t (interior_subset ht)).mono interior_subset)
        fun t ht => hseg t (interior_subset ht)
    have h : (Function.update y.1 2 (y.1 2), y.2) = y := Prod.ext (Function.update_eq_self 2 _) rfl
    rcases lt_trichotomy (x.1 2) (y.1 2) with hlt | heq | hgt
    · have := hmono left_mem_uIcc right_mem_uIcc hlt
      simp only [h] at this
      rw [sign_pos (sub_pos.2 hlt), sign_pos]
      linarith
    · rw [heq, h, sub_self, mul_zero, sub_self]
    · have := hmono right_mem_uIcc left_mem_uIcc hgt
      simp only [h] at this
      rw [sign_neg (sub_neg.2 hgt), sign_neg]
      linarith
  refine ⟨fun y => y.1 2 - x.1 2, fun s => SignType.sign (A x 0 2 2) * s, ?_,
    .inl ⟨hR, fun _ => rfl⟩⟩
  have hw : ∀ᶠ y in 𝓝[{y ∈ U | y.2 ∈ S}] x, ψ (Function.update y.1 2 (x.1 2), y.2) 2 = ψ x 2 := by
    have hc : Continuous fun y : P.Space => (Function.update y.1 2 (x.1 2), y.2) := by fun_prop
    have ht : Tendsto (fun y : P.Space => (Function.update y.1 2 (x.1 2), y.2))
        (𝓝[{y ∈ U | y.2 ∈ S}] x) (𝓝[{y ∈ U | y.2 ∈ S}] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (hc.tendsto' x x (Prod.ext (Function.update_eq_self 2 _) rfl)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [hflat, self_mem_nhdsWithin] with y hy hyS
        exact ⟨hy.1 _ left_mem_uIcc, hyS.2⟩
    filter_upwards [hflat, ht.eventually ((hf.tendsto_nhdsWithin (fun y hy => hy.1)
      (fun y hy => hy.2) hx).eventually hK)] with y hy hy'
    exact hy' (hf.cut _ (hy.1 _ left_mem_uIcc) hy.2).1
  filter_upwards [hk, hw] with y h h'
  rw [← h, h', sign_mul, ← mul_assoc, ← sign_mul, sign_pos (mul_self_pos.2 hc), one_mul]

/-- **Composites of framed maps satisfy the condition.** -/
theorem IsClean.comp (hf : IsFramedMap R K U ψ A) {K' : Region P} (hg : IsFramedMap K' N V φ B)
    {S : Set P.Point} (hx : x ∈ U) (hV : (ψ x, x.2) ∈ V)
    (cf : IsClean {y ∈ U | y.2 ∈ S} R.wall ψ (A x 0) x)
    (cg : IsClean {y ∈ V | y.2 ∈ S} K.wall φ (B (ψ x, x.2) 0) (ψ x, x.2))
    (hK : K.wall = K'.wall := by rfl) :
    IsClean {y | (y ∈ U ∧ (ψ y, y.2) ∈ V) ∧ y.2 ∈ S} R.wall (fun y => φ (ψ y, y.2))
      (B (ψ x, x.2) 0 * A x 0) x := by
  obtain ⟨h₁, p₁, s₁, a₁⟩ := cf
  obtain ⟨h₂, p₂, s₂, a₂⟩ := cg
  let X : Set P.Space := {y | (y ∈ U ∧ (ψ y, y.2) ∈ V) ∧ y.2 ∈ S}
  have hXU : X ⊆ U := fun y hy => hy.1.1
  have hXY : ∀ y ∈ X, (ψ y, y.2) ∈ {y ∈ V | y.2 ∈ S} := fun y hy => ⟨hy.1.2, hy.2⟩
  have hX : 𝓝[X] x ≤ 𝓝[{y ∈ U | y.2 ∈ S}] x := nhdsWithin_mono x fun y hy => ⟨hy.1.1, hy.2⟩
  have ht := hf.tendsto_nhdsWithin hXU hXY hx
  -- where the first map is regular
  have key {k : P.Space → ℝ} {k' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hr : x ∉ R.wall)
      (hd : (A x 0).det ≠ 0) (hk : HasSmoothDeriv {y ∈ V | y.2 ∈ S} k k' (ψ x, x.2))
      (s : ∀ᶠ y in 𝓝[{y ∈ V | y.2 ∈ S}] (ψ x, x.2), SignType.sign (φ y 2 - φ (ψ x, x.2) 2) =
        p₂ (SignType.sign (k y)))
      (hu : ∃ u, (B (ψ x, x.2) 0 *ᵥ u) 0 = 0 ∧ (B (ψ x, x.2) 0 *ᵥ u) 1 = 0 ∧ k' u ≠ 0) :
      IsClean X R.wall (fun y => φ (ψ y, y.2)) (B (ψ x, x.2) 0 * A x 0) x := by
    obtain ⟨u, h₀, h₁, hu⟩ := hu
    obtain ⟨v, rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hd)) u
    rw [Matrix.mulVec_mulVec] at h₀ h₁
    exact ⟨_, p₂, ht.eventually s, .inr ⟨hr, _, hk.comp hf hXU hXY hx, v, h₀, h₁, hu⟩⟩
  rcases a₂ with ⟨hw, e₂⟩ | ⟨hw, k', hk, hu⟩
  · have s : ∀ᶠ y in 𝓝[X] x, SignType.sign (φ (ψ y, y.2) 2 - φ (ψ x, x.2) 2) =
        p₂ (p₁ (SignType.sign (h₁ y))) := by
      filter_upwards [ht.eventually s₂, hX s₁] with y h h'
      rw [h, e₂, ← h']
    rcases a₁ with ⟨hr, e₁⟩ | ⟨hr, h', hh, v, hv₀, hv₁, hv⟩
    · exact ⟨h₁, p₂ ∘ p₁, s, .inl ⟨hr, e₁⟩⟩
    · by_cases hd : (A x 0).det = 0
      · have e : A x 0 *ᵥ v = 0 := by
          funext i
          fin_cases i
          exacts [hv₀, hv₁, (hf.singular x hx hd).2 v]
        refine ⟨h₁, p₂ ∘ p₁, s, .inr ⟨hr, h', hh.mono fun y hy => ⟨hy.1.1, hy.2⟩, v, ?_⟩⟩
        rw [← Matrix.mulVec_mulVec, e, Matrix.mulVec_zero]
        exact ⟨rfl, rfl, hv⟩
      · let π : (Fin 3 → ℝ) →L[ℝ] ℝ := .proj 2
        obtain rfl := funext e₂
        refine key (k' := π) hr hd ⟨⟨univ, univ_mem, ((π.contDiff.comp contDiff_fst).sub
          contDiff_const).contDiffOn⟩, (π.hasFDerivAt.sub_const _).hasFDerivWithinAt⟩ s₂ ?_
        · obtain ⟨w, hw₂, hw₀, hw₁⟩ := (hg.cut _ hV (hK ▸ hw)).2.2 (B (ψ x, x.2) 0 *ᵥ Pi.single 2 1)
          refine ⟨Pi.single 2 1 - w, ?_, ?_, ?_⟩
          · rw [Matrix.mulVec_sub, Pi.sub_apply, hw₀, sub_self]
          · rw [Matrix.mulVec_sub, Pi.sub_apply, hw₁, sub_self]
          · simp [π, hw₂]
  · refine key (fun hr => hw (hf.cut x hx hr).1) (fun hd => hw (hf.singular x hx hd).1) hk s₂ hu

end HigherFusion.Region

end
