/-
Change of base point on homotopy groups is an isomorphism of groups.
-/
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint

/-!
# Change of base point on homotopy groups

A path `γ` from `x₀` to `x₁` moves an `n`-loop at `x₁` to one at `x₀`
(`DeltaGeneratedQuillen.transport`).  The moved loop is the only one, up to homotopy, that is
homotopic to the given loop by a homotopy which runs along `γ` on the boundary of the cube
(`DeltaGeneratedQuillen.transport_eq_of_alongPath`).  Two such homotopies glue along a coordinate,
so for `n ≥ 1` the map is an isomorphism of groups.

## Main results

* `DeltaGeneratedQuillen.transport_mul`: the transport is multiplicative.
* `DeltaGeneratedQuillen.transportMulEquiv`: the transport as an isomorphism of groups.
-/

noncomputable section

namespace DeltaGeneratedQuillen

open scoped Topology unitInterval Topology.Homotopy
open GenLoop

universe u

variable {X : Type u} [TopologicalSpace X] {x₀ x₁ : X} {n : ℕ}

/-- The loop `δ` at `x₀` is homotopic to the loop `p` at `x₁` by a homotopy which, at every time
`t`, is `γ t` on the boundary of the cube. -/
def AlongPath (γ : Path x₀ x₁) (δ : Ω^ (Fin n) X x₀) (p : Ω^ (Fin n) X x₁) : Prop :=
  ∃ H : C(I × I^(Fin n), X), (∀ c, H (0, c) = δ c) ∧ (∀ c, H (1, c) = p c) ∧
    ∀ t, ∀ c ∈ Cube.boundary (Fin n), H (t, c) = γ t

/-- The factor growing from one half to one. -/
def growHalf : C(I, ℝ) := ⟨fun t => 1 / 2 + 1 / 2 * (t : ℝ), by fun_prop⟩

theorem growHalf_pos (t : I) : 0 < growHalf t := by
  show 0 < 1 / 2 + 1 / 2 * (t : ℝ)
  linarith [unitInterval.nonneg t]

theorem growHalf_le_one (t : I) : growHalf t ≤ 1 := by
  show 1 / 2 + 1 / 2 * (t : ℝ) ≤ 1
  linarith [unitInterval.le_one t]

/-- A loop moved along `γ` is homotopic to the loop it came from along `γ`. -/
theorem alongPath_transportLoop (γ : Path x₀ x₁) (p : Ω^ (Fin n) X x₁) :
    AlongPath γ (transportLoop γ p) p := by
  let G : C(I × ℝ, X) := ⟨fun q => γ (projI ((q.1 : ℝ) + 2 * (1 - q.2))),
    γ.continuous.comp (continuous_projI.comp ((continuous_subtype_val.comp continuous_fst).add
      (continuous_const.mul (continuous_const.sub continuous_snd))))⟩
  have hFG : ∀ t c, c ∈ Cube.boundary (Fin n) →
      (p.1.comp ContinuousMap.snd) (t, c) = G (t, growHalf t) := fun t c hc => by
    show p.1 c = γ (projI ((t : ℝ) + 2 * (1 - (1 / 2 + 1 / 2 * (t : ℝ)))))
    rw [show (t : ℝ) + 2 * (1 - (1 / 2 + 1 / 2 * (t : ℝ))) = 1 by ring,
      projI_of_one_le le_rfl, γ.target]
    exact p.2 c hc
  refine ⟨collar growHalf growHalf_pos _ G hFG, fun c => ?_, fun c => ?_, fun t c hc => ?_⟩
  · rw [transportLoop_eq]
    unfold transportFamily
    refine collar_eq (t := (0 : I)) (t' := (0 : I)) ?_ (fun _ => rfl) (fun r => ?_) c
    · show (1 / 2 : ℝ) + 1 / 2 * ((0 : I) : ℝ) = 1 / 2
      simp
    · show γ (projI (((0 : I) : ℝ) + 2 * (1 - r))) = γ (projI (2 - 2 * r))
      congr 2
      simp only [Set.Icc.coe_zero]
      ring
  · rw [collar_apply, show growHalf 1 = (1 : ℝ) by simp [growHalf]; norm_num,
      if_pos (rad_le_one c), scl_one]
    rfl
  · rw [collar_boundary growHalf_le_one t hc]
    show γ (projI ((t : ℝ) + 2 * (1 - 1))) = γ t
    simp [projI]

/-- A loop homotopic to `p` along `γ` represents the transport of `p`. -/
theorem transport_eq_of_alongPath {γ : Path x₀ x₁} {δ : Ω^ (Fin n) X x₀}
    {p : Ω^ (Fin n) X x₁} (h : AlongPath γ δ p) :
    transport γ n (Quotient.mk' p) = Quotient.mk' δ := by
  obtain ⟨H, h0, h1, hH⟩ := h
  -- first stage: the part of `γ` up to `t` on the collar, the homotopy at time `t` inside
  let G : C(I × ℝ, X) := ⟨fun q => γ (projI ((q.1 : ℝ) * (2 - 2 * q.2))),
    γ.continuous.comp (continuous_projI.comp ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.sub (continuous_const.mul continuous_snd))))⟩
  have hFG : ∀ t c, c ∈ Cube.boundary (Fin n) → H (t, c) = G (t, half t) := fun t c hc => by
    rw [hH t c hc]
    show γ t = γ (projI ((t : ℝ) * (2 - 2 * (1 / 2))))
    norm_num [projI]
  let K₁ := collar half (fun _ => by norm_num [half]) H G hFG
  -- second stage: the loop `δ` grows back to the whole cube
  let K₂ := collar growHalf growHalf_pos (δ.1.comp ContinuousMap.snd) (ContinuousMap.const _ x₀)
    fun _ c hc => δ.2 c hc
  have hK₁ : ∀ t : I, ∀ c ∈ Cube.boundary (Fin n), K₁ (t, c) = x₀ := fun t c hc => by
    show collar _ _ H G hFG (t, c) = x₀
    rw [collar_boundary (fun _ => by norm_num [half]) t hc]
    show γ (projI ((t : ℝ) * (2 - 2 * 1))) = x₀
    simp [projI_zero]
  have hK₂ : ∀ t : I, ∀ c ∈ Cube.boundary (Fin n), K₂ (t, c) = x₀ := fun t c hc =>
    collar_boundary growHalf_le_one t hc
  have e₀ : ∀ c, K₁ (0, c) = K₂ (0, c) := fun c => by
    refine collar_eq (t := (0 : I)) (t' := (0 : I)) ?_ (fun c => h0 c) (fun r => ?_) c
    · show (1 / 2 : ℝ) = 1 / 2 + 1 / 2 * ((0 : I) : ℝ)
      simp
    · show γ (projI (((0 : I) : ℝ) * (2 - 2 * r))) = x₀
      simp [projI_zero]
  have e₁ : ∀ c, K₁ (1, c) = transportLoop γ p c := fun c => by
    rw [transportLoop_eq]
    unfold transportFamily
    refine collar_eq (t := (1 : I)) (t' := (0 : I)) rfl (fun c => h1 c) (fun r => ?_) c
    show γ (projI (((1 : I) : ℝ) * (2 - 2 * r))) = γ (projI (2 - 2 * r))
    simp
  have e₂ : ∀ c, K₂ (1, c) = δ c := fun c => by
    show (if rad c ≤ growHalf 1 then δ.1 (scl (growHalf 1) c) else x₀) = δ c
    rw [show growHalf 1 = (1 : ℝ) by simp [growHalf]; norm_num,
      if_pos (rad_le_one c), scl_one]
    rfl
  have H₁ : ContinuousMap.HomotopyRel (K₁.curry 0) (transportLoop γ p).1
      (Cube.boundary (Fin n)) :=
    homotopyRelOf K₁ (fun _ => rfl) e₁ fun t c hc => (hK₁ t c hc).trans (hK₁ 0 c hc).symm
  have H₂ : ContinuousMap.HomotopyRel (K₁.curry 0) δ.1 (Cube.boundary (Fin n)) :=
    homotopyRelOf K₂ (fun c => (e₀ c).symm) e₂ fun t c hc =>
      (hK₂ t c hc).trans (hK₁ 0 c hc).symm
  exact Quotient.sound ⟨H₁.symm.trans H₂⟩

/-- The coordinate `i` of a point of the cube stretched by `s ↦ 2 * s - k`, clamped. -/
def stretchPt (i : Fin n) (k : ℝ) (c : I^(Fin n)) : I^(Fin n) :=
  Function.update c i (projI (2 * (c i : ℝ) - k))

theorem continuous_stretchPt (i : Fin n) (k : ℝ) : Continuous (stretchPt i k) :=
  continuous_id.update i (continuous_projI.comp
    ((continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const))

theorem transAt_apply (i : Fin n) (f g : Ω^ (Fin n) X x₀) (c : I^(Fin n)) :
    transAt i f g c =
      if (c i : ℝ) ≤ 1 / 2 then f (stretchPt i 0 c) else g (stretchPt i 1 c) := by
  simp only [transAt, GenLoop.coe_copy, stretchPt, projI, sub_zero]

theorem stretchPt_mem_boundary {i : Fin n} {c : I^(Fin n)} (hc : c ∈ Cube.boundary (Fin n)) :
    ((c i : ℝ) ≤ 1 / 2 → stretchPt i 0 c ∈ Cube.boundary (Fin n)) ∧
      (¬ (c i : ℝ) ≤ 1 / 2 → stretchPt i 1 c ∈ Cube.boundary (Fin n)) := by
  obtain ⟨j, hj⟩ := hc
  rcases eq_or_ne j i with rfl | hne
  · refine ⟨fun h => ⟨j, Or.inl ?_⟩, fun h => ⟨j, Or.inr ?_⟩⟩ <;>
      rcases hj with hj | hj <;> rw [hj] at h <;> norm_num at h <;>
        norm_num [stretchPt, projI, hj]
  · exact ⟨fun _ => ⟨j, by simpa [stretchPt, Function.update_of_ne hne] using hj⟩,
      fun _ => ⟨j, by simpa [stretchPt, Function.update_of_ne hne] using hj⟩⟩

/-- Homotopies along one path glue along a coordinate. -/
theorem AlongPath.transAt {γ : Path x₀ x₁} {δ δ' : Ω^ (Fin n) X x₀}
    {p p' : Ω^ (Fin n) X x₁} (h : AlongPath γ δ p) (h' : AlongPath γ δ' p') (i : Fin n) :
    AlongPath γ (GenLoop.transAt i δ δ') (GenLoop.transAt i p p') := by
  obtain ⟨H, h0, h1, hH⟩ := h
  obtain ⟨G, g0, g1, hG⟩ := h'
  have hl : Continuous fun q : I × I^(Fin n) => H (q.1, stretchPt i 0 q.2) :=
    H.continuous.comp (continuous_fst.prodMk ((continuous_stretchPt i 0).comp continuous_snd))
  have hr : Continuous fun q : I × I^(Fin n) => G (q.1, stretchPt i 1 q.2) :=
    G.continuous.comp (continuous_fst.prodMk ((continuous_stretchPt i 1).comp continuous_snd))
  let K : C(I × I^(Fin n), X) :=
    ⟨fun q => if (q.2 i : ℝ) ≤ 1 / 2 then H (q.1, stretchPt i 0 q.2)
      else G (q.1, stretchPt i 1 q.2),
      hl.if_le hr (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
        continuous_const fun q hq => by
          rw [hH q.1 _ ⟨i, Or.inr ?_⟩, hG q.1 _ ⟨i, Or.inl ?_⟩] <;>
            simp [stretchPt, projI, hq]⟩
  refine ⟨K, fun c => ?_, fun c => ?_, fun t c hc => ?_⟩
  · rw [transAt_apply]
    exact ite_congr rfl (fun _ => h0 _) (fun _ => g0 _)
  · rw [transAt_apply]
    exact ite_congr rfl (fun _ => h1 _) (fun _ => g1 _)
  · show (if (c i : ℝ) ≤ 1 / 2 then _ else _) = γ t
    split_ifs with hi
    · exact hH t _ ((stretchPt_mem_boundary hc).1 hi)
    · exact hG t _ ((stretchPt_mem_boundary hc).2 hi)

/-- **Change of base point is multiplicative.** -/
theorem transport_mul (γ : Path x₀ x₁) (a b : π_ (n + 1) X x₁) :
    transport γ (n + 1) (a * b) = transport γ (n + 1) a * transport γ (n + 1) b := by
  induction a, b using Quotient.inductionOn₂ with
  | h p q =>
    have e := transport_eq_of_alongPath
      ((alongPath_transportLoop γ q).transAt (alongPath_transportLoop γ p) 0)
    exact (congrArg (transport γ (n + 1)) (HomotopyGroup.mul_spec (i := 0))).trans
      (e.trans (HomotopyGroup.mul_spec (i := 0)).symm)

/-- Change of base point along a path, as an isomorphism of homotopy groups. -/
def transportMulEquiv (γ : Path x₀ x₁) (n : ℕ) : π_ (n + 1) X x₁ ≃* π_ (n + 1) X x₀ :=
  { transportEquiv γ (n + 1) with map_mul' := transport_mul γ }

end DeltaGeneratedQuillen
